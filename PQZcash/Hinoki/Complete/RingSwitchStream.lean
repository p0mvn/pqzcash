import PQZcash.Hinoki.Complete.RingSwitchStage
import PQZcash.Hinoki.Complete.Stream

/-!
# The ring switch on the stream, for an honest prover

The sixth stage of Hinoki's verifier reads its messages from the opening stream and samples its
challenges from the ring switch's transcript (`RingSwitch.run`). This file has an honest prover
for it on the stream, built with the tools of `PQZcash/Hinoki/Complete/Stream.lean`: each message
is the one of `PQZcash/Hinoki/Complete/RingSwitchStage.lean` for the challenges that the
transcript has given before it.

## The rounds

The rounds of the sumcheck over the products of the binary circuit and those of the opening's
sumcheck are read alike (`Bitz.rounds`). `Prover.rounds` writes, for each round, the two masked
coefficients of `honestRounds` for the tables folded at the challenges before, its nonce, and
takes the challenge that the transcript samples. What the verifier reads is `honestRounds` at the
sampled challenges (`value_rounds`).

## What is proved, and what is not

Each law holds for every oracle, under the conditions that the provers collect: that each nonce
passes at the transcript that the run reaches (`Stream.WorkPasses`).
-/

namespace PQZcash.Hinoki.Complete.RingSwitch

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open PQZcash.Hinoki.Complete.Stream

/-! ## The rounds -/

/-- **A prover for a round**: the two masked fields, its nonce, and the challenge that the
transcript samples. -/
def Prover.round (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (endpoint high : F128) : Prover Bitz.Round :=
  (Prover.field endpoint).bind fun endpoint =>
    (Prover.field high).bind fun high =>
      (Prover.scalar O cw nonce).bind fun challenge =>
        Prover.pure { endpoint := endpoint, high := high, challenge := challenge }

/-- **The reader of a round reads an honest prover's round**, if its nonce passes. -/
theorem honest_round (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (endpoint high : F128) : Honest O cw Bitz.round (Prover.round O cw nonce endpoint high) :=
  honest_bind (honest_field O cw endpoint) fun _ =>
    honest_bind (honest_field O cw high) fun _ =>
      honest_bind (honest_scalar O cw nonce) fun _ => honest_pure O cw _

/-- **A prover for the rounds of a sumcheck over the products of two tables**: for each round,
the two coefficients of the round's polynomial for the tables folded at the challenges before,
masked by the words `word` and `word + 1` of the masks, and the next round for the tables folded
at the challenge that the transcript samples. -/
def Prover.rounds (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (masks : ℕ → F128) : (ℕ → F128) → (ℕ → F128) → ℕ → ℕ → Prover (List Bitz.Round)
  | _, _, _, 0 => Prover.pure []
  | f, h, word, count + 1 =>
    (Prover.round O cw nonce (low f h count + masks word) (high f h count + masks (word + 1))).bind
      fun round =>
        (Prover.rounds O cw nonce masks (fold round.challenge f) (fold round.challenge h)
          (word + 2) count).bind fun rest => Prover.pure (round :: rest)

/-- **The reader of the rounds reads an honest prover's rounds**, if each nonce passes. -/
theorem honest_rounds (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (masks : ℕ → F128) :
    ∀ (count : ℕ) (f h : ℕ → F128) (word : ℕ),
      Honest O cw (Bitz.rounds count) (Prover.rounds O cw nonce masks f h word count)
  | 0, _, _, _ => honest_pure O cw []
  | count + 1, _, _, _ =>
    honest_bind (honest_round O cw nonce _ _) fun _ =>
      honest_bind (honest_rounds O cw nonce masks count _ _ _) fun _ => honest_pure O cw _

/-- An honest prover's rounds are as many as were asked for. -/
theorem length_rounds (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (masks : ℕ → F128) :
    ∀ (count : ℕ) (f h : ℕ → F128) (word : ℕ) (t : Transcript),
      (Prover.rounds O cw nonce masks f h word count t).value.length = count
  | 0, _, _, _, _ => rfl
  | count + 1, f, h, word, t => by
    simp only [Prover.rounds, Prover.bind, Prover.pure, List.length_cons]
    rw [length_rounds O cw nonce masks count]

/-- **What the verifier reads of an honest prover's rounds** is `honestRounds` at the challenges
that the transcript sampled. -/
theorem value_rounds (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (masks : ℕ → F128) :
    ∀ (count : ℕ) (f h : ℕ → F128) (word : ℕ) (t : Transcript),
      (Prover.rounds O cw nonce masks f h word count t).value
        = honestRounds masks f h word
          ((Prover.rounds O cw nonce masks f h word count t).value.map (·.challenge))
  | 0, _, _, _, _ => rfl
  | count + 1, f, h, word, t => by
    simp only [Prover.rounds, Prover.bind, Prover.pure, Prover.round, Prover.field,
      List.map_cons]
    rw [honestRounds, List.length_map, length_rounds O cw nonce masks count]
    congr 1
    exact value_rounds O cw nonce masks count _ _ _ _

/-! ## The sumcheck over the products of the binary circuit -/

/-- **A prover for the layer of the sumcheck over the products**: the rounds over the left and
the right factors, the two children folded at the sampled challenges and masked, the sacrifice
challenge, which the verifier refuses if it is zero (a condition of the run), the two differences
of the sacrifice for it, and the challenge that joins. -/
def Prover.layer (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64) (c : Circuit)
    (bit masks : ℕ → F128) (point : List F128) (count : ℕ) : Prover Bitz.Layer :=
  (Prover.rounds O cw nonce masks (leftAt c bit) (rightAt c bit point) 1 count).bind fun rounds =>
    (Prover.field (foldAll (rounds.map (·.challenge)) (leftAt c bit) 0
        + masks (1 + 2 * rounds.length))).bind fun left =>
      (Prover.field (foldAll (rounds.map (·.challenge)) (rightAt c bit point) 0
          + masks (1 + 2 * rounds.length + 1))).bind fun right =>
        (Prover.scalar O cw nonce).bind fun tau =>
          Prover.unless (tau = 0)
            ((Prover.field (masks (1 + 2 * rounds.length)
                + tau * masks (1 + 2 * rounds.length + 3))).bind fun first =>
              (Prover.field (masks (1 + 2 * rounds.length + 1)
                  + masks (1 + 2 * rounds.length + 4))).bind fun second =>
                (Prover.scalar O cw nonce).bind fun join =>
                  Prover.pure
                    { rounds := rounds, left := left, right := right, tau := tau, first := first
                      second := second, join := join })

/-- **The reader of a layer reads an honest prover's layer**, if each nonce passes and the
sacrifice challenge is not zero. -/
theorem honest_layer (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (c : Circuit) (bit masks : ℕ → F128) (point : List F128) (count : ℕ) :
    Honest O cw (Bitz.layer count) (Prover.layer O cw nonce c bit masks point count) :=
  honest_bind (honest_rounds O cw nonce masks count _ _ 1) fun _ =>
    honest_bind (honest_field O cw _) fun _ =>
      honest_bind (honest_field O cw _) fun _ =>
        honest_bind (honest_scalar O cw nonce) fun _ =>
          honest_unless _ <|
            honest_bind (honest_field O cw _) fun _ =>
              honest_bind (honest_field O cw _) fun _ =>
                honest_bind (honest_scalar O cw nonce) fun _ => honest_pure O cw _

/-- **A prover for the sumcheck over the products of a binary circuit**: the point that batches
the gates behind its nonce, the batch of the gates' outputs and forms at it masked by the first
word of the masks, the layer, and the four challenges of the last block behind their nonce. -/
def Prover.binary (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64) (c : Circuit)
    (bit masks : ℕ → F128) : Prover BinaryMessages :=
  (Prover.absorb "masked binary gate sumcheck v1".toUTF8.toList).bind fun _ =>
    (Prover.challenge O cw nonce (arity c.gates)).bind fun point =>
      (Prover.field (linearAt c bit point + masks 0)).bind fun linear =>
        (Prover.layer O cw nonce c bit masks point (arity c.products)).bind fun layer =>
          (Prover.challenge O cw nonce 4).bind fun batch =>
            Prover.pure { point := point, linear := linear, layer := layer, batch := batch }

/-- **The reader of the sumcheck over the products reads an honest prover's messages**, under
the conditions of the run. -/
theorem honest_binary (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (c : Circuit) (bit masks : ℕ → F128) :
    Honest O cw (binaryExchange c.gates c.products) (Prover.binary O cw nonce c bit masks) :=
  honest_bind (honest_absorb O cw _) fun _ =>
    honest_bind (honest_challenge O cw nonce _) fun _ =>
      honest_bind (honest_field O cw _) fun _ =>
        honest_bind (honest_layer O cw nonce c bit masks _ _) fun _ =>
          honest_bind (honest_challenge O cw nonce 4) fun _ => honest_pure O cw _

/-- **What the verifier reads of an honest prover's sumcheck over the products** is
`honestBinary` at the challenges that the transcript sampled. -/
theorem value_binary (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (c : Circuit) (bit masks : ℕ → F128) (t : Transcript) :
    (Prover.binary O cw nonce c bit masks t).value
      = honestBinary c bit masks (Prover.binary O cw nonce c bit masks t).value.point
        ((Prover.binary O cw nonce c bit masks t).value.layer.rounds.map (·.challenge))
        (Prover.binary O cw nonce c bit masks t).value.layer.tau
        (Prover.binary O cw nonce c bit masks t).value.layer.join
        (Prover.binary O cw nonce c bit masks t).value.batch := by
  simp only [Prover.binary, Prover.layer, Prover.bind, Prover.pure, Prover.unless, Prover.field,
    honestBinary, honestLayer, List.length_map]
  congr 2
  exact value_rounds O cw nonce masks _ _ _ 1 _

/-! ## The weights of the bound bits, and the batch -/

/-- **A prover for the weights of the bound bits**: nothing for a circuit that is not placed
apart, and for one that is, nothing but what the transcript and the keyed oracle give. -/
def Prover.binding (O : blake3.Tables) (c : Circuit) : Prover (Array F128) :=
  match c.placement with
  | some _ =>
    ((Prover.absorb "Halo2 BitZ binary cell bindings v1".toUTF8.toList).bind fun _ =>
      (Prover.context O).bind fun seed =>
        (Prover.lift O (weightsFrom seed c.boundBits 0 (Array.mkEmpty c.boundBits))).bind
          fun weights => Prover.pure ({ seed := seed, weights := weights } : Bindings)).bind
      fun bindings => Prover.pure bindings.weights
  | none => Prover.pure #[]

/-- **The verifier computes the weights of the bound bits**, from the transcript and the keyed
oracle, and an honest prover sends nothing for them. -/
theorem honest_binding (O : blake3.Tables) (cw : Bool) (c : Circuit) :
    Honest O cw
      (match c.placement with
        | some _ => bindingExchange c.boundBits >>= fun bindings => Pure.pure bindings.weights
        | none => Pure.pure #[])
      (Prover.binding O c) := by
  unfold Prover.binding
  split
  · exact honest_bind (honest_bind (honest_absorb O cw _) fun _ =>
      honest_bind (honest_context O cw) fun _ =>
        honest_bind (honest_lift O cw _) fun _ => honest_pure O cw _) fun _ => honest_pure O cw _
  · exact honest_pure O cw _

/-- **A prover for the scalar of the batch**: nothing, for the targets that the verifier absorbs
and the field element that the transcript samples after them. -/
def Prover.batchScalar (O : blake3.Tables) (arithmetic binary : F128) : Prover F128 :=
  (Prover.absorb (fieldBytes arithmetic)).bind fun _ =>
    (Prover.absorb (fieldBytes binary)).bind fun _ =>
      (Prover.sample O 1).bind fun sampled => Prover.pure (sampled.headD 0)

/-- **The verifier samples the scalar of the batch.** -/
theorem honest_batchScalar (O : blake3.Tables) (cw : Bool) (arithmetic binary : F128) :
    Honest O cw (batchExchange arithmetic binary) (Prover.batchScalar O arithmetic binary) :=
  honest_bind (honest_absorb O cw _) fun _ =>
    honest_bind (honest_absorb O cw _) fun _ =>
      honest_bind (honest_fields O cw 1) fun _ => honest_pure O cw _

/-! ## The first part of the stage -/

/-- **A prover for the first part of the stage**: nothing without a binary circuit; with one,
the sumcheck over the products, with the masks after those of the BitZ reduction, the weights of
the bound bits and the scalar of the batch. Its value is what the verifier computes from them. -/
def Prover.reduce (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (setup : Setup) (arithmetic : Bitz.SumClaim) (bit mask : ℕ → F128) : Prover Reduced :=
  match setup.circuit with
  | none => Prover.pure { binary := none, batched := Claim.ofArithmetic arithmetic, asked := [] }
  | some c =>
    (Prover.binary O cw nonce c bit fun k => mask (setup.masks.gkr.words + k)).bind fun m =>
      (Prover.binding O c).bind fun weights =>
        (Prover.batchScalar O arithmetic.target
          (binaryClaim (· * ·) c setup.masks.gkr.words m
            (setup.answers Circuit.answer (.constant (projectionOf (· * ·) m))) weights).target).bind
          fun beta =>
            Prover.pure
              { binary := some (binaryClaim (· * ·) c setup.masks.gkr.words m
                  (setup.answers Circuit.answer (.constant (projectionOf (· * ·) m))) weights)
                batched := batch (· * ·) beta arithmetic
                  (binaryClaim (· * ·) c setup.masks.gkr.words m
                    (setup.answers Circuit.answer (.constant (projectionOf (· * ·) m))) weights)
                asked := [{ query := .constant (projectionOf (· * ·) m)
                            value := setup.answers Circuit.answer
                              (.constant (projectionOf (· * ·) m)) }] }

/-- **The first part of the stage accepts an honest prover**, under the conditions of the run,
for a circuit whose bits are in the witness grid. -/
theorem honest_reduce (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    {setup : Setup} (hstop : ∀ c, setup.circuit = some c → c.stop ≤ 2 ^ setup.grid.logBits)
    (arithmetic : Bitz.SumClaim) (bit mask : ℕ → F128) :
    Honest O cw (reduce (· * ·) setup (setup.answers Circuit.answer) arithmetic)
      (Prover.reduce O cw nonce setup arithmetic bit mask) := by
  unfold reduce Prover.reduce
  split
  · rename_i hc
    simp only [hc]
    exact honest_pure O cw _
  · rename_i c hc
    simp only [hc]
    have hle := hstop c hc
    exact honest_bind (honest_binary O cw nonce c bit _) fun _ =>
      honest_ite_false (Nat.not_lt.mpr hle) <|
        honest_bind (honest_binding O cw c) fun _ =>
          honest_bind (honest_batchScalar O cw _ _) fun _ => honest_pure O cw _

/-- **The challenges of an honest prover's sumcheck over the products fit the circuit**, under
the conditions of the run: a coordinate of the point for each bit of the index of a gate, a round
for each bit of the index of a product, a sacrifice challenge that is not zero, and four
challenges of the last block. -/
theorem fit_binary (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (c : Circuit) (bit masks : ℕ → F128) (t : Transcript)
    (hok : (Prover.binary O cw nonce c bit masks t).ok) :
    (Prover.binary O cw nonce c bit masks t).value.point.length = arity c.gates
      ∧ (Prover.binary O cw nonce c bit masks t).value.layer.rounds.length = arity c.products
      ∧ (Prover.binary O cw nonce c bit masks t).value.layer.tau ≠ 0
      ∧ (Prover.binary O cw nonce c bit masks t).value.batch.length = 4 := by
  simp only [Prover.binary, Prover.layer, Prover.bind, Prover.pure, Prover.unless,
    Prover.absorb, Prover.field] at hok ⊢
  obtain ⟨-, -, -, ⟨-, -, -, -, htau, -⟩, -⟩ := hok
  exact ⟨length_challenge O cw nonce _ _, length_rounds O cw nonce masks _ _ _ _ _, htau,
    length_challenge O cw nonce 4 _⟩

/-- **What the first part of the stage leaves for an honest prover** is the claim of
`honestBatched`, for challenges that the run sampled and that fit the circuit, under the
conditions of the run. -/
theorem value_reduce (O : blake3.Tables) (cw : Bool) (nonce : Transcript → ℕ → UInt64)
    (setup : Setup) (arithmetic : Bitz.SumClaim) (message : List F128) (t : Transcript)
    (hok : (Prover.reduce O cw nonce setup arithmetic
      (bitsOf setup.masks.witnessWords (wordOf message))
      (masksOf setup.masks.witnessWords (wordOf message)) t).ok) :
    ∃ x : BinaryChallenges, (∀ c, setup.circuit = some c → x.Fit c)
      ∧ (Prover.reduce O cw nonce setup arithmetic
          (bitsOf setup.masks.witnessWords (wordOf message))
          (masksOf setup.masks.witnessWords (wordOf message)) t).value.batched
        = honestBatched setup arithmetic message x := by
  unfold Prover.reduce at hok ⊢
  cases hc : setup.circuit with
  | none =>
    refine ⟨⟨[], [], 0, 0, [], #[], 0⟩, fun c h => absurd h (by simp), ?_⟩
    simp only [honestBatched, hc]
    rfl
  | some c =>
    simp only [hc, Prover.bind, Prover.pure] at hok ⊢
    generalize hm : Prover.binary O cw nonce c (bitsOf setup.masks.witnessWords (wordOf message))
      (fun k => masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k)) t
      = sent at hok ⊢
    obtain ⟨hbinary, -⟩ := hok
    have hfit := fit_binary O cw nonce c _ _ t (by rw [hm]; exact hbinary)
    have hvalue := value_binary O cw nonce c (bitsOf setup.masks.witnessWords (wordOf message))
      (fun k => masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k)) t
    rw [hm] at hfit hvalue
    refine ⟨⟨sent.value.point, sent.value.layer.rounds.map (·.challenge), sent.value.layer.tau,
      sent.value.layer.join, sent.value.batch, (Prover.binding O c sent.transcript).value,
      (Prover.batchScalar O arithmetic.target
        (binaryClaim (· * ·) c setup.masks.gkr.words sent.value
        (setup.answers Circuit.answer (.constant (projectionOf (· * ·) sent.value)))
        (Prover.binding O c sent.transcript).value).target
        (Prover.binding O c sent.transcript).transcript).value⟩,
      fun c' hc' => ?_, ?_⟩
    · obtain rfl := Option.some.inj hc'
      exact ⟨hfit.1, by rw [List.length_map]; exact hfit.2.1, hfit.2.2.1, hfit.2.2.2⟩
    · have hconstant : setup.answers Circuit.answer (.constant (projectionOf (· * ·) sent.value))
          = c.constant (Scale.of (· * ·) (projectionOf (· * ·) sent.value))
            (projectionOf (· * ·) sent.value) := by
        simp [Setup.answers, hc, Circuit.answer_eq, Circuit.answerBy]
      have hstage : stageBinary setup c message
          ⟨sent.value.point, sent.value.layer.rounds.map (·.challenge), sent.value.layer.tau,
            sent.value.layer.join, sent.value.batch, (Prover.binding O c sent.transcript).value,
            (Prover.batchScalar O arithmetic.target
              (binaryClaim (· * ·) c setup.masks.gkr.words sent.value
        (setup.answers Circuit.answer (.constant (projectionOf (· * ·) sent.value)))
        (Prover.binding O c sent.transcript).value).target
              (Prover.binding O c sent.transcript).transcript).value⟩ = sent.value := by
        rw [stageBinary]
        exact hvalue.symm
      simp only [honestBatched, hc]
      rw [hstage, hconstant]

end PQZcash.Hinoki.Complete.RingSwitch
