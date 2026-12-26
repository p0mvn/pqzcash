import PQZcash.Hinoki.Soundness.Composition.Verifier.Point
import PQZcash.Hinoki.Soundness.Composition.Verifier.Stages
import PQZcash.Hinoki.Soundness.Join.Bitz
import PQZcash.Hinoki.Soundness.Join.RingSwitch
import PQZcash.Hinoki.Soundness.Pallas.Stage

/-!
# The steps of the chain, for the stages of an accepted verifier

Each stage from the third to the sixth has a lemma of one form, for a fixed committed message:
the claim that the stage leaves holds of the message only if the claim that it took holds, or a
challenge of the stage is in its set. The lemmas are stated for the runs of the stages, with
their own readings of the message. This file states them for the stages of an accepted
verifier (`Stages.Run`) and one message, a list of field elements, and names what "a challenge
is in its set" is for each stage, so that the tie of the stage's challenges to the log can be
said in one line.

* `PallasWrong`, `BitSumcheckWrong`, `BitzWrong`, `RingSwitchWrong`: a challenge of the stage
  is in its set, for the message. Each is the alternative of the stage's own lemma, with what
  that lemma names of the run. For the third stage it is in two parts: `PointWrong`, for the
  point that batches the equations, which is the point that the transcript samples, and
  `PallasRestWrong`, for the challenges of the exchange.
* `equationsHold_or_pallasWrong` (third stage, `Pallas.equationsHold_or_mem_of_pallasReduction`),
  `pallasClaim_or_wrong` (fourth, `Bitz.Join.pallasClaim_or_mem`), `bitSumcheckClaim_or_wrong`
  (fifth, `Bitz.Join.bitSumcheckClaim_or_mem`) and `bitzHolds_or_wrong` (sixth,
  `RingSwitch.Join.bitz_of_packed`): the stage's claim-out holds of the message only if its
  claim-in does, or the stage is wrong.

## What is proved, and what is not

The four statements, under the hypotheses of the stages' lemmas, which stay named: the dual
basis is dual, the test of primality takes only primes, the slots are among the bits that the
bit sumcheck counts, every product of the relation has a form, the indices of the relation are
in range, and the first equation of each query of a point selection is even. Nothing here is a
chance, and no challenge is tied to a query: that is what turns `…Wrong` into a property of the
log.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-! ## The third stage -/

open Pallas in
/-- **A coordinate of the point that batches the equations is in its set**, for the values of
the slots: the challenge that the answer to the coordinate's sample gives is in the set of
`Pallas.zeroBelow_or_mem_of_batch` for the values of the equations and the coordinates before.
The point is the one that the transcript `t` samples against the oracles. -/
def PointWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp)) (t : Transcript)
    (slots : ℕ → Fp) : Prop :=
  ∃ i < arity key.relation.equations.size,
    pallasOfBlock (O .transcript ((pointState O t i).sampleQuery 64))
      ∈ foldSet (arity key.relation.equations.size - i - 1)
        (tableAt ((challengeBlocks O t i).map pallasOfBlock)
          (equationValue key.relation publicInputs slots))

open Pallas in
/-- **A challenge of the third stage's exchange is in its set**, for the values of the slots
and the pads: the alternatives of `Pallas.gate_claim_or_mem_of_reduce`, with what that lemma
names of the run. The challenge is a round of the gate sumcheck, a challenge of the checks of
the triples, the challenge of the projection, or the challenge of the batch of the forms. -/
def PallasRestWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp))
    (proof : Proof) (t : Transcript) (output : Pallas.Output) (slots pads : ℕ → Fp) : Prop :=
  ∃ (linear : Affine) (point : List Fp) (factors : Array Affine) (eta : Fp)
    (rounds : List (Array Affine)) (checks : TripleChecks) (final : Fp) (before : Exchange),
    output.batch = (project key.relation point eta
        ((key.relation.batch publicInputs t).runTables O).1 factors linear).1
      ∧ rounds.length = key.relation.gateRounds ∧ point.length = key.relation.gateRounds
      ∧ (∀ masked ∈ rounds, masked.size = key.relation.gateDegree)
      ∧ factors.size = key.relation.gateDegrees.sum
      ∧ checks.Sized key.relation.pallasLayout 0
      ∧ before.checks.size = formCount key.relation.pallasLayout
      ∧ (∃ e1 e2 e3 last : Exchange,
        message.result O
            (startOf key proof ((key.relation.batch publicInputs t).runTables O).2)
          = .ok (linear, e1)
        ∧ (gateRounds key.relation ((Affine.public
            (-((key.relation.batch publicInputs t).runTables O).1.constant)).addScaled linear
            (-1))).result O e1 = .ok ((point, factors), e2)
        ∧ grind.result O e2 = .ok (eta, e3)
        ∧ grind.result O before = .ok (final, last)
        ∧ output.transcript = last.transcript)
      ∧ ((∃ (i : ℕ) (hi : i < point.length), point[i] ∈ gateTablesRoundSet key.relation
          ((key.relation.batch publicInputs t).runTables O).1
          (selectionTables ((key.relation.batch publicInputs t).runTables O).1 slots)
          slots pads linear rounds (point.take i))
        ∨ checks.Lucky key.relation.pallasLayout 0 pads
        ∨ eta ∈ projectionSet (linear.eval pads)
          (sentValues factors pads key.relation.gateDegrees.sum)
          (wordsValue ((key.relation.batch publicInputs t).runTables O).1.words slots)
          (tableValues key.relation
            ((key.relation.batch publicInputs t).runTables O).1.equations
            (selectionTables ((key.relation.batch publicInputs t).runTables O).1 slots)
            slots point)
        ∨ final ∈ batchSet pads (wordsValue output.batch.words slots)
          (project key.relation point eta
            ((key.relation.batch publicInputs t).runTables O).1 factors linear).2
          before.checks.toList)

/-- **A challenge of the third stage is in its set**, for the values of the slots and the
pads: a coordinate of the point that batches the equations (`PointWrong`), or a challenge of
the exchange (`PallasRestWrong`). -/
def PallasWrong (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp)) (proof : Proof)
    (t : Transcript) (output : Pallas.Output) (slots pads : ℕ → Fp) : Prop :=
  PointWrong key O publicInputs t slots
    ∨ PallasRestWrong key O publicInputs proof t output slots pads

open Pallas in
/-- **The third stage, for one message.** When the masked Pallas reduction accepts, fix values
of the slots, zero past the relation's slots, and the pads. If what the stage leaves holds of
them, then *either* the equations of the relation hold of the slots' values and the public
inputs, *or* a challenge of the stage is in its set. It is the stage's own lemma
(`Pallas.equationsHold_or_mem_of_pallasReduction`), with the point that batches the equations
as the one that the transcript samples. -/
theorem equationsHold_or_pallasWrong {O : blake3.Tables} {key : Key}
    {publicInputs : List (List Fp)} {proof : Proof} {t : Transcript} {output : Pallas.Output}
    (h : (key.pallasReduction publicInputs proof t).runTables O = .ok output)
    (hforms : ProductsHaveForms key.relation) (hrange : key.relation.inRange = true)
    (heven : ∀ selection ∈ key.relation.selections.toList, Lookup.EvenEquations selection)
    (slots pads : ℕ → Fp) (hzero : ∀ i, key.relation.slots.size ≤ i → slots i = 0)
    (hholds : output.Holds slots pads) :
    EquationsHold key.relation publicInputs slots
      ∨ PallasWrong key O publicInputs proof t output slots pads := by
  obtain ⟨last, hreduce, -, htranscript⟩ := reduce_of_pallasReduction h
  obtain ⟨linear, point, factors, eta, rounds, checks, final, before, hbatch, hrounds, hpoint,
    hsize, hfactors, hsized, hfinal, ⟨e1, e2, e3, hmessage, hgate, hgrind⟩, hcount, hsound⟩ :=
    gate_claim_or_mem_of_reduce hreduce hforms
  have hwords := (constant_add_wordsValue_of_batch (O := O) (slots := fun _ => 0) key.relation
    publicInputs t (fun _ _ => rfl)).1
  have hfit := fit_of_batch (O := O) key.relation publicInputs t slots hrange heven
  have hforms' : before.checks.size = formCount key.relation.pallasLayout := by
    simpa [startOf, formCount] using hcount
  rcases hsound (selectionTables ((key.relation.batch publicInputs t).runTables O).1 slots)
      slots pads (by rw [hwords]; exact hzero) hfit (Eq.symm hholds)
    with hclaim | hround | hlucky | heta | hlast
  · rcases zero_or_mem_of_sampled_batch O key.relation publicInputs t
        (equationValue key.relation publicInputs slots) (by
          rw [← gate_claim_eq_batch key.relation publicInputs t _ hzero hforms hfit, ← hclaim]
          ring) with hall | hmem
    · exact .inl hall
    · exact .inr (.inl hmem)
  · exact .inr (.inr ⟨linear, point, factors, eta, rounds, checks, final, before, hbatch,
      hrounds, hpoint, hsize, hfactors, hsized, hforms',
      ⟨e1, e2, e3, last, hmessage, hgate, hgrind, hfinal, htranscript⟩, .inl hround⟩)
  · exact .inr (.inr ⟨linear, point, factors, eta, rounds, checks, final, before, hbatch,
      hrounds, hpoint, hsize, hfactors, hsized, hforms',
      ⟨e1, e2, e3, last, hmessage, hgate, hgrind, hfinal, htranscript⟩, .inr (.inl hlucky)⟩)
  · exact .inr (.inr ⟨linear, point, factors, eta, rounds, checks, final, before, hbatch,
      hrounds, hpoint, hsize, hfactors, hsized, hforms',
      ⟨e1, e2, e3, last, hmessage, hgate, hgrind, hfinal, htranscript⟩,
      .inr (.inr (.inl heta))⟩)
  · exact .inr (.inr ⟨linear, point, factors, eta, rounds, checks, final, before, hbatch,
      hrounds, hpoint, hsize, hfactors, hsized, hforms',
      ⟨e1, e2, e3, last, hmessage, hgate, hgrind, hfinal, htranscript⟩,
      .inr (.inr (.inr hlast))⟩)

/-! ## The fourth stage -/

open Bitz Bitz.Join in
/-- **A challenge of the fourth stage is in its set**, for the bits of the message: the
exchange of the bit sumcheck gave challenges of which a round's is in its set, or one of the 25
mixes is. The alternative of `Bitz.Join.pallasClaim_or_mem`. -/
def BitSumcheckWrong (key : Key) (layout : BitzLayout) (O : blake3.Tables) (s : Stages)
    (bit : ℕ → Bool) : Prop :=
  ∃ c : BitSumcheck.Challenges,
    (BitSumcheck.exchange BitSumcheck.sampleAttempts key.relation.columnBits key.logBits
        s.proof.bits).result O s.pallas.transcript = .ok (c, s.bits.transcript)
      ∧ ((∃ (i : ℕ) (hi : i < c.point.length),
          c.point[i] ∈ BitSumcheck.roundSet key.relation s.pallas.batch.words layout bit
            s.proof.bits c.mixes (c.point.take i))
        ∨ ∃ j < 25, c.mixes.getD j 0 ∈ Bridge.mixSet
          (Bridge.columnErrors key.relation s.pallas.batch.words layout bit
            (s.proof.bits.columns.toList.map (·.toNat)))
          (c.mixes.take j))

open Bitz Bitz.Join in
/-- **The fourth stage, for the stages of an accepted verifier.** If what the BitZ reduction
establishes about the bit sumcheck holds of the bits of the message, then *either* the claim
that the masked Pallas reduction left holds of them, *or* a challenge of the stage is in its
set. The slots are taken to be among the bits that the sumcheck counts. -/
theorem pallasClaim_or_wrong {O : blake3.Tables} {key : Key} {publicInputs : List (List Fp)}
    {bytes : List UInt8} {s : Stages} (hrun : s.Run O key publicInputs bytes)
    {layout : BitzLayout} (hlayout : key.bitz? = some layout)
    (hslots : Bridge.SlotsCounted key.relation layout.grid.logBits fun a =>
      a < layout.firstBit ∧ a / layout.grid.rows < layout.activeColumns)
    (bit : ℕ → Bool)
    (hclaim : BitSumcheckClaim layout s.pallas.claim s.bits.terminal
      s.proof.bits.columns.toList bit) :
    PallasClaim key.relation layout s.pallas bit ∨ BitSumcheckWrong key layout O s bit := by
  obtain ⟨c, hexchange, -⟩ := Key.exchange_of_bitSumcheckWithin hrun.bits
  rcases pallasClaim_or_mem hlayout hrun.bits hexchange hslots bit hclaim with h | h | h
  · exact .inl h
  · exact .inr ⟨c, hexchange, .inl h⟩
  · exact .inr ⟨c, hexchange, .inr h⟩

/-! ## The fifth stage -/

open Bitz Bitz.Join in
/-- **A challenge of the fifth stage is in its set**, for the bits, their values and the masks
of the message: a challenge of the product tree is in its set, or each of the three primes is
in the set of the bridge's residual. The alternative of `Bitz.Join.bitSumcheckClaim_or_mem`. -/
def BitzWrong (layout : BitzLayout) (s : Stages) (bit : ℕ → Bool) (masks : ℕ → F128) : Prop :=
  ProductTree.Hit (ProductTree.forestSets (Powers.new (· * ·)) layout
      s.reduction.exchange.messages masks
      (ProductTree.leafTable (Powers.new (· * ·)) layout
        (Inputs.of layout.grid s.pallas.claim s.bits.terminal s.proof.bits)
        s.reduction.exchange.messages bit))
    ∨ ∀ prime ∈ s.reduction.exchange.messages.primes,
      prime ∈ Bridge.primeSet (Bridge.residual bit
        (pallasBridge layout (Inputs.of layout.grid s.pallas.claim s.bits.terminal s.proof.bits))
        layout.quotientStart s.reduction.exchange.messages.bridgeQuotient)

open Bitz Bitz.Join RingSwitch.Join RingSwitch.Packing in
/-- **The fifth stage, for the stages of an accepted verifier and a message.** If the claim of
the BitZ reduction holds of the message, as the sum over the witness grid
(`RingSwitch.Join.BitzHolds`), then *either* what the reduction establishes about the bit
sumcheck holds of the message's bits, *or* a challenge of the stage is in its set. The test of
primality is taken to take only primes. -/
theorem bitSumcheckClaim_or_wrong (htest : TakesOnlyPrimes) {O : blake3.Tables} {key : Key}
    {publicInputs : List (List Fp)} {bytes : List UInt8} {s : Stages}
    (hrun : s.Run O key publicInputs bytes) {layout : BitzLayout}
    (hlayout : key.bitz? = some layout) {message : List F128}
    (hclaim : BitzHolds layout s.reduction.claim message) :
    BitSumcheckClaim layout s.pallas.claim s.bits.terminal s.proof.bits.columns.toList
        (bitOf layout.endWord message)
      ∨ BitzWrong layout s (bitOf layout.endWord message)
        (masksOf layout.endWord (wordOf message)) := by
  obtain ⟨hvalues, hclear, hsum⟩ := gridSum_of_bitzHolds hclaim
  rcases bitSumcheckClaim_or_mem htest hlayout hrun.pallas hrun.bits hrun.reduction
      (bitOf layout.endWord message) (bitsOf layout.endWord (wordOf message))
      (masksOf layout.endWord (wordOf message)) ⟨hvalues, hclear, hsum⟩ with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-! ## The sixth stage -/

open RingSwitch RingSwitch.Join RingSwitch.Packing in
/-- **A challenge of the sixth stage is in its set**, for the message: the stage ran its steps
from the exchange at its start, and a challenge of them is in its set
(`RingSwitch.Join.Hit`). The alternative of `RingSwitch.Join.bitz_of_packed`. -/
def RingSwitchWrong (key : Key) (setup : Setup) (O : blake3.Tables) (s : Stages)
    (message : List F128) : Prop :=
  ∃ steps : Steps,
    Ran O setup s.reduction.claim
        (start s.reduction.exchange.context s.proof setup.grid key.frame
          key.relation.compactWork)
        s.switched steps
      ∧ Hit (dualBasis (· * ·)) setup s.reduction.claim s.switched steps message

open RingSwitch RingSwitch.Join RingSwitch.Packing in
/-- **The sixth stage, for the stages of an accepted verifier and a message.** If the packed
claim that the stage leaves holds of the message, then *either* the claim of the BitZ reduction
holds of it, as the sum over the witness grid, and the gates and the bindings of the key's
binary circuit hold of its bits, *or* a challenge of the stage is in its set. The dual basis is
taken to be dual. -/
theorem bitzHolds_or_wrong (hdual : IsDual (dualBasis (· * ·))) {O : blake3.Tables} {key : Key}
    {publicInputs : List (List Fp)} {bytes : List UInt8} {s : Stages}
    (hrun : s.Run O key publicInputs bytes) {layout : BitzLayout}
    (hlayout : key.bitz? = some layout) {setup : Setup}
    (hsetup : key.ringSwitchSetup? = some setup) {message : List F128}
    (hpacked : PackedHolds s.switched.packed.weights s.switched.packed.target message) :
    (BitzHolds layout s.reduction.claim message
        ∧ BinaryHolds setup.circuit layout.endWord message)
      ∨ RingSwitchWrong key setup O s message := by
  obtain ⟨setup', steps, hsetup', hran, hall⟩ := bitz_of_packed hdual hlayout hrun.switched
  obtain rfl : setup' = setup := Option.some.inj (hsetup'.symm.trans hsetup)
  rcases hall message hpacked with h | h
  · exact .inl h
  · exact .inr ⟨steps, hran, h⟩

end PQZcash.Hinoki.Composition
