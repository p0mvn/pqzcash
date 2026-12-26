import PQZcash.Hinoki.Soundness.Composition.Verifier.BitSumcheck

/-!
# The states of the third stage's exchange

A challenge of the masked Pallas exchange is sampled from a state of the circuit transcript.
This file has what the classes of the exchange's challenges share: the state of a challenge,
with its query, and the datum that the state fixes.

* `pallasChallenge_state` and `pallasGrind_state`: the state that a challenge is sampled
  from, without and with a proof of work, the challenge as the element that the answer to the
  sample gives, and the sample's query among the step's.
* `mem_queries_game_of_reduce`: a query of the exchange of an accepted run is a query of the
  game.
* `pallasStart_recorded`: the transcript that the exchange starts with fixes the public inputs,
  the verifier's start and the batch of the equations.
* `PallasAt key step k s d` says that the datum `d` is at the state `s`: against some oracles,
  from an accepted start of the verifier, the part `step` of the exchange accepted and returned
  the result of `d`, with the batch and the forms of `d`, and `s` is the transcript that it
  left, with `k` more entries. A state has one datum (`PallasAt.unique`) when the transcript
  records the part (`Frame.Recorded`).
* `pallasSets` are the sets of a state, for a reading of the bits of the committed message
  from the log before: the elements in the set that `S` gives the bits and the datum at the
  state. `pallasWay` is their class, and `pallasWay_le` its chance when a set has at most `n`
  elements.
* `state_of_pallas`: a state of the exchange of an accepted run is valid and holds the proof's
  commitment.
* `pallas_breaks`: in an accepted run, a challenge in the set of its datum, for the bits of
  the committed message of the run, makes the log bad in the class, or one of the eight events
  of two queries happened.

## What is proved, and what is not

Proved, for every part of the exchange that the transcript records. Not here: the parts
themselves, and that a challenge of the stage's lemma is the one that such a state gives. Each
class has a file for those.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep.Join (asked mem_asked_bind_left mem_asked_bind_right)
open Pallas (Exchange)

/-! ## The state of a challenge -/

/-- A step that reads the state asks what the step for that state asks. -/
theorem asked_get_bind {σ α : Type} (k : σ → Hinoki.Step σ α) (O : blake3.Tables) (s : σ) :
    asked (get >>= k) O s = asked (k s) O s := by
  rw [Beep.Join.asked_bind, Step.result_get]
  rfl

/-- **The state that a challenge is sampled from, with its query.** A challenge of the
exchange is the element that the answer to the sample at the exchange's transcript gives, the
transcript's history is a start of the history that the challenge leaves, and the sample's
query is the one that the challenge asks. -/
theorem pallasChallenge_state (O : blake3.Tables) {e last : Exchange} {x : Fp}
    (h : Pallas.challenge.result O e = .ok (x, last)) :
    x = pallasOfBlock (O .transcript (e.transcript.sampleQuery 64))
      ∧ e.transcript.history <+: last.transcript.history
      ∧ (⟨.transcript, e.transcript.sampleQuery 64⟩ : blake3.Query)
        ∈ asked Pallas.challenge O e := by
  rw [result_challenge, Except.ok.injEq, Prod.mk.injEq] at h
  refine ⟨h.1.symm, ?_, ?_⟩
  · rw [← h.2]
    exact List.prefix_append _ _
  · change _ ∈ [(⟨.transcript, e.transcript.sampleQuery 64⟩ : blake3.Query)]
    exact List.mem_singleton_self _

/-- **The state that a challenge behind a proof of work is sampled from, with its query.**
There is a state `t`, which is the exchange's transcript with the two entries of the work,
the sampled seed and the nonce, such that the challenge is the element that the answer to the
sample at `t` gives. The history of `t` is a start of the history that the step leaves, and
the sample's query is one of the step's. -/
theorem pallasGrind_state {O : blake3.Tables} {e last : Exchange} {x : Fp}
    (h : Pallas.grind.result O e = .ok (x, last)) :
    ∃ (entries : List Transcript.Entry) (t : Transcript), entries.length = 2
      ∧ t = ⟨e.transcript.context, e.transcript.history ++ entries⟩
      ∧ x = pallasOfBlock (O .transcript (t.sampleQuery 64))
      ∧ t.history <+: last.transcript.history
      ∧ (⟨.transcript, t.sampleQuery 64⟩ : blake3.Query) ∈ asked Pallas.grind O e := by
  have hasked : ∀ (nonce rest : List UInt8) (transcript : Transcript) (state : Exchange),
      readBytes 8 e.bytes = some (nonce, rest) →
      (liftM (e.transcript.checkCircuitWork (UInt64.ofNat (ofListLE nonce)))
        : Pallas.Step (Option Transcript)).result O e = .ok (some transcript, e) →
      (set { e with bytes := rest, transcript := transcript } : Pallas.Step PUnit).result O e
        = .ok (PUnit.unit, state) →
      ∀ x ∈ asked Pallas.challenge O state, x ∈ asked Pallas.grind O e := by
    intro nonce rest transcript state hread hlift hset x hx
    unfold Pallas.grind
    rw [asked_get_bind]
    simp only [hread]
    exact mem_asked_bind_right hlift (mem_asked_bind_right hset hx)
  unfold Pallas.grind at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i nonce rest hread
    obtain ⟨checked, state, hlift, h⟩ := Step.of_result_bind h
    have hlift' : (Except.ok ((e.transcript.checkCircuitWork
        (UInt64.ofNat (ofListLE nonce))).runTables O, e)
        : Except Exchange (Option Transcript × Exchange)) = .ok (checked, state) := by
      rw [← hlift]
      exact (Pallas.result_lift (O := O) _ e).symm
    rw [Except.ok.injEq, Prod.mk.injEq] at hlift'
    obtain ⟨hchecked, rfl⟩ := hlift'
    cases checked with
    | some transcript =>
      obtain ⟨_, state, hset, hchallenge⟩ := Step.of_result_bind h
      have hset' := hset
      rw [Pallas.result_set, Except.ok.injEq, Prod.mk.injEq] at hset'
      obtain ⟨hx, hgrows, hquery⟩ := pallasChallenge_state O hchallenge
      obtain ⟨ht, -, -⟩ := Transcript.of_checkCircuitWork hchecked
      refine ⟨[.sampled ((e.transcript.sample 32).runTables O).1.toList,
        .absorbed (encodeU64 (UInt64.ofNat (ofListLE nonce)).toNat)], transcript, rfl, ?_, ?_,
        ?_, ?_⟩
      · rw [ht]
        change (⟨_, _ ++ [_] ++ [_]⟩ : Transcript) = _
        rw [List.append_assoc]
        rfl
      · rw [hx, ← hset'.2]
      · rw [← hset'.2] at hgrows
        exact hgrows
      · have hmem := hasked nonce rest transcript state hread hlift hset _ hquery
        rw [← hset'.2] at hmem
        exact hmem
    | none =>
      obtain ⟨sampled, state', -, hthrow⟩ := Step.of_result_bind h
      rw [Pallas.result_throw] at hthrow
      exact absurd hthrow (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-! ## The queries of the exchange -/

/-- A query of the exchange of the third stage is a query of the stage. -/
theorem mem_queries_pallasReduction_of_asked {key : Key} {O : blake3.Tables}
    {publicInputs : List (List Fp)} {proof : Proof} {t : Transcript} {x : blake3.Query}
    (hx : x ∈ asked (Pallas.reduce key.relation
        ((key.relation.batch publicInputs t).runTables O).1) O
      (Pallas.startOf key proof ((key.relation.batch publicInputs t).runTables O).2)) :
    x ∈ (key.pallasReduction publicInputs proof t).queries O := by
  unfold Key.pallasReduction
  rw [queries_bind]
  dsimp only
  rw [queries_bind]
  exact List.mem_append_right _ (List.mem_append_left _ hx)

/-- **A query of the exchange of an accepted run is a query of the game.** -/
theorem mem_queries_game_of_reduce {key : Key} {A : Adversary} {O : blake3.Tables}
    {s : Stages} (hrun : s.Run O key (A.runTables O).1 (A.runTables O).2) {x : blake3.Query}
    (hx : x ∈ asked (Pallas.reduce key.relation
        ((key.relation.batch (A.runTables O).1 s.start).runTables O).1) O
      (Pallas.startOf key s.proof
        ((key.relation.batch (A.runTables O).1 s.start).runTables O).2)) :
    x ∈ (game key A).queries O := by
  refine mem_queries_game key A O ?_
  rw [hrun.queries_verify]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_queries_pallasReduction_of_asked hx)))))

/-! ## The start of the exchange -/

/-- The transcript that the exchange starts with has the context of the verifier's start, and
a history that starts with that one's. -/
theorem grows_startOf (key : Key) (O : blake3.Tables) (publicInputs : List (List Fp))
    (proof : Proof) (start : Transcript) :
    (Pallas.startOf key proof
        ((key.relation.batch publicInputs start).runTables O).2).transcript.context
      = start.context
      ∧ start.history <+: (Pallas.startOf key proof
        ((key.relation.batch publicInputs start).runTables O).2).transcript.history := by
  constructor
  · change (Transcript.absorb _ _).context = _
    rw [transcript_batch]
    exact context_afterChallenges _ _
  · change _ <+: (Transcript.absorb _ _).history
    rw [transcript_batch, Transcript.history_absorb, history_afterChallenges, List.append_assoc]
    exact List.prefix_append _ _

/-- **The transcript that the exchange starts with fixes the batch.** Take two accepted starts
of the verifier for one key, against any oracles and on any proofs. If the histories of the
transcripts that the third stage's exchange starts with are prefixes of one list, then the
public inputs, the verifier's start and the batch of the equations are the same. -/
theorem pallasStart_recorded {key : Key} {O O' : blake3.Tables}
    {publicInputs publicInputs' : List (List Fp)} {proof proof' : Proof}
    {start start' : Transcript}
    (hstart : (Verifier.start key.header publicInputs proof).runTables O = some start)
    (hstart' : (Verifier.start key.header publicInputs' proof').runTables O' = some start')
    {whole : List Transcript.Entry}
    (h : (Pallas.startOf key proof
      ((key.relation.batch publicInputs start).runTables O).2).transcript.history <+: whole)
    (h' : (Pallas.startOf key proof'
      ((key.relation.batch publicInputs' start').runTables O').2).transcript.history
        <+: whole) :
    publicInputs = publicInputs' ∧ start = start'
      ∧ (key.relation.batch publicInputs start).runTables O
        = (key.relation.batch publicInputs' start').runTables O' := by
  have hbatch : (afterChallenges start
      (challengeBlocks O start (arity key.relation.equations.size))).history <+: whole := by
    rw [← transcript_batch O key.relation publicInputs start]
    exact (List.prefix_append _ _).trans h
  have hbatch' : (afterChallenges start'
      (challengeBlocks O' start' (arity key.relation.equations.size))).history <+: whole := by
    rw [← transcript_batch O' key.relation publicInputs' start']
    exact (List.prefix_append _ _).trans h'
  have hfirst : start.history <+: whole := by
    refine List.IsPrefix.trans ?_ hbatch
    rw [history_afterChallenges]
    exact List.prefix_append _ _
  have hfirst' : start'.history <+: whole := by
    refine List.IsPrefix.trans ?_ hbatch'
    rw [history_afterChallenges]
    exact List.prefix_append _ _
  obtain ⟨rfl, rfl⟩ := start_eq_of_prefixes hstart hstart' hfirst hfirst'
  have hblocks := blocks_eq_of_prefixes
    ((length_challengeBlocks O start _).trans (length_challengeBlocks O' start _).symm)
    hbatch hbatch'
  exact ⟨rfl, rfl, batch_eq_of_blocks key.relation publicInputs start hblocks⟩

/-! ## The datum at a state -/

/-- What the set of a challenge of the exchange depends on, besides the committed message: the
batch of the equations, what the part of the exchange before the challenge returned, and the
forms that it collected. -/
structure PallasData (α : Type) where
  /-- The batch of the equations. -/
  batch : Pallas.Batch
  /-- What the part of the exchange before the challenge returned. -/
  result : α
  /-- The forms that have to be zero, as the part of the exchange left them. -/
  checks : Array Pallas.Affine

/-- **The datum `d` is at the state `s`**: against some oracles, from an accepted start of the
verifier on some public inputs and some proof, the part `step` of the third stage's exchange
accepted, for the batch of the equations of `d`, and returned the result and left the forms of
`d`, and `s` is the transcript that it left with `k` more entries. -/
def PallasAt {α : Type} (key : Key) (step : Pallas.Batch → Pallas.Step α) (k : ℕ)
    (s : Transcript) (d : PallasData α) : Prop :=
  ∃ (O : blake3.Tables) (publicInputs : List (List Fp)) (proof : Proof) (start : Transcript)
    (mid : Exchange) (entries : List Transcript.Entry),
    (Verifier.start key.header publicInputs proof).runTables O = some start
      ∧ (step ((key.relation.batch publicInputs start).runTables O).1).result O
          (Pallas.startOf key proof ((key.relation.batch publicInputs start).runTables O).2)
        = .ok (d.result, mid)
      ∧ entries.length = k
      ∧ s = ⟨mid.transcript.context, mid.transcript.history ++ entries⟩
      ∧ d.batch = ((key.relation.batch publicInputs start).runTables O).1
      ∧ d.checks = mid.checks

/-- **A state has one datum**, for a part of the exchange that the transcript records: the
transcript fixes the batch of the equations, and then what the part read and sampled. -/
theorem PallasAt.unique {α : Type} {key : Key} {step : Pallas.Batch → Pallas.Step α}
    (hstep : ∀ batch, pallasFrame.Recorded (step batch)) {k : ℕ} {s : Transcript}
    {d d' : PallasData α} (h : PallasAt key step k s d) (h' : PallasAt key step k s d') :
    d = d' := by
  obtain ⟨O, publicInputs, proof, start, mid, entries, hstart, hrun, hlength, rfl, hbatch,
    hchecks⟩ := h
  obtain ⟨O', publicInputs', proof', start', mid', entries', hstart', hrun', hlength', hstate,
    hbatch', hchecks'⟩ := h'
  have hhistory : mid.transcript.history ++ entries = mid'.transcript.history ++ entries' :=
    congrArg Transcript.history hstate
  have hsame : mid.transcript.history = mid'.transcript.history :=
    (List.append_inj' hhistory (hlength.trans hlength'.symm)).1
  have hmid : (pallasFrame.transcript mid).history <+: mid.transcript.history :=
    List.prefix_refl _
  have hmid' : (pallasFrame.transcript mid').history <+: mid.transcript.history := by
    rw [hsame]
    exact List.prefix_refl _
  obtain ⟨rfl, rfl, hsameBatch⟩ := pallasStart_recorded hstart hstart'
    (((hstep _).grows O _ _ mid hrun).2.trans hmid)
    (((hstep _).grows O' _ _ mid' hrun').2.trans hmid')
  rw [← hsameBatch] at hrun' hbatch'
  have hagree : pallasFrame.Agree
      (Pallas.startOf key proof ((key.relation.batch publicInputs start).runTables O).2)
      (Pallas.startOf key proof' ((key.relation.batch publicInputs start).runTables O).2) :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hresult, hends⟩ := (hstep _).same.of_prefixes hagree hrun hrun' hmid hmid'
  obtain ⟨batch, result, checks⟩ := d
  obtain ⟨batch', result', checks'⟩ := d'
  dsimp only at hbatch hchecks hbatch' hchecks' hresult
  rw [hbatch, hbatch', hchecks, hchecks', hresult, hends.2.2.2.2]

/-! ## The sets and the class of a part of the exchange -/

/-- **The sets of a challenge of the exchange**, for the state that it is sampled from and the
log before its query: the elements in the set that `S` gives the datum at the state and the
bits that `bits` reads from the log and the state. -/
def pallasSets {α : Type} (key : Key) (step : Pallas.Batch → Pallas.Step α) (k : ℕ)
    (S : (ℕ → Bool) → PallasData α → Set Fp) (bits : blake3.Log → Transcript → ℕ → Bool)
    (log : blake3.Log) (s : Transcript) : Set Fp :=
  {c | ∃ d : PallasData α, PallasAt key step k s d ∧ c ∈ S (bits log s) d}

/-- The sets of a challenge of the exchange have at most `n` elements, if the transcript
records the part before it and the set of a datum at a state has at most `n`. -/
theorem ncard_pallasSets_le {α : Type} {key : Key} {step : Pallas.Batch → Pallas.Step α}
    (hstep : ∀ batch, pallasFrame.Recorded (step batch)) {k : ℕ}
    {S : (ℕ → Bool) → PallasData α → Set Fp} {n : ℕ}
    (hcard : ∀ bits s d, PallasAt key step k s d → (S bits d).ncard ≤ n)
    (bits : blake3.Log → Transcript → ℕ → Bool) (log : blake3.Log) (s : Transcript) :
    (pallasSets key step k S bits log s).ncard ≤ n :=
  ncard_setOf_exists_le (P := PallasAt key step k s)
    (fun d d' h h' => by rw [PallasAt.unique hstep h h']) fun d hd => hcard _ s d hd

/-- **The class of a challenge of the exchange**, with sets of at most `n` elements. -/
def pallasWay {α : Type} (key : Key) (step : Pallas.Batch → Pallas.Step α) (k : ℕ)
    (S : (ℕ → Bool) → PallasData α → Set Fp) (bits : blake3.Log → Transcript → ℕ → Bool)
    (n : ℕ) : Way :=
  Way.ofPallasStates (pallasSets key step k S bits) n

/-- **The chance of a class of the exchange.** If the transcript records the part before the
challenge, and the set of a datum at a state has at most `n` elements, a computation with
`q i` queries to each oracle `i` goes wrong that way with probability at most the number of
its queries times the term `Term.pallas n`. -/
theorem pallasWay_le {α β : Type} {key : Key} {step : Pallas.Batch → Pallas.Step α}
    (hstep : ∀ batch, pallasFrame.Recorded (step batch)) {k : ℕ}
    {S : (ℕ → Bool) → PallasData α → Set Fp} {n : ℕ}
    (hcard : ∀ bits s d, PallasAt key step k s d → (S bits d).ncard ≤ n)
    (bits : blake3.Log → Transcript → ℕ → Bool) {G : Blake3Comp β} {q : Blake3Oracle → ℕ}
    (hq : G.QueryBound q) :
    (G.runRandom []).toOuterMeasure {y | (pallasWay key step k S bits n).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (Term.pallas n).error) :=
  Way.ofPallasStates_le (ncard_pallasSets_le hstep hcard bits) hq

/-! ## A state of an accepted run -/

/-- **A state of the third stage is valid and holds the proof's commitment**: a state with the
context of the verifier's start, whose history starts with that one's and is a start of the
history that the third stage leaves. -/
theorem state_of_pallas {key : Key} {O : blake3.Tables} {publicInputs : List (List Fp)}
    {bytes : List UInt8} {s : Stages} (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Run O key publicInputs bytes) {t : Transcript}
    (hcontext : t.context = s.start.context) (hfrom : s.start.history <+: t.history)
    (hto : t.history <+: s.pallas.transcript.history) : t.Valid ∧ HoldsProof s.proof t := by
  constructor
  · exact valid_of_prefix hto (valid_of_pallasReduction hdomain hrun.starts hrun.pallas)
  · obtain ⟨seed, hcircuit, -, -⟩ := Verifier.history_of_start hrun.starts
    obtain ⟨rest, hrest⟩ := hfrom
    obtain ⟨context, history⟩ := t
    dsimp only at hcontext hrest
    rw [hcontext, hcircuit, ← hrest]
    exact holdsProof_circuit hrun.starts rest

variable {key : Key} {A : Adversary}

/-- **A challenge of the exchange in its set makes the run go wrong.** In an accepted run,
take a part of the exchange that the transcript records, which accepted and left the exchange
`mid`, and a state `t` that is the transcript of `mid` with `k` more entries, from which the
exchange samples. If the challenge that the answer gives is in the set of what the part
returned, for the bits of the committed message of the run, then *either* the log of the game
that asks for the binding points first is bad in the class, *or* one of the eight events of
two queries happened. -/
theorem pallas_breaks (P : KeyParts key) {O : blake3.Tables} {s : Stages}
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Run O key (A.runTables O).1 (A.runTables O).2) {α : Type}
    {step : Pallas.Batch → Pallas.Step α} (hstep : ∀ batch, pallasFrame.Recorded (step batch))
    {a : α} {mid : Exchange}
    (hprefix : (step ((key.relation.batch (A.runTables O).1 s.start).runTables O).1).result O
        (Pallas.startOf key s.proof
          ((key.relation.batch (A.runTables O).1 s.start).runTables O).2)
      = .ok (a, mid))
    {entries : List Transcript.Entry} {t : Transcript}
    (ht : t = ⟨mid.transcript.context, mid.transcript.history ++ entries⟩)
    (hto : t.history <+: s.pallas.transcript.history)
    (hasked : (⟨.transcript, t.sampleQuery 64⟩ : blake3.Query)
      ∈ asked (Pallas.reduce key.relation
          ((key.relation.batch (A.runTables O).1 s.start).runTables O).1) O
        (Pallas.startOf key s.proof
          ((key.relation.batch (A.runTables O).1 s.start).runTables O).2))
    {S : (ℕ → Bool) → PallasData α → Set Fp} (n : ℕ)
    (hmem : pallasOfBlock (O .transcript (t.sampleQuery 64))
      ∈ S (bitsOfMessage P (messageOfRun key A O))
        ⟨((key.relation.batch (A.runTables O).1 s.start).runTables O).1, a, mid.checks⟩) :
    (pallasWay key step entries.length S (bitsAt key P) n).Bad (logOf key A O)
      ∨ ∃ B ∈ pairEvents, B (logOf key A O) := by
  obtain ⟨hcontext, hgrows⟩ := (hstep _).grows O _ _ mid hprefix
  obtain ⟨hstartContext, hstartGrows⟩ := grows_startOf key O (A.runTables O).1 s.proof s.start
  have hfrom : s.start.history <+: t.history := by
    rw [ht]
    exact (hstartGrows.trans hgrows).trans (List.prefix_append _ _)
  obtain ⟨hvalid, hholds⟩ := state_of_pallas hdomain hrun
    (by rw [ht]; exact hcontext.trans hstartContext) hfrom hto
  have hquery := mem_queries_game_of_reduce hrun hasked
  rcases reading_or_pair P.policy_eq hrun.decodes hvalid (len := 64) (by norm_num) hholds
    hquery with hread | hpair
  · refine .inl (Way.ofStates_bad (pointsFirst key A) O hvalid
      (mem_queries_pointsFirst key A O hquery) fun after before hlog => ?_)
    refine ⟨⟨((key.relation.batch (A.runTables O).1 s.start).runTables O).1, a, mid.checks⟩,
      ⟨O, (A.runTables O).1, s.proof, s.start, mid, entries, hrun.starts, hprefix, rfl, ht,
        rfl, rfl⟩, ?_⟩
    change _ ∈ S (bitsOfMessage P (messageAt key before t)) _
    rw [hread after before hlog]
    exact hmem
  · exact .inr hpair

end PQZcash.Hinoki.Composition
