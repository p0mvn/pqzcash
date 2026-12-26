import PQZcash.Hinoki.Soundness.Composition.Verifier.Pairs
import PQZcash.Hinoki.Soundness.Composition.Verifier.Steps
import PQZcash.Hinoki.Soundness.Composition.Verifier.Terms

/-!
# The composition for Hinoki's verifier

One bound for `Key.verify`: an adversary gets the verifier of a key to accept public inputs for
which the statement holds of no message with probability at most
`epsilon budget (terms key) (pairs + extra)`, under hypotheses that are named, where `extra`
counts the events of two queries that the ties add to the eight of `pairs`. The statement is
that the equations of the compiled circuit hold of the slots that the message's bits give, with
the public inputs, and that the gates and the bindings of the key's binary circuit hold of the
bits (`relationOf`).

## How it is put together

* `KeyParts key` is what the stages take from a key: the layout of the BitZ reduction, the
  setup of the ring switch, and the policy of the opening.
* The committed message is `Beep.Join.messageOfBytes`, read from the log of the game that asks
  for the binding points first (`pointsFirst`) and from the bytes of the proof. The four claims
  (`pallasHolds`, `bitSumcheckHolds`, `bitzHolds`, `packedHolds`) are those of the stages of an
  accepted run, of that message.
* `Tied key A P` is what is not proved: the ties. It has the classes, one way of going wrong
  for each term of `terms key`, the bound on the chance of each, and for each stage that a
  challenge in its set (`PallasWrong`, `BitSumcheckWrong`, `BitzWrong`, `RingSwitchWrong`) makes
  the log bad in a class or is an event of two queries. For the opening it has the stage's
  lemma for the game, under the round-by-round soundness of the policy. The ties may add
  events of two queries of their own (`Tied.extra`), each with the chance of one: the opening
  needs one for the root of its second level.
* `reductions` is `ReductionsAsking` for the verifier: the lemmas of the third to the sixth
  stage are proved from the stages' own lemmas (`Verifier/Steps.lean`) and the ties, and the
  events of two queries are the eight of `pairEvents`, with their proved bounds.
* `verify_soundness_prob_le` is the bound.

## The hypotheses

Named, and not proved here:

* `Tied key A P`: the ties of every stage. The tie of the point that batches the equations is
  proved (`PQZcash/Hinoki/Soundness/Composition/Verifier/Point.lean`), and is not yet used to
  fill its part of `Tied.pallas`.
* `Beep.RoundByRound P.policy`, the round-by-round soundness of the opening.
* `RingSwitch.Packing.IsDual` of the verifier's dual basis.
* `Bitz.TakesOnlyPrimes`, the test of primality.
* Three conditions on the key: the slots are among the bits that the bit sumcheck counts
  (`Bitz.Bridge.SlotsCounted`), every product has a form (`Pallas.ProductsHaveForms`), and the
  first equation of each query of a point selection is even (`Pallas.Lookup.EvenEquations`).
  That the indices of the relation are in range is what `Relation.parse` checks.

## The budget

`q i` bounds the queries of the game, the adversary's and the verifier's, to each oracle `i`.
The budget of the formula is `∑ i, q i + 2 * q .transcript`: the game that asks for the binding
points first asks two more queries for each query to the transcript oracle.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open scoped ENNReal NNReal NNRat

/-! ## What the stages take from a key -/

/-- **What the stages take from a key**: the layout of the BitZ reduction, the setup of the
binary circuit and the ring switch, and the policy of the opening. A key without one of them
accepts nothing. -/
structure KeyParts (key : Key) where
  /-- The layout of the BitZ reduction. -/
  layout : BitzLayout
  /-- The setup of the binary circuit and the ring switch. -/
  setup : RingSwitch.Setup
  /-- The policy of the opening. -/
  policy : Beep.Policy
  /-- The layout is the key's. -/
  layout_eq : key.bitz? = some layout
  /-- The setup is the key's. -/
  setup_eq : key.ringSwitchSetup? = some setup
  /-- The policy is the key's. -/
  policy_eq : key.policy? = some policy

variable {key : Key} {A : Adversary}

/-! ## The message, the statement and the claims -/

/-- The bits of a message, as the BitZ reduction and the stages before it read them. -/
def bitsOfMessage (P : KeyParts key) (message : List F128) : ℕ → Bool :=
  RingSwitch.Join.bitOf P.layout.endWord message

/-- **The statement holds of a message**: the equations of the key's compiled circuit hold of
the values that the bits of the message give the slots, with the public inputs, and the gates
and the bindings of the key's binary circuit hold of the bits. -/
def relationOf (key : Key) (P : KeyParts key) (publicInputs : List (List Fp))
    (message : List F128) : Prop :=
  Pallas.EquationsHold key.relation publicInputs
      (Bitz.Join.slotValues key.relation (bitsOfMessage P message))
    ∧ RingSwitch.Join.BinaryHolds P.setup.circuit P.layout.endWord message

/-- The packed claim that the ring switch leaves holds of the message, for the stages of an
accepted run against `O`. -/
def packedHolds (key : Key) (A : Adversary) (O : blake3.Tables) (message : List F128) : Prop :=
  ∀ s : Stages, s.Run O key (A.runTables O).1 (A.runTables O).2 →
    RingSwitch.Packing.PackedHolds s.switched.packed.weights s.switched.packed.target message

/-- The claim that the BitZ reduction leaves holds of the message, and the binary circuit holds
of its bits. -/
def bitzHolds (key : Key) (A : Adversary) (P : KeyParts key) (O : blake3.Tables)
    (message : List F128) : Prop :=
  ∀ s : Stages, s.Run O key (A.runTables O).1 (A.runTables O).2 →
    RingSwitch.Join.BitzHolds P.layout s.reduction.claim message
      ∧ RingSwitch.Join.BinaryHolds P.setup.circuit P.layout.endWord message

/-- What the BitZ reduction establishes about the bit sumcheck holds of the message, and the
binary circuit holds of its bits. -/
def bitSumcheckHolds (key : Key) (A : Adversary) (P : KeyParts key) (O : blake3.Tables)
    (message : List F128) : Prop :=
  ∀ s : Stages, s.Run O key (A.runTables O).1 (A.runTables O).2 →
    Bitz.Join.BitSumcheckClaim P.layout s.pallas.claim s.bits.terminal
        s.proof.bits.columns.toList (bitsOfMessage P message)
      ∧ RingSwitch.Join.BinaryHolds P.setup.circuit P.layout.endWord message

/-- The claim that the masked Pallas reduction leaves holds of the message, and the binary
circuit holds of its bits. -/
def pallasHolds (key : Key) (A : Adversary) (P : KeyParts key) (O : blake3.Tables)
    (message : List F128) : Prop :=
  ∀ s : Stages, s.Run O key (A.runTables O).1 (A.runTables O).2 →
    Bitz.Join.PallasClaim key.relation P.layout s.pallas (bitsOfMessage P message)
      ∧ RingSwitch.Join.BinaryHolds P.setup.circuit P.layout.endWord message

/-- The log of the game that asks for the binding points first, against fixed oracles. -/
noncomputable def logOf (key : Key) (A : Adversary) (O : blake3.Tables) : blake3.Log :=
  (pointsFirst key A).logFrom O []

/-- The committed message of a run against fixed oracles: the message of the bytes that the
adversary output, by the log of the game that asks for the binding points first. -/
noncomputable def messageOfRun (key : Key) (A : Adversary) (O : blake3.Tables) : List F128 :=
  Beep.Join.messageOfBytes key (logOf key A O) (A.runTables O).2

/-! ## The ties -/

/-- **The ties of the verifier's challenges**, for a key and an adversary: what the composition
takes that is not proved here.

`ways` are the classes, one for each term of `terms key`, and `le` bounds the chance of each in
the game that asks for the binding points first. `extra` are the events of two queries that
the ties need beyond the eight of `pairEvents`, each with the chance of one. For each stage
from the third to the sixth, a challenge of the stage in its set, for the committed message of
the run, makes the log bad in a class, or is an event of two queries. For the opening, the
stage's lemma for the game is taken, under the round-by-round soundness of the policy. -/
structure Tied (key : Key) (A : Adversary) (P : KeyParts key) where
  /-- The classes of challenges, each a way for a run to go wrong. -/
  ways : List Way
  /-- The terms of the classes are the terms of the verifier's error for the key. -/
  terms_eq : ways.map Way.term = terms key
  /-- The chance of a class is at most the number of queries times its term. -/
  le : ∀ w ∈ ways, ∀ {q : Blake3Oracle → ℕ}, (pointsFirst key A).QueryBound q →
    ((pointsFirst key A).runRandom []).toOuterMeasure {y | w.Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * w.term.error)
  /-- The events of two queries that the ties add to the eight of `pairEvents`. -/
  extra : List (blake3.Log → Prop)
  /-- The chance of an added event is at most that of two answers that agree. -/
  extra_le : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (pointsFirst key A).QueryBound q →
    ((pointsFirst key A).runRandom []).toOuterMeasure {y | B y.2}
      ≤ bound (pairError (∑ i, q i))
  /-- The third stage: a challenge in its set makes the run go wrong. -/
  pallas : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 →
    PallasWrong key O (A.runTables O).1 s.proof s.start s.pallas
        (Bitz.Join.slotValues key.relation (bitsOfMessage P (messageOfRun key A O)))
        (Bitz.Bridge.pallasPad P.layout (bitsOfMessage P (messageOfRun key A O))) →
      Breaks ways (pairEvents ++ extra) (logOf key A O)
  /-- The fourth stage. -/
  bitSumcheck : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 →
    BitSumcheckWrong key P.layout O s (bitsOfMessage P (messageOfRun key A O)) →
      Breaks ways (pairEvents ++ extra) (logOf key A O)
  /-- The fifth stage. -/
  bitz : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 →
    BitzWrong P.layout s (bitsOfMessage P (messageOfRun key A O))
        (RingSwitch.Packing.masksOf P.layout.endWord
          (RingSwitch.Packing.wordOf (messageOfRun key A O))) →
      Breaks ways (pairEvents ++ extra) (logOf key A O)
  /-- The sixth stage. -/
  ringSwitch : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 →
    RingSwitchWrong key P.setup O s (messageOfRun key A O) →
      Breaks ways (pairEvents ++ extra) (logOf key A O)
  /-- The opening: under the round-by-round soundness of the policy, when the verifier accepts,
  the packed claim holds of the committed message, or the run went wrong. -/
  opening : Beep.RoundByRound P.policy → ∀ O : blake3.Tables, Accepts key A O →
    packedHolds key A O (messageOfRun key A O) ∨ Breaks ways (pairEvents ++ extra) (logOf key A O)

/-! ## The reductions of the verifier -/

/-- **The reductions of Hinoki's verifier**, in the game that asks for the binding points
first: `ReductionsAsking` for a key, with the committed message of the opening, the stages'
claims, the classes of the ties, and the eight events of two queries with those that the ties
add. The budget is the game's queries, and two more for each of its queries to the transcript
oracle. -/
noncomputable def reductions (P : KeyParts key) (T : Tied key A P)
    (hdual : RingSwitch.Packing.IsDual (RingSwitch.dualBasis (· * ·)))
    (htest : Bitz.TakesOnlyPrimes)
    (hslots : Bitz.Bridge.SlotsCounted key.relation P.layout.grid.logBits fun a =>
      a < P.layout.firstBit ∧ a / P.layout.grid.rows < P.layout.activeColumns)
    (hforms : Pallas.ProductsHaveForms key.relation) (hrange : key.relation.inRange = true)
    (heven : ∀ selection ∈ key.relation.selections.toList, Pallas.Lookup.EvenEquations selection)
    (hyp : Beep.RoundByRound P.policy) {q : Blake3Oracle → ℕ}
    (hq : (game key A).QueryBound q) :
    ReductionsAsking (bindingPre key) key A ((∑ i, q i) + 2 * q .transcript) (List F128) where
  committed log out := Beep.Join.messageOfBytes key log out.2
  relation := relationOf key P
  pallasClaim := pallasHolds key A P
  bitSumcheckClaim := bitSumcheckHolds key A P
  bitzClaim := bitzHolds key A P
  packedClaim := packedHolds key A
  classes := T.ways
  pairs := pairEvents ++ T.extra
  classes_le w hw := by
    have h := T.le w hw (queryBound_pointsFirst hq)
    rwa [sum_pointsFirst_budget] at h
  pairs_le B hB := by
    rcases List.mem_append.mp hB with hB | hB
    · exact pairEvents_le (queryBound_pointsFirst hq) (le_of_eq (sum_pointsFirst_budget q)) B hB
    · have h := T.extra_le B hB (queryBound_pointsFirst hq)
      rwa [sum_pointsFirst_budget] at h
  pallas O haccepts hclaim := by
    obtain ⟨s, -, -, hrun, -⟩ := stages_of_verify haccepts
    obtain ⟨hpallas, hbinary⟩ := hclaim s hrun
    rcases equationsHold_or_pallasWrong hrun.pallas hforms hrange heven _ _
        (fun i hi => Bitz.Join.slotValues_of_le key.relation _ hi) hpallas with heq | hwrong
    · exact .inl ⟨heq, hbinary⟩
    · exact .inr (T.pallas O s hrun hwrong)
  bitSumcheck O haccepts hclaim := by
    by_cases hbreaks : Breaks T.ways (pairEvents ++ T.extra) (logOf key A O)
    · exact .inr hbreaks
    · refine .inl fun s hrun => ?_
      obtain ⟨hfourth, hbinary⟩ := hclaim s hrun
      rcases pallasClaim_or_wrong hrun P.layout_eq hslots _ hfourth with h | hwrong
      · exact ⟨h, hbinary⟩
      · exact absurd (T.bitSumcheck O s hrun hwrong) hbreaks
  bitz O haccepts hclaim := by
    by_cases hbreaks : Breaks T.ways (pairEvents ++ T.extra) (logOf key A O)
    · exact .inr hbreaks
    · refine .inl fun s hrun => ?_
      obtain ⟨hbitz, hbinary⟩ := hclaim s hrun
      rcases bitSumcheckClaim_or_wrong htest hrun P.layout_eq hbitz with h | hwrong
      · exact ⟨h, hbinary⟩
      · exact absurd (T.bitz O s hrun hwrong) hbreaks
  ringSwitch O haccepts hclaim := by
    by_cases hbreaks : Breaks T.ways (pairEvents ++ T.extra) (logOf key A O)
    · exact .inr hbreaks
    · refine .inl fun s hrun => ?_
      rcases bitzHolds_or_wrong hdual hrun P.layout_eq P.setup_eq (hclaim s hrun) with
        h | hwrong
      · exact h
      · exact absurd (T.ringSwitch O s hrun hwrong) hbreaks
  opening O haccepts := T.opening hyp O haccepts

/-- **Soundness of Hinoki's verifier, under the named hypotheses.** Let the game of an
adversary and the verifier of a key ask at most `q i` queries to each oracle `i`. Then the
adversary gets the verifier to accept public inputs for which the statement holds of no
message with probability at most `epsilon budget (terms key) (pairs + T.extra.length)`, where
the budget is `∑ i, q i + 2 * q .transcript` and `T.extra` are the events of two queries that
the ties add to the eight of `pairs`.

The hypotheses that are not proved: the ties of the challenges (`Tied`), the round-by-round
soundness of the opening, that the dual basis is dual, that the test of primality takes only
primes, and three conditions on the key. -/
theorem verify_soundness_prob_le (P : KeyParts key) (T : Tied key A P)
    (hdual : RingSwitch.Packing.IsDual (RingSwitch.dualBasis (· * ·)))
    (htest : Bitz.TakesOnlyPrimes)
    (hslots : Bitz.Bridge.SlotsCounted key.relation P.layout.grid.logBits fun a =>
      a < P.layout.firstBit ∧ a / P.layout.grid.rows < P.layout.activeColumns)
    (hforms : Pallas.ProductsHaveForms key.relation) (hrange : key.relation.inRange = true)
    (heven : ∀ selection ∈ key.relation.selections.toList, Pallas.Lookup.EvenEquations selection)
    (hyp : Beep.RoundByRound P.policy) {q : Blake3Oracle → ℕ}
    (hq : (game key A).QueryBound q) :
    ((game key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ bound (epsilon ((∑ i, q i) + 2 * q .transcript) (terms key)
        (pairs + T.extra.length)) := by
  have h := (reductions P T hdual htest hslots hforms hrange heven hyp hq).soundness_prob_le
  have hterms : (reductions P T hdual htest hslots hforms hrange heven hyp hq).classes.map
      Way.term = terms key := T.terms_eq
  have hpairs : (reductions P T hdual htest hslots hforms hrange heven hyp hq).pairs.length
      = pairs + T.extra.length := by
    change (pairEvents ++ T.extra).length = _
    rw [List.length_append, length_pairEvents]
    rfl
  rw [hterms, hpairs] at h
  exact h

end PQZcash.Hinoki.Composition
