import PQZcash.Hinoki.Soundness.Composition.Work
import PQZcash.Hinoki.Soundness.Join.Opening.Stable

/-!
# The Merkle events of the opening, as events of a log

The opening's step ends with an unstable extraction as one of its ways to go wrong
(`Beep.Join.Unstable`): a later query changed the word that a root commits to. That is stated
for a log cut in two, and for a root. The composition counts events of the whole log of a run.
This file gives five such events, bounds the chance of each by the term of a pair event, and
proves that an unstable extraction is one of them.

## The events

* `LeafCollision` and `NodeCollision`: two queries to the oracle of the salted leaves, or to
  the oracle of the inner nodes, have the same answer.
* `LeftHit` and `RightHit`: the answer to a query of a Merkle oracle is the left half, or the
  right half, of the input of an earlier query to the node oracle. So a hash came out as a
  child that a node was hashed with before.
* `RootHit offset`: the answer to a query of a Merkle oracle is the root that an earlier query
  to the transcript oracle holds (`rootOf`).

## The root that a transcript query holds

A root is in no Merkle query: it is what the last node hashes to. A log knows a root from a
transcript that absorbed it. `rootOf offset x` reads 32 bytes of the input of a transcript
query `x`, at a fixed place for each context:

* for the transcript of the witness binding, after the first 9 bytes. That transcript absorbs
  the root of the proof first, and 9 bytes frame a message (`rootOf_binding`);
* for the opening's transcript, after `offset` bytes. The opening absorbs the root of its
  second level after its first level's folds. `rootOf_opening` says that a state which
  absorbed a root after messages of `offset - 9` bytes holds it, in the query of a sample and
  in the query of a digest.

A query holds one root at most, so a log of `n` queries knows `n` roots at most.

## The chances

Each event has probability at most `C(budget, 2) / 2 ^ 256` for a computation with `budget`
queries: `leafCollision_prob_le`, `nodeCollision_prob_le`, `leftHit_prob_le`,
`rightHit_prob_le` and `rootHit_prob_le`. The two collisions are the birthday bound. For the
other three, an answer is one of 32 bytes, and it has to be one of at most as many digests as
the log has entries (`hits_prob_le_choose`).

## What is proved, and what is not

Proved: the five bounds, for every computation with a budget, and `bad_of_unstable`: for a log
whose first query after `old` holds the root, an unstable extraction from `old` is one of the
five events.

Not proved here: that the log of a run has such a query for each of the opening's two roots.
For the root of the proof it is the first query that touches the block of the binding points.
For the root of the second level it has to be the first query of the opening's transcript
after that root was absorbed, and `offset` the number of bytes of the opening's messages before
it.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle
open Beep (fixedDigests digestTargets halves halvesList answersOf mem_answersOf Hit digestOf)
open Beep.Join (Unstable)
open scoped ENNReal

/-! ## Answers among as many targets as the log has entries -/

section Oracle

variable {ι : Type*} {spec : OracleSpec ι} [DecidableEq ι] [Fintype ι]
  [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]
  {α : Type*}

/-- **The cost of a query whose bad answers grow with the log.** Suppose that an answer is bad
with probability at most `c` for each entry of the log before it. Then a run with a budget gets
a bad answer with probability at most `c` times the sum, over its queries, of the number of
entries before. This is `hits_prob_le` with the entries of every oracle counted together. -/
theorem hits_prob_le_of_length
    {bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)} {c : ℝ≥0∞}
    (hbad : ∀ (log : spec.Log) (x : spec.Query),
      (uniform (spec.range x.1)).toOuterMeasure (bad log x) ≤ log.length * c)
    {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q) {log : spec.Log}
    (hlog : ¬log.Hits bad) :
    (A.runRandom log).toOuterMeasure {y | y.2.Hits bad}
      ≤ ∑ n ∈ Finset.range (∑ i, q i), ((log.length + n : ℕ) : ℝ≥0∞) * c := by
  induction hq generalizing log with
  | pure a q =>
    rw [runRandom, PMF.toOuterMeasure_pure_apply, ite_eq_right (by exact hlog)]
    exact zero_le
  | @query i t k q _ ih =>
    have hupdate : Function.update q i (q i + 1) = fun j => q j + if j = i then 1 else 0 := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    have hsum : ∑ j, Function.update q i (q i + 1) j = (∑ j, q j) + 1 := by
      rw [hupdate, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
      simp
    rw [hsum, runRandom]
    split
    · exact (ih _ hlog).trans
        (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ _)))
    · set U := uniform (spec.range i)
      set B := bad log ⟨i, t⟩
      set rest := ∑ n ∈ Finset.range (∑ j, q j), ((log.length + 1 + n : ℕ) : ℝ≥0∞) * c
      have hstep (r : spec.range i) :
          U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).toOuterMeasure {y | y.2.Hits bad}
            ≤ B.indicator U r + U r * rest := by
        by_cases hr : r ∈ B
        · rw [Set.indicator_of_mem hr]
          refine le_add_right (mul_le_of_le_one_right' ?_)
          exact (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans
            ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le
        · rw [Set.indicator_of_notMem hr, zero_add]
          gcongr
          simpa only [List.length_cons] using
            ih r (log := ⟨⟨i, t⟩, r⟩ :: log) (not_or.mpr ⟨hr, hlog⟩)
      calc (U.bind _).toOuterMeasure _
          = ∑' r, U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).toOuterMeasure _ :=
            PMF.toOuterMeasure_bind_apply ..
        _ ≤ ∑' r, (B.indicator U r + U r * rest) := ENNReal.tsum_le_tsum hstep
        _ = U.toOuterMeasure B + rest := by
            rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, U.tsum_coe,
              one_mul]
        _ ≤ log.length * c + rest := by gcongr; exact hbad log ⟨i, t⟩
        _ = _ := by
            rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
            exact congrArg (· + _) (Finset.sum_congr rfl fun n _ => by
              rw [Nat.add_assoc, Nat.add_comm 1 n])

/-- **Answers among as many targets as the log has entries.** If an answer is bad with
probability at most `c` for each entry of the log before it, a run with `q i` queries to each
oracle `i` gets a bad answer with probability at most `C(q, 2) * c`, for `q` the sum of the
`q i`. -/
theorem hits_prob_le_choose
    {bad : (log : spec.Log) → (x : spec.Query) → Set (spec.range x.1)} {c : ℝ≥0∞}
    (hbad : ∀ (log : spec.Log) (x : spec.Query),
      (uniform (spec.range x.1)).toOuterMeasure (bad log x) ≤ log.length * c)
    {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | y.2.Hits bad}
      ≤ ((∑ i, q i).choose 2 : ℝ≥0∞) * c := by
  refine (hits_prob_le_of_length hbad hq (log := []) id).trans_eq ?_
  simp only [List.length_nil, Nat.zero_add]
  rw [← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]

omit [DecidableEq ι] [Fintype ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)] in
/-- The values that a function gives the entries of a log are no more than the entries. -/
theorem ncard_images_le {β : Type*} (f : (Σ x : spec.Query, spec.range x.1) → Option β)
    (log : spec.Log) : {b | ∃ e ∈ log, f e = some b}.ncard ≤ log.length := by
  classical
  have hsub : {b | ∃ e ∈ log, f e = some b} ⊆ ((log.filterMap f).toFinset : Set β) := by
    rintro b ⟨e, he, hb⟩
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨e, he, hb⟩))
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

end Oracle

/-! ## The five events -/

/-- The given digests as bad answers of the two Merkle oracles of the opening, and no answer of
another oracle. -/
def onMerkle (targets : blake3.Log → Set Digest) (log : blake3.Log) :
    (x : blake3.Query) → Set (blake3.range x.1)
  | ⟨.merkleSaltedLeaf, _⟩ => targets log
  | ⟨.merkleNode, _⟩ => targets log
  | _ => ∅

/-- There are `2 ^ 256` digests. -/
theorem card_digest : Fintype.card Digest = 2 ^ 256 := by
  rw [show Fintype.card Digest = 256 ^ 32 from card_vector_uint8 32]
  norm_num

/-- Digests that the entries of the log give, one for an entry at most, are as unlikely as the
log is long, over `2 ^ 256`. -/
theorem uniform_onMerkle_le (f : (Σ x : blake3.Query, blake3.range x.1) → Option Digest)
    (log : blake3.Log) (x : blake3.Query) :
    (uniform (blake3.range x.1)).toOuterMeasure
        (onMerkle (fun log => {r | ∃ e ∈ log, f e = some r}) log x)
      ≤ log.length * ((2 ^ 256 : ℝ≥0∞)⁻¹) := by
  have hdigest : (uniform Digest).toOuterMeasure {r | ∃ e ∈ log, f e = some r}
      ≤ log.length * ((2 ^ 256 : ℝ≥0∞)⁻¹) := by
    rw [uniform_apply_set, card_digest, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
    exact_mod_cast ncard_images_le f log
  obtain ⟨i, input⟩ := x
  cases i
  case merkleSaltedLeaf => exact hdigest
  case merkleNode => exact hdigest
  all_goals
    show (uniform _).toOuterMeasure (∅ : Set _) ≤ _
    rw [MeasureTheory.measure_empty]
    exact zero_le

/-- The left half of the input of a query to the node oracle. -/
def leftOf : blake3.Query → Option Digest
  | ⟨.merkleNode, bytes⟩ => (halves bytes).map (·.1)
  | _ => none

/-- The right half of the input of a query to the node oracle. -/
def rightOf : blake3.Query → Option Digest
  | ⟨.merkleNode, bytes⟩ => (halves bytes).map (·.2)
  | _ => none

/-- The root that an input of the transcript oracle holds: for the transcript of the witness
binding the 32 bytes after the first 9, and for the opening's transcript the 32 bytes after
`offset`. -/
def rootOfInput (offset : ℕ) (input : Context × List UInt8) : Option Digest :=
  match input.1 with
  | .witnessBinding => some (digestOf (input.2.drop 9))
  | .opening => some (digestOf (input.2.drop offset))
  | _ => none

/-- **The root that a query holds**: a query to the transcript oracle from the transcript of
the witness binding or from the opening's holds 32 bytes of its input, and no other query holds
a root. -/
def rootOf (offset : ℕ) : blake3.Query → Option Digest
  | ⟨.transcript, input⟩ => rootOfInput offset input
  | _ => none

/-- Two queries to the oracle of the salted leaves have the same answer. -/
def LeafCollision (log : blake3.Log) : Prop := log.HasCollision .merkleSaltedLeaf

/-- Two queries to the oracle of the inner nodes have the same answer. -/
def NodeCollision (log : blake3.Log) : Prop := log.HasCollision .merkleNode

/-- A Merkle hash came out as the left half of a node that was hashed before. -/
def LeftHit (log : blake3.Log) : Prop :=
  log.Hits (onMerkle fun log => {r | ∃ e ∈ log, leftOf e.1 = some r})

/-- A Merkle hash came out as the right half of a node that was hashed before. -/
def RightHit (log : blake3.Log) : Prop :=
  log.Hits (onMerkle fun log => {r | ∃ e ∈ log, rightOf e.1 = some r})

/-- A Merkle hash came out as the root that an earlier query to the transcript oracle holds. -/
def RootHit (offset : ℕ) (log : blake3.Log) : Prop :=
  log.Hits (onMerkle fun log => {r | ∃ e ∈ log, rootOf offset e.1 = some r})

/-! ## Their chances -/

/-- A collision of an oracle whose answers are digests has the chance of a pair event. -/
theorem collision_prob_le_pairError {α : Type} {G : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : G.QueryBound q) {budget : ℕ} (hbudget : ∑ i, q i ≤ budget) (i : Blake3Oracle)
    (hcard : Fintype.card (blake3.range i) = 2 ^ 256) :
    (G.runRandom []).toOuterMeasure {y | y.2.HasCollision i} ≤ bound (pairError budget) := by
  refine (collision_prob_le hq i).trans ?_
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  exact choose_div_le_pairError
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hbudget)

/-- **Two leaves with the same hash.** A computation with `budget` queries ends with two
queries to the oracle of the salted leaves that have the same answer with probability at most
`C(budget, 2) / 2 ^ 256`. -/
theorem leafCollision_prob_le {α : Type} {G : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : G.QueryBound q) {budget : ℕ} (hbudget : ∑ i, q i ≤ budget) :
    (G.runRandom []).toOuterMeasure {y | LeafCollision y.2} ≤ bound (pairError budget) :=
  collision_prob_le_pairError hq hbudget .merkleSaltedLeaf card_digest

/-- **Two nodes with the same hash.** The same for the oracle of the inner nodes. -/
theorem nodeCollision_prob_le {α : Type} {G : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : G.QueryBound q) {budget : ℕ} (hbudget : ∑ i, q i ≤ budget) :
    (G.runRandom []).toOuterMeasure {y | NodeCollision y.2} ≤ bound (pairError budget) :=
  collision_prob_le_pairError hq hbudget .merkleNode card_digest

/-- A Merkle hash among digests that the entries before it give, one for an entry at most, has
the chance of a pair event. -/
theorem merkleHits_prob_le {α : Type}
    (f : (Σ x : blake3.Query, blake3.range x.1) → Option Digest) {G : Blake3Comp α}
    {q : Blake3Oracle → ℕ} (hq : G.QueryBound q) {budget : ℕ} (hbudget : ∑ i, q i ≤ budget) :
    (G.runRandom []).toOuterMeasure
        {y | y.2.Hits (onMerkle fun log => {r | ∃ e ∈ log, f e = some r})}
      ≤ bound (pairError budget) := by
  refine (hits_prob_le_choose (uniform_onMerkle_le f) hq).trans ?_
  rw [← div_eq_mul_inv]
  exact choose_div_le_pairError hbudget

/-- **A hash that is the left half of an earlier node.** A computation with `budget` queries
gets such an answer with probability at most `C(budget, 2) / 2 ^ 256`. -/
theorem leftHit_prob_le {α : Type} {G : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : G.QueryBound q) {budget : ℕ} (hbudget : ∑ i, q i ≤ budget) :
    (G.runRandom []).toOuterMeasure {y | LeftHit y.2} ≤ bound (pairError budget) :=
  merkleHits_prob_le (fun e => leftOf e.1) hq hbudget

/-- **A hash that is the right half of an earlier node.** -/
theorem rightHit_prob_le {α : Type} {G : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : G.QueryBound q) {budget : ℕ} (hbudget : ∑ i, q i ≤ budget) :
    (G.runRandom []).toOuterMeasure {y | RightHit y.2} ≤ bound (pairError budget) :=
  merkleHits_prob_le (fun e => rightOf e.1) hq hbudget

/-- **A hash that is a root which a transcript absorbed before.** A computation with `budget`
queries gets a Merkle hash that is the root which an earlier query to the transcript oracle
holds with probability at most `C(budget, 2) / 2 ^ 256`, wherever the opening's root is read
from. -/
theorem rootHit_prob_le {α : Type} (offset : ℕ) {G : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : G.QueryBound q) {budget : ℕ} (hbudget : ∑ i, q i ≤ budget) :
    (G.runRandom []).toOuterMeasure {y | RootHit offset y.2} ≤ bound (pairError budget) :=
  merkleHits_prob_le (fun e => rootOf offset e.1) hq hbudget

/-! ## The root that a query holds -/

/-- The digest that 32 bytes are, with more bytes after them. -/
theorem digestOf_append (root : Digest) (rest : List UInt8) :
    digestOf (root.toList ++ rest) = root := by
  refine Vector.ext fun i hi => ?_
  have hlength : i < root.toList.length := by rw [Vector.length_toList]; exact hi
  rw [digestOf, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hlength, List.getElem?_eq_getElem hlength, Option.getD_some,
    Vector.getElem_toList]

/-- The bytes of the history of a transcript that absorbed a root after other messages: those
of the messages before, the 9 bytes that frame the root, the root, and what follows. -/
theorem encode_absorbed_root (pre post : List Transcript.Entry) (root : Digest) :
    ∃ frame rest : List UInt8, frame.length = 9
      ∧ Transcript.encode (pre ++ .absorbed root.toList :: post)
        = Transcript.encode pre ++ (frame ++ (root.toList ++ rest)) := by
  refine ⟨0 :: encodeU64 root.toList.length, Transcript.encode post, by simp [length_encodeU64],
    ?_⟩
  simp [Transcript.encode, Transcript.Entry.bytes, Transcript.Entry.tag,
    Transcript.Entry.payload]

/-- The bytes at a place in a list that has a root there. -/
theorem digestOf_drop {before frame : List UInt8} (root : Digest) (rest : List UInt8) {n : ℕ}
    (hn : before.length + frame.length = n) :
    digestOf ((before ++ (frame ++ (root.toList ++ rest))).drop n) = root := by
  rw [← List.append_assoc, ← hn, ← List.length_append, List.drop_left]
  exact digestOf_append root rest

/-- The 32 bytes of a root that a transcript absorbed, in the bytes of its history and whatever
follows them: they come after the bytes of the messages before and 9 more. -/
theorem digestOf_drop_encode (pre post : List Transcript.Entry) (root : Digest)
    (tail : List UInt8) :
    digestOf ((Transcript.encode (pre ++ .absorbed root.toList :: post) ++ tail).drop
      ((Transcript.encode pre).length + 9)) = root := by
  obtain ⟨frame, rest, hframe, hencode⟩ := encode_absorbed_root pre post root
  rw [hencode, List.append_assoc, List.append_assoc, List.append_assoc]
  exact digestOf_drop root _ (by rw [hframe])

/-- **The transcript of the witness binding holds the root that it absorbed first**, in the
query of a sample. -/
theorem rootOf_binding (offset : ℕ) {s : Transcript} (hcontext : s.context = .witnessBinding)
    {root : Digest} {post : List Transcript.Entry}
    (hhistory : s.history = .absorbed root.toList :: post) (len : ℕ) :
    rootOf offset ⟨.transcript, s.sampleQuery len⟩ = some root := by
  change rootOfInput offset (s.context, Transcript.encode s.history ++ _) = _
  rw [rootOfInput, hcontext, hhistory]
  exact congrArg some (digestOf_drop_encode [] post root _)

/-- **The opening's transcript holds the root that it absorbed** after messages of
`offset - 9` bytes, in the query of a sample and in the query of a digest. -/
theorem rootOf_opening {offset : ℕ} {s : Transcript} (hcontext : s.context = .opening)
    {root : Digest} {pre post : List Transcript.Entry}
    (hhistory : s.history = pre ++ .absorbed root.toList :: post)
    (hoffset : (Transcript.encode pre).length + 9 = offset) (len : ℕ) :
    rootOf offset ⟨.transcript, s.sampleQuery len⟩ = some root
      ∧ rootOf offset ⟨.transcript, s.digestQuery⟩ = some root := by
  constructor
  · change rootOfInput offset (s.context, Transcript.encode s.history ++ _) = _
    rw [rootOfInput, hcontext, hhistory, ← hoffset]
    exact congrArg some (digestOf_drop_encode pre post root _)
  · change rootOfInput offset (s.context, Transcript.encode s.history) = _
    rw [rootOfInput, hcontext, hhistory, ← hoffset]
    have h := digestOf_drop_encode pre post root []
    rw [List.append_nil] at h
    exact congrArg some h

/-! ## An unstable extraction is one of the events -/

/-- A collision among the queries of a log, against functions that gave the log its answers,
is two entries of the log with the same answer. -/
theorem hasCollision_of_collision {O : blake3.Tables} {log : blake3.Log}
    (hlog : ∀ e ∈ log, O e.1.1 e.1.2 = e.2) {i : Blake3Oracle}
    (c : Collision O i log.keys) : log.HasCollision i := by
  obtain ⟨rx, hx⟩ := List.exists_of_mem_keys c.mem_x
  obtain ⟨ry, hy⟩ := List.exists_of_mem_keys c.mem_y
  have hrx : O i c.x = rx := hlog _ hx
  have hry : O i c.y = ry := hlog _ hy
  refine ⟨c.x, c.y, rx, c.ne, hx, ?_⟩
  rw [← hrx, c.eq, hry]
  exact hy

/-- **An unstable extraction is one of the five events.** Take a log whose first query after
`old` holds the root, with the answers of the functions `O`. If the extraction is unstable from
`old` to the whole log, for that root, then two leaves or two nodes of the log collide, or a
Merkle hash of the log is the root, after the query that holds it, or a half of a node that was
hashed before. -/
theorem bad_of_unstable {O : blake3.Tables} {old after : blake3.Log}
    {e : Σ x : blake3.Query, blake3.range x.1} {root : Digest} {offset : ℕ}
    (hroot : rootOf offset e.1 = some root)
    (hlog : ∀ e' ∈ after ++ e :: old, O e'.1.1 e'.1.2 = e'.2)
    (h : Unstable O old (after ++ [e]) root) :
    LeafCollision (after ++ e :: old) ∨ NodeCollision (after ++ e :: old)
      ∨ RootHit offset (after ++ e :: old) ∨ LeftHit (after ++ e :: old)
      ∨ RightHit (after ++ e :: old) := by
  have hkeys : old.keys ++ (after ++ [e]).keys ⊆ (after ++ e :: old).keys := fun x hx => by
    simp only [List.keys_append, List.keys_cons, List.keys_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢
    tauto
  obtain ⟨hbreak⟩ := h
  rcases hbreak with collision | collision | hit
  · exact Or.inl (hasCollision_of_collision hlog (collision.mono hkeys))
  · exact Or.inr (Or.inl (hasCollision_of_collision hlog (collision.mono hkeys)))
  · obtain ⟨⟨i, t⟩, hmem, hfresh, hhit⟩ := hit
    -- The query is a later one, and it is not the query that holds the root, which is a query
    -- to the transcript oracle.
    have hlater : (⟨i, t⟩ : blake3.Query) ∈ after.keys := by
      rw [List.keys_append, List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact hmem
      · have hquery : (⟨i, t⟩ : blake3.Query) = e.1 := by simpa [List.keys] using hmem
        rw [← hquery] at hroot
        cases i
        case merkleSaltedLeaf => exact absurd hroot (by simp [rootOf])
        case merkleNode => exact absurd hroot (by simp [rootOf])
        all_goals exact absurd hhit (by simp [digestTargets])
    obtain ⟨r, hr⟩ := List.exists_of_mem_keys hlater
    obtain ⟨first, later, hsplit⟩ := List.append_of_mem hr
    have hanswer : O i t = r := hlog _ (List.mem_append_left _ hr)
    have hwhole : after ++ e :: old = first ++ ⟨⟨i, t⟩, r⟩ :: (later ++ e :: old) := by
      rw [hsplit, List.append_assoc]
      rfl
    rw [hwhole]
    -- What the digest is among those that `old` and the root fix.
    have hdigest : ∀ digest : Digest, digest ∈ fixedDigests old root →
        (digest ∈ {d | ∃ e' ∈ later ++ e :: old, rootOf offset e'.1 = some d})
          ∨ (digest ∈ {d | ∃ e' ∈ later ++ e :: old, leftOf e'.1 = some d})
          ∨ (digest ∈ {d | ∃ e' ∈ later ++ e :: old, rightOf e'.1 = some d}) := by
      intro digest hdigest
      rcases List.mem_cons.mp hdigest with rfl | hdigest
      · exact Or.inl ⟨e, List.mem_append_right _ List.mem_cons_self, hroot⟩
      · obtain ⟨entry, hentry, hhalf⟩ := List.mem_flatMap.mp hdigest
        have hnode : (⟨⟨.merkleNode, entry.1⟩, entry.2⟩ : Σ x : blake3.Query, blake3.range x.1)
            ∈ later ++ e :: old :=
          List.mem_append_right _ (List.mem_cons_of_mem _ (mem_answersOf.mp hentry))
        unfold halvesList at hhalf
        cases hhalves : halves entry.1 with
        | none => rw [hhalves] at hhalf; cases hhalf
        | some children =>
          rw [hhalves] at hhalf
          rcases List.mem_cons.mp hhalf with rfl | hhalf
          · exact Or.inr (Or.inl ⟨_, hnode, by simp [leftOf, hhalves]⟩)
          · rcases List.mem_cons.mp hhalf with rfl | hhalf
            · exact Or.inr (Or.inr ⟨_, hnode, by simp [rightOf, hhalves]⟩)
            · cases hhalf
    rw [hanswer] at hhit
    cases i
    case merkleSaltedLeaf =>
      rcases hdigest r hhit with h | h | h
      · exact Or.inr (Or.inr (Or.inl (OracleSpec.Log.hits_append_cons first _ r _ h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (OracleSpec.Log.hits_append_cons first _ r _ h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (OracleSpec.Log.hits_append_cons first _ r _ h))))
    case merkleNode =>
      rcases hdigest r hhit with h | h | h
      · exact Or.inr (Or.inr (Or.inl (OracleSpec.Log.hits_append_cons first _ r _ h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (OracleSpec.Log.hits_append_cons first _ r _ h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (OracleSpec.Log.hits_append_cons first _ r _ h))))
    all_goals exact absurd hhit (by simp [digestTargets])

end PQZcash.Hinoki.Composition.Opening
