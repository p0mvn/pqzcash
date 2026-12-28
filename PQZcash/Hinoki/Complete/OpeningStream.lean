import PQZcash.Hinoki.Complete.BeepStream
import PQZcash.Hinoki.Complete.OpeningStage

/-!
# The opening on the stream, for an honest prover

The opening reads its messages from what the ring switch left of the opening stream
(`Beep.exchange`, `PQZcash/Hinoki/Beep/Opening.lean`). This file has an honest prover for it on
the stream, built with the tools of `PQZcash/Hinoki/Complete/BeepStream.lean`.

## The queries of a level

`Prover.queries` writes the nonce of the level's proof of work, the rows at the positions that
the transcript samples, the digests that the climb needs (`allSiblings`) and the salts, and sends
nothing for the Merkle check, which accepts (`honest_queries`). The digests are as many as the
verifier reads (`length_allSiblings`). The positions are the verifier's own: they increase and
are rows of the table (`BeepStream.value_positions`), and under the condition of the run there
are as many as the level asks for, so the Merkle check of `Complete.Opening.verify_honestOpening`
accepts them.

## What is proved, and what is not

Each law holds for every oracle, under the conditions of the run: each nonce passes at the
transcript that the run reaches, and the positions of each level are found within the
verifier's limit on samples.
-/

namespace PQZcash.Hinoki.Complete.Opening

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle PQZcash.Hinoki.Beep
open PQZcash.Hinoki.Complete.BeepStream

/-! ## The digests of the climb -/

/-- The digests that one height of the climb needs are as many as the verifier counts. -/
theorem length_levelSiblings (d : ℕ → Digest) (ps : List ℕ) :
    (levelSiblings d ps).length = unpaired ps := by
  induction ps using parentsOf.induct with
  | case1 => rfl
  | case2 p => rfl
  | case3 p q ps hpair ih =>
    simp only [levelSiblings, unpaired, hpair, and_self, ↓reduceIte, ih]
  | case4 p q ps hpair ih =>
    simp only [levelSiblings, unpaired, hpair, ↓reduceIte, List.length_cons, ih]
    omega

/-- The positions of the parents are the verifier's. -/
theorem parentsOf_eq (ps : List ℕ) : parentsOf ps = parentPositions ps := by
  induction ps using parentsOf.induct with
  | case1 => rfl
  | case2 p => rfl
  | case3 p q ps hpair ih => simp only [parentsOf, parentPositions, hpair, and_self, ↓reduceIte, ih]
  | case4 p q ps hpair ih => simp only [parentsOf, parentPositions, hpair, ↓reduceIte, ih]

/-- **The digests that the climb needs are as many as the verifier reads** (`siblingCount`). -/
theorem length_allSiblings (O : blake3.Tables) (leaf : ℕ → Digest) :
    ∀ (height base : ℕ) (ps : List ℕ),
      (allSiblings O leaf base height ps).length = siblingCount height ps
  | 0, _, _ => rfl
  | height + 1, base, ps => by
    rw [allSiblings, List.length_append, length_levelSiblings, siblingCount,
      length_allSiblings O leaf height, parentsOf_eq]

/-- The rows that the verifier opens from an honest prover's rows and salts are the honest
opening's. -/
theorem openedRows_map (salt : ℕ → Digest) (row : ℕ → List F128) :
    ∀ ps : List ℕ, openedRows ps (ps.map row) (ps.map salt) = openRows salt row ps
  | [] => rfl
  | p :: ps => by
    rw [List.map_cons, List.map_cons, openedRows, openedRows_map salt row ps]
    rfl

/-! ## The queries of a level -/

/-- **A prover for the queries of a level**: the nonce of its proof of work, nothing for the
positions, the rows that `rowsP` writes at them, the digests that the climb needs in the tree of
the rows' leaves, and the salts; nothing for the Merkle check. -/
def Prover.queries (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64) (attempts queryWork : ℕ)
    (security : Security) (root : Digest) (foldPoint : List F128) (claim : F128)
    (rowsP : List ℕ → BeepStream.Prover (List (List F128))) (row : ℕ → List F128)
    (salt : ℕ → Digest) : BeepStream.Prover Merkle.Opening :=
  (BeepStream.Prover.work O nonce queryWork).bind fun _ =>
    (BeepStream.Prover.positions O security.positions security.queries [] attempts).bind
      fun indices =>
      (BeepStream.Prover.modify fun e =>
          { e with levels := e.levels ++ [{ root := root, foldPoint := foldPoint, claim := claim
                                            positions := indices }] }).bind fun _ =>
        (rowsP indices).bind fun opened =>
          (BeepStream.Prover.hashes
              (allSiblings O (rowLeaf O salt row) 0 security.positions.log2 indices)).bind
            fun siblings =>
            (BeepStream.Prover.hashes (indices.map salt)).bind fun salts =>
              (BeepStream.Prover.lift O
                  (({ rows := openedRows indices opened salts, siblings := siblings } :
                    Merkle.Opening).verify root security.positions.log2)).bind fun authentic =>
                (BeepStream.Prover.modify fun e =>
                    { e with checks := e.checks ++ [{ root := root
                                                      height := security.positions.log2
                                                      opening := { rows := openedRows indices
                                                                     opened salts
                                                                   siblings := siblings }
                                                      accepted := authentic }] }).bind fun _ =>
                  BeepStream.Prover.pure
                    { rows := openedRows indices opened salts, siblings := siblings }

/-- **The queries of a level accept an honest prover.** Let the root be the root of the tree of
the leaves of `row` with the salts, of `2 ^ log2 positions` rows, where the number of positions
is a power of two, and let the level ask for one position at least. Let the reader of the rows
accept what `rowsP` writes and get the rows of `row` at the positions. Then the queries accept,
under the conditions of the run: the nonce passes, and the positions are found within the limit
of `attempts` samples. -/
theorem honest_queries (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64)
    (attempts queryWork : ℕ) {security : Security} (hpow : security.positions
      = 2 ^ security.positions.log2) (hqueries : 0 < security.queries) {root : Digest}
    (foldPoint : List F128) (claim : F128) {rows : List ℕ → Beep.Step (List (List F128))}
    {rowsP : List ℕ → BeepStream.Prover (List (List F128))} {row : ℕ → List F128}
    {salt : ℕ → Digest} (hroot : root = tree O (rowLeaf O salt row) security.positions.log2 0)
    (hrows : ∀ indices, Honest O (rows indices) (rowsP indices))
    (hvalue : ∀ indices e, (rowsP indices e).value = indices.map row) :
    Honest O (Beep.queries attempts queryWork security root foldPoint claim rows)
      (Prover.queries O nonce attempts queryWork security root foldPoint claim rowsP row salt) := by
  intro e
  unfold Beep.queries Prover.queries
  refine honestAt_bind (honest_work O nonce queryWork e) fun _ => ?_
  refine honestAt_bind (honest_positions O _ _ attempts [] _) fun hpos => ?_
  have hmodulus : 0 < security.positions := by rw [hpow]; exact Nat.two_pow_pos _
  obtain ⟨hinc, hlt, hcount⟩ := value_positions O hmodulus security.queries attempts []
    (BeepStream.Prover.work O nonce queryWork e).next (by simp) (by simp)
  have hlen := hcount hpos
  generalize (BeepStream.Prover.positions O security.positions security.queries [] attempts
    (BeepStream.Prover.work O nonce queryWork e).next) = sent at hinc hlt hlen ⊢
  have hne : sent.value ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  have hlt' : ∀ position ∈ sent.value, position < 2 ^ security.positions.log2 := fun p hp => by
    rw [← hpow]
    exact hlt p hp
  refine honestAt_bind (honest_modify O _ (fun _ _ => rfl) _) fun _ => ?_
  refine honestAt_bind (hrows _ _) fun _ => ?_
  have hsiblings := honest_hashes O
    (allSiblings O (rowLeaf O salt row) 0 security.positions.log2 sent.value)
  rw [length_allSiblings] at hsiblings
  refine honestAt_bind (hsiblings _) fun _ => ?_
  have hsalts := honest_hashes O (sent.value.map salt)
  rw [List.length_map] at hsalts
  refine honestAt_bind (hsalts _) fun _ => ?_
  refine honestAt_bind (honest_lift O _ _) fun _ => ?_
  refine honestAt_bind (honest_modify O _ (fun _ _ => rfl) _) fun _ => ?_
  intro _ rest
  have hauth : ((Merkle.Opening.mk (openedRows sent.value (sent.value.map row)
        (sent.value.map salt))
      (allSiblings O (rowLeaf O salt row) 0 security.positions.log2 sent.value)).verify root
        security.positions.log2).runTables O = true := by
    rw [openedRows_map, hroot]
    exact verify_honestOpening O salt row hne hinc hlt'
  simp only [BeepStream.Prover.lift, BeepStream.Prover.hashes, BeepStream.Prover.modify,
    BeepStream.Prover.pure, hvalue, hauth, ↓reduceIte]
  rfl

end PQZcash.Hinoki.Complete.Opening
