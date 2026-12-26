import PQZcash.Hinoki.Soundness.ProductTree.Linear

/-!
# The bits of the leaves of the product trees

`Bitz.claim` gives a weight to the bit of each leaf that is linear in a bit, and the weight is
of a bit of the pads (`holds_claim_iff`). This file says which leaves that is about.

* `pads_of_padLeaves`: every leaf of the trees of `Bitz.trees` that is linear in a bit is
  linear in a bit of the pads, if that holds of the leaves of the five congruences
  (`PadLeaves`).

The tree of a fold has the leaves of the fold's mask, which are linear in the bits of the
fold's word of the pads (`bit_of_mem_maskLeaves`, `columnStart_le_endWord`). The trees of a
congruence have the leaves of the congruence (`mem_of_mem_layOut`).

`PadLeaves` is a hypothesis: it is not proved here that the terms of the equations of the
bridge (`Bitz.pallasBridge`, `Bitz.fp64Equation`) are of bits of the pads.
-/

namespace PQZcash.Hinoki.Bitz.ProductTree

open PQZcash.Fields

/-- A leaf of the mask of an integer is linear in one of the bits of the mask. -/
theorem bit_of_mem_maskLeaves {mul : F128 → F128 → F128} {p : Powers}
    {unit start bits masked : ℕ} {factor : Factor}
    (h : factor ∈ maskLeaves mul p unit start bits masked) :
    ∃ i < bits, factor.bit = some (start + i) := by
  rw [maskLeaves, Array.mem_map] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, Array.mem_range.mp hi, rfl⟩

/-- A leaf of a tree that a congruence is laid out in is a leaf of the congruence. -/
theorem mem_of_mem_layOut {rows width lane : ℕ} {factors : Array Factor} {tree : Tree}
    (htree : tree ∈ layOut rows width lane factors) {factor : Factor}
    (hfactor : factor ∈ tree.factors) : factor ∈ factors := by
  have hextract : ∀ i j, factor ∈ factors.extract i j → factor ∈ factors := by
    intro i j h
    rw [← Array.mem_toList_iff] at h ⊢
    rw [Array.toList_extract, List.extract] at h
    exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  unfold layOut at htree
  rw [Array.mem_append] at htree
  rcases htree with htree | htree
  · split at htree
    · rw [Array.mem_singleton] at htree
      rw [htree] at hfactor
      exact hextract _ _ hfactor
    · exact absurd htree (by simp)
  · rw [Array.mem_singleton] at htree
    rw [htree] at hfactor
    exact hextract _ _ hfactor

/-- **The leaves of the congruences are linear in bits of the pads.** A leaf of one of the five
congruences is a constant, or it is linear in a bit that lies after the witness and before the
end of the pads. It is a statement about the layout, the inputs and the messages, with no
committed message in it. -/
def PadLeaves (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) : Prop :=
  ∀ factors ∈ congruences p layout x m, ∀ factor ∈ factors, ∀ b,
    factor.bit = some b → layout.firstBit ≤ b ∧ b < layout.endWord * 128

/-- The words of the folds' pads end before the pads do. -/
theorem columnStart_le_endWord (layout : BitzLayout) :
    layout.firstBit + layout.activeColumns * 2 * 128 ≤ layout.endWord * 128 := by
  unfold BitzLayout.endWord BitzLayout.quotientStart BitzLayout.pallasStart
    BitzLayout.roundStart BitzLayout.columnStart BitzLayout.folds nextMultiple divCeil
  omega

/-- **Every leaf that is linear in a bit is linear in a bit of the pads**, if the leaves of the
congruences are. It is for folds of at most 128 bits, one for each word of the folds' pads. -/
theorem pads_of_padLeaves {p : Powers} {layout : BitzLayout} {x : Inputs} {m : Messages}
    (hfolds : m.folds.length = layout.activeColumns * 2) (hbits : layout.foldBits ≤ 128)
    (h : PadLeaves p layout x m) :
    ∀ tree ∈ trees (· * ·) p layout x m, ∀ factor ∈ tree.factors, ∀ b,
      factor.bit = some b → layout.firstBit ≤ b ∧ b < layout.endWord * 128 := by
  intro tree htree factor hfactor b hb
  rw [← Array.mem_toList_iff, trees_toList, List.mem_append] at htree
  rcases htree with htree | htree
  · obtain ⟨ai, hai, rfl⟩ := List.mem_map.mp htree
    obtain ⟨i, hi, hbit⟩ := bit_of_mem_maskLeaves hfactor
    rw [hbit, Option.some.injEq] at hb
    have hindex := List.snd_lt_of_mem_zipIdx hai
    have hend := columnStart_le_endWord layout
    omega
  · obtain ⟨ai, hai, hmem⟩ := List.mem_flatMap.mp htree
    exact h ai.1 (Array.mem_toList_iff.mp (List.fst_mem_of_mem_zipIdx hai)) factor
      (mem_of_mem_layOut (Array.mem_toList_iff.mp hmem) hfactor) b hb

end PQZcash.Hinoki.Bitz.ProductTree
