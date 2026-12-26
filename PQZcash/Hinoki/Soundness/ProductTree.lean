import PQZcash.Hinoki.Soundness.ProductTree.Linear

/-!
# The soundness of the GKR product tree

The BitZ reduction turns its integer folds and its congruences into products of field
elements, the leaves of a product tree, and the verifier replays a GKR protocol over the tree
(`Bitz.tree` and `Bitz.claim` in `PQZcash/Hinoki/Bitz/Claim.lean`). The claim that the replay
leaves is about the bits of the committed message. This file states what it shows about the
leaves of that message.

* `products_sound`: fix the committed message, its bits and the words of its masks. For
  messages with the shape of an accepted exchange (`Shape`) and a layout that the tree fits
  (`Fits`), if the claim that `Bitz.claim` leaves holds of the committed message (`Holds`), then
  *either* the products of the leaves are what the verifier takes them to be (`Products`),
  *or* a challenge is in its set (`forestSets`).
* `holds_iff_leaves`: the claim of `Bitz.claim` holds of the committed message exactly if what
  `Bitz.tree` leaves has the value of the extension of the message's leaves at the tree's
  point.

The challenges are those of the transcript in their order (`map_fst_forestSets`): the
coordinates of the root point, then for each layer the challenges of its rounds, its sacrifice
challenge and the challenge that joins its two children, then the challenges of the last block.
Each has a set of at most two elements (`ncard_le_of_mem_forestSets`), which is of the committed
message, of what the prover sent before the challenge, and of the challenges before it.

The steps are in the files of `PQZcash/Hinoki/Soundness/ProductTree/`: a round and the end of a
layer (`Round.lean`), the layers one after the other (`Layers.lean`), `Bitz.tree` as those
layers (`Replay.lean`), the roots of the lanes at the root point (`Root.lean`), the leaves in
their lanes (`Leaves.lean`), the weights of `Bitz.claim` (`Weights.lean`), and those weights as
the claim about the leaves (`Linear.lean`).

`Shape` and `Fits` are hypotheses: that an accepted exchange has messages of that shape, and
that the layout of a key and the congruences of an accepted exchange fit, are not proved here.
One part of `Fits` is proved nowhere yet: that every leaf of a tree which is linear in a bit is
linear in a bit of the pads. What the products of the leaves say about the integers of the
reduction is not in this file, and no chance is bounded here.
-/

namespace PQZcash.Hinoki.Bitz.ProductTree

open PQZcash.Fields

/-- **The shape of the messages of the product tree**, as an accepted exchange reads them: the
root point has a coordinate for each coordinate of a lane, the layers have the numbers of
rounds that the grid gives, and the last block has a challenge for each of the four forms of a
layer. -/
structure Shape (grid : Grid) (m : Messages) : Prop where
  /-- The root point has a coordinate for each coordinate of a lane. -/
  point : m.point.length = grid.logColumns + 2
  /-- The layers have the numbers of rounds that the grid gives. -/
  layers : m.layers.map (·.rounds.length) = layerRounds grid
  /-- The last block has four challenges for each layer. -/
  batch : m.batch.length = 4 * (grid.logRows + 1)

/-- Layers with the numbers of rounds `n`, `n + 1` and so on have a round for each coordinate
of their point. -/
theorem shaped_of_map : ∀ (layers : List Layer) (n : ℕ),
    layers.map (·.rounds.length) = List.range' n layers.length → Shaped n layers
  | [], _, _ => trivial
  | layer :: layers, n, h => by
    rw [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at h
    exact ⟨h.1, shaped_of_map layers (n + 1) h.2⟩

/-- There is a layer for the two blocks of lanes, and one for each coordinate of a row. -/
theorem Shape.length_layers {grid : Grid} {m : Messages} (h : Shape grid m) :
    m.layers.length = grid.logRows + 1 := by
  have hlength := congrArg List.length h.layers
  simpa [layerRounds] using hlength

/-- Each layer has a round for each coordinate of its point. -/
theorem Shape.shaped {grid : Grid} {m : Messages} (h : Shape grid m) :
    Shaped (grid.logColumns + 2) m.layers := by
  refine shaped_of_map m.layers _ ?_
  rw [h.layers, h.length_layers, layerRounds, List.range'_succ, List.range'_eq_map_range]

/-- **What the product tree takes of the layout, of the folds and of the congruences.** The
folds are over columns of the grid, and there is a masked fold for each of those columns and
each of the two folds. The leaves of a fold's mask are no more than a lane has rows, there is a
lane for each congruence, and a congruence has no more leaves than two lanes have rows. The
pads lie in the grid, and a leaf of a tree that is linear in a bit is linear in a bit of the
pads. -/
structure Fits (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) : Prop where
  /-- The folds are over columns of the grid. -/
  active : layout.activeColumns ≤ layout.grid.columns
  /-- There is a masked fold for each column that the folds are over and each of the two
  folds. -/
  folds : m.folds.length = layout.activeColumns * 2
  /-- A fold has no more bits than a lane has rows. -/
  foldBits : layout.foldBits ≤ layout.grid.rows
  /-- There is a lane for each congruence. -/
  lanes : (congruences p layout x m).size ≤ 2 * layout.grid.columns
  /-- A congruence has no more leaves than two lanes have rows. -/
  leaves : ∀ factors ∈ congruences p layout x m, factors.size ≤ 2 * layout.grid.rows
  /-- The witness and the pads lie in the grid. -/
  grid : layout.endWord * 128 ≤ layout.grid.rows * layout.grid.columns
  /-- A leaf of a tree that is linear in a bit is linear in a bit of the pads. -/
  pads : ∀ tree ∈ trees (· * ·) p layout x m, ∀ factor ∈ tree.factors, ∀ b,
    factor.bit = some b → layout.firstBit ≤ b ∧ b < layout.endWord * 128

/-- **The products of the leaves are what the verifier takes them to be.** For each fold and
each column that the folds are over, the product of the witness's leaves times the product of
the leaves of the fold's mask is the image of the fold that the prover sent masked. And the
product of the leaves of each congruence is 1. -/
structure Products (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages)
    (bit : ℕ → Bool) : Prop where
  /-- The lane of a fold: the witness's leaves, and the leaves of the fold's mask. -/
  folds : ∀ fold < 2, ∀ column < layout.activeColumns,
    (∏ row ∈ Finset.range layout.grid.rows, witnessLeaf p layout x bit fold column row)
        * ((maskLeaves (· * ·) p 1
            (layout.firstBit + 128 * (fold * layout.activeColumns + column)) layout.foldBits
            (m.folds.getD (fold * layout.activeColumns + column) 0)).toList.map
          (·.value bit)).prod
      = p.power (· * ·) (m.folds.getD (fold * layout.activeColumns + column) 0)
  /-- The lane of a congruence: its leaves. -/
  congruences : ∀ factors ∈ fingerprints (· * ·) p layout x m
      ++ fp64Congruences (· * ·) p layout x m,
    (factors.toList.map (·.value bit)).prod = 1

/-- **The product tree, for the leaves of a committed message.** Take messages with the shape
of an accepted exchange and a layout that the tree fits, and let what `Bitz.tree` leaves,
started from `Bitz.root`, have for value the extension of the committed message's leaves at the
point that the tree leaves. Then *either* the products of the leaves are what the verifier
takes them to be, *or* a challenge is in its set. -/
theorem products_of_tree {p : Powers} {layout : BitzLayout} {x : Inputs} {m : Messages}
    (bit : ℕ → Bool) (masks : ℕ → F128) (hshape : Shape layout.grid m)
    (hfits : Fits p layout x m)
    (hclaim : (tree (· * ·) layout.grid (root (· * ·) p layout m) m).target
        + ∑ word ∈ Finset.range (maskWords layout.grid),
          (tree (· * ·) layout.grid (root (· * ·) p layout m) m).maskWeights.getD word 0
            * masks word
      = extension (leafTable p layout x m bit)
        (treePoint layout.grid (tree (· * ·) layout.grid (root (· * ·) p layout m) m))) :
    Products p layout x m bit
      ∨ Hit (forestSets p layout m masks (leafTable p layout x m bit)) := by
  have hlayers := hshape.length_layers
  have hlanes : 2 ^ (layout.grid.logColumns + 2) = 4 * layout.grid.columns := by
    rw [Grid.columns, pow_add]
    omega
  have hrows : 2 ^ m.layers.length = 2 * layout.grid.rows := by
    rw [hlayers, Grid.rows, pow_succ]
    omega
  rcases forest_sound masks (leafTable p layout x m bit) hshape.point hshape.shaped
      (fun hnil => by rw [hnil] at hlayers; simp at hlayers)
      (by rw [hlayers, hshape.batch]) hclaim with hall | hhit
  · left
    rw [hlanes, hrows] at hall
    refine ⟨fun fold hfold column hcolumn => ?_, fun factors hmem => ?_⟩
    · have hlane := hall (fold * layout.grid.columns + column) (by
        have := lt_of_lt_of_le hcolumn hfits.active
        interval_cases fold <;> omega)
      rwa [prod_leafTable_fold p layout x m bit hfold hcolumn hfits.active hfits.foldBits,
        laneValue_fold p layout m hfold hcolumn hfits.active] at hlane
    · obtain ⟨index, hindex, rfl⟩ := Array.mem_iff_getElem.mp hmem
      have hlt : index < 2 * layout.grid.columns := lt_of_lt_of_le hindex hfits.lanes
      have hget : (congruences p layout x m).getD index #[]
          = (fingerprints (· * ·) p layout x m ++ fp64Congruences (· * ·) p layout x m)[index] := by
        simp only [congruences, Array.getD, hindex, ↓reduceDIte]
        rfl
      have hlane := hall (2 * layout.grid.columns + index) (by omega)
      rwa [prod_leafTable_congruence p layout x m bit hlt
          (by rw [hget]; exact hfits.leaves _ hmem), laneValue_congruence, hget] at hlane
  · exact Or.inr hhit

/-! ## The claim of `Bitz.claim` -/

/-- The point after layers that each have a round for each coordinate of their point has a
coordinate more for each layer. -/
theorem length_lastPoint : ∀ (layers : List Layer) (n : ℕ) (ys : List F128),
    Shaped n layers → ys.length = n → (lastPoint ys layers).length = n + layers.length
  | [], _, _, _, h => h
  | layer :: layers, n, _, hshaped, _ => by
    rw [lastPoint, length_lastPoint layers (n + 1) (layerPoint layer) hshaped.2
      (by rw [layerPoint, List.length_cons, List.length_map, hshaped.1]), List.length_cons]
    omega

/-- The point that `Bitz.tree` leaves has the coordinates of a lane and of a row. -/
theorem size_point_tree {grid : Grid} {m : Messages} (hshape : Shape grid m) (root : F128) :
    (tree (· * ·) grid root m).point.size = grid.logColumns + 2 + grid.logRows := by
  have hlayers := hshape.length_layers
  obtain ⟨-, hrev, -⟩ := layersState_spec grid root m hshape.point hshape.shaped
    (fun hnil => by rw [hnil] at hlayers; simp at hlayers)
  have hlength := congrArg List.length hrev
  rw [length_lastPoint m.layers _ _ hshape.shaped (by rw [List.length_reverse, hshape.point]),
    hlayers] at hlength
  simp only [revPoint, List.length_append, List.length_reverse, List.length_drop,
    List.length_cons, List.length_take, Array.length_toList] at hlength
  rw [tree_eq]
  show (layersState grid root m).1.point.size = _
  omega

/-- **The claim of `Bitz.claim` is the claim about the leaves.** For messages with the shape of
an accepted exchange and a layout that the tree fits, the claim that the reduction leaves holds
of the committed message exactly if what `Bitz.tree` leaves, started from `Bitz.root`, has for
value the extension of the message's leaves at the point that the tree leaves. -/
theorem holds_iff_leaves {p : Powers} {layout : BitzLayout} {x : Inputs} {m : Messages}
    (bit : ℕ → Bool) (masks : ℕ → F128) (hshape : Shape layout.grid m)
    (hfits : Fits p layout x m) :
    Holds (claim (· * ·) p layout x m) layout.grid.rows (layout.endWord * 128) bit masks
      ↔ (tree (· * ·) layout.grid (root (· * ·) p layout m) m).target
          + ∑ word ∈ Finset.range (maskWords layout.grid),
            (tree (· * ·) layout.grid (root (· * ·) p layout m) m).maskWeights.getD word 0
              * masks word
        = extension (leafTable p layout x m bit)
          (treePoint layout.grid (tree (· * ·) layout.grid (root (· * ·) p layout m) m)) := by
  rw [holds_claim_iff p layout x m bit masks hfits.grid hfits.pads,
    (tree_value layout.grid _ m masks).1,
    extension_leafTable p layout x m _ bit (size_point_tree hshape _) hfits.folds hfits.active
      hfits.foldBits hfits.lanes hfits.leaves
      (le_trans (firstBit_le_endWord layout) hfits.grid)]

/-- **The soundness of the product tree.** Fix the committed message: its bits, and the words
of its masks of the product tree. Take messages with the shape of an accepted exchange and a
layout that the tree fits. If the claim that the reduction leaves (`Bitz.claim`) holds of the
committed message, then *either* the products of the leaves that the reduction computes for the
message are what the verifier takes them to be, *or* a challenge of the product tree is in its
set. -/
theorem products_sound {p : Powers} {layout : BitzLayout} {x : Inputs} {m : Messages}
    (bit : ℕ → Bool) (masks : ℕ → F128) (hshape : Shape layout.grid m)
    (hfits : Fits p layout x m)
    (hclaim : Holds (claim (· * ·) p layout x m) layout.grid.rows (layout.endWord * 128) bit
      masks) :
    Products p layout x m bit
      ∨ Hit (forestSets p layout m masks (leafTable p layout x m bit)) :=
  products_of_tree bit masks hshape hfits ((holds_iff_leaves bit masks hshape hfits).mp hclaim)

end PQZcash.Hinoki.Bitz.ProductTree
