import PQZcash.Hinoki.Soundness.ProductTree.Leaves

/-!
# The soundness of the GKR product tree

The BitZ reduction turns its integer folds and its congruences into products of field
elements, the leaves of a product tree, and the verifier replays a GKR protocol over the tree
(`Bitz.tree` and `Bitz.claim` in `PQZcash/Hinoki/Bitz/Claim.lean`). This file states what the
replay shows about the leaves of a committed message.

* `products_of_tree`: for messages with the shape of an accepted exchange (`Shape`) and a
  layout that the tree fits (`Fits`), if what `Bitz.tree` leaves has the value of the extension
  of the committed message's leaves at the tree's point, then *either* the products of the
  leaves are what the verifier takes them to be (`Products`), *or* a challenge is in its set
  (`forestSets`).

The challenges are those of the transcript in their order (`map_fst_forestSets`): the
coordinates of the root point, then for each layer the challenges of its rounds, its sacrifice
challenge and the challenge that joins its two children, then the challenges of the last block.
Each has a set of at most two elements (`ncard_le_of_mem_forestSets`), which is of the committed
message, of what the prover sent before the challenge, and of the challenges before it.

The steps are in the files of `PQZcash/Hinoki/Soundness/ProductTree/`: a round and the end of a
layer (`Round.lean`), the layers one after the other (`Layers.lean`), `Bitz.tree` as those
layers (`Replay.lean`), the roots of the lanes at the root point (`Root.lean`), and the leaves
in their lanes (`Leaves.lean`).

What is proved is about `Bitz.tree`, started from `Bitz.root`. It is not yet about
`Bitz.claim`: that the claim which the reduction leaves holds of the committed message
(`Holds`) exactly if what `Bitz.tree` leaves has the value of the extension of the leaves is
not proved. `Shape` and `Fits` are hypotheses: that an accepted exchange has messages of that
shape, and that the layout of a key fits, are not proved here. What the products of the leaves
say about the integers of the reduction is not in this file.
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

/-- **What the product tree takes of the layout and of the congruences**: the folds are over
columns of the grid, the leaves of a fold's mask are no more than a lane has rows, there is a
lane for each congruence, and a congruence has no more leaves than two lanes have rows. -/
structure Fits (p : Powers) (layout : BitzLayout) (x : Inputs) (m : Messages) : Prop where
  /-- The folds are over columns of the grid. -/
  active : layout.activeColumns ≤ layout.grid.columns
  /-- A fold has no more bits than a lane has rows. -/
  foldBits : layout.foldBits ≤ layout.grid.rows
  /-- There is a lane for each congruence. -/
  lanes : (congruences p layout x m).size ≤ 2 * layout.grid.columns
  /-- A congruence has no more leaves than two lanes have rows. -/
  leaves : ∀ factors ∈ congruences p layout x m, factors.size ≤ 2 * layout.grid.rows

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

end PQZcash.Hinoki.Bitz.ProductTree
