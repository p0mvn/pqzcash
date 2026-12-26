import PQZcash.Hinoki.Key

/-!
# The conditions on a key, as checks

The soundness lemmas of three stages each take a property of the key as a hypothesis. halo2's
compiler builds compiled circuits that have them, and neither `Relation.parse` nor the verifier
checks them. The functions here check them. Each reads the part of the key that it is about
once, so it runs in time linear in that part.

| Here | Whether | The hypothesis |
| --- | --- | --- |
| `Relation.productsHaveForms` | every product has a form | `Pallas.ProductsHaveForms` |
| `Relation.evenEquations` | each query's first equation is even | `Pallas.Lookup.EvenEquations` |
| `Relation.slotsCounted` | the bit sumcheck counts every slot's bits | `Bitz.Bridge.SlotsCounted` |

`Key.soundnessConditions` is the three together, with the key's own layout for the last.

This file has the functions and no proof, so that a program which runs them imports none:
`PQZcash/Hinoki/Fixtures/KeyCheck.lean` runs them on the Recovery key.
`PQZcash/Hinoki/Soundness/KeyConditions.lean` proves that each check holds exactly when its
hypothesis does.
-/

namespace PQZcash.Hinoki

namespace Relation

/-- Whether every product has a form. In halo2 a product has two forms at least, by its type.
`Relation.parse` reads the number of a product's forms from a key with factored gates, and does
not refuse zero. -/
def productsHaveForms (r : Relation) : Bool :=
  r.products.all fun product => !product.forms.isEmpty

/-- Whether the first equation of each query of each point selection has an even index. The
third stage gives a query's two equations one weight and mixes the two coordinates, which is
right for the equations `2 * j` and `2 * j + 1` alone. -/
def evenEquations (r : Relation) : Bool :=
  r.selections.all fun selection => selection.rows.all fun row => row.equation % 2 == 0

end Relation

/-- The number of bits, from the first of the grid, that the bit sumcheck takes from the
witness: the bits of the grid that are before the pads, in the columns that the integer folds
are over. The bit `a` is in the column `a / rows`, so the bits of the first `activeColumns`
columns are those below `activeColumns * rows`. -/
def BitzLayout.countedBits (l : BitzLayout) : ℕ :=
  min (2 ^ l.grid.logBits) (min l.firstBit (l.activeColumns * l.grid.rows))

/-- Whether every bit of every slot is among the bits that the bit sumcheck takes from the
witness (`BitzLayout.countedBits`): a slot with a bit ends at or before the last of them. The
bridge reads a slot's value from those bits alone, so a slot with a bit elsewhere would have a
value that the committed message does not fix. -/
def Relation.slotsCounted (r : Relation) (layout : BitzLayout) : Bool :=
  let counted := layout.countedBits
  r.slots.all fun slot => slot.width == 0 || slot.bit + slot.width ≤ counted

namespace Key

/-- Whether the bit sumcheck counts every bit of every slot, for the layout of the key
(`Key.bitz?`). A key without a layout passes: the verifier accepts no proof for it. -/
def slotsCounted (key : Key) : Bool := key.bitz?.all key.relation.slotsCounted

/-- **Whether a key meets the conditions that the soundness lemmas take of it**: every product
has a form, the first equation of each query of a point selection is even, and the bit sumcheck
counts every bit of every slot. It reads the products, the queries and the slots once each. -/
def soundnessConditions (key : Key) : Bool :=
  key.relation.productsHaveForms && key.relation.evenEquations && key.slotsCounted

end Key

end PQZcash.Hinoki
