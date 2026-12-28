import PQZcash.Hinoki.Relation.WriteReader

/-!
# Reading back what `Relation.encode` writes

`Relation.parse` reads a compiled circuit, checks what it read, and writes it again
(`PQZcash/Hinoki/Relation/Bytes.lean`). This file proves its round trip on the bytes that
`Relation.encode` writes, part by part, in the reader's order, with the lemmas of
`PQZcash/Hinoki/Relation/WriteReader.lean`.

`Relation.encode_eq` writes the bytes of a compiled circuit as the bytes of its parts, one after
another. `Relation.readsAt_front` reads back the first parts: the eight numbers, the slots and
the equations, for numbers that fit in their bytes (`Relation.FrontFits`). `Relation.parse_encode`
gives the round trip from that, from what the checks of `Relation.parse` ask of the circuit
(`Relation.Compiled`), which halo2's compiler guarantees, and from the reading of the parts that
are left (`Relation.ReadsRest`).

## What is proved, and what is not

Proved: `Relation.encode_eq`, `Relation.readsAt_front`, `Relation.reads_relation` and
`Relation.parse_encode`.

Not proved: that the reader reads back the parts after the equations: the tag of factored gates,
the products, the public cells, the rule of the public inputs, the binary circuit, the bit
products and the point selections. `Relation.ReadsRest` holds it, and `Relation.parse_encode`
takes it as a hypothesis.
-/

namespace PQZcash.Hinoki

namespace Relation

/-- A fold whose step appends to what it has appends to nothing, and then the rest. -/
theorem foldl_appending {α : Type} (step : ByteArray → α → ByteArray)
    (hstep : ∀ out value, step out value = out ++ step .empty value) (values : List α)
    (init : ByteArray) : values.foldl step init = init ++ values.foldl step .empty := by
  induction values generalizing init with
  | nil => simp [ByteArray.append_empty]
  | cons value values ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (step .empty value), hstep init value,
      ByteArray.append_assoc]

/-- Pushing a byte appends it. -/
theorem push_eq (out : ByteArray) (byte : UInt8) :
    out.push byte = out ++ ByteArray.empty.push byte := by
  rw [← ByteArray.append_toByteArray_singleton, ← ByteArray.append_toByteArray_singleton,
    ByteArray.empty_append]

/-- The `width` bytes of a number, least significant first, alone. -/
def leBytes (width n : ℕ) : ByteArray := putLE .empty width n

/-- `putLE` appends the bytes of the number. -/
theorem putLE_eq_leBytes (out : ByteArray) (width n : ℕ) :
    putLE out width n = out ++ leBytes width n :=
  putLE_eq out width n

/-- The bytes of each value of a list, one after another. -/
def catMap {α : Type} (enc : α → ByteArray) (values : List α) : ByteArray :=
  values.foldl (fun out value => out ++ enc value) .empty

/-- No values have no bytes. -/
theorem catMap_nil {α : Type} (enc : α → ByteArray) : catMap enc [] = .empty := rfl

/-- The bytes of a value and of the rest are the value's, then the rest's. -/
theorem catMap_cons {α : Type} (enc : α → ByteArray) (value : α) (values : List α) :
    catMap enc (value :: values) = enc value ++ catMap enc values := by
  rw [catMap, List.foldl_cons, foldl_append_eq, ByteArray.empty_append]
  rfl

/-- A fold that appends the bytes of each value appends `catMap` of them. -/
theorem foldl_eq_catMap {α : Type} (enc : α → ByteArray) (values : List α) (init : ByteArray) :
    values.foldl (fun out value => out ++ enc value) init = init ++ catMap enc values :=
  foldl_append_eq enc values init

/-- The bytes of a linear form alone. -/
def formBytes (form : List Term) : ByteArray := putForm .empty form

/-- `putForm` appends the bytes of the form. -/
theorem putForm_eq_formBytes (out : ByteArray) (form : List Term) :
    putForm out form = out ++ formBytes form := by
  rw [formBytes, Reader.putForm_eq, Reader.putForm_eq, ByteArray.empty_append]

/-- The bytes of a list of optional slots alone. -/
def optionsBytes (slots : List (Option ℕ)) : ByteArray := putOptions .empty slots

/-- `putOptions` appends the bytes of the optional slots. -/
theorem putOptions_eq_optionsBytes (out : ByteArray) (slots : List (Option ℕ)) :
    putOptions out slots = out ++ optionsBytes slots := by
  unfold optionsBytes putOptions
  refine foldl_appending _ ?_ _ _
  intro out slot
  cases slot with
  | none => exact push_eq out 0
  | some slot =>
    show putLE (out.push 1) 4 slot = out ++ putLE (ByteArray.empty.push 1) 4 slot
    rw [putLE_eq, putLE_eq (ByteArray.empty.push 1), push_eq out, ByteArray.append_assoc]

/-- The bytes of what a key declares of its public inputs, alone. -/
def instanceRuleBytes (rule : InstanceRule) : ByteArray := putInstanceRule .empty rule

/-- `putInstanceRule` appends the bytes of the rule. -/
theorem putInstanceRule_eq (out : ByteArray) (rule : InstanceRule) :
    putInstanceRule out rule = out ++ instanceRuleBytes rule := by
  unfold instanceRuleBytes
  cases rule with
  | shape columns =>
    simp only [putInstanceRule]
    rw [foldl_appending _ ?hcolumn, foldl_appending _ ?hcolumn _ (putU64 (ByteArray.empty ++ _) _),
      putU64, putU64, putLE_eq (out ++ _), putLE_eq (ByteArray.empty ++ _), ByteArray.empty_append]
    · simp only [ByteArray.append_assoc]
    · intro out column
      rw [foldl_appending _ ?hcell, foldl_appending _ ?hcell _ (putU64 .empty _), putU64, putU64,
        putLE_eq out, ByteArray.append_assoc]
      intro out cell
      cases cell <;>
      · show (out.push _).push _ = out ++ (ByteArray.empty.push _).push _
        rw [push_eq (out.push _), push_eq out, push_eq (ByteArray.empty.push _),
          ByteArray.append_assoc]
  | rowLimit rows =>
    simp only [putInstanceRule, putU64]
    rw [putLE_eq (out ++ _), putLE_eq (ByteArray.empty ++ _), ByteArray.empty_append,
      ByteArray.append_assoc]
  | none => simp [putInstanceRule, ByteArray.append_empty]

/-- The bytes of a slot: its first bit and its width. -/
def slotBytes (slot : Slot) : ByteArray := leBytes 8 slot.bit ++ leBytes 8 slot.width

/-- The bytes of an equation: its constant and its linear form. -/
def equationBytes (equation : Equation) : ByteArray :=
  leBytes 32 equation.constant.val ++ formBytes equation.linear

/-- The bytes of a product: its equation, the number of its forms if the gates are factored,
its forms and its coefficient. -/
def productBytes (factored : Bool) (product : Product) : ByteArray :=
  if factored then
    leBytes 8 product.equation ++ (leBytes 8 product.forms.length
      ++ (catMap formBytes product.forms ++ leBytes 32 product.coefficient.val))
  else leBytes 8 product.equation ++ (catMap formBytes product.forms
    ++ leBytes 32 product.coefficient.val)

/-- The bytes of a public cell: its equation and its cell. -/
def publicCellBytes (cell : PublicCell) : ByteArray :=
  leBytes 8 cell.equation ++ leBytes 4 cell.cell

/-- The bytes of a bit product: its equation and its three slots. -/
def bitProductBytes (product : BitProduct) : ByteArray :=
  leBytes 8 product.equation ++ (leBytes 4 product.output ++ (leBytes 4 product.left
    ++ leBytes 4 product.right))

/-- The bytes of a query of a point selection: its equation and its three lists of slots. -/
def selectionRowBytes (row : SelectionRow) : ByteArray :=
  leBytes 8 row.equation ++ (optionsBytes row.low ++ (optionsBytes row.middle
    ++ optionsBytes row.high))

/-- The bytes of a point selection: the number of its queries, its coefficients and its
queries. -/
def selectionBytes (selection : Selection) : ByteArray :=
  leBytes 8 selection.rows.length ++ (catMap (fun x => leBytes 32 x.val) selection.coefficients
    ++ catMap selectionRowBytes selection.rows)

/-- The bytes of the eight numbers at the start of a compiled circuit. -/
def headerBytes (r : Relation) : ByteArray :=
  catMap (leBytes 8) [r.bits, r.rows, r.adviceLength, r.slots.size, r.equations.size,
    r.products.size, r.publicCells.size, r.instanceColumns]

/-- The tag of factored gates, in a circuit with factored gates. -/
def factoredBytes (r : Relation) : ByteArray :=
  if r.factored then "factored Pallas gates v1".toUTF8 else .empty

/-- The tag and the placement of the binary circuit, and its bytes, if there is one. -/
def binaryBytes : Option BinarySection → ByteArray
  | some binary => "binary circuit placement v1".toUTF8 ++ leBytes 8 binary.start ++ binary.bytes
  | none => .empty

/-- The tag, the number and the bytes of the bit products, if there are any. -/
def bitProductsBytes (r : Relation) : ByteArray :=
  if r.bitProducts.isEmpty then .empty
  else "batched Pallas bit products v1".toUTF8 ++ leBytes 8 r.bitProducts.size
    ++ catMap bitProductBytes r.bitProducts.toList

/-- The tag, the number and the bytes of the point selections, if there are any. -/
def selectionsBytes (r : Relation) : ByteArray :=
  if r.selections.isEmpty then .empty
  else "shared Pallas point selection v2".toUTF8 ++ leBytes 8 r.selections.size
    ++ catMap selectionBytes r.selections.toList

/-- **The bytes of a compiled circuit, part by part.** `Relation.encode` appends the bytes of
each part of the circuit after the last, in the order of `relation_input`
(`halo2_proofs/src/plonk/hinoki/proof/keygen.rs:147-234`). -/
theorem encode_eq (r : Relation) : r.encode = headerBytes r ++ catMap slotBytes r.slots.toList
    ++ catMap equationBytes r.equations.toList ++ factoredBytes r
    ++ catMap (productBytes r.factored) r.products.toList
    ++ catMap publicCellBytes r.publicCells.toList
    ++ instanceRuleBytes r.instanceRule ++ binaryBytes r.binary ++ bitProductsBytes r
    ++ selectionsBytes r := by
  unfold Relation.encode
  cases hf : r.factored <;> cases hb : r.binary <;> cases hp : r.bitProducts.isEmpty <;>
    cases hs : r.selections.isEmpty <;>
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, Array.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, pure_bind, hf, hp, hs, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ite_true, ite_false, ← Array.foldl_toList,
    putU64, putU32, putField, putLE_eq_leBytes, putForm_eq_formBytes,
    putOptions_eq_optionsBytes, putInstanceRule_eq, foldl_eq_catMap, ByteArray.append_assoc,
    ByteArray.empty_append, ByteArray.append_empty, headerBytes, factoredBytes, binaryBytes,
    bitProductsBytes, selectionsBytes] <;>
  rfl

/-- What the reader reads of a compiled circuit before the tag of factored gates. -/
structure Front where
  /-- The number of witness bits. -/
  bits : ℕ
  /-- The number of rows. -/
  rows : ℕ
  /-- The number of advice cells. -/
  adviceLength : ℕ
  /-- The number of slots. -/
  slotCount : ℕ
  /-- The number of equations. -/
  equationCount : ℕ
  /-- The number of products. -/
  productCount : ℕ
  /-- The number of public cells. -/
  publicCount : ℕ
  /-- The number of instance columns. -/
  instanceColumns : ℕ
  /-- The slots. -/
  slots : Array Slot
  /-- The equations. -/
  equations : Array Equation

/-- What the reader should read of a compiled circuit before the tag of factored gates. -/
def Front.ofRelation (r : Relation) : Front where
  bits := r.bits
  rows := r.rows
  adviceLength := r.adviceLength
  slotCount := r.slots.size
  equationCount := r.equations.size
  productCount := r.products.size
  publicCount := r.publicCells.size
  instanceColumns := r.instanceColumns
  slots := r.slots
  equations := r.equations

namespace Reader

/-- Read a compiled circuit up to the tag of factored gates: the first lines of
`Relation.Reader.relation`. -/
def front : Reader Front := do
  let bits ← u64
  let rows ← u64
  let adviceLength ← u64
  let slotCount ← u64
  let equationCount ← u64
  let productCount ← u64
  let publicCount ← u64
  let instanceColumns ← u64
  let slots ← many slotCount do
    let bit ← u64
    let width ← u64
    return ({ bit := bit, width := width } : Slot)
  let equations ← many equationCount do
    let constant ← field
    let linear ← form
    return ({ constant := constant, linear := linear } : Equation)
  return {
    bits := bits
    rows := rows
    adviceLength := adviceLength
    slotCount := slotCount
    equationCount := equationCount
    productCount := productCount
    publicCount := publicCount
    instanceColumns := instanceColumns
    slots := slots
    equations := equations }

/-- Read the rest of a compiled circuit, after `front`: the last lines of
`Relation.Reader.relation`. -/
def afterEquations (front : Front) : Reader Relation := do
  let factored ← tag? "factored Pallas gates v1"
  let products ← many front.productCount do
    let equation ← u64
    let forms ← many (← if factored then u64 else pure 2) form
    let coefficient ← field
    return ({ equation := equation, forms := forms.toList, coefficient := coefficient } : Product)
  let publicCells ← many front.publicCount do
    let equation ← u64
    let cell ← u32
    return ({ equation := equation, cell := cell } : PublicCell)
  let instanceRule ← instanceRule front.instanceColumns
  let mut binary := none
  if ← tag? "binary circuit placement v1" then
    binary := some (← binarySection)
  let mut bitProducts := #[]
  if ← tag? "batched Pallas bit products v1" then
    let count ← u64
    if count = 0 then throw "bit products are announced, and there are none"
    bitProducts ← many count do
      let equation ← u64
      let output ← u32
      let left ← u32
      let right ← u32
      return ({ equation := equation, output := output, left := left, right := right } : BitProduct)
  let mut selections := #[]
  if ← tag? "shared Pallas point selection v2" then
    let count ← u64
    if count = 0 then throw "point selections are announced, and there are none"
    selections ← many count do
      let rowCount ← u64
      let coefficients ← many 2048 field
      let rows ← many rowCount do
        let equation ← u64
        let low ← options 8
        let middle ← options 8
        let high ← options 16
        return ({ equation := equation, low := low, middle := middle, high := high } : SelectionRow)
      return ({ coefficients := coefficients.toList, rows := rows.toList } : Selection)
  return {
    bits := front.bits
    rows := front.rows
    adviceLength := front.adviceLength
    slots := front.slots
    equations := front.equations
    factored := factored
    products := products
    publicCells := publicCells
    instanceColumns := front.instanceColumns
    instanceRule := instanceRule
    binary := binary
    bitProducts := bitProducts
    selections := selections }

/-- The reader of a compiled circuit reads its front and then the rest. -/
theorem relation_eq : relation = front >>= afterEquations := by
  simp only [relation, front, afterEquations, bind_assoc, pure_bind]

end Reader

/-- The bytes of a compiled circuit up to the tag of factored gates. -/
def frontBytes (r : Relation) : ByteArray :=
  headerBytes r ++ catMap slotBytes r.slots.toList ++ catMap equationBytes r.equations.toList

/-- The numbers of the front of a compiled circuit fit in the bytes that they are written in.
The paths are under `halo2_proofs/src/plonk/hinoki/`. -/
structure FrontFits (r : Relation) : Prop where
  /-- The eight numbers at the start are below `2 ^ 64`: `relation_input` writes each, a
  `usize`, `as u64` (`proof/keygen.rs:149`, `:151-162`), and a `usize` has at most 64 bits on
  every target of Rust. -/
  counts : ∀ n ∈ [r.bits, r.rows, r.adviceLength, r.slots.size, r.equations.size,
    r.products.size, r.publicCells.size, r.instanceColumns], n < 2 ^ 64
  /-- The first bit and the width of each slot are below `2 ^ 64`: `usize`s written `as u64`
  (`proof/keygen.rs:163-165`). -/
  slots : ∀ slot ∈ r.slots.toList, slot.bit < 2 ^ 64 ∧ slot.width < 2 ^ 64
  /-- Each equation has fewer than `2 ^ 64` terms, a length written `as u64`
  (`proof/keygen.rs:169`), and each term's slot is below `2 ^ 32`: it is a `Var`, which is
  `u32` (`circuit/relation/mod.rs:29`), written in its 4 bytes (`proof/keygen.rs:171`). -/
  terms : ∀ equation ∈ r.equations.toList, equation.linear.length < 2 ^ 64
    ∧ ∀ term ∈ equation.linear, term.slot < 2 ^ 32

open Reader in
/-- **The front of a compiled circuit reads back**, for numbers that fit in their bytes. -/
theorem readsAt_front (r : Relation) (h : r.FrontFits) :
    ReadsAt Reader.front (frontBytes r) (Front.ofRelation r) := by
  have h64 : ∀ n, n < 2 ^ 64 → n < 256 ^ 8 := fun n hn => lt_of_lt_of_eq hn (by decide)
  have hc := h.counts
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  have hslots := readsAt_many (do
      let bit ← u64
      let width ← u64
      return ({ bit := bit, width := width } : Slot)) slotBytes r.slots.toList (by
    intro slot hslot
    exact readsAt_of_eq (readsAt_bind (readsAt_number (h64 _ (h.slots slot hslot).1))
      (readsAt_map (fun width => ({ bit := slot.bit, width := width } : Slot))
        (readsAt_number (h64 _ (h.slots slot hslot).2)))) rfl)
  have hequations := readsAt_many (do
      let constant ← field
      let linear ← Reader.form
      return ({ constant := constant, linear := linear } : Equation)) equationBytes
      r.equations.toList (by
    intro equation hequation
    exact readsAt_of_eq (readsAt_bind (readsAt_field equation.constant)
      (readsAt_map (fun linear => ({ constant := equation.constant, linear := linear } : Equation))
        (readsAt_form _ (h.terms equation hequation).1 (h.terms equation hequation).2))) rfl)
  have hbytes : frontBytes r = leBytes 8 r.bits ++ (leBytes 8 r.rows ++ (leBytes 8 r.adviceLength
      ++ (leBytes 8 r.slots.size ++ (leBytes 8 r.equations.size ++ (leBytes 8 r.products.size
      ++ (leBytes 8 r.publicCells.size ++ (leBytes 8 r.instanceColumns
      ++ (catMap slotBytes r.slots.toList ++ (catMap equationBytes r.equations.toList
      ++ ByteArray.empty))))))))) := by
    simp only [frontBytes, headerBytes, catMap_cons, catMap_nil, ByteArray.append_assoc,
      ByteArray.append_empty]
  rw [hbytes]
  unfold Reader.front
  refine readsAt_bind (readsAt_number (h64 _ h1)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h2)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h3)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h4)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h5)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h6)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h7)) ?_
  refine readsAt_bind (readsAt_number (h64 _ h8)) ?_
  refine readsAt_bind hslots ?_
  refine readsAt_bind hequations ?_
  exact readsAt_pure _

end Relation

/-- What `Relation.parse` checks of a compiled circuit that it has read, beside the bytes: the
shapes that no compiled circuit of halo2 has, and the counts of the binary circuit. The paths
are under `halo2_proofs/src/plonk/hinoki/`. -/
structure Relation.Compiled (r : Relation) : Prop where
  /-- Every index of the Pallas side names something that the circuit has. halo2's compiler
  makes every index from a slot, an equation or a cell that it has made, and its verifier
  indexes without asking (`Relation.inRange`); no one line of the Rust says it. -/
  inRange : r.inRange = true
  /-- Every product has two forms at least: halo2's product is a left form, a right form and
  a list of more (`FactoredProduct`, `circuit/relation/mod.rs:127-133`). -/
  productsHaveTwoForms : r.productsHaveTwoForms = true
  /-- The first equation of each query of a point selection is even (`split_lookup`,
  `circuit/relation/split_lookup.rs:147-157`). -/
  evenEquations : r.evenEquations = true
  /-- The binary section's counts are those that its own bytes give. This is how the Lean
  holds a binary circuit, and no type of the Rust: `Relation.encode` writes the bytes and not
  the counts. -/
  binaryCounted : r.binaryCounted = true
  /-- Every slot is at most 255 bits wide (`Compiler::view`, `circuit/relation/mod.rs:895-899`,
  and its callers, which `Relation.slotsWithinField` lists). -/
  slotsWithinField : r.slotsWithinField = true
  /-- Every derived wire of the binary circuit names only derived wires before it
  (`BinaryCircuitBuilder::derive`, `circuit/binary_circuit/mod.rs:635-647`). -/
  derivedInOrder : (r.binary.all (·.derivedInOrder)) = true

/-- What is left open of the reader's round trip: the reader of the parts after the equations,
started where they start in the bytes of the compiled circuit, reads the circuit and stops at
the last byte. -/
structure Relation.ReadsRest (r : Relation) : Prop where
  /-- The parts after the equations read back. -/
  afterEquations : Relation.Reader.Reads
    (Relation.Reader.afterEquations (Relation.Front.ofRelation r))
    r.encode (Relation.frontBytes r).size r r.encode.size

/-- **The reader reads a compiled circuit from its bytes**, to the last byte, if its front fits
in its bytes and the parts after the equations read back. -/
theorem Relation.reads_relation {r : Relation} (hfits : r.FrontFits) (hrest : r.ReadsRest) :
    Relation.Reader.Reads Relation.Reader.relation r.encode 0 r r.encode.size := by
  obtain ⟨suffix, hsuffix⟩ : ∃ suffix, r.encode = Relation.frontBytes r ++ suffix :=
    ⟨Relation.factoredBytes r
      ++ Relation.catMap (Relation.productBytes r.factored) r.products.toList
      ++ Relation.catMap Relation.publicCellBytes r.publicCells.toList
      ++ Relation.instanceRuleBytes r.instanceRule ++ Relation.binaryBytes r.binary
      ++ Relation.bitProductsBytes r ++ Relation.selectionsBytes r,
      by rw [Relation.encode_eq, Relation.frontBytes]; simp only [ByteArray.append_assoc]⟩
  have hfront := Relation.readsAt_front r hfits ByteArray.empty suffix
  rw [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add, ← hsuffix] at hfront
  rw [Relation.Reader.relation_eq]
  exact Relation.Reader.reads_bind hfront hrest.afterEquations

/-- **A compiled circuit reads back from its bytes**, if it has what `Relation.parse` checks
(`Relation.Compiled`), its front fits in its bytes (`Relation.FrontFits`), and the parts after
the equations read back (`Relation.ReadsRest`, which is not proved). -/
theorem Relation.parse_encode {r : Relation} (hr : r.Compiled) (hfits : r.FrontFits)
    (hrest : r.ReadsRest) : Relation.parse r.encode = .ok r := by
  have hread : (Relation.Reader.relation.run r.encode).run 0 = .ok (r, r.encode.size) :=
    Relation.reads_relation hfits hrest
  have hreadOk : Relation.read r.encode = .ok r := by
    simp [Relation.read, hread, bind, Except.bind, hr.productsHaveTwoForms, hr.evenEquations,
      hr.binaryCounted, hr.slotsWithinField, hr.derivedInOrder, pure, Except.pure]
  simp [Relation.parse, hreadOk, bind, Except.bind, hr.inRange, pure, Except.pure]

end PQZcash.Hinoki
