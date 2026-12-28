import PQZcash.Hinoki.Relation.WriteReader

/-!
# Reading back what `Relation.encode` writes

`Relation.parse` reads a compiled circuit, checks what it read, and writes it again
(`PQZcash/Hinoki/Relation/Bytes.lean`). This file proves its round trip on the bytes that
`Relation.encode` writes, part by part, in the reader's order, with the lemmas of
`PQZcash/Hinoki/Relation/WriteReader.lean`.

`Relation.encode_eq` writes the bytes of a compiled circuit as the bytes of its parts, one after
another. `Relation.readsAt_front` reads back the first parts: the eight numbers, the slots and
the equations. `Relation.reads_afterEquations` reads back the next: the tag of factored gates,
the products and the public cells, and `Relation.reads_afterPublic` the rule of the public
inputs. Where a tag is not written, the reader looks at the next bytes, and
`Relation.factoredTag_absent`, `Relation.readsAt_rowLimit` and `Relation.restAfterRule_ne` show
that they are not the tag.
Both are for numbers that fit in their bytes (`Relation.Fits`), which halo2's types give.
`Relation.parse_encode` gives the round trip from them, from what the checks of
`Relation.parse` ask of the circuit (`Relation.Compiled`), which halo2's compiler guarantees,
and from the reading of the parts that are left (`Relation.ReadsRest`).

## What is proved, and what is not

Proved: `Relation.encode_eq`, `Relation.readsAt_front`, `Relation.factoredTag_absent`,
`Relation.reads_afterEquations`, `Relation.reads_afterPublic`, `Relation.reads_relation` and
`Relation.parse_encode`.

Not proved: that the reader reads back the parts after the rule of the public inputs: the binary
circuit, the bit products and the point selections. `Relation.ReadsRest`
holds it, and `Relation.parse_encode` takes it as a hypothesis.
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

section

open Reader

/-- The byte `i` of a number written in `width` bytes is its digit `i` in base 256. -/
theorem getElem!_leBytes (width n i : ℕ) (h : i < width) :
    (leBytes width n)[i]! = UInt8.ofNat (n / 256 ^ i % 256) := by
  induction width generalizing n i with
  | zero => omega
  | succ width ih =>
    rw [leBytes, putLE, putLE_eq]
    cases i with
    | zero =>
      rw [getElem!_append_left (by rw [ByteArray.size_push]; omega)]
      have := ByteArray.getElem!_push_eq ByteArray.empty (UInt8.ofNat (n % 256))
      rw [ByteArray.size_empty] at this
      rw [this, pow_zero, Nat.div_one]
    | succ i =>
      have hsize : (ByteArray.empty.push (UInt8.ofNat (n % 256))).size = 1 := by
        rw [ByteArray.size_push, ByteArray.size_empty]
      have hbyte := getElem!_append_right (ByteArray.empty.push (UInt8.ofNat (n % 256)))
        (putLE .empty width (n / 256)) i
      rw [hsize, Nat.add_comm 1 i] at hbyte
      rw [hbyte, ← leBytes, ih _ _ (by omega), pow_succ', Nat.div_div_eq_div_mul]

/-- A number written in `width` bytes is `width` bytes. -/
theorem size_leBytes (width n : ℕ) : (leBytes width n).size = width := by
  rw [leBytes, size_putLE, ByteArray.size_empty, Nat.zero_add]

/-- Bytes that start with a byte that is not the byte of a tag at the same place do not
start with the tag. -/
theorem extract_ne_of_getElem!_ne {x y tag : ByteArray} {i : ℕ} (hx : i < x.size)
    (htag : i < tag.size) (h : x[i]! ≠ tag[i]!) : (x ++ y).extract 0 tag.size ≠ tag := by
  intro heq
  apply h
  have hi : i < ((x ++ y).extract 0 tag.size).size := by rw [heq]; exact htag
  have hxy : i < (x ++ y).size := by rw [ByteArray.size_append]; omega
  rw [← getElem!_append_left (b := y) hx]
  conv_rhs => rw [← heq]
  rw [getElem!_pos ((x ++ y).extract 0 tag.size) i hi, ByteArray.getElem_extract,
    getElem!_pos (x ++ y) i hxy]
  simp

/-- The last of the 8 bytes of a number below `2 ^ 62` is below 64. -/
theorem byte_lt_of_lt (n : ℕ) (hn : n < 2 ^ 62) : (leBytes 8 n)[7]!.toNat < 64 := by
  rw [getElem!_leBytes _ _ _ (by decide), UInt8.toNat_ofNat']
  have h7 : (256 : ℕ) ^ 7 = 72057594037927936 := by decide
  have h62 : (2 : ℕ) ^ 62 = 4611686018427387904 := by decide
  rw [h7]
  rw [h62] at hn
  omega

/-- The bytes of a shape of the public inputs start with its tag. -/
theorem instanceRuleBytes_shape (columns : List (List InstanceValue)) :
    ∃ rest, instanceRuleBytes (.shape columns) = "BitZ instance shape v1".toUTF8 ++ rest := by
  unfold instanceRuleBytes
  simp only [putInstanceRule]
  rw [foldl_appending _ ?hcolumn, putU64, putLE_eq, ByteArray.empty_append,
    ByteArray.append_assoc]
  · exact ⟨_, rfl⟩
  · intro out column
    rw [foldl_appending _ ?hcell, foldl_appending _ ?hcell _ (putU64 .empty _), putU64, putU64,
      putLE_eq out, ByteArray.append_assoc]
    intro out cell
    cases cell <;>
    · show (out.push _).push _ = out ++ (ByteArray.empty.push _).push _
      rw [push_eq (out.push _), push_eq out, push_eq (ByteArray.empty.push _),
        ByteArray.append_assoc]

/-- The bytes of a row limit are its tag and the limit. -/
theorem instanceRuleBytes_rowLimit (rows : ℕ) :
    instanceRuleBytes (.rowLimit rows) = "BitZ instance row limit v1".toUTF8 ++ leBytes 8 rows := by
  simp only [instanceRuleBytes, putInstanceRule, putU64, putLE_eq_leBytes, ByteArray.empty_append]

/-- A circuit that declares nothing of its public inputs writes nothing of them. -/
theorem instanceRuleBytes_none : instanceRuleBytes .none = .empty := rfl

/-- The tag of factored gates. -/
abbrev factoredTag : ByteArray := "factored Pallas gates v1".toUTF8

/-- Bytes that start with a tag whose first byte is not that of the tag of factored gates do
not start with the tag of factored gates. -/
theorem tag_ne (tag : String) (rest : ByteArray) (htag : 0 < tag.toUTF8.size)
    (h : tag.toUTF8[0]! ≠ factoredTag[0]!) :
    (tag.toUTF8 ++ rest).extract 0 factoredTag.size ≠ factoredTag :=
  extract_ne_of_getElem!_ne htag (by decide) h

/-- The products and the public cells of a compiled circuit fit in the bytes that they are
written in, and those of a circuit without factored gates have two forms. The paths are under
`halo2_proofs/src/plonk/hinoki/`. -/
structure ProductsFit (r : Relation) : Prop where
  /-- The equation of each product is below `2 ^ 62`: it is an index of `equations`
  (`proof/keygen.rs:179`), a `Vec<Equation>`, and an `Equation` is a `Coefficient` and a
  `Range<usize>` (`circuit/relation/mod.rs:318-321`), at least 16 bytes, so the vector has
  fewer than `2 ^ 63 / 16` entries. -/
  equation : ∀ product ∈ r.products.toList, product.equation < 2 ^ 62
  /-- The number of forms, the number of terms of each form, and each term's slot fit: two
  `usize`s written `as u64` (`proof/keygen.rs:181`, `:184`) and a `Var`, which is `u32`
  (`circuit/relation/mod.rs:29`, written at `proof/keygen.rs:186`). -/
  forms : ∀ product ∈ r.products.toList, product.forms.length < 2 ^ 64
    ∧ ∀ form ∈ product.forms, form.length < 2 ^ 64 ∧ ∀ term ∈ form, term.slot < 2 ^ 32
  /-- Without factored gates a product has two forms: `Compiler::mul` materializes both
  operands unless the gates are factored (`circuit/relation/mod.rs:1009-1016`), so the one
  product that it pushes is the one with `extra: Vec::new()` (`:1026-1032`). The reader reads
  two forms without their number then (`proof/keygen.rs:180-182`). -/
  twoForms : r.factored = false → ∀ product ∈ r.products.toList, product.forms.length = 2
  /-- The equation of each public cell is below `2 ^ 62`, an index of `equations`
  (`proof/keygen.rs:198`), as for a product. -/
  publicEquation : ∀ cell ∈ r.publicCells.toList, cell.equation < 2 ^ 62
  /-- Each cell is below `2 ^ 32`: it is a `Cell`, which is `u32` (`circuit/layout.rs:12`),
  written in its 4 bytes (`proof/keygen.rs:199`). -/
  publicCell : ∀ cell ∈ r.publicCells.toList, cell.cell < 2 ^ 32

/-- **The tag of factored gates is not read where it is not written.** In a circuit without
factored gates the bytes after the equations do not start with the tag, if the equation of
the first product, or of the first public cell if there is no product, is below `2 ^ 62`. The
tag's eighth byte is `d`, 100, and the last byte of such an index is below 64. Without products
or public cells, the bytes start with another tag, or there are none. -/
theorem factoredTag_absent (r : Relation) (h : r.ProductsFit) :
    (catMap (productBytes false) r.products.toList ++ (catMap publicCellBytes r.publicCells.toList
      ++ (instanceRuleBytes r.instanceRule ++ (binaryBytes r.binary ++ (bitProductsBytes r
      ++ selectionsBytes r))))).extract 0 factoredTag.size ≠ factoredTag := by
  have hbyte7 : factoredTag[7]!.toNat = 100 := by decide
  cases hp : r.products.toList with
  | cons product products =>
    have hlt := byte_lt_of_lt _ (h.equation product (by rw [hp]; exact List.mem_cons_self ..))
    rw [catMap_cons, ByteArray.append_assoc]
    refine extract_ne_of_getElem!_ne (i := 7) ?_ (by decide) ?_
    · show 7 < (leBytes 8 product.equation ++ _).size
      rw [ByteArray.size_append, size_leBytes]; omega
    · show (leBytes 8 product.equation ++ _)[7]! ≠ _
      rw [getElem!_append_left (by rw [size_leBytes]; omega)]
      intro heq
      rw [heq] at hlt
      omega
  | nil =>
    rw [catMap_nil, ByteArray.empty_append]
    cases hc : r.publicCells.toList with
    | cons cell cells =>
      have hlt := byte_lt_of_lt _ (h.publicEquation cell (by rw [hc]; exact List.mem_cons_self ..))
      rw [catMap_cons, ByteArray.append_assoc]
      refine extract_ne_of_getElem!_ne (i := 7) ?_ (by decide) ?_
      · show 7 < (leBytes 8 cell.equation ++ _).size
        rw [ByteArray.size_append, size_leBytes]; omega
      · show (leBytes 8 cell.equation ++ _)[7]! ≠ _
        rw [getElem!_append_left (by rw [size_leBytes]; omega)]
        intro heq
        rw [heq] at hlt
        omega
    | nil =>
      rw [catMap_nil, ByteArray.empty_append]
      cases hrule : r.instanceRule with
      | shape columns =>
        obtain ⟨rest, hrest⟩ := instanceRuleBytes_shape columns
        rw [hrest, ByteArray.append_assoc]
        exact tag_ne _ _ (by decide) (by decide)
      | rowLimit rows =>
        rw [instanceRuleBytes_rowLimit, ByteArray.append_assoc]
        exact tag_ne _ _ (by decide) (by decide)
      | none =>
        rw [instanceRuleBytes_none, ByteArray.empty_append]
        cases hb : r.binary with
        | some binary =>
          simp only [binaryBytes, ByteArray.append_assoc]
          exact tag_ne _ _ (by decide) (by decide)
        | none =>
          simp only [binaryBytes, ByteArray.empty_append]
          by_cases hbp : r.bitProducts.isEmpty
          · simp only [bitProductsBytes, hbp, ite_true, ByteArray.empty_append]
            by_cases hs : r.selections.isEmpty
            · simp only [selectionsBytes, hs, ite_true]
              intro heq
              have := congrArg ByteArray.size heq
              simp at this
              exact absurd this (by decide)
            · simp only [selectionsBytes, hs, Bool.false_eq_true, ite_false,
                ByteArray.append_assoc]
              exact tag_ne _ _ (by decide) (by decide)
          · simp only [bitProductsBytes, hbp, Bool.false_eq_true, ite_false,
              ByteArray.append_assoc]
            exact tag_ne _ _ (by decide) (by decide)

namespace Reader

/-- Read the rest of a compiled circuit after its public cells: the last lines of
`Relation.Reader.relation`. -/
def afterPublic (front : Front) (factored : Bool) (products : Array Product)
    (publicCells : Array PublicCell) : Reader Relation := do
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
/-- Read a product: the reader's loop body in `Relation.Reader.relation`. -/
def productReader (factored : Bool) : Reader Product := do
  let equation ← u64
  let forms ← many (← if factored then u64 else pure 2) form
  let coefficient ← field
  return ({ equation := equation, forms := forms.toList, coefficient := coefficient } : Product)

/-- Read a public cell: the reader's loop body in `Relation.Reader.relation`. -/
def publicCellReader : Reader PublicCell := do
  let equation ← u64
  let cell ← u32
  return ({ equation := equation, cell := cell } : PublicCell)

/-- The reader of the parts after the equations reads the tag of factored gates, the products
and the public cells, and then the rest. -/
theorem afterEquations_eq (front : Front) : afterEquations front = (do
    let factored ← tag? "factored Pallas gates v1"
    let products ← many front.productCount (productReader factored)
    let publicCells ← many front.publicCount publicCellReader
    afterPublic front factored products publicCells) := rfl

end Reader

/-- **A product reads back**, for an equation below `2 ^ 62`, forms that fit in their bytes,
and two forms in a circuit without factored gates. -/
theorem readsAt_product (factored : Bool) (product : Product)
    (hequation : product.equation < 2 ^ 62)
    (hforms : product.forms.length < 2 ^ 64
      ∧ ∀ form ∈ product.forms, form.length < 2 ^ 64 ∧ ∀ term ∈ form, term.slot < 2 ^ 32)
    (htwo : factored = false → product.forms.length = 2) :
    ReadsAt (productReader factored) (productBytes factored product) product := by
  have h64 : ∀ n, n < 2 ^ 64 → n < 256 ^ 8 := fun n hn => lt_of_lt_of_eq hn (by decide)
  have hequation' : product.equation < 256 ^ 8 := h64 _ (lt_trans hequation (by decide))
  have hmany := readsAt_many Reader.form formBytes product.forms (fun form hform =>
    readsAt_form form (hforms.2 form hform).1 (hforms.2 form hform).2)
  have hvalue : (⟨product.equation, product.forms.toArray.toList, product.coefficient⟩ : Product)
      = product := rfl
  unfold productReader
  cases factored with
  | true =>
    refine readsAt_of_value_eq ?_ hvalue
    refine readsAt_bind (readsAt_number hequation') ?_
    refine readsAt_bind (readsAt_number (h64 _ hforms.1)) ?_
    refine readsAt_bind hmany ?_
    exact readsAt_map _ (readsAt_field product.coefficient)
  | false =>
    rw [htwo rfl] at hmany
    refine readsAt_of_value_eq (readsAt_of_eq ?_ (x := leBytes 8 product.equation
      ++ (ByteArray.empty ++ (catMap formBytes product.forms
        ++ leBytes 32 product.coefficient.val))) ?_) hvalue
    · refine readsAt_bind (readsAt_number hequation') ?_
      refine readsAt_bind (readsAt_pure 2) ?_
      refine readsAt_bind hmany ?_
      exact readsAt_map _ (readsAt_field product.coefficient)
    · simp only [productBytes, Bool.false_eq_true, ite_false, ByteArray.empty_append]

/-- **A public cell reads back**, for an equation below `2 ^ 62` and a cell below `2 ^ 32`. -/
theorem readsAt_publicCell (cell : PublicCell) (hequation : cell.equation < 2 ^ 62)
    (hcell : cell.cell < 2 ^ 32) : ReadsAt publicCellReader (publicCellBytes cell) cell :=
  readsAt_bind (readsAt_number (lt_trans hequation (by decide)))
    (readsAt_map (fun c => ({ equation := cell.equation, cell := c } : PublicCell))
      (readsAt_number (lt_of_lt_of_eq hcell (by decide))))

/-- The bytes of a compiled circuit up to the rule of its public inputs. -/
def productsEnd (r : Relation) : ByteArray :=
  frontBytes r ++ factoredBytes r ++ catMap (productBytes r.factored) r.products.toList
    ++ catMap publicCellBytes r.publicCells.toList

/-- **The tag of factored gates, the products and the public cells read back**, for a circuit
whose products and public cells fit (`Relation.ProductsFit`), if the parts after them read
back. -/
theorem reads_afterEquations (r : Relation) (h : r.ProductsFit)
    (hrest : Reads (Reader.afterPublic (Front.ofRelation r) r.factored r.products r.publicCells)
      r.encode (productsEnd r).size r r.encode.size) :
    Reads (Reader.afterEquations (Front.ofRelation r)) r.encode (frontBytes r).size r
      r.encode.size := by
  have henc : r.encode = frontBytes r ++ (factoredBytes r
      ++ (catMap (productBytes r.factored) r.products.toList
      ++ (catMap publicCellBytes r.publicCells.toList ++ (instanceRuleBytes r.instanceRule
      ++ (binaryBytes r.binary ++ (bitProductsBytes r ++ selectionsBytes r)))))) := by
    rw [encode_eq, frontBytes]; simp only [ByteArray.append_assoc]
  have htag : Reads (tag? "factored Pallas gates v1") r.encode (frontBytes r).size r.factored
      (frontBytes r ++ factoredBytes r).size := by
    cases hf : r.factored with
    | false =>
      have hfb : factoredBytes r = .empty := by
        simp only [factoredBytes, hf, Bool.false_eq_true, ite_false]
      have habsent := factoredTag_absent r h
      rw [henc, hfb, ByteArray.empty_append, ByteArray.append_empty, hf]
      exact reads_tag_absent _ (frontBytes r) _ habsent
    | true =>
      have hfb : factoredBytes r = "factored Pallas gates v1".toUTF8 := by
        simp only [factoredBytes, hf, ite_true]
      have := readsAt_tag "factored Pallas gates v1" (frontBytes r)
        (catMap (productBytes r.factored) r.products.toList
          ++ (catMap publicCellBytes r.publicCells.toList ++ (instanceRuleBytes r.instanceRule
          ++ (binaryBytes r.binary ++ (bitProductsBytes r ++ selectionsBytes r)))))
      rw [henc, hfb, ByteArray.size_append, ← ByteArray.append_assoc]
      exact this
  have hproducts : Reads (many r.products.size (productReader r.factored)) r.encode
      (frontBytes r ++ factoredBytes r).size r.products
      (frontBytes r ++ factoredBytes r
        ++ catMap (productBytes r.factored) r.products.toList).size := by
    have := readsAt_many (productReader r.factored) (productBytes r.factored) r.products.toList
      (fun product hproduct => readsAt_product _ product (h.equation product hproduct)
        (h.forms product hproduct) (fun hf => h.twoForms hf product hproduct))
      (frontBytes r ++ factoredBytes r)
      (catMap publicCellBytes r.publicCells.toList ++ (instanceRuleBytes r.instanceRule
          ++ (binaryBytes r.binary ++ (bitProductsBytes r ++ selectionsBytes r))))
    rw [henc, ByteArray.size_append (a := frontBytes r ++ factoredBytes r)]
    simp only [ByteArray.append_assoc] at this ⊢
    exact this
  have hpublic : Reads (many r.publicCells.size publicCellReader) r.encode
      (frontBytes r ++ factoredBytes r ++ catMap (productBytes r.factored) r.products.toList).size
      r.publicCells (productsEnd r).size := by
    have := readsAt_many publicCellReader publicCellBytes r.publicCells.toList
      (fun cell hcell => readsAt_publicCell cell (h.publicEquation cell hcell)
        (h.publicCell cell hcell))
      (frontBytes r ++ factoredBytes r ++ catMap (productBytes r.factored) r.products.toList)
      (instanceRuleBytes r.instanceRule
          ++ (binaryBytes r.binary ++ (bitProductsBytes r ++ selectionsBytes r)))
    rw [henc, productsEnd, ByteArray.size_append (a := frontBytes r ++ factoredBytes r
      ++ catMap (productBytes r.factored) r.products.toList)]
    simp only [ByteArray.append_assoc] at this ⊢
    exact this
  rw [Reader.afterEquations_eq]
  exact reads_bind htag (reads_bind hproducts (reads_bind hpublic hrest))



/-- Two folds agree if their steps agree. -/
theorem foldl_congr_fun {α : Type} {f g : ByteArray → α → ByteArray}
    (h : ∀ out value, f out value = g out value) (values : List α) (init : ByteArray) :
    values.foldl f init = values.foldl g init := by
  rw [show f = g from funext fun out => funext (h out)]

/-- A number in one byte is that byte. -/
theorem leBytes_one (n : ℕ) : leBytes 1 n = ByteArray.empty.push (UInt8.ofNat n) := by
  show ByteArray.empty.push (UInt8.ofNat (n % 256)) = _
  congr 1
  exact UInt8.toNat_inj.mp (by simp only [UInt8.toNat_ofNat']; omega)

/-- The two bytes of the bound of a public input: its kind and its bits. -/
def cellBytes : InstanceValue → ByteArray
  | .field => leBytes 1 0 ++ leBytes 1 0
  | .unsigned bits => leBytes 1 1 ++ leBytes 1 bits
  | .signed bits => leBytes 1 2 ++ leBytes 1 bits

/-- The bytes of a column of the shape of the public inputs: the number of its cells and
their bounds. -/
def columnBytes (column : List InstanceValue) : ByteArray :=
  leBytes 8 column.length ++ catMap cellBytes column

/-- The bytes of a shape of the public inputs: its tag, the number of its columns, and the
columns. -/
theorem instanceRuleBytes_shape_eq (columns : List (List InstanceValue)) :
    instanceRuleBytes (.shape columns) = "BitZ instance shape v1".toUTF8
      ++ (leBytes 8 columns.length ++ catMap columnBytes columns) := by
  unfold instanceRuleBytes
  simp only [putInstanceRule]
  rw [foldl_congr_fun (g := fun out column => out ++ columnBytes column) ?hcolumn,
    foldl_eq_catMap, putU64, putLE_eq_leBytes, ByteArray.empty_append, ByteArray.append_assoc]
  intro out column
  rw [foldl_congr_fun (g := fun out cell => out ++ cellBytes cell) ?hcell, foldl_eq_catMap,
    putU64, putLE_eq_leBytes, columnBytes, ByteArray.append_assoc]
  intro out cell
  cases cell with
  | field =>
    show (out.push 0).push 0 = out ++ (leBytes 1 0 ++ leBytes 1 0)
    rw [leBytes_one, push_eq (out.push 0), push_eq out, ByteArray.append_assoc]
    rfl
  | unsigned bits =>
    show (out.push 1).push (UInt8.ofNat bits) = out ++ (leBytes 1 1 ++ leBytes 1 bits)
    rw [leBytes_one, leBytes_one, push_eq (out.push 1), push_eq out, ByteArray.append_assoc]
    rfl
  | signed bits =>
    show (out.push 2).push (UInt8.ofNat bits) = out ++ (leBytes 1 2 ++ leBytes 1 bits)
    rw [leBytes_one, leBytes_one, push_eq (out.push 2), push_eq out, ByteArray.append_assoc]
    rfl

namespace Reader

/-- Read the bound of a public input: the reader's loop body in `Relation.Reader.instanceRule`. -/
def cellReader : Reader InstanceValue := do
  let start ← get
  let kind ← u8
  let bits ← u8
  match kind, bits with
  | 0, 0 => return InstanceValue.field
  | 1, bits => return InstanceValue.unsigned bits
  | 2, bits => return InstanceValue.signed bits
  | _, _ => throw s!"the two bytes at {start} are no bound of a public input"

/-- Read a column of the shape of the public inputs, as `Relation.Reader.instanceRule` does. -/
def columnReader : Reader (List InstanceValue) := do
  let cells ← many (← u64) cellReader
  return cells.toList

/-- Read a shape of the public inputs after its tag, as `Relation.Reader.instanceRule` does. -/
def shapeReader : Reader InstanceRule := do
  let shape ← many (← u64) columnReader
  return .shape shape.toList

/-- Read what a key declares of its public inputs if it is not a shape, as
`Relation.Reader.instanceRule` does. -/
def noShapeReader (columns : ℕ) : Reader InstanceRule := do
  if ← tag? "BitZ instance row limit v1" then
    if columns = 0 then throw "a circuit without instance columns has a row limit"
    return .rowLimit (← u64)
  else
    if columns ≠ 0 then throw "a circuit with instance columns declares nothing of them"
    return .none

/-- The reader of the rule of the public inputs reads a shape after its tag, and else the
rest. -/
theorem instanceRule_eq (columns : ℕ) : instanceRule columns = (do
    if ← tag? "BitZ instance shape v1" then shapeReader else noShapeReader columns) := rfl

/-- A reader that looks at its position first reads what it reads from every position. -/
theorem readsAt_get_bind {α : Type} {f : ℕ → Reader α} {x : ByteArray} {value : α}
    (h : ∀ start, ReadsAt (f start) x value) : ReadsAt (get >>= f) x value :=
  fun before after => h before.size before after

end Reader

/-- **The bound of a public input reads back**, for bits below 256. -/
theorem readsAt_cell (cell : InstanceValue)
    (hbits : ∀ bits, (cell = .unsigned bits ∨ cell = .signed bits) → bits < 256) :
    ReadsAt cellReader (cellBytes cell) cell := by
  unfold cellReader
  refine readsAt_get_bind fun start => ?_
  cases cell with
  | field =>
    exact readsAt_of_eq (readsAt_bind (readsAt_number (n := 0) (by decide))
      (readsAt_bind (readsAt_number (n := 0) (by decide)) (readsAt_pure _))) (by
        rw [ByteArray.append_empty]; rfl)
  | unsigned bits =>
    exact readsAt_of_eq (readsAt_bind (readsAt_number (n := 1) (by decide))
      (readsAt_bind (readsAt_number (n := bits) (by simpa using hbits bits (.inl rfl)))
        (readsAt_pure _))) (by rw [ByteArray.append_empty]; rfl)
  | signed bits =>
    exact readsAt_of_eq (readsAt_bind (readsAt_number (n := 2) (by decide))
      (readsAt_bind (readsAt_number (n := bits) (by simpa using hbits bits (.inr rfl)))
        (readsAt_pure _))) (by rw [ByteArray.append_empty]; rfl)

namespace Reader

/-- Read the rest of a compiled circuit after the rule of its public inputs: the last lines
of `Relation.Reader.relation`. -/
def afterRule (front : Front) (factored : Bool) (products : Array Product)
    (publicCells : Array PublicCell) (instanceRule : InstanceRule) : Reader Relation := do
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
/-- The reader of the parts after the public cells reads the rule of the public inputs, and
then the rest. -/
theorem afterPublic_eq (front : Front) (factored : Bool) (products : Array Product)
    (publicCells : Array PublicCell) : afterPublic front factored products publicCells
      = (instanceRule front.instanceColumns >>= afterRule front factored products publicCells) :=
  rfl

end Reader

/-- The rule of the public inputs of a compiled circuit fits in the bytes that it is written in,
and agrees with the number of instance columns as halo2 writes it. The paths are under
`halo2_proofs/src/plonk/hinoki/`. -/
structure InstanceFits (r : Relation) : Prop where
  /-- The numbers of columns and of cells fit, and the bits of each bound are below 256:
  `InstanceShape::bind` writes the two lengths `as u64` (`instance.rs:57`, `:59`), and the
  bits are a `u8` (`instance.rs:77`, `:84`). -/
  shape : ∀ columns, r.instanceRule = .shape columns → columns.length < 2 ^ 64
    ∧ ∀ column ∈ columns, column.length < 2 ^ 64
      ∧ ∀ bits, (InstanceValue.unsigned bits ∈ column ∨ InstanceValue.signed bits ∈ column)
        → bits < 256
  /-- A row limit is written only for a circuit with instance columns, and the limit is a
  `usize` written `as u64` (`proof/keygen.rs:203-207`). -/
  rowLimit : ∀ rows, r.instanceRule = .rowLimit rows → r.instanceColumns ≠ 0 ∧ rows < 2 ^ 64
  /-- Nothing is written only for a circuit without instance columns (`proof/keygen.rs:201-208`).
  -/
  none : r.instanceRule = .none → r.instanceColumns = 0

/-- **A shape of the public inputs reads back**, for numbers that fit in their bytes. -/
theorem readsAt_shape (columns : ℕ) (shape : List (List InstanceValue))
    (h : shape.length < 2 ^ 64 ∧ ∀ column ∈ shape, column.length < 2 ^ 64
      ∧ ∀ bits, (InstanceValue.unsigned bits ∈ column ∨ InstanceValue.signed bits ∈ column)
        → bits < 256) :
    ReadsAt (Reader.instanceRule columns) (instanceRuleBytes (.shape shape)) (.shape shape) := by
  have h64 : ∀ n, n < 2 ^ 64 → n < 256 ^ 8 := fun n hn => lt_of_lt_of_eq hn (by decide)
  rw [instanceRuleBytes_shape_eq, instanceRule_eq]
  refine readsAt_bind (readsAt_tag _) ?_
  show ReadsAt shapeReader _ _
  unfold shapeReader
  refine readsAt_of_value_eq (readsAt_bind (readsAt_number (h64 _ h.1))
    (readsAt_map (fun s => InstanceRule.shape s.toList)
      (readsAt_many columnReader columnBytes shape ?_))) (by simp)
  intro column hcolumn
  unfold columnReader
  refine readsAt_of_value_eq (readsAt_bind (readsAt_number (h64 _ (h.2 column hcolumn).1))
    (readsAt_map (fun cells => cells.toList)
      (readsAt_many cellReader cellBytes column fun cell hcell => readsAt_cell cell ?_))) (by simp)
  intro bits hbits
  rcases hbits with hbits | hbits <;> subst hbits
  · exact (h.2 column hcolumn).2 bits (.inl hcell)
  · exact (h.2 column hcolumn).2 bits (.inr hcell)

/-- A row limit reads back after the place of a shape, in a circuit with instance columns. -/
theorem readsAt_noShape_rowLimit (columns rows : ℕ) (hcolumns : columns ≠ 0)
    (hrows : rows < 2 ^ 64) :
    ReadsAt (noShapeReader columns) ("BitZ instance row limit v1".toUTF8 ++ leBytes 8 rows)
      (.rowLimit rows) := by
  unfold noShapeReader
  refine readsAt_bind (readsAt_tag _) ?_
  simp only [ite_true, hcolumns, ite_false]
  exact readsAt_map _ (readsAt_number (lt_of_lt_of_eq hrows (by decide)))

/-- **A row limit reads back**, in a circuit with instance columns: the reader looks for the
tag of a shape, and the 15th byte of the tag of a row limit is not that of a shape. -/
theorem readsAt_rowLimit (columns rows : ℕ) (hcolumns : columns ≠ 0) (hrows : rows < 2 ^ 64) :
    ReadsAt (Reader.instanceRule columns) (instanceRuleBytes (.rowLimit rows))
      (.rowLimit rows) := by
  rw [instanceRuleBytes_rowLimit]
  intro before after
  have hne : ("BitZ instance row limit v1".toUTF8 ++ (leBytes 8 rows ++ after)).extract 0
      "BitZ instance shape v1".toUTF8.size ≠ "BitZ instance shape v1".toUTF8 :=
    extract_ne_of_getElem!_ne (i := 14) (by decide) (by decide) (by decide)
  have habsent := reads_tag_absent "BitZ instance shape v1" before
    ("BitZ instance row limit v1".toUTF8 ++ (leBytes 8 rows ++ after)) hne
  have hrest := readsAt_noShape_rowLimit columns rows hcolumns hrows before after
  rw [instanceRule_eq]
  simp only [ByteArray.append_assoc] at habsent hrest ⊢
  exact reads_bind habsent hrest

/-- **Nothing declared reads back as nothing**, in a circuit without instance columns, if the
bytes that follow start with neither tag. -/
theorem reads_instanceRule_none (columns : ℕ) (hcolumns : columns = 0) (before after : ByteArray)
    (hshape : after.extract 0 "BitZ instance shape v1".toUTF8.size
      ≠ "BitZ instance shape v1".toUTF8)
    (hrow : after.extract 0 "BitZ instance row limit v1".toUTF8.size
      ≠ "BitZ instance row limit v1".toUTF8) :
    Reads (Reader.instanceRule columns) (before ++ after) before.size .none before.size := by
  rw [instanceRule_eq]
  refine reads_bind (reads_tag_absent _ before after hshape) ?_
  show Reads (noShapeReader columns) _ _ _ _
  unfold noShapeReader
  refine reads_bind (reads_tag_absent _ before after hrow) ?_
  simp only [Bool.false_eq_true, ite_false, hcolumns, ne_eq, not_true_eq_false]
  rfl

/-- The bytes after the rule of the public inputs do not start with a tag whose first byte is
`B`: they start with another tag, or there are none. -/
theorem restAfterRule_ne (r : Relation) (tag : ByteArray) (hsize : 0 < tag.size)
    (h0 : tag[0]!.toNat = 66) :
    (binaryBytes r.binary ++ (bitProductsBytes r ++ selectionsBytes r)).extract 0 tag.size
      ≠ tag := by
  have hfirst : ∀ (s : String) (rest : ByteArray), 0 < s.toUTF8.size →
      s.toUTF8[0]!.toNat ≠ 66 → (s.toUTF8 ++ rest).extract 0 tag.size ≠ tag :=
    fun s rest hs hne => extract_ne_of_getElem!_ne hs hsize (fun heq => hne (by rw [heq, h0]))
  cases hb : r.binary with
  | some binary =>
    simp only [binaryBytes, ByteArray.append_assoc]
    exact hfirst _ _ (by decide) (by decide)
  | none =>
    simp only [binaryBytes, ByteArray.empty_append]
    by_cases hbp : r.bitProducts.isEmpty
    · simp only [bitProductsBytes, hbp, ite_true, ByteArray.empty_append]
      by_cases hs : r.selections.isEmpty
      · simp only [selectionsBytes, hs, ite_true]
        intro heq
        have := congrArg ByteArray.size heq
        rw [ByteArray.size_extract, ByteArray.size_empty] at this
        omega
      · simp only [selectionsBytes, hs, Bool.false_eq_true, ite_false, ByteArray.append_assoc]
        exact hfirst _ _ (by decide) (by decide)
    · simp only [bitProductsBytes, hbp, Bool.false_eq_true, ite_false, ByteArray.append_assoc]
      exact hfirst _ _ (by decide) (by decide)

/-- The bytes of a compiled circuit up to its binary circuit. -/
def ruleEnd (r : Relation) : ByteArray := productsEnd r ++ instanceRuleBytes r.instanceRule

/-- **The rule of the public inputs reads back**, for a circuit whose rule fits
(`Relation.InstanceFits`), if the parts after it read back. -/
theorem reads_afterPublic (r : Relation) (h : r.InstanceFits)
    (hrest : Reads (Reader.afterRule (Front.ofRelation r) r.factored r.products r.publicCells
      r.instanceRule) r.encode (ruleEnd r).size r r.encode.size) :
    Reads (Reader.afterPublic (Front.ofRelation r) r.factored r.products r.publicCells) r.encode
      (productsEnd r).size r r.encode.size := by
  have henc : r.encode = productsEnd r ++ instanceRuleBytes r.instanceRule
      ++ (binaryBytes r.binary ++ (bitProductsBytes r ++ selectionsBytes r)) := by
    rw [encode_eq, productsEnd, frontBytes]; simp only [ByteArray.append_assoc]
  have hrule : Reads (Reader.instanceRule r.instanceColumns) r.encode (productsEnd r).size
      r.instanceRule (ruleEnd r).size := by
    rw [ruleEnd, ByteArray.size_append, henc]
    cases hr : r.instanceRule with
    | shape shape =>
      exact readsAt_shape _ shape (h.shape shape hr) _ _
    | rowLimit rows =>
      exact readsAt_rowLimit _ rows (h.rowLimit rows hr).1 (h.rowLimit rows hr).2 _ _
    | none =>
      rw [instanceRuleBytes_none, ByteArray.append_empty, ByteArray.size_empty, Nat.add_zero]
      exact reads_instanceRule_none _ (h.none hr) _ _
        (restAfterRule_ne r _ (by decide) (by decide))
        (restAfterRule_ne r _ (by decide) (by decide))
  rw [Reader.afterPublic_eq]
  exact reads_bind hrule hrest


end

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

/-- The numbers of a compiled circuit fit in the bytes that they are written in, as far as the
round trip is proved: its front (`Relation.FrontFits`), its products and public cells
(`Relation.ProductsFit`), and the rule of its public inputs (`Relation.InstanceFits`). -/
structure Relation.Fits (r : Relation) : Prop where
  /-- The front fits. -/
  front : r.FrontFits
  /-- The products and the public cells fit. -/
  products : r.ProductsFit
  /-- The rule of the public inputs fits. -/
  instanceRule : r.InstanceFits

/-- What is left open of the reader's round trip: the reader of the parts after the rule of
the public inputs, started where they start in the bytes of the compiled circuit, reads the
circuit and stops at the last byte. Those parts are the binary circuit, the bit products and
the point selections. -/
structure Relation.ReadsRest (r : Relation) : Prop where
  /-- The parts after the rule of the public inputs read back. -/
  afterRule : Relation.Reader.Reads
    (Relation.Reader.afterRule (Relation.Front.ofRelation r) r.factored r.products
      r.publicCells r.instanceRule) r.encode (Relation.ruleEnd r).size r r.encode.size

/-- **The reader reads a compiled circuit from its bytes**, to the last byte, if its numbers
fit in their bytes and the parts after the rule of the public inputs read back. -/
theorem Relation.reads_relation {r : Relation} (hfits : r.Fits) (hrest : r.ReadsRest) :
    Relation.Reader.Reads Relation.Reader.relation r.encode 0 r r.encode.size := by
  obtain ⟨suffix, hsuffix⟩ : ∃ suffix, r.encode = Relation.frontBytes r ++ suffix :=
    ⟨Relation.factoredBytes r
      ++ Relation.catMap (Relation.productBytes r.factored) r.products.toList
      ++ Relation.catMap Relation.publicCellBytes r.publicCells.toList
      ++ Relation.instanceRuleBytes r.instanceRule ++ Relation.binaryBytes r.binary
      ++ Relation.bitProductsBytes r ++ Relation.selectionsBytes r,
      by rw [Relation.encode_eq, Relation.frontBytes]; simp only [ByteArray.append_assoc]⟩
  have hfront := Relation.readsAt_front r hfits.front ByteArray.empty suffix
  rw [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add, ← hsuffix] at hfront
  rw [Relation.Reader.relation_eq]
  exact Relation.Reader.reads_bind hfront
    (Relation.reads_afterEquations r hfits.products
      (Relation.reads_afterPublic r hfits.instanceRule hrest.afterRule))

/-- **A compiled circuit reads back from its bytes**, if it has what `Relation.parse` checks
(`Relation.Compiled`), its numbers fit in their bytes (`Relation.Fits`), and the parts after
the rule of the public inputs read back (`Relation.ReadsRest`, which is not proved). -/
theorem Relation.parse_encode {r : Relation} (hr : r.Compiled) (hfits : r.Fits)
    (hrest : r.ReadsRest) : Relation.parse r.encode = .ok r := by
  have hread : (Relation.Reader.relation.run r.encode).run 0 = .ok (r, r.encode.size) :=
    Relation.reads_relation hfits hrest
  have hreadOk : Relation.read r.encode = .ok r := by
    simp [Relation.read, hread, bind, Except.bind, hr.productsHaveTwoForms, hr.evenEquations,
      hr.binaryCounted, hr.slotsWithinField, hr.derivedInOrder, pure, Except.pure]
  simp [Relation.parse, hreadOk, bind, Except.bind, hr.inRange, pure, Except.pure]

end PQZcash.Hinoki
