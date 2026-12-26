import PQZcash.Hinoki.Soundness.Bridge.Columns
import PQZcash.Hinoki.Soundness.Bridge.Equation

/-!
# The BitZ bridge: the weights of the bit sumcheck are those of the columns

The bit sumcheck weighs each witness bit. `BitWeights.weightColumns` computes, at a point of the
extension of the fp64 field, the coefficient of each of the 25 mixes in that weight, in four
nested loops over two tables of the point (`PQZcash/Hinoki/BitWeights.lean`). This file proves
what the loops compute.

`tableWeight point p` is the weight that the two tables give the bit `p`: the low table at `p`
modulo its size times the high table at the quotient. With it, coefficient `k` is the sum, over
the slots, of the products of digit `h` of the slot's weight and the weight of limb `l` of the
slot, for `h + l = k`, where a limb's weight is the sum of the weights of its bits, bit `t` with
`2 ^ t` (`toField_weightColumns`, with `columnAt` and `limbWeight`).

So the coefficients have the shape of the true columns of the bridge (`columnSum`), with the
tables' weights in the place of the bits. If the tables give the bit `a` the weight 1 and every
other bit 0, then coefficient `k` is what bit `a` adds to column `k`, and the sum of these over
the set bits of a set of addresses is the column of those bits (`sum_columnAt_single`).

## What is not here

That the tables of a vertex of the cube give its own bit the weight 1 and every other bit 0 is
not proved: nothing here is about what `BitWeights.eqTable` computes, only that it is not
empty.
-/

namespace PQZcash.Hinoki.Bitz.Bridge

open Finset PQZcash.Fields.Fp64
open PQZcash.Hinoki.BitWeights (Coordinates)
open CompElliptic.Fields.Pasta (PallasBaseField)

/-- The Pallas base field. -/
local notation "Fp" => PallasBaseField

set_option quotPrecheck false in
/-- The coordinates of zero. -/
local notation "zero" => ({ constant := 0, root := 0 } : Coordinates)

/-! ## Arrays -/

/-- An entry of an array after one of its entries is set. -/
theorem getD_set! {α : Type*} (xs : Array α) {i : ℕ} (a : α) (j : ℕ) (d : α) (hi : i < xs.size) :
    (xs.set! i a).getD j d = if i = j then a else xs.getD j d := by
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
    Array.getD_eq_getD_getElem?]
  split
  · rfl
  · rfl

/-- An entry of an array after one of its entries is modified. -/
theorem getD_modify {α : Type*} (xs : Array α) (i : ℕ) (f : α → α) {j : ℕ} (d : α)
    (hj : j < xs.size) :
    (xs.modify i f).getD j d = if i = j then f (xs.getD j d) else xs.getD j d := by
  have hsize : j < (xs.modify i f).size := by rw [Array.size_modify]; exact hj
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsize, Option.getD_some,
    Array.getElem_modify hsize, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj,
    Option.getD_some]

/-- A place in a table of rows of `size` bits, `j` bits on in the same row. -/
theorem div_mod_add {p size j : ℕ} (h : p % size + j < size) :
    (p + j) / size = p / size ∧ (p + j) % size = p % size + j := by
  have hsize : 0 < size := by omega
  have hp := Nat.div_add_mod p size
  have hsplit : p + j = size * (p / size) + (p % size + j) := by omega
  rw [hsplit]
  exact ⟨by rw [Nat.mul_add_div hsize, Nat.div_eq_of_lt h, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩

/-! ## The loops of `BitWeights.weightColumns` -/

/-- One step of the loop that fills the table `suffix`, from its last row to its first. -/
def suffixStep (low suffix : Array Coordinates) (step : ℕ) : Array Coordinates :=
  suffix.set! (low.size - 1 - step)
    ((low.getD (low.size - 1 - step) zero).add
      ((suffix.getD (low.size - 1 - step + 1) zero).scale 2))

/-- The table `suffix` of a low table: entry `i` is the sum of the rows from `i` on, each with
twice the weight of the one before. -/
def suffixTable (low : Array Coordinates) : Array Coordinates :=
  (List.range' 0 low.size).foldl (suffixStep low) (Array.replicate (low.size + 1) zero)

/-- One step of the loop that adds up the weight of a limb, a part of a row of the low table at
a time: on the weight, the place of the next bit, the number of bits left, and the number of
bits done. -/
def weightStep (high suffix : Array Coordinates) (size : ℕ) (s : Coordinates × ℕ × ℕ × ℕ)
    (_ : ℕ) : Coordinates × ℕ × ℕ × ℕ :=
  if s.2.2.1 ≠ 0 then
    (s.1.add
        (((high.getD (s.2.1 / size) zero).mul
            ((suffix.getD (s.2.1 % size) zero).sub
              ((suffix.getD (s.2.1 % size + min s.2.2.1 (size - s.2.1 % size)) zero).scale
                ((2 ^ min s.2.2.1 (size - s.2.1 % size) : ℕ) : Fq)))).scale
          ((2 ^ s.2.2.2 : ℕ) : Fq)),
      s.2.1 + min s.2.2.1 (size - s.2.1 % size),
      s.2.2.1 - min s.2.2.1 (size - s.2.1 % size),
      s.2.2.2 + min s.2.2.1 (size - s.2.1 % size))
  else (s.1, s.2.1, s.2.2.1, s.2.2.2)

/-- The weight of limb `limb` of a slot, as the loop computes it. -/
def limbWeightOf (high suffix : Array Coordinates) (size : ℕ) (span : Relation.Slot)
    (limb : ℕ) : Coordinates :=
  ((List.range' 0 (min 20 (span.width - 20 * limb))).foldl (weightStep high suffix size)
    (zero, span.bit + 20 * limb, min 20 (span.width - 20 * limb), 0)).1

/-- One step of the loop over the digits of a slot's weight: the limb's weight times digit `k`
is added to coefficient `limb + k`. -/
def digitStep (weight : Coordinates) (slotDigits : Array ℕ) (limb : ℕ)
    (columns : Array Coordinates) (k : ℕ) : Array Coordinates :=
  columns.modify (limb + k) fun x => x.add (weight.scale ((slotDigits.getD k 0 : ℕ) : Fq))

/-- One step of the loop over the limbs of a slot. -/
def limbStep (high suffix : Array Coordinates) (size : ℕ) (span : Relation.Slot)
    (slotDigits : Array ℕ) (columns : Array Coordinates) (limb : ℕ) : Array Coordinates :=
  (List.range' 0 13).foldl (digitStep (limbWeightOf high suffix size span limb) slotDigits limb)
    columns

/-- One step of the loop over the slots: on the coefficients and the index of the slot. -/
def slotStep (words : Array Fp) (high suffix : Array Coordinates) (size : ℕ)
    (s : Array Coordinates × ℕ) (span : Relation.Slot) : Array Coordinates × ℕ :=
  ((List.range' 0 (divCeil span.width 20)).foldl
      (limbStep high suffix size span (BitWeights.digits (words.getD s.2 0))) s.1,
    s.2 + 1)

/-- **`BitWeights.weightColumns`, as loops over lists.** -/
theorem weightColumns_eq_foldl (r : Relation) (words : Array Fp) (point : List Coordinates) :
    BitWeights.weightColumns r words point
      = (r.slots.toList.foldl
          (slotStep words (BitWeights.eqTable (point.drop ((point.length + 1) / 2)))
            (suffixTable (BitWeights.eqTable (point.take ((point.length + 1) / 2))))
            (BitWeights.eqTable (point.take ((point.length + 1) / 2))).size)
          (Array.replicate 25 zero, 0)).1 := by
  unfold BitWeights.weightColumns
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, ite_pure_yield,
    ← Array.forIn_toList, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-! ## The table `suffix` -/

/-- The sum of the rows of a table of `size` rows from row `i` on, each with twice the weight
of the one before: what entry `i` of `suffix` is to be. -/
def suffixSum (lowAt : ℕ → Fq2) (size i : ℕ) : Fq2 :=
  ∑ j ∈ range (size - i), 2 ^ j * lowAt (i + j)

/-- The sum from a row on is the row plus twice the sum from the next row on. -/
theorem suffixSum_succ (lowAt : ℕ → Fq2) {size i : ℕ} (h : i < size) :
    suffixSum lowAt size i = lowAt i + 2 * suffixSum lowAt size (i + 1) := by
  have hsplit : size - i = size - (i + 1) + 1 := by omega
  rw [suffixSum, hsplit, Finset.sum_range_succ', suffixSum, Finset.mul_sum, pow_zero, one_mul,
    Nat.add_zero, add_comm]
  refine congrArg (lowAt i + ·) (Finset.sum_congr rfl fun j _ => ?_)
  have hindex : i + (j + 1) = i + 1 + j := by omega
  rw [hindex, pow_succ]
  ring

/-- The rows from `start` on, `length` of them: the sum from `start` on less `2 ^ length` times
the sum from `start + length` on. -/
theorem suffixSum_sub (lowAt : ℕ → Fq2) {size start length : ℕ} (h : start + length ≤ size) :
    suffixSum lowAt size start - 2 ^ length * suffixSum lowAt size (start + length)
      = ∑ j ∈ range length, 2 ^ j * lowAt (start + j) := by
  have hsplit : size - start = length + (size - (start + length)) := by omega
  have hrest :
      ∑ j ∈ range (size - (start + length)), 2 ^ (length + j) * lowAt (start + (length + j))
        = ∑ j ∈ range (size - (start + length)),
          2 ^ length * (2 ^ j * lowAt (start + length + j)) :=
    Finset.sum_congr rfl fun j _ => by rw [pow_add, Nat.add_assoc, mul_assoc]
  rw [suffixSum, hsplit, Finset.sum_range_add, suffixSum, Finset.mul_sum, hrest,
    add_sub_cancel_right]

/-- **The table `suffix`**: entry `i` is the sum of the rows of the low table from row `i` on,
each with twice the weight of the one before. -/
theorem suffixTable_spec (low : Array Coordinates) {i : ℕ} (hi : i ≤ low.size) :
    ((suffixTable low).getD i zero).toField
      = suffixSum (fun j => (low.getD j zero).toField) low.size i := by
  have h := foldl_range'_induction (suffixStep low)
    (fun s suffix => suffix.size = low.size + 1 ∧ ∀ i, low.size - s ≤ i → i ≤ low.size →
      (suffix.getD i zero).toField = suffixSum (fun j => (low.getD j zero).toField) low.size i)
    (Array.replicate (low.size + 1) zero) low.size ?_ ?_
  · exact h.2 i (by omega) hi
  · refine ⟨Array.size_replicate, fun i hlow hhigh => ?_⟩
    have hlast : i = low.size := by omega
    rw [hlast, suffixSum, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
      Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left (by omega),
      Option.getD_some]
    exact Coordinates.toField_zero
  · intro s hs suffix ⟨hsize, hvalue⟩
    refine ⟨by rw [suffixStep, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hsize],
      fun i hlow hhigh => ?_⟩
    rw [suffixStep, getD_set! _ _ _ _ (by omega)]
    by_cases hrow : low.size - 1 - s = i
    · have hnext := suffixSum_succ (fun j => (low.getD j zero).toField) (size := low.size)
        (i := low.size - 1 - s) (by omega)
      rw [ite_eq_left hrow, Coordinates.toField_add, toField_scale,
        hvalue _ (by omega) (by omega), map_ofNat, ← hrow, hnext]
    · rw [ite_eq_right hrow]
      exact hvalue i (by omega) hhigh

/-! ## The weight of a limb -/

/-- **The loop of a limb's weight.** For a table `suffix` of the rows `lowAt` of a low table of
`size` rows, the loop adds up the weights of the `width` bits from `start` on, bit `t` with
`2 ^ t`: the weight of a bit is the high table at its row times the low table at its place in
the row. -/
theorem weightLoop_spec (high suffix : Array Coordinates) (lowAt : ℕ → Fq2) {size : ℕ}
    (hsize : 0 < size)
    (hsuffix : ∀ i ≤ size, (suffix.getD i zero).toField = suffixSum lowAt size i)
    (start width : ℕ) :
    ((List.range' 0 width).foldl (weightStep high suffix size) (zero, start, width, 0)).1.toField
      = ∑ t ∈ range width,
        2 ^ t * ((high.getD ((start + t) / size) zero).toField * lowAt ((start + t) % size)) := by
  have h := foldl_range'_induction (weightStep high suffix size)
    (fun j s => s.2.2.1 ≤ width - j ∧ s.2.2.2 + s.2.2.1 = width ∧ s.2.1 = start + s.2.2.2
      ∧ s.1.toField = ∑ t ∈ range s.2.2.2,
        2 ^ t * ((high.getD ((start + t) / size) zero).toField * lowAt ((start + t) % size)))
    (zero, start, width, 0) width ?_ ?_
  · obtain ⟨hleft, hdone, -, hweight⟩ := h
    have hall : ((List.range' 0 width).foldl (weightStep high suffix size)
        (zero, start, width, 0)).2.2.2 = width := by omega
    rw [hweight, hall]
  · refine ⟨?_, ?_, rfl, ?_⟩
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      rw [Finset.range_zero, Finset.sum_empty]
      exact Coordinates.toField_zero
  · intro j hj s ⟨hleft, hdone, hplace, hweight⟩
    unfold weightStep
    by_cases hremaining : s.2.2.1 ≠ 0
    · rw [ite_eq_left hremaining]
      dsimp only
      have hrow : s.2.1 % size < size := Nat.mod_lt _ hsize
      have hlength : s.2.1 % size + min s.2.2.1 (size - s.2.1 % size) ≤ size := by omega
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [Coordinates.toField_add, toField_scale, Coordinates.toField_mul, toField_sub,
        toField_scale, hsuffix _ (Nat.le_of_lt hrow), hsuffix _ hlength, hweight, map_natCast,
        map_natCast, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, suffixSum_sub lowAt hlength,
        Finset.sum_range_add, Finset.mul_sum, Finset.mul_sum]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun t ht => ?_)
      obtain ⟨hdiv, hmod⟩ := div_mod_add (p := s.2.1) (size := size) (j := t)
        (by rw [Finset.mem_range] at ht; omega)
      rw [← Nat.add_assoc, ← hplace, hdiv, hmod, pow_add]
      ring
    · rw [ite_eq_right hremaining]
      dsimp only
      exact ⟨by omega, hdone, hplace, hweight⟩

/-! ## The coefficients of the mixes -/

/-- **The loop over the digits of a slot's weight**: coefficient `limb + k` grows by the limb's
weight times digit `k`, for the 13 digits. -/
theorem digitLoop_spec (weight : Coordinates) (slotDigits : Array ℕ) (limb : ℕ)
    (columns : Array Coordinates) (hsize : columns.size = 25) :
    ((List.range' 0 13).foldl (digitStep weight slotDigits limb) columns).size = 25
      ∧ ∀ κ < 25,
        (((List.range' 0 13).foldl (digitStep weight slotDigits limb) columns).getD κ zero).toField
          = (columns.getD κ zero).toField
            + if limb ≤ κ ∧ κ < limb + 13 then
                weight.toField * ((slotDigits.getD (κ - limb) 0 : ℕ) : Fq2)
              else 0 := by
  refine foldl_range'_induction (digitStep weight slotDigits limb)
    (fun j c => c.size = 25 ∧ ∀ κ < 25, (c.getD κ zero).toField = (columns.getD κ zero).toField
      + if limb ≤ κ ∧ κ < limb + j then
          weight.toField * ((slotDigits.getD (κ - limb) 0 : ℕ) : Fq2)
        else 0)
    columns 13 ⟨hsize, fun κ _ => ?_⟩ ?_
  · rw [ite_eq_right (by omega), add_zero]
  · intro j _ c ⟨hc, hvalue⟩
    refine ⟨by rw [digitStep, Array.size_modify, hc], fun κ hκ => ?_⟩
    rw [digitStep, getD_modify _ _ _ _ (by omega)]
    by_cases hplace : limb + j = κ
    · have hout : ¬(limb ≤ κ ∧ κ < limb + j) := by omega
      have hin : limb ≤ κ ∧ κ < limb + (j + 1) := by omega
      have hdigit : κ - limb = j := by omega
      rw [ite_eq_left hplace, Coordinates.toField_add, toField_scale, map_natCast, hvalue κ hκ,
        ite_eq_right hout, ite_eq_left hin, add_zero, hdigit]
      ring
    · rw [ite_eq_right hplace, hvalue κ hκ]
      by_cases hin : limb ≤ κ ∧ κ < limb + j
      · have hnext : limb ≤ κ ∧ κ < limb + (j + 1) := by omega
        rw [ite_eq_left hin, ite_eq_left hnext]
      · have hnext : ¬(limb ≤ κ ∧ κ < limb + (j + 1)) := by omega
        rw [ite_eq_right hin, ite_eq_right hnext]

/-- **The loop over the limbs of a slot**: each limb adds its weight times the digits of the
slot's weight to the 13 coefficients from its own place on. -/
theorem limbLoop_spec (high suffix : Array Coordinates) (size : ℕ) (span : Relation.Slot)
    (slotDigits : Array ℕ) (columns : Array Coordinates) (hsize : columns.size = 25)
    (count : ℕ) :
    ((List.range' 0 count).foldl (limbStep high suffix size span slotDigits) columns).size = 25
      ∧ ∀ κ < 25,
        (((List.range' 0 count).foldl (limbStep high suffix size span slotDigits) columns).getD κ
            zero).toField
          = (columns.getD κ zero).toField + ∑ l ∈ range count,
            if l ≤ κ ∧ κ < l + 13 then
              (limbWeightOf high suffix size span l).toField
                * ((slotDigits.getD (κ - l) 0 : ℕ) : Fq2)
            else 0 := by
  refine foldl_range'_induction (limbStep high suffix size span slotDigits)
    (fun L c => c.size = 25 ∧ ∀ κ < 25, (c.getD κ zero).toField = (columns.getD κ zero).toField
      + ∑ l ∈ range L,
        if l ≤ κ ∧ κ < l + 13 then
          (limbWeightOf high suffix size span l).toField * ((slotDigits.getD (κ - l) 0 : ℕ) : Fq2)
        else 0)
    columns count ⟨hsize, fun κ _ => by rw [Finset.range_zero, Finset.sum_empty, add_zero]⟩ ?_
  intro L _ c ⟨hc, hvalue⟩
  obtain ⟨hnext, hdigits⟩ :=
    digitLoop_spec (limbWeightOf high suffix size span L) slotDigits L c hc
  refine ⟨hnext, fun κ hκ => ?_⟩
  rw [limbStep, hdigits κ hκ, hvalue κ hκ, Finset.sum_range_succ, add_assoc]

/-- **The loop over the slots**: the coefficients are the sums, over the slots and their limbs,
of the limb's weight times a digit of the slot's weight. -/
theorem slotLoop_spec (words : Array Fp) (high suffix : Array Coordinates) (size : ℕ)
    (slots : List Relation.Slot) {κ : ℕ} (hκ : κ < 25) :
    ((slots.foldl (slotStep words high suffix size) (Array.replicate 25 zero, 0)).1.getD κ
        zero).toField
      = ∑ i ∈ range slots.length,
        ∑ l ∈ range (divCeil (slots.getD i { bit := 0, width := 0 }).width 20),
          if l ≤ κ ∧ κ < l + 13 then
            (limbWeightOf high suffix size (slots.getD i { bit := 0, width := 0 }) l).toField
              * (((BitWeights.digits (words.getD i 0)).getD (κ - l) 0 : ℕ) : Fq2)
          else 0 := by
  have h := foldl_index_induction (slotStep words high suffix size)
    (fun i s => s.2 = i ∧ s.1.size = 25 ∧ ∀ κ < 25, (s.1.getD κ zero).toField
      = ∑ i ∈ range i,
        ∑ l ∈ range (divCeil (slots.getD i { bit := 0, width := 0 }).width 20),
          if l ≤ κ ∧ κ < l + 13 then
            (limbWeightOf high suffix size (slots.getD i { bit := 0, width := 0 }) l).toField
              * (((BitWeights.digits (words.getD i 0)).getD (κ - l) 0 : ℕ) : Fq2)
          else 0)
    (Array.replicate 25 zero, 0) slots ?_ ?_
  · exact h.2.2 κ hκ
  · refine ⟨rfl, Array.size_replicate, fun κ hκ => ?_⟩
    dsimp only
    rw [Finset.range_zero, Finset.sum_empty, Array.getD_eq_getD_getElem?,
      Array.getElem?_replicate, ite_eq_left hκ, Option.getD_some]
    exact Coordinates.toField_zero
  · rintro k span hspan s ⟨rfl, hc, hvalue⟩
    obtain ⟨hnext, hlimbs⟩ := limbLoop_spec high suffix size span
      (BitWeights.digits (words.getD s.2 0)) s.1 hc (divCeil span.width 20)
    refine ⟨rfl, hnext, fun κ hκ => ?_⟩
    rw [Finset.sum_range_succ, ← hvalue κ hκ, getD_of_getElem? hspan]
    exact hlimbs κ hκ

/-! ## The coefficients, by the weights of the bits -/

/-- **The weight of a limb**, for weights `E` of the bits: the sum of the weights of the limb's
bits, bit `t` with `2 ^ t`. -/
def limbWeight (E : ℕ → Fq2) (slot : Relation.Slot) (l : ℕ) : Fq2 :=
  ∑ t ∈ range (min 20 (slot.width - 20 * l)), 2 ^ t * E (slot.bit + 20 * l + t)

/-- **Coefficient `k`**, for weights `E` of the bits and the weights `words` of the slots: the
sum, over the slots, of the products of digit `h` of the slot's weight and the weight of limb
`l` of the slot, for `h + l = k`. With the bits of the committed message for `E` it is the
true column `k` of the bridge (`columnAt_indicator`). -/
def columnAt (E : ℕ → Fq2) (r : Relation) (words : Array Fp) (k : ℕ) : Fq2 :=
  ∑ i ∈ range r.slots.size, ∑ l ∈ range (k + 1),
    (((BitWeights.digits (words.getD i 0)).getD (k - l) 0 : ℕ) : Fq2)
      * limbWeight E (slotAt r i) l

/-- **The weight that the two tables of a point give a bit**: the high table at the bit's row
times the low table at its place in the row (`BitWeights.weightColumns`). -/
def tableWeight (point : List Coordinates) (p : ℕ) : Fq2 :=
  ((BitWeights.eqTable (point.drop ((point.length + 1) / 2))).getD
      (p / (BitWeights.eqTable (point.take ((point.length + 1) / 2))).size) zero).toField
    * ((BitWeights.eqTable (point.take ((point.length + 1) / 2))).getD
      (p % (BitWeights.eqTable (point.take ((point.length + 1) / 2))).size) zero).toField

/-- A slot has no limb past its bits, so such a limb has no weight. -/
theorem limbWeight_eq_zero (E : ℕ → Fq2) {slot : Relation.Slot} {l : ℕ}
    (h : slot.width ≤ 20 * l) : limbWeight E slot l = 0 := by
  rw [limbWeight, Nat.sub_eq_zero_of_le h, Nat.min_zero, Finset.range_zero, Finset.sum_empty]

/-- A table of weights of the points of a cube is not empty. -/
theorem size_eqTable_pos (point : List Coordinates) : 0 < (BitWeights.eqTable point).size := by
  unfold BitWeights.eqTable
  refine foldl_invariant _ (fun table : Array Coordinates => 0 < table.size) point _ ?_ ?_
  · simp
  · intro table coordinate htable
    rw [Array.size_append, Array.size_map]
    omega

/-- **The coefficients of the mixes are those of the columns, with the weights of the
tables.** At any point, coefficient `k` of `BitWeights.weightColumns` is `columnAt` of the
weights that the point's two tables give the bits: the digits of the slots' weights times the
weights of the slots' limbs. -/
theorem toField_weightColumns (r : Relation) (words : Array Fp) (point : List Coordinates)
    {k : ℕ} (hk : k < 25) :
    ((BitWeights.weightColumns r words point).getD k zero).toField
      = columnAt (tableWeight point) r words k := by
  rw [weightColumns_eq_foldl, slotLoop_spec _ _ _ _ _ hk, columnAt, Array.length_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hslot : r.slots.toList.getD i { bit := 0, width := 0 } = slotAt r i := by
    rw [slotAt, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  have hweight : ∀ l, (limbWeightOf (BitWeights.eqTable (point.drop ((point.length + 1) / 2)))
      (suffixTable (BitWeights.eqTable (point.take ((point.length + 1) / 2))))
      (BitWeights.eqTable (point.take ((point.length + 1) / 2))).size (slotAt r i) l).toField
      = limbWeight (tableWeight point) (slotAt r i) l := fun l =>
    weightLoop_spec _ _ _ (size_eqTable_pos _) (fun _ hrow => suffixTable_spec _ hrow) _ _
  rw [hslot]
  -- The limbs past the slot's bits have no weight, and the digits past the 13th are zero.
  have hlimbs : ∀ l, divCeil (slotAt r i).width 20 ≤ l →
      limbWeight (tableWeight point) (slotAt r i) l = 0 := fun l hl =>
    limbWeight_eq_zero _ (by unfold divCeil at hl; omega)
  rw [Finset.sum_subset (Finset.range_mono (le_max_left _ (k + 1))) fun l _ hl => by
      rw [hweight, hlimbs l (by rw [Finset.mem_range] at hl; omega), zero_mul, ite_self],
    ← Finset.sum_subset (Finset.range_mono (le_max_right (divCeil (slotAt r i).width 20) _))
      fun l _ hl => ite_eq_right (by rw [Finset.mem_range] at hl; omega)]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [hweight]
  by_cases hdigit : k < l + 13
  · rw [ite_eq_left ⟨by omega, hdigit⟩, mul_comm]
  · rw [ite_eq_right (fun h => hdigit h.2), getD_digits,
      Nat.div_eq_of_lt (val_lt _ (by omega)), Nat.zero_mod, Nat.cast_zero, zero_mul]

/-! ## The columns of the bridge -/

/-- The integer of a run of bits, in the extension of the fp64 field: the sum of its set bits,
bit `t` with `2 ^ t`. -/
theorem cast_integerAt (b : ℕ → Bool) (start n : ℕ) :
    ((integerAt b start n : ℕ) : Fq2)
      = ∑ t ∈ range n, 2 ^ t * (if b (start + t) then (1 : Fq2) else 0) := by
  induction n
  · simp [integerAt, ofBits]
  · rename_i n ih
    rw [integerAt_succ, Nat.cast_add, ih, Finset.sum_range_succ]
    split <;> simp

/-- **With the bits of the committed message for weights, a coefficient is the true column.** -/
theorem columnAt_indicator (b : ℕ → Bool) (r : Relation) (words : Array Fp) (k : ℕ) :
    columnAt (fun p => if b p then 1 else 0) r words k = ((columnSum r words b k : ℕ) : Fq2) := by
  rw [columnAt, columnSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [limbWeight, limb, Nat.cast_mul, cast_integerAt]

/-- The weight of a limb is linear in the weights of the bits. -/
theorem limbWeight_sum {ι : Type*} (s : Finset ι) (c : ι → Fq2) (E : ι → ℕ → Fq2)
    (slot : Relation.Slot) (l : ℕ) :
    limbWeight (fun p => ∑ a ∈ s, c a * E a p) slot l
      = ∑ a ∈ s, c a * limbWeight (E a) slot l := by
  simp only [limbWeight, Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => by ring)

/-- **A coefficient is linear in the weights of the bits.** -/
theorem columnAt_sum {ι : Type*} (s : Finset ι) (c : ι → Fq2) (E : ι → ℕ → Fq2) (r : Relation)
    (words : Array Fp) (k : ℕ) :
    columnAt (fun p => ∑ a ∈ s, c a * E a p) r words k
      = ∑ a ∈ s, c a * columnAt (E a) r words k := by
  simp only [columnAt, limbWeight_sum, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun l _ => by ring

/-- **The set bits of a set of addresses, each with what it adds to a column, add up to the
column of those bits.** What the bit `a` adds to column `k` is coefficient `k` for the weights
that give `a` the weight 1 and every other bit 0. -/
theorem sum_columnAt_single (s : Finset ℕ) (b : ℕ → Bool) (r : Relation) (words : Array Fp)
    (k : ℕ) :
    ∑ a ∈ s, (if b a then 1 else 0) * columnAt (fun p => if p = a then 1 else 0) r words k
      = ((columnSum r words (fun p => decide (p ∈ s) && b p) k : ℕ) : Fq2) := by
  rw [← columnAt_sum, ← columnAt_indicator]
  refine congrArg (fun E => columnAt E r words k) (funext fun p => ?_)
  rw [Finset.sum_mul_boole]
  by_cases hp : p ∈ s <;> simp [hp]

/-- The integer of a run of bits depends on those bits only. -/
theorem integerAt_congr {b c : ℕ → Bool} {start n : ℕ}
    (h : ∀ t < n, b (start + t) = c (start + t)) : integerAt b start n = integerAt c start n := by
  induction n
  · simp [integerAt, ofBits]
  · rename_i n ih
    rw [integerAt_succ, integerAt_succ, ih fun t ht => h t (by omega), h n (by omega)]

/-- **A column depends on the bits of the slots only.** -/
theorem columnSum_congr {r : Relation} {words : Array Fp} {b c : ℕ → Bool}
    (h : ∀ i < r.slots.size, ∀ t < (slotAt r i).width,
      b ((slotAt r i).bit + t) = c ((slotAt r i).bit + t)) (k : ℕ) :
    columnSum r words b k = columnSum r words c k := by
  rw [columnSum, columnSum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun l _ => ?_
  have hlimb : limb b (slotAt r i) l = limb c (slotAt r i) l := by
    rw [limb, limb]
    refine integerAt_congr fun t ht => ?_
    rw [Nat.add_assoc]
    exact h i (Finset.mem_range.mp hi) (20 * l + t) (by omega)
  rw [hlimb]

end PQZcash.Hinoki.Bitz.Bridge
