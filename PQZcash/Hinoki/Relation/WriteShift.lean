import PQZcash.Hinoki.Relation.WriteReader

/-!
# The reader of a binary circuit, on bytes among other bytes

`Relation.encode` copies the bytes of a binary section into the bytes of a compiled circuit, and
`Relation.Reader.binaryCircuit` walks them there (`PQZcash/Hinoki/Relation/Bytes.lean`). It looks
at bytes by their place in the whole array. This file has the lemmas that say that the place does
not matter.

`Reader.Shifts x before after ends i m m'` compares a run of the reader `m` on the bytes `x`
alone, from `i`, with a run of `m'` on `before ++ x ++ after`, from the same byte. If the first
returns a value and stops at `j`, then the second returns that value and stops at the same byte,
which is inside `x` or at its end. There are two readers because a reader that asks for its
position goes on with another number in the two runs. A run on `x` alone that fails is not
compared.

It holds of each step that the reader of a binary circuit is made of: a number
(`Reader.shifts_number`), a skip (`Reader.shifts_skip`), an affine form with its wires
(`Reader.wireNeeds_shift`, `Reader.shifts_affine`), and a tag (`Reader.shifts_tag_bind`). A tag
that is not there is the one step that can look past `x`: near the end of `x` the bytes that it
compares go on in `after`. So `Reader.shifts_tag_bind` asks, for that case alone, that they are
not the tag.

A loop shifts if its body does (`Reader.shifts_forIn`), and the bodies of the loops of
`Reader.binaryCircuit` do: over the derived wires (`Reader.shifts_derived`), the gates
(`Reader.shifts_gateStep`), the word additions (`Reader.shifts_additionStep`) and the bindings of
a placement (`Reader.shifts_placementStep`).
-/

namespace PQZcash.Hinoki.Relation.Reader

/-! ## Bytes among other bytes -/

/-- A byte of `x` is at its place shifted by `before` among other bytes. -/
theorem getElem!_shift {x : ByteArray} (before after : ByteArray) {i : ℕ} (hi : i < x.size) :
    (before ++ x ++ after)[before.size + i]! = x[i]! := by
  rw [ByteArray.append_assoc, getElem!_append_right, getElem!_append_left hi]

/-- A number inside `x` is the number at its place shifted by `before` among other bytes. -/
theorem leAt_shift {x : ByteArray} (before after : ByteArray) (width : ℕ) {i : ℕ}
    (hi : i + width ≤ x.size) :
    leAt (before ++ x ++ after) (before.size + i) width = leAt x i width := by
  induction width generalizing i with
  | zero => rfl
  | succ width ih =>
    rw [leAt, leAt, getElem!_shift before after (by omega), Nat.add_assoc, ih (by omega)]

/-- **Wires inside `x` need the same among other bytes**: `wireNeeds` gives for `count` wires of
`x` what it gives for them at their place shifted by `before`. -/
theorem wireNeeds_shift {x : ByteArray} (before after : ByteArray) (hasDerived : Bool)
    (count : ℕ) {position : ℕ} (needs : WireNeeds)
    (h : position + count * (if hasDerived then 5 else 4) ≤ x.size) :
    wireNeeds (before ++ x ++ after) hasDerived count (before.size + position) needs
      = wireNeeds x hasDerived count position needs := by
  induction count generalizing position needs with
  | zero => rfl
  | succ count ih =>
    cases hasDerived with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h ih
      simp only [wireNeeds, Bool.false_eq_true, ite_false]
      rw [leAt_shift before after 4 (by omega), Nat.add_assoc, ih _ (by omega)]
    | true =>
      simp only [ite_true] at h ih
      simp only [wireNeeds, ite_true]
      rw [getElem!_shift before after (by omega), Nat.add_assoc before.size position 1,
        leAt_shift before after 4 (by omega), Nat.add_assoc before.size position 5]
      split
      · exact ih _ (by omega)
      · exact ih _ (by omega)
      · rfl

/-! ## Runs of a reader, taken apart -/

/-- A run of a reader that reads one value and then another is a run of each in turn. -/
theorem reads_bind_inv {α β : Type} {m : Reader α} {f : α → Reader β} {bytes : ByteArray}
    {start stop : ℕ} {b : β} (h : Reads (m >>= f) bytes start b stop) :
    ∃ a middle, Reads m bytes start a middle ∧ Reads (f a) bytes middle b stop := by
  unfold Reads at *
  change ((m.run bytes).run start >>= fun p => ((f p.1).run bytes).run p.2) = _ at h
  cases hm : (m.run bytes).run start with
  | error message =>
    rw [hm] at h
    exact absurd h (by simp [bind, Except.bind])
  | ok p =>
    rw [hm] at h
    exact ⟨p.1, p.2, rfl, h⟩

/-- A run that returns a value without reading returns that value where it started. -/
theorem reads_pure_inv {α : Type} {value value' : α} {bytes : ByteArray} {start stop : ℕ}
    (h : Reads (pure value) bytes start value' stop) : value' = value ∧ stop = start := by
  change Except.ok (value, start) = Except.ok (value', stop) at h
  injection h with h
  injection h with h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- A run that reads a number stays inside the bytes, and the number is the one that the bytes
spell. -/
theorem reads_number_inv {width n : ℕ} {bytes : ByteArray} {start stop : ℕ}
    (h : Reads (number width) bytes start n stop) :
    start + width ≤ bytes.size ∧ n = leAt bytes start width ∧ stop = start + width := by
  by_cases hsize : start + width ≤ bytes.size
  · unfold Reads at h
    change (((if start + width ≤ bytes.size then
      (do set (start + width); pure (leAt bytes start width)) else throw _) : Reader ℕ).run
        _).run _ = _ at h
    rw [ite_eq_left hsize] at h
    exact ⟨hsize, reads_pure_inv (bytes := bytes) (start := start + width) h⟩
  · unfold Reads at h
    change (((if start + width ≤ bytes.size then
      (do set (start + width); pure (leAt bytes start width)) else throw _) : Reader ℕ).run
        _).run _ = _ at h
    rw [ite_eq_right hsize] at h
    exact absurd h (by intro h; injection h)

/-- A skip that stays inside the bytes stops after the bytes that it passes over. -/
theorem reads_skip {count start : ℕ} {bytes : ByteArray} (h : start + count ≤ bytes.size) :
    Reads (skip count) bytes start () (start + count) := by
  unfold Reads
  show (((if start + count ≤ bytes.size then set (start + count) else throw _) :
    Reader Unit).run _).run _ = _
  rw [ite_eq_left h]
  rfl

/-- A run that passes over bytes stays inside the bytes. -/
theorem reads_skip_inv {count start stop : ℕ} {bytes : ByteArray} {value : Unit}
    (h : Reads (skip count) bytes start value stop) :
    start + count ≤ bytes.size ∧ stop = start + count := by
  by_cases hsize : start + count ≤ bytes.size
  · have hskip := reads_skip hsize
    unfold Reads at h hskip
    rw [hskip] at h
    injection h with h
    injection h with _ h
    exact ⟨hsize, h.symm⟩
  · unfold Reads at h
    change (((if start + count ≤ bytes.size then set (start + count) else throw _) :
      Reader Unit).run _).run _ = _ at h
    rw [ite_eq_right hsize] at h
    exact absurd h (by intro h; injection h)

/-- A number inside the bytes is read, wherever it is. -/
theorem reads_number {width start : ℕ} {bytes : ByteArray} (h : start + width ≤ bytes.size) :
    Reads (number width) bytes start (leAt bytes start width) (start + width) := by
  unfold Reads
  show (((if start + width ≤ bytes.size then
    (do set (start + width); pure (leAt bytes start width)) else throw _) : Reader ℕ).run
      _).run _ = _
  rw [ite_eq_left h]
  rfl

/-- What looking for a tag gives: whether the next bytes are the tag, and the position after it
if they are. -/
theorem reads_tag (tag : String) (bytes : ByteArray) (start : ℕ) :
    Reads (tag? tag) bytes start
      (bytes.extract start (start + tag.toUTF8.size) == tag.toUTF8)
      (if (bytes.extract start (start + tag.toUTF8.size) == tag.toUTF8) = true
        then start + tag.toUTF8.size else start) := by
  unfold Reads
  show (((if (bytes.extract start (start + tag.toUTF8.size) == tag.toUTF8) = true then
    (do set (start + tag.toUTF8.size); pure true) else pure false) : Reader Bool).run _).run _ = _
  cases bytes.extract start (start + tag.toUTF8.size) == tag.toUTF8 <;> rfl

/-! ## The same run among other bytes -/

/-- If the reader `m`, run on the bytes `x` alone from `i`, returns a value and stops at a `j`
with `ends j`, then `j` is not past the end of `x`, and `m'`, run on `before ++ x ++ after` from
`i` shifted by the bytes before, returns the same value and stops at `j` shifted alike. `ends`
is for a reader whose run on `x` is known to stop at the end of `x`. -/
def Shifts {α : Type} (x before after : ByteArray) (ends : ℕ → Prop) (i : ℕ)
    (m m' : Reader α) : Prop :=
  ∀ (value : α) (j : ℕ), ends j → Reads m x i value j →
    j ≤ x.size ∧ Reads m' (before ++ x ++ after) (before.size + i) value (before.size + j)

section

variable {α β : Type} {x before after : ByteArray} {ends : ℕ → Prop} {i : ℕ}

/-- **Shifting composes.** The second reader may use what the run of the first on `x` was. -/
theorem shifts_bind {m m' : Reader α} {f f' : α → Reader β}
    (hm : Shifts x before after (fun _ => True) i m m')
    (hf : ∀ a k, k ≤ x.size → Reads m x i a k → Shifts x before after ends k (f a) (f' a)) :
    Shifts x before after ends i (m >>= f) (m' >>= f') := by
  intro b j hj h
  obtain ⟨a, k, h1, h2⟩ := reads_bind_inv h
  obtain ⟨hk, h1'⟩ := hm a k trivial h1
  obtain ⟨hjx, h2'⟩ := hf a k hk h1 b j hj h2
  exact ⟨hjx, reads_bind h1' h2'⟩

/-- A reader that returns a value without reading does so among other bytes. -/
theorem shifts_pure (hi : i ≤ x.size) (value : α) :
    Shifts x before after ends i (pure value) (pure value) := by
  intro value' j _ h
  obtain ⟨rfl, rfl⟩ := reads_pure_inv h
  exact ⟨hi, rfl⟩

/-- A reader that fails has no run to compare. -/
theorem shifts_throw (message : String) (m' : Reader α) :
    Shifts x before after ends i (throw message) m' := by
  intro _ _ _ h
  change Except.error message = Except.ok _ at h
  injection h

/-- A reader that fails and would go on has no run to compare. -/
theorem shifts_throw_bind (message : String) (f : α → Reader β) (m' : Reader β) :
    Shifts x before after ends i (throw message >>= f) m' := by
  intro _ _ _ h
  obtain ⟨_, _, h, _⟩ := reads_bind_inv h
  change Except.error message = Except.ok _ at h
  injection h

/-- A reader that asks for its position goes on with the shifted one among other bytes. -/
theorem shifts_get_bind {f f' : ℕ → Reader β}
    (h : Shifts x before after ends i (f i) (f' (before.size + i))) :
    Shifts x before after ends i (get >>= f) (get >>= f') := h

/-- A reader that asks for the bytes goes on with all of them. -/
theorem shifts_read_bind {f f' : ByteArray → Reader β}
    (h : Shifts x before after ends i (f x) (f' (before ++ x ++ after))) :
    Shifts x before after ends i (MonadReader.read >>= f) (MonadReader.read >>= f') := h

/-- Two readers that branch on the same condition shift if the branches do. -/
theorem shifts_ite {c : Prop} [Decidable c] {m₁ m₁' m₂ m₂' : Reader α}
    (h₁ : c → Shifts x before after ends i m₁ m₁')
    (h₂ : ¬c → Shifts x before after ends i m₂ m₂') :
    Shifts x before after ends i (if c then m₁ else m₂) (if c then m₁' else m₂') := by
  by_cases h : c
  · simpa only [h, ite_true] using h₁ h
  · simpa only [h, ite_false] using h₂ h

/-- **A number shifts.** -/
theorem shifts_number (width : ℕ) :
    Shifts x before after ends i (number width) (number width) := by
  intro n j _ h
  obtain ⟨hsize, rfl, rfl⟩ := reads_number_inv h
  refine ⟨hsize, ?_⟩
  rw [← leAt_shift before after width hsize, ← Nat.add_assoc]
  exact reads_number (by simp only [ByteArray.size_append]; omega)

/-- **A skip shifts.** -/
theorem shifts_skip (count : ℕ) :
    Shifts x before after ends i (skip count) (skip count) := by
  intro _ j _ h
  obtain ⟨hsize, rfl⟩ := reads_skip_inv h
  refine ⟨hsize, ?_⟩
  rw [← Nat.add_assoc]
  exact reads_skip (by simp only [ByteArray.size_append]; omega)

/-- **A tag shifts**, with what is read after it. Where the bytes of the tag's size from `i` are
all in `x`, the two runs compare the same bytes. Where they are not, the run on `x` finds no
tag, and `hpast` has to exclude that the other run finds one, for a run on `x` that goes on
without the tag. -/
theorem shifts_tag_bind {tag : String} {f f' : Bool → Reader β} (hi : i ≤ x.size)
    (hpast : x.size < i + tag.toUTF8.size → ∀ value j, ends j → Reads (f false) x i value j →
      (before ++ x ++ after).extract (before.size + i) (before.size + i + tag.toUTF8.size)
        ≠ tag.toUTF8)
    (htrue : i + tag.toUTF8.size ≤ x.size →
      Shifts x before after ends (i + tag.toUTF8.size) (f true) (f' true))
    (hfalse : Shifts x before after ends i (f false) (f' false)) :
    Shifts x before after ends i (tag? tag >>= f) (tag? tag >>= f') := by
  intro value j hj h
  obtain ⟨found, k, h1, h2⟩ := reads_bind_inv h
  have hx := reads_tag tag x i
  have hy := reads_tag tag (before ++ x ++ after) (before.size + i)
  have hsame := h1.symm.trans hx
  injection hsame with hsame
  injection hsame with hfound hk
  by_cases hin : i + tag.toUTF8.size ≤ x.size
  · have hextract : (before ++ x ++ after).extract (before.size + i)
        (before.size + i + tag.toUTF8.size) = x.extract i (i + tag.toUTF8.size) := by
      rw [Nat.add_assoc, ByteArray.append_assoc, ByteArray.extract_append_size_add,
        ByteArray.extract_append, Nat.sub_eq_zero_of_le hin,
        show after.extract (i - x.size) 0 = .empty from
          ByteArray.extract_eq_empty_iff.mpr (by omega)]
      exact ByteArray.append_empty
    rw [hextract, ← hfound] at hy
    rw [← hfound] at hk
    cases found with
    | true =>
      rw [ite_eq_left rfl] at hy hk
      subst hk
      obtain ⟨hjx, h2'⟩ := htrue hin value j hj h2
      rw [← Nat.add_assoc] at h2'
      exact ⟨hjx, reads_bind hy h2'⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at hy hk
      subst hk
      obtain ⟨hjx, h2'⟩ := hfalse value j hj h2
      exact ⟨hjx, reads_bind hy h2'⟩
  · have hnot : (x.extract i (i + tag.toUTF8.size) == tag.toUTF8) = false := by
      rw [Bool.eq_false_iff]
      intro heq
      have hsize := congrArg ByteArray.size ((beq_iff_eq _ _).mp heq)
      rw [ByteArray.size_extract] at hsize
      omega
    rw [hnot] at hfound hk
    subst hfound
    rw [ite_eq_right Bool.false_ne_true] at hk
    subst hk
    have hne := hpast (by omega) value j hj h2
    have hnot' : ((before ++ x ++ after).extract (before.size + k)
        (before.size + k + tag.toUTF8.size) == tag.toUTF8) = false := by
      rw [Bool.eq_false_iff]
      exact fun heq => hne ((beq_iff_eq _ _).mp heq)
    rw [hnot', ite_eq_right Bool.false_ne_true] at hy
    obtain ⟨hjx, h2'⟩ := hfalse value j hj h2
    exact ⟨hjx, reads_bind hy h2'⟩

/-- **An affine form shifts**, with its wires. -/
theorem shifts_affine (hasDerived : Bool) (needs : WireNeeds) :
    Shifts x before after ends i (affine hasDerived needs) (affine hasDerived needs) := by
  unfold affine
  refine shifts_get_bind (shifts_bind (shifts_number 1) fun constant _ _ _ => ?_)
  refine shifts_ite (fun _ => shifts_throw_bind _ _ _) fun _ => ?_
  refine shifts_bind (shifts_number 8) fun count position _ _ => ?_
  refine shifts_get_bind (shifts_bind (shifts_skip _) fun _ k hk hskip => ?_)
  refine shifts_read_bind ?_
  have hwires := wireNeeds_shift before after hasDerived count needs (reads_skip_inv hskip).1
  rw [hwires]
  cases wireNeeds x hasDerived count position needs with
  | some needs => exact shifts_pure hk needs
  | none => exact shifts_throw _ _

/-! ## The loops of the reader of a binary circuit -/

/-- **A loop shifts**, if its body does from every place inside `x` and in every state. The
state of the loop is the same in the two runs: no loop of the reader keeps a position in it. -/
theorem shifts_forIn {σ : Type} {body : ℕ → σ → Reader (ForInStep σ)} (count : ℕ) (state : σ)
    (hi : i ≤ x.size) (hbody : ∀ index state k, k ≤ x.size →
      Shifts x before after (fun _ => True) k (body index state) (body index state)) :
    Shifts x before after (fun _ => True) i (forIn [0:count] state body)
      (forIn [0:count] state body) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = indices
  induction indices generalizing i state with
  | nil => exact shifts_pure hi state
  | cons index indices ih =>
    rw [List.forIn_cons]
    refine shifts_bind (hbody index state i hi) fun step k hk _ => ?_
    cases step with
    | done state => exact shifts_pure hk state
    | yield state => exact ih state hk

/-- Read a derived wire: the body of the loop over them in `Relation.Reader.binaryCircuit`. -/
def derivedStep (hasDerived : Bool) (needs : WireNeeds) : Reader (ForInStep WireNeeds) := do
  let needs ← affine hasDerived needs
  return .yield needs

/-- **The loop over the derived wires shifts.** -/
theorem shifts_derived (hasDerived : Bool) (count : ℕ) (needs : WireNeeds) (hi : i ≤ x.size) :
    Shifts x before after (fun _ => True) i
      (forIn [0:count] needs fun _ needs => derivedStep hasDerived needs)
      (forIn [0:count] needs fun _ needs => derivedStep hasDerived needs) :=
  shifts_forIn count needs hi fun _ needs _ _ =>
    shifts_bind (shifts_affine hasDerived needs) fun _ _ hk _ => shifts_pure hk _

/-- Read a gate, with what the wires before it need and the number of the products before it:
the body of the loop over the gates in `Relation.Reader.binaryCircuit`. -/
def gateStep (hasDerived : Bool) (needs : WireNeeds) (products : ℕ) :
    Reader (ForInStep (WireNeeds × ℕ)) := do
  skip (if hasDerived then 12 else 4)
  let needs ← affine hasDerived needs
  let position ← get
  match ← u8 with
  | 0 => return .yield (needs, products)
  | 1 =>
    let needs ← affine hasDerived needs
    let needs ← affine hasDerived needs
    return .yield (needs, products + 1)
  | _ =>
    throw s!"the byte at {position} does not say whether a gate has a product"
    return .yield (needs, products)

/-- **A gate shifts.** -/
theorem shifts_gateStep (hasDerived : Bool) (needs : WireNeeds) (products : ℕ) :
    Shifts x before after (fun _ => True) i (gateStep hasDerived needs products)
      (gateStep hasDerived needs products) := by
  unfold gateStep
  refine shifts_bind (shifts_skip _) fun _ _ _ _ => ?_
  refine shifts_bind (shifts_affine _ _) fun needs _ _ _ => ?_
  refine shifts_get_bind (shifts_bind (shifts_number 1) fun kind _ hk _ => ?_)
  match kind with
  | 0 => exact shifts_pure hk _
  | 1 =>
    refine shifts_bind (shifts_affine _ _) fun needs _ _ _ => ?_
    exact shifts_bind (shifts_affine _ _) fun _ _ hk _ => shifts_pure hk _
  | _ + 2 => exact shifts_throw_bind _ _ _

/-- Read a bit of a word addition: the body of the inner loop over the additions in
`Relation.Reader.binaryCircuit`. -/
def additionBitStep : Reader (ForInStep PUnit) := do
  let position ← get
  match ← u8 with
  | 0 => return .yield PUnit.unit
  | 1 => return .yield PUnit.unit
  | 2 =>
    skip 4
    return .yield PUnit.unit
  | 3 =>
    skip 4
    return .yield PUnit.unit
  | _ =>
    throw s!"the byte at {position} is no bit of a word addition"
    return .yield PUnit.unit

/-- Read a word addition: the body of the outer loop over the additions in
`Relation.Reader.binaryCircuit`. -/
def additionStep : Reader (ForInStep PUnit) := do
  skip 32
  let count ← u64
  let _ ← forIn [0:count] PUnit.unit fun _ _ => additionBitStep
  return .yield PUnit.unit

/-- **A word addition shifts**, with the loop over its bits. -/
theorem shifts_additionStep :
    Shifts x before after (fun _ => True) i additionStep additionStep := by
  unfold additionStep
  refine shifts_bind (shifts_skip _) fun _ _ _ _ => ?_
  refine shifts_bind (shifts_number 8) fun count _ hk _ => ?_
  refine shifts_bind (shifts_forIn count _ hk fun _ _ _ _ => ?_) fun _ _ hk _ => shifts_pure hk _
  unfold additionBitStep
  refine shifts_get_bind (shifts_bind (shifts_number 1) fun kind _ hk _ => ?_)
  match kind with
  | 0 => exact shifts_pure hk _
  | 1 => exact shifts_pure hk _
  | 2 => exact shifts_bind (shifts_skip _) fun _ _ hk _ => shifts_pure hk _
  | 3 => exact shifts_bind (shifts_skip _) fun _ _ hk _ => shifts_pure hk _
  | _ + 4 => exact shifts_throw_bind _ _ _

/-- Read a binding of a placement: the body of the loop over them in
`Relation.Reader.binaryCircuit`. -/
def placementStep : Reader (ForInStep PUnit) := do
  skip 16
  let position ← get
  match ← u8 with
  | 0 =>
    skip 16
    return .yield PUnit.unit
  | 1 =>
    skip 32
    return .yield PUnit.unit
  | _ =>
    throw s!"the byte at {position} does not say what a binding is bound to"
    return .yield PUnit.unit

/-- **A binding of a placement shifts.** -/
theorem shifts_placementStep :
    Shifts x before after (fun _ => True) i placementStep placementStep := by
  unfold placementStep
  refine shifts_bind (shifts_skip _) fun _ _ _ _ => ?_
  refine shifts_get_bind (shifts_bind (shifts_number 1) fun kind _ _ _ => ?_)
  match kind with
  | 0 => exact shifts_bind (shifts_skip _) fun _ _ hk _ => shifts_pure hk _
  | 1 => exact shifts_bind (shifts_skip _) fun _ _ hk _ => shifts_pure hk _
  | _ + 2 => exact shifts_throw_bind _ _ _

end

end PQZcash.Hinoki.Relation.Reader
