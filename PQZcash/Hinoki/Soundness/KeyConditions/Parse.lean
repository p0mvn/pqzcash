import PQZcash.Hinoki.Soundness.Lookup.Projection
import PQZcash.Hinoki.Soundness.Pallas.Gate

/-!
# What `Relation.parse` gives of the conditions on a key

Of the three conditions that the soundness lemmas take of a key, a compiled circuit that
`Relation.parse` returns has two: every product has a form (`Pallas.productsHaveForms_of_parse`),
and the first equation of each query of each point selection is even
(`Pallas.Lookup.evenEquations_of_parse`).

## Why it gives them

`Relation.read` refuses a compiled circuit with a product of fewer than two forms
(`Relation.productsHaveTwoForms`) and one with a query on an odd equation
(`Relation.evenEquations`). By the Rust, no compiled circuit of halo2 has either:
`PQZcash/Hinoki/Relation/Bytes.lean` gives the lines. A key with factored gates carries the
number of a product's forms, and one without has two.

## What is proved, and what is not

Proved, for every compiled circuit that `Relation.parse` returns: the two conditions, in the
form in which the lemma of the third stage takes them.

Not proved: the third condition, that the bit sumcheck counts every bit of every slot
(`Key.slotsCounted`). It is about the layout of the key, and the reader does not check it.
-/

namespace PQZcash.Hinoki.Relation

/-! ## What the reader checks -/

/-- What `Relation.read` checks of a compiled circuit before it returns it: every product has
two forms at least, and the first equation of each query is even. -/
theorem of_read {bytes : ByteArray} {r : Relation} (h : Relation.read bytes = .ok r) :
    r.productsHaveTwoForms = true ∧ r.evenEquations = true := by
  unfold Relation.read at h
  cases hrun : (Reader.relation.run bytes).run 0 with
  | error message =>
    rw [hrun] at h
    exact absurd h (by simp [bind, Except.bind])
  | ok pair =>
    obtain ⟨relation, last⟩ := pair
    rw [hrun] at h
    by_cases hlast : last = bytes.size
    · by_cases hforms : relation.productsHaveTwoForms = true
      · by_cases heven : relation.evenEquations = true
        · have hr : relation = r := by
            simpa [bind, Except.bind, hlast, hforms, heven, pure, Except.pure] using h
          rw [← hr]
          exact ⟨hforms, heven⟩
        · exact absurd h (by
            simp [bind, Except.bind, hlast, hforms, heven, throw, throwThe, MonadExceptOf.throw])
      · exact absurd h
          (by simp [bind, Except.bind, hlast, hforms, throw, throwThe, MonadExceptOf.throw])
    · exact absurd h
        (by simp [bind, Except.bind, hlast, throw, throwThe, MonadExceptOf.throw])

/-- What `Relation.parse` returns is what `Relation.read` returned. -/
theorem read_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) : Relation.read bytes = .ok r := by
  unfold Relation.parse at h
  cases hread : Relation.read bytes with
  | error message =>
    rw [hread] at h
    exact absurd h (by simp [bind, Except.bind])
  | ok relation =>
    rw [hread] at h
    by_cases hrange : relation.inRange = true
    · by_cases hbytes : relation.encode = bytes
      · have hr : relation = r := by
          simpa [bind, Except.bind, hrange, hbytes, pure, Except.pure] using h
        rw [hr]
      · exact absurd h
          (by simp [bind, Except.bind, hrange, hbytes, throw, throwThe, MonadExceptOf.throw])
    · exact absurd h
        (by simp [bind, Except.bind, hrange, throw, throwThe, MonadExceptOf.throw])

/-- Every product of a compiled circuit that `Relation.parse` returns has two forms at least,
with factored gates or without. -/
theorem two_le_length_forms_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) :
    ∀ product ∈ r.products.toList, 2 ≤ product.forms.length := by
  obtain ⟨hforms, -⟩ := of_read (read_of_parse h)
  rw [productsHaveTwoForms, Array.all_eq_true_iff_forall_mem] at hforms
  intro product hproduct
  exact of_decide_eq_true (hforms product (Array.mem_toList_iff.mp hproduct))

end PQZcash.Hinoki.Relation

namespace PQZcash.Hinoki.Pallas

/-- **Every product of a compiled circuit that `Relation.parse` returns has a form**, with
factored gates or without. So the lemma of the third stage has `ProductsHaveForms` of every key
that is read. -/
theorem productsHaveForms_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) : ProductsHaveForms r := by
  intro product hproduct hforms
  have hlength := Relation.two_le_length_forms_of_parse h product hproduct
  rw [hforms] at hlength
  exact absurd hlength (by simp)

/-- **The first equation of each query of a compiled circuit that `Relation.parse` returns is
even.** So the lemma of the third stage has `Lookup.EvenEquations` of every point selection of
a key that is read. -/
theorem Lookup.evenEquations_of_parse {bytes : ByteArray} {r : Relation}
    (h : Relation.parse bytes = .ok r) :
    ∀ selection ∈ r.selections.toList, Lookup.EvenEquations selection := by
  obtain ⟨-, heven⟩ := Relation.of_read (Relation.read_of_parse h)
  rw [Relation.evenEquations, Array.all_eq_true_iff_forall_mem] at heven
  intro selection hselection row hrow
  have hrows := heven selection (Array.mem_toList_iff.mp hselection)
  rw [List.all_eq_true] at hrows
  exact beq_iff_eq.mp (hrows row hrow)

end PQZcash.Hinoki.Pallas
