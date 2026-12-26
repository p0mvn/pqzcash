import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring
import PQZcash.Hinoki.Soundness.Bound.Opening

/-!
# A concrete bound at the Recovery key's parameters

The composition bounds the verifier's soundness error by a formula
(`PQZcash/Hinoki/Soundness/Composition.lean`): for a budget of the adversary and the verifier
together,

    epsilon budget terms pairs = budget * (sum of the terms) + pairs * C(budget, 2) / 2 ^ 256.

`PQZcash/Hinoki/Soundness/Composition/Verifier/Terms.lean` gives the terms and the pair events
of Hinoki's verifier as a function of a key. This file evaluates the formula at the numbers of
the Recovery key, `Recovery.counts`.

## The bound

* `Recovery.epsilon_error_bound`: for every budget, the formula is at most
  `budget / 2 ^ 119 + pairs * pairError budget`. The 465 terms sum to at most `1 / 2 ^ 119`, and
  to more than `1 / 2 ^ 120`, so 119 is the level of the formula and not a choice
  (`Recovery.sum_error_le`, `Recovery.lt_sum_error`).
* `Recovery.level_error_bound`: with at most `2 ^ q` queries, for `q` up to 119, the formula is
  at most `1 / 2 ^ (119 - q)`, the 8 pair events included. So it is at most `1 / 2 ^ 55` with
  `2 ^ 64` queries, and `1 / 2 ^ 39` with `2 ^ 80` (`Recovery.level_error_bound_64`,
  `Recovery.level_error_bound_80`). With exactly `2 ^ q` queries it is more than
  `1 / 2 ^ (120 - q)` (`Recovery.lt_epsilon`).
* `Recovery.key_error_bound` and `Recovery.key_level_error_bound` are the same for every key
  whose counts are these: `Counts.ofKey? key = some Recovery.counts`.
* `Recovery.soundness_prob_le` is the bound as a probability, from the composition's theorem.

## Where the level comes from

`PQZcash/Hinoki/Soundness/Bound/Recovery.lean` has the counts and the sum stage by stage, and
`PQZcash/Hinoki/Soundness/Bound/Opening.lean` the rounds of the opening and the list bounds of
the Johnson analysis in them. In units of `1 / 2 ^ 128`, the sum is about 261.4: 154 of the
fifth stage, 69 of the fourth, 13.1 of the binary circuit, 11.5 of the ring switch and 13.8 of
the opening. The largest single term is `1 / 2 ^ 127`. The formula sums the 465 terms, a union
bound. The sum is about 131 times the largest term, which takes the level from 127 to 119.

## What the bound is, and what it assumes

The bound is the value of the formula. That the verifier's soundness error is at most the
formula is the composition's theorem, `Reductions.soundness_prob_le`, for a `Reductions` whose
classes have these terms and which has 8 pair events. `Reductions` is not built for the verifier
here. Its fields are the lemmas of the stages, and the chance of each class and of each pair
event. `Recovery.soundness_prob_le` takes it as a hypothesis.

The terms assume what the lemmas of the stages bound. For the opening's rounds that is the
hypothesis `Beep.RoundByRound` (`PQZcash/Hinoki/Soundness/Beep.lean`): the sets of the rounds
are no larger than `Beep.Round.setSize`.

## What the terms leave out

* Three classes of the third stage are not in the list of `Composition.terms`: the challenge of
  the projection onto the slots, and the mix and the rounds of the check of the products in one
  batch. They are challenges of the Pallas base field, whose term is `n / 2 ^ 254` at most for
  sets of `n` elements (`Term.error_pallas_le`). `Recovery.sum_error_add_pallas_le`: `k` such
  challenges with sets of at most `n` elements leave the sum at most `1 / 2 ^ 119` while `k * n`
  is `2 ^ 133` at most. No lemma bounds their sets yet.
* Six of the 8 pair events are counted and not yet stated as events of a log (`pairs`). The
  bound counts all 8.
* The terms of the third and of the fourth stage count no proof of work, though the verifier
  asks for 10 bits in front of each round of the fp64 bit sumcheck
  (`Transcript.checkCircuitWork`). `Recovery.sum_error_withWork_lt`: with those bits the sum
  would be less than `1 / 2 ^ 120`, and the level 120.

## What is proved, and what is not

The inequalities above, which are about rational numbers. No key in the tree is proved to have
the counts: the Recovery key is not in the tree, and `Key.testRecoveryKey` has no counts, as
the bytes of its binary circuit are empty. Nothing but `Recovery.soundness_prob_le` is a
probability, and that one is the composition's theorem under its hypotheses.
-/

namespace PQZcash.Hinoki.Composition

open scoped ENNReal NNRat

/-- The rational bound `1 / 2 ^ n`, as a probability, is `1 / 2 ^ n`. -/
theorem bound_one_div_two_pow (n : ℕ) : bound (1 / 2 ^ n) = 1 / 2 ^ n := by
  have h := bound_div_natCast 1 (b := 2 ^ n) (by positivity)
  simpa using h

namespace Recovery

/-! ## The formula at the counts -/

/-- **The level is the formula's**: at a budget of exactly `2 ^ q`, for `q` up to 120, the
formula is more than `1 / 2 ^ (120 - q)`, whatever the number of pair events. -/
theorem lt_epsilon {q : ℕ} (hq : q ≤ 120) (n : ℕ) :
    1 / 2 ^ (120 - q) < epsilon (2 ^ q) counts.terms n := by
  have hsplit : (2 : ℚ≥0) ^ 120 = 2 ^ q * 2 ^ (120 - q) := by
    rw [← pow_add, Nat.add_sub_cancel' hq]
  calc (1 : ℚ≥0) / 2 ^ (120 - q) = 2 ^ q * (1 / 2 ^ 120) := by
        rw [mul_one_div, hsplit, ← div_div, div_self (by positivity)]
    _ < 2 ^ q * (counts.terms.map Term.error).sum :=
        mul_lt_mul_of_pos_left lt_sum_error (by positivity)
    _ ≤ epsilon (2 ^ q) counts.terms n := by
        rw [epsilon, Nat.cast_pow, Nat.cast_ofNat]
        exact le_self_add

/-! ## The classes that the list lacks -/

/-- **More Pallas challenges leave the level**: `k` challenges of the Pallas base field with
sets of at most `n` elements, with `k * n ≤ 2 ^ 133`, add `1 / 2 ^ 121` at most, and the sum
stays `1 / 2 ^ 119` at most. The three classes of the third stage that the list lacks are such
challenges. -/
theorem sum_error_add_pallas_le {k n : ℕ} (h : k * n ≤ 2 ^ 133) :
    (counts.terms.map Term.error).sum + k * (Term.pallas n).error ≤ 1 / 2 ^ 119 := by
  have hcast : (k : ℚ≥0) * n ≤ 2 ^ 133 := by exact_mod_cast h
  have hmore : (k : ℚ≥0) * (Term.pallas n).error ≤ 128 / 2 ^ 128 := by
    calc (k : ℚ≥0) * (Term.pallas n).error ≤ k * (n / 2 ^ 254) :=
          mul_le_mul_of_nonneg_left (Term.error_pallas_le n) zero_le
      _ = k * n / 2 ^ 254 := (mul_div_assoc _ _ _).symm
      _ ≤ 2 ^ 133 / 2 ^ 254 := div_le_div_of_nonneg_right hcast zero_le
      _ = 128 / 2 ^ 128 := by norm_num
  calc (counts.terms.map Term.error).sum + k * (Term.pallas n).error
      ≤ 262 / 2 ^ 128 + 128 / 2 ^ 128 := add_le_add sum_error_between.2.le hmore
    _ = 390 / 2 ^ 128 := by rw [← add_div]; norm_num
    _ ≤ 1 / 2 ^ 119 := div_two_pow_add_le (j := 9) 119 (by norm_num)

/-! ## The proofs of work that the terms do not count -/

/-- The classes of the Recovery key's counts, with the 10 bits of work that the verifier asks for
in front of each round of the fp64 bit sumcheck (`Transcript.checkCircuitWork`). The terms of
`counts` have these rounds with no work. -/
def classesWithWork : List Class :=
  counts.pallas ++ [⟨25, Term.bytes16 1⟩, ⟨counts.grid.logBits, Term.bytes16 2 10⟩] ++ counts.bitz
    ++ counts.binaryClasses ++ counts.ringSwitch ++ counts.opening

/-- **With the work of the fourth stage's rounds, the level would be 120**: the errors of the
terms would sum to less than `218 / 2 ^ 128`, so to less than `1 / 2 ^ 120`. That a proof of
work of this kind multiplies with the challenge behind it is not proved. -/
theorem sum_error_withWork_lt : Class.sumError classesWithWork < 1 / 2 ^ 120 := by
  have h : Class.Proper classesWithWork
      ∧ (Class.quotient classesWithWork).1 * 2 ^ 128
        < 218 * (Class.quotient classesWithWork).2 := by
    decide +kernel
  exact (Class.sumError_lt (classes := classesWithWork) (a := 218) (k := 128) h.1 h.2).trans_le
    (div_two_pow_add_le (j := 8) 120 (by norm_num))

/-! ## For every key with these counts -/

/-- A key with the counts of the Recovery key has the terms of those counts. -/
theorem terms_eq {key : Key} (hcounts : Counts.ofKey? key = some counts) :
    terms key = counts.terms := by
  rw [terms, hcounts]
  rfl

end Recovery

end PQZcash.Hinoki.Composition
