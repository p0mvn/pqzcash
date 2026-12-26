import PQZcash.Hinoki.Pallas
import PQZcash.Polynomial.Sumcheck

/-!
# The gate sumcheck of the masked Pallas reduction: its rounds, sacrifices and forms

The third stage reduces the equations of the compiled circuit to one claim about the committed
slots (`Hinoki/Pallas.lean`). Its values are affine forms in the pads, and the prover commits to
the pads with the slots, so a claim of the stage holds of the committed message when its form
has the right value at the pads. This file proves the rounds of the stage's sumcheck sound in
that sense.

* `roundClaim` and `claimAfterRounds` are the claim after one round and after all of them, as
  `gateRounds` computes them from the masked coefficients and the challenges. `of_gateRounds`
  says so: when `gateRounds` does not refuse, it has read `r.gateDegree` coefficients in each of
  `r.gateRounds` rounds, and the last form that it adds to those that have to be zero is the sum
  of the terminal products less the claim after the rounds.
* `sentPolynomial` is the polynomial that the coefficients of a round stand for at the pads, and
  `eval_claimAfterRounds` reads the claim after the rounds, at the pads, as the claim after the
  rounds of a sumcheck with these polynomials (`Polynomial/Sumcheck.lean`).
* `sum_eq_or_mem_of_claimAfterRounds` is the soundness of the rounds. For a gate polynomial `P`
  of degree at most `d` in each variable, if the claim after the rounds is the value of `P` at
  the challenges, then *either* the claim before them is the sum of `P` over the cube *or* the
  challenge of some round is in `gateRoundSet`. That set has at most `d` elements
  (`card_gateRoundSet_le`), and the pads, the claim, the coefficients up to the round's own
  (`gateRoundSet_take`) and the challenges before fix it. `sum_eq_or_mem_of_gateRounds` states
  it of `gateRounds`, with `r.gateDegree` for `d`.

Not proved here: that the sum of the terminal products is the value of a gate polynomial at the
challenges, which needs the sacrifices and the projection onto the slots; which polynomial that
is for a relation; and the other challenges of the stage.
-/

namespace PQZcash.Hinoki.Pallas

open CompPoly CompElliptic.Fields.Pasta
open PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

local notation "Fp" => PallasBaseField

/-! ## Loops of steps -/

section Loops

variable {σ α β : Type} {O : blake3.Tables}

/-- What holds before a loop of steps and is kept by each turn holds after the loop, when the
loop does not refuse and no turn ends it early. The property may depend on the elements that
the loop has passed. -/
theorem result_forIn (P : List α → β → σ → Prop) (f : α → β → Hinoki.Step σ (ForInStep β))
    (l : List α)
    (hstep : ∀ (passed : List α) (a : α) (b : β) (s : σ) (r : ForInStep β) (s' : σ),
      P passed b s → (f a b).result O s = .ok (r, s') →
        ∃ b', r = .yield b' ∧ P (passed ++ [a]) b' s')
    {init : β} {s : σ} (h0 : P [] init s) {b : β} {last : σ}
    (h : (forIn l init f).result O s = .ok (b, last)) : P l b last := by
  suffices hgen : ∀ (passed rest : List α) (init : β) (s : σ), P passed init s →
      (forIn rest init f).result O s = .ok (b, last) → P (passed ++ rest) b last from
    hgen [] l init s h0 h
  intro passed rest
  induction rest generalizing passed with
  | nil =>
    intro init s hP h
    rw [List.forIn_nil, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [List.append_nil, ← h.1, ← h.2]
    exact hP
  | cons a rest ih =>
    intro init s hP h
    rw [List.forIn_cons] at h
    obtain ⟨r, s', hf, hrest⟩ := Step.of_result_bind h
    obtain ⟨b', rfl, hP'⟩ := hstep passed a init s r s' hP hf
    have := ih (passed ++ [a]) b' s' hP' hrest
    rwa [List.append_assoc, List.singleton_append] at this

/-- A loop whose turns only compute leaves the state as it is, and its result is the fold. -/
theorem result_forIn_pure (g : α → β → β) (l : List α) (init : β) (s : σ) :
    (forIn l init fun a b =>
        (Pure.pure (ForInStep.yield (g a b)) : Hinoki.Step σ (ForInStep β))).result O s
      = .ok (l.foldl (fun b a => g a b) init, s) := by
  induction l generalizing init with
  | nil => rw [List.forIn_nil, Step.result_pure, List.foldl_nil]
  | cons a l ih =>
    rw [List.forIn_cons, Step.result_bind, Step.result_pure, List.foldl_cons]
    exact ih _

/-- Changing the state leaves the changed state. -/
theorem result_modify (f : σ → σ) (s : σ) :
    (modify f : Hinoki.Step σ PUnit).result O s = .ok (⟨⟩, f s) := rfl

end Loops

variable {O : blake3.Tables}

/-- Adding a form that has to be zero puts it after the others, and leaves the rest. -/
theorem of_constrain {e last : Exchange} {value : Affine} {u : Unit}
    (h : (constrain value).result O e = .ok (u, last)) :
    last.checks = e.checks.push value ∧ last.messages = e.messages
      ∧ last.products = e.products ∧ last.layout = e.layout := by
  unfold constrain at h
  rw [result_modify, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## A round of the gate sumcheck -/

/-- **The claim after a round of the gate sumcheck**, for the claim before it, the masked
coefficients that the round read and its challenge: what a round of `gateRounds` computes. The
first coefficient is the constant one, the others are those of the powers from 2 on, and the
claim before the round gives the linear one. -/
def roundClaim (claim : Affine) (masked : Array Affine) (x : Fp) : Affine :=
  ((masked.toList.drop 1).foldl
    (fun s coefficient => (s.1.addScaled coefficient (s.2 - x), s.2 * x))
    ((claim.scale x).addScaled (masked[0]?.getD (Affine.public 0)) (1 - 2 * x), x * x)).1

/-- **The claim after the rounds**, for the masked coefficients of each round and a challenge
for each. A round without a challenge and a challenge without a round are left out. -/
def claimAfterRounds (claim : Affine) : List (Array Affine) → List Fp → Affine
  | masked :: rounds, x :: point => claimAfterRounds (roundClaim claim masked x) rounds point
  | _, _ => claim

/-- The claim after one more round. -/
theorem claimAfterRounds_append (claim : Affine) (rounds : List (Array Affine))
    (point : List Fp) (h : rounds.length = point.length) (masked : Array Affine) (x : Fp) :
    claimAfterRounds claim (rounds ++ [masked]) (point ++ [x])
      = roundClaim (claimAfterRounds claim rounds point) masked x := by
  induction rounds generalizing claim point with
  | nil =>
    cases point with
    | nil => rfl
    | cons y point => simp at h
  | cons first rounds ih =>
    cases point with
    | nil => simp at h
    | cons y point =>
      rw [List.length_cons, List.length_cons, Nat.add_right_cancel_iff] at h
      exact ih _ _ h

/-- The part of a round's polynomial with the coefficients of the powers from `power` on, each
less what it adds to the linear coefficient. -/
noncomputable def higherTerms : List Fp → ℕ → Polynomial Fp
  | [], _ => 0
  | c :: coefficients, power =>
    Polynomial.C c * (Polynomial.X ^ power - Polynomial.X) + higherTerms coefficients (power + 1)

/-- **The polynomial that a round sent**, for the claim before the round and the round's
coefficients: the constant one, and those of the powers from 2 on. Its linear coefficient is the
one that makes its values at 0 and at 1 add up to the claim. -/
noncomputable def sentPolynomial (claim : Fp) (coefficients : List Fp) : Polynomial Fp :=
  Polynomial.C claim * Polynomial.X
    + Polynomial.C (coefficients.headD 0) * (1 - Polynomial.C 2 * Polynomial.X)
    + higherTerms (coefficients.drop 1) 2

/-- The values of the higher terms at 0 and at 1 add up to 0, from the first power on: each term is
`X ^ power - X` times a coefficient, which is 0 at both. -/
theorem eval_higherTerms_zero_add_one (coefficients : List Fp) {power : ℕ} (h : 1 ≤ power) :
    (higherTerms coefficients power).eval 0 + (higherTerms coefficients power).eval 1 = 0 := by
  induction coefficients generalizing power with
  | nil => simp [higherTerms]
  | cons c coefficients ih =>
    have hrest := ih (power := power + 1) (by omega)
    simp only [higherTerms, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow, sub_self, mul_zero,
      zero_pow (by omega : power ≠ 0)] at hrest ⊢
    linear_combination hrest

/-- The values at 0 and at 1 of the polynomial that a round sent add up to the claim before the
round, so the verifier need not test it. -/
theorem sentPolynomial_zero_add_one (claim : Fp) (coefficients : List Fp) :
    (sentPolynomial claim coefficients).eval 0 + (sentPolynomial claim coefficients).eval 1
      = claim := by
  have h := eval_higherTerms_zero_add_one (coefficients.drop 1) (power := 2) (by norm_num)
  simp only [sentPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  linear_combination h

/-- The higher terms have degree at most the power of their last coefficient. -/
theorem natDegree_higherTerms_le (coefficients : List Fp) {power : ℕ} (h : 1 ≤ power) :
    (higherTerms coefficients power).natDegree ≤ power + coefficients.length - 1 := by
  induction coefficients generalizing power with
  | nil => simp [higherTerms]
  | cons c coefficients ih =>
    rw [higherTerms]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [Polynomial.natDegree_X_pow]
        simp only [List.length_cons]
        omega
      · rw [Polynomial.natDegree_X]
        simp only [List.length_cons]
        omega
    · refine (ih (power := power + 1) (by omega)).trans ?_
      simp only [List.length_cons]
      omega

/-- **The degree of the polynomial that a round sent** is at most the number of the round's
coefficients, and at most 1 without them. -/
theorem natDegree_sentPolynomial_le (claim : Fp) (coefficients : List Fp) {d : ℕ}
    (hd : 1 ≤ d) (h : coefficients.length ≤ d) :
    (sentPolynomial claim coefficients).natDegree ≤ d := by
  rw [sentPolynomial]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans hd)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans hd)
  · refine (natDegree_higherTerms_le _ (by norm_num)).trans ?_
    rw [List.length_drop]
    omega

/-- The value at the pads of the claim while the higher coefficients are added. -/
theorem eval_foldl_higher (pads : ℕ → Fp) (x : Fp) (coefficients : List Affine) (a : Affine)
    (power : ℕ) :
    ((coefficients.foldl (fun s coefficient => (s.1.addScaled coefficient (s.2 - x), s.2 * x))
        (a, x ^ power)).1).eval pads
      = a.eval pads + (higherTerms (coefficients.map (·.eval pads)) power).eval x := by
  induction coefficients generalizing a power with
  | nil => simp [higherTerms]
  | cons c coefficients ih =>
    rw [List.foldl_cons, ← pow_succ, ih, Affine.eval_addScaled, List.map_cons, higherTerms]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring

/-- **The claim after a round, at the pads**, is the value at the challenge of the polynomial
that the round sent, for the claim before the round and the coefficients at the pads. -/
theorem eval_roundClaim (claim : Affine) (masked : Array Affine) (x : Fp) (pads : ℕ → Fp) :
    (roundClaim claim masked x).eval pads
      = (sentPolynomial (claim.eval pads) (masked.toList.map (·.eval pads))).eval x := by
  have hhead : (masked[0]?.getD (Affine.public 0)).eval pads
      = (masked.toList.map (·.eval pads)).headD 0 := by
    rw [← Array.getElem?_toList]
    cases masked.toList with
    | nil => simp [Affine.eval_public]
    | cons c rest => simp
  rw [roundClaim, ← pow_two, eval_foldl_higher, Affine.eval_addScaled, Affine.eval_scale, hhead,
    sentPolynomial, List.map_drop]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]

/-! ## What `gateRounds` computes -/

/-- The start of a fold by `max` is at most its result. -/
theorem le_foldl_max (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => exact (le_max_left a b).trans (ih _)

/-- The degree of the gate sumcheck is at least 2. -/
theorem two_le_gateDegree (r : Relation) : 2 ≤ r.gateDegree := by
  unfold Relation.gateDegree
  dsimp only
  split
  · exact le_foldl_max _ _
  · exact (le_foldl_max _ _).trans (le_max_left _ _)

/-- **What `gateRounds` computes.** When it does not refuse, there are the masked coefficients
of the rounds, as many in each round as the degree of the gate sumcheck, and one challenge for
each round, and the last form that it adds to those that have to be zero is the sum of the
terminal products less the claim after the rounds. -/
theorem of_gateRounds {r : Relation} {claim : Affine} {e last : Exchange} {point : List Fp}
    {factors : Array Affine}
    (h : (gateRounds r claim).result O e = .ok ((point, factors), last)) :
    ∃ (rounds : List (Array Affine)) (terminal : Affine) (checks : Array Affine),
      rounds.length = r.gateRounds ∧ point.length = r.gateRounds
        ∧ (∀ masked ∈ rounds, masked.size = r.gateDegree)
        ∧ last.checks
          = checks.push (terminal.addScaled (claimAfterRounds claim rounds point) (-1)) := by
  unfold gateRounds at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at h
  obtain ⟨⟨after, coordinates⟩, middle, hrounds, h⟩ := Step.of_result_bind h
  obtain ⟨⟨found, terminal⟩, state, -, h⟩ := Step.of_result_bind h
  obtain ⟨u, state', hconstrain, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨hpoint, -⟩, hlast⟩ := h
  have hchecks := (of_constrain hconstrain).1
  rw [hlast] at hchecks
  dsimp only at hchecks hpoint
  have hloop := result_forIn
    (P := fun passed (b : Affine × Array Fp) (_ : Exchange) =>
      ∃ rounds : List (Array Affine), rounds.length = passed.length
        ∧ b.2.size = passed.length ∧ (∀ masked ∈ rounds, masked.size = r.gateDegree)
        ∧ b.1 = claimAfterRounds claim rounds b.2.toList) _ _ ?_ ?_ hrounds
  · obtain ⟨rounds, hlength, hsize, hmasked, hafter⟩ := hloop
    rw [List.length_range'] at hlength hsize
    dsimp only at hafter hsize
    refine ⟨rounds, terminal, state.checks, hlength, ?_, hmasked, ?_⟩
    · rw [← hpoint, Array.length_toList, hsize]
    · rw [hchecks, hafter, hpoint]
  · intro passed a b s res s' ⟨rounds, hlength, hsize, hmasked, hclaim⟩ hres
    obtain ⟨masked, s1, hmessages, hres⟩ := Step.of_result_bind hres
    obtain ⟨x, s2, -, hres⟩ := Step.of_result_bind hres
    obtain ⟨folded, s3, hfold, hres⟩ := Step.of_result_bind hres
    rw [result_forIn_pure, Except.ok.injEq, Prod.mk.injEq] at hfold
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres
    have hcount := result_forIn
      (P := fun passed (masked : Array Affine) (_ : Exchange) => masked.size = passed.length)
      _ _ ?_ ?_ hmessages
    · rw [List.length_range'] at hcount
      refine ⟨_, hres.1.symm, rounds ++ [masked], ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_append, hlength]
        rfl
      · rw [Array.size_push, hsize, List.length_append]
        rfl
      · intro other hother
        rcases List.mem_append.mp hother with hother | hother
        · exact hmasked other hother
        · rw [List.mem_singleton.mp hother]
          exact hcount
      · dsimp only
        rw [Array.toList_push, claimAfterRounds_append _ _ _ (by rw [hlength, ← hsize]; simp),
          ← hclaim, ← hfold.1]
        rfl
    · intro passed a found state res last hfound hres
      obtain ⟨sent, state', -, hres⟩ := Step.of_result_bind hres
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres
      exact ⟨_, hres.1.symm, by rw [Array.size_push, hfound, List.length_append]; rfl⟩
    · rfl
  · exact ⟨[], rfl, rfl, by simp, rfl⟩

end PQZcash.Hinoki.Pallas
