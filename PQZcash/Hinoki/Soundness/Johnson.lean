import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PQZcash.Coding.ReedSolomon
import PQZcash.Hinoki.Beep.Basis
import PQZcash.Hinoki.Beep.Policy

/-!
# The Johnson analysis of the BEEP levels

At each of its two levels the BEEP opening has an agreement threshold: a number of positions
`outside`, and a bound `list` on the codewords that differ from any one word at no more than
`outside` positions. `PQZcash/Hinoki/Beep/Policy.lean` computes the two numbers as the Rust does,
and proves nothing of them. Here the code of a level is list decodable at that threshold with
that bound, by the Johnson bound of `PQZcash/Coding/Johnson.lean`.

## The numbers

A level's code has `n` positions and lanes of dimension `k`, with `n = 2 ^ logInvRate * k`
(`Code.positions`, `dimension`). Two different codewords agree at no more than `k - 1`
positions.

* With an explicit slack `2 ^ -slackLog`, `johnson` takes the agreement count
  `t = ⌈√(n * k)⌉ + ⌈n / 2 ^ slackLog⌉` (`agreementAt`), leaves the other `n - t` positions
  outside, and takes `⌊n * (t - (k - 1)) / (t * t - n * (k - 1))⌋` for the list bound, which is
  the quotient of the Johnson bound.
* Without one, `defaultJohnson` leaves `⌊(255 * n - ⌈√(n * n * 2 ^ (16 - logInvRate))⌉) / 256⌋`
  positions outside, and its list bound does not depend on `n`.

`threshold` is the one that `security` takes, and the numbers of a level that `security`
computes from it are the list bound, the work of a fold challenge and of a batching challenge,
and the agreement count of the queries.

## The code

A lane of a level's code is a word of the Reed–Solomon code of dimension `k` at the points
`fieldOfNat 0, …, fieldOfNat (n - 1)` (`laneCode`), and a codeword holds one lane's symbol for
each lane at each position (`Coding.interleaved`). The bound does not depend on the number of
lanes, so it holds of the code after each of the level's folds, which halve the lanes.

## What is proved

* `positions_mul_overlap_lt`: the agreement count of `johnson` meets the hypothesis of the
  Johnson bound, `t * t > n * (k - 1)`.
* `listDecodable_johnson`: a code of `n` positions with the overlap `k - 1` is list decodable
  at `n - outside` with the bound `list` of `johnson`, if the agreement count is at most `n`.
  It is, for a rate of a quarter at most and a slack of a half at most
  (`agreementAt_le_positions`).
* `listDecodable_default`: the same with the numbers of `defaultJohnson`, for a rate from
  `2 ^ -1` to `2 ^ -16`.
* `listDecodable_level`: the code of a level, over any lanes, is list decodable at
  `positions - (threshold code slackLog).outside` with the bound `(threshold code slackLog).list`,
  within the ranges of `InRange`.
* `inRange_of_new?`, `inRange_of_ofFrame?`: the two levels of a policy that key generation
  builds, or that is read from a key's frame, are within those ranges. So
  `listDecodable_first` and `listDecodable_second` hold of every key's policy.
* `§ The Recovery key` has the numbers of the Recovery key's two levels, which the kernel
  checks.

## What is not proved

That the codewords which the Rust's encoder gives are the words of `laneCode` is not proved
here: the weights of `NovelBasis` are not shown to be the values of polynomials of degree less
than `k`. The numbers of queries, `independentQueries` and `distinctQueries`, are not treated.
And nothing here bounds an error of the opening: the round errors of BEEP take these list
bounds, and are stated elsewhere.
-/

namespace PQZcash.Hinoki.Beep.Johnson

open PQZcash.Coding PQZcash.Fields BF128Ghash

/-! ## Square roots and quotients, rounded up -/

/-- The square of `ceilSqrt x` is at least `x`. -/
theorem le_ceilSqrt_mul_self (x : ℕ) : x ≤ ceilSqrt x * ceilSqrt x := by
  unfold ceilSqrt
  split
  · next h => exact h.ge
  · exact (Nat.lt_succ_sqrt x).le

/-- `ceilSqrt x` is the least number whose square is at least `x`. -/
theorem ceilSqrt_le {x m : ℕ} (h : x ≤ m * m) : ceilSqrt x ≤ m := by
  unfold ceilSqrt
  split
  · exact (Nat.sqrt_le_sqrt h).trans (Nat.sqrt_eq m).le
  · next hne =>
    refine Nat.sqrt_lt.mpr (lt_of_le_of_ne h fun heq => hne ?_)
    rw [heq, Nat.sqrt_eq]

/-- `divCeil a b` times `b` is at least `a`. -/
theorem le_divCeil_mul (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ divCeil a b * b := by
  have h := Nat.lt_div_mul_add (a := a + b - 1) hb
  unfold divCeil
  omega

/-- `divCeil a b` is the least number whose product with `b` is at least `a`. -/
theorem divCeil_le {a b m : ℕ} (hb : 0 < b) (h : a ≤ m * b) : divCeil a b ≤ m := by
  unfold divCeil
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr ?_)
  rw [Nat.succ_mul]
  omega

/-! ## The threshold at an explicit slack -/

/-- The dimension of a lane's code: the number of words of a lane of the message (`dimension` in
`johnson`). -/
def dimension (code : Code) : ℕ := code.positions >>> code.logInvRate

/-- The agreement count of `johnson` at the slack `2 ^ -slackLog` (`agreement`): the square root
of the positions times the dimension, plus the positions over `2 ^ slackLog`, each rounded up. -/
def agreementAt (code : Code) (slackLog : ℕ) : ℕ :=
  ceilSqrt (code.positions * dimension code) + divCeil code.positions (2 ^ slackLog)

/-- A lane of a message of `2 ^ messageLog` words in rows of `2 ^ lanesLog` lanes has
`2 ^ (messageLog - lanesLog)` words. -/
theorem dimension_eq (code : Code) : dimension code = 2 ^ (code.messageLog - code.lanesLog) := by
  rw [dimension, Code.positions, Nat.shiftRight_eq_div_pow, Nat.pow_add,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- A code has a position. -/
theorem positions_pos (code : Code) : 0 < code.positions := Nat.two_pow_pos _

/-- **What `johnson` computes**: the positions outside the agreement count, and the quotient of
the Johnson bound for the overlap `dimension - 1`, rounded down. -/
theorem johnson_eq (code : Code) (slackLog : ℕ) :
    johnson code slackLog
      = { outside := code.positions - agreementAt code slackLog
          list := code.positions * (agreementAt code slackLog - (dimension code - 1))
            / (agreementAt code slackLog * agreementAt code slackLog
              - code.positions * (dimension code - 1)) } := rfl

/-- **The agreement count meets the hypothesis of the Johnson bound**: its square is more than
the positions times the overlap. The rounded square root alone gives the positions times the
dimension, and the slack adds one position at least. -/
theorem positions_mul_overlap_lt (code : Code) (slackLog : ℕ) :
    code.positions * (dimension code - 1)
      < agreementAt code slackLog * agreementAt code slackLog := by
  have hroot := le_ceilSqrt_mul_self (code.positions * dimension code)
  have hslack : 1 ≤ divCeil code.positions (2 ^ slackLog) := by
    have h := le_divCeil_mul code.positions (Nat.two_pow_pos slackLog)
    have hpos := positions_pos code
    by_contra hzero
    rw [not_le, Nat.lt_one_iff] at hzero
    rw [hzero] at h
    omega
  have hmono : code.positions * (dimension code - 1) ≤ code.positions * dimension code :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hstep : ceilSqrt (code.positions * dimension code)
        * ceilSqrt (code.positions * dimension code)
      < agreementAt code slackLog * agreementAt code slackLog := by
    have hlt : ceilSqrt (code.positions * dimension code) < agreementAt code slackLog := by
      unfold agreementAt
      omega
    exact Nat.mul_self_lt_mul_self hlt
  omega

/-- **The agreement count is at most the positions**, for a rate of a quarter at most and a
slack of a half at most: each of its two parts is at most half of the positions. -/
theorem agreementAt_le_positions {code : Code} {slackLog : ℕ} (hrate : 2 ≤ code.logInvRate)
    (hslack : 1 ≤ slackLog) : agreementAt code slackLog ≤ code.positions := by
  obtain ⟨d, hd⟩ : ∃ d, d = code.messageLog - code.lanesLog := ⟨_, rfl⟩
  have hn : code.positions = 2 * 2 ^ (d + code.logInvRate - 1) := by
    rw [Code.positions, ← hd, ← pow_succ']
    congr 1
    omega
  have hk : dimension code = 2 ^ d := hd ▸ dimension_eq code
  have hroot : ceilSqrt (code.positions * dimension code) ≤ 2 ^ (d + code.logInvRate - 1) := by
    refine ceilSqrt_le ?_
    rw [hn, hk, ← pow_succ', ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hquot : divCeil code.positions (2 ^ slackLog) ≤ 2 ^ (d + code.logInvRate - 1) := by
    refine divCeil_le (Nat.two_pow_pos _) ?_
    rw [hn]
    calc 2 * 2 ^ (d + code.logInvRate - 1) = 2 ^ (d + code.logInvRate - 1) * 2 ^ 1 := by ring
      _ ≤ 2 ^ (d + code.logInvRate - 1) * 2 ^ slackLog :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hslack)
  unfold agreementAt
  omega

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- **The list bound of `johnson`, at its agreement count.** A code with as many positions as
`code`, any two words of which agree at no more than `dimension code - 1` positions, is list
decodable at the agreement count of `johnson` with the list bound of `johnson`. -/
theorem listDecodable_agreementAt {C : Set (ι → α)} {code : Code}
    (hι : Fintype.card ι = code.positions) (hC : Overlap C (dimension code - 1))
    (slackLog : ℕ) :
    ListDecodable C (agreementAt code slackLog) (johnson code slackLog).list := by
  have h := hC.listDecodable (t := agreementAt code slackLog)
    (by rw [hι]; exact positions_mul_overlap_lt code slackLog)
  rw [hι] at h
  exact h

/-- **The list bound of `johnson`, by the positions outside.** If the agreement count is at most
the positions, the code is list decodable at the positions less those that `johnson` leaves
outside, with the list bound of `johnson`. Without the hypothesis no position is outside, and
the list bound can be zero. -/
theorem listDecodable_johnson {C : Set (ι → α)} {code : Code}
    (hι : Fintype.card ι = code.positions) (hC : Overlap C (dimension code - 1)) {slackLog : ℕ}
    (hle : agreementAt code slackLog ≤ code.positions) :
    ListDecodable C (code.positions - (johnson code slackLog).outside)
      (johnson code slackLog).list := by
  have hsub : code.positions - (johnson code slackLog).outside = agreementAt code slackLog :=
    Nat.sub_sub_self hle
  rw [hsub]
  exact listDecodable_agreementAt hι hC slackLog

/-! ## The default threshold -/

/-- The default threshold, with its shifts written as products and quotients. -/
theorem defaultJohnson_eq (positions logInvRate : ℕ) :
    defaultJohnson positions logInvRate
      = { outside :=
            (255 * positions - ceilSqrt (positions * positions * 2 ^ (16 - logInvRate))) / 2 ^ 8
          list := divCeil (ceilSqrt (2 ^ (50 - logInvRate)) - 2 ^ 16)
            (2 ^ (18 - logInvRate) - 1) } := by
  simp only [defaultJohnson, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.one_mul]

/-- The arithmetic of the default list bound, over the integers. With `Y = 2 ^ (16 - r)`, `R` and
`Q` are bounds from above on `n * √Y` and on `2 ^ 17 * √Y`, `l` is the default list bound, and
`L` is a number that the Johnson bound allows. -/
private theorem default_list_arith {n R Y Q l L : ℤ} (hn : 0 < n) (hR0 : 0 ≤ R)
    (hR : n * n * Y ≤ R * R) (hY : 1 ≤ Y) (hQ0 : 0 ≤ Q) (hQ : 2 ^ 34 * Y ≤ Q * Q)
    (hl0 : 0 ≤ l) (hl : Q ≤ l * (4 * Y - 1) + 2 ^ 16)
    (hL : L * (n + 2 * R) ≤ 2 ^ 16 * n) : L ≤ l := by
  by_contra hlt
  have hL1 : l + 1 ≤ L := by omega
  have h1 : (l + 1) * (n + 2 * R) ≤ 2 ^ 16 * n :=
    (mul_le_mul_of_nonneg_right hL1 (by linarith)).trans hL
  rcases le_or_gt (2 ^ 16) l with hbig | hsmall
  · nlinarith [mul_nonneg hl0 hR0, mul_pos (by linarith : (0 : ℤ) < l + 1 - 2 ^ 16) hn]
  · -- The default list bound `l` has `2 * l * √Y ≥ 2 ^ 16 - l`.
    have hsq : 2 ^ 34 * Y ≤ (4 * l * Y + (2 ^ 16 - l)) ^ 2 := by
      have hle : Q ≤ 4 * l * Y + (2 ^ 16 - l) := by linarith
      calc 2 ^ 34 * Y ≤ Q * Q := hQ
        _ ≤ (4 * l * Y + (2 ^ 16 - l)) * (4 * l * Y + (2 ^ 16 - l)) :=
          mul_self_le_mul_self hQ0 hle
        _ = (4 * l * Y + (2 ^ 16 - l)) ^ 2 := by ring
    have hfact : (4 * Y - 1) * (4 * Y * l ^ 2 - (2 ^ 16 - l) ^ 2)
        = (4 * l * Y + (2 ^ 16 - l)) ^ 2 - 2 ^ 34 * Y := by ring
    have hroot : (2 ^ 16 - l) ^ 2 ≤ 4 * Y * l ^ 2 := by
      have h := (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℤ) < 4 * Y - 1)).mp
        (by rw [hfact]; linarith : (0 : ℤ) ≤ (4 * Y - 1) * (4 * Y * l ^ 2 - (2 ^ 16 - l) ^ 2))
      linarith
    -- A number above it has `2 * (l + 1) * √Y ≤ 2 ^ 16 - l - 1`.
    have h2 : 2 * (l + 1) * R ≤ (2 ^ 16 - l - 1) * n := by linarith
    have h3 : (2 * (l + 1) * R) ^ 2 ≤ ((2 ^ 16 - l - 1) * n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have h4 : 4 * (l + 1) ^ 2 * (n * n * Y) ≤ 4 * (l + 1) ^ 2 * (R * R) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    have h5 : (4 * (l + 1) ^ 2 * Y - (2 ^ 16 - l - 1) ^ 2) * (n * n) ≤ 0 := by linarith
    have h6 : 4 * (l + 1) ^ 2 * Y ≤ (2 ^ 16 - l - 1) ^ 2 := by
      by_contra hgt
      have hpos := mul_pos (by linarith : (0 : ℤ) < 4 * (l + 1) ^ 2 * Y - (2 ^ 16 - l - 1) ^ 2)
        (mul_pos hn hn)
      linarith
    nlinarith [mul_nonneg hl0 (by linarith : (0 : ℤ) ≤ Y - 1), mul_nonneg hl0 hl0]

/-- **The default threshold meets the Johnson bound.** For `n` positions, a rate of `2 ^ -r`
with `r` from 1 to 16, and an overlap `a` of at most the rate's part of the positions: the
agreement count that the default threshold leaves has a square above `n * a`, and the quotient
of the Johnson bound is at most the default list bound. -/
theorem default_bound {n r a : ℕ} (hn : 0 < n) (hr : 1 ≤ r) (hr' : r ≤ 16)
    (ha : 2 ^ r * a ≤ n) :
    n * a < (n - (defaultJohnson n r).outside) * (n - (defaultJohnson n r).outside)
      ∧ n * (n - (defaultJohnson n r).outside - a)
          / ((n - (defaultJohnson n r).outside) * (n - (defaultJohnson n r).outside) - n * a)
        ≤ (defaultJohnson n r).list := by
  rw [defaultJohnson_eq]
  dsimp only
  -- `Y` is the inverse of the rate, scaled by `2 ^ 16`.
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 ^ (16 - r) := ⟨_, rfl⟩
  have hYpos : 1 ≤ Y := hY ▸ Nat.one_le_two_pow
  have hYle : Y ≤ 2 ^ 15 := hY ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have h16 : 2 ^ r * Y = 2 ^ 16 := by rw [hY, ← pow_add]; congr 1; omega
  have h50 : 2 ^ (50 - r) = 2 ^ 34 * Y := by rw [hY, ← pow_add]; congr 1; omega
  have h18 : 2 ^ (18 - r) = 4 * Y := by
    rw [hY, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
  rw [← hY, h50, h18]
  obtain ⟨R, hRdef⟩ : ∃ R, R = ceilSqrt (n * n * Y) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = ceilSqrt (2 ^ 34 * Y) := ⟨_, rfl⟩
  obtain ⟨l, hldef⟩ : ∃ l, l = divCeil (Q - 2 ^ 16) (4 * Y - 1) := ⟨_, rfl⟩
  rw [← hRdef, ← hQdef, ← hldef]
  have hR : n * n * Y ≤ R * R := hRdef ▸ le_ceilSqrt_mul_self _
  have hR255 : R ≤ 255 * n := by
    rw [hRdef]
    refine ceilSqrt_le ?_
    calc n * n * Y ≤ n * n * 2 ^ 15 := Nat.mul_le_mul_left _ hYle
      _ ≤ 255 * n * (255 * n) := by nlinarith
  have hQ : 2 ^ 34 * Y ≤ Q * Q := hQdef ▸ le_ceilSqrt_mul_self _
  have hl : Q ≤ l * (4 * Y - 1) + 2 ^ 16 := by
    have h := le_divCeil_mul (Q - 2 ^ 16) (by omega : 0 < 4 * Y - 1)
    rw [← hldef] at h
    omega
  -- The agreement count `t` that the threshold leaves is `(n + R) / 256` at least.
  obtain ⟨t, htdef⟩ : ∃ t, t = n - (255 * n - R) / 2 ^ 8 := ⟨_, rfl⟩
  rw [← htdef]
  have ht : n + R ≤ 256 * t ∧ t ≤ n := by
    have h := Nat.div_mul_le_self (255 * n - R) (2 ^ 8)
    omega
  have ha16 : 2 ^ 16 * (n * a) ≤ n * n * Y := by
    calc 2 ^ 16 * (n * a) = n * Y * (2 ^ r * a) := by rw [← h16]; ring
      _ ≤ n * Y * n := Nat.mul_le_mul_left _ ha
      _ = n * n * Y := by ring
  have hsquare : (n + R) * (n + R) ≤ 2 ^ 16 * (t * t) := by
    calc (n + R) * (n + R) ≤ 256 * t * (256 * t) := Nat.mul_le_mul ht.1 ht.1
      _ = 2 ^ 16 * (t * t) := by ring
  have hlt : n * a < t * t := by nlinarith
  refine ⟨hlt, ?_⟩
  -- The quotient `L` of the Johnson bound has `L * (n + 2 * R) ≤ 2 ^ 16 * n`.
  obtain ⟨L, hLdef⟩ : ∃ L, L = n * (t - a) / (t * t - n * a) := ⟨_, rfl⟩
  rw [← hLdef]
  have hL : L * (t * t - n * a) ≤ n * n := by
    calc L * (t * t - n * a) ≤ n * (t - a) := hLdef ▸ Nat.div_mul_le_self _ _
      _ ≤ n * n := Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans ht.2)
  have hgap : n * n + 2 * n * R ≤ 2 ^ 16 * (t * t - n * a) := by
    rw [Nat.mul_sub]
    have : n * n + 2 * n * R + R * R = (n + R) * (n + R) := by ring
    omega
  have hLn : L * (n + 2 * R) ≤ 2 ^ 16 * n := by
    refine Nat.le_of_mul_le_mul_left ?_ hn
    calc n * (L * (n + 2 * R)) = L * (n * n + 2 * n * R) := by ring
      _ ≤ L * (2 ^ 16 * (t * t - n * a)) := Nat.mul_le_mul_left _ hgap
      _ = 2 ^ 16 * (L * (t * t - n * a)) := by ring
      _ ≤ 2 ^ 16 * (n * n) := Nat.mul_le_mul_left _ hL
      _ = n * (2 ^ 16 * n) := by ring
  have h4Y : 1 ≤ 4 * Y := by omega
  zify [h4Y] at hl hLn hR hQ
  exact_mod_cast default_list_arith (by exact_mod_cast hn) (by positivity) hR
    (by exact_mod_cast hYpos) (by positivity) hQ (by positivity) hl hLn

/-- **The list bound of `defaultJohnson`.** A code with as many positions as `code`, any two
words of which agree at no more than `dimension code - 1` positions, is list decodable at the
positions less those that the default threshold leaves outside, with the default list bound,
for a rate from `2 ^ -1` to `2 ^ -16`. -/
theorem listDecodable_default {C : Set (ι → α)} {code : Code}
    (hι : Fintype.card ι = code.positions) (hC : Overlap C (dimension code - 1))
    (hrate : 1 ≤ code.logInvRate) (hrate' : code.logInvRate ≤ 16) :
    ListDecodable C
      (code.positions - (defaultJohnson code.positions code.logInvRate).outside)
      (defaultJohnson code.positions code.logInvRate).list := by
  have ha : 2 ^ code.logInvRate * (dimension code - 1) ≤ code.positions := by
    calc 2 ^ code.logInvRate * (dimension code - 1)
        ≤ 2 ^ code.logInvRate * dimension code := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ code.positions := by
        rw [dimension, Nat.shiftRight_eq_div_pow]
        exact Nat.mul_div_le _ _
  obtain ⟨hlt, hle⟩ := default_bound (positions_pos code) hrate hrate' ha
  have h := hC.listDecodable
    (t := code.positions - (defaultJohnson code.positions code.logInvRate).outside)
    (by rw [hι]; exact hlt)
  rw [hι] at h
  exact h.mono subset_rfl le_rfl hle

/-! ## The threshold of a level -/

/-- **The threshold of a level** (`threshold` in `Policy::security`): `johnson`'s at the explicit
slack if the key gives one, and the default one otherwise. -/
def threshold (code : Code) (slackLog : Option ℕ) : Threshold :=
  (slackLog.map (johnson code)).getD (defaultJohnson code.positions code.logInvRate)

/-- **The work of a fold challenge covers its count**: with `b` positions outside the threshold
and the list bound `L`, `b + 1 + 2 * L` is at most `2 ^ foldWork`. -/
theorem outside_add_list_le_two_pow_foldWork (code : Code) (slackLog : Option ℕ)
    (queryWork : ℕ) :
    (threshold code slackLog).outside + 1 + 2 * (threshold code slackLog).list
      ≤ 2 ^ (security code slackLog queryWork).foldWork :=
  le_two_pow_arity _

/-- **The work of a batching challenge covers the list bound**: it is at most
`2 ^ batchWork`. -/
theorem list_le_two_pow_batchWork (code : Code) (slackLog : Option ℕ) (queryWork : ℕ) :
    (threshold code slackLog).list ≤ 2 ^ (security code slackLog queryWork).batchWork :=
  le_two_pow_arity _

/-- **The ranges that the thresholds need.** The rate of the code is `2 ^ -logInvRate` with
`logInvRate` from 2 to 16, an explicit slack is a half at most, and the codeword has
`2 ^ 128` positions at most, so that its positions have distinct points of the field. Outside
the first three the numbers are not the Johnson bound's: the agreement count of `johnson` can
exceed the positions, and the default threshold is derived for these rates. Key generation
takes rates from `2 ^ -4` to `2 ^ -8`, slacks from `2 ^ -8` to `2 ^ -14`, and `2 ^ 21`
positions at most (`inRange_of_new?`). -/
structure InRange (code : Code) (slackLog : Option ℕ) : Prop where
  /-- The rate is a quarter at most. -/
  two_le_rate : 2 ≤ code.logInvRate
  /-- The rate is `2 ^ -16` at least. -/
  rate_le : code.logInvRate ≤ 16
  /-- An explicit slack is a half at most. -/
  one_le_slack : ∀ log ∈ slackLog, 1 ≤ log
  /-- The positions are no more than the elements of the field. -/
  positions_le : code.positions ≤ 2 ^ 128

/-- **A code with the overlap of a level's code is list decodable at the level's threshold.**
With as many positions as `code`, and any two words agreeing at no more than
`dimension code - 1` positions: for every word, at most `(threshold code slackLog).list` words
of the code agree with it at `positions - (threshold code slackLog).outside` positions or
more. -/
theorem listDecodable_threshold {C : Set (ι → α)} {code : Code} {slackLog : Option ℕ}
    (hι : Fintype.card ι = code.positions) (hC : Overlap C (dimension code - 1))
    (hrange : InRange code slackLog) :
    ListDecodable C (code.positions - (threshold code slackLog).outside)
      (threshold code slackLog).list := by
  cases slackLog with
  | none =>
    exact listDecodable_default hι hC (le_trans (by decide) hrange.two_le_rate) hrange.rate_le
  | some log =>
    exact listDecodable_johnson hι hC
      (agreementAt_le_positions hrange.two_le_rate (hrange.one_le_slack log rfl))

/-! ## The code of a level -/

/-- Two integers below `2 ^ 128` that give the same element of the field are the same. -/
theorem eq_of_fieldOfNat_eq {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128)
    (h : fieldOfNat a = fieldOfNat b) : a = b := by
  have hbits : BitVec.ofNat 128 a = BitVec.ofNat 128 b := congrArg ConcreteBF128Ghash.toBitVec h
  have hnat := congrArg BitVec.toNat hbits
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat

/-- **The points of the positions are distinct**, for a codeword of `2 ^ 128` positions at
most: the point of the position `i` is `fieldOfNat i`. -/
theorem fieldOfNat_injective {n : ℕ} (hn : n ≤ 2 ^ 128) :
    Function.Injective fun position : Fin n => fieldOfNat position := by
  intro i j h
  exact Fin.ext (eq_of_fieldOfNat_eq (i.isLt.trans_le hn) (j.isLt.trans_le hn) h)

/-- **The code of a lane of a level**: the Reed–Solomon code of the level's dimension, at the
point `fieldOfNat i` for the position `i`. The code of the level is `interleaved` of it: a
codeword holds a symbol of each lane at each position. -/
def laneCode (code : Code) : Set (Fin code.positions → F128) :=
  reedSolomon (fun position : Fin code.positions => fieldOfNat position) (dimension code)

/-- **The code of a level is list decodable at its threshold, with its list bound**, over any
lanes `Λ`. For every word, the codewords that differ from it at no more than
`(threshold code slackLog).outside` positions, which is to agree with it at the other positions
or more, number at most `(threshold code slackLog).list`. A position counts as agreeing if
every lane agrees there. -/
theorem listDecodable_level {code : Code} {slackLog : Option ℕ} (hrange : InRange code slackLog)
    (Λ : Type*) [DecidableEq (Λ → F128)] :
    ListDecodable (interleaved (laneCode code) Λ)
      (code.positions - (threshold code slackLog).outside) (threshold code slackLog).list :=
  listDecodable_threshold (Fintype.card_fin _)
    (overlap_reedSolomon (fieldOfNat_injective hrange.positions_le) _).interleaved hrange

/-! ## The levels of a policy -/

/-- The code of the first level of a policy, over the committed message. -/
def firstCode (p : Policy) : Code := p.first.code p.packedLog

/-- The code of the second level of a policy, over the message that the first level folds
to. -/
def secondCode (p : Policy) : Code := p.second.code p.secondLog

/-- The explicit slack of the first level, if the key gives one. -/
def firstSlack (p : Policy) : Option ℕ := p.slackLogs.map (·.first)

/-- The explicit slack of the second level, if the key gives one. -/
def secondSlack (p : Policy) : Option ℕ := p.slackLogs.map (·.second)

/-- **The two levels of a policy that key generation builds are within the ranges.** -/
theorem inRange_of_new? {logWords firstRate secondRate queryWork secondFoldLog dataWords : ℕ}
    {slackLogs : Option Slacks} {p : Policy}
    (h : Policy.new? logWords firstRate secondRate queryWork secondFoldLog dataWords slackLogs
      = some p) :
    InRange (firstCode p) (firstSlack p) ∧ InRange (secondCode p) (secondSlack p) := by
  unfold Policy.new? at h
  dsimp only at h
  split at h
  · next hcheck =>
    rw [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpacked, hpacked'⟩, hfirst, hfirst'⟩, hsecond, hsecond'⟩, hfold, hfold'⟩,
      -⟩, hslack⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hcheck
    have hslacks : ∀ logs, slackLogs = some logs → 1 ≤ logs.first ∧ 1 ≤ logs.second := by
      intro logs hlogs
      subst hlogs
      simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq]
        at hslack
      omega
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · show 2 ≤ firstRate
      omega
    · show firstRate ≤ 16
      omega
    · intro log hlog
      simp only [firstSlack, Option.mem_def, Option.map_eq_some_iff] at hlog
      obtain ⟨logs, hlogs, rfl⟩ := hlog
      exact (hslacks logs hlogs).1
    · show 2 ^ (max logWords (arity (dataWords + 2048)) - 4 + firstRate) ≤ 2 ^ 128
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · show 2 ≤ secondRate
      omega
    · show secondRate ≤ 16
      omega
    · intro log hlog
      simp only [secondSlack, Option.mem_def, Option.map_eq_some_iff] at hlog
      obtain ⟨logs, hlogs, rfl⟩ := hlog
      exact (hslacks logs hlogs).2
    · show 2 ^ (max logWords (arity (dataWords + 2048)) - 4 - secondFoldLog + secondRate)
        ≤ 2 ^ 128
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact absurd h (by simp)

/-- **The two levels of a key's policy are within the ranges**: a policy that is read from a
frame is one that key generation builds. -/
theorem inRange_of_ofFrame? {logWords dataWords : ℕ} {frame : Vector UInt8 6} {p : Policy}
    (h : Policy.ofFrame? logWords dataWords frame = some p) :
    InRange (firstCode p) (firstSlack p) ∧ InRange (secondCode p) (secondSlack p) := by
  unfold Policy.ofFrame? at h
  dsimp only at h
  rw [Option.filter_eq_some_iff] at h
  exact inRange_of_new? h.1

/-- **The first level of a key's policy is list decodable at its threshold, with its list
bound**, over any lanes: the 16 of the committed codeword, and the fewer of its folds. The
threshold is the one whose numbers `Policy.firstSecurity` takes. -/
theorem listDecodable_first {logWords dataWords : ℕ} {frame : Vector UInt8 6} {p : Policy}
    (h : Policy.ofFrame? logWords dataWords frame = some p) (Λ : Type*)
    [DecidableEq (Λ → F128)] :
    ListDecodable (interleaved (laneCode (firstCode p)) Λ)
      ((firstCode p).positions - (threshold (firstCode p) (firstSlack p)).outside)
      (threshold (firstCode p) (firstSlack p)).list :=
  listDecodable_level (inRange_of_ofFrame? h).1 Λ

/-- **The second level of a key's policy is list decodable at its threshold, with its list
bound**, over any lanes. The threshold is the one whose numbers `Policy.secondSecurity`
takes. -/
theorem listDecodable_second {logWords dataWords : ℕ} {frame : Vector UInt8 6} {p : Policy}
    (h : Policy.ofFrame? logWords dataWords frame = some p) (Λ : Type*)
    [DecidableEq (Λ → F128)] :
    ListDecodable (interleaved (laneCode (secondCode p)) Λ)
      ((secondCode p).positions - (threshold (secondCode p) (secondSlack p)).outside)
      (threshold (secondCode p) (secondSlack p)).list :=
  listDecodable_level (inRange_of_ofFrame? h).2 Λ

/-! ## The Recovery key

The numbers of the two levels of the Recovery key, whose frame is at the end of
`PQZcash/Hinoki/Beep/Policy.lean`. The kernel checks them. -/

/-- The frame of the Recovery key spells a first level over a message of `2 ^ 15` words in rows
of 16 lanes at the rate `2 ^ -6` with the slack `2 ^ -14`, and a second level over a message of
`2 ^ 11` words in rows of 8 lanes at the rate `2 ^ -8` with the slack `2 ^ -10`. -/
example :
    (Policy.ofFrame? 15 30231 #v[0xcf, 18, 4, 0x76, 3, 0x38]).map (fun p =>
      (firstCode p, firstSlack p, secondCode p, secondSlack p))
      = some ({ messageLog := 15, lanesLog := 4, logInvRate := 6 }, some 14,
        { messageLog := 11, lanesLog := 3, logInvRate := 8 }, some 10) := by
  decide +kernel

/-- The first level: `2 ^ 17` positions and lanes of `2 ^ 11` words. The agreement count is
`√(2 ^ 28) + 2 ^ 17 / 2 ^ 14`, which is 16,392. The other 114,680 positions are outside, and
the list bound is 4,780. -/
example :
    let code : Code := { messageLog := 15, lanesLog := 4, logInvRate := 6 }
    (code.positions, dimension code, agreementAt code 14, threshold code (some 14))
      = (2 ^ 17, 2 ^ 11, 2 ^ 14 + 8, { outside := 114680, list := 4780 }) := by
  decide +kernel

/-- The second level: `2 ^ 16` positions and lanes of `2 ^ 8` words. The agreement count is
`√(2 ^ 24) + 2 ^ 16 / 2 ^ 10`, which is 4,160. The other 61,376 positions are outside, and the
list bound is 430. -/
example :
    let code : Code := { messageLog := 11, lanesLog := 3, logInvRate := 8 }
    (code.positions, dimension code, agreementAt code 10, threshold code (some 10))
      = (2 ^ 16, 2 ^ 8, 2 ^ 12 + 64, { outside := 61376, list := 430 }) := by
  decide +kernel

/-- The quotients of the Johnson bound that the two list bounds round down:
`2 ^ 17 * (16392 - 2047) / (16392 ^ 2 - 2 ^ 17 * 2047)` is between 4,780 and 4,781, and
`2 ^ 16 * (4160 - 255) / (4160 ^ 2 - 2 ^ 16 * 255)` is between 430 and 431. -/
example :
    4780 * (16392 ^ 2 - 2 ^ 17 * 2047) ≤ 2 ^ 17 * (16392 - 2047)
      ∧ 2 ^ 17 * (16392 - 2047) < 4781 * (16392 ^ 2 - 2 ^ 17 * 2047)
      ∧ 430 * (4160 ^ 2 - 2 ^ 16 * 255) ≤ 2 ^ 16 * (4160 - 255)
      ∧ 2 ^ 16 * (4160 - 255) < 431 * (4160 ^ 2 - 2 ^ 16 * 255) := by
  decide +kernel

/-- **The first level of the Recovery key**: for every word, at most 4,780 codewords differ from
it at 114,680 of the `2 ^ 17` positions or fewer, over any lanes. -/
example (Λ : Type) [DecidableEq (Λ → F128)] :
    ListDecodable
      (interleaved (laneCode { messageLog := 15, lanesLog := 4, logInvRate := 6 }) Λ)
      (2 ^ 17 - 114680) 4780 := by
  have h := listDecodable_level (code := { messageLog := 15, lanesLog := 4, logInvRate := 6 })
    (slackLog := some 14)
    ⟨by decide, by decide, fun log hlog => by cases hlog; decide, by decide +kernel⟩ Λ
  have hthreshold : threshold { messageLog := 15, lanesLog := 4, logInvRate := 6 } (some 14)
      = { outside := 114680, list := 4780 } := by decide +kernel
  rw [hthreshold] at h
  exact h

/-- **The second level of the Recovery key**: for every word, at most 430 codewords differ from
it at 61,376 of the `2 ^ 16` positions or fewer, over any lanes. -/
example (Λ : Type) [DecidableEq (Λ → F128)] :
    ListDecodable
      (interleaved (laneCode { messageLog := 11, lanesLog := 3, logInvRate := 8 }) Λ)
      (2 ^ 16 - 61376) 430 := by
  have h := listDecodable_level (code := { messageLog := 11, lanesLog := 3, logInvRate := 8 })
    (slackLog := some 10)
    ⟨by decide, by decide, fun log hlog => by cases hlog; decide, by decide +kernel⟩ Λ
  have hthreshold : threshold { messageLog := 11, lanesLog := 3, logInvRate := 8 } (some 10)
      = { outside := 61376, list := 430 } := by decide +kernel
  rw [hthreshold] at h
  exact h

end PQZcash.Hinoki.Beep.Johnson
