module

public import PQZcash.Hinoki.ZK.RecoverySites

@[expose] public section

/-!
# The bits of the 18 searches of the opening of Recovery

The schedule `recoveryWorkChains` (`RecoverySites.lean`) takes the number of bits of search
`i` of the opening as a parameter `bb i`. In the Rust these numbers are computed by the policy
of the opening. This file transcribes the formulas of the policy, evaluates them at the policy
of Recovery, and names the result `recoveryBits`.

## What was read from the Rust

Paths are under `zakura-core/common/crates`, at `aebabca8`.

* The profile of Recovery is the ladder `6-8~14-10` with `recursive_k = 3` and
  `query_grinding = 18` (`orchard/src/circuit/halo2/recovery/proof/mod.rs:36-42`; the same in
  `hinoki/src/proof/tests/known_answers.rs:17-23`). Key generation passes these to
  `Policy::new` (`hinoki/src/proof/keygen.rs:123-130`): rates `2 ^ -6` and `2 ^ -8`, slacks
  `2 ^ -14` and `2 ^ -10`, 16 and 8 lanes, and 18 bits for the search before the positions.
  The packed length `2 ^ 15` is that of `Geometry.recovery` (`Disclosures.lean`).
* `Policy::security` (`hinoki/src/pcs/beep/mod.rs:284-322`) sets
  `fold_work = ceil_log2(bad_positions + 1 + 2 * list)` (`:318`) and
  `batch_work = ceil_log2(list)` (`:319`), where `bad_positions` and `list` are the two values
  of `johnson` (`:387-400`) when the policy has slacks (`:287-291`).
* `prove_or_verify` passes these to its 18 searches in this order: the batch work of level 0
  (`:772`); for each of the 4 folds of level 0 its fold work (`:832`) and its batch work
  (`:851`); the query work (`:908`); the batch work of level 1 (`:953`); for each of the 3
  folds of level 1 its fold work and its batch work; and the query work. This is the order of
  the indices of `Site.beep` in `openSites₁`, `openSites₂`, `openSites₃`.

## Results

* `policyBits_recovery`: the formulas give
  `[13, 17, 13, 17, 13, 17, 13, 17, 13, 18, 9, 16, 9, 16, 9, 16, 9, 18]`. The Rust's own test
  pins the same fold and batch works, `(17, 16)` and `(13, 9)`, for this policy
  (`hinoki/src/pcs/beep/mod.rs:1152-1153`).
* `recoveryBits`: the function of the index with these values, and `recoveryBits_le`: at most
  18 bits.
* `policyBits_recovery16`, `policyBits_recovery17`, `policyBits_keySwitch`: the same formulas at
  the policies of the keys of `2 ^ 16` words, of `2 ^ 17` words and of the key switch give the
  lists `recovery16BitsList`, `recovery17BitsList` and `keySwitchBitsList`. These are the
  widths of one honest proof of the Rust at `8fd5d966` at each key
  (`notes/rust-drift.md`, section 2).

## What is not shown

That the formulas below are those of the Rust is by reading, not a proof. They were
transcribed at `aebabca8`, and review 8 read the Rust source at `8fd5d966` and found the same
formulas (`notes/review8.md`). The line numbers in this file are those of `aebabca8`.

The policies of the keys of `2 ^ 16` words, of `2 ^ 17` words and of the key switch (packed
lengths 16, 17 and 13; the ladders `6-8~14-10` and, for the key switch, `4-7~12-11` with 13
bits before the positions) are those of `notes/rust-drift.md` at `8fd5d966`. The number of
opened rows of a level is not computed here: `Geometry.recovery` has 37 and 28 by the Rust's
test.
-/

namespace PQZcash.Hinoki.ZK

namespace Recovery

/-! ## The formulas of the policy -/

/-- `ceil_log2` of the Rust (`pcs/beep/mod.rs:66-68`): the number of bits of `x - 1`. -/
def ceilLog2 (x : ℕ) : ℕ := if x ≤ 1 then 0 else Nat.log2 (x - 1) + 1

/-- `johnson` of the Rust (`pcs/beep/mod.rs:387-400`) for a code with `2 ^ posLog` rows, rate
`2 ^ -rateLog` and slack `2 ^ -slackLog`: the number of rows outside the agreement threshold,
and the bound on the list. -/
def johnson (posLog rateLog slackLog : ℕ) : ℕ × ℕ :=
  let positions := 2 ^ posLog
  let dimension := positions / 2 ^ rateLog
  let square := positions * dimension
  let root := Nat.sqrt square
  let agreement := root + (if root * root = square then 0 else 1) +
    (positions + 2 ^ slackLog - 1) / 2 ^ slackLog
  let overlap := dimension - 1
  (positions - agreement,
    positions * (agreement - overlap) / (agreement * agreement - positions * overlap))

/-- `fold_work` of a level (`pcs/beep/mod.rs:318`). -/
def foldWork (posLog rateLog slackLog : ℕ) : ℕ :=
  ceilLog2 ((johnson posLog rateLog slackLog).1 + 1 + 2 * (johnson posLog rateLog slackLog).2)

/-- `batch_work` of a level (`pcs/beep/mod.rs:319`). -/
def batchWork (posLog rateLog slackLog : ℕ) : ℕ :=
  ceilLog2 (johnson posLog rateLog slackLog).2

/-- The bits of the searches of an opening, in the order of `prove_or_verify`, for a policy
with slacks: packed length `2 ^ packedLog`, `2 ^ l₀` and `2 ^ l₁` lanes, rates `2 ^ -r₀` and
`2 ^ -r₁`, slacks `2 ^ -s₀` and `2 ^ -s₁`, and `qw` bits before the positions. The code of
level 0 has `2 ^ (packedLog - l₀ + r₀)` rows and that of level 1
`2 ^ (packedLog - l₀ - l₁ + r₁)` (`pcs/commitment.rs:21-23`). -/
def policyBits (packedLog l₀ r₀ s₀ l₁ r₁ s₁ qw : ℕ) : List ℕ :=
  let p₀ := packedLog - l₀ + r₀
  let p₁ := packedLog - l₀ - l₁ + r₁
  batchWork p₀ r₀ s₀ :: (List.replicate l₀ [foldWork p₀ r₀ s₀, batchWork p₀ r₀ s₀]).flatten ++
    qw :: batchWork p₁ r₁ s₁ ::
      (List.replicate l₁ [foldWork p₁ r₁ s₁, batchWork p₁ r₁ s₁]).flatten ++ [qw]

/-- `johnson` at the two levels of Recovery: 114680 rows outside the threshold and a list of
at most 4780 at level 0, and 61376 and 430 at level 1. The Rust's test has the two lists
(`pcs/beep/mod.rs:1151`). -/
theorem johnson_recovery :
    johnson 17 6 14 = (114680, 4780) ∧ johnson 16 8 10 = (61376, 430) := by
  decide +kernel

/-! ## The bits of Recovery -/

/-- The bits of the 18 searches of the opening of a Recovery proof, as a list. -/
def recoveryBitsList : List ℕ :=
  [13, 17, 13, 17, 13, 17, 13, 17, 13, 18, 9, 16, 9, 16, 9, 16, 9, 18]

/-- **The policy of Recovery gives the bits `recoveryBitsList`.** The formulas of
`Policy::security`, at `Policy::new(15, [6, 8], 18, 3, _, Some([14, 10]))`, give 13 bits for
the batch work and 17 for the fold work of level 0, 9 and 16 at level 1, and the query work is
18. -/
theorem policyBits_recovery : policyBits 15 4 6 14 3 8 10 18 = recoveryBitsList := by
  decide +kernel

/-- The number of bits of search `i` of the opening of a Recovery proof, and `0` from index 18
on. This is the parameter `bb` of `recoveryWorkChains` for the policy of Recovery. -/
def recoveryBits (i : ℕ) : ℕ := recoveryBitsList.getD i 0

/-- A search of the opening of Recovery has at most 18 bits. -/
theorem recoveryBits_le (i : ℕ) : recoveryBits i ≤ 18 := by
  rcases Nat.lt_or_ge i 18 with h | h
  · interval_cases i <;> decide
  · rw [recoveryBits, recoveryBitsList, List.getD_eq_default _ _ (by simpa using h)]
    exact Nat.zero_le _

/-! ## The bits at the other key openings -/

/-- A function of the index from a list of at most `B`: it is at most `B` at every index. -/
theorem getD_le_of_forall {l : List ℕ} {B : ℕ} (h : ∀ b ∈ l, b ≤ B) (i : ℕ) :
    l.getD i 0 ≤ B := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]
    exact Nat.zero_le _

/-- The bits of the 18 searches of the opening at `2 ^ 16` words, as a list: the values of
the formulas of the policy (`policyBits_recovery16`), and the widths of one honest proof of
the Rust at `8fd5d966` at each of the three keys of that size
(`notes/rust-drift.md`, section 2). -/
def recovery16BitsList : List ℕ :=
  [13, 18, 13, 18, 13, 18, 13, 18, 13, 18, 9, 17, 9, 17, 9, 17, 9, 18]

/-- **The policy of the keys of `2 ^ 16` words gives the bits `recovery16BitsList`.** The
formulas of `Policy::security` at the packed length `2 ^ 16` and the ladder `6-8~14-10` with
18 bits before the positions: trees of `2 ^ 18` and `2 ^ 17` rows, 13 bits for the batch work
and 18 for the fold work of level 0, 9 and 17 at level 1. -/
theorem policyBits_recovery16 : policyBits 16 4 6 14 3 8 10 18 = recovery16BitsList := by
  decide +kernel

/-- The number of bits of search `i` of the opening at `2 ^ 16` words, and `0` from index 18
on. -/
def recovery16Bits (i : ℕ) : ℕ := recovery16BitsList.getD i 0

/-- A search of the opening at `2 ^ 16` words has at most 18 bits. -/
theorem recovery16Bits_le (i : ℕ) : recovery16Bits i ≤ 18 :=
  getD_le_of_forall (by decide) i

/-- The bits of the 18 searches of the opening at `2 ^ 17` words, as a list: the values of
the formulas of the policy (`policyBits_recovery17`), and the widths of one honest proof of
the Rust at `8fd5d966` at the key of that size (`notes/rust-drift.md`, section 2). -/
def recovery17BitsList : List ℕ :=
  [13, 19, 13, 19, 13, 19, 13, 19, 13, 18, 9, 18, 9, 18, 9, 18, 9, 18]

/-- **The policy of the key of `2 ^ 17` words gives the bits `recovery17BitsList`.** The
formulas of `Policy::security` at the packed length `2 ^ 17` and the ladder `6-8~14-10` with
18 bits before the positions: trees of `2 ^ 19` and `2 ^ 18` rows, 13 bits for the batch work
and 19 for the fold work of level 0, 9 and 18 at level 1. -/
theorem policyBits_recovery17 : policyBits 17 4 6 14 3 8 10 18 = recovery17BitsList := by
  decide +kernel

/-- The number of bits of search `i` of the opening at `2 ^ 17` words, and `0` from index 18
on. -/
def recovery17Bits (i : ℕ) : ℕ := recovery17BitsList.getD i 0

/-- A search of the opening at `2 ^ 17` words has at most 19 bits. -/
theorem recovery17Bits_le (i : ℕ) : recovery17Bits i ≤ 19 :=
  getD_le_of_forall (by decide) i

/-- The bits of the 18 searches of the opening of the key switch, as a list: the values of
the formulas of the policy (`policyBits_keySwitch`), and the widths of one honest proof of
the Rust at `8fd5d966` (`notes/rust-drift.md`, section 2). -/
def keySwitchBitsList : List ℕ :=
  [10, 13, 10, 13, 10, 13, 10, 13, 10, 13, 9, 13, 9, 13, 9, 13, 9, 13]

/-- **The policy of the key switch gives the bits `keySwitchBitsList`.** The formulas of
`Policy::security` at the packed length `2 ^ 13` and the ladder `4-7~12-11` with 13 bits
before the positions: two trees of `2 ^ 13` rows, 10 bits for the batch work and 13 for the
fold work of level 0, 9 and 13 at level 1. -/
theorem policyBits_keySwitch : policyBits 13 4 4 12 3 7 11 13 = keySwitchBitsList := by
  decide +kernel

/-- The number of bits of search `i` of the opening of the key switch, and `0` from index 18
on. -/
def keySwitchBits (i : ℕ) : ℕ := keySwitchBitsList.getD i 0

/-- A search of the opening of the key switch has at most 13 bits. -/
theorem keySwitchBits_le (i : ℕ) : keySwitchBits i ≤ 13 :=
  getD_le_of_forall (by decide) i

end Recovery

end PQZcash.Hinoki.ZK
