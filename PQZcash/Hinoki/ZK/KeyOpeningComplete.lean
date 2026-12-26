module

public import PQZcash.Hinoki.ZK.PruneStructAny
public import PQZcash.Hinoki.ZK.KeyOpeningRoom

@[expose] public section

/-!
# Completeness of the pruned check for one header, for the opening of any key

`PruneComplete.lean` and `PruneStruct.lean` bound how often the public check
`Prune.goodCheckPruned` rejects an honest attempt, at the Recovery geometry of `2 ^ 15` words.
The lemmas under those bounds take any geometry and placement. This file composes them once,
under the conditions `GoodProb.CheckRoom` of `KeyOpeningRoom.lean`, and evaluates the result at
`2 ^ 16` and `2 ^ 17` words.

This is statement 2 of three that are kept apart: completeness of the retry policy. It says
nothing about hiding (`KeyOpeningHiding.lean`) and nothing about the hashed prover.

**The check here is the pruned check without the zero-coin rule.** Every event of this file is
`{raw | goodCheckPruned … = false}`. The designed prover also rejects an attempt in which a
fold challenge or a batching scalar is zero (`CompactS.zeroBad`); that adds
`h0ExtraCount G / 2 ^ 128` (`Prune.goodCheckPruned_h0_fail_pins_prob_le`, `GoodProbRom.lean`):
`87 / 2 ^ 128` at `2 ^ 16` words and `89 / 2 ^ 128` at `2 ^ 17`. The bounds for the check of
the designed prover at these sizes, with that term, are in `KeyOpeningRomComplete.lean`.

## For every geometry and placement with `CheckRoom`

For binding points `z` outside `HeaderBad`, under `coinLawPins`:

* `checkRoom_goodCheckPruned_fail_pins_struct_prob_le`: the check fails with probability at
  most `Pr[Struct] + (scalarCount + h2Count · words + 4 + goodCount) / 2 ^ 128`, for every set
  `Struct` of positions that contains `coinFreeBadPruned`.
* `checkRoom_coinFreeBadPruned_prob_le`: `coinFreeBadPruned` has probability at most
  `queries₀ · queries₁ / (N₁ + 1 - queries₁)`. No hypothesis on the positions.
* `checkRoom_coinFreeBadPruned_tier2_prob_le`: the smaller bound of `PruneStruct.lean`, with
  `28` pairs in a block of eight positions.
* `checkRoom_exists_pruned_iff`, `checkRoom_structLow_exists_pruned`: `Prune.prune` drops a
  single exactly on the patterns `lowPairs`, which contain `structLow`.

## At a size

| | `2 ^ 15` | `2 ^ 16` | `2 ^ 17` |
| --- | --- | --- | --- |
| trees | `2 ^ 17`, `2 ^ 16` | `2 ^ 18`, `2 ^ 17` | `2 ^ 19`, `2 ^ 18` |
| scalar term over `2 ^ 128` | `74` | `75` | `75` |
| term of level 0 over `2 ^ 128` | `57 · 2 ^ 15` | `59 · 2 ^ 16` | `60 · 2 ^ 17` |
| term of level 1 over `2 ^ 128` | `155822` | `311473` | `671923` |
| `coinFreeBadPruned`, first bound | `1036 / 65509` | `1064 / 131045` | `1064 / 262117` |
| `coinFreeBadPruned`, second bound | `687 / 10 ^ 6` | `186 / 10 ^ 6` | `47 / 10 ^ 6` |

The column of `2 ^ 15` is in `PruneComplete.lean` and `PruneStruct.lean`. The theorems here
are `recovery16_…` and `recovery17_…` with the names of the `recovery_…` theorems of `2 ^ 15`.
The two `example`s at the end prove the statements of
`recovery_goodCheckPruned_fail_pins_struct_prob_le` and `recovery_coinFreeBadPruned_prob_le`
word for word from the general theorems.

## What is not covered

These are proved upper bounds, not the rate of the check: the dominant term is a bound on the
positions at which the part of level 1 without a coin fails, and no smaller bound is proved at
any size. `CoinFreeIndepPruned` is a hypothesis per size, not proved at any, and not used here.
The key switch has no bound here: `CheckRoom` is false there (`keySwitch_not_checkRoom`);
`KeyOpeningSwitch.lean` bounds every term of its check but the positions, and
`KeyOpeningSwitchDegree.lean` bounds the positions by another count. The
region of `2 ^ 17` words is not a decision of the designers; these bounds do not read it.
-/

namespace PQZcash.Hinoki.ZK.Prune

open PQZcash.Oracle PQZcash.Fields LinearMap Module Level Disclosures LayoutS Novel NovelCoins
  NovelRows GoodProb GoodCheck CoinFreeBound

open scoped ENNReal

attribute [local instance] zmodModule128

/-! ## Any geometry and placement -/

section Any

variable {G : Geometry} {S : Placement G} {N₀ N₁ d : ℕ}

/-- **The pruned test of level 1 fails with probability at most `(4 + goodCount …) / 2 ^ 128`
over the field coins, given its part without a coin** (`hcf`, for the pruned singles), for the
basis `beta128` and every geometry and placement with `CheckRoom`. `k` is the last round of
level 0. This is completeness. -/
theorem checkRoom_level₁CheckPruned_fail_prob_le (R : CheckRoom G S N₀ N₁ d)
    (k : Fin G.lanes₀) (hk : (k : ℕ) + 1 = G.lanes₀) (ℓ' : Dual F128 (Words F128 G))
    (z : Fin G.pins → F128) (p₀ : Fin G.queries₀ → F128) (p₁ : Fin G.queries₁ → F128)
    (hcf : CoinFree (lowFinal S) (rows₁ beta128 G p₁)
      (prune (rows₁ beta128 G p₁) (fixedSingles beta128 G p₀))) :
    (uniform (FieldIdx G → F128)).toOuterMeasure
        {f | level₁CheckPruned S (novelCoins beta128 (rawOf (withPins z f) p₀ p₁)) ℓ' =
          false} ≤
      ((4 + goodCount (2 ^ (G.lanes₁ + 1) * G.finalWords) (2 ^ G.lanes₁) G.queries₀ G.deep₁
        (G.switchPins + G.deep₀ k) : ℕ) : ℝ≥0∞) / 2 ^ 128 := by
  have h3 := R.lanes₀
  have hk₂ : ((⟨G.lanes₀ - 2, by omega⟩ : Fin G.lanes₀) : ℕ) + 2 = G.lanes₀ := by
    change G.lanes₀ - 2 + 2 = G.lanes₀
    omega
  have hdeep := R.deep_fold _ hk₂
  have h := level₁CheckPruned_fail_prob_le beta128 linearIndependent_beta128
    (by rw [R.lanes₁]; norm_num) R.words₁ S ℓ' z p₀ p₁ ⟨G.lanes₀ - 2, by omega⟩ k hk₂ hk
    (by change G.lanes₀ - 2 ≠ 0; omega) (fun i => ⟨i, by omega⟩)
    (fun i j hij => Fin.ext (Fin.mk.inj hij)) hcf (R.room₁ k hk)
  rwa [mul_inv_card_F128] at h

/-- **Completeness of the pruned check for one header, for every geometry and placement with
`CheckRoom`.** For binding points `z` outside `HeaderBad` and a set `Struct` of positions that
contains `coinFreeBadPruned`, under `coinLawPins` the pruned check fails with probability at
most `Pr[Struct]` plus three coin terms over `2 ^ 128`: `scalarCount G`,
`h2Count G.deep₀ 0` times the number of physical words, and the count of level 1.

Named assumptions: `R`, the conditions on sizes. `hk`, `k` is the last round of level 0.
`hi`, the two binding points of `HeaderBad` are different ones. `hz`. `hcf`. -/
theorem checkRoom_goodCheckPruned_fail_pins_struct_prob_le (R : CheckRoom G S N₀ N₁ d)
    (k : Fin G.lanes₀) (hk : (k : ℕ) + 1 = G.lanes₀) (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁)
    (ℓ' : Dual F128 (Words F128 G)) (z : Fin G.pins → F128)
    (hz : ¬ HeaderBad beta128 N₀ G.lanes₀ i₀ i₁ z)
    (Struct : Set (PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁))
    (hcf : coinFreeBadPruned beta128 S N₀ N₁ ⊆ Struct) :
    (coinLawPins beta128 N₀ N₁ R.queries₀_le R.queries₁_le z).toOuterMeasure
        {raw | goodCheckPruned S (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw N₀ N₁ R.queries₀_le R.queries₁_le).toOuterMeasure Struct +
        ((scalarCount G : ℝ≥0∞) / 2 ^ 128 +
          (((h2Count G.deep₀ 0 * (2 ^ G.lanes₀ * (2 ^ G.lanes₁ * G.finalWords)) : ℕ) : ℝ≥0∞) /
              2 ^ 128 +
            ((4 + goodCount (2 ^ (G.lanes₁ + 1) * G.finalWords) (2 ^ G.lanes₁) G.queries₀
              G.deep₁ (G.switchPins + G.deep₀ k) : ℕ) : ℝ≥0∞) / 2 ^ 128)) := by
  have h3 := R.lanes₀
  have hinj := injective_of_not_headerBad hz
  have h := goodCheckPruned_fail_pins_prob_le beta128 N₀ N₁ R.queries₀_le R.queries₁_le S ℓ'
    (G.lanes₀ - 3) (by omega) i₀ i₁ ⟨0, R.deep_first _ rfl⟩ z (hinj.ne hi)
    (mul_ne_one_of_not_headerBad hz) Struct fun s hs =>
      rankCheckPruned_fail_posOf_pins_prob_le beta128 S linearIndependent_beta128 R.lanes₀_le
        R.words R.cube_first R.room₀ R.queries_pins R.size₀ ℓ' z hinj
        (pow_ne_bitsPoint_of_not_headerBad hz) s
        (checkRoom_level₁CheckPruned_fail_prob_le R k hk ℓ' z _ _
          (not_not.mp fun hbad => hs (hcf hbad)))
  rwa [mul_inv_card_F128, mul_inv_card_F128] at h

/-- **The part of `Level.Good` at level 1 without a coin fails for the pruned singles with
probability at most `queries₀ · queries₁ / (N₁ + 1 - queries₁)`** over the opened positions,
for every geometry and placement with `CheckRoom`. No hypothesis on the positions. Pruning does
not improve this bound. -/
theorem checkRoom_coinFreeBadPruned_prob_le (R : CheckRoom G S N₀ N₁ d) :
    (patternLaw N₀ N₁ R.queries₀_le R.queries₁_le).toOuterMeasure
        (coinFreeBadPruned beta128 S N₀ N₁) ≤
      ((G.queries₀ * G.queries₁ : ℕ) : ℝ≥0∞) / ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞) :=
  (prob_mono _ (coinFreeBadPruned_subset beta128 S _ _)).trans
    (coinFreeBad_prob_le beta128 S linearIndependent_beta128 (d := d)
      (by rw [R.lanes₁]; norm_num) R.low_le_pow R.low_le
      (by have := R.finalWords_pos; omega) R.low N₀ N₁ R.queries₀_le R.queries₁_le R.size₁
      (by have := R.queries₁; omega) R.queries_low)

/-- **The part of `Level.Good` at level 1 without a coin fails for the pruned singles with
probability at most the bound of `pairBad` plus the product of the probability of two positions
of level 0 in one block of eight and the bound of `checkRoom_coinFreeBadPruned_prob_le`**, for
every geometry and placement with `CheckRoom`. `hnb`: `nb` blocks of eight contain the
positions of level 0. A block has `28` pairs. No hypothesis on the positions. -/
theorem checkRoom_coinFreeBadPruned_tier2_prob_le (R : CheckRoom G S N₀ N₁ d) {nb : ℕ}
    (hnb : N₀ ≤ 2 ^ G.lanes₁ * nb) :
    (patternLaw N₀ N₁ R.queries₀_le R.queries₁_le).toOuterMeasure
        (coinFreeBadPruned beta128 S N₀ N₁) ≤
      (((G.queries₀.choose 2 * (G.queries₁ * (G.queries₁ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₁ + 1 - G.queries₁) * (N₁ + 2 - G.queries₁) : ℕ) : ℝ≥0∞) +
          (G.queries₀ : ℝ≥0∞) * (((1 * (G.queries₁ * (G.queries₁ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₁ + 1 - G.queries₁) * (N₁ + 2 - G.queries₁) : ℕ) : ℝ≥0∞))) +
        ((nb * 28 * (G.queries₀ * (G.queries₀ - 1)) : ℕ) : ℝ≥0∞) /
            (((N₀ + 1 - G.queries₀) * (N₀ + 2 - G.queries₀) : ℕ) : ℝ≥0∞) *
          (((G.queries₀ * G.queries₁ : ℕ) : ℝ≥0∞) / ((N₁ + 1 - G.queries₁ : ℕ) : ℝ≥0∞)) :=
  coinFreeBadPruned_tier2_prob_le beta128 S linearIndependent_beta128 (d := d)
    (by rw [R.lanes₁]; norm_num) (by rw [R.lanes₁]; norm_num) R.low_le_pow R.low_le
    (by have := R.finalWords_pos; omega) R.low N₀ N₁ R.queries₀_le R.queries₁_le R.size₀ R.size₁
    R.queries₀ R.queries₁ R.queries_low (nb := nb) (w := 28) hnb
    (by rw [R.lanes₁]; decide)
    (beta128_value_eq_row_full S R.lanes₁ (by have := R.low_pos; omega) R.low_le R.low)

/-- **`Prune.prune` drops the single of an opened position of level 0 exactly on the patterns
of `lowPairs`**, for every geometry and placement with `CheckRoom`. -/
theorem checkRoom_exists_pruned_iff (R : CheckRoom G S N₀ N₁ d)
    (s : PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁) :
    (∃ a, shiftPoint beta128 0 G.lanes₁ G.finalWords (posOf beta128 s.1 a) ∉
      prune (rows₁ beta128 G (posOf beta128 s.2))
        (fixedSingles beta128 G (posOf beta128 s.1))) ↔
      s ∈ lowPairs G N₀ N₁ :=
  beta128_exists_pruned_iff S R.lanes₁ (by have := R.low_pos; omega) R.low_le R.low R.size₀
    R.size₁ s

/-- **Every pattern of `structLow` has a single of level 0 that `Prune.prune` drops**, for
every geometry and placement with `CheckRoom`. So the family of patterns at which the check
without pruning fails is not a term of these bounds at any size. -/
theorem checkRoom_structLow_exists_pruned (R : CheckRoom G S N₀ N₁ d)
    (s : PosSet N₀ G.queries₀ × PosSet N₁ G.queries₁) (hs : s ∈ structLow G N₀ N₁) :
    ∃ a, shiftPoint beta128 0 G.lanes₁ G.finalWords (posOf beta128 s.1 a) ∉
      prune (rows₁ beta128 G (posOf beta128 s.2))
        (fixedSingles beta128 G (posOf beta128 s.1)) :=
  (checkRoom_exists_pruned_iff R s).mpr (structLow_subset_lowPairs _ _ _ hs)

end Any

/-! ## `2 ^ 16` words -/

section Recovery16

/-- **Completeness of the pruned check at `2 ^ 16` words for one header.** For binding points `z`
outside `HeaderBad` and a set `Struct` of positions that contains `coinFreeBadPruned`, under
`coinLawPins` the pruned check fails with probability at most
`Pr[Struct] + 75 / 2 ^ 128 + 59 · 2 ^ 16 / 2 ^ 128 + 311473 / 2 ^ 128`. The trees have
`2 ^ 18` and `2 ^ 17` positions. -/
theorem recovery16_goodCheckPruned_fail_pins_struct_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.recovery16)) (z : Fin Geometry.recovery16.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.recovery16.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 18) Geometry.recovery16.queries₀ ×
      PosSet (2 ^ 17) Geometry.recovery16.queries₁))
    (hcf : coinFreeBadPruned beta128 recovery16S (2 ^ 18) (2 ^ 17) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recovery16S (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 18) (2 ^ 17) (by decide) (by decide)).toOuterMeasure Struct +
        (75 / 2 ^ 128 + (59 * 2 ^ 16 / 2 ^ 128 + 311473 / 2 ^ 128)) := by
  have h := checkRoom_goodCheckPruned_fail_pins_struct_prob_le recovery16_checkRoom
    ⟨3, by decide⟩ rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ℓ' z hz Struct hcf
  have e₃ : h2Count Geometry.recovery16.deep₀ 0 *
      (2 ^ Geometry.recovery16.lanes₀ * (2 ^ Geometry.recovery16.lanes₁ *
        Geometry.recovery16.finalWords)) = 59 * 2 ^ 16 := by
    rw [recovery16_h2Count_zero]
    rfl
  rw [recovery16_scalarCount, e₃, recovery16_goodCount] at h
  refine h.trans_eq ?_
  norm_num

/-- **At `2 ^ 16` words the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `1064 / 131045`** (about `8.12 / 10 ^ 3`) over the
opened positions: `38 · 28` over `2 ^ 17 - 27`. No hypothesis on the positions. -/
theorem recovery16_coinFreeBadPruned_prob_le :
    (patternLaw (G := Geometry.recovery16) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure (coinFreeBadPruned beta128 recovery16S (2 ^ 18) (2 ^ 17)) ≤
      1064 / 131045 := by
  refine (checkRoom_coinFreeBadPruned_prob_le recovery16_checkRoom).trans_eq ?_
  have e1 : Geometry.recovery16.queries₀ * Geometry.recovery16.queries₁ = 1064 := by decide
  have e2 : 2 ^ 17 + 1 - Geometry.recovery16.queries₁ = 131045 := by decide
  rw [e1, e2]
  norm_num

/-- **At `2 ^ 16` words the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `531468 / 17172923070 + 38 · (756 / 17172923070)` for two rows
closed together or a value that needs two rows, plus
`1290010624 / 68700341556 · (1064 / 131045)` for two positions of level 0 in one block
of eight.** It is `checkRoom_coinFreeBadPruned_tier2_prob_le` with `2 ^ 15` blocks. No
hypothesis: `CoinFreeIndepPruned` is not assumed. -/
theorem recovery16_coinFreeBadPruned_tier2_split_prob_le :
    (patternLaw (G := Geometry.recovery16) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure (coinFreeBadPruned beta128 recovery16S (2 ^ 18) (2 ^ 17)) ≤
      (531468 / 17172923070 + 38 * (756 / 17172923070)) +
        1290010624 / 68700341556 * (1064 / 131045) := by
  have h := checkRoom_coinFreeBadPruned_tier2_prob_le recovery16_checkRoom (nb := 2 ^ 15)
    (by decide)
  refine h.trans_eq ?_
  have e₀ : Geometry.recovery16.queries₀ = 38 := by decide
  have e₁ : Geometry.recovery16.queries₁ = 28 := by decide
  have n1 : Nat.choose 38 2 * (28 * (28 - 1)) = 531468 := by decide
  have n2 : 1 * (28 * (28 - 1)) = 756 := by decide
  have n3 : (2 ^ 17 + 1 - 28) * (2 ^ 17 + 2 - 28) = 17172923070 := by decide
  have n4 : 2 ^ 15 * 28 * (38 * (38 - 1)) = 1290010624 := by decide
  have n5 : (2 ^ 18 + 1 - 38) * (2 ^ 18 + 2 - 38) = 68700341556 := by decide
  have n6 : 38 * 28 = 1064 := by decide
  have n7 : 2 ^ 17 + 1 - 28 = 131045 := by decide
  rw [e₀, e₁, n1, n2, n3, n4, n5, n6, n7]
  norm_num

set_option exponentiation.threshold 512 in
/-- **At `2 ^ 16` words the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `186 / 10 ^ 6`** over the opened positions. No hypothesis.
The value of the bound of `recovery16_coinFreeBadPruned_tier2_split_prob_le` is about
`1.851 / 10 ^ 4`. -/
theorem recovery16_coinFreeBadPruned_tier2_prob_le :
    (patternLaw (G := Geometry.recovery16) (2 ^ 18) (2 ^ 17) (by decide)
        (by decide)).toOuterMeasure (coinFreeBadPruned beta128 recovery16S (2 ^ 18) (2 ^ 17)) ≤
      186 / 10 ^ 6 := by
  refine recovery16_coinFreeBadPruned_tier2_split_prob_le.trans ?_
  have hc : (186 : ℝ≥0∞) / 10 ^ 6 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- **The pruned check at `2 ^ 16` words fails with probability at most
`1064 / 131045 + 75 / 2 ^ 128 + 59 · 2 ^ 16 / 2 ^ 128 + 311473 / 2 ^ 128` for one
header**, for binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the
positions. This is a proved upper bound, not the rate of the check. -/
theorem recovery16_goodCheckPruned_fail_pins_free_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.recovery16)) (z : Fin Geometry.recovery16.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.recovery16.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recovery16S (novelCoins beta128 raw) ℓ' = false} ≤
      1064 / 131045 + (75 / 2 ^ 128 + (59 * 2 ^ 16 / 2 ^ 128 + 311473 / 2 ^ 128)) :=
  (recovery16_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left recovery16_coinFreeBadPruned_prob_le _)

/-- **The pruned check at `2 ^ 16` words fails with probability at most
`186 / 10 ^ 6 + 75 / 2 ^ 128 + 59 · 2 ^ 16 / 2 ^ 128 + 311473 / 2 ^ 128` for one
header**, for binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the
positions. This is a proved upper bound, not the rate of the check; no measurement and no
conditional bound is carried over from `2 ^ 15` words. -/
theorem recovery16_goodCheckPruned_fail_pins_tier2_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.recovery16)) (z : Fin Geometry.recovery16.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 18) Geometry.recovery16.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 18) (2 ^ 17) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recovery16S (novelCoins beta128 raw) ℓ' = false} ≤
      186 / 10 ^ 6 + (75 / 2 ^ 128 + (59 * 2 ^ 16 / 2 ^ 128 + 311473 / 2 ^ 128)) :=
  (recovery16_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left recovery16_coinFreeBadPruned_tier2_prob_le _)

end Recovery16

/-! ## `2 ^ 17` words -/

section Recovery17

/-- **Completeness of the pruned check at `2 ^ 17` words for one header.** For binding points `z`
outside `HeaderBad` and a set `Struct` of positions that contains `coinFreeBadPruned`, under
`coinLawPins` the pruned check fails with probability at most
`Pr[Struct] + 75 / 2 ^ 128 + 60 · 2 ^ 17 / 2 ^ 128 + 671923 / 2 ^ 128`. The trees have
`2 ^ 19` and `2 ^ 18` positions. The region of 2560 words at
this size is not a decision of the designers; the bound does not read it. -/
theorem recovery17_goodCheckPruned_fail_pins_struct_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.recovery17)) (z : Fin Geometry.recovery17.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 19) Geometry.recovery17.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 19) Geometry.recovery17.queries₀ ×
      PosSet (2 ^ 18) Geometry.recovery17.queries₁))
    (hcf : coinFreeBadPruned beta128 recovery17S (2 ^ 19) (2 ^ 18) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 19) (2 ^ 18) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recovery17S (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 19) (2 ^ 18) (by decide) (by decide)).toOuterMeasure Struct +
        (75 / 2 ^ 128 + (60 * 2 ^ 17 / 2 ^ 128 + 671923 / 2 ^ 128)) := by
  have h := checkRoom_goodCheckPruned_fail_pins_struct_prob_le recovery17_checkRoom
    ⟨3, by decide⟩ rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ℓ' z hz Struct hcf
  have e₃ : h2Count Geometry.recovery17.deep₀ 0 *
      (2 ^ Geometry.recovery17.lanes₀ * (2 ^ Geometry.recovery17.lanes₁ *
        Geometry.recovery17.finalWords)) = 60 * 2 ^ 17 := by
    rw [recovery17_h2Count_zero]
    rfl
  rw [recovery17_scalarCount, e₃, recovery17_goodCount] at h
  refine h.trans_eq ?_
  norm_num

/-- **At `2 ^ 17` words the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `1064 / 262117`** (about `4.06 / 10 ^ 3`) over the
opened positions: `38 · 28` over `2 ^ 18 - 27`. No hypothesis on the positions. -/
theorem recovery17_coinFreeBadPruned_prob_le :
    (patternLaw (G := Geometry.recovery17) (2 ^ 19) (2 ^ 18) (by decide)
        (by decide)).toOuterMeasure (coinFreeBadPruned beta128 recovery17S (2 ^ 19) (2 ^ 18)) ≤
      1064 / 262117 := by
  refine (checkRoom_coinFreeBadPruned_prob_le recovery17_checkRoom).trans_eq ?_
  have e1 : Geometry.recovery17.queries₀ * Geometry.recovery17.queries₁ = 1064 := by decide
  have e2 : 2 ^ 18 + 1 - Geometry.recovery17.queries₁ = 262117 := by decide
  rw [e1, e2]
  norm_num

/-- **At `2 ^ 17` words the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `531468 / 68705583806 + 38 · (756 / 68705583806)` for two rows
closed together or a value that needs two rows, plus
`2580021248 / 274839635252 · (1064 / 262117)` for two positions of level 0 in one block
of eight.** It is `checkRoom_coinFreeBadPruned_tier2_prob_le` with `2 ^ 16` blocks. No
hypothesis: `CoinFreeIndepPruned` is not assumed. -/
theorem recovery17_coinFreeBadPruned_tier2_split_prob_le :
    (patternLaw (G := Geometry.recovery17) (2 ^ 19) (2 ^ 18) (by decide)
        (by decide)).toOuterMeasure (coinFreeBadPruned beta128 recovery17S (2 ^ 19) (2 ^ 18)) ≤
      (531468 / 68705583806 + 38 * (756 / 68705583806)) +
        2580021248 / 274839635252 * (1064 / 262117) := by
  have h := checkRoom_coinFreeBadPruned_tier2_prob_le recovery17_checkRoom (nb := 2 ^ 16)
    (by decide)
  refine h.trans_eq ?_
  have e₀ : Geometry.recovery17.queries₀ = 38 := by decide
  have e₁ : Geometry.recovery17.queries₁ = 28 := by decide
  have n1 : Nat.choose 38 2 * (28 * (28 - 1)) = 531468 := by decide
  have n2 : 1 * (28 * (28 - 1)) = 756 := by decide
  have n3 : (2 ^ 18 + 1 - 28) * (2 ^ 18 + 2 - 28) = 68705583806 := by decide
  have n4 : 2 ^ 16 * 28 * (38 * (38 - 1)) = 2580021248 := by decide
  have n5 : (2 ^ 19 + 1 - 38) * (2 ^ 19 + 2 - 38) = 274839635252 := by decide
  have n6 : 38 * 28 = 1064 := by decide
  have n7 : 2 ^ 18 + 1 - 28 = 262117 := by decide
  rw [e₀, e₁, n1, n2, n3, n4, n5, n6, n7]
  norm_num

set_option exponentiation.threshold 512 in
/-- **At `2 ^ 17` words the part of `Level.Good` at level 1 without a coin fails for the pruned
singles with probability at most `47 / 10 ^ 6`** over the opened positions. No hypothesis.
The value of the bound of `recovery17_coinFreeBadPruned_tier2_split_prob_le` is about
`4.626 / 10 ^ 5`. -/
theorem recovery17_coinFreeBadPruned_tier2_prob_le :
    (patternLaw (G := Geometry.recovery17) (2 ^ 19) (2 ^ 18) (by decide)
        (by decide)).toOuterMeasure (coinFreeBadPruned beta128 recovery17S (2 ^ 19) (2 ^ 18)) ≤
      47 / 10 ^ 6 := by
  refine recovery17_coinFreeBadPruned_tier2_split_prob_le.trans ?_
  have hc : (47 : ℝ≥0∞) / 10 ^ 6 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- **The pruned check at `2 ^ 17` words fails with probability at most
`1064 / 262117 + 75 / 2 ^ 128 + 60 · 2 ^ 17 / 2 ^ 128 + 671923 / 2 ^ 128` for one
header**, for binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the
positions. This is a proved upper bound, not the rate of the check. -/
theorem recovery17_goodCheckPruned_fail_pins_free_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.recovery17)) (z : Fin Geometry.recovery17.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 19) Geometry.recovery17.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 19) (2 ^ 18) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recovery17S (novelCoins beta128 raw) ℓ' = false} ≤
      1064 / 262117 + (75 / 2 ^ 128 + (60 * 2 ^ 17 / 2 ^ 128 + 671923 / 2 ^ 128)) :=
  (recovery17_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left recovery17_coinFreeBadPruned_prob_le _)

/-- **The pruned check at `2 ^ 17` words fails with probability at most
`47 / 10 ^ 6 + 75 / 2 ^ 128 + 60 · 2 ^ 17 / 2 ^ 128 + 671923 / 2 ^ 128` for one
header**, for binding points `z` outside `HeaderBad`, under `coinLawPins`. No hypothesis on the
positions. This is a proved upper bound, not the rate of the check; no measurement and no
conditional bound is carried over from `2 ^ 15` words. The region of 2560 words at
this size is not a decision of the designers; the bound does not read it. -/
theorem recovery17_goodCheckPruned_fail_pins_tier2_prob_le
    (ℓ' : Dual F128 (Words F128 Geometry.recovery17)) (z : Fin Geometry.recovery17.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 19) Geometry.recovery17.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z) :
    (coinLawPins beta128 (2 ^ 19) (2 ^ 18) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recovery17S (novelCoins beta128 raw) ℓ' = false} ≤
      47 / 10 ^ 6 + (75 / 2 ^ 128 + (60 * 2 ^ 17 / 2 ^ 128 + 671923 / 2 ^ 128)) :=
  (recovery17_goodCheckPruned_fail_pins_struct_prob_le ℓ' z hz _ subset_rfl).trans
    (add_le_add_left recovery17_coinFreeBadPruned_tier2_prob_le _)

end Recovery17

/-! ## `2 ^ 15` words: the general theorem gives the existing statement -/

/-- The statement of `recovery_goodCheckPruned_fail_pins_struct_prob_le`, word for word, from
`checkRoom_goodCheckPruned_fail_pins_struct_prob_le` at `recovery15_checkRoom`. -/
example
    (ℓ' : Dual F128 (Words F128 Geometry.recovery)) (z : Fin Geometry.recovery.pins → F128)
    (hz : ¬ HeaderBad beta128 (2 ^ 17) Geometry.recovery.lanes₀ ⟨0, by decide⟩ ⟨1, by decide⟩ z)
    (Struct : Set (PosSet (2 ^ 17) Geometry.recovery.queries₀ ×
      PosSet (2 ^ 16) Geometry.recovery.queries₁))
    (hcf : coinFreeBadPruned beta128 recoveryS (2 ^ 17) (2 ^ 16) ⊆ Struct) :
    (coinLawPins beta128 (2 ^ 17) (2 ^ 16) (by decide) (by decide) z).toOuterMeasure
        {raw | goodCheckPruned recoveryS (novelCoins beta128 raw) ℓ' = false} ≤
      (patternLaw (2 ^ 17) (2 ^ 16) (by decide) (by decide)).toOuterMeasure Struct +
        (74 / 2 ^ 128 + (57 * 2 ^ 15 / 2 ^ 128 + 155822 / 2 ^ 128)) := by
  have h := checkRoom_goodCheckPruned_fail_pins_struct_prob_le recovery15_checkRoom
    ⟨3, by decide⟩ rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ℓ' z hz Struct hcf
  have e₂ : scalarCount Geometry.recovery = 74 := by decide
  have e₃ : h2Count Geometry.recovery.deep₀ 0 *
      (2 ^ Geometry.recovery.lanes₀ * (2 ^ Geometry.recovery.lanes₁ *
        Geometry.recovery.finalWords)) = 57 * 2 ^ 15 := by
    rw [recovery_h2Count_zero]
    rfl
  have e₄ : 4 + goodCount (2 ^ (Geometry.recovery.lanes₁ + 1) * Geometry.recovery.finalWords)
      (2 ^ Geometry.recovery.lanes₁) Geometry.recovery.queries₀ Geometry.recovery.deep₁
      (Geometry.recovery.switchPins + Geometry.recovery.deep₀ ⟨3, by decide⟩) = 155822 := by
    decide
  rw [e₂, e₃, e₄] at h
  refine h.trans_eq ?_
  norm_num

/-- The statement of `recovery_coinFreeBadPruned_prob_le`, word for word, from
`checkRoom_coinFreeBadPruned_prob_le` at `recovery15_checkRoom`. -/
example :
    (patternLaw (G := Geometry.recovery) (2 ^ 17) (2 ^ 16) (by decide)
        (by decide)).toOuterMeasure (coinFreeBadPruned beta128 recoveryS (2 ^ 17) (2 ^ 16)) ≤
      1036 / 65509 := by
  refine (checkRoom_coinFreeBadPruned_prob_le recovery15_checkRoom).trans_eq ?_
  have e1 : Geometry.recovery.queries₀ * Geometry.recovery.queries₁ = 1036 := by decide
  have e2 : 2 ^ 16 + 1 - Geometry.recovery.queries₁ = 65509 := by decide
  rw [e1, e2]
  norm_num

end PQZcash.Hinoki.ZK.Prune
