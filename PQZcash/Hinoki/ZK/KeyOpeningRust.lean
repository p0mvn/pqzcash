module

public import PQZcash.Hinoki.ZK.RecoveryPins
public import PQZcash.Hinoki.ZK.LoopCap
public import PQZcash.Hinoki.ZK.KeyOpeningRoom

@[expose] public section

/-!
# The decoder of the Rust at a key opening: squeezes, caps and pivots

`RecoveryRomRust.lean`, `LoopCap.lean`, `RustDecoderLaw.lean` and `RecoveryPins.lean` have the
decoder of the Rust for any geometry, and its numbers at `Geometry.recovery`, the opening at
`2 ^ 15` words. This file has the same numbers at the geometries of `KeyOpening.lean`:
`2 ^ 16` words, `2 ^ 17` words and the key switch.

## Results

* `groupWidth_le_of`: a wide challenge holds every group if it holds the groups before the
  loop of the positions of level 1 and the cap of that loop.
* `recovery16_squeezes`, `recovery17_squeezes`, `keySwitch_squeezes`: the squeezes of the three
  stages of the opening. With the caps `64`: `57`, `66`, `141` at `2 ^ 16` words and `59`, `66`,
  `143` at `2 ^ 17` words, and no group has more than `64`. At the key switch with the caps
  `128`: `51`, `130`, `225`, and no group has more than `128`.
* `capBound_recovery16₀`, `capBound_recovery16₁`, `capBound_recovery17₀`,
  `capBound_recovery17₁`: a loop of the positions with the cap `64` does not stop with
  probability at most `2 ^ -280` at level 0 and `2 ^ -380` at level 1.
* `rustDecoder_hdec_of_capBound`: the hypothesis `hdec` of the completeness bounds for any
  geometry, with the distance two bounds on `capBound`.
* `Family.blk_cube_zero`: the first cube block of a placement of the family is at final index
  `0`, the condition of the pivots `cubePiv`.

## Scope

The caps are of the model: the loop of the Rust has no cap. The cap `128` at the key switch
is a choice of this file. With the cap `64` the bound `capBound` says nothing there, since a
level opens `58` rows; the bounds at the cap `128` are in `KeyOpeningSwitchRom.lean`.
-/

namespace PQZcash.Hinoki.ZK

namespace RustDecoder

open PQZcash.Oracle PQZcash.Fields LinearMap Module Fold Peel Level Disclosures LayoutS
  Schedule Checks Recovery CompactS NovelCoins GoodProb PositionsLoop BlockField
open scoped ENNReal

/-! ## The widths of the groups -/

/-- **A wide challenge of `k` blocks holds every group**, if it holds the cap `K₁` of the loop
of the positions of level 1 and each of the `lanes₀ + lanes₁ + 4` groups before that loop. -/
theorem groupWidth_le_of {G : Geometry} {K₀ K₁ k : ℕ} (hK : K₁ ≤ k)
    (h : ∀ g < G.lanes₀ + G.lanes₁ + 4, groupWidth G K₀ K₁ g ≤ k) (g : ℕ) :
    groupWidth G K₀ K₁ g ≤ k := by
  by_cases hg : g < G.lanes₀ + G.lanes₁ + 4
  · exact h g hg
  · have e : groupWidth G K₀ K₁ g = K₁ := by
      simp only [groupWidth]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e]
    exact hK

/-- The squeezes of the first stage: one for each of the `n` samples before the opening, and
those of the groups of the opening before the second commitment. -/
theorem stage₁_sum (G : Geometry) (K₀ K₁ n : ℕ) :
    (stage₁ G K₀ K₁ n).sum =
      n + ((List.range (G.lanes₀ + 1)).map (groupWidth G K₀ K₁)).sum := by
  rw [stage₁, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]

/-- **The squeezes of the opening at `2 ^ 16` words.** With the caps `64`, the groups of the
opening have `57` squeezes in the first stage, `66` in the second and `141` in the third, and
no group has more than `64`. -/
theorem recovery16_squeezes (n : ℕ) :
    (stage₁ Geometry.recovery16 64 64 n).sum = n + 57 ∧
      (stage₂ Geometry.recovery16 64).sum = 66 ∧
      (stage₃ Geometry.recovery16 64 64).sum = 141 ∧
      ∀ g, groupWidth Geometry.recovery16 64 64 g ≤ 64 := by
  refine ⟨?_, by decide, by decide, groupWidth_le_of le_rfl (by decide)⟩
  rw [stage₁_sum]
  exact congrArg (n + ·) (by decide)

/-- **The squeezes of the opening at `2 ^ 17` words.** With the caps `64`, the groups of the
opening have `59` squeezes in the first stage, `66` in the second and `143` in the third, and
no group has more than `64`. -/
theorem recovery17_squeezes (n : ℕ) :
    (stage₁ Geometry.recovery17 64 64 n).sum = n + 59 ∧
      (stage₂ Geometry.recovery17 64).sum = 66 ∧
      (stage₃ Geometry.recovery17 64 64).sum = 143 ∧
      ∀ g, groupWidth Geometry.recovery17 64 64 g ≤ 64 := by
  refine ⟨?_, by decide, by decide, groupWidth_le_of le_rfl (by decide)⟩
  rw [stage₁_sum]
  exact congrArg (n + ·) (by decide)

/-- **The squeezes of the opening of the key switch.** With the caps `128`, the groups of the
opening have `51` squeezes in the first stage, `130` in the second and `225` in the third,
and no group has more than `128`. The group of the batch at the switch has `66` squeezes, so
a wide challenge of `64` blocks does not hold it. -/
theorem keySwitch_squeezes (n : ℕ) :
    (stage₁ Geometry.keySwitch 128 128 n).sum = n + 51 ∧
      (stage₂ Geometry.keySwitch 128).sum = 130 ∧
      (stage₃ Geometry.keySwitch 128 128).sum = 225 ∧
      ∀ g, groupWidth Geometry.keySwitch 128 128 g ≤ 128 := by
  refine ⟨?_, by decide, by decide, groupWidth_le_of le_rfl (by decide)⟩
  rw [stage₁_sum]
  exact congrArg (n + ·) (by decide)

/-! ## The caps of the loops of the positions -/

/-- The cap of the positions of level 0 at `2 ^ 16` words: `38` positions among `2 ^ 18` and
a cap of `64` squeezes. The bound is not tight. -/
theorem capBound_recovery16₀ : capBound (2 ^ 18) 38 64 ≤ ((2 : ℝ≥0∞) ^ 280)⁻¹ :=
  capBound_le_of_nat (by norm_num) (by decide +kernel)

/-- The cap of the positions of level 1 at `2 ^ 16` words: `28` positions among `2 ^ 17` and
a cap of `64` squeezes. The bound is not tight. -/
theorem capBound_recovery16₁ : capBound (2 ^ 17) 28 64 ≤ ((2 : ℝ≥0∞) ^ 380)⁻¹ :=
  capBound_le_of_nat (by norm_num) (by decide +kernel)

/-- The cap of the positions of level 0 at `2 ^ 17` words: `38` positions among `2 ^ 19` and
a cap of `64` squeezes. The bound is not tight. -/
theorem capBound_recovery17₀ : capBound (2 ^ 19) 38 64 ≤ ((2 : ℝ≥0∞) ^ 280)⁻¹ :=
  capBound_le_of_nat (by norm_num) (by decide +kernel)

/-- The cap of the positions of level 1 at `2 ^ 17` words: `28` positions among `2 ^ 18` and
a cap of `64` squeezes. The bound is not tight. -/
theorem capBound_recovery17₁ : capBound (2 ^ 18) 28 64 ≤ ((2 : ℝ≥0∞) ^ 380)⁻¹ :=
  capBound_le_of_nat (by norm_num) (by decide +kernel)

/-! ## `hdec` for a geometry -/

section Hdec

variable {Fp Fq2 : Type} [Field Fp] [DecidableEq Fp] [Field Fq2] [DecidableEq Fq2]
  {Stmt HC Hd : Type} {header : Stmt → HC → Hd} {G : Geometry}
  (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2) (β : ℕ → F128) (k : ℕ)
  [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁) (hq₁ : G.queries₁ ≤ 2 ^ h₂)

/-- **`hdec` for any geometry, with the distance two bounds on the caps.** For the decoder of
the Rust the coins of the opening are within `δ₀ + δ₁` of the model law on every event, where
`δ₀` and `δ₁` bound `capBound` of the two loops of the positions. Conditions: a wide
challenge holds every group, and a level has at most `2 ^ 64` positions. This is about
completeness; it is not a statement of hiding. -/
theorem rustDecoder_hdec_of_capBound (p : Profile) (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k)
    (hh₁ : h₁ ≤ 64) (hh₂ : h₂ ≤ 64) {δ₀ δ₁ : ℝ≥0∞}
    (hδ₀ : capBound (2 ^ h₁) G.queries₀ K₀ ≤ δ₀)
    (hδ₁ : capBound (2 ^ h₂) G.queries₁ K₁ ≤ δ₁) (hd : Hd) :
    EventClose
      ((uniform (Fin G.groups → Fin k → Block)).map
        ((rustDecoder (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p).frame.coins hd))
      ((coinLawPins β (2 ^ h₁) (2 ^ h₂) hq₀ hq₁ (R.z hd)).map (novelCoins β)) (δ₀ + δ₁) :=
  (rustDecoder_coinLaw_eventClose (Fp := Fp) R fq2 β k h₁ h₂ K₀ K₁ hq₀ hq₁ p hk hh₁ hh₂
    hd).mono
    (add_le_add ((loopLaw_none_le_capBound (P := 2 ^ h₁) G.queries₀ K₀ hq₀).trans hδ₀)
      ((loopLaw_none_le_capBound (P := 2 ^ h₂) G.queries₁ K₁ hq₁).trans hδ₁))

end Hdec

end RustDecoder

/-! ## The pivots of a placement of the family -/

namespace LayoutS.Family

open Disclosures

variable {G : Geometry} (A : Family G)

/-- **The first cube block of a placement of the family is at final index `0`**: the
condition `hc` of the pivots `CompactS.cubePiv`. -/
theorem blk_cube_zero (h : 0 < A.placement.cubeBlocks) :
    (A.placement.blk (.inl ⟨0, h⟩) : ℕ) = 0 := rfl

end LayoutS.Family

end PQZcash.Hinoki.ZK
