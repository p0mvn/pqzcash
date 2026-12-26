module

public import PQZcash.Hinoki.ZK.GoodProbFinal
public import PQZcash.Hinoki.ZK.GoodProbLevelNovel
public import PQZcash.Hinoki.ZK.GoodProbScalarBound
public import PQZcash.Hinoki.ZK.KeyOpening

@[expose] public section

/-!
# The room conditions of completeness, for the opening of any key

The bounds on how often the public check rejects an honest attempt
(`PruneComplete.lean`, `PruneStruct.lean`, `CoinFreeBound.lean`) take a geometry and a placement
with hypotheses on sizes: the dimension of the tables holds the opened lanes and the points of
each round (`Room`, `RoomL`), the cube blocks come first, and the final vectors that the pads
reach contain the first `d` coordinates. This file collects them in one statement,
`CheckRoom G S N₀ N₁ d`, and proves it at three sizes. It has no probability.

## Results

| | `2 ^ 15` | `2 ^ 16` | `2 ^ 17` | key switch |
| --- | --- | --- | --- | --- |
| `CheckRoom` at trees of | `2 ^ 17`, `2 ^ 16` | `2 ^ 18`, `2 ^ 17` | `2 ^ 19`, `2 ^ 18` | false |
| `h2Count deep₀ 0` | 57 | 59 | 60 | 50 |
| `scalarCount` | 74 | 75 | 75 | 69 |
| count of level 1 | 155822 | 311473 | 671923 | |
| `h0Count`, `h0ExtraCount` | 94, 85 | 96, 87 | 98, 89 | 113, 104 |
| header count | `5 + 2 ^ 18` | `5 + 2 ^ 19` | `5 + 2 ^ 20` | |
| last round of `Room` | 61 of 64 | 63 of 64 | 64 of 64 | 80 of 80 |

The column of `2 ^ 15` is in `GoodProbFinal.lean`, `GoodProbScalarBound.lean`,
`GoodProbHeader.lean` and `PruneComplete.lean`, except `recovery15_checkRoom`.

**The key switch.** `Room` holds at level 0 (`keySwitch_room_pins`). `RoomL` does not hold at
level 1: it counts the 58 singles of level 0 as fixed at every round, and at the second round
`33 · 2 + 58 + 12 = 136` is more than `2 · 64` (`keySwitch_not_roomL`). So `CheckRoom` is false
there for every size of trees and every `d` (`keySwitch_not_checkRoom`), and the bounds of
completeness that take `CheckRoom` say nothing about the key switch. `KeyOpeningSwitch.lean`
has the room condition with the carried singles counted by halves, which holds there.
Hiding does not need them.

**`2 ^ 17` words.** The placement `recovery17S` has a region of 2560 words, which is not a
decision of the designers (`KeyOpening.lean`). The conditions here do not read the number of
home blocks; they read the 8 cube blocks, `m₁ = 80` and the geometry.
-/

namespace PQZcash.Hinoki.ZK.GoodProb

open PQZcash.Fields LinearMap Module Level Disclosures LayoutS

/-- **The conditions on sizes under which the bounds of completeness hold**, for a geometry
`G`, a placement `S`, trees of `N₀` and `N₁` positions and a number `d` of low coordinates.
All but `cube_first` and `low` are inequalities of integers. `cube_first` and `low` are facts
of the placement; for the family of `LayoutSFamily.lean` they hold with `d = m₁`
(`Family.cube_first`, `Family.lowFinal_of_low`). -/
structure CheckRoom (G : Geometry) (S : Placement G) (N₀ N₁ d : ℕ) : Prop where
  /-- Level 0 has at least three rounds. -/
  lanes₀ : 3 ≤ G.lanes₀
  /-- Level 1 has three rounds: the facts on the basis `beta128` are for the basis twisted
  three times. -/
  lanes₁ : G.lanes₁ = 3
  /-- The positions of the physical words have field elements of the basis. -/
  words : 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords ≤ 2 ^ 128
  /-- The cube blocks are the first blocks of the final index. -/
  cube_first : ∀ s, S.cubeBlocks ≤ (S.blk (.inr s) : ℕ)
  /-- Level 0: the cube holds the opened lanes, the binding points and the DEEP points of
  every round. -/
  room₀ : Room G.queries₀ (2 ^ G.lanes₁ * S.cubeBlocks) G.deep₀ G.pins 0
  queries_pins : G.queries₀ + G.pins ≤ 2 ^ G.lanes₁ * S.cubeBlocks
  /-- The first round of level 0 has a DEEP point. -/
  deep_first : ∀ k : Fin G.lanes₀, (k : ℕ) = 0 → 0 < G.deep₀ k
  /-- The round of level 0 before the last has two DEEP points. -/
  deep_fold : ∀ k : Fin G.lanes₀, (k : ℕ) + 2 = G.lanes₀ → 2 ≤ G.deep₀ k
  /-- Level 1: the blocks before the block pads hold the opened lanes, the singles of level 0
  and the points of every round. -/
  room₁ : ∀ k : Fin G.lanes₀, (k : ℕ) + 1 = G.lanes₀ →
    RoomL G.queries₁ (S.cubeBlocks + S.homeBlocks + S.laneBlocks) G.queries₀ G.deep₁
      (G.switchPins + G.deep₀ k)
  /-- The pads reach the final vectors supported on the first `d` coordinates. -/
  low : ∀ u : Final F128 G, (∀ i : Fin G.finalWords, d ≤ (i : ℕ) → u i = 0) → u ∈ lowFinal S
  low_le : d ≤ G.finalWords
  queries_low : G.queries₀ + G.queries₁ ≤ d
  queries₀ : 2 ≤ G.queries₀
  queries₁ : 2 ≤ G.queries₁
  queries₀_le : G.queries₀ ≤ N₀
  queries₁_le : G.queries₁ ≤ N₁
  size₀ : N₀ ≤ 2 ^ 128
  size₁ : N₁ ≤ 2 ^ 128

namespace CheckRoom

variable {G : Geometry} {S : Placement G} {N₀ N₁ d : ℕ}

/-- At least four low coordinates: two opened positions at each level fit in them
(`queries_low`). `KeyOpeningComplete` needs `3 ≤ d` to apply the facts on `beta128`. -/
theorem low_pos (R : CheckRoom G S N₀ N₁ d) : 4 ≤ d := by
  have := R.queries_low
  have := R.queries₀
  have := R.queries₁
  omega

/-- At least four final words, since the low coordinates are among them. Gives the positive
`finalWords` that `lanes₀_le` and the bounds of `KeyOpeningComplete` need. -/
theorem finalWords_pos (R : CheckRoom G S N₀ N₁ d) : 4 ≤ G.finalWords :=
  R.low_pos.trans R.low_le

/-- Level 0 has at most `128` rounds: its positions are field elements of the basis
(`words`). This is the side condition on the number of rounds of
`rankCheckPruned_fail_posOf_pins_prob_le` in `KeyOpeningComplete`. -/
theorem lanes₀_le (R : CheckRoom G S N₀ N₁ d) : G.lanes₀ ≤ 128 := by
  have h : 2 ^ G.lanes₀ ≤ 2 ^ 128 :=
    calc 2 ^ G.lanes₀ ≤ 2 ^ (G.lanes₀ + G.lanes₁) * G.finalWords :=
          (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)).trans
            (Nat.le_mul_of_pos_right _ (by have := R.finalWords_pos; omega))
      _ ≤ 2 ^ 128 := R.words
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

/-- The words of level 1 have field elements of the basis. -/
theorem words₁ (R : CheckRoom G S N₀ N₁ d) : 2 ^ (G.lanes₁ + 1) * G.finalWords ≤ 2 ^ 128 :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by have := R.lanes₀; omega))).trans
    R.words

/-- The low coordinates have field elements of the basis twisted `lanes₁` times. -/
theorem low_le_pow (R : CheckRoom G S N₀ N₁ d) : d ≤ 2 ^ (128 - G.lanes₁) := by
  have h3 := R.lanes₁
  have hw := R.words₁
  have hd := R.low_le
  rw [h3] at hw ⊢
  have e : (2 : ℕ) ^ 128 = 2 ^ (3 + 1) * 2 ^ 124 := by norm_num
  have e' : (2 : ℕ) ^ (128 - 3) = 2 * 2 ^ 124 := by norm_num
  rw [e] at hw
  have := Nat.le_of_mul_le_mul_left hw (by norm_num)
  omega

end CheckRoom

/-! ## `2 ^ 15` words -/

/-- At `2 ^ 15` words the blocks before the block pads hold the opened lanes of level 1, the
singles of level 0 and the points of every round of level 1. At the last round they are `77`
of `80`. -/
theorem recovery15_roomL :
    RoomL Geometry.recovery.queries₁ 80 Geometry.recovery.queries₀ Geometry.recovery.deep₁
      (Geometry.recovery.switchPins + Geometry.recovery.deep₀ ⟨3, by decide⟩) :=
  ⟨by decide, by decide, by decide, trivial⟩

/-- **The conditions of completeness hold at `2 ^ 15` words**, for trees of `2 ^ 17` and
`2 ^ 16` positions and the first `80` coordinates. -/
theorem recovery15_checkRoom :
    CheckRoom Geometry.recovery recoveryS (2 ^ 17) (2 ^ 16) 80 where
  lanes₀ := by decide
  lanes₁ := rfl
  words := by decide
  cube_first := recoveryS_cube_first
  room₀ := recovery_room_pins
  queries_pins := by decide
  deep_first := by decide
  deep_fold := by decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    exact recovery15_roomL
  low u hu i := hu _ (by
    have h := recoveryBlk_block (i : Fin 176)
    change 80 ≤ ((recoveryBlk (.inr (.inr (.inr i))) : Fin Geometry.recovery.finalWords) : ℕ)
    omega)
  low_le := by decide
  queries_low := by decide
  queries₀ := by decide
  queries₁ := by decide
  queries₀_le := by decide
  queries₁_le := by decide
  size₀ := by decide
  size₁ := by decide

/-! ## `2 ^ 16` words -/

/-- At `2 ^ 16` words the rounds of level 0 have `6 + 12 + 18 + 23 = 59` functionals with a coin,
when the binding points are given. -/
theorem recovery16_h2Count_zero : h2Count Geometry.recovery16.deep₀ 0 = 59 := by
  decide

/-- At `2 ^ 16` words the cube of 64 coefficients holds the opened lanes, the binding points and the
DEEP points of every round of level 0. At the last round they are `63` of `64`. -/
theorem recovery16_room_pins :
    Room Geometry.recovery16.queries₀ 64 Geometry.recovery16.deep₀ Geometry.recovery16.pins 0 :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- In the placement `recovery16S` the cube blocks are the first blocks of the final
index. -/
theorem recovery16S_cube_first (s : Fin recovery16S.homeBlocks ⊕
    Fin recovery16S.laneBlocks ⊕ Fin recovery16S.blockBlocks) :
    recovery16S.cubeBlocks ≤ (recovery16S.blk (.inr s) : ℕ) :=
  Family.recovery16.cube_first s

/-- At `2 ^ 16` words, `lowFinal` contains the final vectors supported on the first `80`
coordinates: the block-pad blocks are the coordinates from `80` on. -/
theorem recovery16_lowFinal_of_low (u : Final F128 Geometry.recovery16)
    (hu : ∀ i : Fin Geometry.recovery16.finalWords, 80 ≤ (i : ℕ) → u i = 0) :
    u ∈ lowFinal recovery16S :=
  Family.recovery16.lowFinal_of_low u hu

/-- At `2 ^ 16` words the blocks before the block pads hold the opened lanes of level 1, the singles
of level 0 and the points of every round of level 1. At the last round they are `78` of
`80`. -/
theorem recovery16_roomL :
    RoomL Geometry.recovery16.queries₁ 80 Geometry.recovery16.queries₀ Geometry.recovery16.deep₁
      (Geometry.recovery16.switchPins + Geometry.recovery16.deep₀ ⟨3, by decide⟩) :=
  ⟨by decide, by decide, by decide, trivial⟩

/-- At `2 ^ 16` words the count of the scalar conditions is `75`. -/
theorem recovery16_scalarCount : scalarCount Geometry.recovery16 = 75 := by decide

/-- At `2 ^ 16` words the count of the test of level 1 is `311473`. -/
theorem recovery16_goodCount :
    4 + goodCount (2 ^ (Geometry.recovery16.lanes₁ + 1) * Geometry.recovery16.finalWords)
      (2 ^ Geometry.recovery16.lanes₁) Geometry.recovery16.queries₀ Geometry.recovery16.deep₁
      (Geometry.recovery16.switchPins + Geometry.recovery16.deep₀ ⟨3, by decide⟩) = 311473 := by
  decide

/-- `H0` tests `96` coins at `2 ^ 16` words. -/
theorem recovery16_h0Count : h0Count Geometry.recovery16 = 96 := by decide

/-- `87` of the `96` coins of `H0` at `2 ^ 16` words are not tested by `H0'`. -/
theorem recovery16_h0ExtraCount : h0ExtraCount Geometry.recovery16 = 87 := by decide

/-- The count of the binding points that the bounds exclude at `2 ^ 16` words, for a tree of
`2 ^ 18` positions: `2 · 2 + 1 + 2 · 2 ^ 18`. -/
theorem recovery16_headerCount :
    Geometry.recovery16.pins * Geometry.recovery16.pins + 1 +
      Geometry.recovery16.pins * 2 ^ 18 = 5 + 2 ^ 19 := by
  decide

/-- **The conditions of completeness hold at `2 ^ 16` words**, for trees of `2 ^ 18` and `2 ^ 17`
positions and the first `80` coordinates. -/
theorem recovery16_checkRoom :
    CheckRoom Geometry.recovery16 recovery16S (2 ^ 18) (2 ^ 17) 80 where
  lanes₀ := by decide
  lanes₁ := rfl
  words := by decide
  cube_first := recovery16S_cube_first
  room₀ := recovery16_room_pins
  queries_pins := by decide
  deep_first := by decide
  deep_fold := by decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    exact recovery16_roomL
  low := recovery16_lowFinal_of_low
  low_le := by decide
  queries_low := by decide
  queries₀ := by decide
  queries₁ := by decide
  queries₀_le := by decide
  queries₁_le := by decide
  size₀ := by decide
  size₁ := by decide

/-! ## `2 ^ 17` words -/

/-- At `2 ^ 17` words the rounds of level 0 have `6 + 12 + 18 + 24 = 60` functionals with a coin,
when the binding points are given. -/
theorem recovery17_h2Count_zero : h2Count Geometry.recovery17.deep₀ 0 = 60 := by
  decide

/-- At `2 ^ 17` words the cube of 64 coefficients holds the opened lanes, the binding points and the
DEEP points of every round of level 0. At the last round they are `64` of `64`. -/
theorem recovery17_room_pins :
    Room Geometry.recovery17.queries₀ 64 Geometry.recovery17.deep₀ Geometry.recovery17.pins 0 :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- In the placement `recovery17S` the cube blocks are the first blocks of the final
index. -/
theorem recovery17S_cube_first (s : Fin recovery17S.homeBlocks ⊕
    Fin recovery17S.laneBlocks ⊕ Fin recovery17S.blockBlocks) :
    recovery17S.cubeBlocks ≤ (recovery17S.blk (.inr s) : ℕ) :=
  Family.recovery17.cube_first s

/-- At `2 ^ 17` words, `lowFinal` contains the final vectors supported on the first `80`
coordinates: the block-pad blocks are the coordinates from `80` on. -/
theorem recovery17_lowFinal_of_low (u : Final F128 Geometry.recovery17)
    (hu : ∀ i : Fin Geometry.recovery17.finalWords, 80 ≤ (i : ℕ) → u i = 0) :
    u ∈ lowFinal recovery17S :=
  Family.recovery17.lowFinal_of_low u hu

/-- At `2 ^ 17` words the blocks before the block pads hold the opened lanes of level 1, the singles
of level 0 and the points of every round of level 1. At the last round they are `78` of
`80`. -/
theorem recovery17_roomL :
    RoomL Geometry.recovery17.queries₁ 80 Geometry.recovery17.queries₀ Geometry.recovery17.deep₁
      (Geometry.recovery17.switchPins + Geometry.recovery17.deep₀ ⟨3, by decide⟩) :=
  ⟨by decide, by decide, by decide, trivial⟩

/-- At `2 ^ 17` words the count of the scalar conditions is `75`. -/
theorem recovery17_scalarCount : scalarCount Geometry.recovery17 = 75 := by decide

/-- At `2 ^ 17` words the count of the test of level 1 is `671923`. -/
theorem recovery17_goodCount :
    4 + goodCount (2 ^ (Geometry.recovery17.lanes₁ + 1) * Geometry.recovery17.finalWords)
      (2 ^ Geometry.recovery17.lanes₁) Geometry.recovery17.queries₀ Geometry.recovery17.deep₁
      (Geometry.recovery17.switchPins + Geometry.recovery17.deep₀ ⟨3, by decide⟩) = 671923 := by
  decide

/-- `H0` tests `98` coins at `2 ^ 17` words. -/
theorem recovery17_h0Count : h0Count Geometry.recovery17 = 98 := by decide

/-- `89` of the `98` coins of `H0` at `2 ^ 17` words are not tested by `H0'`. -/
theorem recovery17_h0ExtraCount : h0ExtraCount Geometry.recovery17 = 89 := by decide

/-- The count of the binding points that the bounds exclude at `2 ^ 17` words, for a tree of
`2 ^ 19` positions: `2 · 2 + 1 + 2 · 2 ^ 19`. -/
theorem recovery17_headerCount :
    Geometry.recovery17.pins * Geometry.recovery17.pins + 1 +
      Geometry.recovery17.pins * 2 ^ 19 = 5 + 2 ^ 20 := by
  decide

/-- **The conditions of completeness hold at `2 ^ 17` words**, for trees of `2 ^ 19` and `2 ^ 18`
positions and the first `80` coordinates. -/
theorem recovery17_checkRoom :
    CheckRoom Geometry.recovery17 recovery17S (2 ^ 19) (2 ^ 18) 80 where
  lanes₀ := by decide
  lanes₁ := rfl
  words := by decide
  cube_first := recovery17S_cube_first
  room₀ := recovery17_room_pins
  queries_pins := by decide
  deep_first := by decide
  deep_fold := by decide
  room₁ k hk := by
    obtain rfl : k = ⟨3, by decide⟩ := Fin.ext (Nat.add_right_cancel hk)
    exact recovery17_roomL
  low := recovery17_lowFinal_of_low
  low_le := by decide
  queries_low := by decide
  queries₀ := by decide
  queries₁ := by decide
  queries₀_le := by decide
  queries₁_le := by decide
  size₀ := by decide
  size₁ := by decide

/-! ## The key switch -/

/-- At the key switch the rounds of level 0 have `5 + 10 + 15 + 20 = 50` functionals with a
coin, when the binding points are given. -/
theorem keySwitch_h2Count_zero : h2Count Geometry.keySwitch.deep₀ 0 = 50 := by
  decide

/-- At the key switch the cube of 80 coefficients holds the opened lanes, the binding points
and the DEEP points of every round of level 0. At the last round they are `80` of `80`. -/
theorem keySwitch_room_pins :
    Room Geometry.keySwitch.queries₀ 80 Geometry.keySwitch.deep₀ Geometry.keySwitch.pins 0 :=
  ⟨by decide, by decide, by decide, by decide, trivial⟩

/-- In the placement `keySwitchS` the cube blocks are the first blocks of the final index. -/
theorem keySwitchS_cube_first (s : Fin keySwitchS.homeBlocks ⊕
    Fin keySwitchS.laneBlocks ⊕ Fin keySwitchS.blockBlocks) :
    keySwitchS.cubeBlocks ≤ (keySwitchS.blk (.inr s) : ℕ) :=
  Family.keySwitch.cube_first s

/-- At the key switch the count of the scalar conditions is `69`. -/
theorem keySwitch_scalarCount : scalarCount Geometry.keySwitch = 69 := by decide

/-- `H0` tests `113` coins at the key switch. -/
theorem keySwitch_h0Count : h0Count Geometry.keySwitch = 113 := by decide

/-- `104` of the `113` coins of `H0` at the key switch are not tested by `H0'`. -/
theorem keySwitch_h0ExtraCount : h0ExtraCount Geometry.keySwitch = 104 := by decide

/-- **At the key switch the room condition of level 1 fails.** With the 58 singles of level 0
fixed, the second round of level 1 has `33 · 2 + 58 + (5 + 5 + 2) = 136` vectors in a
dimension of `2 · 64`. -/
theorem keySwitch_not_roomL :
    ¬ RoomL Geometry.keySwitch.queries₁ 64 Geometry.keySwitch.queries₀ Geometry.keySwitch.deep₁
      (Geometry.keySwitch.switchPins + Geometry.keySwitch.deep₀ ⟨3, by decide⟩) :=
  fun h => absurd h.2.1 (by decide)

/-- **The conditions of completeness do not hold at the key switch**, for any size of trees
and any number of low coordinates: `keySwitch_not_roomL`. The bounds of completeness that take
`CheckRoom` say nothing there. -/
theorem keySwitch_not_checkRoom (N₀ N₁ d : ℕ) :
    ¬ CheckRoom Geometry.keySwitch keySwitchS N₀ N₁ d :=
  fun R => keySwitch_not_roomL (R.room₁ ⟨3, by decide⟩ rfl)

end PQZcash.Hinoki.ZK.GoodProb
