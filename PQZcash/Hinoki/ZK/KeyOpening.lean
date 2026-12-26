module

public import PQZcash.Hinoki.ZK.LayoutSFamily
public import PQZcash.Hinoki.ZK.RecoveryS
public import PQZcash.Hinoki.ZK.CompactS

@[expose] public section

/-!
# The opening of a key: a geometry, a placement and where the data sit

The statements about the compact opening take a geometry `G`, a placement `S` and a data
layout `D`. `RecoveryS.lean` gives them at one size, `2 ^ 15` words. A `KeyOpening` holds what
the size of a key fixes: the geometry, the placement, the number of physical words, the number
of words before the data, and the data layout of every tail of the words. `KeyOpening.dataOf`
places `n` committed words on the last `n` physical words, under one inequality:
`n + region ≤ words`.

## The openings

| Opening | Words | Final | Queries | DEEP counts | `C, H, m₁` | Region |
| --- | --- | --- | --- | --- | --- | --- |
| `KeyOpening.recovery15` | `2 ^ 15` | 256 | 37, 28 | `6, 6, 5, 5`; `5, 5, 5` | 8, 8, 80 | 2048 |
| `KeyOpening.recovery16` | `2 ^ 16` | 512 | 38, 28 | `6, 6, 6, 5`; `5, 5, 5` | 8, 8, 80 | 2048 |
| `KeyOpening.recovery17` | `2 ^ 17` | 1024 | 38, 28 | `6, 6, 6, 6`; `6, 5, 5` | 8, 12, 80 | 2560 |
| `KeyOpening.keySwitch` | `2 ^ 13` | 64 | 58, 33 | `5, 5, 5, 5`; `5, 5, 5` | 10, 6, 64 | 2048 |

`KeyOpening.recovery15` is the designed `recoveryS` with `recoveryData`, unchanged. The other
three are members of the family of `LayoutSFamily.lean`. The geometries of `2 ^ 16`, `2 ^ 17` and of
the key switch are those of the production keys of the Rust at the revision `8fd5d966`
(notes/rust-drift.md, section 2); they are transcribed, and no Lean statement ties them to the
Rust.

**The region of `2 ^ 17` is not decided.** The committed Rust at `8fd5d966` reserves 2048 words
for pads at every size. The branch `hinoki-zk-placement-s`, whose changes are not committed,
accepts the member of `2 ^ 17` only with the region 2560 (notes/rust-placement-s.md), and
`KeyOpening.recovery17` agrees with that branch.
No placement S fits in 2048 words at `2 ^ 17` with these queries (notes/coverage-general.md,
section 3). `KeyOpening.recovery17` takes 2560 words, the smallest region the note finds.
Its block counts change if the designers choose otherwise.

## What is proved

* `KeyOpening.dataOf`, and per opening the numbers of pads and of disclosed values.
* `KeyOpening.recovery16_fit`, `KeyOpening.recovery17_fit`, `KeyOpening.keySwitch_fit`: the
  largest number of committed words that fits, `63488`, `128512` and `6144`.

This file says nothing about hiding or about how often the public check passes.
-/

namespace PQZcash.Hinoki.ZK

open Disclosures

namespace Disclosures.Geometry

/-- The geometry of the keys with `2 ^ 16` words: 16 and 8 lanes, 512 final words, DEEP counts
`6, 6, 6, 5` and `5, 5, 5`, 38 and 28 queries. -/
def recovery16 : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 512
  deep₀ := ![6, 6, 6, 5]
  deep₁ := ![5, 5, 5]
  queries₀ := 38
  queries₁ := 28
  pins := 2
  switchPins := 2

/-- The geometry of the key with `2 ^ 17` words: 16 and 8 lanes, 1024 final words, DEEP counts
`6, 6, 6, 6` and `6, 5, 5`, 38 and 28 queries. -/
def recovery17 : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 1024
  deep₀ := ![6, 6, 6, 6]
  deep₁ := ![6, 5, 5]
  queries₀ := 38
  queries₁ := 28
  pins := 2
  switchPins := 2

/-- The geometry of the key switch, `2 ^ 13` words: 16 and 8 lanes, 64 final words, DEEP counts
`5, 5, 5, 5` and `5, 5, 5`, 58 and 33 queries. -/
def keySwitch : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 64
  deep₀ := ![5, 5, 5, 5]
  deep₁ := ![5, 5, 5]
  queries₀ := 58
  queries₁ := 33
  pins := 2
  switchPins := 2

/-- An opening at `2 ^ 16` words discloses `1408` values after the two pins. -/
theorem recovery16_laterCount : recovery16.laterCount = 1408 := by decide

/-- An opening at `2 ^ 17` words discloses `1924` values after the two pins. -/
theorem recovery17_laterCount : recovery17.laterCount = 1924 := by decide

/-- An opening of the key switch discloses `1309` values after the two pins. -/
theorem keySwitch_laterCount : keySwitch.laterCount = 1309 := by decide

end Disclosures.Geometry

namespace LayoutS

/-- The opening of a key: a geometry, a placement, the number `words` of physical words, the number
`region` of words before the data, and for each `start` between them the layout of the words
from `start` on as data. -/
structure KeyOpening where
  /-- The geometry. -/
  G : Geometry
  /-- The placement of the pads. -/
  S : Placement G
  /-- The number of physical words. -/
  words : ℕ
  /-- The number of words before the first word that may hold data. -/
  region : ℕ
  /-- The words from `start` on, as data. -/
  tail : ∀ start, region ≤ start → start ≤ words → DataLayout S (Fin (words - start))

namespace KeyOpening

variable {ι : Type*}

/-- The layout of `n` committed words on the last `n` physical words of an opening: the word
that `e` numbers `i` is at the physical word `words - n + i`. It needs `n + region ≤ words`. -/
def dataOf (O : KeyOpening) {n : ℕ} (e : ι ≃ Fin n) (h : n + O.region ≤ O.words) :
    DataLayout O.S ι :=
  (O.tail (O.words - n) (by omega) (by omega)).comap (fun d => (e d).cast (by omega))
    fun _ _ h => e.injective (Fin.cast_injective _ h)

/-- The opening at `2 ^ 15` words: the placement `recoveryS` and the layout `recoveryData`. -/
def recovery15 : KeyOpening where
  G := Geometry.recovery
  S := recoveryS
  words := 32768
  region := 2048
  tail := recoveryData

end KeyOpening

/-- The opening of a member of the family: its placement, `128` words for each final word, and
the cube and home blocks before the data. -/
def Family.opening {G : Geometry} (A : Family G) : KeyOpening where
  G := G
  S := A.placement
  words := A.words
  region := A.region
  tail := A.data

/-- The member of the family at `2 ^ 16` words: 8 cube blocks, 8 home blocks, lane-pad blocks
up to block 80. -/
def Family.recovery16 : Family Geometry.recovery16 where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 8
  home := 8
  laneEnd := 80
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The member of the family at `2 ^ 17` words: 8 cube blocks, 12 home blocks, lane-pad blocks
up to block 80. Its region of 2560 words is not a decision of the designers; see the module
docstring. -/
def Family.recovery17 : Family Geometry.recovery17 where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 8
  home := 12
  laneEnd := 80
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The member of the family for the key switch: 10 cube blocks, 6 home blocks, and lane-pad
blocks up to the last block. No block has a block pad. -/
def Family.keySwitch : Family Geometry.keySwitch where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 10
  home := 6
  laneEnd := 64
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The placement at `2 ^ 16` words: blocks `0..7` cube, `8..15` home, `16..79` lane-pad,
`80..511` block-pad. -/
def recovery16S : Placement Geometry.recovery16 := Family.recovery16.placement

/-- The placement at `2 ^ 17` words: blocks `0..7` cube, `8..19` home, `20..79` lane-pad,
`80..1023` block-pad. The number of home blocks is not decided; see the module docstring. -/
def recovery17S : Placement Geometry.recovery17 := Family.recovery17.placement

/-- The placement of the key switch: blocks `0..9` cube, `10..15` home, `16..63` lane-pad. -/
def keySwitchS : Placement Geometry.keySwitch := Family.keySwitch.placement

namespace KeyOpening

/-- The opening at `2 ^ 16` words. -/
def recovery16 : KeyOpening := Family.recovery16.opening

/-- The opening at `2 ^ 17` words, with a region of 2560 words. The region at this size is not
decided; see the module docstring. -/
def recovery17 : KeyOpening := Family.recovery17.opening

/-- The opening of the key switch, `2 ^ 13` words. -/
def keySwitch : KeyOpening := Family.keySwitch.opening

/-- At `2 ^ 16` words the data fit if and only if there are at most `63488` committed words. -/
theorem recovery16_fit (n : ℕ) : n + recovery16.region ≤ recovery16.words ↔ n ≤ 63488 := by
  change n + 128 * (8 + 8) ≤ 128 * 512 ↔ _
  omega

/-- At `2 ^ 17` words, with the region of 2560 words, the data fit if and only if there are at
most `128512` committed words. -/
theorem recovery17_fit (n : ℕ) : n + recovery17.region ≤ recovery17.words ↔ n ≤ 128512 := by
  change n + 128 * (8 + 12) ≤ 128 * 1024 ↔ _
  omega

/-- At the key switch the data fit if and only if there are at most `6144` committed words. -/
theorem keySwitch_fit (n : ℕ) : n + keySwitch.region ≤ keySwitch.words ↔ n ≤ 6144 := by
  change n + 128 * (10 + 6) ≤ 128 * 64 ↔ _
  omega

/-- At `2 ^ 15` words the data fit if and only if there are at most `30720` committed words. -/
theorem recovery15_fit (n : ℕ) : n + recovery15.region ≤ recovery15.words ↔ n ≤ 30720 := by
  change n + 2048 ≤ 32768 ↔ _
  omega

/-- The placement at `2 ^ 16` words has `2032` pads. -/
theorem recovery16_card_padIdx : Fintype.card recovery16S.PadIdx = 2032 :=
  Family.recovery16.card_padIdx_eq

/-- The placement at `2 ^ 17` words has `2544` pads. -/
theorem recovery17_card_padIdx : Fintype.card recovery17S.PadIdx = 2544 :=
  Family.recovery17.card_padIdx_eq

/-- The placement of the key switch has `1712` pads. -/
theorem keySwitch_card_padIdx : Fintype.card keySwitchS.PadIdx = 1712 :=
  Family.keySwitch.card_padIdx_eq

end KeyOpening

end LayoutS

end PQZcash.Hinoki.ZK
