module

public import PQZcash.Hinoki.ZK.KeyOpening

@[expose] public section

/-!
# The full-message opening of the key switch

This file is the key switch's full-message opening: the opening of the key switch authorization
in the full-message layout of the compact opening, where the data sit on the last words of the
`2 ^ 13`-word message and the final message has `2 ^ 6` words. This is the layout of the Rust at
the revision `8fd5d966` (`notes/rust-drift.md`, section 2). The Rust at `9e958c4c` uses the
trailing-zero layout instead, whose openings of the four Recovery keys are in `KeyOpening.lean`
(`notes/s-trailing-zero.md`, section 1). Whether the key switch moves to the placement S′ is not
decided, so its statements stay at this opening.

The statements of the `KeyOpeningSwitch*.lean` files and of `KeyProfilesSwitchDegree.lean` are
about the opening of this file, and so are the statements about the key switch in
`KeyOpeningRoom.lean`, `KeyOpeningRust.lean`, `KeyOpeningSites.lean`, `KeyOpeningHiding.lean`,
`KeyOpeningRom.lean`, `KeyOpeningRomPallas.lean` and `KeyProfilesRom.lean`.

## The opening

| Opening | Words | Final | Queries | DEEP counts | `C, H, m₁` | Region |
| --- | --- | --- | --- | --- | --- | --- |
| `KeyOpening.keySwitch` | `2 ^ 13` | 64 | 58, 33 | `5, 5, 5, 5`; `5, 5, 5` | 10, 6, 64 | 2048 |

It is a member of the family of `LayoutSFamily.lean`. The geometry is transcribed from the
production key of the Rust at `8fd5d966`, and no Lean statement ties it to the Rust.

## What is proved

* The numbers of pads and of disclosed values.
* `KeyOpening.keySwitch_fit`: the largest number of committed words that fits, `6144`.
-/

namespace PQZcash.Hinoki.ZK

open Disclosures

namespace Disclosures.Geometry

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

/-- An opening of the key switch discloses `1309` values after the two pins. -/
theorem keySwitch_laterCount : keySwitch.laterCount = 1309 := by decide

end Disclosures.Geometry

namespace LayoutS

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

/-- The placement of the key switch: blocks `0..9` cube, `10..15` home, `16..63` lane-pad. -/
def keySwitchS : Placement Geometry.keySwitch := Family.keySwitch.placement

namespace KeyOpening

/-- The opening of the key switch, `2 ^ 13` words. -/
def keySwitch : KeyOpening := Family.keySwitch.opening

/-- At the key switch the data fit if and only if there are at most `6144` committed words. -/
theorem keySwitch_fit (n : ℕ) : n + keySwitch.region ≤ keySwitch.words ↔ n ≤ 6144 := by
  change n + 128 * (10 + 6) ≤ 128 * 64 ↔ _
  omega

/-- The placement of the key switch has `1712` pads. -/
theorem keySwitch_card_padIdx : Fintype.card keySwitchS.PadIdx = 1712 :=
  Family.keySwitch.card_padIdx_eq

end KeyOpening

end LayoutS

end PQZcash.Hinoki.ZK
