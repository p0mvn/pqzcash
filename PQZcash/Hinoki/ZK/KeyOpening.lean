module

public import PQZcash.Hinoki.ZK.LayoutSFamily
public import PQZcash.Hinoki.ZK.RecoveryS
public import PQZcash.Hinoki.ZK.CompactS

@[expose] public section

/-!
# The opening of a key: a geometry, a placement and where the data sit

The statements about the compact opening take a geometry `G`, a placement `S` and a data
layout `D`. `RecoveryS.lean` gives them at one size, `2 ^ 15` words. A `KeyOpening` holds what
a key fixes: the geometry, the placement, the number of words of the model, the number of
words before the data, and the data layout of every tail of the words. `KeyOpening.dataOf`
places `n` committed words on the last `n` words of the model, under one inequality:
`n + region ≤ words`.

## The trailing-zero layout and the prefix model

The Rust at `9e958c4c` and at `9193b6fe` lays the message of `2 ^ n` words out in three parts
(`notes/s-trailing-zero.md`, section 1): a region of `PAD_WORDS` pads (2048 at `9e958c4c`, 3072
at `9193b6fe`), then the data rounded up to whole blocks of 128 words, then zeros. The first two
parts are the *occupied prefix*, of `E` words; `E / 128` is the number of occupied blocks. The
prover refuses a message that is not zero after `E`, sends the first `E / 128` words of the final
message, and the verifier pads them with zeros.

The openings below model the occupied prefix only (the *prefix model*,
`notes/s-trailing-zero.md`, section 5.1):

* `finalWords` is `E / 128`. It is both the length of the final message of the model and the
  number of final words the Rust sends. It is not the domain `2 ^ (n - 7)` of the Rust's final
  polynomial.
* `Words B G`, the words of the model, are the `128 * finalWords = E` occupied words. The
  zero words after them are public and outside the model. `TailZero.lean` shows that they need
  no cover: coverage on the message extended by zeros is coverage on the prefix for the
  observations read on extended words. `TailZeroRows.lean` shows that these are the
  observations of the model, with zero final rows after the model's.
* `region` is the pad region of the placement S′ and `words` is `E`, so `dataOf` puts the data
  on the last words of the prefix, at the Rust's `data_start = message_end - data_words`.

So every result at these openings is about the prefix model. `TailZero.lean` proves that the
message and the final message are the zero extensions of the model's, `TailZeroRows.lean` that
the disclosures of the message, read on extended words, are the model's, and
`TailZeroHiding.lean` hiding of one attempt on the message. That the Rust's prover commits to the
zero extension of the model's words is a reading of `compact_mask.rs`. No published Rust
revision implements S′; a local branch does.

An opening therefore serves one key: `E` depends on the data words through `⌈n / 128⌉`, and the
queries depend on `E` through the code dimension (`RecoveryPolicyBits.lean`). The occupancy
theorems say exactly which data lengths an opening serves.

## The openings

| Opening | Words `E` | Final | Queries | DEEP counts | `C, H, m₁` | Region | Pads | Later |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `recovery15` | 32768 | 256 | 37, 28 | `6,6,5,5`; `5,5,5` | 8, 8, 80 | 2048 | | |
| `joinSplit2` | 33024 | 258 | 32, 25 | `6,6,6,5`; `5,5,5` | 8, 8, 80 | 2048 | 1778 | 1037 |
| `orchardRecovery` | 36608 | 286 | 33, 26 | `6,6,6,5`; `5,5,5` | 8, 8, 80 | 2048 | 1806 | 1088 |
| `saplingRecovery` | 54016 | 422 | 36, 27 | `6,6,6,5`; `5,5,5` | 8, 8, 80 | 2048 | 1942 | 1279 |
| `joinSplit5` | 71552 | 559 | 33, 26 | `6,6,6,6`; `6,5,5` | 8, 9, 80 | 2176 | 2079 | 1365 |
| key switch | 6784 | 53 | 54, 32 | `5,5,5,5`; `5,5,5` | none | | | 1227 |

`KeyOpening.recovery15` is the designed `recoveryS` with `recoveryData`, unchanged; every word
of its message is occupied. The other four are members of the family of `LayoutSFamily.lean`,
the placement S′ of the note.

**Where the numbers come from.** The data words of the keys, 30916, 34525, 51931, 69332 and
3692, were measured by the key probe of `notes/key-profiles-tz.md` at `9e958c4c`, and are the
same at `9193b6fe` (`notes/key-profiles-3072.md`). The region of S′ is 16 blocks, 2048 words, at
the three keys of `2 ^ 16` words and 17 blocks at IronwoodJoinSplit with five inputs; it does
not follow the Rust's `PAD_WORDS` (`notes/s-3072.md`, section 0).

* At `9e958c4c`, where `PAD_WORDS` is 2048, `E` at the three keys of `2 ^ 16` words is the
  seeded `message_end`, and their queries, DEEP counts, final words sent and disclosures
  (`view_count - 2`) were measured by the probe of `notes/key-profiles-tz.md`. At
  IronwoodJoinSplit with five inputs `E` is 128 words more than the seeded 71424; its queries
  and DEEP counts were computed with an integer transcription of `Policy::security`, and equal
  the probe's at 71424.
* At `9193b6fe`, where `PAD_WORDS` is 3072, the seeded `message_end` is 1024 words more than
  `E` at the three keys of `2 ^ 16` words, and S′ is the smaller opening: 8 final words fewer at
  each, 7 at IronwoodJoinSplit with five inputs, and one level-1 query fewer at SaplingRecovery
  (27, not 28) (`notes/s-3072.md`, section 0).
* The key switch keeps its seeded opening. Its row of the table is the seeded key switch at
  `9193b6fe`, measured by the probe of `notes/key-profiles-3072.md`, which ran on a local branch
  of the Rust on top of `9193b6fe` whose relations and policies are those of `9193b6fe`.

No Lean statement ties the geometries to the Rust.

**The region at `2 ^ 17` is not decided.** With a region of 16 blocks, IronwoodJoinSplit with
five inputs has 990 copied pads for 960 home slots. `joinSplit5` takes the least region that
fits, 17 blocks (rule (A) of `notes/s-trailing-zero.md`, section 2.1, decision D1).

**The key switch has a geometry and no placement.** Whether the key switch moves to S′ is not
decided. `Geometry.keySwitchTz` describes what its seeded opening at `9193b6fe` discloses; no
game uses it. With its 53 occupied blocks the first round of level 1 has 196 disclosures in 212
dimensions (`notes/s-3072.md`, section 0); with the 45 blocks of `9e958c4c` it has more
disclosures than dimensions (`notes/s-trailing-zero.md`, section 2.3).

Every statement about the key switch is at its opening in the full-message layout of `8fd5d966`
(`KeyOpeningFull.lean`: 64 final words, 58 and 33 queries), with the bits `keySwitchBitsList`
of that revision. The row `key switch` of the table above is `Geometry.keySwitchTz`.

## What is proved

* `KeyOpening.dataOf`; `KeyOpening.fit_of_occupied` and `KeyOpening.dataStart_of_occupied`:
  under the occupancy equation the data fit, and they start in the block after the region.
* Per opening: the occupancy (`joinSplit2_occupied`, …: the data lengths it serves), the
  numbers of pads and of disclosed values; for `Geometry.keySwitchTz`, `keySwitchTz_occupied` and
  `keySwitchTz_laterCount`.

This file says nothing about hiding or about how often the public check passes.
-/

namespace PQZcash.Hinoki.ZK

open Disclosures

namespace Disclosures.Geometry

/-- The geometry of IronwoodJoinSplit with two inputs, `2 ^ 16` words: 16 and 8 lanes, 258
final words (the occupied blocks), DEEP counts `6, 6, 6, 5` and `5, 5, 5`, 32 and 25 queries. -/
def joinSplit2 : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 258
  deep₀ := ![6, 6, 6, 5]
  deep₁ := ![5, 5, 5]
  queries₀ := 32
  queries₁ := 25
  pins := 2
  switchPins := 2

/-- The geometry of OrchardRecovery, `2 ^ 16` words: 286 final words (the occupied blocks), DEEP
counts `6, 6, 6, 5` and `5, 5, 5`, 33 and 26 queries. -/
def orchardRecovery : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 286
  deep₀ := ![6, 6, 6, 5]
  deep₁ := ![5, 5, 5]
  queries₀ := 33
  queries₁ := 26
  pins := 2
  switchPins := 2

/-- The geometry of SaplingRecovery, `2 ^ 16` words: 422 final words (the occupied blocks), DEEP
counts `6, 6, 6, 5` and `5, 5, 5`, 36 and 27 queries. -/
def saplingRecovery : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 422
  deep₀ := ![6, 6, 6, 5]
  deep₁ := ![5, 5, 5]
  queries₀ := 36
  queries₁ := 27
  pins := 2
  switchPins := 2

/-- The geometry of IronwoodJoinSplit with five inputs under S′, `2 ^ 17` words: 559 final words
(the occupied blocks with a region of 17 blocks), DEEP counts `6, 6, 6, 6` and `6, 5, 5`, 33
and 26 queries. -/
def joinSplit5 : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 559
  deep₀ := ![6, 6, 6, 6]
  deep₁ := ![6, 5, 5]
  queries₀ := 33
  queries₁ := 26
  pins := 2
  switchPins := 2

/-- The geometry of the key switch at `9193b6fe`, with its seeded opening and the trailing-zero
layout, `2 ^ 13` words: 53 final words (the occupied blocks), DEEP counts `5, 5, 5, 5` and
`5, 5, 5`, 54 and 32 queries, as the probe of `notes/key-profiles-3072.md` measured (on a local
branch of the Rust on top of `9193b6fe`, whose policies are those of `9193b6fe`) and the Rust's
test `authorization_degree_bound_uses_complete_final_fold_blocks` pins
(`pcs/beep/mod.rs:1874-1887`). No game uses it: the statements about the key switch are at
`Geometry.keySwitch` of `KeyOpeningFull.lean`, the full-message geometry of `8fd5d966`. -/
def keySwitchTz : Geometry where
  lanes₀ := 4
  lanes₁ := 3
  finalWords := 53
  deep₀ := ![5, 5, 5, 5]
  deep₁ := ![5, 5, 5]
  queries₀ := 54
  queries₁ := 32
  pins := 2
  switchPins := 2

/-- An opening of IronwoodJoinSplit with two inputs discloses `1037` values after the two pins:
the Rust's `view_count` 1039 less the two binding samples. -/
theorem joinSplit2_laterCount : joinSplit2.laterCount = 1037 := by decide

/-- An opening of OrchardRecovery discloses `1088` values after the two pins (`view_count`
1090). -/
theorem orchardRecovery_laterCount : orchardRecovery.laterCount = 1088 := by decide

/-- An opening of SaplingRecovery discloses `1279` values after the two pins (`view_count`
1281). -/
theorem saplingRecovery_laterCount : saplingRecovery.laterCount = 1279 := by decide

/-- An opening of IronwoodJoinSplit with five inputs under S′ discloses `1365` values after the
two pins: one final word more than the Rust's seeded key, whose `view_count` is 1366. -/
theorem joinSplit5_laterCount : joinSplit5.laterCount = 1365 := by decide

/-- An opening of the key switch at `9193b6fe` discloses `1227` values after the two pins
(`view_count` 1229). -/
theorem keySwitchTz_laterCount : keySwitchTz.laterCount = 1227 := by decide

end Disclosures.Geometry

namespace LayoutS

/-- The opening of a key: a geometry, a placement, the number `words` of words of the model, the
number `region` of words before the data, and for each `start` between them the layout of the
words from `start` on as data. -/
structure KeyOpening where
  /-- The geometry. -/
  G : Geometry
  /-- The placement of the pads. -/
  S : Placement G
  /-- The number of words of the model: the occupied prefix of the message, after which every
  word of the message is zero. For `recovery15` it is the whole message. -/
  words : ℕ
  /-- The number of words before the first word that may hold data. -/
  region : ℕ
  /-- The words from `start` on, as data. -/
  tail : ∀ start, region ≤ start → start ≤ words → DataLayout S (Fin (words - start))

namespace KeyOpening

variable {ι : Type*}

/-- The layout of `n` committed words on the last `n` words of the model: the word that `e`
numbers `i` is at the word `words - n + i`. It needs `n + region ≤ words`. When the words of the
opening are the occupied prefix of the `n` data words (`fit_of_occupied`), the first data word
is the Rust's `data_start = message_end - data_words`. -/
def dataOf (O : KeyOpening) {n : ℕ} (e : ι ≃ Fin n) (h : n + O.region ≤ O.words) :
    DataLayout O.S ι :=
  (O.tail (O.words - n) (by omega) (by omega)).comap (fun d => (e d).cast (by omega))
    fun _ _ h => e.injective (Fin.cast_injective _ h)

/-- If the region and the `n` data words rounded up to blocks of 128 make the words of an
opening, the data fit. The hypothesis is the occupancy equation of the trailing-zero layout,
`message_end = words`; the conclusion is the hypothesis of `dataOf`. -/
theorem fit_of_occupied (O : KeyOpening) {n : ℕ}
    (h : O.region + 128 * ((n + 127) / 128) = O.words) : n + O.region ≤ O.words := by
  omega

/-- Under the occupancy equation the data start in the first block after the region: at most
127 words of the model lie between the region and the data, as in the Rust, where those words
are mask-only. -/
theorem dataStart_of_occupied (O : KeyOpening) {n : ℕ}
    (h : O.region + 128 * ((n + 127) / 128) = O.words) :
    O.region ≤ O.words - n ∧ O.words - n < O.region + 128 := by
  omega

/-- The opening at `2 ^ 15` words: the placement `recoveryS` and the layout `recoveryData`. -/
def recovery15 : KeyOpening where
  G := Geometry.recovery
  S := recoveryS
  words := 32768
  region := 2048
  tail := recoveryData

/-- At `2 ^ 15` words the data fit if and only if there are at most `30720` committed words. -/
theorem recovery15_fit (n : ℕ) : n + recovery15.region ≤ recovery15.words ↔ n ≤ 30720 := by
  change n + 2048 ≤ 32768 ↔ _
  omega

end KeyOpening

/-- The opening of a member of the family: its placement, `128` words for each final word, and
the cube and home blocks before the data. -/
def Family.opening {G : Geometry} (A : Family G) : KeyOpening where
  G := G
  S := A.placement
  words := A.words
  region := A.region
  tail := A.data

/-! ## The members of S′ at the four Recovery keys -/

/-- The member of S′ at IronwoodJoinSplit with two inputs: 8 cube blocks, 8 home blocks,
lane-pad blocks up to block 80, block-pad blocks up to the last occupied block 257. -/
def Family.joinSplit2 : Family Geometry.joinSplit2 where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 8
  home := 8
  laneEnd := 80
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The member of S′ at OrchardRecovery: 8 cube blocks, 8 home blocks, lane-pad blocks up to
block 80. -/
def Family.orchardRecovery : Family Geometry.orchardRecovery where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 8
  home := 8
  laneEnd := 80
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The member of S′ at SaplingRecovery: 8 cube blocks, 8 home blocks, lane-pad blocks up to
block 80. -/
def Family.saplingRecovery : Family Geometry.saplingRecovery where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 8
  home := 8
  laneEnd := 80
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The member of S′ at IronwoodJoinSplit with five inputs: 8 cube blocks, 9 home blocks,
lane-pad blocks up to block 80. Its region of 17 blocks is not a decision of the designers;
see the module docstring. -/
def Family.joinSplit5 : Family Geometry.joinSplit5 where
  lanes₀ := rfl
  lanes₁ := rfl
  cube := 8
  home := 9
  laneEnd := 80
  cube_home_le := by decide
  laneEnd_le := by decide
  slots := by decide

/-- The placement S′ at IronwoodJoinSplit with two inputs: blocks `0..7` cube, `8..15` home,
`16..79` lane-pad, `80..257` block-pad. -/
def joinSplit2S : Placement Geometry.joinSplit2 := Family.joinSplit2.placement

/-- The placement S′ at OrchardRecovery: blocks `0..7` cube, `8..15` home, `16..79` lane-pad,
`80..285` block-pad. -/
def orchardRecoveryS : Placement Geometry.orchardRecovery := Family.orchardRecovery.placement

/-- The placement S′ at SaplingRecovery: blocks `0..7` cube, `8..15` home, `16..79` lane-pad,
`80..421` block-pad. -/
def saplingRecoveryS : Placement Geometry.saplingRecovery := Family.saplingRecovery.placement

/-- The placement S′ at IronwoodJoinSplit with five inputs: blocks `0..7` cube, `8..16` home,
`17..79` lane-pad, `80..558` block-pad. -/
def joinSplit5S : Placement Geometry.joinSplit5 := Family.joinSplit5.placement

namespace KeyOpening

/-- The opening of IronwoodJoinSplit with two inputs: 33024 occupied words, region 2048. -/
def joinSplit2 : KeyOpening := Family.joinSplit2.opening

/-- The opening of OrchardRecovery: 36608 occupied words, region 2048. -/
def orchardRecovery : KeyOpening := Family.orchardRecovery.opening

/-- The opening of SaplingRecovery: 54016 occupied words, region 2048. -/
def saplingRecovery : KeyOpening := Family.saplingRecovery.opening

/-- The opening of IronwoodJoinSplit with five inputs: 71552 occupied words, region 2176. The
region is not decided; see the module docstring. -/
def joinSplit5 : KeyOpening := Family.joinSplit5.opening

/-- **The opening of IronwoodJoinSplit with two inputs serves exactly the data of 30849 to 30976
words**: for these, and only these, the region and the data rounded up to blocks of 128 occupy
its 258 blocks. The measured 30916 data words are in this range. -/
theorem joinSplit2_occupied (n : ℕ) :
    joinSplit2.region + 128 * ((n + 127) / 128) = joinSplit2.words ↔ 30848 < n ∧ n ≤ 30976 := by
  change 128 * (8 + 8) + 128 * ((n + 127) / 128) = 128 * 258 ↔ _
  omega

/-- **The opening of OrchardRecovery serves exactly the data of 34433 to 34560 words**, which
occupy its 286 blocks. The measured 34525 data words are in this range. -/
theorem orchardRecovery_occupied (n : ℕ) :
    orchardRecovery.region + 128 * ((n + 127) / 128) = orchardRecovery.words ↔
      34432 < n ∧ n ≤ 34560 := by
  change 128 * (8 + 8) + 128 * ((n + 127) / 128) = 128 * 286 ↔ _
  omega

/-- **The opening of SaplingRecovery serves exactly the data of 51841 to 51968 words**, which
occupy its 422 blocks. The measured 51931 data words are in this range. -/
theorem saplingRecovery_occupied (n : ℕ) :
    saplingRecovery.region + 128 * ((n + 127) / 128) = saplingRecovery.words ↔
      51840 < n ∧ n ≤ 51968 := by
  change 128 * (8 + 8) + 128 * ((n + 127) / 128) = 128 * 422 ↔ _
  omega

/-- **The opening of IronwoodJoinSplit with five inputs serves exactly the data of 69249 to
69376 words**, which with its region of 17 blocks occupy its 559 blocks. The measured 69332
data words are in this range. -/
theorem joinSplit5_occupied (n : ℕ) :
    joinSplit5.region + 128 * ((n + 127) / 128) = joinSplit5.words ↔ 69248 < n ∧ n ≤ 69376 := by
  change 128 * (8 + 9) + 128 * ((n + 127) / 128) = 128 * 559 ↔ _
  omega

/-- **The trailing-zero geometry of the key switch, `Geometry.keySwitchTz`, serves exactly the data
of 3585 to 3712 words**: the Rust's `PAD_WORDS` of 3072 at `9193b6fe` and the data rounded up to
blocks of 128 make its `128 * 53 = 6784` words, the Rust's `message_end`
(`pcs/beep/compact_mask.rs:52-54`). Its 3692 data words are in this range. -/
theorem keySwitchTz_occupied (n : ℕ) :
    3072 + 128 * ((n + 127) / 128) = 128 * Geometry.keySwitchTz.finalWords ↔
      3584 < n ∧ n ≤ 3712 := by
  change 3072 + 128 * ((n + 127) / 128) = 128 * 53 ↔ _
  omega

/-- The placement S′ at IronwoodJoinSplit with two inputs has `1778` pads. -/
theorem joinSplit2_card_padIdx : Fintype.card joinSplit2S.PadIdx = 1778 :=
  Family.joinSplit2.card_padIdx_eq

/-- The placement S′ at OrchardRecovery has `1806` pads. -/
theorem orchardRecovery_card_padIdx : Fintype.card orchardRecoveryS.PadIdx = 1806 :=
  Family.orchardRecovery.card_padIdx_eq

/-- The placement S′ at SaplingRecovery has `1942` pads. -/
theorem saplingRecovery_card_padIdx : Fintype.card saplingRecoveryS.PadIdx = 1942 :=
  Family.saplingRecovery.card_padIdx_eq

/-- The placement S′ at IronwoodJoinSplit with five inputs has `2079` pads. -/
theorem joinSplit5_card_padIdx : Fintype.card joinSplit5S.PadIdx = 2079 :=
  Family.joinSplit5.card_padIdx_eq

end KeyOpening

end LayoutS

end PQZcash.Hinoki.ZK
