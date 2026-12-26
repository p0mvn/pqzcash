module

public import PQZcash.Hinoki.ZK.RecoveryPolicyBits
public import PQZcash.Hinoki.ZK.KeyOpeningRust

@[expose] public section

/-!
# The schedule of the searches at a key opening, as sizes

`RecoverySites.lean` defines the layout `keyWorkChains` for a geometry, caps and the sites of
a step list, and proves what it needs from two predicates: `OpenSized`, on the sites of the
opening at a geometry, and `StepSites.Sized`, on the sites of the step list. This file proves
`OpenSized` at the geometries of `KeyOpening.lean` and records the sizes of the step lists of
the production keys.

## What is a reading and what is a size

At `2 ^ 15` words the sites of the step list are a table read off the Rust site by site
(`labelSites`, `recoverySteps`), at the revision `aebabca8`. At the other key openings **no
table of sites is given**. A step list is a parameter `T : StepSites` of the theorems, and a
key fixes only its sizes: `StepSites.Sized T r cb nc` with `cb.length` and `nc` the numbers of
`KeySizes`. So the schedule at `2 ^ 16` words, `2 ^ 17` words and the key switch is **not a
site-by-site reading of the Rust**: nothing here says in which order the searches and the
squeezes of a production proof come, nor in which transcript. The sites of the opening are
those of `openSites₁`, `openSites₂`, `openSites₃`, a reading of `pcs/beep/mod.rs` at
`aebabca8` that takes the geometry as a parameter.

The numbers of `KeySizes` are measurements of one honest proof per key at the revision `8fd5d966` of
the Rust (`notes/rust-drift.md`, section 2): the data words, the searches of the compact proof and
the searches of the circuit transcript. They are not derived from a key in this file.
`KeyProfiles.lean` has the measured profiles of the five keys, and `KeyProfilesRom.lean` proves
`StepSites.Sized` with these numbers for the sites `StepSites.ofProfile` of each profile. Review 9
(`notes/review9.md`) compared the order of those sites with one measured honest proof of the Rust
at `8fd5d966` for each key. They agree after two listed differences, by a script outside the Lean
and not by a theorem (`KeyProfilesRom.lean`, "What is fixed, and where it comes from").

## Results

* `recovery16_openSized`, `recovery17_openSized`, `keySwitch_openSized`: the sizes of the
  opening, by evaluation.
* `KeySizes` and its five values.
* `keyBlocks`: an upper bound on the blocks that an attempt reads from the transcript oracle,
  from sizes; and its value at each key with the cap `128` of the model
  (`joinSplit2_keyBlocks`, `orchardRecovery_keyBlocks`, `saplingRecovery_keyBlocks`,
  `joinSplit5_keyBlocks`, `keySwitch_keyBlocks`).
* `keyBlocks_mono`: `keyBlocks` grows with each number of searches and with the squeezes.
-/

namespace PQZcash.Hinoki.ZK

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures RustDecoder

/-! ## The sizes of the opening -/

/-- **The sizes of the opening at `2 ^ 16` words**, with the caps `64` and a wide challenge of
`64` blocks: `57`, `66` and `141` squeezes in the three stages, and 18 searches. -/
theorem recovery16_openSized : OpenSized Geometry.recovery16 64 64 64 57 66 141 where
  good := by decide +kernel
  samples₁ := by decide +kernel
  samples₂ := by decide +kernel
  samples₃ := by decide +kernel
  lead₁ := by decide +kernel
  lead₂ := by decide +kernel
  lead₃ := by decide +kernel
  searches := by decide +kernel
  sum₁ n := (recovery16_squeezes n).1
  sum₂ := (recovery16_squeezes 0).2.1
  sum₃ := (recovery16_squeezes 0).2.2.1
  width := (recovery16_squeezes 0).2.2.2

/-- **The sizes of the opening at `2 ^ 17` words**, with the caps `64` and a wide challenge of
`64` blocks: `59`, `66` and `143` squeezes in the three stages, and 18 searches. -/
theorem recovery17_openSized : OpenSized Geometry.recovery17 64 64 64 59 66 143 where
  good := by decide +kernel
  samples₁ := by decide +kernel
  samples₂ := by decide +kernel
  samples₃ := by decide +kernel
  lead₁ := by decide +kernel
  lead₂ := by decide +kernel
  lead₃ := by decide +kernel
  searches := by decide +kernel
  sum₁ n := (recovery17_squeezes n).1
  sum₂ := (recovery17_squeezes 0).2.1
  sum₃ := (recovery17_squeezes 0).2.2.1
  width := (recovery17_squeezes 0).2.2.2

/-- **The sizes of the opening of the key switch**, with the caps `128` and a wide challenge
of `128` blocks: `51`, `130` and `225` squeezes in the three stages, and 18 searches. -/
theorem keySwitch_openSized : OpenSized Geometry.keySwitch 128 128 128 51 130 225 where
  good := by decide +kernel
  samples₁ := by decide +kernel
  samples₂ := by decide +kernel
  samples₃ := by decide +kernel
  lead₁ := by decide +kernel
  lead₂ := by decide +kernel
  lead₃ := by decide +kernel
  searches := by decide +kernel
  sum₁ n := (keySwitch_squeezes n).1
  sum₂ := (keySwitch_squeezes 0).2.1
  sum₃ := (keySwitch_squeezes 0).2.2.1
  width := (keySwitch_squeezes 0).2.2.2

/-! ## The sizes of a key -/

/-- **The sizes of a key that the statements fix**: the number of data words of its witness,
the number of searches of the compact proof and the number of searches of the circuit
transcript of one proof. A profile is not part of it. -/
structure KeySizes where
  /-- The data words. -/
  dataWords : ℕ
  /-- The searches of the compact proof. -/
  compact : ℕ
  /-- The searches of the circuit transcript. -/
  circuit : ℕ

namespace KeySizes

/-- IronwoodJoinSplit with two inputs, `2 ^ 16` words: `32460` data words and `415` searches,
`357` of the compact proof, 18 of the opening and `40` of the circuit transcript. Measured at
`8fd5d966`. -/
def joinSplit2 : KeySizes := ⟨32460, 357, 40⟩

/-- OrchardRecovery, `2 ^ 16` words: `36581` data words and `428` searches, `369` of the
compact proof, 18 of the opening and `41` of the circuit transcript. Measured at
`8fd5d966`. -/
def orchardRecovery : KeySizes := ⟨36581, 369, 41⟩

/-- SaplingRecovery, `2 ^ 16` words: `51931` data words and `431` searches, `370` of the
compact proof, 18 of the opening and `43` of the circuit transcript. Measured at
`8fd5d966`. -/
def saplingRecovery : KeySizes := ⟨51931, 370, 43⟩

/-- IronwoodJoinSplit with five inputs, `2 ^ 17` words: `73449` data words and `456` searches,
`394` of the compact proof, 18 of the opening and `44` of the circuit transcript. Measured at
`8fd5d966`. -/
def joinSplit5 : KeySizes := ⟨73449, 394, 44⟩

/-- The key switch, `2 ^ 13` words: `3692` data words and `352` searches, `300` of the compact
proof, 18 of the opening and `34` of the circuit transcript. Measured at `8fd5d966`
(`notes/rust-drift.md`): `352 = 300 + 18 + 34`. -/
def keySwitch : KeySizes := ⟨3692, 300, 34⟩

end KeySizes

/-! ## The blocks of an attempt -/

/-- **An upper bound on the blocks that an attempt reads from the transcript oracle**, from
sizes: one block for each of its `n` squeezes, and `keySearchBlocks`, the lead blocks and the
blocks of the searches. It counts two lead blocks for every block of a stream, also for the
second block of a sample of 64 bytes, which has none. -/
def keyBlocks (ncb nc nb m : ℕ) (bb : ℕ → ℕ) (n : ℕ) : ℕ :=
  n + keySearchBlocks ncb nc nb m bb n

/-- `keyBlocks` grows with the number of searches of the compact proof, the number of searches
of the circuit transcript and the number of squeezes. -/
theorem keyBlocks_mono {ncb ncb' nc nc' n n' : ℕ} (nb m : ℕ) (bb : ℕ → ℕ) (h₁ : ncb ≤ ncb')
    (h₂ : nc ≤ nc') (h₃ : n ≤ n') :
    keyBlocks ncb nc nb m bb n ≤ keyBlocks ncb' nc' nb m bb n' := by
  have e₁ := Nat.mul_le_mul_right (1 + 2 ^ 16) h₁
  have e₂ := Nat.mul_le_mul_right (1 + 2 ^ 10 * m) h₂
  unfold keyBlocks keySearchBlocks
  omega

/-- The 18 searches of the opening at `2 ^ 16` words consume `257163282` blocks at the cap
`128` and the bits `recovery16Bits`. -/
theorem recovery16_beepBlocks :
    ((List.range 18).map fun i => 1 + 2 ^ recovery16Bits i * 128).sum = 257163282 := by
  decide +kernel

/-- The 18 searches of the opening at `2 ^ 17` words consume `441712658` blocks at the cap
`128` and the bits `recovery17Bits`. -/
theorem recovery17_beepBlocks :
    ((List.range 18).map fun i => 1 + 2 ^ recovery17Bits i * 128).sum = 441712658 := by
  decide +kernel

/-- The 18 searches of the opening of the key switch consume `10354706` blocks at the cap
`128` and the bits `keySwitchBits`. -/
theorem keySwitch_beepBlocks :
    ((List.range 18).map fun i => 1 + 2 ^ keySwitchBits i * 128).sum = 10354706 := by
  decide +kernel

/-- **An attempt at the sizes of IronwoodJoinSplit with two inputs reads at most
`3 * n + 285803789` blocks**, for `n` squeezes of the header reading and the step list (the
two binding points and the `264` squeezes of the opening are the `266`): the squeezes, two lead
blocks for each squeeze and each of the 40 searches of the circuit transcript, and
`285802911` blocks of the 415 searches at the cap `128`. -/
theorem joinSplit2_keyBlocks (n : ℕ) :
    keyBlocks 357 40 18 128 recovery16Bits (n + 266) = 3 * n + 285803789 := by
  have h := recovery16_beepBlocks
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 18).map fun i => 1 + 2 ^ recovery16Bits i * 128).sum = S at h ⊢
  subst h
  ring

/-- **An attempt at the sizes of OrchardRecovery reads at most `3 * n + 286721308` blocks**,
for `n` squeezes of the header reading and the step list; `286720428` are blocks of the
428 searches at the cap `128`. -/
theorem orchardRecovery_keyBlocks (n : ℕ) :
    keyBlocks 369 41 18 128 recovery16Bits (n + 266) = 3 * n + 286721308 := by
  have h := recovery16_beepBlocks
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 18).map fun i => 1 + 2 ^ recovery16Bits i * 128).sum = S at h ⊢
  subst h
  ring

/-- **An attempt at the sizes of SaplingRecovery reads at most `3 * n + 287048995` blocks**,
for `n` squeezes of the header reading and the step list; `287048111` are blocks of the
431 searches at the cap `128`. -/
theorem saplingRecovery_keyBlocks (n : ℕ) :
    keyBlocks 370 43 18 128 recovery16Bits (n + 266) = 3 * n + 287048995 := by
  have h := recovery16_beepBlocks
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 18).map fun i => 1 + 2 ^ recovery16Bits i * 128).sum = S at h ⊢
  subst h
  ring

/-- **An attempt at the sizes of IronwoodJoinSplit with five inputs reads at most
`3 * n + 473302346` blocks**, for `n` squeezes of the header reading and the step list (the
two binding points and the `268` squeezes of the opening are the `270`); `473301448` are
blocks of the 456 searches at the cap `128`. -/
theorem joinSplit5_keyBlocks (n : ℕ) :
    keyBlocks 394 44 18 128 recovery17Bits (n + 270) = 3 * n + 473302346 := by
  have h := recovery17_beepBlocks
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 18).map fun i => 1 + 2 ^ recovery17Bits i * 128).sum = S at h ⊢
  subst h
  ring

/-- **An attempt at the sizes of the key switch reads at most `3 * n + 34473580` blocks**, for
`n` squeezes of the header reading and the step list and the caps `128` of the loops of the
positions (the two binding points and the `406` squeezes of the opening are the `408`);
`34472288` are blocks of the 352 searches at the cap `128`. -/
theorem keySwitch_keyBlocks (n : ℕ) :
    keyBlocks 300 34 18 128 keySwitchBits (n + 408) = 3 * n + 34473580 := by
  have h := keySwitch_beepBlocks
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 18).map fun i => 1 + 2 ^ keySwitchBits i * 128).sum = S at h ⊢
  subst h
  ring

end Recovery

end PQZcash.Hinoki.ZK
