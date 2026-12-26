module

public import PQZcash.Hinoki.ZK.KeyOpeningRom
public import PQZcash.Hinoki.ZK.KeyOpeningComplete
public import PQZcash.Hinoki.ZK.RecoveryComplete
public import PQZcash.Hinoki.ZK.RecoveryAtWorkComplete

@[expose] public section

/-!
# Completeness of the retry policy of the hashed prover, for the opening of any key

`KeyOpeningRom.lean` proves that the real game and the simulated game at a key opening are
close. That statement holds also for a prover that never publishes. This file bounds the
probability that the real game publishes nothing, at `2 ^ 16` and `2 ^ 17` words.

This is statement 2 of three that are kept apart: completeness of the retry policy. It is not
hiding given the check (`KeyOpeningHiding.lean`), and the zero-knowledge statement
(`KeyOpeningRom.lean`) enters only as the term `1 / 2 ^ 149`.

## The check is the check of the designed prover

`KeyOpeningComplete.lean` bounds the failure of the pruned check `Prune.goodCheckPruned`
alone. An attempt of the designed prover also rejects a zero fold challenge or batching
scalar (`CompactS.zeroBad`). The bounds of this file are for `Decoder.good`, which is both:
they have the term `h0ExtraCount G / 2 ^ 128`, `87 / 2 ^ 128` at `2 ^ 16` words and
`89 / 2 ^ 128` at `2 ^ 17` (`Prune.goodCheckPruned_h0_fail_pins_prob_le`).

## For every geometry, placement, layout and profile

* `stepStopBound`, `rustDecoder_stepStop_prob_le`: the step list of a profile stops with
  probability at most its number of sacrifices times the probability of a zero challenge.
* `key_attempt_fail_prob_le`: one attempt fails with probability at most the sum of the terms
  of the pin solve, the headers in `HeaderBad`, the pruned check (a hypothesis `hpins`), the
  zero-coin rule, the caps of the loops of the positions and the stops.
* `key_sim_attempt_fail_prob_le`: the same for the simulator with the searches of
  `keyWorkChains`, plus `cbits.length / 2 ^ 184 + (nb + nc) / 2 ^ cap` for the caps.
* `key_rom_exhaustion_prob_le`: the real game publishes nothing with probability at most
  `pfail ^ c + ε`, from the two other statements.

## At a size

| | `2 ^ 16` words | `2 ^ 17` words |
| --- | --- | --- |
| one attempt, no hypothesis on the positions | `186 / 10 ^ 6 + rest` | `47 / 10 ^ 6 + rest` |
| one attempt, **conditional** | `106 / 10 ^ 12 + rest` | `14 / 10 ^ 12 + rest` |
| `rest` | at most `10 ^ -30` | at most `10 ^ -30` |
| no proof, `c` attempts, no hypothesis | `(187 / 10 ^ 6) ^ c + ε` | `(48 / 10 ^ 6) ^ c + ε` |
| no proof, `c` attempts, **conditional** | `(107 / 10 ^ 12) ^ c + ε` | `(15 / 10 ^ 12) ^ c + ε` |

Here `rest` is `recovery16AttemptRest p` or `recovery17AttemptRest p`, `ε = 1 / 2 ^ 149`, and
conditional means under `CoinFreeIndepPruned` at that size.

The theorems are `recovery16_attempt_fail_tier2_prob_le`,
`recovery16_attempt_fail_indep_prob_le`, `recovery16_rom_exhaustion_tier2_prob_le`,
`recovery16_rom_exhaustion_indep_prob_le`, and the same with `recovery17_`. The rows without
a hypothesis rest on the bounds of `PruneStructAny.lean`; they are proved upper bounds, not
the rate of the check, which was not measured at these sizes.

**The conditional rows are kept apart, in theorems whose names end in `_indep_prob_le` and
whose docstrings begin with CONDITIONAL.** `Prune.CoinFreeIndepPruned` is a hypothesis about
the basis, the placement and the positions. It is not proved at any size. At `2 ^ 15` words
there is numerical evidence, which is not a proof; at `2 ^ 16` and `2 ^ 17` words none was
collected, and the count of blocks `5` is taken over from `2 ^ 15` words without a check.

**The region of 2560 words of the opening of `2 ^ 17` words is NOT decided by the
designers.** The statements with `recovery17_` are about the placement `recovery17S`.

The sections at `2 ^ 16` and `2 ^ 17` words are written out in full and maintained by hand; they
differ only in the numerals of each size.

## What is hypothesis

The profile `p` is a parameter. `TF` (the facts on the steps of the clear prover) and `hT`
(the sizes of the sites of the step list) are hypotheses, as in `KeyOpeningRom.lean`; so are
`hsp`, `hsf` (at most `2 ^ 16` sacrifices of each kind in the step list of `p`), `hcbits` (a
search of the compact proof has at most 9 bits) and the base field (`q` elements,
`2 ^ 128 ≤ q ≤ 2 ^ 256`). The numbers hold for at most `2 ^ 10` attempts, `2 ^ 64` queries
before the proof, at most `370` and `43` searches (`394` and `44` at `2 ^ 17`) and at most
`2 ^ 16` samples of the header reading and the step list.

## The 9 bits of a search

The hypothesis `hcbits` is a property of the five production keys measured at `8fd5d966`, not a
rule of the Rust: key validation admits searches of the compact proof of up to 11 bits
(`hinoki/src/pcs/mod.rs:472-475`). The term `cbits.length / 2 ^ 184` is proved for at most 9 bits
only, so the theorems of this file with `hcbits` do not cover a key with a wider search.

## What is not shown

* **Nothing for the key switch in this file.** `GoodProb.CheckRoom` fails at its opening
  (`keySwitch_not_checkRoom`), so the bounds on the positions used here do not apply. A bound
  on the positions there is proved by another count (`KeyOpeningSwitchDegree.lean`, `7 / 25`),
  and the chain of this file there is in `KeyOpeningSwitchRom.lean`, with that bound as a
  hypothesis, and in `KeyOpeningSwitchDegree.lean`, without it.
* That the term `1 / 2 ^ 149` is needed: it is the distance of the zero-knowledge statement.
* The prover of the Rust. The caps of the searches and of the loops are of the model, and the
  pivots `recovery16Piv`, `recovery17Piv` are a choice of this development.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace RustDecoder

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Recovery Checks
  NovelCoins GoodProb Prune PositionsLoop
open scoped ENNReal

/-! ## The stops of the step list, for every profile -/

/-- **The bound on the stops of the step list of a profile**: the number of its sacrifices
with a challenge of the Pallas base field times `1 / 2 ^ 128 + 1 / 2 ^ 258`, plus the number
of its sacrifices with a challenge of `F128` times `1 / 2 ^ 128`. At the profile of Recovery
the two numbers are `1` and `18` (`recovery_stopCounts`). -/
noncomputable def stepStopBound (p : Profile) : ℝ≥0∞ :=
  (pallasStopCount p : ℝ≥0∞) * (1 / 2 ^ 128 + 1 / 2 ^ 258) +
    (f128StopCount p : ℝ≥0∞) * (1 / 2 ^ 128)

section Attempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd Why : Type} {header : Stmt → HC → Hd} {G : Geometry}
  {S : Placement G} (R : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) {p : Profile}
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))

local notation "ℰ" => rustDecoder (Fp := Fp) R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

/-- **The step list of one attempt of the designed prover stops with probability at most
`stepStopBound p`, for every profile.** For the decoder of the Rust and any geometry,
placement, layout, pivots and header reading. It is a union bound over the sacrifices of the
step list (`stepStopProb_le`). Conditions: `Fp` has characteristic `q` and `q` elements, with
`2 ^ 128 ≤ q ≤ 2 ^ 256`. This is completeness of the retry policy of the designed prover. -/
theorem rustDecoder_stepStop_prob_le (piv : Fin G.pins → S.PadIdx) (q : ℕ) [NeZero q]
    [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    (x : Stmt) :
    stepStopProb (replay (Why := Why) P header) (ℰ).laws D (ℰ).frame piv
        (uniform (Fin G.groups → Fin k → Block)) ((ℰ).good (Why := Why) D) x ≤
      stepStopBound p := by
  refine (stepStopProb_le (Why := Why) P (ℰ).laws D (ℰ).frame piv _ _ x).trans ?_
  rw [rustDecoder_f128Zero, rustDecoder_pallasZero]
  unfold stepStopBound
  gcongr
  exact castLaw_zero_le_of_card q hK hlo hhi

/-- **One attempt of the designed prover fails with probability at most the sum of five
terms, for every geometry, placement, layout and profile.** `romFailProb`, the probability
that one simulated attempt keeps nothing, is the sum of the probabilities of a failed pin
solve, a failed public check and a public stop of the step list. The check is that of the
designed prover, `Decoder.good`: the pruned check and the reject of a zero coin. The terms:

* `pairCount pins / 2 ^ 128` for the pin solve on the pivots `cubePiv S cb`;
* `(pins ^ 2 + 1 + pins · 2 ^ h₁) / 2 ^ 128` for the headers with binding points in
  `HeaderBad`;
* `ε`, a bound on the failure of the pruned check alone for one header (`hpins`), and
  `h0ExtraCount G / 2 ^ 128` for a zero among the coins that only the zero-coin rule tests;
* `δ₀ + δ₁`, bounds on the two loops of the positions at their caps (`hδ₀`, `hδ₁`);
* `stepStopBound p` for the stops of the step list.

Conditions: `hcb`, the cube block of the pivots is the first final index; `hp`, the binding
points are at most `2 ^ lanes₀`; `hz`, the binding points of the header of uniform blocks are
uniform; `hk`, a wide challenge holds every group; `hh₁`, `hh₂`, a level has at most `2 ^ 64`
positions; the base field, `hK`, `hlo`, `hhi`. `hpins` is a hypothesis here and is proved at
`2 ^ 16` and `2 ^ 17` words in `KeyOpeningComplete.lean`. This is completeness of the retry
policy of the designed prover, not hiding. -/
theorem key_attempt_fail_prob_le (cb : Fin S.cubeBlocks) (hcb : (S.blk (.inl cb) : ℕ) = 0)
    (hp : G.pins ≤ 2 ^ G.lanes₀) (i₀ i₁ : Fin G.pins) (hi : i₀ ≠ i₁) (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin G.pins → F128))
    (hk : ∀ g, groupWidth G K₀ K₁ g ≤ k) (hh₁ : h₁ ≤ 64) (hh₂ : h₂ ≤ 64) {δ₀ δ₁ ε : ℝ≥0∞}
    (hδ₀ : capBound (2 ^ h₁) G.queries₀ K₀ ≤ δ₀) (hδ₁ : capBound (2 ^ h₂) G.queries₁ K₁ ≤ δ₁)
    (hpins : ∀ hd pub, ¬ HeaderBad Novel.beta128 (2 ^ h₁) G.lanes₀ i₀ i₁ (R.z hd) →
      (coinLawPins Novel.beta128 (2 ^ h₁) (2 ^ h₂) hq₀ hq₁ (R.z hd)).toOuterMeasure
        {raw | Prune.goodCheckPruned S (novelCoins Novel.beta128 raw)
          (D.extend ((replay (Why := Why) P header).query pub)) = false} ≤ ε)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P) ℰ Why D (cubePiv S cb) x ≤
      (pairCount G.pins : ℝ≥0∞) / 2 ^ 128 +
        (((G.pins * G.pins + 1 + G.pins * 2 ^ h₁ : ℕ) : ℝ≥0∞) / 2 ^ 128 +
          (ε + (h0ExtraCount G : ℝ≥0∞) / 2 ^ 128) + (δ₀ + δ₁)) + stepStopBound p := by
  rw [romFailProb, doneFailProb_eq_split]
  exact add_le_add
    (add_le_add
      (cubePiv_pinFail_prob_le (Fp := Fp) (P := P) (Why := Why) R fq2 Novel.beta128 k h₁ h₂ K₀
        K₁ hq₀ hq₁ D cb hcb hp x hz)
      ((ℰ).good_fail_close_prob_le D (cubePiv S cb) x Novel.beta128 (2 ^ h₁) (2 ^ h₂) hq₀ hq₁
        i₀ i₁ hi R.z (rustDecoder_hzlaw R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p x hz)
        (rustDecoder_hdec_of_capBound R fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p hk hh₁ hh₂
          hδ₀ hδ₁) hpins))
    (rustDecoder_stepStop_prob_le (Why := Why) R fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ D (cubePiv S cb) q
      hK hlo hhi x)

end Attempt

end RustDecoder

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune PositionsLoop
open scoped ENNReal

/-- The terms of the failure of one attempt, with the term of the positions first. -/
theorem attempt_terms_comm (a b pS c d e f : ℝ≥0∞) :
    a + (b + (pS + c + d) + e) + f = pS + (a + (b + (c + d) + e) + f) := by
  ring

/-! ## The simulator with searches and the exhaustion, for every opening -/

section Generic

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "ℰ" =>
  rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝔏" => keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt hdr hdrO₁ hdrO₂ frame

set_option quotPrecheck false in
local notation "𝔚₁" => stage₁ G K₀ K₁ (R₀.withPoints.nh + (ℰ).np)

local notation "𝔚₂" => stage₂ G K₀

local notation "𝔚₃" => stage₃ G K₀ K₁

set_option quotPrecheck false in
local notation "𝔍₁" => searchBlocks (𝔏).st₁.steps

set_option quotPrecheck false in
local notation "𝔍₂" => searchBlocks (𝔏).st₂.steps

set_option quotPrecheck false in
local notation "𝔍₃" => searchBlocks (𝔏).st₃.steps

/-- **One attempt of the simulator with the searches of a key opening returns no view with
probability at most `pA + cbits.length / 2 ^ 184 + (nb + nc) / 2 ^ cap`**, for a bound `pA` on
the failure of an attempt without searches (`hA`), `nb = 2 lanes₀ + 2 lanes₁ + 4` searches of
the opening and `nc` of the circuit transcript. The probability is over the uniform randomness
of `workSimView₃`. `cbits.length / 2 ^ 184` is for the cap `2 ^ 16` of the Rust on the
searches of the compact proof, and `(nb + nc) / 2 ^ cap` for the caps of the model on the
others (`search_overflow_prob_le`).

Conditions: `hO`, `hT`, the sizes of the opening and of the sites of the step list; `hcbits`,
a search of the compact proof has at most 9 bits, which holds for the measured production keys
and is not a rule of the Rust (see the module docstring); `hbb`, a search of the opening has at
most 64 bits. This is completeness of an attempt of the designed prover with the caps of the
model, not hiding. -/
theorem key_sim_attempt_fail_prob_le (x : Stmt) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcbits : ∀ b ∈ cbits, b ≤ 9) (hbb : ∀ i, bb i ≤ 64) {pA : ℝ≥0∞}
    (hA : romFailProb (P := P) ℰ Why D piv x ≤ pA) :
    ((uniform _).map
        (workSimView₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (rustCode_reads R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)).toOuterMeasure {none} ≤
      pA + ((cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
        ((2 * G.lanes₀ + 2 * G.lanes₁ + 4 + nc : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ cap)⁻¹) := by
  obtain ⟨s₁, s₂, s₃⟩ := key_stage_sums (Fp := Fp) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ (p := p) hO
  obtain ⟨c₁, c₂, c₃⟩ :=
    keyWorkChains_coinCount cap bb R₀.nh stmt hdr hdrO₁ hdrO₂ frame hO hT.rounds
  have hov := search_overflow_prob_le (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps cbits nc cap
    ((List.range (2 * G.lanes₀ + 2 * G.lanes₁ + 4)).map bb) hcbits
    (fun b hb => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
      exact hbb i)
    (keyWorkChains_sites cap bb R₀.nh stmt hdr hdrO₁ hdrO₂ frame hO hT.searches)
  rw [List.length_map, List.length_range] at hov
  refine (recovery_work_sim_fail_prob_le (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃
    (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps _ (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x
    (c₁.trans s₁.symm) (c₂.trans s₂.symm) (c₃.trans s₃.symm) le_rfl le_rfl le_rfl).trans
    (add_le_add ?_ ((add_assoc _ _ _).symm.trans_le hov))
  rw [sqSimView₃_none_prob]
  exact hA

/-- **Completeness of the retry policy at a key opening, from the two other statements.** If
the real game and the simulated game are within `ε` for the observer that reports whether it
got a proof (`hzk`), and one attempt of the simulator returns no view with probability at
most `pfail` (`hsim`), then the real game publishes nothing with probability at most
`pfail ^ c + ε`. The term `ε` is the distance of the zero-knowledge statement and is not
shown to be needed. -/
theorem key_rom_exhaustion_prob_le
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux) {ε pfail : ℝ≥0∞}
    (hzk : EventClose
      (keyRealGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
        stmt hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome)
      (keySimGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T cap bb stmt
        hdr hdrO₁ hdrO₂ frame x c pre fun o _ => MultiOracleComp.pure o.isSome) ε)
    (hsim : ((uniform _).map
        (workSimView₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
          (𝔏).st₃.steps
          (wideSlices (P := P) ℰ Why D
            (rustCode_reads R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
          (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x)).toOuterMeasure {none} ≤ pfail) :
    (keyRealGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
        stmt hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      pfail ^ c + ε :=
  (exhaust_prob_le_of_eventClose _ c _ pre hzk).trans
    (add_le_add (pow_le_pow_left' hsim c) le_rfl)

end Generic

/-! ## Two numbers -/

set_option exponentiation.threshold 512 in
/-- The searches at their caps add at most `1 / 10 ^ 30`: at most `2 ^ 10` searches of the
compact proof at `2 ^ -184` each and at most `2 ^ 10` others at `2 ^ -128` each. -/
theorem search_terms_le {a b : ℕ} (ha : a ≤ 2 ^ 10) (hb : b ≤ 2 ^ 10) :
    (a : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ + (b : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ 1 / 10 ^ 30 := by
  have h : (a : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ + (b : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤
      2 ^ 10 * ((2 : ℝ≥0∞) ^ 184)⁻¹ + 2 ^ 10 * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
    gcongr <;> exact_mod_cast ‹_›
  refine h.trans ?_
  have hc : (1 : ℝ≥0∞) / 10 ^ 30 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [one_div, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  norm_num

/-! ## At `2 ^ 16` words -/

/-- An opening at `2 ^ 16` words has one pair of binding points. -/
theorem recovery16_pairCount : pairCount Geometry.recovery16.pins = 1 := by decide

/-- **The terms of the failure of one attempt at `2 ^ 16` words that do not depend on the
positions.** `1 / 2 ^ 128` for the pin solve; `(5 + 2 ^ 19) / 2 ^ 128` for the headers with
binding points in `HeaderBad`; `75 / 2 ^ 128`, `59 * 2 ^ 16 / 2 ^ 128` and `311473 / 2 ^ 128` for
the field coins of the pruned check; `87 / 2 ^ 128` for a zero among the coins that only the
zero-coin rule of the designed prover tests; `2 ^ -280 + 2 ^ -380` for the caps `64` of the
two loops of the positions; and `stepStopBound p` for the stops of the step list. -/
noncomputable def recovery16AttemptRest (p : Profile) : ℝ≥0∞ :=
  1 / 2 ^ 128 + ((5 + 2 ^ 19) / 2 ^ 128 +
    ((75 / 2 ^ 128 + (59 * 2 ^ 16 / 2 ^ 128 + 311473 / 2 ^ 128)) + 87 / 2 ^ 128) +
      (((2 : ℝ≥0∞) ^ 280)⁻¹ + ((2 : ℝ≥0∞) ^ 380)⁻¹)) + stepStopBound p

set_option exponentiation.threshold 512 in
/-- **These terms are at most `1 / 10 ^ 30`**, for a step list with at most `2 ^ 16` sacrifices
of each kind. Their value is below `2 ^ -104`. -/
theorem recovery16AttemptRest_le {p : Profile} (hsp : pallasStopCount p ≤ 2 ^ 16)
    (hsf : f128StopCount p ≤ 2 ^ 16) : recovery16AttemptRest p ≤ 1 / 10 ^ 30 := by
  have hs : stepStopBound p ≤
      2 ^ 16 * (1 / 2 ^ 128) + 2 ^ 16 * (1 / 2 ^ 258) + 2 ^ 16 * (1 / 2 ^ 128) := by
    unfold stepStopBound
    rw [mul_add]
    gcongr <;> exact_mod_cast ‹_›
  refine (add_le_add_right hs _).trans ?_
  have hc : (1 : ℝ≥0∞) / 10 ^ 30 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [one_div, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- The sum of `wideBoundReal` over the blocks `1, …, 5` at `2 ^ 16` words. -/
theorem recovery16_wideBoundReal_sum_le :
    ∑ k ∈ Finset.range 5, wideBoundReal 3 (38 / 2 ^ 18) (28 / 2 ^ 17) (k + 1) ≤
      106 / 10 ^ 12 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wideBoundReal]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-- **At `2 ^ 16` words the patterns `extraWide` of the blocks `1, …, 5` have probability at
most `106 / 10 ^ 12`**, under `patternLaw` with `2 ^ 18` and `2 ^ 17` positions. This is the number
that `CoinFreeIndepPruned` would give; that hypothesis is not proved at this size. -/
theorem recovery16_extraWide_prob_le :
    (patternLaw (2 ^ 18) (2 ^ 17) recovery16_queries₀_le recovery16_queries₁_le).toOuterMeasure
        (extraWide Geometry.recovery16 (2 ^ 18) (2 ^ 17) 5) ≤ 106 / 10 ^ 12 := by
  refine (extraWide_prob_le Geometry.recovery16 (2 ^ 18) (2 ^ 17) recovery16_queries₀_le
    recovery16_queries₁_le 5).trans ?_
  have e₀ : ((Geometry.recovery16.queries₀ : ℝ≥0∞) / ((2 ^ 18 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (38 / 2 ^ 18) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.recovery16]
  have e₁ : ((Geometry.recovery16.queries₁ : ℝ≥0∞) / ((2 ^ 17 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (28 / 2 ^ 17) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.recovery16]
  have e₂ : ((106 / 10 ^ 12 : ℝ≥0∞)) = ENNReal.ofReal (106 / 10 ^ 12) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [e₀, e₁, e₂]
  simp only [wideBound_ofReal _ (by positivity : (0 : ℝ) ≤ 38 / 2 ^ 18)
    (by positivity : (0 : ℝ) ≤ 28 / 2 ^ 17)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
    wideBoundReal_nonneg _ (by positivity) (by positivity) _]
  exact ENNReal.ofReal_le_ofReal recovery16_wideBoundReal_sum_le

section Recovery16Attempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.recovery16) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.recovery16.pins → F128)}
  (D : LayoutS.DataLayout recovery16S (DataIdx p P.witnessWords))

/-- **One attempt of the designed prover at `2 ^ 16` words fails with probability at most
`pS + recovery16AttemptRest p`**, for a set `Struct` of positions of probability at most `pS`
that contains `coinFreeBadPruned`. The check is that of the designed prover: the pruned check
**and the reject of a zero coin** (the term `87 / 2 ^ 128` of `recovery16AttemptRest`). It is
`key_attempt_fail_prob_le` with `hpins` proved
(`Prune.recovery16_goodCheckPruned_fail_pins_struct_prob_le`) and the caps bounded
(`capBound_recovery16₀`, `capBound_recovery16₁`). Any profile, compiled relation and data
layout; the pivots are `recovery16Piv`.

Conditional on `hstruct`, `hcf`; on `hz`, the binding points of the header of uniform blocks
are uniform; and on the base field, `hK`, `hlo`, `hhi`. This is completeness of the retry
policy of the designed prover, not hiding. -/
theorem recovery16_attempt_fail_struct_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.recovery16.pins → F128)) {pS : ℝ≥0∞}
    (Struct : Set (PosSet (2 ^ 18) Geometry.recovery16.queries₀ ×
      PosSet (2 ^ 17) Geometry.recovery16.queries₁))
    (hstruct : (patternLaw (2 ^ 18) (2 ^ 17) recovery16_queries₀_le
      recovery16_queries₁_le).toOuterMeasure Struct ≤ pS)
    (hcf : coinFreeBadPruned Novel.beta128 recovery16S (2 ^ 18) (2 ^ 17) ⊆ Struct) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 18 17 64 64 recovery16_queries₀_le
          recovery16_queries₁_le p)
        Why D recovery16Piv x ≤ pS + recovery16AttemptRest p := by
  have h := key_attempt_fail_prob_le (Why := Why) R fq2 64 18 17 64 64 recovery16_queries₀_le
    recovery16_queries₁_le D (⟨0, by decide⟩ : Fin recovery16S.cubeBlocks) rfl (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x hz (recovery16_squeezes 0).2.2.2 (by norm_num)
    (by norm_num) capBound_recovery16₀ capBound_recovery16₁
    (ε := pS + (75 / 2 ^ 128 + (59 * 2 ^ 16 / 2 ^ 128 + 311473 / 2 ^ 128)))
    (fun hd pub hbad =>
      (recovery16_goodCheckPruned_fail_pins_struct_prob_le _ (R.z hd) hbad Struct hcf).trans
        (add_le_add hstruct le_rfl)) q hK hlo hhi
  simp only [recovery16_pairCount, recovery16_headerCount, recovery16_h0ExtraCount, Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.trans_eq (attempt_terms_comm _ _ _ _ _ _ _)

/-- **One attempt of the designed prover at `2 ^ 16` words fails with probability at most
`186 / 10 ^ 6 + recovery16AttemptRest p`, with no hypothesis on the positions.**
`recovery16_attempt_fail_struct_prob_le` with the proved bound `186 / 10 ^ 6` on
`coinFreeBadPruned` (`Prune.recovery16_coinFreeBadPruned_tier2_prob_le`). The check is the pruned
check and the reject of a zero coin. `186 / 10 ^ 6` is a proved upper bound, not the rate of the
check: no measurement is carried over from `2 ^ 15` words. Conditional on `hz` and on the base
field. This is completeness of the retry policy of the designed prover. -/
theorem recovery16_attempt_fail_tier2_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.recovery16.pins → F128)) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 18 17 64 64 recovery16_queries₀_le
          recovery16_queries₁_le p)
        Why D recovery16Piv x ≤ 186 / 10 ^ 6 + recovery16AttemptRest p :=
  recovery16_attempt_fail_struct_prob_le R fq2 Why D x hz _
    recovery16_coinFreeBadPruned_tier2_prob_le subset_rfl q hK hlo hhi

/-- **CONDITIONAL. One attempt of the designed prover at `2 ^ 16` words fails with probability
at most `106 / 10 ^ 12 + recovery16AttemptRest p`, under `CoinFreeIndepPruned` at this size.**
`hindep` is a hypothesis. It is not proved, at this size or at `2 ^ 15` words, and no
numerical evidence was collected at this size: the count of blocks `5` is the one of
`2 ^ 15` words, taken over without a check. If `hindep` is false this theorem says nothing.
The unconditional statement is `recovery16_attempt_fail_tier2_prob_le`. Conditional also on `hz`
and on the base field. -/
theorem recovery16_attempt_fail_indep_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.recovery16.pins → F128))
    (hindep : CoinFreeIndepPruned Novel.beta128 recovery16S (2 ^ 18) (2 ^ 17) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 18 17 64 64 recovery16_queries₀_le
          recovery16_queries₁_le p)
        Why D recovery16Piv x ≤ 106 / 10 ^ 12 + recovery16AttemptRest p :=
  recovery16_attempt_fail_struct_prob_le R fq2 Why D x hz _ recovery16_extraWide_prob_le hindep q hK
    hlo hhi

end Recovery16Attempt

set_option exponentiation.threshold 512 in
/-- `186 / 10 ^ 6 + 2 / 10 ^ 30 ≤ 187 / 10 ^ 6`. -/
theorem recovery16_tier2_round_le : (186 / 10 ^ 6 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 187 / 10 ^ 6 := by
  have hc : (187 / 10 ^ 6 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

set_option exponentiation.threshold 512 in
/-- `106 / 10 ^ 12 + 2 / 10 ^ 30 ≤ 107 / 10 ^ 12`. -/
theorem recovery16_indep_round_le : (106 / 10 ^ 12 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 107 / 10 ^ 12 := by
  have hc : (107 / 10 ^ 12 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

section Recovery16Exhaust

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux : Type} (T : StepSites) (stmt : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.recovery16)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.recovery16.pins → F128))
    (Fin Geometry.recovery16.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.recovery16.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.recovery16.pins → F128))
    (Fin Geometry.recovery16.pins → F128))

/-- **Completeness of the retry policy of the hashed prover at `2 ^ 16` words, from a bound on
one attempt.** If one attempt without searches fails with probability at most
`pS + recovery16AttemptRest p` (`hatt`), then in the real game `recovery16RealGame` the hashed
prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149`. The observer makes at most `2 ^ 64` queries to each
oracle before the proof and none after it: it reports whether it got a proof.
`2 / 10 ^ 30` bounds `recovery16AttemptRest p` and the searches at their caps. `1 / 2 ^ 149` is the
distance of `recovery16_rom_numeric_successOnly_finite_security` and is not shown to be needed.

The hypotheses are those of that theorem, and: `hcbits`, a search of the compact proof has at
most 9 bits (see the module docstring); `hsp`, `hsf`, the step list of `p` has at most `2 ^ 16`
sacrifices of each kind. The profile is a parameter; `TF` and `hT` are hypotheses. -/
theorem recovery16_rom_exhaustion_prob_le_of
    (hwords : dataWords p P.witnessWords ≤ 63488)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.recovery16.pins → F128))
      (Fin Geometry.recovery16.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.recovery16.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        recovery16_queries₀_le recovery16_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {pS : ℝ≥0∞}
    (hatt : romFailProb (P := P)
        (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        recovery16_queries₀_le recovery16_queries₁_le p)
        Why (recovery16Layout p P.witnessWords hwords) recovery16Piv x ≤
      pS + recovery16AttemptRest p)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (recovery16RealGame fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149 := by
  have hzk := recovery16_rom_numeric_successOnly_finite_security fq2 Why T stmt hdr hdrO₁ hdrO₂
    frame R₀ paths₁ paths₂ ser serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hn
    hstmt hhdr hhdrO₁ hhdrO₂ hframe hw hc (q₃ := fun _ => 0) (pre := pre)
    (post := fun o _ => MultiOracleComp.pure o.isSome) hpre (fun o _ => QueryBound.pure _ _)
    hQ₁ (fun _ => Nat.zero_le _)
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 64 18 17 64 64 recovery16_queries₀_le
    recovery16_queries₁_le Why (recovery16Layout p P.witnessWords hwords) recovery16Piv ser serO
    T 128 recovery16Bits stmt hdr hdrO₁ hdrO₂ frame x recovery16_openSized hT hcbits
    (fun i => (recovery16Bits_le i).trans (by norm_num)) hatt
  refine (key_rom_exhaustion_prob_le R₀ fq2 64 18 17 64 64 recovery16_queries₀_le
    recovery16_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery16Bits stmt hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre hzk hsim).trans
    (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hsearch : (cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
      ((2 * Geometry.recovery16.lanes₀ + 2 * Geometry.recovery16.lanes₁ + 4 + nc : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ 1 / 10 ^ 30 :=
    search_terms_le (hcb.trans (by norm_num))
      (show 2 * Geometry.recovery16.lanes₀ + 2 * Geometry.recovery16.lanes₁ + 4 + nc ≤ 2 ^ 10 by
        have h4 : Geometry.recovery16.lanes₀ = 4 := rfl
        have h3 : Geometry.recovery16.lanes₁ = 3 := rfl
        omega)
  refine (add_le_add (recovery16AttemptRest_le hsp hsf) hsearch).trans_eq ?_
  rw [← ENNReal.add_div]
  norm_num

/-- **Completeness of the retry policy of the hashed prover at `2 ^ 16` words, with no
hypothesis on the positions.** In the real game `recovery16RealGame` the hashed prover with
`c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(187 / 10 ^ 6) ^ c + 1 / 2 ^ 149`, for an observer with at most `2 ^ 64` queries to each oracle
before the proof and none after it. `187 / 10 ^ 6` per attempt is the proved bound `186 / 10 ^ 6` on
the positions (`Prune.recovery16_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29` for
everything else. The check of an attempt is that of the designed prover: the pruned check and
the reject of a zero coin.

It holds for a step list with at most `370` searches of the compact proof, each of at most 9
bits, and at most `43` of the circuit transcript. The counts cover every production key of this
size at `8fd5d966` (`KeySizes`); the 9 bits are measured on those keys and are not a rule of the
Rust (see the module docstring). **The profile is a parameter**: `TF`, `hT`, `hsp`, `hsf` are
hypotheses, as in `recovery16_rom_numeric_successOnly_finite_security`. The base field has `q`
elements, `2 ^ 128 ≤ q ≤ 2 ^ 256`.

This is statement 2 of three, completeness of the retry policy of the designed prover with
the caps of the model. It is not hiding, and not a statement about the Rust. The bound is a
proved upper bound; the rate of the check at this size was not measured. -/
theorem recovery16_rom_exhaustion_tier2_prob_le
    (hwords : dataWords p P.witnessWords ≤ 63488)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.recovery16.pins → F128))
      (Fin Geometry.recovery16.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.recovery16.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        recovery16_queries₀_le recovery16_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (recovery16RealGame fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (187 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  (recovery16_rom_exhaustion_prob_le_of fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
    serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (recovery16_attempt_fail_tier2_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) q hK hlo
      hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' recovery16_tier2_round_le c) le_rfl)

/-- **CONDITIONAL. Completeness of the retry policy of the hashed prover at `2 ^ 16` words,
under `CoinFreeIndepPruned` at this size.** With the hypothesis `hindep` the bound of
`recovery16_rom_exhaustion_tier2_prob_le` becomes `(107 / 10 ^ 12) ^ c + 1 / 2 ^ 149`.
**`hindep` is not proved**, at this size or at `2 ^ 15` words; no numerical evidence was
collected at this size, and the count of blocks `5` is taken over from `2 ^ 15` words without
a check. If `hindep` is false this theorem says nothing. The statement without it is
`recovery16_rom_exhaustion_tier2_prob_le`. The other hypotheses are those of that theorem. -/
theorem recovery16_rom_exhaustion_indep_prob_le
    (hwords : dataWords p P.witnessWords ≤ 63488)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.recovery16.pins → F128))
      (Fin Geometry.recovery16.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.recovery16.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        recovery16_queries₀_le recovery16_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w)
    (hindep : CoinFreeIndepPruned Novel.beta128 recovery16S (2 ^ 18) (2 ^ 17) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (recovery16RealGame fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (107 / 10 ^ 12) ^ c + 1 / 2 ^ 149 :=
  (recovery16_rom_exhaustion_prob_le_of fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
    serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (recovery16_attempt_fail_indep_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) hindep q
      hK hlo hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' recovery16_indep_round_le c) le_rfl)

end Recovery16Exhaust

/-! ## At `2 ^ 17` words -/

/-- An opening at `2 ^ 17` words has one pair of binding points. -/
theorem recovery17_pairCount : pairCount Geometry.recovery17.pins = 1 := by decide

/-- **The terms of the failure of one attempt at `2 ^ 17` words that do not depend on the
positions.** `1 / 2 ^ 128` for the pin solve; `(5 + 2 ^ 20) / 2 ^ 128` for the headers with
binding points in `HeaderBad`; `75 / 2 ^ 128`, `60 * 2 ^ 17 / 2 ^ 128` and `671923 / 2 ^ 128` for
the field coins of the pruned check; `89 / 2 ^ 128` for a zero among the coins that only the
zero-coin rule of the designed prover tests; `2 ^ -280 + 2 ^ -380` for the caps `64` of the
two loops of the positions; and `stepStopBound p` for the stops of the step list. -/
noncomputable def recovery17AttemptRest (p : Profile) : ℝ≥0∞ :=
  1 / 2 ^ 128 + ((5 + 2 ^ 20) / 2 ^ 128 +
    ((75 / 2 ^ 128 + (60 * 2 ^ 17 / 2 ^ 128 + 671923 / 2 ^ 128)) + 89 / 2 ^ 128) +
      (((2 : ℝ≥0∞) ^ 280)⁻¹ + ((2 : ℝ≥0∞) ^ 380)⁻¹)) + stepStopBound p

set_option exponentiation.threshold 512 in
/-- **These terms are at most `1 / 10 ^ 30`**, for a step list with at most `2 ^ 16` sacrifices
of each kind. Their value is below `2 ^ -104`. -/
theorem recovery17AttemptRest_le {p : Profile} (hsp : pallasStopCount p ≤ 2 ^ 16)
    (hsf : f128StopCount p ≤ 2 ^ 16) : recovery17AttemptRest p ≤ 1 / 10 ^ 30 := by
  have hs : stepStopBound p ≤
      2 ^ 16 * (1 / 2 ^ 128) + 2 ^ 16 * (1 / 2 ^ 258) + 2 ^ 16 * (1 / 2 ^ 128) := by
    unfold stepStopBound
    rw [mul_add]
    gcongr <;> exact_mod_cast ‹_›
  refine (add_le_add_right hs _).trans ?_
  have hc : (1 : ℝ≥0∞) / 10 ^ 30 ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [one_div, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- The sum of `wideBoundReal` over the blocks `1, …, 5` at `2 ^ 17` words. -/
theorem recovery17_wideBoundReal_sum_le :
    ∑ k ∈ Finset.range 5, wideBoundReal 3 (38 / 2 ^ 19) (28 / 2 ^ 18) (k + 1) ≤
      14 / 10 ^ 12 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wideBoundReal]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-- **At `2 ^ 17` words the patterns `extraWide` of the blocks `1, …, 5` have probability at
most `14 / 10 ^ 12`**, under `patternLaw` with `2 ^ 19` and `2 ^ 18` positions. This is the number
that `CoinFreeIndepPruned` would give; that hypothesis is not proved at this size. -/
theorem recovery17_extraWide_prob_le :
    (patternLaw (2 ^ 19) (2 ^ 18) recovery17_queries₀_le recovery17_queries₁_le).toOuterMeasure
        (extraWide Geometry.recovery17 (2 ^ 19) (2 ^ 18) 5) ≤ 14 / 10 ^ 12 := by
  refine (extraWide_prob_le Geometry.recovery17 (2 ^ 19) (2 ^ 18) recovery17_queries₀_le
    recovery17_queries₁_le 5).trans ?_
  have e₀ : ((Geometry.recovery17.queries₀ : ℝ≥0∞) / ((2 ^ 19 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (38 / 2 ^ 19) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.recovery17]
  have e₁ : ((Geometry.recovery17.queries₁ : ℝ≥0∞) / ((2 ^ 18 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (28 / 2 ^ 18) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [Geometry.recovery17]
  have e₂ : ((14 / 10 ^ 12 : ℝ≥0∞)) = ENNReal.ofReal (14 / 10 ^ 12) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [e₀, e₁, e₂]
  simp only [wideBound_ofReal _ (by positivity : (0 : ℝ) ≤ 38 / 2 ^ 19)
    (by positivity : (0 : ℝ) ≤ 28 / 2 ^ 18)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
    wideBoundReal_nonneg _ (by positivity) (by positivity) _]
  exact ENNReal.ofReal_le_ofReal recovery17_wideBoundReal_sum_le

section Recovery17Attempt

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {header : Stmt → HC → Hd}
  (R : HeaderReading Stmt HC Hd header Geometry.recovery17) (fq2 : Block → Fq2) (Why : Type)
  {p : Profile} {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.recovery17.pins → F128)}
  (D : LayoutS.DataLayout recovery17S (DataIdx p P.witnessWords))

/-- **One attempt of the designed prover at `2 ^ 17` words fails with probability at most
`pS + recovery17AttemptRest p`**, for a set `Struct` of positions of probability at most `pS`
that contains `coinFreeBadPruned`. The check is that of the designed prover: the pruned check
**and the reject of a zero coin** (the term `89 / 2 ^ 128` of `recovery17AttemptRest`). It is
`key_attempt_fail_prob_le` with `hpins` proved
(`Prune.recovery17_goodCheckPruned_fail_pins_struct_prob_le`) and the caps bounded
(`capBound_recovery17₀`, `capBound_recovery17₁`). Any profile, compiled relation and data
layout; the pivots are `recovery17Piv`.

Conditional on `hstruct`, `hcf`; on `hz`, the binding points of the header of uniform blocks
are uniform; and on the base field, `hK`, `hlo`, `hhi`. This is completeness of the retry
policy of the designed prover, not hiding.

**The region of 2560 words of this opening is NOT decided by the designers.** -/
theorem recovery17_attempt_fail_struct_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.recovery17.pins → F128)) {pS : ℝ≥0∞}
    (Struct : Set (PosSet (2 ^ 19) Geometry.recovery17.queries₀ ×
      PosSet (2 ^ 18) Geometry.recovery17.queries₁))
    (hstruct : (patternLaw (2 ^ 19) (2 ^ 18) recovery17_queries₀_le
      recovery17_queries₁_le).toOuterMeasure Struct ≤ pS)
    (hcf : coinFreeBadPruned Novel.beta128 recovery17S (2 ^ 19) (2 ^ 18) ⊆ Struct) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 19 18 64 64 recovery17_queries₀_le
          recovery17_queries₁_le p)
        Why D recovery17Piv x ≤ pS + recovery17AttemptRest p := by
  have h := key_attempt_fail_prob_le (Why := Why) R fq2 64 19 18 64 64 recovery17_queries₀_le
    recovery17_queries₁_le D (⟨0, by decide⟩ : Fin recovery17S.cubeBlocks) rfl (by decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) x hz (recovery17_squeezes 0).2.2.2 (by norm_num)
    (by norm_num) capBound_recovery17₀ capBound_recovery17₁
    (ε := pS + (75 / 2 ^ 128 + (60 * 2 ^ 17 / 2 ^ 128 + 671923 / 2 ^ 128)))
    (fun hd pub hbad =>
      (recovery17_goodCheckPruned_fail_pins_struct_prob_le _ (R.z hd) hbad Struct hcf).trans
        (add_le_add hstruct le_rfl)) q hK hlo hhi
  simp only [recovery17_pairCount, recovery17_headerCount, recovery17_h0ExtraCount, Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.trans_eq (attempt_terms_comm _ _ _ _ _ _ _)

/-- **One attempt of the designed prover at `2 ^ 17` words fails with probability at most
`47 / 10 ^ 6 + recovery17AttemptRest p`, with no hypothesis on the positions.**
`recovery17_attempt_fail_struct_prob_le` with the proved bound `47 / 10 ^ 6` on
`coinFreeBadPruned` (`Prune.recovery17_coinFreeBadPruned_tier2_prob_le`). The check is the pruned
check and the reject of a zero coin. `47 / 10 ^ 6` is a proved upper bound, not the rate of the
check: no measurement is carried over from `2 ^ 15` words. Conditional on `hz` and on the base
field. This is completeness of the retry policy of the designed prover.

**The region of 2560 words of this opening is NOT decided by the designers.** -/
theorem recovery17_attempt_fail_tier2_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.recovery17.pins → F128)) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 19 18 64 64 recovery17_queries₀_le
          recovery17_queries₁_le p)
        Why D recovery17Piv x ≤ 47 / 10 ^ 6 + recovery17AttemptRest p :=
  recovery17_attempt_fail_struct_prob_le R fq2 Why D x hz _
    recovery17_coinFreeBadPruned_tier2_prob_le subset_rfl q hK hlo hhi

/-- **CONDITIONAL. One attempt of the designed prover at `2 ^ 17` words fails with probability
at most `14 / 10 ^ 12 + recovery17AttemptRest p`, under `CoinFreeIndepPruned` at this size.**
`hindep` is a hypothesis. It is not proved, at this size or at `2 ^ 15` words, and no
numerical evidence was collected at this size: the count of blocks `5` is the one of
`2 ^ 15` words, taken over without a check. If `hindep` is false this theorem says nothing.
The unconditional statement is `recovery17_attempt_fail_tier2_prob_le`. Conditional also on `hz`
and on the base field.

**The region of 2560 words of this opening is NOT decided by the designers.** -/
theorem recovery17_attempt_fail_indep_prob_le (x : Stmt)
    (hz : (uniform (Fin R.nh → Block)).map (fun f => R.z (header x (R.decH f))) =
      uniform (Fin Geometry.recovery17.pins → F128))
    (hindep : CoinFreeIndepPruned Novel.beta128 recovery17S (2 ^ 19) (2 ^ 18) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    romFailProb (P := P)
        (rustDecoder (Fp := Fp) R fq2 Novel.beta128 64 19 18 64 64 recovery17_queries₀_le
          recovery17_queries₁_le p)
        Why D recovery17Piv x ≤ 14 / 10 ^ 12 + recovery17AttemptRest p :=
  recovery17_attempt_fail_struct_prob_le R fq2 Why D x hz _ recovery17_extraWide_prob_le hindep q hK
    hlo hhi

end Recovery17Attempt

set_option exponentiation.threshold 512 in
/-- `47 / 10 ^ 6 + 2 / 10 ^ 30 ≤ 48 / 10 ^ 6`. -/
theorem recovery17_tier2_round_le : (47 / 10 ^ 6 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 48 / 10 ^ 6 := by
  have hc : (48 / 10 ^ 6 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

set_option exponentiation.threshold 512 in
/-- `14 / 10 ^ 12 + 2 / 10 ^ 30 ≤ 15 / 10 ^ 12`. -/
theorem recovery17_indep_round_le : (14 / 10 ^ 12 : ℝ≥0∞) + 2 / 10 ^ 30 ≤ 15 / 10 ^ 12 := by
  have hc : (15 / 10 ^ 12 : ℝ≥0∞) ≠ ⊤ := by finiteness
  refine (ENNReal.toReal_le_toReal (by finiteness) hc).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

section Recovery17Exhaust

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux : Type} (T : StepSites) (stmt : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.recovery17)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.recovery17.pins → F128))
    (Fin Geometry.recovery17.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 18)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.recovery17.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.recovery17.pins → F128))
    (Fin Geometry.recovery17.pins → F128))

/-- **Completeness of the retry policy of the hashed prover at `2 ^ 17` words, from a bound on
one attempt.** If one attempt without searches fails with probability at most
`pS + recovery17AttemptRest p` (`hatt`), then in the real game `recovery17RealGame` the hashed
prover with `c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149`. The observer makes at most `2 ^ 64` queries to each
oracle before the proof and none after it: it reports whether it got a proof.
`2 / 10 ^ 30` bounds `recovery17AttemptRest p` and the searches at their caps. `1 / 2 ^ 149` is the
distance of `recovery17_rom_numeric_successOnly_finite_security` and is not shown to be needed.

The hypotheses are those of that theorem, and: `hcbits`, a search of the compact proof has at
most 9 bits (see the module docstring); `hsp`, `hsf`, the step list of `p` has at most `2 ^ 16`
sacrifices of each kind. The profile is a parameter; `TF` and `hT` are hypotheses. -/
theorem recovery17_rom_exhaustion_prob_le_of
    (hwords : dataWords p P.witnessWords ≤ 128512)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.recovery17.pins → F128))
      (Fin Geometry.recovery17.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.recovery17.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        recovery17_queries₀_le recovery17_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {pS : ℝ≥0∞}
    (hatt : romFailProb (P := P)
        (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        recovery17_queries₀_le recovery17_queries₁_le p)
        Why (recovery17Layout p P.witnessWords hwords) recovery17Piv x ≤
      pS + recovery17AttemptRest p)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (recovery17RealGame fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (pS + 2 / 10 ^ 30) ^ c + 1 / 2 ^ 149 := by
  have hzk := recovery17_rom_numeric_successOnly_finite_security fq2 Why T stmt hdr hdrO₁ hdrO₂
    frame R₀ paths₁ paths₂ ser serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hn
    hstmt hhdr hhdrO₁ hhdrO₂ hframe hw hc (q₃ := fun _ => 0) (pre := pre)
    (post := fun o _ => MultiOracleComp.pure o.isSome) hpre (fun o _ => QueryBound.pure _ _)
    hQ₁ (fun _ => Nat.zero_le _)
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 64 19 18 64 64 recovery17_queries₀_le
    recovery17_queries₁_le Why (recovery17Layout p P.witnessWords hwords) recovery17Piv ser serO
    T 128 recovery17Bits stmt hdr hdrO₁ hdrO₂ frame x recovery17_openSized hT hcbits
    (fun i => (recovery17Bits_le i).trans (by norm_num)) hatt
  refine (key_rom_exhaustion_prob_le R₀ fq2 64 19 18 64 64 recovery17_queries₀_le
    recovery17_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery17Bits stmt hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre hzk hsim).trans
    (add_le_add (pow_le_pow_left' ?_ c) le_rfl)
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hsearch : (cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
      ((2 * Geometry.recovery17.lanes₀ + 2 * Geometry.recovery17.lanes₁ + 4 + nc : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ 1 / 10 ^ 30 :=
    search_terms_le (hcb.trans (by norm_num))
      (show 2 * Geometry.recovery17.lanes₀ + 2 * Geometry.recovery17.lanes₁ + 4 + nc ≤ 2 ^ 10 by
        have h4 : Geometry.recovery17.lanes₀ = 4 := rfl
        have h3 : Geometry.recovery17.lanes₁ = 3 := rfl
        omega)
  refine (add_le_add (recovery17AttemptRest_le hsp hsf) hsearch).trans_eq ?_
  rw [← ENNReal.add_div]
  norm_num

/-- **Completeness of the retry policy of the hashed prover at `2 ^ 17` words, with no
hypothesis on the positions.** In the real game `recovery17RealGame` the hashed prover with
`c ≤ 2 ^ 10` attempts gives the observer no proof with probability at most
`(48 / 10 ^ 6) ^ c + 1 / 2 ^ 149`, for an observer with at most `2 ^ 64` queries to each oracle
before the proof and none after it. `48 / 10 ^ 6` per attempt is the proved bound `47 / 10 ^ 6` on
the positions (`Prune.recovery17_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29` for
everything else. The check of an attempt is that of the designed prover: the pruned check and
the reject of a zero coin.

It holds for a step list with at most `394` searches of the compact proof, each of at most 9
bits, and at most `44` of the circuit transcript. The counts are those of the one production key
of this size at `8fd5d966` (`KeySizes`); the 9 bits are measured on that key and are not a rule
of the Rust (see the module docstring). **The profile is a parameter**: `TF`, `hT`, `hsp`, `hsf` are
hypotheses, as in `recovery17_rom_numeric_successOnly_finite_security`. The base field has `q`
elements, `2 ^ 128 ≤ q ≤ 2 ^ 256`.

This is statement 2 of three, completeness of the retry policy of the designed prover with
the caps of the model. It is not hiding, and not a statement about the Rust. The bound is a
proved upper bound; the rate of the check at this size was not measured.

**The region of 2560 words of this opening is NOT decided by the designers.** -/
theorem recovery17_rom_exhaustion_tier2_prob_le
    (hwords : dataWords p P.witnessWords ≤ 128512)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.recovery17.pins → F128))
      (Fin Geometry.recovery17.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.recovery17.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        recovery17_queries₀_le recovery17_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) (q : ℕ) [NeZero q] [CharP Fp q]
    (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q) (hhi : q ≤ 2 ^ 256)
    {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (recovery17RealGame fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (48 / 10 ^ 6) ^ c + 1 / 2 ^ 149 :=
  (recovery17_rom_exhaustion_prob_le_of fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
    serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (recovery17_attempt_fail_tier2_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) q hK hlo
      hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' recovery17_tier2_round_le c) le_rfl)

/-- **CONDITIONAL. Completeness of the retry policy of the hashed prover at `2 ^ 17` words,
under `CoinFreeIndepPruned` at this size.** With the hypothesis `hindep` the bound of
`recovery17_rom_exhaustion_tier2_prob_le` becomes `(15 / 10 ^ 12) ^ c + 1 / 2 ^ 149`.
**`hindep` is not proved**, at this size or at `2 ^ 15` words; no numerical evidence was
collected at this size, and the count of blocks `5` is taken over from `2 ^ 15` words without
a check. If `hindep` is false this theorem says nothing. The statement without it is
`recovery17_rom_exhaustion_tier2_prob_le`. The other hypotheses are those of that theorem.

**The region of 2560 words of this opening is NOT decided by the designers.** -/
theorem recovery17_rom_exhaustion_indep_prob_le
    (hwords : dataWords p P.witnessWords ≤ 128512)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.recovery17.pins → F128))
      (Fin Geometry.recovery17.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.recovery17.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        recovery17_queries₀_le recovery17_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w)
    (hindep : CoinFreeIndepPruned Novel.beta128 recovery17S (2 ^ 19) (2 ^ 18) 5) (q : ℕ)
    [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) {c : ℕ} (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (recovery17RealGame fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (15 / 10 ^ 12) ^ c + 1 / 2 ^ 149 :=
  (recovery17_rom_exhaustion_prob_le_of fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser
    serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hcb hnc hcbits hn hsp hsf hstmt hhdr
    hhdrO₁ hhdrO₂ hframe hw
    (recovery17_attempt_fail_indep_prob_le R₀.withPoints fq2 Why _ x (withPoints_hz R₀ x) hindep q
      hK hlo hhi) hc hpre hQ₁).trans
    (add_le_add (pow_le_pow_left' recovery17_indep_round_le c) le_rfl)

end Recovery17Exhaust

end Recovery

end PQZcash.Hinoki.ZK
