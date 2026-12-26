module

public import PQZcash.Hinoki.ZK.KeyOpeningRomPallas
public import PQZcash.Hinoki.ZK.RecoveryAtInstance

@[expose] public section

/-!
# The hypotheses at `2 ^ 16` and `2 ^ 17` words hold together

`KeyOpeningRomPallas.lean` states zero knowledge and completeness at a key opening from facts
on the compiled circuit, integers of the key and sizes of the step list. This file gives one
choice of all of them at the opening of `2 ^ 16` words, and one at `2 ^ 17` words, for which
every hypothesis of both statements is proved. So the hypotheses do not contradict each other
at these openings, the real game publishes, and the simulator returns a view.

## What is of the opening, what is a miniature, what is artificial

* Of the opening: the geometry (`Geometry.recovery16`, `Geometry.recovery17`), the placement,
  the data layout, the pivots, the trees, the bits of the 18 searches of the opening, the
  caps of the model.
* **A miniature: the relation.** The profile is `Profile.recovery [2, 3, 4, 5, 3] 0`, that of the
  single relation of the Rust at `aebabca8`, with its `715` samples, its sites `recoverySteps`
  (`356` searches of the compact proof and `40` of the circuit transcript) and the pad addresses of
  its fixture. **It is not the profile of a production relation**: the instances at the measured
  profiles of the production keys are in `KeyProfilesRom.lean` (`exists_joinSplit2_profile_instance`
  and its siblings). Its `30720` committed words are placed in an opening that holds `63488`
  (`128512`), where the production keys commit `32460` to `51931` (`73449`). The counts `356` and
  `40` are below the bounds `370` and `43` (`394` and `44`) of the statements, which are the counts
  of the production keys.
* Artificial, as in `RecoveryAtInstance.lean`: the statement and the witness are `Unit`, the
  relation is `True`, the binary circuit has no gate, the Pallas gate is zero, there is no
  limb, the header is the binding points alone, and every encoding is empty.

It is a consistency check only. With one witness there is nothing to hide. `hread`, `hcirc`
and `hrel` hold because the circuit constrains nothing; nothing follows for a circuit that
does. `hT : T.Sized …` holds with actual counts because the sites are the table of the old
key, which is a site-by-site reading at `aebabca8` and not at the revision of the production
keys.

## Results

For every profile and compiled relation:

* `keySimView`, `keySimGame_eq_run`: one attempt of the simulator at a key opening, and the
  simulated game as its runs.
* `recovery16_sim_attempt_fail_tier2_prob_le`, `recovery17_sim_attempt_fail_tier2_prob_le`: one
  attempt of the simulator returns no view with probability at most `187 / 10 ^ 6`
  (`48 / 10 ^ 6`), with no hypothesis on the positions, on a witness or on a circuit.
* `recovery16_sim_view_exists`, `recovery17_sim_view_exists`: so it returns a view for some
  randomness.

At the instance (`KeyInstance`), for `recovery16` and the same for `recovery17`:

* `recovery16_instance_rom_numeric_successOnly_finite_security`: the two games are within
  `1 / 2 ^ 149`; every hypothesis of
  `recovery16_pallas_rom_numeric_successOnly_finite_security` is proved.
* `recovery16_instance_exhaustion_tier2_prob_le`: the real game publishes no proof with
  probability at most `(187 / 10 ^ 6) ^ c + 1 / 2 ^ 149`; every hypothesis of
  `recovery16_pallas_rom_exhaustion_tier2_prob_le` is proved.
* `recovery16_instance_sim_view_exists`: the simulator returns a view for some randomness.
* `exists_recovery16_instance`: the three together, for some trace-dual basis.

The sections at `2 ^ 16` and `2 ^ 17` words are written out in full and maintained by hand; they
differ only in the numerals of each size.

## What is not shown

* An instance with a circuit that constrains anything. The instances at the measured profiles of the
  production keys (`KeyProfilesRom.lean`) have an empty circuit too.
* An instance at the key switch in this file. `exists_keySwitchKey_profile_instance`
  (`KeyProfilesRom.lean`) is an instance of the zero-knowledge statement alone, and
  `exists_keySwitchKey_profile_instance_complete` (`KeyProfilesSwitchDegree.lean`) one of both
  statements.
* The conditional forms (`_indep_`): `Prune.CoinFreeIndepPruned` is not proved, so no instance
  discharges it.
* The region of 2560 words of the opening of `2 ^ 17` words is NOT decided by the designers.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb Prune PositionsLoop
open scoped ENNReal

/-! ## The attempt of the simulator -/

/-- A function to `Option` that is `none` with probability below `1` under the uniform law
returns a value at some point. -/
theorem exists_ne_none_of_prob_lt_one {α β : Type} [Fintype α] [Nonempty α] (f : α → Option β)
    (h : ((uniform α).map f).toOuterMeasure {none} < 1) : ∃ a, f a ≠ none := by
  by_contra hne
  have hf : f = Function.const α none :=
    funext fun a => not_not.mp fun ha => hne ⟨a, ha⟩
  rw [hf, PMF.map_const, PMF.toOuterMeasure_pure_apply] at h
  simp at h

section Generic

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux γ : Type} (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **One attempt of the simulator at a key opening**: the function `workSimView₃` of the
statement `x` and of the randomness of the simulator, at the parameters of `keySimGame`. It
returns a view or `none`. It reads no witness. -/
noncomputable def keySimView (x : Stmt) :=
  workSimView₃ (P := P)
    (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p) Why D piv
    ser serO
    (stage₁ G K₀ K₁ (R₀.withPoints.nh +
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p).np))
    (stage₂ G K₀) (stage₃ G K₀ K₁)
    (keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt hdr hdrO₁ hdrO₂ frame).st₁.steps
    (keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt hdr hdrO₁ hdrO₂ frame).st₂.steps
    (keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt hdr hdrO₁ hdrO₂ frame).st₃.steps
    (wideSlices (P := P)
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p) Why D
      (rustCode_reads R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
    (stop₂ G h₁) (stop₃ G K₀ K₁ h₂)
    (searchBlocks (keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt hdr hdrO₁ hdrO₂ frame).st₁.steps)
    (searchBlocks (keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt hdr hdrO₁ hdrO₂ frame).st₂.steps)
    (searchBlocks (keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt hdr hdrO₁ hdrO₂ frame).st₃.steps)
    x

/-- The simulated game runs `keySimView` at most `c` times. -/
theorem keySimGame_eq_run (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    keySimGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T cap bb stmt hdr
        hdrO₁ hdrO₂ frame x c pre post =
      fsOpenRunGame
        (blake2sLayoutFormat₃
          ((keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt hdr hdrO₁ hdrO₂ frame).rules.layout h₁ h₂)
          paths₁ paths₂) c
        (keySimView R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv ser serO T cap bb stmt hdr hdrO₁
          hdrO₂ frame x) pre post :=
  rfl

end Generic

/-! ## The attempt of the simulator at `2 ^ 16` words -/

section Recovery16Sim

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) (T : StepSites) (stmt : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.recovery16)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.recovery16.pins → F128))
    (Fin Geometry.recovery16.pins → F128)}
  (ser serO : RoundMsg (Fin Geometry.recovery16.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)

/-- **One attempt of the simulator at `2 ^ 16` words**: `keySimView` at the parameters of
`recovery16SimGame`. -/
noncomputable def recovery16SimView (hwords : dataWords p P.witnessWords ≤ 63488) (x : Stmt) :=
  keySimView R₀ fq2 64 18 17 64 64 recovery16_queries₀_le recovery16_queries₁_le Why
    (recovery16Layout p P.witnessWords hwords) recovery16Piv ser serO T 128 recovery16Bits stmt hdr
    hdrO₁ hdrO₂ frame x

/-- **One attempt of the simulator at `2 ^ 16` words returns no view with probability at most
`187 / 10 ^ 6`, with no hypothesis on the positions.** The probability is over the uniform
randomness of the simulator. `187 / 10 ^ 6` is the proved bound `186 / 10 ^ 6` on the positions
(`Prune.recovery16_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29` for the other
terms of an attempt and for the searches at their caps. The statement mentions no witness, no
relation and no fact on a circuit: the simulator reads the statement and its own randomness.

Conditional on `hT`, the sizes of the sites of the step list, with at most `370` searches of the
compact proof of at most 9 bits each and at most `43` of the circuit transcript; on `hsp`,
`hsf`, at most `2 ^ 16` sacrifices of each kind; and on the base field. The 9 bits hold for the
measured keys and are not a rule of the Rust (`KeyOpeningRomComplete.lean`, "The 9 bits of a
search"). This is completeness of an attempt of the simulator, not hiding. -/
theorem recovery16_sim_attempt_fail_tier2_prob_le
    (hwords : dataWords p P.witnessWords ≤ 63488) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ((uniform _).map
      (recovery16SimView fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ ser serO hwords x)).toOuterMeasure
        {none} ≤
      187 / 10 ^ 6 := by
  have hatt := recovery16_attempt_fail_tier2_prob_le (P := P) R₀.withPoints fq2 Why
    (recovery16Layout p P.witnessWords hwords) x (withPoints_hz R₀ x) q hK hlo hhi
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 64 18 17 64 64 recovery16_queries₀_le
    recovery16_queries₁_le Why (recovery16Layout p P.witnessWords hwords) recovery16Piv ser serO T
    128 recovery16Bits stmt hdr hdrO₁ hdrO₂ frame x recovery16_openSized hT hcbits (fun i =>
    (recovery16Bits_le i).trans (by norm_num)) hatt
  have hsearch : (cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
      ((2 * Geometry.recovery16.lanes₀ + 2 * Geometry.recovery16.lanes₁ + 4 + nc : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ 1 / 10 ^ 30 :=
    search_terms_le (hcb.trans (by norm_num))
      (show 2 * Geometry.recovery16.lanes₀ + 2 * Geometry.recovery16.lanes₁ + 4 + nc ≤ 2 ^ 10 by
        have h4 : Geometry.recovery16.lanes₀ = 4 := rfl
        have h3 : Geometry.recovery16.lanes₁ = 3 := rfl
        omega)
  refine (hsim.trans ?_).trans recovery16_tier2_round_le
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add (recovery16AttemptRest_le hsp hsf) hsearch).trans_eq ?_)
  rw [← ENNReal.add_div]
  norm_num

/-- **The simulator at `2 ^ 16` words returns a view for some randomness**, under the hypotheses
of `recovery16_sim_attempt_fail_tier2_prob_le`: an attempt fails with probability at most `187 /
10 ^ 6`, which is below `1`. -/
theorem recovery16_sim_view_exists
    (hwords : dataWords p P.witnessWords ≤ 63488) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ∃ ρ, recovery16SimView fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ ser serO hwords x ρ ≠ none :=
  exists_ne_none_of_prob_lt_one _
    ((recovery16_sim_attempt_fail_tier2_prob_le fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ ser serO
      hwords hT hcb hnc hcbits hsp hsf x q hK hlo hhi).trans_lt
      (by
        refine ENNReal.div_lt_of_lt_mul' ?_
        norm_num))

end Recovery16Sim

/-! ## The attempt of the simulator at `2 ^ 17` words -/

section Recovery17Sim

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) (T : StepSites) (stmt : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))
  (R₀ : HeaderReading Stmt HC Hd header Geometry.recovery17)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.recovery17.pins → F128))
    (Fin Geometry.recovery17.pins → F128)}
  (ser serO : RoundMsg (Fin Geometry.recovery17.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)

/-- **One attempt of the simulator at `2 ^ 17` words**: `keySimView` at the parameters of
`recovery17SimGame`. -/
noncomputable def recovery17SimView (hwords : dataWords p P.witnessWords ≤ 128512) (x : Stmt) :=
  keySimView R₀ fq2 64 19 18 64 64 recovery17_queries₀_le recovery17_queries₁_le Why
    (recovery17Layout p P.witnessWords hwords) recovery17Piv ser serO T 128 recovery17Bits stmt hdr
    hdrO₁ hdrO₂ frame x

/-- **One attempt of the simulator at `2 ^ 17` words returns no view with probability at most
`48 / 10 ^ 6`, with no hypothesis on the positions.** The probability is over the uniform
randomness of the simulator. `48 / 10 ^ 6` is the proved bound `47 / 10 ^ 6` on the positions
(`Prune.recovery17_coinFreeBadPruned_tier2_prob_le`) and less than `10 ^ -29` for the other
terms of an attempt and for the searches at their caps. The statement mentions no witness, no
relation and no fact on a circuit: the simulator reads the statement and its own randomness.

Conditional on `hT`, the sizes of the sites of the step list, with at most `394` searches of the
compact proof of at most 9 bits each and at most `44` of the circuit transcript; on `hsp`,
`hsf`, at most `2 ^ 16` sacrifices of each kind; and on the base field. The 9 bits hold for the
measured keys and are not a rule of the Rust (`KeyOpeningRomComplete.lean`, "The 9 bits of a
search"). This is completeness of an attempt of the simulator, not hiding.

**The region of 2560 words of this opening is NOT decided by the designers.** -/
theorem recovery17_sim_attempt_fail_tier2_prob_le
    (hwords : dataWords p P.witnessWords ≤ 128512) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ((uniform _).map
      (recovery17SimView fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ ser serO hwords x)).toOuterMeasure
        {none} ≤
      48 / 10 ^ 6 := by
  have hatt := recovery17_attempt_fail_tier2_prob_le (P := P) R₀.withPoints fq2 Why
    (recovery17Layout p P.witnessWords hwords) x (withPoints_hz R₀ x) q hK hlo hhi
  have hsim := key_sim_attempt_fail_prob_le R₀ fq2 64 19 18 64 64 recovery17_queries₀_le
    recovery17_queries₁_le Why (recovery17Layout p P.witnessWords hwords) recovery17Piv ser serO T
    128 recovery17Bits stmt hdr hdrO₁ hdrO₂ frame x recovery17_openSized hT hcbits (fun i =>
    (recovery17Bits_le i).trans (by norm_num)) hatt
  have hsearch : (cbits.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 184)⁻¹ +
      ((2 * Geometry.recovery17.lanes₀ + 2 * Geometry.recovery17.lanes₁ + 4 + nc : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 128)⁻¹ ≤ 1 / 10 ^ 30 :=
    search_terms_le (hcb.trans (by norm_num))
      (show 2 * Geometry.recovery17.lanes₀ + 2 * Geometry.recovery17.lanes₁ + 4 + nc ≤ 2 ^ 10 by
        have h4 : Geometry.recovery17.lanes₀ = 4 := rfl
        have h3 : Geometry.recovery17.lanes₁ = 3 := rfl
        omega)
  refine (hsim.trans ?_).trans recovery17_tier2_round_le
  rw [add_assoc]
  refine add_le_add le_rfl ((add_le_add (recovery17AttemptRest_le hsp hsf) hsearch).trans_eq ?_)
  rw [← ENNReal.add_div]
  norm_num

/-- **The simulator at `2 ^ 17` words returns a view for some randomness**, under the hypotheses
of `recovery17_sim_attempt_fail_tier2_prob_le`: an attempt fails with probability at most `48 /
10 ^ 6`, which is below `1`.

**The region of 2560 words of this opening is NOT decided by the designers.** -/
theorem recovery17_sim_view_exists
    (hwords : dataWords p P.witnessWords ≤ 128512) {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44) (hcbits : ∀ b ∈ cbits, b ≤ 9)
    (hsp : pallasStopCount p ≤ 2 ^ 16) (hsf : f128StopCount p ≤ 2 ^ 16) (x : Stmt)
    (q : ℕ) [NeZero q] [CharP Fp q] (hK : Fintype.card Fp = q) (hlo : 2 ^ 128 ≤ q)
    (hhi : q ≤ 2 ^ 256) :
    ∃ ρ, recovery17SimView fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ ser serO hwords x ρ ≠ none :=
  exists_ne_none_of_prob_lt_one _
    ((recovery17_sim_attempt_fail_tier2_prob_le fq2 Why T stmt hdr hdrO₁ hdrO₂ frame R₀ ser serO
      hwords hT hcb hnc hcbits hsp hsf x q hK hlo hhi).trans_lt
      (by
        refine ENNReal.div_lt_of_lt_mul' ?_
        norm_num))

end Recovery17Sim

/-! ## Facts of the old profile that the instances use -/

/-- The sites `recoverySteps` have the sizes that the step list of the profile with the groups
`[2, 3, 4, 5, 3]` asks: its `715` samples, the `356` searches of the compact proof and `40`
searches of the circuit transcript. `recoverySteps_sized` with `recovery_nRounds`. -/
theorem recoverySteps_sized_profile (slackBits : ℕ) :
    recoverySteps.Sized
      (nRounds (kind (Profile.recovery [2, 3, 4, 5, 3] slackBits)) rustCnt
        (schedule (Profile.recovery [2, 3, 4, 5, 3] slackBits))) hinokiCompactBits 40 := by
  rw [recovery_nRounds]
  exact recoverySteps_sized

/-- A search of the compact proof of the old key has at most 9 bits. -/
theorem hinokiCompactBits_le : ∀ b ∈ hinokiCompactBits, b ≤ 9 := by
  intro b hb
  simp only [hinokiCompactBits, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  omega

/-- The old key has `356` searches of the compact proof, at most the `370` of a key of `2 ^ 16`
words. -/
theorem hinokiCompactBits_length_le : hinokiCompactBits.length ≤ 370 := by
  rw [hinokiCompactBits_length]
  norm_num

namespace KeyInstance

/-- The header reading of the binding points alone and the step list of the old profile have `2
+ 715` samples, at most `2 ^ 16`, at a geometry with two binding points. -/
theorem instance_samples_le {G : Geometry} (hG : G.pins = 2 := by rfl) :
    (pointsReading (Stmt := Unit) G).nh +
        nRounds (kind (Profile.recovery [2, 3, 4, 5, 3] 0)) rustCnt
          (schedule (Profile.recovery [2, 3, 4, 5, 3] 0)) ≤ 2 ^ 16 := by
  rw [recovery_nRounds]
  change G.pins + 715 ≤ 2 ^ 16
  rw [hG]
  norm_num

/-- The old profile has at most `2 ^ 16` sacrifices of each kind: one and 18. -/
theorem instance_stops :
    pallasStopCount (Profile.recovery [2, 3, 4, 5, 3] 0) ≤ 2 ^ 16 ∧
      f128StopCount (Profile.recovery [2, 3, 4, 5, 3] 0) ≤ 2 ^ 16 := by
  rw [(recovery_stopCounts 0).1, (recovery_stopCounts 0).2]
  norm_num

end KeyInstance

/-! ## The artificial instance at `2 ^ 16` words -/

namespace KeyInstance

open FinalInstance CompElliptic.Fields.Pasta

/-- The committed words of the artificial instance fit the opening at `2 ^ 16` words: `29853`
witness words of the profile of the old key are `30720` committed words. -/
theorem recovery16_instance_words :
    dataWords (Profile.recovery [2, 3, 4, 5, 3] 0) 29853 ≤ 63488 :=
  (recovery_at_dataWords_le le_rfl 0).trans (by norm_num)

section Recovery16Instance

variable (basis dual : Fin 128 → F128) (rho : F128) {Aux γ : Type}

/-- The compiled relation of the artificial instance at `2 ^ 16` words: the model of the Pallas
side at the pad addresses of the fixture of the old key, for the empty circuit, the zero gate
and no limb. -/
noncomputable def recovery16InstanceCompiled :
    Compiled (Profile.recovery [2, 3, 4, 5, 3] 0) PallasBaseField Fp64.Fq2 Unit
      ((Fin Geometry.recovery16.pins → F128) × (Fin Geometry.recovery16.pins → F128))
      (Fin Geometry.recovery16.pins → F128) :=
  PadAddresses.pallasCompiled (Wit := Unit) (recoveryAddresses 3703040) 29853 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 fq2Quadratic 44
    (fun _ _ _ => false) pallasCanon 20 13 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0)

/-- The real game of the artificial instance at `2 ^ 16` words: `recovery16PallasRealGame` at
the choices listed at `Recovery16InstanceStatement`, for the statement `()` and the witness
`()`. -/
noncomputable def recovery16InstanceReal (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  recovery16PallasRealGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
    (p := Profile.recovery [2, 3, 4, 5, 3] 0) (pointsReading (Stmt := Unit) Geometry.recovery16)
    (fun _ => 0) Unit (recoveryAddresses 3703040) 29853 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (fun _ _ => True) recovery16_instance_words () () c pre post

/-- The simulated game of the artificial instance at `2 ^ 16` words: `recovery16PallasSimGame`
at the same choices, for the statement `()`. -/
noncomputable def recovery16InstanceSim (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  recovery16PallasSimGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
    (p := Profile.recovery [2, 3, 4, 5, 3] 0) (pointsReading (Stmt := Unit) Geometry.recovery16)
    (fun _ => 0) Unit (recoveryAddresses 3703040) 29853 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) recovery16_instance_words () c pre post

/-- One attempt of the simulator of the artificial instance at `2 ^ 16` words:
`recovery16SimView` at the same choices, a function of the randomness of the simulator. -/
noncomputable def recovery16InstanceSimView :=
  recovery16SimView (P := recovery16InstanceCompiled basis dual rho) (fun _ => 0) Unit recoverySteps
    []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (pointsReading (Stmt := Unit) Geometry.recovery16) (fun _ => []) (fun _ => [])
    recovery16_instance_words ()

set_option maxRecDepth 8192 in
/-- The simulated game of the instance runs `recovery16InstanceSimView` at most `c` times: the
function of `recovery16_instance_sim_view_exists` is the simulator of the game. -/
theorem recovery16InstanceSim_eq_run (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    recovery16InstanceSim basis dual rho c pre post =
      fsOpenRunGame
        (blake2sLayoutFormat₃
          ((keyWorkChains Geometry.recovery16 64 64 recoverySteps 128 recovery16Bits
            (pointsReading (Stmt := Unit) Geometry.recovery16).nh [] (fun _ _ _ => []) (fun _ _ =>
              [])
            (fun _ _ => []) (fun _ => [])).rules.layout 18 17) (fun _ _ => [])
          (fun _ _ => [])) c
        (recovery16InstanceSimView basis dual rho) pre post :=
  rfl

/-- The statement of the artificial instance at `2 ^ 16` words: the real game and the simulated
game of `recovery16_pallas_rom_numeric_successOnly_finite_security`, at the choices below, are
within `1 / 2 ^ 149`, for the cap `c` and the observer `pre`, `post`.

What is of the opening at `2 ^ 16` words: the geometry `Geometry.recovery16`, the placement
`recovery16S`, the data layout `recovery16Layout`, the pivots, trees of `2 ^ 18` and `2 ^ 17`
rows, the bits `recovery16Bits` of the 18 searches of the opening, and the caps of the model.

What is of the old key of `2 ^ 15` words, **and not of a production relation**: the profile
`Profile.recovery [2, 3, 4, 5, 3] 0` of the single relation of the revision `aebabca8`, with its
`715` samples of the step list, the sites `recoverySteps` with their `356` searches of the compact
proof and `40` of the circuit transcript, the first pad address `3703040` of its fixture, 44 data
columns, `29853` witness words of `2 ^ 7` bits, and the Pallas base field. So the relation of the
instance is a miniature placed in the opening at `2 ^ 16` words: its `30720` committed words are
fewer than the `63488` that the opening holds, and fewer than those of the production keys of this
size. The instances at the profiles of the production keys are in `KeyProfilesRom.lean`.

What is artificial, as at `FinalInstance.FinalInstanceStatement`: the statement and the witness
are `Unit` and the relation is `True`; the binary circuit is `emptyCircuit` with zero weights;
the Pallas side has no slot and no limb, and its gate is zero; the bits of the witness are
`false`; the header is the binding points alone (`pointsReading`); the encodings and the Merkle
paths are empty; the quadratic coefficient is `0`, the generator `1`, `Why` is `Unit`; the basis
is any trace-dual basis. -/
def Recovery16InstanceStatement (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : Prop :=
  EventClose (recovery16InstanceReal basis dual rho c pre post) (recovery16InstanceSim basis dual
    rho c pre post)
    (1 / 2 ^ 149)

/-- **The hypotheses of the zero-knowledge statement at `2 ^ 16` words, in the circuit-fact
form, hold together.** For a trace-dual basis, at most `2 ^ 10` attempts and an observer that
asks each oracle at most `2 ^ 64` times in each phase, `Recovery16InstanceStatement` holds. The
proof applies `recovery16_pallas_rom_numeric_successOnly_finite_security` and proves each of its
other hypotheses for the choices listed at `Recovery16InstanceStatement`: `KeyNumbers`
(`recovery_keyNumbers`), the limbs, `hshape`, `hread`, `hcirc`, `hrel`, the header, the
encodings, and `hT` with the counts `356 ≤ 370` and `40 ≤ 43` (`recoverySteps_sized_profile`).

It is a consistency check. `hread`, `hcirc` and `hrel` hold because the circuit has no gate and
the Pallas gate is zero; nothing follows for a circuit that constrains its bits. The profile is
that of the old single relation, not of a production relation. -/
theorem recovery16_instance_rom_numeric_successOnly_finite_security
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    Recovery16InstanceStatement basis dual rho c pre post := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 29853 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  exact recovery16_pallas_rom_numeric_successOnly_finite_security
    (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit) (p := Profile.recovery [2, 3, 4, 5, 3] 0)
    (pointsReading (Stmt := Unit) Geometry.recovery16) (fun _ => 0) Unit (recoveryAddresses 3703040)
      29853 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (Satisfies := fun _ _ => True) recovery16_instance_words
    (recovery_keyNumbers 3703040 0 Ft) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 22 by norm_num) hend
    (by decide +kernel) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      change gateSum [2, 3, 4, 5, 3] 15 _ = _
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.recovery16) (by simp) (by simp) (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num)) (by norm_num) instance_samples_le
    (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial hc hpre hpost
    hQ₁ hQ₃

/-- **The real game of the artificial instance at `2 ^ 16` words publishes.** For a trace-dual
basis, `c ≤ 2 ^ 10` attempts and an observer that asks each oracle at most `2 ^ 64` times before
the proof and reports whether it got one, the prover of the instance publishes no proof with
probability at most `(187 / 10 ^ 6) ^ c + 1 / 2 ^ 149`. It is
`recovery16_pallas_rom_exhaustion_tier2_prob_le` at the key of `Recovery16InstanceStatement`,
with every hypothesis proved: those of
`recovery16_instance_rom_numeric_successOnly_finite_security`, and the searches of the compact
proof of at most 9 bits, the one sacrifice with a Pallas challenge and the 18 with a challenge
of `F128` of the profile (`recovery_stopCounts`), and the size `PALLAS_BASE_CARD` of the Pallas
base field between `2 ^ 128` and `2 ^ 256`.

So the hypotheses of the zero-knowledge statement and of the completeness statement at `2 ^ 16`
words hold together, and the two games are not both silent. It is a consistency check on an
artificial key. -/
theorem recovery16_instance_exhaustion_tier2_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (recovery16InstanceReal basis dual rho c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (187 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 29853 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact recovery16_pallas_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit) (p := Profile.recovery [2, 3, 4, 5, 3] 0)
    (pointsReading (Stmt := Unit) Geometry.recovery16) (fun _ => 0) Unit (recoveryAddresses 3703040)
      29853 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (Satisfies := fun _ _ => True) recovery16_instance_words
    (recovery_keyNumbers 3703040 0 Ft) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 22 by norm_num) hend
    (by decide +kernel) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      change gateSum [2, 3, 4, 5, 3] 15 _ = _
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.recovery16) (by simp) (by simp) (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num)) (by norm_num) hinokiCompactBits_le
    instance_samples_le instance_stops.1 instance_stops.2
    (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial
    PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- **The simulator of the artificial instance at `2 ^ 16` words returns a view for some
randomness.** `recovery16_sim_view_exists` at the key of `Recovery16InstanceStatement`: one
attempt of the simulator fails with probability at most `187 / 10 ^ 6`. No hypothesis is left,
not even the trace-dual basis: the simulator reads no witness and no table. -/
theorem recovery16_instance_sim_view_exists : ∃ ρ, recovery16InstanceSimView basis dual rho ρ ≠ none
  := by
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact recovery16_sim_view_exists (P := recovery16InstanceCompiled basis dual rho) (fun _ => 0)
    Unit
    recoverySteps [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (pointsReading (Stmt := Unit) Geometry.recovery16) (fun _ => []) (fun _ => [])
    recovery16_instance_words (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num)) (by norm_num) hinokiCompactBits_le
    instance_stops.1 instance_stops.2 () PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel)
    (by decide +kernel)

end Recovery16Instance

/-- **The hypotheses of the zero-knowledge statement and of the completeness statement at `2 ^
16` words, in the circuit-fact form, hold together, and the simulator returns a view.** There is
a trace-dual basis for which, at the artificial key of `Recovery16InstanceStatement`:

* the real game and the simulated game are within `1 / 2 ^ 149`, for every cap `c ≤ 2 ^ 10` and
  every observer that asks each oracle at most `2 ^ 64` times in each phase;
* the real game publishes no proof with probability at most `(187 / 10 ^ 6) ^ c + 1 / 2 ^ 149`;
* the simulator returns a view for some randomness.

The basis is that of `Checks.exists_dualBasis`, so it is not computed. It is a consistency check
of the hypotheses of `recovery16_pallas_rom_numeric_successOnly_finite_security` and of
`recovery16_pallas_rom_exhaustion_tier2_prob_le`, and nothing more: the opening is that of `2 ^
16` words, the profile and the sites of the step list are those of the old single relation (not
of a production relation), the circuit constrains nothing, and there is one witness. -/
theorem exists_recovery16_instance :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        (∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) → Recovery16InstanceStatement basis dual rho c pre post) ∧
        (∀ {Aux : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux}, pre.QueryBound q₁ → (∀ j, q₁ j ≤ 2 ^ 64) →
          (recovery16InstanceReal basis dual rho c pre
              fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
            (187 / 10 ^ 6) ^ c + 1 / 2 ^ 149) ∧
        ∃ ρ, recovery16InstanceSimView basis dual rho ρ ≠ none := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D,
    fun hc _ _ _ _ hpre hpost hQ₁ hQ₃ =>
      recovery16_instance_rom_numeric_successOnly_finite_security basis dual rho D hc hpre hpost hQ₁
        hQ₃,
    fun hc _ _ hpre hQ₁ => recovery16_instance_exhaustion_tier2_prob_le basis dual rho D hc hpre
      hQ₁,
    recovery16_instance_sim_view_exists basis dual rho⟩

end KeyInstance

/-! ## The artificial instance at `2 ^ 17` words -/

namespace KeyInstance

open FinalInstance CompElliptic.Fields.Pasta

/-- The committed words of the artificial instance fit the opening at `2 ^ 17` words: `29853`
witness words of the profile of the old key are `30720` committed words. -/
theorem recovery17_instance_words :
    dataWords (Profile.recovery [2, 3, 4, 5, 3] 0) 29853 ≤ 128512 :=
  (recovery_at_dataWords_le le_rfl 0).trans (by norm_num)

section Recovery17Instance

variable (basis dual : Fin 128 → F128) (rho : F128) {Aux γ : Type}

/-- The compiled relation of the artificial instance at `2 ^ 17` words: the model of the Pallas
side at the pad addresses of the fixture of the old key, for the empty circuit, the zero gate
and no limb. -/
noncomputable def recovery17InstanceCompiled :
    Compiled (Profile.recovery [2, 3, 4, 5, 3] 0) PallasBaseField Fp64.Fq2 Unit
      ((Fin Geometry.recovery17.pins → F128) × (Fin Geometry.recovery17.pins → F128))
      (Fin Geometry.recovery17.pins → F128) :=
  PadAddresses.pallasCompiled (Wit := Unit) (recoveryAddresses 3703040) 29853 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 fq2Quadratic 44
    (fun _ _ _ => false) pallasCanon 20 13 0 (fun _ => [])
    (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit) (fun _ _ _ => 0)
    (fun _ _ _ => 0)

/-- The real game of the artificial instance at `2 ^ 17` words: `recovery17PallasRealGame` at
the choices listed at `Recovery17InstanceStatement`, for the statement `()` and the witness
`()`. -/
noncomputable def recovery17InstanceReal (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  recovery17PallasRealGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
    (p := Profile.recovery [2, 3, 4, 5, 3] 0) (pointsReading (Stmt := Unit) Geometry.recovery17)
    (fun _ => 0) Unit (recoveryAddresses 3703040) 29853 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (fun _ _ => True) recovery17_instance_words () () c pre post

/-- The simulated game of the artificial instance at `2 ^ 17` words: `recovery17PallasSimGame`
at the same choices, for the statement `()`. -/
noncomputable def recovery17InstanceSim (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  recovery17PallasSimGame (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit)
    (p := Profile.recovery [2, 3, 4, 5, 3] 0) (pointsReading (Stmt := Unit) Geometry.recovery17)
    (fun _ => 0) Unit (recoveryAddresses 3703040) 29853 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) recovery17_instance_words () c pre post

/-- One attempt of the simulator of the artificial instance at `2 ^ 17` words:
`recovery17SimView` at the same choices, a function of the randomness of the simulator. -/
noncomputable def recovery17InstanceSimView :=
  recovery17SimView (P := recovery17InstanceCompiled basis dual rho) (fun _ => 0) Unit recoverySteps
    []
    (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (pointsReading (Stmt := Unit) Geometry.recovery17) (fun _ => []) (fun _ => [])
    recovery17_instance_words ()

set_option maxRecDepth 8192 in
/-- The simulated game of the instance runs `recovery17InstanceSimView` at most `c` times: the
function of `recovery17_instance_sim_view_exists` is the simulator of the game. -/
theorem recovery17InstanceSim_eq_run (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    recovery17InstanceSim basis dual rho c pre post =
      fsOpenRunGame
        (blake2sLayoutFormat₃
          ((keyWorkChains Geometry.recovery17 64 64 recoverySteps 128 recovery17Bits
            (pointsReading (Stmt := Unit) Geometry.recovery17).nh [] (fun _ _ _ => []) (fun _ _ =>
              [])
            (fun _ _ => []) (fun _ => [])).rules.layout 19 18) (fun _ _ => [])
          (fun _ _ => [])) c
        (recovery17InstanceSimView basis dual rho) pre post :=
  rfl

/-- The statement of the artificial instance at `2 ^ 17` words: the real game and the simulated
game of `recovery17_pallas_rom_numeric_successOnly_finite_security`, at the choices below, are
within `1 / 2 ^ 149`, for the cap `c` and the observer `pre`, `post`.

What is of the opening at `2 ^ 17` words: the geometry `Geometry.recovery17`, the placement
`recovery17S`, the data layout `recovery17Layout`, the pivots, trees of `2 ^ 19` and `2 ^ 18`
rows, the bits `recovery17Bits` of the 18 searches of the opening, and the caps of the model.

What is of the old key of `2 ^ 15` words, **and not of a production relation**: the profile
`Profile.recovery [2, 3, 4, 5, 3] 0` of the single relation of the revision `aebabca8`, with its
`715` samples of the step list, the sites `recoverySteps` with their `356` searches of the compact
proof and `40` of the circuit transcript, the first pad address `3703040` of its fixture, 44 data
columns, `29853` witness words of `2 ^ 7` bits, and the Pallas base field. So the relation of the
instance is a miniature placed in the opening at `2 ^ 17` words: its `30720` committed words are
fewer than the `128512` that the opening holds, and fewer than those of the production key of this
size. The instances at the profiles of the production keys are in `KeyProfilesRom.lean`.

What is artificial, as at `FinalInstance.FinalInstanceStatement`: the statement and the witness
are `Unit` and the relation is `True`; the binary circuit is `emptyCircuit` with zero weights;
the Pallas side has no slot and no limb, and its gate is zero; the bits of the witness are
`false`; the header is the binding points alone (`pointsReading`); the encodings and the Merkle
paths are empty; the quadratic coefficient is `0`, the generator `1`, `Why` is `Unit`; the basis
is any trace-dual basis.

**The region of 2560 words of this opening is NOT decided by the designers.** -/
def Recovery17InstanceStatement (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : Prop :=
  EventClose (recovery17InstanceReal basis dual rho c pre post) (recovery17InstanceSim basis dual
    rho c pre post)
    (1 / 2 ^ 149)

/-- **The hypotheses of the zero-knowledge statement at `2 ^ 17` words, in the circuit-fact
form, hold together.** For a trace-dual basis, at most `2 ^ 10` attempts and an observer that
asks each oracle at most `2 ^ 64` times in each phase, `Recovery17InstanceStatement` holds. The
proof applies `recovery17_pallas_rom_numeric_successOnly_finite_security` and proves each of its
other hypotheses for the choices listed at `Recovery17InstanceStatement`: `KeyNumbers`
(`recovery_keyNumbers`), the limbs, `hshape`, `hread`, `hcirc`, `hrel`, the header, the
encodings, and `hT` with the counts `356 ≤ 394` and `40 ≤ 44` (`recoverySteps_sized_profile`).

It is a consistency check. `hread`, `hcirc` and `hrel` hold because the circuit has no gate and
the Pallas gate is zero; nothing follows for a circuit that constrains its bits. The profile is
that of the old single relation, not of a production relation.

**The region of 2560 words of this opening is NOT decided by the designers.** -/
theorem recovery17_instance_rom_numeric_successOnly_finite_security
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    Recovery17InstanceStatement basis dual rho c pre post := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 29853 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  exact recovery17_pallas_rom_numeric_successOnly_finite_security
    (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit) (p := Profile.recovery [2, 3, 4, 5, 3] 0)
    (pointsReading (Stmt := Unit) Geometry.recovery17) (fun _ => 0) Unit (recoveryAddresses 3703040)
      29853 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (Satisfies := fun _ _ => True) recovery17_instance_words
    (recovery_keyNumbers 3703040 0 Ft) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 22 by norm_num) hend
    (by decide +kernel) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      change gateSum [2, 3, 4, 5, 3] 15 _ = _
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.recovery17) (by simp) (by simp) (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num)) (by norm_num) instance_samples_le
    (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial hc hpre hpost
    hQ₁ hQ₃

/-- **The real game of the artificial instance at `2 ^ 17` words publishes.** For a trace-dual
basis, `c ≤ 2 ^ 10` attempts and an observer that asks each oracle at most `2 ^ 64` times before
the proof and reports whether it got one, the prover of the instance publishes no proof with
probability at most `(48 / 10 ^ 6) ^ c + 1 / 2 ^ 149`. It is
`recovery17_pallas_rom_exhaustion_tier2_prob_le` at the key of `Recovery17InstanceStatement`,
with every hypothesis proved: those of
`recovery17_instance_rom_numeric_successOnly_finite_security`, and the searches of the compact
proof of at most 9 bits, the one sacrifice with a Pallas challenge and the 18 with a challenge
of `F128` of the profile (`recovery_stopCounts`), and the size `PALLAS_BASE_CARD` of the Pallas
base field between `2 ^ 128` and `2 ^ 256`.

So the hypotheses of the zero-knowledge statement and of the completeness statement at `2 ^ 17`
words hold together, and the two games are not both silent. It is a consistency check on an
artificial key.

**The region of 2560 words of this opening is NOT decided by the designers.** -/
theorem recovery17_instance_exhaustion_tier2_prob_le
    (D : DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho) {c : ℕ}
    (hc : c ≤ 2 ^ 10) {q₁ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    (hpre : pre.QueryBound q₁) (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) :
    (recovery17InstanceReal basis dual rho c pre
        fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
      (48 / 10 ^ 6) ^ c + 1 / 2 ^ 149 := by
  have Ft := recovery_fits_fixture (groups := [2, 3, 4, 5, 3]) (slackBits := 0) (W := 3703040)
    (by norm_num) (by norm_num)
  have hend : (recoveryAddresses 3703040).endBit ≤ 29853 * 2 ^ 7 := by
    rw [recoveryAddresses_endWord 3703040 (by norm_num) (by norm_num)]
    norm_num
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact recovery17_pallas_rom_exhaustion_tier2_prob_le
    (Fp := PallasBaseField) (Stmt := Unit) (Wit := Unit) (p := Profile.recovery [2, 3, 4, 5, 3] 0)
    (pointsReading (Stmt := Unit) Geometry.recovery17) (fun _ => 0) Unit (recoveryAddresses 3703040)
      29853 7
    (fun x i => Trace.tr 128 (dual i * x)) basis dual rho 1 44 (fun _ _ _ => false) pallasCanon
    20 13 0 (fun _ => []) (fun _ _ => ⟨fun _ => 0, 0, fun _ _ _ _ => 0⟩) (fun _ => emptyCircuit)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (fun _ => []) recoverySteps [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ => []) (Satisfies := fun _ _ => True) recovery17_instance_words
    (recovery_keyNumbers 3703040 0 Ft) D (show 2 ^ 7 ≤ 128 by norm_num)
    (show 7 ≤ 22 by norm_num) hend
    (by decide +kernel) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (fun _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit], by simp [emptyCircuit],
      by simp [emptyCircuit]⟩)
    (fun _ _ _ _ _ => ⟨by simp [emptyCircuit], by simp [emptyCircuit]⟩)
    (by
      intro cx w _ e
      change gateSum [2, 3, 4, 5, 3] 15 _ = _
      simp [gateSum, Gate.table, Gate.linear, Finset.sum_range_succ])
    (pointsReading_hall Geometry.recovery17) (by simp) (by simp) (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num)) (by norm_num) hinokiCompactBits_le
    instance_samples_le instance_stops.1 instance_stops.2
    (by simp) (by simp) (by simp) (by simp) (by simp) (x := ()) (w := ()) trivial
    PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel) (by decide +kernel) hc hpre hQ₁

/-- **The simulator of the artificial instance at `2 ^ 17` words returns a view for some
randomness.** `recovery17_sim_view_exists` at the key of `Recovery17InstanceStatement`: one
attempt of the simulator fails with probability at most `48 / 10 ^ 6`. No hypothesis is left,
not even the trace-dual basis: the simulator reads no witness and no table.

**The region of 2560 words of this opening is NOT decided by the designers.** -/
theorem recovery17_instance_sim_view_exists : ∃ ρ, recovery17InstanceSimView basis dual rho ρ ≠ none
  := by
  have : NeZero PALLAS_BASE_CARD := ⟨by decide⟩
  exact recovery17_sim_view_exists (P := recovery17InstanceCompiled basis dual rho) (fun _ => 0)
    Unit
    recoverySteps [] (fun _ _ _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ => [])
    (pointsReading (Stmt := Unit) Geometry.recovery17) (fun _ => []) (fun _ => [])
    recovery17_instance_words (recoverySteps_sized_profile 0)
    (hinokiCompactBits_length_le.trans (by norm_num)) (by norm_num) hinokiCompactBits_le
    instance_stops.1 instance_stops.2 () PALLAS_BASE_CARD (ZMod.card _) (by decide +kernel)
    (by decide +kernel)

end Recovery17Instance

/-- **The hypotheses of the zero-knowledge statement and of the completeness statement at `2 ^
17` words, in the circuit-fact form, hold together, and the simulator returns a view.** There is
a trace-dual basis for which, at the artificial key of `Recovery17InstanceStatement`:

* the real game and the simulated game are within `1 / 2 ^ 149`, for every cap `c ≤ 2 ^ 10` and
  every observer that asks each oracle at most `2 ^ 64` times in each phase;
* the real game publishes no proof with probability at most `(48 / 10 ^ 6) ^ c + 1 / 2 ^ 149`;
* the simulator returns a view for some randomness.

The basis is that of `Checks.exists_dualBasis`, so it is not computed. It is a consistency check
of the hypotheses of `recovery17_pallas_rom_numeric_successOnly_finite_security` and of
`recovery17_pallas_rom_exhaustion_tier2_prob_le`, and nothing more: the opening is that of `2 ^
17` words, the profile and the sites of the step list are those of the old single relation (not
of a production relation), the circuit constrains nothing, and there is one witness.

**The region of 2560 words of this opening is NOT decided by the designers.** -/
theorem exists_recovery17_instance :
    ∃ (basis dual : Fin 128 → F128) (rho : F128),
      DualBasis 128 (fun x i => Trace.tr 128 (dual i * x)) basis dual rho ∧
        (∀ {Aux γ : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ q₃ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp γ},
          pre.QueryBound q₁ → (∀ o aux, (post o aux).QueryBound q₃) → (∀ j, q₁ j ≤ 2 ^ 64) →
          (∀ j, q₃ j ≤ 2 ^ 64) → Recovery17InstanceStatement basis dual rho c pre post) ∧
        (∀ {Aux : Type} {c : ℕ}, c ≤ 2 ^ 10 → ∀ {q₁ : Blake2sOracle → ℕ}
          {pre : Blake2sComp Aux}, pre.QueryBound q₁ → (∀ j, q₁ j ≤ 2 ^ 64) →
          (recovery17InstanceReal basis dual rho c pre
              fun o _ => MultiOracleComp.pure o.isSome).toOuterMeasure {some false} ≤
            (48 / 10 ^ 6) ^ c + 1 / 2 ^ 149) ∧
        ∃ ρ, recovery17InstanceSimView basis dual rho ρ ≠ none := by
  obtain ⟨basis, dual, rho, D, -⟩ := exists_dualBasis (B := F128) (n := 128) F128.card
  exact ⟨basis, dual, rho, D,
    fun hc _ _ _ _ hpre hpost hQ₁ hQ₃ =>
      recovery17_instance_rom_numeric_successOnly_finite_security basis dual rho D hc hpre hpost hQ₁
        hQ₃,
    fun hc _ _ hpre hQ₁ => recovery17_instance_exhaustion_tier2_prob_le basis dual rho D hc hpre
      hQ₁,
    recovery17_instance_sim_view_exists basis dual rho⟩

end KeyInstance

end Recovery

end PQZcash.Hinoki.ZK
