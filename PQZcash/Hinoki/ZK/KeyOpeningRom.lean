module

public import PQZcash.Hinoki.ZK.RecoveryFinal
public import PQZcash.Hinoki.ZK.KeyOpeningSites
public import PQZcash.Hinoki.ZK.KeyOpeningHiding

@[expose] public section

/-!
# Zero knowledge in the random-oracle model, for the opening of any key

`RecoveryFinal.lean` states zero knowledge of the designed prover in the random-oracle model
at one opening, that of `2 ^ 15` words, for the step list of one key. This file states it for
every geometry, placement and data layout, at the openings of the four Recovery keys of
`KeyOpening.lean` with the placement S′ on the trailing-zero layout of the Rust at `9e958c4c` (a
design; see the last item of "What is not shown"), and at the opening of the key switch of
`KeyOpeningFull.lean`.

Three statements are kept apart for the proof system. This file has the third only.

1. Hiding given the check: `KeyOpeningHiding.lean`. Exact, no probability.
2. Completeness of the retry policy: `KeyOpeningComplete.lean` for the pruned check alone,
   `KeyOpeningRomComplete.lean` for the hashed prover.
3. **Zero knowledge of the hashed prover in the random-oracle model** (here): the real game
   and a simulated game that takes no witness are close on every event.

## The profile is a parameter

The scope of this development is the proof system, not one circuit. The theorems here take
the profile `p`, the compiled relation `P`, the tables and the relation as parameters, and
what they need of them as hypotheses:

* `TF : TableFacts …`, the facts on the steps of the clear prover with tables. It is proved
  here for no circuit.
* `hT : T.Sized r cbits nc`, the sizes of the sites `T` of the step list: `r` blocks of
  streams, the samples of the step list of `p`; `cbits.length` searches of the compact proof;
  `nc` searches of the circuit transcript. At `2 ^ 15` words the sites are a table read off
  the Rust (`recoverySteps`). At the other openings **the schedule is sizes only and not a
  site-by-site reading of the Rust** (`KeyOpeningSites.lean`).

The profiles of the five production keys of the Rust at `9e958c4c` are in `KeyProfiles.lean`, as
measured literals, and `KeyProfilesRom.lean` has the statements at those profiles, at the openings
of this file for the four Recovery keys and at the key switch of `KeyOpeningFull.lean`: `hT` is
proved there for the sites `StepSites.ofProfile` of each profile, and `TF` from facts on the
compiled circuit, which stay hypotheses. No theorem says that a production relation
has such a profile, or that its circuit has those facts.

## Both orders of the transcript

The games take the head `head`: the items that the witness-binding chain and the opening chain
absorb before the first root (`rustWorkChains`, `WorkChainsShape.lean`). Every statement here,
and in every file that points to this section, holds for every `head` whose items are shorter
than `2 ^ 64` bytes (`hhead`), so in both orders. With `head = []` the two chains absorb the
root first: the order of upstream `main` (`rustWorkChains_head_nil`). With `head` the items of
the policy that the key fixes, it is the order of the transcripts precomputed at key generation,
proposed on a local branch of the Rust. The artificial instances (`KeyOpeningInstance.lean`,
`KeyProfilesRom.lean`) take `head = []`.

## Results

For every geometry `G`, placement `S` and data layout `D`:

* `keyRealGame`, `keySimGame`: the two games.
* `key_rom_successOnly_finite_security`: they are within
  `c * X * (A + 8 * Tt) / 2 ^ 256`, `X = Q₁ + Q₃ + c * (Tt + M)`, for `c` attempts, budgets
  `Q₁`, `Q₃` and at most `Tt` blocks in an attempt.
* `opening_rom_successOnly_finite_security`: the same for a `KeyOpening` and its layout.
* `key_numeric_error_bound_le`: the number for `c ≤ 2 ^ 10` and budgets `2 ^ 64`.

At each Recovery key: `…RealGame` and `…SimGame`, the two games at the opening of the key, for
committed words that fill its blocks (`hblocks`); `…_rom_successOnly_finite_security`, the closed
form; `…_rom_numeric_successOnly_finite_security_of_le`, the number for a step list with at most
the searches of the key; and `…_rom_numeric_successOnly_finite_security`, the number at the sizes
of the key (`KeySizes`: data words and counts of searches measured at `9e958c4c`, not a profile).

| Prefix | `hblocks` | trees | squeezes | blocks of an attempt | `KeySizes` |
| --- | --- | --- | --- | --- | --- |
| `joinSplit2_` | 242 of 258 | `2 ^ 18`, `2 ^ 17` | 260 | 286000379 | 30916, 357 + 18 + 40 |
| `orchardRecovery_` | 270 of 286 | `2 ^ 18`, `2 ^ 17` | 261 | 286917901 | 34525, 369 + 18 + 41 |
| `saplingRecovery_` | 406 of 422 | `2 ^ 18`, `2 ^ 17` | 264 | 287245597 | 51931, 370 + 18 + 43 |
| `joinSplit5_` | 542 of 559 | `2 ^ 19`, `2 ^ 18` | 265 | 473498939 | 69332, 394 + 18 + 44 |

`M` and `A` are `2 ^ 20` and `2 ^ 22`, and `2 ^ 21` and `2 ^ 23` at IronwoodJoinSplit with five
inputs. The caps of the loops of the positions are `64`, and every number is `1 / 2 ^ 149`.
**The region of 2176 words of the opening of IronwoodJoinSplit with five inputs is NOT decided by
the designers** (`KeyOpening.lean`).

At the key switch (`2 ^ 13` words, trees `2 ^ 13`, caps `128`, `M = 2 ^ 15`, `A = 2 ^ 18`, at
most 34670188 blocks): `keySwitch_rom_successOnly_finite_security`,
`keySwitch_rom_numeric_successOnly_finite_security` (`1 / 2 ^ 152`) and, at the sizes of the
key, `keySwitchKey_rom_numeric_successOnly_finite_security` (`3692` data words, `352` searches).
Completeness of the retry policy at the key switch is in `KeyOpeningSwitchDegree.lean`, with no
hypothesis on the positions and a weak constant.

The numbers are for at most `2 ^ 10` attempts, `2 ^ 64` queries to each oracle before and
after the proof, and at most `2 ^ 16` samples of the header reading and the step list.

At `2 ^ 15` words the statement is `recovery_final_rom_successOnly_finite_security`. Its games are
the games of this file by definition (`finalRealGame_eq_keyRealGame`, `finalSimGame_eq_keySimGame`).
Its number of blocks, `3 * n + 193465618`, is `82` less than `keyBlocks` gives
(`recovery15_keyBlocks`), so it keeps its own proof.

The sections of the four keys and of the key switch are written out in full, one per opening,
and differ only in the numerals of each key.

## What is not shown

* Completeness: `KeyOpeningRomComplete.lean`, at the four Recovery keys.
* The hypotheses `TF` and `hT` for a relation of Hinoki, at any size.
* The corollaries for the model of the Pallas side, which replace `TF` by integers of the key
  and facts on the compiled circuit: `KeyOpeningRomPallas.lean`, at the five openings and at
  the sizes of each key. `KeyOpeningInstance.lean` shows, at each Recovery key, that their
  hypotheses hold together for an artificial key.
* Everything that `recovery_final_rom_successOnly_finite_security` lists as idealized or as a
  difference from the transcript of the Rust: the hash is modelled by random oracles of the
  BLAKE2s suite, the weights of the cell bindings ask no oracle, the caps of the searches and
  of the loops of the positions are of the model, the binding points are header samples.
* An adaptive statement, many proofs, a quantum observer, and the prover of the Rust.
* These statements on the Rust's message of `2 ^ n` words at the four Recovery keys: they are
  about the prefix model of `KeyOpening.lean`. `TailZeroRows.lean` proves that the disclosures
  of the message, read on the model's words extended by zeros, are the model's, and
  `TailZeroHiding.lean` proves hiding of one attempt on the message; that the Rust's prover
  commits to that extension is a reading. No published Rust revision implements the placement
  S′; a local branch does.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Checks RustDecoder
  GoodProb
open scoped ENNReal

/-! ## The two games -/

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
  {Aux γ : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin G.pins → F128)) (Fin G.pins → F128))
  (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "ℰ" =>
  rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p

local notation "𝒦" => rustCode (Hd := (Hd × (Fin G.pins → F128))) (G := G) Novel.beta128 k h₁
  h₂ K₀ K₁ hq₀ hq₁

local notation "𝔏" => keyWorkChains G K₀ K₁ T cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame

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

/-- **The real game at a key opening.** The observer `pre` asks the random oracles of the
BLAKE2s suite (`Blake2s.lean`). Then the hashed prover `workProver₃` runs at most `c` attempts
on the statement `x` and the witness `w`. An attempt draws the prover's own randomness (the
draws of the step list and uniform pads) and two seeds for the salts of the two trees,
computes its challenges, its searches and its positions by hash calls in the format of the
layout `keyWorkChains G K₀ K₁ T cap bb R₀.nh`, and passes when no step stops it and the public
check `workGood` holds. The observer `post` receives the proof of the first attempt that
passed, or `none`, and asks the oracles again.

It is `fsOpenSeededGame` with these parameters: the geometry `G`, the placement `S`, the data
layout `D`, the pivots `piv`, trees of `2 ^ h₁` and `2 ^ h₂` rows, the caps `K₀`, `K₁` of the
two loops of the positions, wide challenges of `k` blocks, the basis `Novel.beta128`, the
header reading `R₀.withPoints`, the sites `T` of the step list, the cap `cap` of the searches
that have none in the Rust, and the bits `bb` of the searches of the opening. `finalRealGame`
(`RecoveryFinal.lean`) is this game at the opening of `2 ^ 15` words
(`finalRealGame_eq_keyRealGame`). -/
noncomputable def keyRealGame (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsOpenSeededGame (κ := Blake2sOracle.rowSalts) (Sd := Digest × Digest)
    (twoSeedInput (saltBlocks h₁)) (saltBlocks h₁ + saltBlocks h₂) (blake2sSaltExpand h₁ h₂)
    (workProver₃ (P := P) ℰ Why D piv Src Cm M₀ Sat (𝔏).rules paths₁ paths₂ ser serO 𝒦 𝔚₁ 𝔚₂
      𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps x w)
    (weaveRules (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps
      (sqRules₃ (P := P) ℰ Why D piv Src Cm M₀ Sat 𝔚₁ 𝔚₂ 𝔚₃ x w (stop₂ G h₁)
        (stop₃ G K₀ K₁ h₂)) 𝔍₁ 𝔍₂ 𝔍₃) c
    ((prodLaw (tapes (ℰ).laws (schedule p)).prover (uniform (S.PadIdx → F128))).map
      fun ω => ((ω, default), default, default))
    (workGood (𝔏).st₁.steps (𝔏).st₂.steps (𝔏).st₃.steps (𝔚₁).sum (𝔚₂).sum (𝔚₃).sum 𝔍₁ 𝔍₂ 𝔍₃
      (romGood₃ h₁ h₂)) pre post

/-- **The simulated game at a key opening.** It is the real game with the prover replaced by
the simulator `workSimView₃`: a function of the statement `x` and of uniform randomness that
returns a view or `none`. The game `fsOpenRunGame` runs it at most `c` times, programs the
oracles with the first view it returns, and hands the proof of that view to the observer.
Neither a witness, nor a relation, nor the source `Src` of the tables is an argument of this
definition. -/
noncomputable def keySimGame (x : Stmt) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  fsOpenRunGame (blake2sLayoutFormat₃ ((𝔏).rules.layout h₁ h₂) paths₁ paths₂) c
    (workSimView₃ (P := P) ℰ Why D piv ser serO 𝔚₁ 𝔚₂ 𝔚₃ (𝔏).st₁.steps (𝔏).st₂.steps
      (𝔏).st₃.steps
      (wideSlices (P := P) ℰ Why D
        (rustCode_reads R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p))
      (stop₂ G h₁) (stop₃ G K₀ K₁ h₂) 𝔍₁ 𝔍₂ 𝔍₃ x) pre post

/-! ## The statement for every geometry, placement and data layout -/

omit [Fintype Fp] [Fintype Fq2] in
/-- The three stages of `keyWorkChains` squeeze `R₀.nh + pins + r + a₁`, `a₂` and `a₃` blocks,
for the sizes `a₁`, `a₂`, `a₃` of the opening and a step list of `r` samples. -/
theorem key_stage_sums {a₁ a₂ a₃ : ℕ} (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃) :
    (𝔚₁).sum = R₀.nh + G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ ∧
      (𝔚₂).sum = a₂ ∧ (𝔚₃).sum = a₃ :=
  ⟨hO.sum₁ _, hO.sum₂, hO.sum₃⟩

omit [Fintype Fp] [Fintype Fq2] in
/-- **The blocks of an attempt at a key opening are at most `keyBlocks`**: the squeezes of the
three stages and the rounds of the stages that are not squeezes. -/
theorem key_blocks_le {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc) :
    (𝔚₁).sum + 𝔍₁ + ((𝔚₂).sum + 𝔍₂) + ((𝔚₃).sum + 𝔍₃) ≤
      keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
        (R₀.nh + G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ + a₂ + a₃) := by
  obtain ⟨s₁, s₂, s₃⟩ := key_stage_sums (Fp := Fp) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ (p := p) hO
  have hsb := keyWorkChains_searchBlocks_le cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame hO hT
  rw [s₁, s₂, s₃]
  unfold keyBlocks
  omega

/-- **Zero knowledge of the designed prover in the random-oracle model, for every geometry,
placement and data layout, and every step list with given sizes.** Let `x`, `w` satisfy `Sat`.
The real game `keyRealGame` and the simulated game `keySimGame` give every event probabilities
that differ by at most `c * X * (A + 8 * Tt) / 2 ^ 256`, with `X = Q₁ + Q₃ + c * (Tt + M)`.
Here `c` is the cap on the attempts, `Q₁` and `Q₃` bound the queries of the observer to each
oracle before and after the proof, `Tt` bounds the blocks that one attempt reads from the
transcript oracle (`hTt`, through `keyBlocks`), and `M`, `A` are numbers of the heights of the
two trees (`hM`, `hA`).

This is statement 3 of three that are kept apart. It is not hiding given the check
(`KeyOpeningHiding.lean`) and not completeness: it holds also for parameters on which no
attempt passes.

**The profile and the relation are parameters, and what the theorem needs of them are hypotheses.**
`KeyProfilesRom.lean` has the numeric forms of this statement at the measured profiles of the five
production keys (`KeyProfiles.lean`).

* `TF : TableFacts`: the facts on the steps of the clear prover with tables, for the profile
  `p`, the compiled relation `P`, the source `Src`, the committed rows `Cm`, the prover model
  `M₀` and the relation `Sat`. It is not proved here for any circuit. For the model of the
  Pallas side it follows from facts on the gates and on the relation, as in
  `recovery_pallas_rom_full_work_plain_rust_run_successOnly_finite_security`.
* `hT : T.Sized …`: the sites `T` of the step list are good, have as many blocks of streams as
  the step list of `p` has samples for the decoder of the Rust, and their searches are, up to
  order, `cbits.length` searches of the compact proof with the bits `cbits` and `nc` searches
  of the circuit transcript. `T` is not shown to be the schedule of any prover of the Rust.
* `hO : OpenSized …`: the sizes of the opening at `G` with the caps `K₀`, `K₁`. It is proved at
  the four Recovery keys of `KeyOpening.lean` and at the key switch of `KeyOpeningFull.lean`
  (`KeyOpeningSites.lean`), and at `2 ^ 15` words (`RecoverySites.lean`).

The other hypotheses: `hall₀`, every header of `R₀` is the header of some blocks; `hq`, level
1 opens a position; `hser`, `hserO`, `hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`, the
encodings are shorter than `2 ^ 64` bytes; `hbb`, a search of the opening has fewer than
`2 ^ 32` bits; `hsize`, an attempt has at most `2 ^ 64` blocks; `hh₁`, `hh₂`, the heights are
at most `H`; `hX`, the entries of an oracle are few enough for the bound to be below `1`; the
budgets `hpre`, `hpost`, `hQ₁`, `hQ₃`.

The scope is that of
`recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security`, of which this is
the instance at the layout `keyWorkChains`, with the distance in closed form
(`work_error_bound_le`): the designed prover with the placement `S`, the pruned public check
with the reject of a zero coin, and retry; a success-only view of one published proof; a
statement fixed before the oracles are drawn; classical random oracles. The differences from
the transcript of the Rust that its docstring lists remain. The bound is not tight. -/
theorem key_rom_successOnly_finite_security
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin G.pins → F128))
      (Fin G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header G.pins)) (ℰ).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc (2 * G.lanes₀ + 2 * G.lanes₁ + 4) cap bb
      (R₀.nh + G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ + a₂ + a₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 18 ≤ A)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyRealGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO Src T cap bb
        stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keySimGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO T cap bb stmt
        head hdr hdrO₁ hdrO₂ frame x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hN := (key_blocks_le (Fp := Fp) R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ T cap bb stmt head hdr hdrO₁
    hdrO₂ frame (p := p) hO hT).trans hTt
  have hu : UInt64.size = 2 ^ 64 := rfl
  have hmono : c * (Q₁ + Q₃ + c * ((𝔚₁).sum + 𝔍₁ + ((𝔚₂).sum + 𝔍₂) + ((𝔚₃).sum + 𝔍₃) + M)) *
      (A + 8 * ((𝔚₁).sum + 𝔍₁ + ((𝔚₂).sum + 𝔍₂) + ((𝔚₃).sum + 𝔍₃))) ≤
        c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) :=
    Nat.mul_le_mul
      (Nat.mul_le_mul_left _
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hN _)) _))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hN) _)
  have hX' : 2 ^ H * (2 * (Q₁ + Q₃ +
      c * ((𝔚₁).sum + 𝔍₁ + ((𝔚₂).sum + 𝔍₂) + ((𝔚₃).sum + 𝔍₃) + M))) ≤ 2 ^ 256 :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hN _)) _))).trans hX
  refine (recovery_model_rom_full_work_plain_rust_run_successOnly_finite_security (P := P)
    R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why D piv paths₁ paths₂ ser serO 𝔏
    (keyWorkChains_valid cap bb R₀.nh stmt head hdr hdrO₁ hdrO₂ frame hT.good hO hbb hstmt hhead
      hhdr hhdrO₁ hhdrO₂ hframe) Cm M₀ Sat TF (withPoints_hall R₀ hall₀) hq hser hserO hO.width
    𝔍₁ 𝔍₂ 𝔍₃ (by omega) (by omega) (by omega) hw c hpre hpost).mono ?_
  refine (work_error_bound_le h₁ h₂ H M A hh₁ hh₂ hM hA _ _ _ c Q₁ Q₃ q₁ q₃ hQ₁ hQ₃ hX').trans
    ?_
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr hmono) _

end Generic

/-! ## The statement for an opening -/

section Opening

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} (O : KeyOpening)
  {header : Stmt → HC → Hd} (R₀ : HeaderReading Stmt HC Hd header O.G) (fq2 : Block → Fq2)
  (k : ℕ) [NeZero k] (h₁ h₂ K₀ K₁ : ℕ) (hq₀ : O.G.queries₀ ≤ 2 ^ h₁)
  (hq₁ : O.G.queries₁ ≤ 2 ^ h₂) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin O.G.pins → F128)) (Fin O.G.pins → F128)}
  (piv : Fin O.G.pins → O.S.PadIdx)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser serO : RoundMsg (Fin O.G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Aux γ : Type}
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin O.G.pins → F128)) (Fin O.G.pins → F128))
  (T : StepSites) (cap : ℕ) (bb : ℕ → ℕ) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-- **Zero knowledge of the designed prover in the random-oracle model, for a key opening `O`
and a step list with given sizes.** `key_rom_successOnly_finite_security` at the geometry and
the placement of `O` and the data layout `O.layout`, for every profile and compiled relation
whose committed words fit beside the region of `O` (`hfit`). The hypotheses, the scope and
what is not shown are those of that theorem: the profile is a parameter, and `TF`, `hT` and
`hO` are hypotheses. -/
theorem opening_rom_successOnly_finite_security
    (hfit : dataWords p P.witnessWords + O.region ≤ O.words)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin O.G.pins → F128))
      (Fin O.G.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header O.G.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 k h₁ h₂ K₀ K₁ hq₀ hq₁ p).laws
      Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hq : 0 < O.G.queries₁) (hser : ∀ msg, (ser msg).length < 2 ^ 64)
    (hserO : ∀ msg, (serO msg).length < 2 ^ 64) {a₁ a₂ a₃ nc : ℕ} {cbits : List ℕ}
    (hO : OpenSized O.G K₀ K₁ k a₁ a₂ a₃)
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hbb : ∀ i, bb i < 2 ^ 32) (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64)
    (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc (2 * O.G.lanes₀ + 2 * O.G.lanes₁ + 4) cap bb
      (R₀.nh + O.G.pins + nRounds (kind p) rustCnt (schedule p) + a₁ + a₂ + a₃) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {H M A : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H)
    (hM : 2 * (2 ^ h₁ + 2 ^ h₂) ≤ M) (hA : 9 * (2 ^ h₁ + 2 ^ h₂) + 18 ≤ A)
    {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ) {q₁ q₃ : Blake2sOracle → ℕ}
    {pre : Blake2sComp Aux} {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : 2 ^ H * (2 * (Q₁ + Q₃ + c * (Tt + M))) ≤ 2 ^ 256) :
    EventClose
      (keyRealGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why (O.layout p P.witnessWords hfit) piv paths₁
        paths₂ ser serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post)
      (keySimGame R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why (O.layout p P.witnessWords hfit) piv paths₁
        paths₂ ser serO T cap bb stmt head hdr hdrO₁ hdrO₂ frame x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
  key_rom_successOnly_finite_security R₀ fq2 k h₁ h₂ K₀ K₁ hq₀ hq₁ Why _ piv paths₁ paths₂ ser
    serO Src T cap bb stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀ hq hser hserO hO hT hbb
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hTt hsize hh₁ hh₂ hM hA hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃ hX

end Opening

/-! ## The number -/

/-- **The distance is at most `1 / 2 ^ d` for at most `2 ^ 10` attempts and `2 ^ 64` queries**,
when the product of the closed form at `c = 2 ^ 10` is at most `2 ^ e` and `e + d = 256`. The
number is a bound that is proved, not the distance of the two games. -/
theorem key_numeric_error_bound_le {c Tt M A e d : ℕ} (hc : c ≤ 2 ^ 10)
    (hnum : 2 ^ 10 * (2 ^ 64 + 2 ^ 64 + 2 ^ 10 * (Tt + M)) * (A + 8 * Tt) ≤ 2 ^ e)
    (hed : e + d = 256) :
    (((c * (2 ^ 64 + 2 ^ 64 + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤
      1 / 2 ^ d := by
  have hmul : c * (2 ^ 64 + 2 ^ 64 + c * (Tt + M)) * (A + 8 * Tt) ≤ 2 ^ e :=
    (Nat.mul_le_mul_right _
      (Nat.mul_le_mul hc (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _))).trans hnum
  have h0 : ((2 : ℝ≥0∞) ^ e) ≠ 0 := by positivity
  have ht : ((2 : ℝ≥0∞) ^ e) ≠ ⊤ := by finiteness
  calc ((c * (2 ^ 64 + 2 ^ 64 + c * (Tt + M)) * (A + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤
        ((2 ^ e : ℕ) : ℝ≥0∞) / 2 ^ 256 := ENNReal.div_le_div_right (Nat.cast_le.mpr hmul) _
    _ = 2 ^ e * 1 / (2 ^ e * 2 ^ d) := by
      rw [← pow_add, mul_one, hed, Nat.cast_pow, Nat.cast_ofNat]
    _ = 1 / 2 ^ d := ENNReal.mul_div_mul_left _ _ h0 ht

/-! ## The sizes -/

/-- An opening of IronwoodJoinSplit with two inputs reads its `32` positions of level 0 in a tree of
`2 ^ 18` rows. -/
theorem joinSplit2_queries₀_le : Geometry.joinSplit2.queries₀ ≤ 2 ^ 18 := by decide

/-- An opening of IronwoodJoinSplit with two inputs reads its `25` positions of level 1 in a tree of
`2 ^ 17` rows. -/
theorem joinSplit2_queries₁_le : Geometry.joinSplit2.queries₁ ≤ 2 ^ 17 := by decide

/-- The pivots at IronwoodJoinSplit with two inputs: the cube pads of cube block `0`, as
`recoveryPiv` at `2 ^ 15` words. A choice of the model. -/
def joinSplit2Piv : Fin Geometry.joinSplit2.pins → joinSplit2S.PadIdx :=
  cubePiv joinSplit2S ⟨0, by decide⟩

/-- An opening of OrchardRecovery reads its `33` positions of level 0 in a tree of `2 ^ 18` rows. -/
theorem orchardRecovery_queries₀_le : Geometry.orchardRecovery.queries₀ ≤ 2 ^ 18 := by decide

/-- An opening of OrchardRecovery reads its `26` positions of level 1 in a tree of `2 ^ 17` rows. -/
theorem orchardRecovery_queries₁_le : Geometry.orchardRecovery.queries₁ ≤ 2 ^ 17 := by decide

/-- The pivots at OrchardRecovery: the cube pads of cube block `0`, as `recoveryPiv` at `2 ^ 15`
words. A choice of the model. -/
def orchardRecoveryPiv : Fin Geometry.orchardRecovery.pins → orchardRecoveryS.PadIdx :=
  cubePiv orchardRecoveryS ⟨0, by decide⟩

/-- An opening of SaplingRecovery reads its `36` positions of level 0 in a tree of `2 ^ 18` rows. -/
theorem saplingRecovery_queries₀_le : Geometry.saplingRecovery.queries₀ ≤ 2 ^ 18 := by decide

/-- An opening of SaplingRecovery reads its `27` positions of level 1 in a tree of `2 ^ 17` rows. -/
theorem saplingRecovery_queries₁_le : Geometry.saplingRecovery.queries₁ ≤ 2 ^ 17 := by decide

/-- The pivots at SaplingRecovery: the cube pads of cube block `0`, as `recoveryPiv` at `2 ^ 15`
words. A choice of the model. -/
def saplingRecoveryPiv : Fin Geometry.saplingRecovery.pins → saplingRecoveryS.PadIdx :=
  cubePiv saplingRecoveryS ⟨0, by decide⟩

/-- An opening of IronwoodJoinSplit with five inputs reads its `33` positions of level 0 in a tree
of `2 ^ 19` rows. -/
theorem joinSplit5_queries₀_le : Geometry.joinSplit5.queries₀ ≤ 2 ^ 19 := by decide

/-- An opening of IronwoodJoinSplit with five inputs reads its `26` positions of level 1 in a tree
of `2 ^ 18` rows. -/
theorem joinSplit5_queries₁_le : Geometry.joinSplit5.queries₁ ≤ 2 ^ 18 := by decide

/-- The pivots at IronwoodJoinSplit with five inputs: the cube pads of cube block `0`, as
`recoveryPiv` at `2 ^ 15` words. A choice of the model. -/
def joinSplit5Piv : Fin Geometry.joinSplit5.pins → joinSplit5S.PadIdx :=
  cubePiv joinSplit5S ⟨0, by decide⟩

/-- An opening of the key switch reads its `58` positions of level 0 in a tree of `2 ^ 13`
rows. -/
theorem keySwitch_queries₀_le : Geometry.keySwitch.queries₀ ≤ 2 ^ 13 := by decide

/-- An opening of the key switch reads its `33` positions of level 1 in a tree of `2 ^ 13`
rows. -/
theorem keySwitch_queries₁_le : Geometry.keySwitch.queries₁ ≤ 2 ^ 13 := by decide

/-- The pivots of the key switch: the cube pads of cube block `0`. A choice of the model. -/
def keySwitchPiv : Fin Geometry.keySwitch.pins → keySwitchS.PadIdx :=
  cubePiv keySwitchS ⟨0, by decide⟩

section Sizes

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {header : Stmt → HC → Hd}
  (fq2 : Block → Fq2) (Why : Type) {Aux γ : Type} (T : StepSites) (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

/-! ### IronwoodJoinSplit with two inputs -/

section JoinSplit2

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit2)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit2.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit2.pins → F128))
    (Fin Geometry.joinSplit2.pins → F128))

/-- **The real game at IronwoodJoinSplit with two inputs.** `keyRealGame` at `Geometry.joinSplit2`,
the placement `joinSplit2S`, the layout `joinSplit2Layout` and the pivots `joinSplit2Piv`, with
trees of `2 ^ 18` and `2 ^ 17` rows, the caps `64` of the two loops of the positions and wide
challenges of `64` blocks, the cap `128` of the searches that have none in the Rust, and the bits
`recovery16Bits` of the 18 searches of the opening. The sites `T` of the step list are a parameter.
-/
noncomputable def joinSplit2RealGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyRealGame R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
    (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO Src T
    128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- **The simulated game at IronwoodJoinSplit with two inputs.** `keySimGame` at the parameters of
`joinSplit2RealGame`. Neither a witness nor a relation is an argument. -/
noncomputable def joinSplit2SimGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySimGame R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le joinSplit2_queries₁_le Why
    (joinSplit2Layout p P.witnessWords hblocks) joinSplit2Piv paths₁ paths₂ ser serO T 128
    recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at IronwoodJoinSplit with two
inputs, for a step list with given sizes.** For every profile `p` and compiled relation whose
committed words fill `242` blocks of 128 words (`hblocks`), every pair `x`, `w` that satisfies
`Sat`, and sites `T` of the step list with `cbits.length` searches of the compact proof and `nc`
searches of the circuit transcript: `joinSplit2RealGame` and `joinSplit2SimGame` give every event
probabilities that differ by at most `c * X * (2 ^ 22 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 20)`. `Tt` is any bound on the blocks of one attempt (`hTt`): `R₀.nh`
header samples and the samples of the step list of `p`, `260` squeezes of the binding points and the
opening, the digests and the roots of the streams, and the blocks of the searches.

This is statement 3 of three, `key_rom_successOnly_finite_security` at this opening, with the sizes
of the opening proved (`joinSplit2_openSized`). **The profile is a parameter, and what the theorem
needs of it are hypotheses**: `TF`, the facts on the steps of the clear prover with tables, proved
here for no circuit; `hT`, the sizes of the sites of the step list, which are not a site-by-site
reading of the Rust. The others: `hall₀`; the lengths `hser`, `hserO`, `hstmt`, `hhead`, `hhdr`,
`hhdrO₁`, `hhdrO₂`, `hframe`; `hsize`; `hX`; the budgets.

Where each number is read from.

* The geometry `Geometry.joinSplit2` (`32` and `25` positions, the DEEP counts, `258` final words)
  and the trees of `2 ^ 18` and `2 ^ 17` rows: the key at the revision `9e958c4c` of the Rust, on
  the occupied prefix of `33024` words (`KeyOpening.lean`).
* The bits `recovery16Bits`: the formulas of the policy at the occupied words of the key
  (`policyBits_joinSplit2`), which give the bits measured at `9e958c4c`.
* The placement `joinSplit2S` (S′) with its region of 2048 words, the reject of a zero coin and the
  public check: the design (`notes/s-trailing-zero.md`), not the Rust at `9e958c4c`.
* The sites of the opening, the step list of a profile and the decoder: readings at `aebabca8`, with
  the geometry and the profile as parameters.
* The hash suite: `8fd5d966`.
* The caps `64` and `128`, the wide challenges of `64` blocks and the pivots: the model.

The scope and what is not shown are those of `key_rom_successOnly_finite_security`: a success-only
view of one published proof, a statement fixed before the oracles are drawn, classical random
oracles, and no completeness. -/
theorem joinSplit2_rom_successOnly_finite_security
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit2.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 260) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 20) ≤ 2 ^ 237) :
    EventClose
      (joinSplit2RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre post)
      (joinSplit2SimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 20)) * (2 ^ 22 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.joinSplit2.pins + nRounds (kind p) rustCnt (schedule p) + 57 + 66 +
      135 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 260 := by
    have h2 : Geometry.joinSplit2.pins = 2 := rfl
    omega
  exact key_rom_successOnly_finite_security R₀ fq2 64 18 17 64 64 joinSplit2_queries₀_le
    joinSplit2_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery16Bits stmt head hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀ (by decide) hser hserO joinSplit2_openSized hT
    (fun i => (recovery16Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize (H := 18) (M := 2 ^ 20) (A := 2 ^ 22) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- **IronwoodJoinSplit with two inputs, for a step list of at most the sizes of the key: the real
game and the simulated game of the designed prover are within `1 / 2 ^ 149`, for at most `2 ^ 10`
attempts and an observer that asks each oracle at most `2 ^ 64` times before the proof and `2 ^ 64`
times after it.** `joinSplit2_rom_successOnly_finite_security` with its distance evaluated, for a
step list with at most `357` searches of the compact proof and at most `40` of the circuit
transcript (`hcb`, `hnc`) and at most `2 ^ 16` samples of the header reading and the step list
together (`hn`). Then an attempt reads at most `286000379` blocks (`joinSplit2_keyBlocks`), and
`c * X * (2 ^ 22 + 8 * Tt)` is at most `2 ^ 107`. The number is a bound that is proved, not the
distance of the two games.

**The bounds `hcb`, `hnc` fix counts of searches, not a profile**: `p` is a parameter, `TF` and `hT`
are hypotheses, and no theorem says that the relation of this key has a profile and sites that
satisfy them. The readings, the scope and what is not shown are those of
`joinSplit2_rom_successOnly_finite_security`. -/
theorem joinSplit2_rom_numeric_successOnly_finite_security_of_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 242)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit2.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 357) (hnc : nc ≤ 40)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre post)
      (joinSplit2SimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (1 / 2 ^ 149) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 260) ≤ 286000379 := by
    refine ((keyBlocks_mono 18 128 recovery16Bits hcb hnc le_rfl).trans_eq
      (joinSplit2_keyBlocks _)).trans ?_
    omega
  exact (joinSplit2_rom_successOnly_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 107) (by norm_num) (by norm_num))

/-- **IronwoodJoinSplit with two inputs: the real game and the simulated game of the designed prover
are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before
and after the proof. `joinSplit2_rom_numeric_successOnly_finite_security_of_le` at the sizes of this
key: `30916` data words (`hdata`), which fill the `242` blocks of the opening, and `415` searches,
`357` of the compact proof (`hcb`), 18 of the opening and `40` of the circuit transcript (`hT`).

The three numbers are measurements of one honest proof of the Rust at `9e958c4c`
(`KeySizes.joinSplit2`, `notes/key-profiles-tz.md`, section 2). **They fix a data length and counts
of searches, not a profile**: `p` is a parameter, `TF` (the facts on the steps of the clear prover)
and `hT` (the sizes of the sites of the step list) are hypotheses, and no theorem says that the
relation of this key has a profile and sites that satisfy them. The readings behind the numbers of
the opening, the scope and what is not shown are at `joinSplit2_rom_successOnly_finite_security`. -/
theorem joinSplit2_rom_numeric_successOnly_finite_security
    (hdata : dataWords p P.witnessWords = 30916)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit2.pins → F128)) (Fin Geometry.joinSplit2.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit2.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        joinSplit2_queries₀_le joinSplit2_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 40)
    (hcb : cbits.length = 357)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit2RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat x w c pre post)
      (joinSplit2SimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit2_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
    R₀ paths₁ paths₂ ser serO Src
    (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat TF hall₀ hser hserO hT hcb.le le_rfl hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

end JoinSplit2

/-! ### OrchardRecovery -/

section OrchardRecovery

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.orchardRecovery)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.orchardRecovery.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.orchardRecovery.pins → F128))
    (Fin Geometry.orchardRecovery.pins → F128))

/-- **The real game at OrchardRecovery.** `keyRealGame` at `Geometry.orchardRecovery`, the placement
`orchardRecoveryS`, the layout `orchardRecoveryLayout` and the pivots `orchardRecoveryPiv`, with
trees of `2 ^ 18` and `2 ^ 17` rows, the caps `64` of the two loops of the positions and wide
challenges of `64` blocks, the cap `128` of the searches that have none in the Rust, and the bits
`recovery16Bits` of the 18 searches of the opening. The sites `T` of the step list are a parameter.
-/
noncomputable def orchardRecoveryRealGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.orchardRecovery.pins → F128)) (Fin Geometry.orchardRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyRealGame R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le orchardRecovery_queries₁_le Why
    (orchardRecoveryLayout p P.witnessWords hblocks) orchardRecoveryPiv paths₁ paths₂ ser serO Src T
    128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- **The simulated game at OrchardRecovery.** `keySimGame` at the parameters of
`orchardRecoveryRealGame`. Neither a witness nor a relation is an argument. -/
noncomputable def orchardRecoverySimGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySimGame R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le orchardRecovery_queries₁_le Why
    (orchardRecoveryLayout p P.witnessWords hblocks) orchardRecoveryPiv paths₁ paths₂ ser serO T 128
    recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at OrchardRecovery, for a
step list with given sizes.** For every profile `p` and compiled relation whose committed words fill
`270` blocks of 128 words (`hblocks`), every pair `x`, `w` that satisfies `Sat`, and sites `T` of
the step list with `cbits.length` searches of the compact proof and `nc` searches of the circuit
transcript: `orchardRecoveryRealGame` and `orchardRecoverySimGame` give every event probabilities
that differ by at most `c * X * (2 ^ 22 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 20)`. `Tt` is any bound on the blocks of one attempt (`hTt`): `R₀.nh`
header samples and the samples of the step list of `p`, `261` squeezes of the binding points and the
opening, the digests and the roots of the streams, and the blocks of the searches.

This is statement 3 of three, `key_rom_successOnly_finite_security` at this opening, with the sizes
of the opening proved (`orchardRecovery_openSized`). **The profile is a parameter, and what the
theorem needs of it are hypotheses**: `TF`, the facts on the steps of the clear prover with tables,
proved here for no circuit; `hT`, the sizes of the sites of the step list, which are not a
site-by-site reading of the Rust. The others: `hall₀`; the lengths `hser`, `hserO`, `hstmt`,
`hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; `hsize`; `hX`; the budgets.

Where each number is read from.

* The geometry `Geometry.orchardRecovery` (`33` and `26` positions, the DEEP counts, `286` final
  words) and the trees of `2 ^ 18` and `2 ^ 17` rows: the key at the revision `9e958c4c` of the
  Rust, on the occupied prefix of `36608` words (`KeyOpening.lean`).
* The bits `recovery16Bits`: the formulas of the policy at the occupied words of the key
  (`policyBits_orchardRecovery`), which give the bits measured at `9e958c4c`.
* The placement `orchardRecoveryS` (S′) with its region of 2048 words, the reject of a zero coin and
  the public check: the design (`notes/s-trailing-zero.md`), not the Rust at `9e958c4c`.
* The sites of the opening, the step list of a profile and the decoder: readings at `aebabca8`, with
  the geometry and the profile as parameters.
* The hash suite: `8fd5d966`.
* The caps `64` and `128`, the wide challenges of `64` blocks and the pivots: the model.

The scope and what is not shown are those of `key_rom_successOnly_finite_security`: a success-only
view of one published proof, a statement fixed before the oracles are drawn, classical random
oracles, and no completeness. -/
theorem orchardRecovery_rom_successOnly_finite_security
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.orchardRecovery.pins → F128)) (Fin Geometry.orchardRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.orchardRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        orchardRecovery_queries₀_le orchardRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 261) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 20) ≤ 2 ^ 237) :
    EventClose
      (orchardRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src hblocks Cm M₀ Sat x w c pre post)
      (orchardRecoverySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 20)) * (2 ^ 22 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.orchardRecovery.pins + nRounds (kind p) rustCnt (schedule p) + 57 + 66 +
      136 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 261 := by
    have h2 : Geometry.orchardRecovery.pins = 2 := rfl
    omega
  exact key_rom_successOnly_finite_security R₀ fq2 64 18 17 64 64 orchardRecovery_queries₀_le
    orchardRecovery_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery16Bits stmt head
    hdr hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀ (by decide) hser hserO orchardRecovery_openSized hT
    (fun i => (recovery16Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize (H := 18) (M := 2 ^ 20) (A := 2 ^ 22) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- **OrchardRecovery, for a step list of at most the sizes of the key: the real game and the
simulated game of the designed prover are within `1 / 2 ^ 149`, for at most `2 ^ 10` attempts and an
observer that asks each oracle at most `2 ^ 64` times before the proof and `2 ^ 64` times after
it.** `orchardRecovery_rom_successOnly_finite_security` with its distance evaluated, for a step list
with at most `369` searches of the compact proof and at most `41` of the circuit transcript (`hcb`,
`hnc`) and at most `2 ^ 16` samples of the header reading and the step list together (`hn`). Then an
attempt reads at most `286917901` blocks (`orchardRecovery_keyBlocks`), and
`c * X * (2 ^ 22 + 8 * Tt)` is at most `2 ^ 107`. The number is a bound that is proved, not the
distance of the two games.

**The bounds `hcb`, `hnc` fix counts of searches, not a profile**: `p` is a parameter, `TF` and `hT`
are hypotheses, and no theorem says that the relation of this key has a profile and sites that
satisfy them. The readings, the scope and what is not shown are those of
`orchardRecovery_rom_successOnly_finite_security`. -/
theorem orchardRecovery_rom_numeric_successOnly_finite_security_of_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 270)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.orchardRecovery.pins → F128)) (Fin Geometry.orchardRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.orchardRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        orchardRecovery_queries₀_le orchardRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 369) (hnc : nc ≤ 41)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (orchardRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src hblocks Cm M₀ Sat x w c pre post)
      (orchardRecoverySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (1 / 2 ^ 149) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 261) ≤ 286917901 := by
    refine ((keyBlocks_mono 18 128 recovery16Bits hcb hnc le_rfl).trans_eq
      (orchardRecovery_keyBlocks _)).trans ?_
    omega
  exact (orchardRecovery_rom_successOnly_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
    R₀ paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 107) (by norm_num) (by norm_num))

/-- **OrchardRecovery: the real game and the simulated game of the designed prover are within
`1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after
the proof. `orchardRecovery_rom_numeric_successOnly_finite_security_of_le` at the sizes of this key:
`34525` data words (`hdata`), which fill the `270` blocks of the opening, and `428` searches, `369`
of the compact proof (`hcb`), 18 of the opening and `41` of the circuit transcript (`hT`).

The three numbers are measurements of one honest proof of the Rust at `9e958c4c`
(`KeySizes.orchardRecovery`, `notes/key-profiles-tz.md`, section 2). **They fix a data length and
counts of searches, not a profile**: `p` is a parameter, `TF` (the facts on the steps of the clear
prover) and `hT` (the sizes of the sites of the step list) are hypotheses, and no theorem says that
the relation of this key has a profile and sites that satisfy them. The readings behind the numbers
of the opening, the scope and what is not shown are at
`orchardRecovery_rom_successOnly_finite_security`. -/
theorem orchardRecovery_rom_numeric_successOnly_finite_security
    (hdata : dataWords p P.witnessWords = 34525)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.orchardRecovery.pins → F128)) (Fin Geometry.orchardRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.orchardRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        orchardRecovery_queries₀_le orchardRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 41)
    (hcb : cbits.length = 369)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (orchardRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat x w c pre post)
      (orchardRecoverySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  orchardRecovery_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head hdr hdrO₁ hdrO₂
    frame R₀
    paths₁ paths₂ ser serO Src
    (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat TF hall₀ hser hserO hT hcb.le le_rfl hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

end OrchardRecovery

/-! ### SaplingRecovery -/

section SaplingRecovery

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.saplingRecovery)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 18 + 2 ^ 17)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.saplingRecovery.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.saplingRecovery.pins → F128))
    (Fin Geometry.saplingRecovery.pins → F128))

/-- **The real game at SaplingRecovery.** `keyRealGame` at `Geometry.saplingRecovery`, the placement
`saplingRecoveryS`, the layout `saplingRecoveryLayout` and the pivots `saplingRecoveryPiv`, with
trees of `2 ^ 18` and `2 ^ 17` rows, the caps `64` of the two loops of the positions and wide
challenges of `64` blocks, the cap `128` of the searches that have none in the Rust, and the bits
`recovery16Bits` of the 18 searches of the opening. The sites `T` of the step list are a parameter.
-/
noncomputable def saplingRecoveryRealGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.saplingRecovery.pins → F128)) (Fin Geometry.saplingRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyRealGame R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le saplingRecovery_queries₁_le Why
    (saplingRecoveryLayout p P.witnessWords hblocks) saplingRecoveryPiv paths₁ paths₂ ser serO Src T
    128 recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- **The simulated game at SaplingRecovery.** `keySimGame` at the parameters of
`saplingRecoveryRealGame`. Neither a witness nor a relation is an argument. -/
noncomputable def saplingRecoverySimGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySimGame R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le saplingRecovery_queries₁_le Why
    (saplingRecoveryLayout p P.witnessWords hblocks) saplingRecoveryPiv paths₁ paths₂ ser serO T 128
    recovery16Bits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at SaplingRecovery, for a
step list with given sizes.** For every profile `p` and compiled relation whose committed words fill
`406` blocks of 128 words (`hblocks`), every pair `x`, `w` that satisfies `Sat`, and sites `T` of
the step list with `cbits.length` searches of the compact proof and `nc` searches of the circuit
transcript: `saplingRecoveryRealGame` and `saplingRecoverySimGame` give every event probabilities
that differ by at most `c * X * (2 ^ 22 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 20)`. `Tt` is any bound on the blocks of one attempt (`hTt`): `R₀.nh`
header samples and the samples of the step list of `p`, `264` squeezes of the binding points and the
opening, the digests and the roots of the streams, and the blocks of the searches.

This is statement 3 of three, `key_rom_successOnly_finite_security` at this opening, with the sizes
of the opening proved (`saplingRecovery_openSized`). **The profile is a parameter, and what the
theorem needs of it are hypotheses**: `TF`, the facts on the steps of the clear prover with tables,
proved here for no circuit; `hT`, the sizes of the sites of the step list, which are not a
site-by-site reading of the Rust. The others: `hall₀`; the lengths `hser`, `hserO`, `hstmt`,
`hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; `hsize`; `hX`; the budgets.

Where each number is read from.

* The geometry `Geometry.saplingRecovery` (`36` and `27` positions, the DEEP counts, `422` final
  words) and the trees of `2 ^ 18` and `2 ^ 17` rows: the key at the revision `9e958c4c` of the
  Rust, on the occupied prefix of `54016` words (`KeyOpening.lean`).
* The bits `recovery16Bits`: the formulas of the policy at the occupied words of the key
  (`policyBits_saplingRecovery`), which give the bits measured at `9e958c4c`.
* The placement `saplingRecoveryS` (S′) with its region of 2048 words, the reject of a zero coin and
  the public check: the design (`notes/s-trailing-zero.md`), not the Rust at `9e958c4c`.
* The sites of the opening, the step list of a profile and the decoder: readings at `aebabca8`, with
  the geometry and the profile as parameters.
* The hash suite: `8fd5d966`.
* The caps `64` and `128`, the wide challenges of `64` blocks and the pivots: the model.

The scope and what is not shown are those of `key_rom_successOnly_finite_security`: a success-only
view of one published proof, a statement fixed before the oracles are drawn, classical random
oracles, and no completeness. -/
theorem saplingRecovery_rom_successOnly_finite_security
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.saplingRecovery.pins → F128)) (Fin Geometry.saplingRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.saplingRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        saplingRecovery_queries₀_le saplingRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 264) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 20) ≤ 2 ^ 237) :
    EventClose
      (saplingRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src hblocks Cm M₀ Sat x w c pre post)
      (saplingRecoverySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 20)) * (2 ^ 22 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.saplingRecovery.pins + nRounds (kind p) rustCnt (schedule p) + 57 + 66 +
      139 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 264 := by
    have h2 : Geometry.saplingRecovery.pins = 2 := rfl
    omega
  exact key_rom_successOnly_finite_security R₀ fq2 64 18 17 64 64 saplingRecovery_queries₀_le
    saplingRecovery_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery16Bits stmt head
    hdr hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀ (by decide) hser hserO saplingRecovery_openSized hT
    (fun i => (recovery16Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize (H := 18) (M := 2 ^ 20) (A := 2 ^ 22) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- **SaplingRecovery, for a step list of at most the sizes of the key: the real game and the
simulated game of the designed prover are within `1 / 2 ^ 149`, for at most `2 ^ 10` attempts and an
observer that asks each oracle at most `2 ^ 64` times before the proof and `2 ^ 64` times after
it.** `saplingRecovery_rom_successOnly_finite_security` with its distance evaluated, for a step list
with at most `370` searches of the compact proof and at most `43` of the circuit transcript (`hcb`,
`hnc`) and at most `2 ^ 16` samples of the header reading and the step list together (`hn`). Then an
attempt reads at most `287245597` blocks (`saplingRecovery_keyBlocks`), and
`c * X * (2 ^ 22 + 8 * Tt)` is at most `2 ^ 107`. The number is a bound that is proved, not the
distance of the two games.

**The bounds `hcb`, `hnc` fix counts of searches, not a profile**: `p` is a parameter, `TF` and `hT`
are hypotheses, and no theorem says that the relation of this key has a profile and sites that
satisfy them. The readings, the scope and what is not shown are those of
`saplingRecovery_rom_successOnly_finite_security`. -/
theorem saplingRecovery_rom_numeric_successOnly_finite_security_of_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 406)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.saplingRecovery.pins → F128)) (Fin Geometry.saplingRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.saplingRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        saplingRecovery_queries₀_le saplingRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 370) (hnc : nc ≤ 43)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (saplingRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src hblocks Cm M₀ Sat x w c pre post)
      (saplingRecoverySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (1 / 2 ^ 149) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 recovery16Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 264) ≤ 287245597 := by
    refine ((keyBlocks_mono 18 128 recovery16Bits hcb hnc le_rfl).trans_eq
      (saplingRecovery_keyBlocks _)).trans ?_
    omega
  exact (saplingRecovery_rom_successOnly_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
    R₀ paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 107) (by norm_num) (by norm_num))

/-- **SaplingRecovery: the real game and the simulated game of the designed prover are within
`1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle before and after
the proof. `saplingRecovery_rom_numeric_successOnly_finite_security_of_le` at the sizes of this key:
`51931` data words (`hdata`), which fill the `406` blocks of the opening, and `431` searches, `370`
of the compact proof (`hcb`), 18 of the opening and `43` of the circuit transcript (`hT`).

The three numbers are measurements of one honest proof of the Rust at `9e958c4c`
(`KeySizes.saplingRecovery`, `notes/key-profiles-tz.md`, section 2). **They fix a data length and
counts of searches, not a profile**: `p` is a parameter, `TF` (the facts on the steps of the clear
prover) and `hT` (the sizes of the sites of the step list) are hypotheses, and no theorem says that
the relation of this key has a profile and sites that satisfy them. The readings behind the numbers
of the opening, the scope and what is not shown are at
`saplingRecovery_rom_successOnly_finite_security`. -/
theorem saplingRecovery_rom_numeric_successOnly_finite_security
    (hdata : dataWords p P.witnessWords = 51931)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.saplingRecovery.pins → F128)) (Fin Geometry.saplingRecovery.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.saplingRecovery.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 18 17 64 64
        saplingRecovery_queries₀_le saplingRecovery_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 43)
    (hcb : cbits.length = 370)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (saplingRecoveryRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        Src (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat x w c pre post)
      (saplingRecoverySimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  saplingRecovery_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head hdr hdrO₁ hdrO₂
    frame R₀
    paths₁ paths₂ ser serO Src
    (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat TF hall₀ hser hserO hT hcb.le le_rfl hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

end SaplingRecovery

/-! ### IronwoodJoinSplit with five inputs -/

section JoinSplit5

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.joinSplit5)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 19 + 2 ^ 18)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.joinSplit5.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.joinSplit5.pins → F128))
    (Fin Geometry.joinSplit5.pins → F128))

/-- **The real game at IronwoodJoinSplit with five inputs.** `keyRealGame` at `Geometry.joinSplit5`,
the placement `joinSplit5S`, the layout `joinSplit5Layout` and the pivots `joinSplit5Piv`, with
trees of `2 ^ 19` and `2 ^ 18` rows, the caps `64` of the two loops of the positions and wide
challenges of `64` blocks, the cap `128` of the searches that have none in the Rust, and the bits
`recovery17Bits` of the 18 searches of the opening. The sites `T` of the step list are a parameter.
-/
noncomputable def joinSplit5RealGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit5.pins → F128)) (Fin Geometry.joinSplit5.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyRealGame R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le Why
    (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv paths₁ paths₂ ser serO Src T
    128 recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- **The simulated game at IronwoodJoinSplit with five inputs.** `keySimGame` at the parameters of
`joinSplit5RealGame`. Neither a witness nor a relation is an argument. -/
noncomputable def joinSplit5SimGame
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySimGame R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le joinSplit5_queries₁_le Why
    (joinSplit5Layout p P.witnessWords hblocks) joinSplit5Piv paths₁ paths₂ ser serO T 128
    recovery17Bits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at IronwoodJoinSplit with
five inputs, for a step list with given sizes.** For every profile `p` and compiled relation whose
committed words fill `542` blocks of 128 words (`hblocks`), every pair `x`, `w` that satisfies
`Sat`, and sites `T` of the step list with `cbits.length` searches of the compact proof and `nc`
searches of the circuit transcript: `joinSplit5RealGame` and `joinSplit5SimGame` give every event
probabilities that differ by at most `c * X * (2 ^ 23 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 21)`. `Tt` is any bound on the blocks of one attempt (`hTt`): `R₀.nh`
header samples and the samples of the step list of `p`, `265` squeezes of the binding points and the
opening, the digests and the roots of the streams, and the blocks of the searches.

This is statement 3 of three, `key_rom_successOnly_finite_security` at this opening, with the sizes
of the opening proved (`joinSplit5_openSized`). **The profile is a parameter, and what the theorem
needs of it are hypotheses**: `TF`, the facts on the steps of the clear prover with tables, proved
here for no circuit; `hT`, the sizes of the sites of the step list, which are not a site-by-site
reading of the Rust. The others: `hall₀`; the lengths `hser`, `hserO`, `hstmt`, `hhead`, `hhdr`,
`hhdrO₁`, `hhdrO₂`, `hframe`; `hsize`; `hX`; the budgets.

**The region of 2176 words of this opening is NOT decided by the designers.** The placement S′
takes its own region, the least of 16 blocks or more whose home slots hold every copied pad: 16
blocks at the keys of `2 ^ 16` words, and 17 at this key. It does not follow the seeded mask's
`PAD_WORDS` (`KeyOpening.lean`, `notes/s-trailing-zero.md`, decision D1).

Where each number is read from.

* The geometry `Geometry.joinSplit5` (`33` and `26` positions, the DEEP counts, `559` final words)
  and the trees of `2 ^ 19` and `2 ^ 18` rows: the key at the revision `9e958c4c` of the Rust, on
  the occupied prefix of `71552` words (`KeyOpening.lean`). Its queries and DEEP counts were
  computed for this prefix and equal the probe's at the Rust's `message_end` of 71424 words.
* The bits `recovery17Bits`: the formulas of the policy at the occupied words of the key
  (`policyBits_joinSplit5`), which give the bits measured at `9e958c4c`.
* The placement `joinSplit5S` (S′) with its region of 2176 words, the reject of a zero coin and the
  public check: the design (`notes/s-trailing-zero.md`), not the Rust at `9e958c4c`.
* The sites of the opening, the step list of a profile and the decoder: readings at `aebabca8`, with
  the geometry and the profile as parameters.
* The hash suite: `8fd5d966`.
* The caps `64` and `128`, the wide challenges of `64` blocks and the pivots: the model.

The scope and what is not shown are those of `key_rom_successOnly_finite_security`: a success-only
view of one published proof, a statement fixed before the oracles are drawn, classical random
oracles, and no completeness. -/
theorem joinSplit5_rom_successOnly_finite_security
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit5.pins → F128)) (Fin Geometry.joinSplit5.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit5.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        joinSplit5_queries₀_le joinSplit5_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 recovery17Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 265) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 21) ≤ 2 ^ 236) :
    EventClose
      (joinSplit5RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre post)
      (joinSplit5SimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 21)) * (2 ^ 23 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.joinSplit5.pins + nRounds (kind p) rustCnt (schedule p) + 59 + 66 +
      138 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 265 := by
    have h2 : Geometry.joinSplit5.pins = 2 := rfl
    omega
  exact key_rom_successOnly_finite_security R₀ fq2 64 19 18 64 64 joinSplit5_queries₀_le
    joinSplit5_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 recovery17Bits stmt head hdr
    hdrO₁ hdrO₂ frame Cm M₀ Sat TF hall₀ (by decide) hser hserO joinSplit5_openSized hT
    (fun i => (recovery17Bits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize (H := 19) (M := 2 ^ 21) (A := 2 ^ 23) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- **IronwoodJoinSplit with five inputs, for a step list of at most the sizes of the key: the real
game and the simulated game of the designed prover are within `1 / 2 ^ 149`, for at most `2 ^ 10`
attempts and an observer that asks each oracle at most `2 ^ 64` times before the proof and `2 ^ 64`
times after it.** `joinSplit5_rom_successOnly_finite_security` with its distance evaluated, for a
step list with at most `394` searches of the compact proof and at most `44` of the circuit
transcript (`hcb`, `hnc`) and at most `2 ^ 16` samples of the header reading and the step list
together (`hn`). Then an attempt reads at most `473498939` blocks (`joinSplit5_keyBlocks`), and
`c * X * (2 ^ 23 + 8 * Tt)` is at most `2 ^ 107`. The number is a bound that is proved, not the
distance of the two games.

**The bounds `hcb`, `hnc` fix counts of searches, not a profile**: `p` is a parameter, `TF` and `hT`
are hypotheses, and no theorem says that the relation of this key has a profile and sites that
satisfy them. The readings, the scope and what is not shown are those of
`joinSplit5_rom_successOnly_finite_security`. -/
theorem joinSplit5_rom_numeric_successOnly_finite_security_of_le
    (hblocks : (dataWords p P.witnessWords + 127) / 128 = 542)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit5.pins → F128)) (Fin Geometry.joinSplit5.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit5.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        joinSplit5_queries₀_le joinSplit5_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 394) (hnc : nc ≤ 44)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit5RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hblocks Cm M₀ Sat x w c pre post)
      (joinSplit5SimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        hblocks x c pre post)
      (1 / 2 ^ 149) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 recovery17Bits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 265) ≤ 473498939 := by
    refine ((keyBlocks_mono 18 128 recovery17Bits hcb hnc le_rfl).trans_eq
      (joinSplit5_keyBlocks _)).trans ?_
    omega
  exact (joinSplit5_rom_successOnly_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO Src hblocks Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 107) (by norm_num) (by norm_num))

/-- **IronwoodJoinSplit with five inputs: the real game and the simulated game of the designed
prover are within `1 / 2 ^ 149`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each oracle
before and after the proof. `joinSplit5_rom_numeric_successOnly_finite_security_of_le` at the sizes
of this key: `69332` data words (`hdata`), which fill the `542` blocks of the opening, and `456`
searches, `394` of the compact proof (`hcb`), 18 of the opening and `44` of the circuit transcript
(`hT`).

The three numbers are measurements of one honest proof of the Rust at `9e958c4c`
(`KeySizes.joinSplit5`, `notes/key-profiles-tz.md`, section 2). **They fix a data length and counts
of searches, not a profile**: `p` is a parameter, `TF` (the facts on the steps of the clear prover)
and `hT` (the sizes of the sites of the step list) are hypotheses, and no theorem says that the
relation of this key has a profile and sites that satisfy them. The readings behind the numbers of
the opening, the scope and what is not shown are at `joinSplit5_rom_successOnly_finite_security`.

**The region of 2176 words of this opening is NOT decided by the designers.** The placement S′
takes its own region, the least of 16 blocks or more whose home slots hold every copied pad: 16
blocks at the keys of `2 ^ 16` words, and 17 at this key. It does not follow the seeded mask's
`PAD_WORDS` (`KeyOpening.lean`, `notes/s-trailing-zero.md`, decision D1). -/
theorem joinSplit5_rom_numeric_successOnly_finite_security
    (hdata : dataWords p P.witnessWords = 69332)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit
      (Hd × (Fin Geometry.joinSplit5.pins → F128)) (Fin Geometry.joinSplit5.pins → F128)
      (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.joinSplit5.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 64 19 18 64 64
        joinSplit5_queries₀_le joinSplit5_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 44)
    (hcb : cbits.length = 394)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (joinSplit5RealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat x w c pre post)
      (joinSplit5SimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        (congrArg (fun n => (n + 127) / 128) hdata) x c pre post)
      (1 / 2 ^ 149) :=
  joinSplit5_rom_numeric_successOnly_finite_security_of_le fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame
    R₀ paths₁ paths₂ ser serO Src
    (congrArg (fun n => (n + 127) / 128) hdata) Cm M₀ Sat TF hall₀ hser hserO hT hcb.le le_rfl hn
    hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre hpost hQ₁ hQ₃

end JoinSplit5

/-! ### The key switch -/

section KeySwitch

variable (R₀ : HeaderReading Stmt HC Hd header Geometry.keySwitch)
  {P : Compiled p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128)}
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 13 + 2 ^ 13)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.keySwitch.pins → F128) (Chunk (sorts Fp Fq2)) F128 →
    List UInt8)
  (Src : Source p Fp Fq2 Stmt (Hd × (Fin Geometry.keySwitch.pins → F128))
    (Fin Geometry.keySwitch.pins → F128))

/-- **The real game at the key switch.** `keyRealGame` at `Geometry.keySwitch`, the placement
`keySwitchS`, the layout `keySwitchLayout` and the pivots `keySwitchPiv`, with trees of
`2 ^ 13` and `2 ^ 13` rows,
the caps `128` of the two loops of the positions and wide challenges of `128` blocks,
the cap `128` of the searches that have none in the Rust, and the bits `keySwitchBits` of the 18
searches of the opening. The sites `T` of the step list are a parameter. -/
noncomputable def keySwitchRealGame (hwords : dataWords p P.witnessWords ≤ 6144)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) : PMF (Option γ) :=
  keyRealGame R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
    (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO Src T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame Cm M₀ Sat x w c pre post

/-- **The simulated game at the key switch.** `keySimGame` at the parameters of
`keySwitchRealGame`. Neither a witness nor a relation is an argument. -/
noncomputable def keySwitchSimGame (hwords : dataWords p P.witnessWords ≤ 6144) (x : Stmt)
    (c : ℕ) (pre : Blake2sComp Aux) (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    PMF (Option γ) :=
  keySimGame R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le keySwitch_queries₁_le Why
    (keySwitchLayout p P.witnessWords hwords) keySwitchPiv paths₁ paths₂ ser serO T 128
    keySwitchBits stmt head hdr hdrO₁ hdrO₂ frame x c pre post

/-- **Zero knowledge of the designed prover in the random-oracle model at the key switch, for a
step list with given sizes.** For every profile `p` and compiled relation with at most
`6144` committed words (`hwords`), every pair `x`, `w` that satisfies `Sat`, and sites `T` of
the step list with `cbits.length` searches of the compact proof and `nc` searches of the
circuit transcript: `keySwitchRealGame` and `keySwitchSimGame` give every event probabilities that
differ by at most `c * X * (2 ^ 18 + 8 * Tt) / 2 ^ 256`, with
`X = Q₁ + Q₃ + c * (Tt + 2 ^ 15)`. `Tt` is any bound on the blocks of one attempt (`hTt`):
`R₀.nh` header samples and the samples of the step list of `p`, `408` squeezes of the
binding points and the opening, the digests and the roots of the streams, and the blocks of
the searches.

This is statement 3 of three, `key_rom_successOnly_finite_security` at this opening, with the
sizes of the opening proved (`keySwitch_openSized`). **The profile is a parameter, and what the
theorem needs of it are hypotheses**: `TF`, the facts on the steps of the clear prover with
tables, proved here for no circuit; `hT`, the sizes of the sites of the step list, which are
not a site-by-site reading of the Rust. The others: `hall₀`; the lengths `hser`, `hserO`,
`hstmt`, `hhead`, `hhdr`, `hhdrO₁`, `hhdrO₂`, `hframe`; `hsize`; `hX`; the budgets.

**This theorem says nothing on completeness.** The condition
`GoodProb.CheckRoom` under which the check is shown to pass at the other sizes fails at this
opening (`keySwitch_not_checkRoom`), and what `KeyOpeningSwitchRom.lean` proves has the
positions as a hypothesis. Completeness of the retry policy at the key switch is in
`KeyOpeningSwitchDegree.lean`, with no hypothesis on the positions and a weak constant: one
attempt fails with probability at most `2801 / 10 ^ 4`. Hiding given the check is in
`KeyOpeningHiding.lean`.

Where each number is read from.

* The geometry `Geometry.keySwitch` (`58` and `33` positions, the DEEP counts, `64` final
  words), the two trees of `2 ^ 13` rows and the bits `keySwitchBits`: the key of the key
  switch authorization at the revision `8fd5d966` of the Rust
  (`notes/rust-drift.md`, section 2). The bits are also the values of the formulas of the
  policy at the ladder `4-7~12-11` with every word occupied (`policyBits_keySwitch`); the
  formulas were read at `9e958c4c`, where the occupied words are the code dimension.
* The placement `keySwitchS` with its region of 2048 words, the reject of a zero coin and the
  public check: the design, and a local branch of the Rust, not published.
* The sites of the opening, the step list of a profile and the decoder: readings at
  `aebabca8`, with the geometry and the profile as parameters.
* The hash suite: `8fd5d966`.
* The caps `128` of the loops of the positions and of the searches, the wide challenges of
  `128` blocks and the pivots: the model. One group of this opening squeezes more than `64`
  blocks, so the width `64` of the other sizes does not fit.

The scope and what is not shown are those of `key_rom_successOnly_finite_security`: a
success-only view of one published proof, a statement fixed before the oracles are drawn,
classical random oracles, and no completeness. -/
theorem keySwitch_rom_successOnly_finite_security
    (hwords : dataWords p P.witnessWords ≤ 6144)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64) {Tt : ℕ}
    (hTt : keyBlocks cbits.length nc 18 128 keySwitchBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 408) ≤ Tt)
    (hsize : Tt ≤ 2 ^ 64) {x : Stmt} {w : Wit} (hw : Sat x w) (c Q₁ Q₃ : ℕ)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ Q₁) (hQ₃ : ∀ j, q₃ j ≤ Q₃)
    (hX : Q₁ + Q₃ + c * (Tt + 2 ^ 15) ≤ 2 ^ 242) :
    EventClose
      (keySwitchRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre post)
      (keySwitchSimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO hwords x
        c pre post)
      (((c * (Q₁ + Q₃ + c * (Tt + 2 ^ 15)) * (2 ^ 18 + 8 * Tt) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have e : R₀.nh + Geometry.keySwitch.pins + nRounds (kind p) rustCnt (schedule p) + 51 + 130 +
      225 = R₀.nh + nRounds (kind p) rustCnt (schedule p) + 408 := by
    have h2 : Geometry.keySwitch.pins = 2 := rfl
    omega
  exact key_rom_successOnly_finite_security R₀ fq2 128 13 13 128 128 keySwitch_queries₀_le
    keySwitch_queries₁_le Why _ _ paths₁ paths₂ ser serO Src T 128 keySwitchBits stmt head hdr hdrO₁
    hdrO₂ frame Cm M₀ Sat TF hall₀ (by decide) hser hserO keySwitch_openSized hT
    (fun i => (keySwitchBits_le i).trans_lt (by norm_num)) hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe
    (by rw [e]; exact hTt) hsize (H := 13) (M := 2 ^ 15) (A := 2 ^ 18) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hw c Q₁ Q₃ hpre hpost hQ₁ hQ₃
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX)).trans (by norm_num))

/-- **The real game and the simulated game of the designed prover at the key switch are within
`1 / 2 ^ 152`, for at most `2 ^ 10` attempts and an observer that asks each oracle at most
`2 ^ 64` times before the proof and `2 ^ 64` times after it.**
`keySwitch_rom_successOnly_finite_security` with its distance evaluated, for a step list with
at most `300` searches of the compact proof and at most `34` of the circuit transcript (`hcb`,
`hnc`: the counts of the key of the key switch authorization) and
at most `2 ^ 16` samples of the header reading and the step list together (`hn`). Then an
attempt reads at most `34670188` blocks, and
`c * X * (2 ^ 18 + 8 * Tt) ≤ 2 ^ 104`. The number is a bound that is proved, not the distance
of the two games. Completeness of the retry policy at the key switch is in
`KeyOpeningSwitchDegree.lean`, with a weak constant.

The profile is a parameter; `TF` and `hT` are hypotheses. The readings, the scope and what is
not shown are those of `keySwitch_rom_successOnly_finite_security`. -/
theorem keySwitch_rom_numeric_successOnly_finite_security
    (hwords : dataWords p P.witnessWords ≤ 6144)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {nc : ℕ} {cbits : List ℕ}
    (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits nc)
    (hcb : cbits.length ≤ 300) (hnc : nc ≤ 34)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        hwords Cm M₀ Sat x w c pre post)
      (keySwitchSimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO hwords x
        c pre post)
      (1 / 2 ^ 152) := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hTt : keyBlocks cbits.length nc 18 128 keySwitchBits
      (R₀.nh + nRounds (kind p) rustCnt (schedule p) + 408) ≤ 34670188 := by
    refine ((keyBlocks_mono 18 128 keySwitchBits hcb hnc le_rfl).trans_eq
      (keySwitch_keyBlocks _)).trans ?_
    omega
  exact (keySwitch_rom_successOnly_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO Src hwords Cm M₀ Sat TF hall₀ hser hserO hT hstmt hhead hhdr hhdrO₁
    hhdrO₂ hframe hTt (by norm_num) hw c (2 ^ 64) (2 ^ 64) hpre hpost hQ₁ hQ₃
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans (by norm_num))).mono
    (key_numeric_error_bound_le hc (e := 104) (by norm_num) (by norm_num))

/-- **The key switch authorization: the real game and the simulated game of the designed
prover are within `1 / 2 ^ 152`**, for at most `2 ^ 10` attempts and `2 ^ 64` queries to each
oracle before and after the proof.
`keySwitch_rom_numeric_successOnly_finite_security` at the sizes of this
key: `3692` data words (`hdata`) and `352` searches, `300` of the compact proof (`hcb`), 18
of the opening and `34` of the circuit transcript (`hT`).

The three numbers are measurements of one honest proof of the Rust at `8fd5d966`
(`notes/rust-drift.md`, section 2). **They fix a data length and counts of searches, not a
profile**: `p` is a parameter, `TF` (the facts on the steps of the clear prover) and `hT` (the
sizes of the sites of the step list) are hypotheses, and no theorem says that the relation of
this key has a profile and sites that satisfy them. The opening is that of the key switch;
the readings behind its numbers, the scope and what is not shown are at
`keySwitch_rom_successOnly_finite_security`.

**This theorem says nothing on completeness**
(`keySwitch_rom_successOnly_finite_security`); completeness of the retry policy at the key
switch is in `KeyOpeningSwitchDegree.lean`, with a weak constant. -/
theorem keySwitchKey_rom_numeric_successOnly_finite_security
    (hdata : dataWords p P.witnessWords = 3692)
    (Cm : Committed p P.witnessWords Fp Fq2 Stmt Wit)
    (M₀ : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit (Hd × (Fin Geometry.keySwitch.pins → F128))
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)) (Sat : Stmt → Wit → Prop)
    (TF : TableFacts P Cm Src M₀
      (replay (Why := Why) P (withPointsHeader header Geometry.keySwitch.pins))
      (rustDecoder (Fp := Fp) R₀.withPoints fq2 Novel.beta128 128 13 13 128 128
        keySwitch_queries₀_le keySwitch_queries₁_le p).laws Sat)
    (hall₀ : ∀ x hd, ∃ f : Fin R₀.nh → Block, header x (R₀.decH f) = hd)
    (hser : ∀ msg, (ser msg).length < 2 ^ 64) (hserO : ∀ msg, (serO msg).length < 2 ^ 64)
    {cbits : List ℕ} (hT : T.Sized (nRounds (kind p) rustCnt (schedule p)) cbits 34)
    (hcb : cbits.length = 300)
    (hn : R₀.nh + nRounds (kind p) rustCnt (schedule p) ≤ 2 ^ 16)
    (hstmt : ∀ a ∈ stmt, a.length < 2 ^ 64) (hhead : ∀ a ∈ head, a.length < 2 ^ 64)
    (hhdr : ∀ k ms bs, ∀ a ∈ hdr k ms bs, a.length < 2 ^ 64)
    (hhdrO₁ : ∀ ms bs, ∀ a ∈ hdrO₁ ms bs, a.length < 2 ^ 64)
    (hhdrO₂ : ∀ ms bs, ∀ a ∈ hdrO₂ ms bs, a.length < 2 ^ 64)
    (hframe : ∀ a, a.length < 2 ^ 64 → ∀ b ∈ frame a, b.length < 2 ^ 64)
    {x : Stmt} {w : Wit} (hw : Sat x w) {c : ℕ} (hc : c ≤ 2 ^ 10)
    {q₁ q₃ : Blake2sOracle → ℕ} {pre : Blake2sComp Aux}
    {post : Option Blake2sProof₃ → Aux → Blake2sComp γ}
    (hpre : pre.QueryBound q₁) (hpost : ∀ o aux, (post o aux).QueryBound q₃)
    (hQ₁ : ∀ j, q₁ j ≤ 2 ^ 64) (hQ₃ : ∀ j, q₃ j ≤ 2 ^ 64) :
    EventClose
      (keySwitchRealGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO Src
        (hdata.trans_le (by norm_num)) Cm M₀ Sat x w c pre post)
      (keySwitchSimGame fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀ paths₁ paths₂ ser serO
        (hdata.trans_le (by norm_num)) x c pre post)
      (1 / 2 ^ 152) :=
  keySwitch_rom_numeric_successOnly_finite_security fq2 Why T stmt head hdr hdrO₁ hdrO₂ frame R₀
    paths₁ paths₂ ser serO Src (hdata.trans_le (by norm_num)) Cm M₀ Sat TF hall₀ hser hserO hT
    (hcb.trans_le (by norm_num)) (by norm_num) hn hstmt hhead hhdr hhdrO₁ hhdrO₂ hframe hw hc hpre
    hpost hQ₁ hQ₃

end KeySwitch

end Sizes

/-! ## The opening of `2 ^ 15` words -/

/-- At the sizes of the step list and the opening of `2 ^ 15` words, `keyBlocks` is
`3 * n + 193465700` for `n` header samples: `82` more than the number `3 * n + 193465618` of
`recoveryBlocks_final`, because `keyBlocks` counts a digest and a root for the second block of
each of the `41` samples of 64 bytes, which has none. -/
theorem recovery15_keyBlocks (n : ℕ) :
    keyBlocks 356 40 18 128 recoveryBits (n + 978) = 3 * n + 193465700 := by
  have h := recoveryWorkBlocks_final
  unfold keyBlocks keySearchBlocks
  generalize ((List.range 18).map fun i => 1 + 2 ^ recoveryBits i * 128).sum = S at h ⊢
  rw [h]
  ring

section Recovery15

variable {Fp : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] {Stmt Wit HC Hd : Type}
  {slackBits m : ℕ} {header : Stmt → HC → Hd}
  (R₀ : HeaderReading Stmt HC Hd header Geometry.recovery) (fq2 : Block → Fp64.Fq2)
  (Why : Type)

variable (W words packingLog : ℕ)
  (coord : F128 → Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128)
  (basis dual : Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).lanes → F128) (rho : F128)
  (g : F128ˣ) (data : Stmt → Wit → ℕ → Bool) (C : Canon Fp m) (slots : ℕ)
  (limbs : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) → List Limb)
  (gate : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) →
    (Fin (Profile.recovery [2, 3, 4, 5, 3] slackBits).eqLog → Fp) → Gate Fp)
  (circuit : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) → Circuit F128)
  (gateWeight : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) → List F128 → ℕ → F128)
  (bindWeight : Ctx Stmt (Hd × (Fin Geometry.recovery.pins → F128))
    (Fin Geometry.recovery.pins → F128) →
    List (Event (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2) → ℕ → F128)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ 17 + 2 ^ 16)) → List Digest)
  (ser serO : RoundMsg (Fin Geometry.recovery.pins → F128) (Chunk (sorts Fp Fp64.Fq2)) F128 →
    List UInt8)
  {Aux γ : Type} (stmt head : List (List UInt8))
  (hdr : Context → List (List UInt8) → List Block → List (List UInt8))
  (hdrO₁ hdrO₂ : List (List UInt8) → List Block → List (List UInt8))
  (frame : List UInt8 → List (List UInt8))

local notation "𝔄" =>
  (recoveryPallas W words packingLog basis data C slots limbs gate :
    Pallas (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus m Fp Fp64.Fq2 Stmt
      Wit (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "𝒮" =>
  (recoveryPallasSource W words packingLog basis g data C slots limbs gate circuit gateWeight
    bindWeight :
      Source (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt
        (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "𝒫" =>
  (recoveryPallasCompiled W words packingLog coord basis dual rho g data C slots limbs gate
    circuit gateWeight bindWeight :
      Compiled (Profile.recovery [2, 3, 4, 5, 3] slackBits) Fp Fp64.Fq2 Stmt
        (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

local notation "𝔅" =>
  (Pallas.bridge 𝒫 𝔄 :
    Bridge (Profile.recovery [2, 3, 4, 5, 3] slackBits) words Fp64.modulus Fp Fp64.Fq2 Stmt Wit
      (Hd × (Fin Geometry.recovery.pins → F128)) (Fin Geometry.recovery.pins → F128))

/-- **The real game of the final corollary of `2 ^ 15` words is the real game of a key
opening**, by definition: `keyRealGame` at `Geometry.recovery`, the placement `recoveryS`, the
layout `recoveryLayout`, the pivots `recoveryPiv`, trees of `2 ^ 17` and `2 ^ 16` rows, the
caps `64`, the sites `recoverySteps` read off the Rust, the cap `128` and the bits
`recoveryBits`, for the table model of the Recovery key. -/
theorem finalRealGame_eq_keyRealGame (Satisfies : Stmt → Wit → Prop) (hwords : words ≤ 29853)
    (x : Stmt) (w : Wit) (c : ℕ) (pre : Blake2sComp Aux)
    (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    finalRealGame R₀ fq2 Why W words packingLog coord basis dual rho g data C slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame
        Satisfies hwords x w c pre post =
      keyRealGame R₀ fq2 64 17 16 64 64 recovery_queries₀_le recovery_queries₁_le Why (P := 𝒫)
        (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv paths₁
        paths₂ ser serO 𝒮 recoverySteps 128 recoveryBits stmt head hdr hdrO₁ hdrO₂ frame
        (Bridge.rows 𝒫 𝔅).committed ((Bridge.rows 𝒫 𝔅).model 𝒫) Satisfies x w c pre post :=
  rfl

/-- **The simulated game of the final corollary of `2 ^ 15` words is the simulated game of a
key opening**, by definition, at the parameters of `finalRealGame_eq_keyRealGame`. -/
theorem finalSimGame_eq_keySimGame (hwords : words ≤ 29853) (x : Stmt) (c : ℕ)
    (pre : Blake2sComp Aux) (post : Option Blake2sProof₃ → Aux → Blake2sComp γ) :
    finalSimGame R₀ fq2 Why W words packingLog coord basis dual rho g data C slots limbs gate
        circuit gateWeight bindWeight paths₁ paths₂ ser serO stmt head hdr hdrO₁ hdrO₂ frame hwords
        x c pre post =
      keySimGame R₀ fq2 64 17 16 64 64 recovery_queries₀_le recovery_queries₁_le Why (P := 𝒫)
        (recoveryLayout _ words (recovery_at_dataWords_le hwords slackBits)) recoveryPiv paths₁
        paths₂ ser serO recoverySteps 128 recoveryBits stmt head hdr hdrO₁ hdrO₂ frame x c pre
        post :=
  rfl

end Recovery15

end Recovery

end PQZcash.Hinoki.ZK