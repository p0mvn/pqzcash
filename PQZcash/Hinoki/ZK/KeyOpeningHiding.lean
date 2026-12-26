module

public import PQZcash.Hinoki.ZK.PruneCompact
public import PQZcash.Hinoki.ZK.GoodCheckCompact
public import PQZcash.Hinoki.ZK.KeyOpening

@[expose] public section

/-!
# Hiding given the public check, for the opening of any key

`PruneCompact.lean` proves the hiding endpoints of the step list with the compact opening for
every geometry `G`, placement `S` and data layout `D`, and states them at one size, `2 ^ 15`
words. This file states them for every `LayoutS.KeyOpening` and at the openings of
`KeyOpening.lean`: `2 ^ 15`, `2 ^ 16`, `2 ^ 17` words and the key switch.

Three statements are kept apart for the proof system. This file has the first only.

1. **Hiding given the check** (here): if the public check passes, what is published has the law
   of a simulator that takes no witness. Exact, no probability.
2. Completeness of the retry policy: how often the check rejects an honest attempt. Not here.
3. Zero knowledge of the hashed prover in the random-oracle model. Not here.

## The check

In `PruneCompact.lean` the check `good` is a parameter with the hypothesis `hgood`: it implies
the public predicate `Prune.GoodSPruned`. The names with `_checked` here fix the check instead:
`CompactS.checkOf D F R.query`, the computable test `Prune.goodCheckPruned` at the coins of the
frame and the extended weights of the query. `hgood` is then
`Prune.goodSPruned_of_goodCheckPruned` and is not a hypothesis.

`checkOf` is the pruned check without the zero-coin rule. The check of the designed prover,
`Decoder.good`, is `checkOf` together with the reject of a zero coin (`CompactS.zeroBad`). The
`_checked` theorems condition on `checkOf` alone; hiding for the check of the designed prover
is an instance of the `_pruned` forms, in which the check is a parameter that implies
`Prune.GoodSPruned`.

## Results

For every geometry, placement and data layout:

* `recovery_compact_lateChecked_checked_hvzk_capstone`: one attempt, coins first.
* `recovery_compact_successOnly_checked_hvzk_capstone`: the retrying prover, success only.
* `recovery_compact_sampled_successOnly_checked_hvzk_error_bound`: the same with the sampled
  Pallas pads, within `c * (pallasPadCount p * pallasError)`.

For every opening `O` and every number of committed words that fits
(`hfit : dataWords p P.witnessWords + O.region ≤ O.words`):

* `opening_successOnly_pruned_hvzk_capstone`, with the check a parameter.
* `opening_successOnly_checked_hvzk_capstone`.

At a size, with `hwords` in place of `hfit`, three theorems each:
`…_successOnly_pruned_hvzk_capstone` with the check a parameter,
`…_successOnly_checked_hvzk_capstone` with the check `checkOf`, and
`…_sampled_successOnly_checked_hvzk_error_bound` with the sampled Pallas pads.

| Prefix | Size | `hwords` |
| --- | --- | --- |
| `recovery16_` | `2 ^ 16` words | at most `63488` committed words |
| `recovery17_` | `2 ^ 17` words | at most `128512` |
| `keySwitch_` | key switch, `2 ^ 13` words | at most `6144` |

At `2 ^ 15` words the general statement is the existing one:
`KeyOpening.recovery15.layout` is `recoveryLayout` (`recovery15_layout`, by definition), and
the `example` after it proves the statement of
`recovery_placementS_successOnly_pruned_hvzk_capstone` word for word from
`opening_successOnly_pruned_hvzk_capstone`.

## What is not covered

The profile `p`, the compiled relation `P`, the tables, the prover model and the facts `H` on
single steps are parameters and hypotheses: these are statements about the proof system, not
about one circuit. No hash layer. No probability that an attempt passes. No view that contains a
failed attempt. The region of `2 ^ 17` words is not a decision of the designers
(`KeyOpening.lean`).
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS Prune

/-! ## The layouts -/

/-- **The committed vector as data of an opening.** If the committed words and the region fit
in the physical words, the committed words are the last physical words and none is in the
region. The committed word with flat index `i` is at the physical word
`O.words - dataWords p words + i`. -/
def _root_.PQZcash.Hinoki.ZK.LayoutS.KeyOpening.layout (O : KeyOpening) (p : Profile) (words : ℕ)
    (h : dataWords p words + O.region ≤ O.words) : LayoutS.DataLayout O.S (DataIdx p words) :=
  O.dataOf (flatIdx p words) h

/-- At `2 ^ 15` words the layout of an opening is `recoveryLayout`. -/
theorem recovery15_layout (p : Profile) (words : ℕ) (h : dataWords p words ≤ 30720) :
    KeyOpening.recovery15.layout p words ((KeyOpening.recovery15_fit _).2 h) =
      recoveryLayout p words h :=
  rfl

/-- The committed vector as data of the placement at `2 ^ 16` words, for at most `63488`
committed words: none is below word `2048`. -/
def recovery16Layout (p : Profile) (words : ℕ) (h : dataWords p words ≤ 63488) :
    LayoutS.DataLayout recovery16S (DataIdx p words) :=
  KeyOpening.recovery16.layout p words ((KeyOpening.recovery16_fit _).2 h)

/-- The committed vector as data of the placement at `2 ^ 17` words, for at most `128512`
committed words: none is below word `2560`. -/
def recovery17Layout (p : Profile) (words : ℕ) (h : dataWords p words ≤ 128512) :
    LayoutS.DataLayout recovery17S (DataIdx p words) :=
  KeyOpening.recovery17.layout p words ((KeyOpening.recovery17_fit _).2 h)

/-- The committed vector as data of the placement of the key switch, for at most `6144`
committed words: none is below word `2048`. -/
def keySwitchLayout (p : Profile) (words : ℕ) (h : dataWords p words ≤ 6144) :
    LayoutS.DataLayout keySwitchS (DataIdx p words) :=
  KeyOpening.keySwitch.layout p words ((KeyOpening.keySwitch_fit _).2 h)

section Endpoints

open scoped ENNReal

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile} {G : Geometry}
  {S : Placement G} {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  {T : Tables p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
    (Data p P.witnessWords)}
  {C : Committed p P.witnessWords Fp Fq2 Stmt Wit} {ν : Laws (sorts Fp Fq2) HC}
  {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-! ## Any geometry, placement and layout, with the public check -/

/-- **Hiding given the check, one attempt, coins first.** For every geometry, placement and
data layout, the whole view of one attempt with the pin solve and the late check
`checkOf D F _` has the law of `attemptSimulator`. Named assumptions: `H`, the facts on single
steps of the clear prover; `hall`, every header is possible. -/
theorem recovery_compact_lateChecked_checked_hvzk_capstone
    (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (F : Frame F128 G Hd OC)
    (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd) :
    PerfectHVZK Satisfies
      (attemptLaw M (replay (Why := Why) P header) (tapes ν (schedule p)) D F piv ν'
        (lateCheck (checkOf D F (replay (Why := Why) P header).query)))
      (attemptSimulator (replay (Why := Why) P header) ν D F piv ν'
        (checkOf D F (replay (Why := Why) P header).query)) :=
  recovery_compact_lateChecked_pruned_hvzk_capstone D F piv ν' _ H hall
    fun _ _ _ _ _ _ _ hg => goodSPruned_of_goodCheckPruned _ _ _ hg

/-- **Hiding given the check, exact: the step list with the compact opening of a placement S,
success only.** For every geometry, placement and data layout, and for every satisfying
witness, what the retrying prover publishes has the law of `retrySimulator`, which takes no
witness. The check of an attempt is `checkOf D F _`: the test `Prune.goodCheckPruned` at the
coins of the frame and the extended weights of the query.

Named assumptions: `H`, the facts on single steps of the clear prover. `hall`, every header is
possible. The frame `F`, the law `ν'`, the pivots `piv`, `part` and `c` are parameters. It does
not cover the hash layer, the probability that an attempt fails, a view that contains a failed
attempt, or the steps of the list beyond `H`. -/
theorem recovery_compact_successOnly_checked_hvzk_capstone
    {Part : FinalPub p Fp Fq2 Stmt Hd G OC → Type*}
    (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (F : Frame F128 G Hd OC)
    (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin G.pins → F128) (pub : FinalPub p Fp Fq2 Stmt Hd G OC),
      (Fin G.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p)) D F piv ν'
        (checkOf D F (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν D F piv ν'
        (checkOf D F (replay (Why := Why) P header).query) c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone D F piv ν' _ H hall
    (fun _ _ _ _ _ _ _ hg => goodSPruned_of_goodCheckPruned _ _ _ hg) part c

end Endpoints

section KeyOpening

open scoped ENNReal

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile} (O : KeyOpening)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin O.G.pins → F128)}
  {T : Tables p Fp Fq2 Stmt Hd (Fin O.G.pins → F128)}
  {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin O.G.pins → F128)
    (Data p P.witnessWords)}
  {C : Committed p P.witnessWords Fp Fq2 Stmt Wit} {ν : Laws (sorts Fp Fq2) HC}
  {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-! ## Any opening -/

/-- **Hiding for an opening, with the check a parameter.**
`recovery_compact_successOnly_pruned_hvzk_capstone` for the placement of the opening `O` and
the layout `O.layout`. Conditional on `hfit`: the committed words and the region of `O` fit in
its physical words. The other assumptions are unchanged, with `GoodSPruned` at `O.S`. -/
theorem opening_successOnly_pruned_hvzk_capstone
    {Part : FinalPub p Fp Fq2 Stmt Hd O.G OC → Type*}
    (hfit : dataWords p P.witnessWords + O.region ≤ O.words) (F : Frame F128 O.G Hd OC)
    (piv : Fin O.G.pins → O.S.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin O.G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd O.G OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned O.S (F.coins hd oc)
          ((O.layout p P.witnessWords hfit).extend ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin O.G.pins → F128) (pub : FinalPub p Fp Fq2 Stmt Hd O.G OC),
      (Fin O.G.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (O.layout p P.witnessWords hfit) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν (O.layout p P.witnessWords hfit) F piv ν'
        good c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone _ F piv ν' good H hall hgood part c

/-- **Hiding given the check, for an opening.** For every opening `O` whose physical words hold
the committed words after its region (`hfit`), and for every satisfying witness, what the
retrying prover publishes has the law of `retrySimulator`. The check of an attempt is the test
`Prune.goodCheckPruned` (`checkOf`). Named assumptions: `hfit`; `H`, the facts on single steps
of the clear prover; `hall`, every header is possible. What it does not cover is listed at
`recovery_compact_successOnly_checked_hvzk_capstone`. -/
theorem opening_successOnly_checked_hvzk_capstone
    {Part : FinalPub p Fp Fq2 Stmt Hd O.G OC → Type*}
    (hfit : dataWords p P.witnessWords + O.region ≤ O.words) (F : Frame F128 O.G Hd OC)
    (piv : Fin O.G.pins → O.S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin O.G.pins → F128) (pub : FinalPub p Fp Fq2 Stmt Hd O.G OC),
      (Fin O.G.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (O.layout p P.witnessWords hfit) F piv ν'
        (checkOf (O.layout p P.witnessWords hfit) F (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν (O.layout p P.witnessWords hfit) F piv ν'
        (checkOf (O.layout p P.witnessWords hfit) F (replay (Why := Why) P header).query) c) :=
  recovery_compact_successOnly_checked_hvzk_capstone _ F piv ν' H hall part c

end KeyOpening

section Sizes

open scoped ENNReal

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type} {OC : Type*} {p : Profile}
  {ν : Laws (sorts Fp Fq2) HC} {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-! ## The sizes -/

/-- At `2 ^ 15` words the statement for an opening is the statement of
`recovery_placementS_successOnly_pruned_hvzk_capstone`, word for word. -/
example
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.recovery.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.recovery.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.recovery.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 30720) (F : Frame F128 Geometry.recovery Hd OC)
    (piv : Fin Geometry.recovery.pins → recoveryS.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin Geometry.recovery.pins → F128) →
      FinalPub p Fp Fq2 Stmt Hd Geometry.recovery OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned recoveryS (F.coins hd oc)
          ((recoveryLayout p P.witnessWords hwords).extend
            ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin Geometry.recovery.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery OC),
      (Fin Geometry.recovery.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (recoveryLayout p P.witnessWords hwords) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν (recoveryLayout p P.witnessWords hwords)
        F piv ν' good c) :=
  opening_successOnly_pruned_hvzk_capstone KeyOpening.recovery15
    ((KeyOpening.recovery15_fit _).2 hwords) F piv ν' good H hall hgood part c

/-- **Hiding at `2 ^ 16` words, with the check a parameter.**
`recovery_compact_successOnly_pruned_hvzk_capstone` for the placement `recovery16S` and the layout
`recovery16Layout`. Conditional on `hwords`: there are at most `63488` committed words. The other
assumptions are unchanged, with `GoodSPruned` at `recovery16S`. -/
theorem recovery16_successOnly_pruned_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.recovery16.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.recovery16.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.recovery16.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery16 OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 63488) (F : Frame F128 Geometry.recovery16 Hd OC)
    (piv : Fin Geometry.recovery16.pins → recovery16S.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin Geometry.recovery16.pins → F128) →
      FinalPub p Fp Fq2 Stmt Hd Geometry.recovery16 OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned recovery16S (F.coins hd oc)
          ((recovery16Layout p P.witnessWords hwords).extend
            ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin Geometry.recovery16.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery16 OC),
      (Fin Geometry.recovery16.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (recovery16Layout p P.witnessWords hwords) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν (recovery16Layout p P.witnessWords hwords)
        F piv ν' good c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone _ F piv ν' good H hall hgood part c

/-- **Hiding given the check at `2 ^ 16` words.** For every profile and compiled relation with at
most `63488` committed words (`hwords`), and for every satisfying witness, what the retrying
prover publishes has the law of `retrySimulator`, which takes no witness. The placement is
`recovery16S`, the layout `recovery16Layout`, and the check of an attempt is the test
`Prune.goodCheckPruned` (`checkOf`).

Named assumptions: `hwords`. `H`, the facts on single steps of the clear prover. `hall`, every
header is possible. It does not cover the hash layer, the probability that an attempt fails, a
view that contains a failed attempt, or the steps of the list beyond `H`. -/
theorem recovery16_successOnly_checked_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.recovery16.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.recovery16.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.recovery16.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery16 OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 63488) (F : Frame F128 Geometry.recovery16 Hd OC)
    (piv : Fin Geometry.recovery16.pins → recovery16S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.recovery16.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery16 OC),
      (Fin Geometry.recovery16.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (recovery16Layout p P.witnessWords hwords) F piv ν'
        (checkOf (recovery16Layout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν (recovery16Layout p P.witnessWords hwords)
        F piv ν'
        (checkOf (recovery16Layout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) c) :=
  recovery_compact_successOnly_checked_hvzk_capstone _ F piv ν' H hall part c

/-- **Hiding at `2 ^ 17` words, with the check a parameter.**
`recovery_compact_successOnly_pruned_hvzk_capstone` for the placement `recovery17S` and the layout
`recovery17Layout`. Conditional on `hwords`: there are at most `128512` committed words. The other
assumptions are unchanged, with `GoodSPruned` at `recovery17S`. The region of 2560 words at
this size is not a decision of the designers. -/
theorem recovery17_successOnly_pruned_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.recovery17.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.recovery17.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.recovery17.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery17 OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 128512) (F : Frame F128 Geometry.recovery17 Hd OC)
    (piv : Fin Geometry.recovery17.pins → recovery17S.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin Geometry.recovery17.pins → F128) →
      FinalPub p Fp Fq2 Stmt Hd Geometry.recovery17 OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned recovery17S (F.coins hd oc)
          ((recovery17Layout p P.witnessWords hwords).extend
            ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin Geometry.recovery17.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery17 OC),
      (Fin Geometry.recovery17.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (recovery17Layout p P.witnessWords hwords) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν (recovery17Layout p P.witnessWords hwords)
        F piv ν' good c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone _ F piv ν' good H hall hgood part c

/-- **Hiding given the check at `2 ^ 17` words.** For every profile and compiled relation with at
most `128512` committed words (`hwords`), and for every satisfying witness, what the retrying
prover publishes has the law of `retrySimulator`, which takes no witness. The placement is
`recovery17S`, the layout `recovery17Layout`, and the check of an attempt is the test
`Prune.goodCheckPruned` (`checkOf`).

Named assumptions: `hwords`. `H`, the facts on single steps of the clear prover. `hall`, every
header is possible. It does not cover the hash layer, the probability that an attempt fails, a
view that contains a failed attempt, or the steps of the list beyond `H`. The region of 2560
words at this size is not a decision of the designers. -/
theorem recovery17_successOnly_checked_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.recovery17.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.recovery17.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.recovery17.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery17 OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 128512) (F : Frame F128 Geometry.recovery17 Hd OC)
    (piv : Fin Geometry.recovery17.pins → recovery17S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.recovery17.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.recovery17 OC),
      (Fin Geometry.recovery17.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (recovery17Layout p P.witnessWords hwords) F piv ν'
        (checkOf (recovery17Layout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν (recovery17Layout p P.witnessWords hwords)
        F piv ν'
        (checkOf (recovery17Layout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) c) :=
  recovery_compact_successOnly_checked_hvzk_capstone _ F piv ν' H hall part c

/-- **Hiding at the key switch, with the check a parameter.**
`recovery_compact_successOnly_pruned_hvzk_capstone` for the placement `keySwitchS` and the layout
`keySwitchLayout`. Conditional on `hwords`: there are at most `6144` committed words. The other
assumptions are unchanged, with `GoodSPruned` at `keySwitchS`. -/
theorem keySwitch_successOnly_pruned_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.keySwitch.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 6144) (F : Frame F128 Geometry.keySwitch Hd OC)
    (piv : Fin Geometry.keySwitch.pins → keySwitchS.PadIdx) (ν' : PMF OC)
    (good : Hd → (Fin Geometry.keySwitch.pins → F128) →
      FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC → Bool)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (hgood : ∀ x hd h pub oc,
      (publicGame (replay (Why := Why) P header) (schedule p)).SimReachable
        (tapes ν (schedule p)) x hd h pub →
      oc ∈ ν'.support → good hd h (hd, pub, oc) = true →
        GoodSPruned keySwitchS (F.coins hd oc)
          ((keySwitchLayout p P.witnessWords hwords).extend
            ((replay (Why := Why) P header).query pub)))
    (part : ∀ (_ : Hd) (_ : Fin Geometry.keySwitch.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC),
      (Fin Geometry.keySwitch.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (keySwitchLayout p P.witnessWords hwords) F piv ν' good part c)
      (retrySimulator (replay (Why := Why) P header) ν (keySwitchLayout p P.witnessWords hwords)
        F piv ν' good c) :=
  recovery_compact_successOnly_pruned_hvzk_capstone _ F piv ν' good H hall hgood part c

/-- **Hiding given the check at the key switch.** For every profile and compiled relation with at
most `6144` committed words (`hwords`), and for every satisfying witness, what the retrying
prover publishes has the law of `retrySimulator`, which takes no witness. The placement is
`keySwitchS`, the layout `keySwitchLayout`, and the check of an attempt is the test
`Prune.goodCheckPruned` (`checkOf`).

Named assumptions: `hwords`. `H`, the facts on single steps of the clear prover. `hall`, every
header is possible. It does not cover the hash layer, the probability that an attempt fails, a
view that contains a failed attempt, or the steps of the list beyond `H`. -/
theorem keySwitch_successOnly_checked_hvzk_capstone
    {P : Compiled p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {T : Tables p Fp Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin Geometry.keySwitch.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords Fp Fq2 Stmt Wit}
    {Part : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 6144) (F : Frame F128 Geometry.keySwitch Hd OC)
    (piv : Fin Geometry.keySwitch.pins → keySwitchS.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.keySwitch.pins → F128)
      (pub : FinalPub p Fp Fq2 Stmt Hd Geometry.keySwitch OC),
      (Fin Geometry.keySwitch.laterCount → F128) → Part pub) (c : ℕ) :
    PerfectHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header) (tapes ν (schedule p))
        (keySwitchLayout p P.witnessWords hwords) F piv ν'
        (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν (keySwitchLayout p P.witnessWords hwords)
        F piv ν'
        (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) c) :=
  recovery_compact_successOnly_checked_hvzk_capstone _ F piv ν' H hall part c

end Sizes

section Sampled

open scoped ENNReal

open Sampling CompElliptic.Fields.Pasta

variable {Fq2 : Type} [Field Fq2] [Fintype Fq2] [DecidableEq Fq2] {Stmt Wit HC Hd Why : Type}
  {OC : Type*} {p : Profile} {ν : Laws (sorts PallasBaseField Fq2) HC}
  {Satisfies : Stmt → Wit → Prop} {header : Stmt → HC → Hd}

/-! ## The sampled Pallas pads -/

/-- **Hiding given the check, with the sampled Pallas pads.** Under the assumptions of
`recovery_compact_successOnly_checked_hvzk_capstone`, with every Pallas pad of the step list 64
uniform bytes reduced modulo the field size, what the retrying prover publishes is within
`c * (pallasPadCount p * pallasError)` of the law of the same `retrySimulator`, for every
geometry, placement and data layout. -/
theorem recovery_compact_sampled_successOnly_checked_hvzk_error_bound {G : Geometry}
    {S : Placement G} {P : Compiled p PallasBaseField Fq2 Stmt Hd (Fin G.pins → F128)}
    {T : Tables p PallasBaseField Fq2 Stmt Hd (Fin G.pins → F128)}
    {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
      (Data p P.witnessWords)}
    {C : Committed p P.witnessWords PallasBaseField Fq2 Stmt Wit}
    {Part : FinalPub p PallasBaseField Fq2 Stmt Hd G OC → Type*}
    (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (F : Frame F128 G Hd OC)
    (piv : Fin G.pins → S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin G.pins → F128)
      (pub : FinalPub p PallasBaseField Fq2 Stmt Hd G OC),
      (Fin G.laterCount → F128) → Part pub) (c : ℕ) :
    StatisticalHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header)
        (sampledTapes (kind p) ν (schedule p) (recoverySampler Fq2)) D F piv ν'
        (checkOf D F (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν D F piv ν'
        (checkOf D F (replay (Why := Why) P header).query) c)
      (c * (pallasPadCount p * pallasError)) :=
  recovery_compact_sampled_successOnly_pruned_hvzk_error_bound D F piv ν' _ H hall
    (fun _ _ _ _ _ _ _ hg => goodSPruned_of_goodCheckPruned _ _ _ hg) part c

/-- **Hiding given the check at `2 ^ 16` words, with the sampled Pallas pads.** Under the
assumptions of `recovery16_successOnly_checked_hvzk_capstone`, with every Pallas pad of the step
list 64 uniform bytes reduced modulo the field size, what the retrying prover publishes is
within `c * (pallasPadCount p * pallasError)` of the law of the same `retrySimulator`. The
bound says nothing about how often an attempt fails, and the XOF that gives the bytes is taken
as uniform. -/
theorem recovery16_sampled_successOnly_checked_hvzk_error_bound
    {P : Compiled p PallasBaseField Fq2 Stmt Hd (Fin Geometry.recovery16.pins → F128)}
    {T : Tables p PallasBaseField Fq2 Stmt Hd (Fin Geometry.recovery16.pins → F128)}
    {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd
      (Fin Geometry.recovery16.pins → F128) (Data p P.witnessWords)}
    {C : Committed p P.witnessWords PallasBaseField Fq2 Stmt Wit}
    {Part : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.recovery16 OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 63488) (F : Frame F128 Geometry.recovery16 Hd OC)
    (piv : Fin Geometry.recovery16.pins → recovery16S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.recovery16.pins → F128)
      (pub : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.recovery16 OC),
      (Fin Geometry.recovery16.laterCount → F128) → Part pub) (c : ℕ) :
    StatisticalHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header)
        (sampledTapes (kind p) ν (schedule p) (recoverySampler Fq2))
        (recovery16Layout p P.witnessWords hwords) F piv ν'
        (checkOf (recovery16Layout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν (recovery16Layout p P.witnessWords hwords)
        F piv ν'
        (checkOf (recovery16Layout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) c)
      (c * (pallasPadCount p * pallasError)) :=
  recovery_compact_sampled_successOnly_checked_hvzk_error_bound _ F piv ν' H hall part c

/-- **Hiding given the check at `2 ^ 17` words, with the sampled Pallas pads.** Under the
assumptions of `recovery17_successOnly_checked_hvzk_capstone`, with every Pallas pad of the step
list 64 uniform bytes reduced modulo the field size, what the retrying prover publishes is
within `c * (pallasPadCount p * pallasError)` of the law of the same `retrySimulator`. The
bound says nothing about how often an attempt fails, and the XOF that gives the bytes is taken
as uniform. The region of 2560 words at this size is not a decision of the designers. -/
theorem recovery17_sampled_successOnly_checked_hvzk_error_bound
    {P : Compiled p PallasBaseField Fq2 Stmt Hd (Fin Geometry.recovery17.pins → F128)}
    {T : Tables p PallasBaseField Fq2 Stmt Hd (Fin Geometry.recovery17.pins → F128)}
    {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd
      (Fin Geometry.recovery17.pins → F128) (Data p P.witnessWords)}
    {C : Committed p P.witnessWords PallasBaseField Fq2 Stmt Wit}
    {Part : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.recovery17 OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 128512) (F : Frame F128 Geometry.recovery17 Hd OC)
    (piv : Fin Geometry.recovery17.pins → recovery17S.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.recovery17.pins → F128)
      (pub : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.recovery17 OC),
      (Fin Geometry.recovery17.laterCount → F128) → Part pub) (c : ℕ) :
    StatisticalHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header)
        (sampledTapes (kind p) ν (schedule p) (recoverySampler Fq2))
        (recovery17Layout p P.witnessWords hwords) F piv ν'
        (checkOf (recovery17Layout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν (recovery17Layout p P.witnessWords hwords)
        F piv ν'
        (checkOf (recovery17Layout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) c)
      (c * (pallasPadCount p * pallasError)) :=
  recovery_compact_sampled_successOnly_checked_hvzk_error_bound _ F piv ν' H hall part c

/-- **Hiding given the check at the key switch, with the sampled Pallas pads.** Under the
assumptions of `keySwitch_successOnly_checked_hvzk_capstone`, with every Pallas pad of the step
list 64 uniform bytes reduced modulo the field size, what the retrying prover publishes is
within `c * (pallasPadCount p * pallasError)` of the law of the same `retrySimulator`. The
bound says nothing about how often an attempt fails, and the XOF that gives the bytes is taken
as uniform. -/
theorem keySwitch_sampled_successOnly_checked_hvzk_error_bound
    {P : Compiled p PallasBaseField Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {T : Tables p PallasBaseField Fq2 Stmt Hd (Fin Geometry.keySwitch.pins → F128)}
    {M : ProverModel (sorts PallasBaseField Fq2) (kind p) Stmt Wit Hd
      (Fin Geometry.keySwitch.pins → F128) (Data p P.witnessWords)}
    {C : Committed p P.witnessWords PallasBaseField Fq2 Stmt Wit}
    {Part : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.keySwitch OC → Type*}
    (hwords : dataWords p P.witnessWords ≤ 6144) (F : Frame F128 Geometry.keySwitch Hd OC)
    (piv : Fin Geometry.keySwitch.pins → keySwitchS.PadIdx) (ν' : PMF OC)
    (H : StepFacts P T C M (replay (Why := Why) P header) ν Satisfies)
    (hall : ∀ x hd, ∃ hc ∈ ν.header.support, header x hc = hd)
    (part : ∀ (_ : Hd) (_ : Fin Geometry.keySwitch.pins → F128)
      (pub : FinalPub p PallasBaseField Fq2 Stmt Hd Geometry.keySwitch OC),
      (Fin Geometry.keySwitch.laterCount → F128) → Part pub) (c : ℕ) :
    StatisticalHVZK Satisfies
      (publishedLaw M (replay (Why := Why) P header)
        (sampledTapes (kind p) ν (schedule p) (recoverySampler Fq2))
        (keySwitchLayout p P.witnessWords hwords) F piv ν'
        (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) part c)
      (retrySimulator (replay (Why := Why) P header) ν (keySwitchLayout p P.witnessWords hwords)
        F piv ν'
        (checkOf (keySwitchLayout p P.witnessWords hwords) F
          (replay (Why := Why) P header).query) c)
      (c * (pallasPadCount p * pallasError)) :=
  recovery_compact_sampled_successOnly_checked_hvzk_error_bound _ F piv ν' H hall part c

end Sampled

end Recovery

end PQZcash.Hinoki.ZK
