module

public import CompElliptic.Fields.Pasta
public import PQZcash.Fields.Binary128
public import PQZcash.Fields.Fp64
public import PQZcash.Hinoki.Merkle
public import PQZcash.Hinoki.Transcript
public import PQZcash.Hinoki.ZK.Blake2sForget
public import PQZcash.Hinoki.ZK.Blake2sTrees
public import PQZcash.Hinoki.ZK.Blake2sWork
public import PQZcash.Hinoki.ZK.Blake2sWorkRetry
public import PQZcash.Hinoki.ZK.Blake2sOpen
public import PQZcash.Hinoki.ZK.FiatShamirOpenBridge
public import PQZcash.Hinoki.ZK.FiatShamirOpenRun
public import PQZcash.Hinoki.ZK.SaltSeedOpen
public import PQZcash.Hinoki.ZK.Blake2sBridge
public import PQZcash.Hinoki.ZK.CompactSBridge
public import PQZcash.Hinoki.ZK.RoundsToy
public import PQZcash.Hinoki.ZK.Blake2sFormat
public import PQZcash.Hinoki.ZK.Blake2s
public import PQZcash.Hinoki.ZK.Blake2sTranscript
public import PQZcash.Hinoki.ZK.Blake2sMerkle
public import PQZcash.Hinoki.ZK.Compose
public import PQZcash.Hinoki.ZK.FiatShamirRetry
public import PQZcash.Hinoki.ZK.JointView
public import PQZcash.Hinoki.ZK.Mask
public import PQZcash.Hinoki.ZK.Novel
public import PQZcash.Hinoki.ZK.NovelRows
public import PQZcash.Hinoki.ZK.Prefix
public import PQZcash.Hinoki.ZK.ROM
public import PQZcash.Hinoki.ZK.RealPass
public import PQZcash.Hinoki.ZK.SearchTape
public import PQZcash.Hinoki.ZK.SearchTapeOverflow
public import PQZcash.Hinoki.ZK.OpenWorkRounds
public import PQZcash.Hinoki.ZK.SearchTapeComplete
public import PQZcash.Hinoki.ZK.ShadowFree
public import PQZcash.Hinoki.ZK.OpenWorkLayout
public import PQZcash.Hinoki.ZK.PositionsLoopLaw
public import PQZcash.Hinoki.ZK.Blake2sOpenWork
public import PQZcash.Hinoki.ZK.Blake2sOpenLayout
public import PQZcash.Hinoki.ZK.RecoveryS
public import PQZcash.Hinoki.ZK.SaltSeed
public import PQZcash.Hinoki.ZK.Sampling
public import PQZcash.Hinoki.ZK.Stage
public import PQZcash.Hinoki.ZK.TablesMini
public import PQZcash.Hinoki.ZK.Trace
public import PQZcash.Hinoki.ZK.TraceBasis
public import PQZcash.Hinoki.ZK.Trees
public import PQZcash.Hinoki.ZK.Xor
public import PQZcash.Hinoki.ZK.BlockField
public import PQZcash.Hinoki.ZK.GoodProbExtra
public import PQZcash.Hinoki.ZK.GoodProbH2Novel
public import PQZcash.Hinoki.ZK.KeyOpening
public import PQZcash.Hinoki.ZK.MaskedLanes
public import PQZcash.Hinoki.ZK.PrefixRoundsS
public import PQZcash.Hinoki.ZK.RecoveryRomFullLoop
public import PQZcash.Hinoki.ZK.RecoveryRomMiniCheck
public import PQZcash.Hinoki.ZK.RowSlices
public import PQZcash.Meta.AxiomCheck
public import PQZcash.Polynomial.SchwartzZippel
public import PQZcash.Ledger.Model
public import PQZcash.Ledger.Effects
public import PQZcash.Ledger.Balance
public import PQZcash.Ledger.BalanceSubset
public import PQZcash.Ledger.IronwoodJoinSplit
public import PQZcash.Ledger.IronwoodBalance
public import PQZcash.Ledger.IronwoodPool
public import PQZcash.Ledger.Merkle
public import PQZcash.Security.KeyBinding.Basic
-- The module that owns the one `native_decide` certificate named below: `+native` checks where
-- its auxiliary axiom was emitted, which needs that module's private declaration ranges.
import all CompElliptic.Fields.Pasta

/-!
# Trust boundary, build-checked

The library-wide census that makes the trust claims build-time checks rather than prose: a change
that widens a declaration's trusted base — a `sorry` reached through some dependency, an unexpected
axiom, or `native_decide` where none was permitted — fails this file rather than passing silently.

Two commands from `PQZcash.Meta.AxiomCheck`, per the breaks-as-computed-data discipline:

* **Computed break reductions** get `assert_computable`: the declaration is a plain `def` — not a
  theorem, marked neither `unsafe`/`partial` nor `noncomputable` — with axioms bounded by
  `propext` / `Quot.sound`. `+choice` additionally permits `Classical.choice`; with the
  plain-`def` check this asserts choice enters only through erased `Prop` certificate fields, so
  the break data cannot have been conjured from mere propositional existence.
* **Theorems** get `assert_axioms`, an upper bound at the standard tier
  (`propext` / `Classical.choice` / `Quot.sound`). Both commands reject `sorryAx`.

Axioms bound what the *kernel* was asked to believe; they say nothing about what compiled code runs,
and a `+native` entry is a `native_decide` proof that runs it. Both commands therefore also bound
the compiled surface: outside the ambient roots (`PQZcash.Meta.ambientPackageRoots`, the Lean
toolchain and the pinned mathlib stack), nothing may substitute a compiled body
(`@[implemented_by]`, `@[extern]`) and no `partial` declaration may appear in what a
`native_decide` certificate evaluated. There is no disclosure list for the first — a substitution
in a declaration this repository owns is rejected outright — and `@[csimp]` is not an alternative:
the library does not use it, because the equality proof it requires does not address the expansion
of the trusted base. Should one appear, it needs an `assert_axioms` entry of its own, which
`scripts/check_csimp_census.sh` enforces: the compiler applies the replacement in all downstream
compiled code, but the axioms of the lemma's proof are not propagated into downstream
`native_decide` axiom tracking (lean4#7463).

That bound reaches as far as the census entries do, which is not the same as every module built. The
compiled-body sweep is stated over an entry's whole import closure rather than its dependency cone,
so one entry covers far more than it depends on — but it still runs *from* entries, and a module that
neither holds one nor is imported by one is outside every closure the sweep is stated over.

Both commands are built on `Lean.collectAxioms`, which walks a declaration's transitive
*dependencies*. Coverage therefore flows downwards only: a declaration that nothing censused
depends on is checked by nothing, however prominent it is. Deliverable endpoints are exactly the
top-level leaves, so they must be pinned *directly* — never left to inherit coverage from some
dependent, which would vanish the moment that dependent is refactored.
`scripts/check_endpoint_census.sh` enforces this in CI, and `PQZcash/CensusCheck.lean` enforces it a
second time from the elaborated environment. A public endpoint must carry one of the semantic
markers `_error_bound`, `_finite_security`, `_prob_le` (or its other spellings `_measure_le` and
`_probability_bound`), or `_capstone`. A marker counts in any position, so qualifying a claim —
`_prob_le_of_<premise>`, `_prob_le_at_<instance>`, `_measure_le_for` — never retires its pin.

Entries are grouped under a heading for the layer they belong to as that layer lands.

Entries with no flag rest on Lean's three standard axioms alone. An entry with
`+native(pallasBase)` also trusts one compiled check, about the order of the root of unity
that the Pallas base field's square roots use. It enters through the definition of the
simplified SWU map's parameters. It also enters through one of CompElliptic's lemmas about
that map, `sqrtRatio_true_iff`: the map's test for a square accepts every square. The proof
that the map's other candidate is off the curve uses that lemma.
-/

/-! ## Fields (`PQZcash/Fields/`) -/

assert_axioms PQZcash.Fields.Fp64.modulus_prime
assert_axioms PQZcash.Fields.Fp64.two_not_isSquare
assert_axioms PQZcash.Fields.Fp64.extensionParams_poly_irreducible
assert_axioms PQZcash.Fields.Fp64.card_Fq2
assert_axioms PQZcash.Fields.Fp64.ofCoordinates_mul

assert_axioms PQZcash.Fields.F128.reduction
assert_axioms PQZcash.Fields.F128.card
-- CompPoly's field laws for `F128`, which rest on its certificate that the polynomial is
-- irreducible. Pinned here so that a change of the CompPoly revision cannot weaken them.
assert_axioms BF128Ghash.instFieldConcreteBF128Ghash
assert_axioms BF128Ghash.toQuot_injective
assert_axioms BF128Ghash.toQuot_add
assert_axioms BF128Ghash.toQuot_mul

-- The Pallas base field is CompElliptic's `PallasBaseField`, the integers modulo this prime.
assert_axioms CompElliptic.Fields.Pasta.PALLAS_BASE_is_prime

/-! ## Multilinear extensions (`PQZcash/Polynomial/`) -/

assert_axioms PQZcash.Polynomial.degreeOf_extension_le
assert_axioms PQZcash.Polynomial.eval_extension
assert_axioms PQZcash.Polynomial.eval_vertex
assert_axioms PQZcash.Polynomial.multilinear_vanishing_prob_le
assert_axioms PQZcash.Polynomial.extension_agreement_prob_le

/-! ## Random oracles (`PQZcash/Oracle/`) -/

assert_axioms PQZcash.Oracle.MultiOracleComp.QueryBound.mono
assert_axioms PQZcash.Oracle.MultiOracleComp.QueryBound.bind
assert_axioms PQZcash.Oracle.MultiOracleComp.runTables_of_mem_support
assert_axioms PQZcash.Oracle.MultiOracleComp.exists_tables_of_mem_support
assert_axioms PQZcash.Oracle.MultiOracleComp.hits_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.collision_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_collision
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_hit
assert_axioms PQZcash.Oracle.MultiOracleComp.projCollision_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_projCollision
assert_computable PQZcash.Oracle.ProjCollision.mono
assert_computable PQZcash.Oracle.Collision.mono

/-! ## Hinoki's transcripts and Merkle trees (`PQZcash/Hinoki/`) -/

assert_axioms PQZcash.Hinoki.blake3Input_injective
assert_axioms PQZcash.Hinoki.getElem_bindingWeightBytes
assert_axioms PQZcash.Hinoki.Transcript.Valid.absorb
assert_axioms PQZcash.Hinoki.Transcript.Valid.sample
assert_axioms PQZcash.Hinoki.Transcript.digestQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.sampleQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.digestQuery_ne_sampleQuery
assert_axioms PQZcash.Hinoki.Transcript.workQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.circuitWorkQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.of_checkWork
assert_axioms PQZcash.Hinoki.Transcript.of_checkCircuitWork
assert_axioms PQZcash.Hinoki.Transcript.leadingZeros_prob
assert_axioms PQZcash.Hinoki.Transcript.work_prob_le
assert_axioms PQZcash.Hinoki.Transcript.checkWork_prob_le
assert_axioms PQZcash.Hinoki.Transcript.checkCircuitWork_prob_le
assert_computable PQZcash.Hinoki.Transcript.collisionOfContexts +choice
assert_axioms PQZcash.Hinoki.Transcript.ncard_half_fibre
assert_axioms PQZcash.Hinoki.Transcript.runTables_chainGame
assert_axioms PQZcash.Hinoki.Transcript.chain_prob_le
assert_computable PQZcash.Hinoki.Merkle.collisionOfClimbs +choice
assert_computable PQZcash.Hinoki.Merkle.collisionOfOpenings +choice
assert_axioms PQZcash.Hinoki.Merkle.binding_prob_le

/-! ## Zero knowledge for Hinoki (`PQZcash/Hinoki/ZK/`)

Generic statements, with instances at `F128`, at the random-oracle model of BLAKE2s and at the
Recovery step list. The Recovery prover is modelled by tables with free parameters
(`Recovery.tableModel`), and the opening by the placement S (`CompactS.layout`) with the pruned
public check `Prune.goodCheckPruned`. This is the designed prover. No theorem ties it to the
Rust, which places its pads by a seeded mixer and has no such check.

The generic theorems take the simulator as a parameter, so they do not show that it is an
algorithm. `assert_computable` pins cover pieces of the simulators. The simulators of the
random-oracle endpoints (`simAttempt`, `sqSimView₃`, `workSimView₃`, `fsOpenSimProg`) are pinned
computable relative to their parameters; the simulated game itself is a law. -/

assert_axioms PQZcash.Hinoki.ZK.map_uniform_of_card_fibres
assert_axioms PQZcash.Hinoki.ZK.map_uniform_equiv
assert_axioms PQZcash.Hinoki.ZK.map_uniform_addMonoidHom
assert_axioms PQZcash.Hinoki.ZK.bind_uniform_add_left_hidden
assert_axioms PQZcash.Hinoki.ZK.piLaw_uniform
assert_axioms PQZcash.Hinoki.ZK.EventClose.trans
assert_axioms PQZcash.Hinoki.ZK.StageHVZK.comp
assert_axioms PQZcash.Hinoki.ZK.stage_comp_hvzk_capstone
assert_computable PQZcash.Hinoki.ZK.SimStage.comp
assert_axioms PQZcash.Hinoki.ZK.covers_iff_dual
assert_axioms PQZcash.Hinoki.ZK.pins_pad_disintegration
assert_computable PQZcash.Hinoki.ZK.correct
assert_computable PQZcash.Hinoki.ZK.pinnedWord
assert_computable PQZcash.Hinoki.ZK.simOpening

-- The ideal-opening game and the compact interactive game, generic (`Ideal.lean`,
-- `Interactive.lean`).
assert_axioms PQZcash.Hinoki.ZK.PrefixGame.Simulated.pinsPrefixLaw_eq
assert_axioms PQZcash.Hinoki.ZK.prodLaw_interchange
assert_axioms PQZcash.Hinoki.ZK.CoinStage.law_compTapes
assert_axioms PQZcash.Hinoki.ZK.StageHVZK.compTapes
assert_axioms PQZcash.Hinoki.ZK.eventClose_bind
assert_axioms PQZcash.Hinoki.ZK.two_call_map_error_bound_of_reachable
assert_axioms PQZcash.Hinoki.ZK.interactive_checked_hvzk_error_bound_of_reachable
assert_axioms PQZcash.Hinoki.ZK.interactive_late_checked_hvzk_error_bound
assert_axioms PQZcash.Hinoki.ZK.interactive_late_checked_hvzk_capstone
assert_computable PQZcash.Hinoki.ZK.PrefixGame.simPublic
assert_computable PQZcash.Hinoki.ZK.PrefixGame.ofStage
assert_computable PQZcash.Hinoki.ZK.CoinStage.compTapes
assert_computable PQZcash.Hinoki.ZK.Interactive.realRun
assert_computable PQZcash.Hinoki.ZK.Interactive.realRunChecked
assert_computable PQZcash.Hinoki.ZK.Interactive.simFinish
assert_computable PQZcash.Hinoki.ZK.Interactive.simRun
assert_computable PQZcash.Hinoki.ZK.Interactive.lateCheck

-- Masked products with a sacrificed triple (`Triple.lean`).
assert_axioms PQZcash.Hinoki.ZK.Triple.real_eq_bind_recover
assert_axioms PQZcash.Hinoki.ZK.Triple.triple_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Triple.stage_hvzk
assert_axioms PQZcash.Hinoki.ZK.Triple.triple_stage_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Triple.checks_of_honest
assert_axioms PQZcash.Hinoki.ZK.Triple.sacrificeCheck_eq
assert_computable PQZcash.Hinoki.ZK.Triple.reply
assert_computable PQZcash.Hinoki.ZK.Triple.recover
assert_computable PQZcash.Hinoki.ZK.Triple.simulate
assert_computable PQZcash.Hinoki.ZK.Triple.advance
assert_computable PQZcash.Hinoki.ZK.Triple.simStage

-- Bounded integers masked by XOR (`Xor.lean`).
assert_axioms PQZcash.Hinoki.ZK.Xor.stage_hvzk
assert_axioms PQZcash.Hinoki.ZK.Xor.stage_eq_recover
assert_axioms PQZcash.Hinoki.ZK.Xor.stage_view_eq
assert_axioms PQZcash.Hinoki.ZK.Xor.cast_clear_eq
assert_axioms PQZcash.Hinoki.ZK.Xor.cast_toNat_xor
assert_axioms PQZcash.Hinoki.ZK.Xor.sum_bit_xor
assert_axioms PQZcash.Hinoki.ZK.Xor.cast_toNat_eq_sum
assert_axioms PQZcash.Hinoki.ZK.Xor.bit_xor
assert_axioms PQZcash.Hinoki.ZK.Xor.simStage_law
assert_computable PQZcash.Hinoki.ZK.Xor.simStage
assert_computable PQZcash.Hinoki.ZK.Xor.advance
assert_computable PQZcash.Hinoki.ZK.Xor.maskAll
assert_computable PQZcash.Hinoki.ZK.Xor.encode
assert_computable PQZcash.Hinoki.ZK.Xor.coeff

-- Additively masked messages and sumcheck rounds of any degree (`Mask.lean`).
assert_axioms PQZcash.Hinoki.ZK.Mask.mask_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Mask.stage_hvzk
assert_axioms PQZcash.Hinoki.ZK.Mask.mask_stage_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Mask.gateUpdate_eq_eval
assert_axioms PQZcash.Hinoki.ZK.Mask.gkrUpdate_eq_eval
assert_axioms PQZcash.Hinoki.ZK.Mask.product_checks_charTwo
assert_computable PQZcash.Hinoki.ZK.Mask.simulate
assert_computable PQZcash.Hinoki.ZK.Mask.simStage
assert_computable PQZcash.Hinoki.ZK.Mask.coinStage
assert_computable PQZcash.Hinoki.ZK.Mask.gateReplay
assert_computable PQZcash.Hinoki.ZK.Mask.binaryUpdate
assert_computable PQZcash.Hinoki.ZK.Mask.maskWeights
assert_computable PQZcash.Hinoki.ZK.Mask.gkrUpdate +choice

-- Trace packing: trace-zero words masked by `s ↦ s² + s` (`Trace.lean`).
assert_axioms PQZcash.Hinoki.ZK.Trace.hilbert_eq_zero_iff
assert_axioms PQZcash.Hinoki.ZK.Trace.tr_hilbert
assert_axioms PQZcash.Hinoki.ZK.Trace.exists_hilbert_eq
assert_axioms PQZcash.Hinoki.ZK.Trace.bind_uniform_converse_add
assert_axioms PQZcash.Hinoki.ZK.Trace.trace_view_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Trace.stage_hvzk
assert_axioms PQZcash.Hinoki.ZK.Trace.simLaw_publicCoin
assert_axioms PQZcash.Hinoki.ZK.Trace.packedTarget_honest
assert_axioms PQZcash.Hinoki.ZK.Trace.Opened.packedTarget_eq
assert_axioms PQZcash.Hinoki.ZK.Trace.sum_mul_witnessPart
assert_axioms PQZcash.Hinoki.ZK.Trace.reduce_packed_capstone
assert_computable PQZcash.Hinoki.ZK.Trace.hilbert
assert_computable PQZcash.Hinoki.ZK.Trace.announce
assert_computable PQZcash.Hinoki.ZK.Trace.close
assert_computable PQZcash.Hinoki.ZK.Trace.settle
assert_computable PQZcash.Hinoki.ZK.Trace.simulate
assert_computable PQZcash.Hinoki.ZK.Trace.advance
assert_computable PQZcash.Hinoki.ZK.Trace.simStage
assert_computable PQZcash.Hinoki.ZK.Trace.padWeights
assert_computable PQZcash.Hinoki.ZK.Trace.tr +choice
assert_computable PQZcash.Hinoki.ZK.Trace.respond +choice
assert_computable PQZcash.Hinoki.ZK.Trace.packedTarget +choice
assert_computable PQZcash.Hinoki.ZK.Trace.reduceTarget +choice
assert_computable PQZcash.Hinoki.ZK.Trace.reduceWeights +choice

-- Chaining stages of different kinds into one run (`Compose.lean`).
assert_axioms PQZcash.Hinoki.ZK.StageHVZK.mapAbort
assert_axioms PQZcash.Hinoki.ZK.StageHVZK.of_done
assert_axioms PQZcash.Hinoki.ZK.CoinStage.law_mapAbort
assert_axioms PQZcash.Hinoki.ZK.Mask.coinStage_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Triple.coinStage_law
assert_axioms PQZcash.Hinoki.ZK.Triple.coinStage_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Xor.coinStage_law
assert_axioms PQZcash.Hinoki.ZK.Xor.coinStage_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Trace.coinStage_law
assert_axioms PQZcash.Hinoki.ZK.Trace.coinStage_hvzk_capstone
assert_computable PQZcash.Hinoki.ZK.SimStage.mapAbort
assert_computable PQZcash.Hinoki.ZK.CoinStage.mapAbort
assert_computable PQZcash.Hinoki.ZK.Triple.coinStage
assert_computable PQZcash.Hinoki.ZK.Xor.coinStage
assert_computable PQZcash.Hinoki.ZK.Trace.coinStage +choice

-- The oracles of the BLAKE2s suite that the Rust calls at `8fd5d966`, its transcript and the
-- hashes of its Merkle trees (`Blake2s.lean`, `Blake2sTranscript.lean`, `Blake2sMerkle.lean`).
-- Every answer is 32 bytes. `blake2sCall_injective`: different queries are different calls of
-- BLAKE2s. A sample is the squeeze of the Rust, three kinds of calls: the digest of the
-- transcript, the root of the stream on the digest, and the blocks of the stream on the root
-- (`Transcript.squeeze`). A block of the stream of the salts is a random function of the seed
-- and the index: the root of that stream is not modelled. The files `Blake3.lean`,
-- `Transcript.lean` and `Merkle.lean` of `PQZcash/Hinoki/`, pinned above, model an older revision
-- of the Rust, and nothing in this section uses them.
assert_axioms PQZcash.Hinoki.ZK.labelBytes_injective
assert_axioms PQZcash.Hinoki.ZK.domainMessage_inj
assert_axioms PQZcash.Hinoki.ZK.Context.label_injective
assert_axioms PQZcash.Hinoki.ZK.Context.length_label_lt
assert_axioms PQZcash.Hinoki.ZK.blake2sCall_injective
assert_computable PQZcash.Hinoki.ZK.blake2sCall
assert_computable PQZcash.Hinoki.ZK.Context.label
assert_computable PQZcash.Hinoki.ZK.Context.isChain
assert_computable PQZcash.Hinoki.ZK.transcriptCall
assert_axioms PQZcash.Hinoki.ZK.transcriptCall_inj
assert_axioms PQZcash.Hinoki.ZK.transcriptCall_personal
assert_axioms PQZcash.Hinoki.ZK.transcriptCall_ne_keyedBlock
assert_computable PQZcash.Hinoki.ZK.Transcript.streamRootQuery
assert_computable PQZcash.Hinoki.ZK.Transcript.streamBlockQuery
assert_computable PQZcash.Hinoki.ZK.Transcript.streamBlocks
assert_computable PQZcash.Hinoki.ZK.Transcript.squeeze
assert_axioms PQZcash.Hinoki.ZK.Transcript.queries_squeeze
assert_axioms PQZcash.Hinoki.ZK.Transcript.runTables_squeeze
assert_axioms PQZcash.Hinoki.ZK.Transcript.length_squeeze
assert_axioms PQZcash.Hinoki.ZK.Transcript.runTables_sample
assert_axioms PQZcash.Hinoki.ZK.Transcript.length_sample
assert_axioms PQZcash.Hinoki.ZK.Transcript.streamRootQuery_inj
assert_axioms PQZcash.Hinoki.ZK.Transcript.streamBlockQuery_inj
assert_computable PQZcash.Hinoki.ZK.hashInContext
assert_computable PQZcash.Hinoki.ZK.rowSaltsBlock
assert_axioms PQZcash.Hinoki.ZK.Transcript.Valid.absorb
assert_axioms PQZcash.Hinoki.ZK.Transcript.Valid.sample
assert_axioms PQZcash.Hinoki.ZK.Transcript.digestQuery_inj
assert_axioms PQZcash.Hinoki.ZK.Transcript.sampleQuery_inj
assert_axioms PQZcash.Hinoki.ZK.Transcript.digestQuery_ne_sampleQuery
assert_axioms PQZcash.Hinoki.ZK.Transcript.workQuery_inj
assert_axioms PQZcash.Hinoki.ZK.Transcript.circuitWorkQuery_inj
assert_axioms PQZcash.Hinoki.ZK.Transcript.of_checkWork
assert_axioms PQZcash.Hinoki.ZK.Transcript.of_checkCircuitWork
assert_axioms PQZcash.Hinoki.ZK.Transcript.leadingZeros_prob
assert_computable PQZcash.Hinoki.ZK.Transcript.sample
assert_computable PQZcash.Hinoki.ZK.Transcript.checkWork
assert_computable PQZcash.Hinoki.ZK.Transcript.checkCircuitWork
assert_axioms PQZcash.Hinoki.ZK.Merkle.Parent.bytes_inj
assert_axioms PQZcash.Hinoki.ZK.Merkle.OpenedRow.bytes_inj
assert_computable PQZcash.Hinoki.ZK.Merkle.Opening.verify +choice

-- A random oracle that the challenger can program, and the hiding of salted leaves
-- (`Program.lean`, `ROM.lean`, `Trees.lean`). Generic: not yet composed with Hinoki's prover.
assert_axioms PQZcash.Oracle.ProgComp.run_lift
assert_axioms PQZcash.Oracle.MultiOracleComp.runRandom_askAll
assert_axioms PQZcash.Oracle.MultiOracleComp.askAll_queryBound
assert_axioms PQZcash.Oracle.twoPhase_eq
assert_axioms PQZcash.Oracle.expect_runRandom_le_of_hidden
assert_axioms PQZcash.Oracle.expect_runRandom_ge_of_hidden
assert_axioms PQZcash.Oracle.ProgComp.expect_run_le_programQueries
assert_axioms PQZcash.Oracle.ProgComp.expect_programQueries_le_run
assert_axioms PQZcash.Oracle.programQueries_error_bound
assert_axioms PQZcash.Oracle.prior_hit_prob_le
assert_axioms PQZcash.Hinoki.ZK.coord_prob_le
assert_axioms PQZcash.Hinoki.ZK.delayedTail_bad_prob_le
assert_axioms PQZcash.Hinoki.ZK.merkleLevels_queryBound
assert_computable PQZcash.Oracle.ProgComp.bind +choice
assert_computable PQZcash.Oracle.ProgComp.lift +choice
assert_computable PQZcash.Oracle.ProgComp.programAll +choice
assert_computable PQZcash.Oracle.ProgComp.programQueries +choice
assert_computable PQZcash.Oracle.twoPhaseComp +choice
assert_computable PQZcash.Hinoki.ZK.honestCommit +choice
assert_computable PQZcash.Hinoki.ZK.delayedCommit +choice
assert_computable PQZcash.Hinoki.ZK.openedEntries +choice
assert_computable PQZcash.Hinoki.ZK.delayedOpen +choice
assert_computable PQZcash.Hinoki.ZK.saltedLeafBytes +choice
assert_computable PQZcash.Oracle.ProgComp.installAll
assert_computable PQZcash.Oracle.entriesAt
assert_computable PQZcash.Oracle.MultiOracleComp.askAll
assert_computable PQZcash.Hinoki.ZK.merkleLevels

-- A capped number of attempts in the interactive game (`Retry.lean`). Each attempt has fresh coins.
-- Nothing here covers a random oracle whose cache outlives an attempt. For that, see the
-- `FiatShamirTry` and `FiatShamirForget` sections below.
assert_axioms PQZcash.Hinoki.ZK.Retry.eventClose_bind_kernel
assert_axioms PQZcash.Hinoki.ZK.Retry.eventClose_piLaw
assert_computable PQZcash.Hinoki.ZK.Retry.run
assert_computable PQZcash.Hinoki.ZK.Retry.runOn

-- The Recovery schedule as one prefix game (`Schedule.lean`, `Prefix.lean`). The simulation of a
-- prefix is conditional on `Honest`, which no model of the real prover discharges.
assert_axioms PQZcash.Hinoki.ZK.Schedule.Kind.real_done
assert_axioms PQZcash.Hinoki.ZK.Schedule.Kind.real_hvzk
assert_axioms PQZcash.Hinoki.ZK.Schedule.step_done
assert_axioms PQZcash.Hinoki.ZK.Schedule.run_done
assert_axioms PQZcash.Hinoki.ZK.Schedule.step_hvzk
assert_axioms PQZcash.Hinoki.ZK.Schedule.run_hvzk
assert_axioms PQZcash.Hinoki.ZK.Schedule.simulated
assert_axioms PQZcash.Hinoki.ZK.Recovery.Obligations.honest
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.real +choice
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.sim
assert_computable PQZcash.Hinoki.ZK.Schedule.simStep
assert_computable PQZcash.Hinoki.ZK.Schedule.simulate
assert_computable PQZcash.Hinoki.ZK.Schedule.step +choice
assert_computable PQZcash.Hinoki.ZK.Schedule.run +choice
assert_computable PQZcash.Hinoki.ZK.Schedule.game +choice
assert_computable PQZcash.Hinoki.ZK.Schedule.padsOf
assert_computable PQZcash.Hinoki.ZK.Recovery.kind
assert_computable PQZcash.Hinoki.ZK.Recovery.schedule
assert_axioms PQZcash.Hinoki.ZK.Schedule.map_expose
assert_axioms PQZcash.Hinoki.ZK.Schedule.prefix_eq
assert_axioms PQZcash.Hinoki.ZK.Schedule.claim_eq
assert_computable PQZcash.Hinoki.ZK.Recovery.sorts +choice

-- The cost of pads that are reduced bytes and not exactly uniform (`Sampling.lean`). The output
-- of the keyed stream is taken as uniform bytes.
assert_axioms PQZcash.Hinoki.ZK.Sampling.reduceLaw_error_bound
assert_axioms PQZcash.Hinoki.ZK.Sampling.castLaw_error_bound
assert_axioms PQZcash.Hinoki.ZK.Sampling.pallasPadLaw_error_bound
assert_axioms PQZcash.Hinoki.ZK.Sampling.map_uniform_error_bound_of_fibres
assert_axioms PQZcash.Hinoki.ZK.Sampling.recovery_sampling_prob_le
assert_axioms PQZcash.Hinoki.ZK.Sampling.sampledPadLaw_error_bound
assert_axioms PQZcash.Hinoki.ZK.Sampling.sampledProverLaw_error_bound
assert_computable PQZcash.Hinoki.ZK.Sampling.pallasPadCount

-- A public replay for the Recovery step list and the final claim (`Checks.lean`, `Replay.lean`,
-- `Claim.lean`, `TraceBasis.lean`). `LocalFacts` has no instance for the real prover.
assert_axioms PQZcash.Hinoki.ZK.Recovery.replay_claim_capstone
assert_axioms PQZcash.Hinoki.ZK.Recovery.replay_trace_zero
assert_axioms PQZcash.Hinoki.ZK.Recovery.LocalFacts.obligations
assert_axioms PQZcash.Hinoki.ZK.Recovery.reach_labels
assert_axioms PQZcash.Hinoki.ZK.Recovery.reach_prev
assert_axioms PQZcash.Hinoki.ZK.Checks.eval_productChecks
assert_axioms PQZcash.Hinoki.ZK.Checks.runOpening_masked
assert_axioms PQZcash.Hinoki.ZK.Checks.tr_clearWord
assert_axioms PQZcash.Hinoki.ZK.Checks.tr_clearWord_eq_zero
assert_axioms PQZcash.Hinoki.ZK.Checks.Affine.eval_eq_dense
assert_axioms PQZcash.Hinoki.ZK.Checks.eval_finishAffine
assert_axioms PQZcash.Hinoki.ZK.Checks.exists_dualBasis
assert_axioms PQZcash.Hinoki.ZK.Checks.tr_eq_algebraMap_trace
assert_axioms PQZcash.Hinoki.ZK.Checks.below_productChecks
assert_axioms PQZcash.Hinoki.ZK.Checks.below_finishAffine
assert_computable PQZcash.Hinoki.ZK.Recovery.maskWordsOf +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.replay +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.vfold +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.incoming +choice

-- The novel polynomial basis of the code and the independence of its evaluation functionals
-- (`Novel.lean`). The coverage argument for the compact mask (`CoversS.lean`, `GoodS.lean`,
-- `PruneGood.lean`) is on abstract tensor points and does not yet use this basis.
assert_axioms PQZcash.Hinoki.ZK.Novel.S_eq_prod
assert_axioms PQZcash.Hinoki.ZK.Novel.normalizer_ne_zero
assert_axioms PQZcash.Hinoki.ZK.Novel.natDegree_Xpoly
assert_axioms PQZcash.Hinoki.ZK.Novel.eval_Xpoly_of_mem
assert_axioms PQZcash.Hinoki.ZK.Novel.eval_Xpoly_two_pow_mul
assert_axioms PQZcash.Hinoki.ZK.Novel.linearIndependent_beta128

-- Fiat–Shamir in the programmable random-oracle model, for one commitment and `n` rounds
-- (`RootGuess.lean`, `FiatShamir.lean`, `FiatShamirRetry.lean`): the failure of the simulator at a
-- programming step, for one attempt and for a loop on one cache. Generic: there is no instance for
-- Hinoki.
assert_axioms PQZcash.Hinoki.ZK.leafInputs_bad_prob_le
assert_axioms PQZcash.Hinoki.ZK.merkleRoot_guess_le
assert_axioms PQZcash.Hinoki.ZK.rootGuess_le
assert_axioms PQZcash.Hinoki.ZK.sampleQuery_root_injective
assert_axioms PQZcash.Hinoki.ZK.merkleLevels_root_guess_le
assert_axioms PQZcash.Hinoki.ZK.inputGuess_of_root
assert_axioms PQZcash.Hinoki.ZK.inputGuess_of_answer
assert_axioms PQZcash.Hinoki.ZK.fsSim_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.openLaw_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.retryLoop_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.uniform_coord_prob_le
assert_computable PQZcash.Hinoki.ZK.treeRoot
assert_computable PQZcash.Hinoki.ZK.fsSim +choice
assert_computable PQZcash.Hinoki.ZK.retryLoop +choice

-- Folding, one peeling step, and the abstract peeling theorem that concludes `Covers` (`Fold.lean`,
-- `Peel.lean`). The placement of pads is in `LayoutS.lean`.
assert_axioms PQZcash.Hinoki.ZK.Fold.sum_eqTable
assert_axioms PQZcash.Hinoki.ZK.Peel.peel_step
assert_axioms PQZcash.Hinoki.ZK.Peel.peel_fold
assert_axioms PQZcash.Hinoki.ZK.Peel.peeling
assert_axioms PQZcash.Hinoki.ZK.Peel.covers_of_peeling_capstone

-- Hiding of the leaves of one tree across the attempts of a loop on one oracle cache, the attempt
-- of the simulator with a public test after the rounds, and the format at the random-oracle model
-- of BLAKE2s (`LeavesRetry.lean`, `FiatShamirTry.lean`, `Blake2sFormat.lean`). One tree, no proof
-- of work, no instance for Hinoki's prover.
assert_axioms PQZcash.Hinoki.ZK.delayedLeaves_cache_error_bound
assert_axioms PQZcash.Hinoki.ZK.delayedCont_bad_prob_le
assert_axioms PQZcash.Hinoki.ZK.honestLoop_queryBound
assert_axioms PQZcash.Hinoki.ZK.honestLoop_cache_error_bound
assert_axioms PQZcash.Hinoki.ZK.delayedLoop_eq_retryLoop
assert_axioms PQZcash.Hinoki.ZK.honestLoop_twoPhase_error_bound
assert_axioms PQZcash.Hinoki.ZK.retryLoop_exhaust_prob_le
assert_axioms PQZcash.Hinoki.ZK.fsTrySim_fail_le
assert_axioms PQZcash.Hinoki.ZK.blake2sNext_root_injective
assert_axioms PQZcash.Hinoki.ZK.blake2sNext_block_injective
assert_axioms PQZcash.Hinoki.ZK.viewInputs_msgsFrom
assert_computable PQZcash.Hinoki.ZK.honestLoop +choice
assert_computable PQZcash.Hinoki.ZK.delayedLoop +choice
assert_computable PQZcash.Hinoki.ZK.delayedTry +choice
assert_computable PQZcash.Hinoki.ZK.fsTrySim +choice
assert_computable PQZcash.Hinoki.ZK.blake2sFormat +choice
assert_computable PQZcash.Hinoki.ZK.blake2sProver +choice
assert_computable PQZcash.Hinoki.ZK.blake2sNext
assert_computable PQZcash.Hinoki.ZK.viewInputs

-- The rows of the compact opening and the structured placement S (`Level.lean`, `Disclosures.lean`,
-- `LayoutS.lean`, `CoversS.lean`, `RecoveryS.lean`). `Level0Forced`, the step of the coverage
-- argument at level 0, is a definition here; `GoodS.lean` derives it from public predicates, and
-- `Prune.coversSPruned` (`PruneGood.lean`) is the coverage statement. The evaluation vectors are
-- abstract tensor points, not yet the novel basis of `Novel.lean`.
assert_axioms PQZcash.Hinoki.ZK.Level.length_foldRows
assert_axioms PQZcash.Hinoki.ZK.Level.round_peel
assert_axioms PQZcash.Hinoki.ZK.Level.level_peel
assert_axioms PQZcash.Hinoki.ZK.Disclosures.length_laterRows
assert_axioms PQZcash.Hinoki.ZK.Disclosures.eqTable_omitted_ne_zero
assert_axioms PQZcash.Hinoki.ZK.LayoutS.DataLayout.extend_comp_E
assert_axioms PQZcash.Hinoki.ZK.LayoutS.DataLayout.extend_comp_P
assert_axioms PQZcash.Hinoki.ZK.LayoutS.DataLayout.extend_apply_of_mem_cubeWords
assert_axioms PQZcash.Hinoki.ZK.LayoutS.cubeWords_le_range_P
assert_axioms PQZcash.Hinoki.ZK.LayoutS.exists_pads_foldN
assert_axioms PQZcash.Hinoki.ZK.LayoutS.cube_lowFinal_le_map_range_P
assert_axioms PQZcash.Hinoki.ZK.LayoutS.map_fold_range_P
assert_axioms PQZcash.Hinoki.ZK.LayoutS.final_step

-- The trace-zero obligation from one hypothesis per kind of step (`OpeningSum.lean`,
-- `ClaimChain.lean`, `ClaimLocal.lean`). The clear values of a product layer and of the gates enter
-- as one product equation per layer and two projection hypotheses. No model of Hinoki's prover is
-- shown to satisfy `StepFacts`.
assert_axioms PQZcash.Hinoki.ZK.Checks.binaryUpdate_cubeSum
assert_axioms PQZcash.Hinoki.ZK.Checks.foldAll_zero
assert_axioms PQZcash.Hinoki.ZK.Checks.eqAt_append_add
assert_axioms PQZcash.Hinoki.ZK.Checks.eqTable_getD
assert_axioms PQZcash.Hinoki.ZK.Recovery.sched_schedule
assert_axioms PQZcash.Hinoki.ZK.Recovery.inv_step
assert_axioms PQZcash.Hinoki.ZK.Recovery.clearFold_concat
assert_axioms PQZcash.Hinoki.ZK.Recovery.sums_step
assert_axioms PQZcash.Hinoki.ZK.Recovery.reach_inv
assert_axioms PQZcash.Hinoki.ZK.Recovery.reach_sums
assert_axioms PQZcash.Hinoki.ZK.Recovery.bitTable_sum
assert_axioms PQZcash.Hinoki.ZK.Recovery.incoming_target_eq_clear
assert_axioms PQZcash.Hinoki.ZK.Recovery.incoming_holds_of_steps
assert_axioms PQZcash.Hinoki.ZK.Recovery.StepFacts.localFacts
assert_computable PQZcash.Hinoki.ZK.Recovery.clearFold +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.wfold +choice
assert_computable PQZcash.Hinoki.ZK.Checks.foldAll

-- Retries where only the passing attempt is simulated (`HiddenRun.lean`, `FiatShamirForget.lean`,
-- `FiatShamirHalt.lean`, `Blake2sForget.lean`). The interactive input is agreement on passing
-- views and on the probability of failure. A failed attempt may stop after any round. One tree,
-- no proof of work, a test that does not read the root, the salts or the cache, one published
-- proof, no instance for Hinoki's prover.
assert_axioms PQZcash.Oracle.MultiOracleComp.fresh_of_mem_support
assert_axioms PQZcash.Oracle.expect_run_le_of_hidden
assert_axioms PQZcash.Oracle.expect_run_ge_of_hidden
assert_axioms PQZcash.Oracle.log_hit_prob_le
assert_axioms PQZcash.Hinoki.ZK.discard_entries
assert_axioms PQZcash.Hinoki.ZK.discard_hit_expect_le
assert_axioms PQZcash.Hinoki.ZK.expect_stopEnd_le
assert_axioms PQZcash.Hinoki.ZK.expect_forgetEnd_le
assert_axioms PQZcash.Hinoki.ZK.stopEnd_forgetEnd_eventClose
assert_axioms PQZcash.Hinoki.ZK.stop_forget_twoPhase_eventClose
assert_axioms PQZcash.Hinoki.ZK.forget_mixture_eventClose
assert_axioms PQZcash.Hinoki.ZK.forgetLoop_fail_le
assert_axioms PQZcash.Hinoki.ZK.fsForget_views_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.discardGuess_of_root
assert_axioms PQZcash.Hinoki.ZK.run_programQueries_fsRoundsHalt
assert_axioms PQZcash.Hinoki.ZK.run_fsHaltHybrid
assert_axioms PQZcash.Hinoki.ZK.fsStopSim_fail_le
assert_axioms PQZcash.Hinoki.ZK.fsHaltHybrid_retry_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.haltGame_views_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.fsHaltRealGame_views_error_bound
assert_axioms PQZcash.Hinoki.ZK.fiatShamir_halt_forget_error_bound
assert_axioms PQZcash.Hinoki.ZK.merkleNode_guess_le
assert_axioms PQZcash.Hinoki.ZK.pairs_hit_prob_le
assert_axioms PQZcash.Hinoki.ZK.nodeGuess_le
assert_axioms PQZcash.Hinoki.ZK.merkleLevels_treeGuess
assert_axioms PQZcash.Hinoki.ZK.blake2s_discardGuess
assert_axioms PQZcash.Hinoki.ZK.blake2sForgetBound_ge
assert_axioms PQZcash.Hinoki.ZK.blake2s_fiatShamir_halt_forget_error_bound
assert_computable PQZcash.Hinoki.ZK.fsForgetSim +choice
assert_computable PQZcash.Hinoki.ZK.fsJunk +choice
assert_computable PQZcash.Hinoki.ZK.fsStopSim +choice
assert_computable PQZcash.Hinoki.ZK.fsPass +choice
assert_computable PQZcash.Hinoki.ZK.fsChooseHalt +choice
assert_computable PQZcash.Hinoki.ZK.fsHaltHybrid +choice
assert_computable PQZcash.Hinoki.ZK.haltTail +choice
assert_computable PQZcash.Hinoki.ZK.forgetView
assert_computable PQZcash.Hinoki.ZK.haltLen
assert_computable PQZcash.Hinoki.ZK.fsRoundsHalt

-- The compact game for placement S (`CompactS.lean`, `NovelRows.lean`). Conditional on a simulated
-- prefix and on the late check implying coverage. The model draws every opening coin before any
-- later row. Hinoki's prover sends rows between coins, so a failed attempt of the real prover is
-- covered only by the success-only statement. The check is not shown to hold at any real geometry.
assert_axioms PQZcash.Hinoki.ZK.CompactS.placementS_late_checked_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.CompactS.placementS_staged_successOnly_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Interactive.staged_successOnly_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.PrefixGame.Simulated.withCoins
assert_axioms PQZcash.Hinoki.ZK.PrefixGame.simReachable_withCoins
assert_axioms PQZcash.Hinoki.ZK.pivotSolve_sound
assert_axioms PQZcash.Hinoki.ZK.pivotSolve_eq_none_iff
assert_axioms PQZcash.Hinoki.ZK.Disclosures.length_laterRowsC
assert_axioms PQZcash.Hinoki.ZK.Disclosures.mem_laterRows_of_mem_laterRowsC
assert_axioms PQZcash.Hinoki.ZK.Disclosures.LmapC_eq_zero_of_Lmap
assert_axioms PQZcash.Hinoki.ZK.CompactS.layout_sound
assert_axioms PQZcash.Hinoki.ZK.CompactS.layout_covers
assert_axioms PQZcash.Hinoki.ZK.Interactive.coarsen_realRunChecked
assert_axioms PQZcash.Hinoki.ZK.NovelRows.tens_apply
assert_axioms PQZcash.Hinoki.ZK.NovelRows.laneWeight_pow
assert_axioms PQZcash.Hinoki.ZK.NovelRows.Xpoly_add_two_pow_mul
assert_computable PQZcash.Hinoki.ZK.PrefixGame.withCoins
assert_computable PQZcash.Hinoki.ZK.CompactS.Frame.J
assert_computable PQZcash.Hinoki.ZK.Interactive.stagedCheck
assert_computable PQZcash.Hinoki.ZK.Interactive.coarsen
assert_computable PQZcash.Hinoki.ZK.pivotSolve +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.laterRowsC +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.LmapC +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.layout +choice

-- The level-0 step of placement S from public predicates (`Level0.lean`, `GoodS.lean`):
-- `Level0Forced` follows from `H0'` to `H3`, conditions on the public coins. With `Level.Good` for
-- the pruned singles of level 1 they make up the public predicate `Prune.GoodSPruned`. `H0` is
-- the note's H0 in full: no fold challenge and no batching scalar of the opening is zero. It
-- implies `H0'`, and the coverage argument uses `H0'` only. Nothing here bounds how often they
-- hold.
assert_axioms PQZcash.Hinoki.ZK.Level0.chain
assert_axioms PQZcash.Hinoki.ZK.Level0.forced
assert_axioms PQZcash.Hinoki.ZK.Level0.out_le
assert_axioms PQZcash.Hinoki.ZK.Level0.rigid_of_linkDet
assert_axioms PQZcash.Hinoki.ZK.Level0.link_mul_wt_sub
assert_axioms PQZcash.Hinoki.ZK.LayoutS.level0Forced_of_h
assert_axioms PQZcash.Hinoki.ZK.LayoutS.level0Forced_extend
assert_axioms PQZcash.Hinoki.ZK.LayoutS.H0
assert_axioms PQZcash.Hinoki.ZK.LayoutS.H0.h0'

-- A table model of the clear prover for the product-tree layers and the gates (`ProductTree.lean`,
-- `GateTable.lean`, `ClaimTables.lean`, `TablesMini.lean`). The four clear-value fields of
-- `StepFacts` are theorems for this model. `TableFacts` still assumes that the root and the gates
-- hold, some public and layout facts, and rows 1 to 17. The model is not shown to be what the
-- Rust computes. The miniature has two layers, a gate round and an opening round.
assert_axioms PQZcash.Hinoki.ZK.Checks.mle_cons
assert_axioms PQZcash.Hinoki.ZK.Checks.mle_concat
assert_axioms PQZcash.Hinoki.ZK.Checks.bindAbove_set
assert_axioms PQZcash.Hinoki.ZK.Checks.layerSum_length
assert_axioms PQZcash.Hinoki.ZK.Checks.layerSum_zero
assert_axioms PQZcash.Hinoki.ZK.Checks.gkrUpdate_layerSum
assert_axioms PQZcash.Hinoki.ZK.Checks.level_succ
assert_axioms PQZcash.Hinoki.ZK.Checks.join_level
assert_axioms PQZcash.Hinoki.ZK.Checks.mle_leaves
assert_axioms PQZcash.Hinoki.ZK.Checks.eval_combine
assert_axioms PQZcash.Hinoki.ZK.Checks.Circuit.cubeSum_tables
assert_axioms PQZcash.Hinoki.ZK.Checks.Circuit.projection
assert_axioms PQZcash.Hinoki.ZK.Recovery.linked_schedule
assert_axioms PQZcash.Hinoki.ZK.Recovery.tfold_concat
assert_axioms PQZcash.Hinoki.ZK.Recovery.vfold_point
assert_axioms PQZcash.Hinoki.ZK.Recovery.after_step
assert_axioms PQZcash.Hinoki.ZK.Recovery.reach_after
assert_axioms PQZcash.Hinoki.ZK.Recovery.reach_before
assert_axioms PQZcash.Hinoki.ZK.Recovery.rootHolds_of_rootTable
assert_axioms PQZcash.Hinoki.ZK.Recovery.Source.agrees_compiled
assert_axioms PQZcash.Hinoki.ZK.Recovery.weightAtFolds_compiled
assert_axioms PQZcash.Hinoki.ZK.Recovery.tables_gkrProducts
assert_axioms PQZcash.Hinoki.ZK.Recovery.tables_gateProduct
assert_axioms PQZcash.Hinoki.ZK.Recovery.tables_leafProjection
assert_axioms PQZcash.Hinoki.ZK.Recovery.tables_gateProjection
assert_axioms PQZcash.Hinoki.ZK.Recovery.tables_openingRounds
assert_axioms PQZcash.Hinoki.ZK.Recovery.TableFacts.stepFacts
assert_axioms PQZcash.Hinoki.ZK.Recovery.TablesMini.rootTable
assert_axioms PQZcash.Hinoki.ZK.Recovery.TablesMini.gatesHold
assert_axioms PQZcash.Hinoki.ZK.Recovery.TablesMini.tableFacts
assert_axioms PQZcash.Hinoki.ZK.Recovery.TablesMini.sat_exists
assert_computable PQZcash.Hinoki.ZK.Checks.mle +choice
assert_computable PQZcash.Hinoki.ZK.Checks.layerRound +choice
assert_computable PQZcash.Hinoki.ZK.Checks.leafForm +choice
assert_computable PQZcash.Hinoki.ZK.Checks.Circuit.form +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.tfold +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.tableModel +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.Source.tables +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.Source.compiled +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.TablesMini.source +choice
assert_computable PQZcash.Hinoki.ZK.Checks.level

-- The round-by-round honest-verifier game and its bridge to the random-oracle layer (`Rounds.lean`,
-- `FiatShamirBridge.lean`, `Blake2sBridge.lean`, `RoundsToy.lean`, `CompactSBridge.lean`). The
-- round-by-round law is the coins-first law cut at the first halt. Of a failed attempt only the
-- fact of failure is simulated. One tree, no proof of work.
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.play_eq_map_replay
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.replay_eq_truncate
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.interleaved_eq_coinsFirst
assert_axioms PQZcash.Hinoki.ZK.Rounds.cut_eq_none_iff
assert_axioms PQZcash.Hinoki.ZK.Rounds.passed_truncate
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.interleaved_passed
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.interleaved_forget_eq
assert_axioms PQZcash.Hinoki.ZK.Rounds.interleaved_successOnly_hvzk_capstone
assert_computable PQZcash.Hinoki.ZK.Rounds.Prover.rounds
assert_computable PQZcash.Hinoki.ZK.Rounds.Prover.view
assert_computable PQZcash.Hinoki.ZK.Rounds.Prover.replay
assert_computable PQZcash.Hinoki.ZK.Rounds.cut
assert_computable PQZcash.Hinoki.ZK.Rounds.truncate
assert_computable PQZcash.Hinoki.ZK.Rounds.pass
assert_computable PQZcash.Hinoki.ZK.Rounds.passed
assert_computable PQZcash.Hinoki.ZK.Rounds.classify
assert_axioms PQZcash.Hinoki.ZK.roundInputs_rounds
assert_axioms PQZcash.Hinoki.ZK.interactiveView_fsProver
assert_axioms PQZcash.Hinoki.ZK.interactiveView_forget_eq_interleaved
assert_axioms PQZcash.Hinoki.ZK.hint_of_interleaved
assert_computable PQZcash.Hinoki.ZK.roundInputs
assert_computable PQZcash.Hinoki.ZK.RoundProver.fsProver +choice
assert_computable PQZcash.Hinoki.ZK.RoundProver.fsHalt +choice
assert_axioms PQZcash.Hinoki.ZK.viewInputs_roundHist
assert_axioms PQZcash.Hinoki.ZK.blake2sRoundProver_fsProver
assert_axioms PQZcash.Hinoki.ZK.blake2s_rounds_fiatShamir_halt_forget_error_bound
assert_computable PQZcash.Hinoki.ZK.roundHist
assert_computable PQZcash.Hinoki.ZK.blake2sInput
assert_computable PQZcash.Hinoki.ZK.blake2sReading +choice
assert_computable PQZcash.Hinoki.ZK.blake2sRounds +choice
assert_computable PQZcash.Hinoki.ZK.blake2sRoundProver +choice
assert_axioms PQZcash.Hinoki.ZK.RoundsToy.toy_hgood
assert_axioms PQZcash.Hinoki.ZK.RoundsToy.toy_halted_shows_witness
assert_axioms PQZcash.Hinoki.ZK.RoundsToy.toy_interleaved_ne
assert_axioms PQZcash.Hinoki.ZK.RoundsToy.toy_no_whole_view_simulator
assert_axioms PQZcash.Hinoki.ZK.RoundsToy.coinsFirst_pass_eq
assert_axioms PQZcash.Hinoki.ZK.RoundsToy.toy_interleaved_successOnly_eq
assert_axioms PQZcash.Hinoki.ZK.RoundsToy.toy_interleaved_successOnly_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.RoundsToy.toy_fiatShamir_halt_forget_error_bound
assert_axioms PQZcash.Hinoki.ZK.RoundsToy.toy_zeroByte_interleaved_ne
assert_computable PQZcash.Hinoki.ZK.RoundsToy.msg
assert_computable PQZcash.Hinoki.ZK.RoundsToy.rows
assert_computable PQZcash.Hinoki.ZK.RoundsToy.prover +choice
assert_computable PQZcash.Hinoki.ZK.RoundsToy.halt
assert_computable PQZcash.Hinoki.ZK.RoundsToy.good +choice
assert_computable PQZcash.Hinoki.ZK.RoundsToy.simProver +choice
assert_computable PQZcash.Hinoki.ZK.RoundsToy.zeroByte
assert_axioms PQZcash.Hinoki.ZK.Rounds.law_one_successOnly
assert_computable PQZcash.Hinoki.ZK.Rounds.kept
assert_computable PQZcash.Hinoki.ZK.Rounds.ofOption
assert_computable PQZcash.Hinoki.ZK.RoundsToy.haltAt
assert_computable PQZcash.Hinoki.ZK.RoundsToy.goodAt
assert_computable PQZcash.Hinoki.ZK.RoundsToy.goodR +choice
assert_computable PQZcash.Hinoki.ZK.RoundsToy.opened
assert_computable PQZcash.Hinoki.ZK.RoundsToy.simMsg
assert_computable PQZcash.Hinoki.ZK.RoundsToy.shift
assert_axioms PQZcash.Hinoki.ZK.Interactive.staged_attempt_successOnly_eq
assert_computable PQZcash.Hinoki.ZK.Interactive.keptView

-- The proof-of-work test over BLAKE2s (`Blake2sWork.lean`): a uniform hash passes it with
-- probability `2 ^ -bits`.
assert_axioms PQZcash.Hinoki.ZK.blake2s_workAccept

-- Coins built from the transcript's field elements in the novel basis, and the computable tests of
-- the public check (`RankCheck.lean`, `NovelCoins.lean`, `GoodCheck.lean`,
-- `GoodCheckCompact.lean`). Each test is proved sound here. `CompactS.checkOf`, the check of the
-- game, is the pruned check `Prune.goodCheckPruned` (`PruneCheck.lean`), which implies
-- `Prune.GoodSPruned`; `GoodCheck.goodCheck` is the same test without pruning and is not the check
-- of the prover. Nothing here bounds how often a check passes. That the coins are the Rust's
-- vectors is by reading, and DEEP rows are identified for the points, not through the rows of
-- `Lmap`.
assert_axioms PQZcash.Hinoki.ZK.RankCheck.linearIndependent_of_indepCheck
assert_axioms PQZcash.Hinoki.ZK.RankCheck.linearIndependent_domRestrict_of_keyed
assert_axioms PQZcash.Hinoki.ZK.GoodCheck.good_of_goodLevelCheck
assert_axioms PQZcash.Hinoki.ZK.GoodCheck.indep_of_indepLevelCheck
assert_axioms PQZcash.Hinoki.ZK.GoodCheck.rigid_of_rigidCheck
assert_axioms PQZcash.Hinoki.ZK.NovelCoins.xVal_eq
assert_axioms PQZcash.Hinoki.ZK.NovelCoins.typeVal_eq
assert_axioms PQZcash.Hinoki.ZK.NovelCoins.evalPt_shiftPoint
assert_computable PQZcash.Hinoki.ZK.RankCheck.indepCheck
assert_computable PQZcash.Hinoki.ZK.GoodCheck.goodCheck +choice
assert_computable PQZcash.Hinoki.ZK.GoodCheck.scalarCheck +choice
assert_computable PQZcash.Hinoki.ZK.NovelCoins.novelCoins +choice

-- The compact opening for placement S in rounds, with decoded challenges (`RoundsDecode.lean`,
-- `LevelRounds.lean`, `OpeningRounds.lean`, `CompactSDecode.lean`, `PlacementSRounds.lean`,
-- `FiatShamirTreesBridge.lean`). The opening's round layout is proved. Here the step list in rounds
-- is the hypothesis `PrefixRounds`. `Schedule.prefixRounds` and `CompactS.placementS_rows` below
-- build it and tie the committed rows to the committed word, for a row code that is a parameter.
-- One challenge per group of coins, no proof of work, no bound on how often an attempt fails.
assert_axioms PQZcash.Hinoki.ZK.Rounds.fibreLaw
assert_axioms PQZcash.Hinoki.ZK.Rounds.fibreLaw_apply
assert_axioms PQZcash.Hinoki.ZK.Rounds.eq_of_mem_support_fibreLaw
assert_axioms PQZcash.Hinoki.ZK.Rounds.bind_fibreLaw
assert_axioms PQZcash.Hinoki.ZK.Rounds.map_uniform_fibre
assert_axioms PQZcash.Hinoki.ZK.Rounds.resample
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.coinsFirst_pass_of_decoded
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.coinsFirst_pass_decoded_error_bound
assert_computable PQZcash.Hinoki.ZK.Level.roundRowsAt +choice
assert_axioms PQZcash.Hinoki.ZK.Level.foldRows_eq_flatMap
assert_computable PQZcash.Hinoki.ZK.Level.Coins.AgreeAt
assert_axioms PQZcash.Hinoki.ZK.Level.Coins.AgreeAt.tail
assert_axioms PQZcash.Hinoki.ZK.Level.roundRowsAt_congr
assert_computable PQZcash.Hinoki.ZK.Disclosures.Geometry.groups
assert_computable PQZcash.Hinoki.ZK.Disclosures.assemble
assert_axioms PQZcash.Hinoki.ZK.Disclosures.assemble_agreeBefore
assert_computable PQZcash.Hinoki.ZK.Disclosures.stage +choice
assert_axioms PQZcash.Hinoki.ZK.Disclosures.stage_zero
assert_axioms PQZcash.Hinoki.ZK.Disclosures.stage_fold₀
assert_axioms PQZcash.Hinoki.ZK.Disclosures.stage_root
assert_axioms PQZcash.Hinoki.ZK.Disclosures.stage_switch
assert_axioms PQZcash.Hinoki.ZK.Disclosures.stage_open₀
assert_axioms PQZcash.Hinoki.ZK.Disclosures.stage_fold₁
assert_axioms PQZcash.Hinoki.ZK.Disclosures.stage_final
assert_axioms PQZcash.Hinoki.ZK.Disclosures.stage_open₁
assert_axioms PQZcash.Hinoki.ZK.Disclosures.flatMap_range_add
assert_axioms PQZcash.Hinoki.ZK.Disclosures.laterRowsC_eq_flatMap
assert_axioms PQZcash.Hinoki.ZK.Disclosures.stage_congr
assert_axioms PQZcash.Hinoki.ZK.Disclosures.slice_flatMap
assert_computable PQZcash.Hinoki.ZK.Interactive.doneView
assert_axioms PQZcash.Hinoki.ZK.Interactive.doneView_eq_bind
assert_axioms PQZcash.Hinoki.ZK.Interactive.doneView_realRunChecked_eq_some
assert_axioms PQZcash.Hinoki.ZK.Interactive.DecodedLayout.simLaw
assert_axioms PQZcash.Hinoki.ZK.Interactive.lateChecked_attempt_successOnly_eq
assert_axioms PQZcash.Hinoki.ZK.Interactive.lateChecked_attempt_done_eq
assert_axioms PQZcash.Hinoki.ZK.Interactive.staged_decoded_successOnly_hvzk_error_bound
assert_axioms PQZcash.Hinoki.ZK.getD_take_of_lt
assert_axioms PQZcash.Hinoki.ZK.getD_drop
assert_axioms PQZcash.Hinoki.ZK.getD_ofFn
assert_axioms PQZcash.Hinoki.ZK.drop_take_eq_ofFn_take
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.getElem?_rounds
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.rounds_ofFn
assert_axioms PQZcash.Hinoki.ZK.prodLaw_map_prodMap
assert_axioms PQZcash.Hinoki.ZK.map_uniform_three_blocks
assert_computable PQZcash.Hinoki.ZK.Interactive.PrefixRounds.headerCoins +choice
assert_computable PQZcash.Hinoki.ZK.Interactive.PrefixRounds.prefixCoins +choice
assert_axioms PQZcash.Hinoki.ZK.Interactive.PrefixRounds.headerCoins_take
assert_axioms PQZcash.Hinoki.ZK.Interactive.PrefixRounds.prefixCoins_take
assert_computable PQZcash.Hinoki.ZK.CompactS.groupFrame
assert_computable PQZcash.Hinoki.ZK.CompactS.groupsOf
assert_axioms PQZcash.Hinoki.ZK.CompactS.groupFrame_agreeBefore
assert_axioms PQZcash.Hinoki.ZK.CompactS.ofFn_LmapC
assert_computable PQZcash.Hinoki.ZK.CompactS.stageVals +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.stagedAttempt +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.roundsProver +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.viewParts +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.liftMsg +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.liftView +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.coinsOfView +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.roundsHalt +choice
assert_axioms PQZcash.Hinoki.ZK.CompactS.doneView_placementS_eq_some
assert_computable PQZcash.Hinoki.ZK.CompactS.Frame.InRounds
assert_axioms PQZcash.Hinoki.ZK.CompactS.groupFrame_inRounds
assert_axioms PQZcash.Hinoki.ZK.CompactS.msg_take_eq_liftMsg
assert_axioms PQZcash.Hinoki.ZK.CompactS.placementS_hid
assert_axioms PQZcash.Hinoki.ZK.CompactS.placementS_hrec
assert_axioms PQZcash.Hinoki.ZK.CompactS.placementS_hgood
assert_axioms PQZcash.Hinoki.ZK.CompactS.placementS_dec_close
assert_computable PQZcash.Hinoki.ZK.CompactS.placementSLayout +choice
assert_axioms PQZcash.Hinoki.ZK.CompactS.rounds_split
assert_computable PQZcash.Hinoki.ZK.CompactS.stopOn
assert_computable PQZcash.Hinoki.ZK.CompactS.goodWith
assert_axioms PQZcash.Hinoki.ZK.CompactS.goodWith_eq_false_of_stopOn
assert_computable PQZcash.Hinoki.ZK.CompactS.zeroBad
assert_axioms PQZcash.Hinoki.ZK.CompactS.zeroBad_eq_false_iff
assert_axioms PQZcash.Hinoki.ZK.CompactS.zeroBad_any_eq_false_iff
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.drop_rounds
assert_axioms PQZcash.Hinoki.ZK.uniform_fin_append
assert_axioms PQZcash.Hinoki.ZK.forgetView_comp

-- The integers of rows 11 and 14 to 17 as functions of the committed bits, their widths, and the
-- root identity for the fold lanes and the fingerprint lanes (`LaneForest.lean`,
-- `MaskedLanes.lean`, `RecoveryBase.lean`, `RootRows.lean`, `RootRowsMini.lean`). The two
-- coordinate lanes are in the endpoints, their leaves reading the record of row 17. Still
-- assumed about the prover: `Rows.Incoming` and `Forest.Layout`. Rows 1 to 10, 12 and 13 are a
-- parameter. The term counts and the placement are parameters, not the Rust's tables.
assert_axioms PQZcash.Hinoki.ZK.Checks.prod_range_two_mul
assert_axioms PQZcash.Hinoki.ZK.Checks.level_eq_prod
assert_axioms PQZcash.Hinoki.ZK.Checks.ExpLeaf.factor_below
assert_axioms PQZcash.Hinoki.ZK.Checks.ExpLeaf.value_factor
assert_axioms PQZcash.Hinoki.ZK.Checks.treeLeaf_mem
assert_axioms PQZcash.Hinoki.ZK.Checks.sum_treeLeaf
assert_axioms PQZcash.Hinoki.ZK.Checks.prod_zpow_range
assert_axioms PQZcash.Hinoki.ZK.Checks.prod_treeLeaf
assert_axioms PQZcash.Hinoki.ZK.Checks.laneFactors_below
assert_axioms PQZcash.Hinoki.ZK.Checks.laneLeaf_head
assert_axioms PQZcash.Hinoki.ZK.Checks.laneLeaf_tail
assert_axioms PQZcash.Hinoki.ZK.Checks.level_lanes
assert_axioms PQZcash.Hinoki.ZK.Checks.mle_level_lanes
assert_axioms PQZcash.Hinoki.ZK.Checks.termSum_le_total
assert_axioms PQZcash.Hinoki.ZK.Checks.totalWeight_le
assert_axioms PQZcash.Hinoki.ZK.Checks.termSum_append
assert_axioms PQZcash.Hinoki.ZK.Checks.termSum_congr
assert_axioms PQZcash.Hinoki.ZK.Checks.totalWeight_lt_of_weights
assert_axioms PQZcash.Hinoki.ZK.Checks.totalWeight_limbTerms
assert_axioms PQZcash.Hinoki.ZK.Checks.exponentSum_termLeaves
assert_axioms PQZcash.Hinoki.ZK.Checks.exponentSum_append
assert_axioms PQZcash.Hinoki.ZK.Checks.exponentSum_take_add_drop
assert_axioms PQZcash.Hinoki.ZK.Checks.length_padLeaves
assert_axioms PQZcash.Hinoki.ZK.Checks.exponentSum_padLeaves
assert_axioms PQZcash.Hinoki.ZK.Checks.exponentSum_padLeaves_masked
assert_axioms PQZcash.Hinoki.ZK.Checks.foldLane_sum
assert_axioms PQZcash.Hinoki.ZK.Checks.foldLane_sum_of_fits
assert_axioms PQZcash.Hinoki.ZK.Checks.termLeaves_below
assert_axioms PQZcash.Hinoki.ZK.Checks.padLeaves_below
assert_axioms PQZcash.Hinoki.ZK.Checks.foldLane_below
assert_axioms PQZcash.Hinoki.ZK.Checks.foldLane_length
assert_axioms PQZcash.Hinoki.ZK.Checks.Cong.sum_eq
assert_axioms PQZcash.Hinoki.ZK.Checks.Cong.quotient_le
assert_axioms PQZcash.Hinoki.ZK.Checks.Cong.length_leaves
assert_axioms PQZcash.Hinoki.ZK.Checks.Cong.lane_sum
assert_axioms PQZcash.Hinoki.ZK.Checks.Cong.lane_length
assert_axioms PQZcash.Hinoki.ZK.Checks.Cong.lane_sum_of_fits
assert_axioms PQZcash.Hinoki.ZK.Checks.Cong.lane_below
assert_computable PQZcash.Hinoki.ZK.Checks.ExpLeaf.exponent
assert_computable PQZcash.Hinoki.ZK.Checks.ExpLeaf.factor
assert_computable PQZcash.Hinoki.ZK.Checks.bitsOf
assert_computable PQZcash.Hinoki.ZK.Checks.exponentSum
assert_computable PQZcash.Hinoki.ZK.Checks.treeLeaf
assert_computable PQZcash.Hinoki.ZK.Checks.Lane.unit
assert_computable PQZcash.Hinoki.ZK.Checks.laneLeaf
assert_computable PQZcash.Hinoki.ZK.Checks.laneFactors
assert_computable PQZcash.Hinoki.ZK.Checks.termSum
assert_computable PQZcash.Hinoki.ZK.Checks.totalWeight
assert_computable PQZcash.Hinoki.ZK.Checks.limbTerms
assert_computable PQZcash.Hinoki.ZK.Checks.termLeaves
assert_computable PQZcash.Hinoki.ZK.Checks.padLeaves
assert_computable PQZcash.Hinoki.ZK.Checks.foldLane
assert_computable PQZcash.Hinoki.ZK.Checks.Cong.quotient
assert_computable PQZcash.Hinoki.ZK.Checks.Cong.leaves
assert_computable PQZcash.Hinoki.ZK.Checks.Cong.lane

-- The seeds of proof-of-work searches, and salts derived from a seed (`JunkLoop.lean`,
-- `FiatShamirWork.lean`, `WorkSchedule.lean`, `Blake2sWorkRetry.lean`, `SaltSeed.lean`). The keyed
-- stream of the salts is a random oracle of the key and the block index.
assert_axioms PQZcash.Hinoki.ZK.seed_mem_prob_le
assert_axioms PQZcash.Hinoki.ZK.seedsFresh_prob_le
assert_axioms PQZcash.Hinoki.ZK.blockSeed_prob_le
assert_axioms PQZcash.Hinoki.ZK.seed_hit_prob_le
assert_axioms PQZcash.Hinoki.ZK.seed_salts_error_bound
assert_axioms PQZcash.Hinoki.ZK.twoSeedInput_hit_prob_le
assert_axioms PQZcash.Hinoki.ZK.twoSeedInput_not_injective_prob_le
assert_axioms PQZcash.Hinoki.ZK.junk_loop_twoPhase_eventClose
assert_axioms PQZcash.Hinoki.ZK.junkGuessMix_of_fibre
assert_computable PQZcash.Hinoki.ZK.cutTape
assert_computable PQZcash.Hinoki.ZK.WState.step
assert_computable PQZcash.Hinoki.ZK.wrun
assert_computable PQZcash.Hinoki.ZK.blockSeed
assert_computable PQZcash.Hinoki.ZK.blake2sWorkQuery
assert_computable PQZcash.Hinoki.ZK.seedBlocks
assert_computable PQZcash.Hinoki.ZK.twoSeedInput
assert_computable PQZcash.Hinoki.ZK.seededTry +choice

-- The Recovery game with placement S in rounds, for the random-oracle statements
-- (`PrefixRoundsS.lean`, `PlacementSRows.lean`, `Blake2sTreesBridge.lean`, `RecoveryRom.lean`): the
-- step list in rounds, the committed rows for a row code, and the decoder of the challenges. The
-- prover is the designed one: placement S, the pruned public check `goodCheckPruned` with a reject
-- of a zero fold challenge or batching scalar of the opening (`zeroBad`: every coin of `H0`, 94
-- at Recovery), a pin solve and a capped retry loop. The Rust at `aebabca8` is the earlier prover
-- with a seeded mixer. It has no public check and no pin solve, rejects only a zero first fold
-- challenge, and makes one attempt. So the endpoints below are not statements about that Rust.
-- Nothing here bounds how often an attempt passes. The row code and its reader are parameters.
assert_axioms PQZcash.Hinoki.ZK.Schedule.Val
assert_axioms PQZcash.Hinoki.ZK.Schedule.Chunk
assert_computable PQZcash.Hinoki.ZK.Schedule.Chunk.cons
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.rounds
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.midAt
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.pre
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.mid +choice
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.post
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.part +choice
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.recCoin
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.recPre
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.recMid
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.recPost
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.recPart
assert_axioms PQZcash.Hinoki.ZK.Schedule.Kind.Sent.recCoin
assert_axioms PQZcash.Hinoki.ZK.Schedule.Kind.Sent.part
assert_computable PQZcash.Hinoki.ZK.Schedule.decCoin
assert_computable PQZcash.Hinoki.ZK.Schedule.nRounds
assert_computable PQZcash.Hinoki.ZK.Schedule.decTape
assert_axioms PQZcash.Hinoki.ZK.Schedule.decCoin_congr
assert_axioms PQZcash.Hinoki.ZK.Schedule.decCoin_trace_fst
assert_computable PQZcash.Hinoki.ZK.Schedule.Stop.isHalt
assert_computable PQZcash.Hinoki.ZK.Schedule.chunk +choice
assert_computable PQZcash.Hinoki.ZK.Schedule.evChunk
assert_axioms PQZcash.Hinoki.ZK.Schedule.evChunk_halted
assert_axioms PQZcash.Hinoki.ZK.Schedule.part_decCoin_take
assert_axioms PQZcash.Hinoki.ZK.Schedule.chunk_take
assert_axioms PQZcash.Hinoki.ZK.Schedule.chunk_of_run_done
assert_computable PQZcash.Hinoki.ZK.Schedule.recTape
assert_axioms PQZcash.Hinoki.ZK.Schedule.run_done_events
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.err +choice
assert_computable PQZcash.Hinoki.ZK.Schedule.tapeErr +choice
assert_axioms PQZcash.Hinoki.ZK.Schedule.tapeErr_zero
assert_axioms PQZcash.Hinoki.ZK.Schedule.decCoin_close
assert_axioms PQZcash.Hinoki.ZK.Schedule.decTape_close
assert_axioms PQZcash.Hinoki.ZK.Schedule.prefixRounds
assert_axioms PQZcash.Hinoki.ZK.Schedule.prefixRounds_shown_halted
assert_axioms PQZcash.Hinoki.ZK.Schedule.blockLaws
assert_axioms PQZcash.Hinoki.ZK.Schedule.blockLaws_coin_close
assert_axioms PQZcash.Hinoki.ZK.Schedule.blockLaws_header_close
assert_computable PQZcash.Hinoki.ZK.Interactive.DecodedLayout.withHalt +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.flagHalt
assert_axioms PQZcash.Hinoki.ZK.CompactS.placementS_flagHalt
assert_axioms PQZcash.Hinoki.ZK.map_ser_rounds
assert_axioms PQZcash.Hinoki.ZK.msgsFrom_shift
assert_axioms PQZcash.Hinoki.ZK.map_ser_rounds_shift
assert_axioms PQZcash.Hinoki.ZK.CompactS.RowCode
assert_computable PQZcash.Hinoki.ZK.CompactS.RowCode.Reads
assert_computable PQZcash.Hinoki.ZK.CompactS.RowCode.row₀ +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.RowCode.row₁ +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.RowCode.opened +choice
assert_axioms PQZcash.Hinoki.ZK.CompactS.RowReader
assert_computable PQZcash.Hinoki.ZK.CompactS.rows₁ +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.rows₂ +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.openedOf +choice
assert_computable PQZcash.Hinoki.ZK.CompactS.rowOfView +choice
assert_axioms PQZcash.Hinoki.ZK.CompactS.x₀_of_split
assert_axioms PQZcash.Hinoki.ZK.CompactS.placementS_rows

-- Definitions the random-oracle statement for Recovery is stated with. The games and the simulator
-- `attemptSimulator` are laws: they have an axioms entry only and are not shown to be algorithms.
assert_computable PQZcash.Hinoki.ZK.fsPass₂ +choice
assert_computable PQZcash.Hinoki.ZK.fsStopSim₂ +choice
assert_computable PQZcash.Hinoki.ZK.treeStage +choice
assert_computable PQZcash.Hinoki.ZK.openedRowsAt +choice

-- Completeness of the retry policy: how often the public check rejects an honest attempt
-- (`GoodProb.lean`, `GoodProbCoins.lean`, `GoodProbScalar.lean`, `GoodProbScalarBound.lean`,
-- `GoodProbRank.lean`, `GoodProbRecovery.lean`, `GoodProbRom.lean`). This is not a hiding
-- statement. The scalar part is bounded with no hypothesis on the coins. The statements of
-- `GoodProbRank.lean` for a whole check are for `goodCheck`, the check without pruning, and take a
-- bound on the rank part as the hypothesis `hrank`; the public check `goodCheckPruned` fails at
-- most as often, and `PruneComplete.lean` has the same statements for it. The check of the
-- hashed prover, `Decoder.good`, also rejects a zero among the coins of `H0`
-- (`Decoder.good_eq_checkOf`): `h0Count` coins, 94 at Recovery, of which `h0ExtraCount`, 85 at
-- Recovery, are not tested by the pruned check and add `h0ExtraCount / |B|` to its failure
-- (`goodCheckPruned_h0_fail_pins_prob_le`). The coin law is a model of the Rust's opening coins
-- without proofs of work.
assert_axioms PQZcash.Hinoki.ZK.GoodProb.prob_mono
assert_axioms PQZcash.Hinoki.ZK.GoodProb.prob_union_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.prob_le_one
assert_axioms PQZcash.Hinoki.ZK.GoodProb.prob_iUnion_le_card
assert_axioms PQZcash.Hinoki.ZK.GoodProb.prob_iUnion_le_sum
assert_axioms PQZcash.Hinoki.ZK.GoodProb.prob_union_le_add
assert_axioms PQZcash.Hinoki.ZK.GoodProb.prob_exists_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.prob_and_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.prodLaw_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.prodLaw_prob_le_of_forall_fst
assert_axioms PQZcash.Hinoki.ZK.GoodProb.prodLaw_prob_le_of_forall_snd
assert_axioms PQZcash.Hinoki.ZK.GoodProb.uniform_coord_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.coord_event_prob_le
assert_computable PQZcash.Hinoki.ZK.GoodProb.FreshOff +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.freshOff_uniform
assert_axioms PQZcash.Hinoki.ZK.GoodProb.ncard_affine_root_le_one
assert_axioms PQZcash.Hinoki.ZK.GoodProb.ncard_eval_eq_zero_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.ncard_quadratic_root_le_two
assert_axioms PQZcash.Hinoki.ZK.GoodProb.exists_mem_span_of_not_linearIndependent
assert_axioms PQZcash.Hinoki.ZK.GoodProb.ncard_mem_span_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.FieldIdx
assert_computable PQZcash.Hinoki.ZK.GoodProb.rawOf
assert_computable PQZcash.Hinoki.ZK.GoodProb.withPins
assert_axioms PQZcash.Hinoki.ZK.GoodProb.withPins_of_notMem
assert_axioms PQZcash.Hinoki.ZK.GoodProb.freshOff_withPins
assert_computable PQZcash.Hinoki.ZK.GoodProb.PosSet
assert_axioms PQZcash.Hinoki.ZK.GoodProb.posSet_nonempty
assert_axioms PQZcash.Hinoki.ZK.GoodProb.posLaw
assert_computable PQZcash.Hinoki.ZK.GoodProb.bitsPoint +choice
assert_computable PQZcash.Hinoki.ZK.GoodProb.posOf +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.patternLaw
assert_axioms PQZcash.Hinoki.ZK.GoodProb.coinLaw
assert_axioms PQZcash.Hinoki.ZK.GoodProb.coinLaw_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.coinLawPins
assert_axioms PQZcash.Hinoki.ZK.GoodProb.coinLawPins_prob_le
assert_computable PQZcash.Hinoki.ZK.GoodProb.structLow +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.prodLaw_prob_prod_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.nonzeroCheck_of_nonzero
assert_axioms PQZcash.Hinoki.ZK.GoodProb.deltaCheck_of_forall
assert_axioms PQZcash.Hinoki.ZK.GoodProb.linkDetCheck_of_linkDet
assert_axioms PQZcash.Hinoki.ZK.GoodProb.rigidCheck_of_linkDet
assert_computable PQZcash.Hinoki.ZK.GoodProb.det3
assert_computable PQZcash.Hinoki.ZK.GoodProb.linkT
assert_computable PQZcash.Hinoki.ZK.GoodProb.linkD1
assert_computable PQZcash.Hinoki.ZK.GoodProb.linkD2
assert_computable PQZcash.Hinoki.ZK.GoodProb.linkE0
assert_computable PQZcash.Hinoki.ZK.GoodProb.linkE1
assert_axioms PQZcash.Hinoki.ZK.GoodProb.linkD2_eq
assert_axioms PQZcash.Hinoki.ZK.GoodProb.link_det3
assert_axioms PQZcash.Hinoki.ZK.GoodProb.LinkCond
assert_axioms PQZcash.Hinoki.ZK.GoodProb.LinkCond.tail
assert_axioms PQZcash.Hinoki.ZK.GoodProb.link_pair_ne_zero
assert_axioms PQZcash.Hinoki.ZK.GoodProb.linkDet_tail_of_linkCond
assert_axioms PQZcash.Hinoki.ZK.GoodProb.scalarTests_of_cond
assert_axioms PQZcash.Hinoki.ZK.GoodProb.pow_two_pow_injective
assert_axioms PQZcash.Hinoki.ZK.GoodProb.ScalarCond
assert_axioms PQZcash.Hinoki.ZK.GoodProb.scalarCheck_of_scalarCond
assert_axioms PQZcash.Hinoki.ZK.GoodProb.ncard_eq_zero_le_one
assert_axioms PQZcash.Hinoki.ZK.GoodProb.ncard_delta_le_one
assert_axioms PQZcash.Hinoki.ZK.GoodProb.ncard_theta_le_one
assert_axioms PQZcash.Hinoki.ZK.GoodProb.ncard_linkE1_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.ncard_linkE1_pow_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.ncard_eq_le_one
assert_axioms PQZcash.Hinoki.ZK.GoodProb.ncard_mul_eq_one_le_one
assert_computable PQZcash.Hinoki.ZK.GoodProb.deepCount +choice
assert_computable PQZcash.Hinoki.ZK.GoodProb.scalarCount +choice
assert_computable PQZcash.Hinoki.ZK.GoodProb.h0Count +choice
assert_computable PQZcash.Hinoki.ZK.GoodProb.h0ExtraCount +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.h0Count_eq
assert_axioms PQZcash.Hinoki.ZK.GoodProb.recovery_h0Count
assert_axioms PQZcash.Hinoki.ZK.GoodProb.recovery_h0ExtraCount
assert_axioms PQZcash.Hinoki.ZK.GoodProb.pinEq_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.pinMul_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.coordsZero_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.coordZero_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.h0_fail_fresh_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.deltaPin_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.deltaDeep_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.thetaPin_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.thetaDeep_prob_le
assert_computable PQZcash.Hinoki.ZK.GoodProb.dirsP
assert_computable PQZcash.Hinoki.ZK.GoodProb.dirsR
assert_axioms PQZcash.Hinoki.ZK.GoodProb.dirsP_update_x₀
assert_axioms PQZcash.Hinoki.ZK.GoodProb.dirsR_update_x₀
assert_axioms PQZcash.Hinoki.ZK.GoodProb.linkE1_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.linkD2_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.linkLast_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.scalarCond_fail_fresh_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.scalarCond_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.scalarCheck_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.scalarCheck_fail_pins_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.h0_fail_pins_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.indep_extend_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.indep_extend_fail_prob_le_of_finrank
assert_computable PQZcash.Hinoki.ZK.GoodProb.rankCheck +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.and_rearrange
assert_axioms PQZcash.Hinoki.ZK.GoodProb.goodCheck_eq
assert_axioms PQZcash.Hinoki.ZK.GoodProb.goodCheck_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.goodCheck_fail_pins_prob_le

-- The fingerprint congruences derived from the Pallas one, and the fp64 rounds and folds with the
-- coordinate congruences derived along a run (`FingerprintRows.lean`, `Fp64Sum.lean`,
-- `Fp64Rows.lean`, `RecoveryBridge.lean`). The root identity is proved for the rows model. Still
-- assumed about the prover: the Pallas congruence, that rows 2 to 5, 8 and 9 are defined, and the
-- packing (`Bridge.Layout`, `QuotientLayout`, `Forest.Sized`, `Forest.Layout`). The data columns
-- are assumed to hold no pad bit.
assert_axioms PQZcash.Hinoki.ZK.Recovery.reach_root_sent

-- A row reader by slices, the independence test on independent rows, and the probability that one
-- attempt fails, split by its causes (`RowSlices.lean`, `RankCheckComplete.lean`,
-- `RecoveryRomRetry.lean`, `RecoveryRomPass.lean`), with lemmas for the miniatures
-- (`RecoveryRomMiniCheck.lean`, `RecoveryRomMini.lean`). The rate at which the step list stops is
-- not bounded here.
assert_axioms PQZcash.Hinoki.ZK.CompactS.drop_take_flatMap_finRange
assert_axioms PQZcash.Hinoki.ZK.CompactS.take_drop_block
assert_axioms PQZcash.Hinoki.ZK.CompactS.getD_map_eraseIdx
assert_axioms PQZcash.Hinoki.ZK.CompactS.sum_map_range_split
assert_axioms PQZcash.Hinoki.ZK.CompactS.exists_find?_finRange
assert_computable PQZcash.Hinoki.ZK.CompactS.laneAt
assert_axioms PQZcash.Hinoki.ZK.CompactS.laneAt_val
assert_axioms PQZcash.Hinoki.ZK.CompactS.lanesC_eq_map_range
assert_axioms PQZcash.Hinoki.ZK.CompactS.getElem_lanesC
assert_axioms PQZcash.Hinoki.ZK.CompactS.sum_lanes_eq
assert_computable PQZcash.Hinoki.ZK.CompactS.omittedIdx
assert_axioms PQZcash.Hinoki.ZK.CompactS.omittedIdx_eq
assert_axioms PQZcash.Hinoki.ZK.CompactS.omittedIdx_lt
assert_axioms PQZcash.Hinoki.ZK.CompactS.laneAt_omittedIdx
assert_axioms PQZcash.Hinoki.ZK.CompactS.erase_omittedC
assert_computable PQZcash.Hinoki.ZK.CompactS.eqAt
assert_axioms PQZcash.Hinoki.ZK.CompactS.eqAt_eq
assert_computable PQZcash.Hinoki.ZK.CompactS.offset₀
assert_computable PQZcash.Hinoki.ZK.CompactS.offsetFinal
assert_computable PQZcash.Hinoki.ZK.CompactS.offset₁
assert_computable PQZcash.Hinoki.ZK.CompactS.slice₀
assert_computable PQZcash.Hinoki.ZK.CompactS.sliceFinal
assert_computable PQZcash.Hinoki.ZK.CompactS.slice₁
assert_computable PQZcash.Hinoki.ZK.CompactS.sentAt
assert_computable PQZcash.Hinoki.ZK.CompactS.fullRow₁
assert_axioms PQZcash.Hinoki.ZK.CompactS.ofFn_LmapC_parts
assert_axioms PQZcash.Hinoki.ZK.CompactS.length_pre₀
assert_axioms PQZcash.Hinoki.ZK.CompactS.openRows₀C_map
assert_axioms PQZcash.Hinoki.ZK.CompactS.openRows₁C_map
assert_axioms PQZcash.Hinoki.ZK.CompactS.slice₀_LmapC
assert_axioms PQZcash.Hinoki.ZK.CompactS.sliceFinal_LmapC
assert_axioms PQZcash.Hinoki.ZK.CompactS.slice₁_LmapC
assert_axioms PQZcash.Hinoki.ZK.CompactS.fullRow₁_eq
assert_computable PQZcash.Hinoki.ZK.CompactS.sliceRow
assert_computable PQZcash.Hinoki.ZK.CompactS.RowReader.ofSlices +choice
assert_axioms PQZcash.Hinoki.ZK.RankCheck.vec_eq_zero_of_pivot
assert_axioms PQZcash.Hinoki.ZK.RankCheck.linearIndependent_elimMap
assert_axioms PQZcash.Hinoki.ZK.RankCheck.indepAux_of_linearIndependent
assert_axioms PQZcash.Hinoki.ZK.RankCheck.indepCheck_of_linearIndependent
assert_axioms PQZcash.Hinoki.ZK.RecoveryRomMini.unconsTable_single
assert_axioms PQZcash.Hinoki.ZK.RecoveryRomMini.tens_single

-- The simulator as a function of explicit randomness, with exactly the simulated law
-- (`SimRun.lean`). The entries below include the definitions the simulator's value depends on.
-- Where an entry has `+choice`, choice enters through proofs and instances, not data. The simulated
-- game itself is a law and has no computability entry: the uniform draw of the randomness is not
-- compiled. No running time is bounded.
assert_computable PQZcash.Hinoki.ZK.Blake2sComp
assert_computable PQZcash.Hinoki.ZK.Block
assert_computable PQZcash.Hinoki.ZK.Digest
assert_computable PQZcash.Hinoki.ZK.Transcript.Entry.bytes
assert_computable PQZcash.Hinoki.ZK.Transcript.Entry.payload
assert_computable PQZcash.Hinoki.ZK.Transcript.Entry.tag
assert_computable PQZcash.Hinoki.ZK.Transcript.encode
assert_computable PQZcash.Hinoki.ZK.Transcript.samplePrefix
assert_computable PQZcash.Hinoki.ZK.Transcript.sampleQuery
assert_computable PQZcash.Hinoki.ZK.Checks.Affine.addScaled
assert_computable PQZcash.Hinoki.ZK.Checks.Affine.const
assert_computable PQZcash.Hinoki.ZK.Checks.Affine.dense
assert_computable PQZcash.Hinoki.ZK.Checks.Affine.read
assert_computable PQZcash.Hinoki.ZK.Checks.Affine.scale
assert_computable PQZcash.Hinoki.ZK.Checks.Affine.weight
assert_computable PQZcash.Hinoki.ZK.Checks.eqTable
assert_computable PQZcash.Hinoki.ZK.Checks.finishAffine
assert_computable PQZcash.Hinoki.ZK.Checks.gateRoundAffine
assert_computable PQZcash.Hinoki.ZK.Checks.gkrRoundAffine +choice
assert_computable PQZcash.Hinoki.ZK.Checks.joinAffine
assert_computable PQZcash.Hinoki.ZK.Checks.openingWeights
assert_computable PQZcash.Hinoki.ZK.Checks.productChecks
assert_computable PQZcash.Hinoki.ZK.CompactS.StagedView +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.Final
assert_computable PQZcash.Hinoki.ZK.Disclosures.Geometry.laterCount +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.Mid
assert_computable PQZcash.Hinoki.ZK.Disclosures.Words
assert_computable PQZcash.Hinoki.ZK.Disclosures.finalRows +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.fold₀ +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.fold₁ +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.lanesC +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.level₀
assert_computable PQZcash.Hinoki.ZK.Disclosures.omittedC
assert_computable PQZcash.Hinoki.ZK.Disclosures.openRows₀C +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.openRows₁C +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.pinRow
assert_computable PQZcash.Hinoki.ZK.Disclosures.switchRows +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.weight₀ +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.weight₁ +choice
assert_computable PQZcash.Hinoki.ZK.FSFormat₂.tape₁ +choice
assert_computable PQZcash.Hinoki.ZK.FSFormat₂.tape₂ +choice
assert_computable PQZcash.Hinoki.ZK.Fold.coeffTwo
assert_computable PQZcash.Hinoki.ZK.Fold.coeffZero
assert_computable PQZcash.Hinoki.ZK.Fold.delta
assert_computable PQZcash.Hinoki.ZK.Fold.eqBit
assert_computable PQZcash.Hinoki.ZK.Fold.eqTable +choice
assert_computable PQZcash.Hinoki.ZK.Fold.foldN +choice
assert_computable PQZcash.Hinoki.ZK.Fold.foldPair
assert_computable PQZcash.Hinoki.ZK.Fold.halfSum
assert_computable PQZcash.Hinoki.ZK.Fold.pairDual
assert_computable PQZcash.Hinoki.ZK.Fold.skew
assert_computable PQZcash.Hinoki.ZK.Fold.theta
assert_computable PQZcash.Hinoki.ZK.Fold.unconsTable
assert_computable PQZcash.Hinoki.ZK.GoodCheck.carries
assert_computable PQZcash.Hinoki.ZK.GoodCheck.cubeFinalUnits
assert_computable PQZcash.Hinoki.ZK.GoodCheck.deltaCheck +choice
assert_computable PQZcash.Hinoki.ZK.GoodCheck.finalUnits
assert_computable PQZcash.Hinoki.ZK.GoodCheck.goodLevelCheck +choice
assert_computable PQZcash.Hinoki.ZK.GoodCheck.indepLevelCheck +choice
assert_computable PQZcash.Hinoki.ZK.GoodCheck.keyed
assert_computable PQZcash.Hinoki.ZK.GoodCheck.lanesList
assert_computable PQZcash.Hinoki.ZK.GoodCheck.linkDetCheck +choice
assert_computable PQZcash.Hinoki.ZK.GoodCheck.lowFinalUnits
assert_computable PQZcash.Hinoki.ZK.GoodCheck.nextEnum +choice
assert_computable PQZcash.Hinoki.ZK.GoodCheck.nextList +choice
assert_computable PQZcash.Hinoki.ZK.GoodCheck.nonzeroCheck
assert_computable PQZcash.Hinoki.ZK.GoodCheck.pairUpperList
assert_computable PQZcash.Hinoki.ZK.GoodCheck.rigidCheck +choice
assert_computable PQZcash.Hinoki.ZK.GoodCheck.singlesList
assert_computable PQZcash.Hinoki.ZK.GoodCheck.tabUnits +choice
assert_computable PQZcash.Hinoki.ZK.Interactive.Disclose
assert_computable PQZcash.Hinoki.ZK.Interactive.View
assert_computable PQZcash.Hinoki.ZK.LayoutS.DataLayout.E +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.DataLayout.extend +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.Lane₀
assert_computable PQZcash.Hinoki.ZK.LayoutS.Lane₁
assert_computable PQZcash.Hinoki.ZK.LayoutS.P +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.Placement.Blocks
assert_computable PQZcash.Hinoki.ZK.LayoutS.Placement.HPad
assert_computable PQZcash.Hinoki.ZK.LayoutS.Placement.PadIdx
assert_computable PQZcash.Hinoki.ZK.LayoutS.Placement.homePos
assert_computable PQZcash.Hinoki.ZK.LayoutS.Placement.instDecidableEqPadIdx +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.Pos
assert_computable PQZcash.Hinoki.ZK.LayoutS.coord
assert_computable PQZcash.Hinoki.ZK.LayoutS.padFun +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.pinBatch +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.rho₀
assert_computable PQZcash.Hinoki.ZK.LayoutS.top
assert_computable PQZcash.Hinoki.ZK.LayoutS.wordAt
assert_computable PQZcash.Hinoki.ZK.LeafOut
assert_computable PQZcash.Hinoki.ZK.Level.Coins.tail
assert_computable PQZcash.Hinoki.ZK.Level.Point
assert_computable PQZcash.Hinoki.ZK.Level.Tab
assert_computable PQZcash.Hinoki.ZK.Level.coeffRow0 +choice
assert_computable PQZcash.Hinoki.ZK.Level.coeffRow2 +choice
assert_computable PQZcash.Hinoki.ZK.Level.deepPt
assert_computable PQZcash.Hinoki.ZK.Level.deepRow
assert_computable PQZcash.Hinoki.ZK.Level.endWeight +choice
assert_computable PQZcash.Hinoki.ZK.Level.evalPt
assert_computable PQZcash.Hinoki.ZK.Level.fold1
assert_computable PQZcash.Hinoki.ZK.Level.foldRows +choice
assert_computable PQZcash.Hinoki.ZK.Level.halves +choice
assert_computable PQZcash.Hinoki.ZK.Level.openRow
assert_computable PQZcash.Hinoki.ZK.Level.roundRows +choice
assert_computable PQZcash.Hinoki.ZK.Level.stepWeight +choice
assert_computable PQZcash.Hinoki.ZK.Level.tab0
assert_computable PQZcash.Hinoki.ZK.Level.tailPt
assert_computable PQZcash.Hinoki.ZK.Level.tens
assert_computable PQZcash.Hinoki.ZK.Level0.Batch.next +choice
assert_computable PQZcash.Hinoki.ZK.Log.push
assert_computable PQZcash.Hinoki.ZK.Mask.Abort
assert_computable PQZcash.Hinoki.ZK.Mask.advance
assert_computable PQZcash.Hinoki.ZK.Mask.gkrClaimWeight +choice
assert_computable PQZcash.Hinoki.ZK.Mask.gkrWeight +choice
assert_computable PQZcash.Hinoki.ZK.Peel.bracket
assert_computable PQZcash.Hinoki.ZK.RankCheck.comb
assert_computable PQZcash.Hinoki.ZK.RankCheck.indepAux
assert_computable PQZcash.Hinoki.ZK.RankCheck.pivot
assert_computable PQZcash.Hinoki.ZK.RankCheck.rowOn
assert_computable PQZcash.Hinoki.ZK.Recovery.Data
assert_computable PQZcash.Hinoki.ZK.Recovery.Event +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.Profile.affineWords
assert_computable PQZcash.Hinoki.ZK.Recovery.Profile.batched
assert_computable PQZcash.Hinoki.ZK.Recovery.Profile.gateWords
assert_computable PQZcash.Hinoki.ZK.Recovery.Profile.gkrRoundWords
assert_computable PQZcash.Hinoki.ZK.Recovery.Profile.gkrWords
assert_computable PQZcash.Hinoki.ZK.Recovery.Profile.maskWords
assert_computable PQZcash.Hinoki.ZK.Recovery.Profile.products
assert_computable PQZcash.Hinoki.ZK.Recovery.VState.init
assert_computable PQZcash.Hinoki.ZK.Recovery.advance +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.asTrace +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.batchStep
assert_computable PQZcash.Hinoki.ZK.Recovery.bridgeSteps
assert_computable PQZcash.Hinoki.ZK.Recovery.childrenStep +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.dotMap +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.final +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.gateClaimStep +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.gateEtaStep +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.gateFinishStep +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.gateRoundStep +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.gkrFinishStep +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.gkrRoundStep +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.groupSteps
assert_computable PQZcash.Hinoki.ZK.Recovery.incomingOf +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.joinStep +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.layerSteps
assert_computable PQZcash.Hinoki.ZK.Recovery.openingStep +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.packedWeights +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.pallasSteps
assert_computable PQZcash.Hinoki.ZK.Recovery.productRule +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.reductionSteps
assert_computable PQZcash.Hinoki.ZK.Recovery.ringSwitchSteps
assert_computable PQZcash.Hinoki.ZK.Recovery.rootStep
assert_computable PQZcash.Hinoki.ZK.Recovery.rule +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.terminalSteps
assert_computable PQZcash.Hinoki.ZK.Recovery.traceParts +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.tripleParts +choice
assert_computable PQZcash.Hinoki.ZK.Recovery.vstep +choice
assert_computable PQZcash.Hinoki.ZK.Result.bind
assert_computable PQZcash.Hinoki.ZK.Result.map
assert_computable PQZcash.Hinoki.ZK.Result.mapAbort
assert_computable PQZcash.Hinoki.ZK.Rounds.View
assert_computable PQZcash.Hinoki.ZK.Schedule.Ev
assert_computable PQZcash.Hinoki.ZK.Schedule.Halt
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.Pad
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.Record
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.Rule
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.SimCoin
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.Stopped
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.VCoin
assert_computable PQZcash.Hinoki.ZK.Schedule.ProverTape
assert_computable PQZcash.Hinoki.ZK.Schedule.Pub
assert_computable PQZcash.Hinoki.ZK.Schedule.SimTape
assert_computable PQZcash.Hinoki.ZK.Schedule.VerifierTape
assert_computable PQZcash.Hinoki.ZK.Schedule.instInhabitedChunk
assert_computable PQZcash.Hinoki.ZK.Schedule.start
assert_computable PQZcash.Hinoki.ZK.Schedule.verdict
assert_computable PQZcash.Hinoki.ZK.SimStage
assert_computable PQZcash.Hinoki.ZK.Trace.bitLinear +choice
assert_computable PQZcash.Hinoki.ZK.Trace.packedMap +choice
assert_computable PQZcash.Hinoki.ZK.Triple.Abort
assert_computable PQZcash.Hinoki.ZK.Triple.Factors
assert_computable PQZcash.Hinoki.ZK.Xor.Abort
assert_computable PQZcash.Hinoki.ZK.Xor.Words
assert_computable PQZcash.Hinoki.ZK.histOf
assert_computable PQZcash.Hinoki.ZK.mulVecMap +choice
assert_computable PQZcash.Hinoki.ZK.pivotEmbed +choice
assert_computable PQZcash.Hinoki.ZK.pivotMatrix
assert_computable PQZcash.Hinoki.ZK.reveal +choice
assert_computable PQZcash.Hinoki.ZK.tapeEntries
assert_computable PQZcash.Hinoki.ZK.blake2s
assert_computable PQZcash.Hinoki.ZK.instFintypeRangeBlake2sOracleBlake2s +choice
assert_computable PQZcash.Oracle.ProgComp.instMonad +choice

-- Completeness, the rank part of the check (`GoodProbH2.lean`, `GoodProbH2Novel.lean`,
-- `GoodProbFinal.lean`). The first half of the rank check (H2) is bounded for all distinct level-0
-- positions. The second half (level 1) is not bounded here: the statements take a bound on it as a
-- hypothesis. For given binding points they assume that no binding point raised to `2 ^ lanes₀` is
-- an opened position.
assert_computable PQZcash.Hinoki.ZK.GoodProb.cubeEquiv
assert_axioms PQZcash.Hinoki.ZK.GoodProb.finrank_cube
assert_computable PQZcash.Hinoki.ZK.GoodProb.tailEmb +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.tailEmb_apply
assert_axioms PQZcash.Hinoki.ZK.GoodProb.tailEmb_cons_zero
assert_axioms PQZcash.Hinoki.ZK.GoodProb.tailEmb_ne_zero
assert_axioms PQZcash.Hinoki.ZK.GoodProb.evalPt_tailPt
assert_computable PQZcash.Hinoki.ZK.GoodProb.RootsFrom +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.RootsFrom.mono
assert_axioms PQZcash.Hinoki.ZK.GoodProb.RootsFrom.tail
assert_computable PQZcash.Hinoki.ZK.GoodProb.IndepP +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.indep_iff_indepP
assert_axioms PQZcash.Hinoki.ZK.GoodProb.IndepP.of_equiv
assert_axioms PQZcash.Hinoki.ZK.GoodProb.linearIndependent_pairUppers_of_static
assert_computable PQZcash.Hinoki.ZK.GoodProb.FixedIndep +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.fixedIndep_of_linearIndependent
assert_computable PQZcash.Hinoki.ZK.GoodProb.h2Count
assert_computable PQZcash.Hinoki.ZK.GoodProb.Room
assert_axioms PQZcash.Hinoki.ZK.GoodProb.indepP_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.valuesOn_injective
assert_axioms PQZcash.Hinoki.ZK.GoodProb.cube_le_span_tabUnits
assert_axioms PQZcash.Hinoki.ZK.GoodProb.check_of_indep
assert_axioms PQZcash.Hinoki.ZK.GoodProb.mem_pairUppers_of_mem_pairUpperList
assert_axioms PQZcash.Hinoki.ZK.GoodProb.nodup_nextEnum
assert_axioms PQZcash.Hinoki.ZK.GoodProb.indepLevelCheck_of_indep
assert_axioms PQZcash.Hinoki.ZK.GoodProb.RootsFrom.mono_bound
assert_axioms PQZcash.Hinoki.ZK.GoodProb.add_mul_inj
assert_axioms PQZcash.Hinoki.ZK.GoodProb.laneVal_injective
assert_axioms PQZcash.Hinoki.ZK.GoodProb.rootsFrom_of_poly
assert_computable PQZcash.Hinoki.ZK.GoodProb.midCoord
assert_axioms PQZcash.Hinoki.ZK.GoodProb.midCoord_sep
assert_computable PQZcash.Hinoki.ZK.GoodProb.midIdx +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.midIdx_injective
assert_axioms PQZcash.Hinoki.ZK.GoodProb.midIdx_lt
assert_axioms PQZcash.Hinoki.ZK.GoodProb.evalPt_shiftPoint_coord
assert_computable PQZcash.Hinoki.ZK.GoodProb.pinPt +choice
assert_computable PQZcash.Hinoki.ZK.GoodProb.deepPt₀ +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.rootsFrom_deepPt₀
assert_axioms PQZcash.Hinoki.ZK.GoodProb.cubeBlocks_le
assert_computable PQZcash.Hinoki.ZK.GoodProb.cubeTable +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.cubeTable_apply
assert_axioms PQZcash.Hinoki.ZK.GoodProb.cubeTable_mem
assert_axioms PQZcash.Hinoki.ZK.GoodProb.cubeTable_injective
assert_axioms PQZcash.Hinoki.ZK.GoodProb.le_finrank_cubeMid
assert_axioms PQZcash.Hinoki.ZK.GoodProb.evalPt_shiftPoint_cubeTable
assert_axioms PQZcash.Hinoki.ZK.GoodProb.linearIndependent_shiftPoint_cubeMid
assert_axioms PQZcash.Hinoki.ZK.GoodProb.bitsPoint_eq_sum
assert_axioms PQZcash.Hinoki.ZK.GoodProb.bitsPoint_inj
assert_axioms PQZcash.Hinoki.ZK.GoodProb.posOf_injective
assert_axioms PQZcash.Hinoki.ZK.GoodProb.cubeFinal_le_span
assert_axioms PQZcash.Hinoki.ZK.GoodProb.Room.mono_dim
assert_computable PQZcash.Hinoki.ZK.GoodProb.h2Check +choice
assert_computable PQZcash.Hinoki.ZK.GoodProb.level₁Check +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.rankCheck_eq_and
assert_axioms PQZcash.Hinoki.ZK.GoodProb.h2Check_of_h2
assert_axioms PQZcash.Hinoki.ZK.GoodProb.fixedIndep_rows
assert_axioms PQZcash.Hinoki.ZK.GoodProb.h2_fail_pins_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.h2Check_fail_pins_prob_le

-- The success-only retry theorem for a format in which the first tree's opened rows and salts are
-- absorbed into the transcript before the last chain of challenges, as in the Rust
-- (`LeavesOpen.lean`, `FiatShamirOpen.lean`, `FiatShamirOpenRoot.lean`,
-- `FiatShamirOpenBridge.lean`, `SaltSeedOpen.lean`, `Blake2sOpen.lean`, `FiatShamirOpenRun.lean`).
-- Generic in the prover. Searches enter as stop rules only: the queries of proofs of work are not
-- modelled in these files. The BLAKE2s format of `Blake2sOpen.lean` keeps one 32-byte block per
-- round and one transcript context, where the Rust samples 16 bytes per field element and uses
-- five contexts.
assert_axioms PQZcash.Hinoki.ZK.openTail_bad_prob_le
assert_axioms PQZcash.Hinoki.ZK.delayedCont₃_bad_prob_le
assert_axioms PQZcash.Hinoki.ZK.delayedLeaves₃_cache_error_bound
assert_axioms PQZcash.Hinoki.ZK.honestLoop₃_cache_error_bound
assert_axioms PQZcash.Hinoki.ZK.honestLoop₃_twoPhase_error_bound
assert_axioms PQZcash.Hinoki.ZK.run_fsOpenHybrid
assert_axioms PQZcash.Hinoki.ZK.fsOpenHybrid_retry_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.fsOpenRealGame_views_error_bound
assert_axioms PQZcash.Hinoki.ZK.openGame_views_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.openForget_views_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.fiatShamir_open_forget_error_bound
assert_axioms PQZcash.Hinoki.ZK.fsOpenSimGame_exhaust_prob_le
assert_axioms PQZcash.Hinoki.ZK.treeStages_fail_le_of_clean
assert_axioms PQZcash.Hinoki.ZK.openStage_open_fail_prob_le
assert_axioms PQZcash.Hinoki.ZK.fsPass₃_fail_le_of_clean
assert_axioms PQZcash.Hinoki.ZK.openPassFail_of_root
assert_axioms PQZcash.Hinoki.ZK.openStage_junkHit_le
assert_axioms PQZcash.Hinoki.ZK.fsJunk₃_junkHit_le_of_clean
assert_axioms PQZcash.Hinoki.ZK.openJunkGuess_of_root
assert_axioms PQZcash.Hinoki.ZK.cutTape_eq_or
assert_axioms PQZcash.Hinoki.ZK.lift_honestLoop₃_eq_retryLoop
assert_axioms PQZcash.Hinoki.ZK.honestLoop₃_twoPhase_eq_uniformSaltGame
assert_axioms PQZcash.Hinoki.ZK.fsOpenSeededGame_error_bound
assert_axioms PQZcash.Hinoki.ZK.blake2sOpenFoot_node
assert_axioms PQZcash.Hinoki.ZK.blake2sOpenFoot_transcript
assert_axioms PQZcash.Hinoki.ZK.blake2sOpenFoot_leaf
assert_axioms PQZcash.Hinoki.ZK.fsOpenSimGame_map_uniform
assert_axioms PQZcash.Hinoki.ZK.FSFormat₃
assert_axioms PQZcash.Hinoki.ZK.OpenRules
assert_axioms PQZcash.Hinoki.ZK.FSProver₃
assert_axioms PQZcash.Hinoki.ZK.Tapes₃
assert_axioms PQZcash.Hinoki.ZK.openTapes
assert_axioms PQZcash.Hinoki.ZK.OpenPassFail
assert_axioms PQZcash.Hinoki.ZK.OpenJunkGuess
assert_axioms PQZcash.Hinoki.ZK.fsOpenRealGame
assert_axioms PQZcash.Hinoki.ZK.fsOpenSimGame
assert_axioms PQZcash.Hinoki.ZK.openDraw
assert_axioms PQZcash.Hinoki.ZK.openView
assert_axioms PQZcash.Hinoki.ZK.ViewClean₃
assert_axioms PQZcash.Hinoki.ZK.OpenClean
assert_axioms PQZcash.Hinoki.ZK.fsOpenSeededGame
assert_axioms PQZcash.Hinoki.ZK.Blake2sView₃
assert_axioms PQZcash.Hinoki.ZK.Blake2sProof₃
assert_axioms PQZcash.Hinoki.ZK.blake2sOpenBound
assert_axioms PQZcash.Hinoki.ZK.Choose₃
assert_axioms PQZcash.Hinoki.ZK.fsOpenRunGame
assert_computable PQZcash.Hinoki.ZK.honestTry₃ +choice
assert_computable PQZcash.Hinoki.ZK.honestLoop₃ +choice
assert_computable PQZcash.Hinoki.ZK.delayedTry₃ +choice
assert_computable PQZcash.Hinoki.ZK.delayedLoop₃ +choice
assert_computable PQZcash.Hinoki.ZK.chainStage +choice
assert_computable PQZcash.Hinoki.ZK.OpenRules.cut₁
assert_computable PQZcash.Hinoki.ZK.OpenRules.cut₂
assert_computable PQZcash.Hinoki.ZK.OpenRules.cut₃
assert_computable PQZcash.Hinoki.ZK.OpenRules.stopOf
assert_computable PQZcash.Hinoki.ZK.FSFormat₃.tape₃ +choice
assert_computable PQZcash.Hinoki.ZK.fsOpenChoose₁ +choice
assert_computable PQZcash.Hinoki.ZK.fsOpenChoose₂ +choice
assert_computable PQZcash.Hinoki.ZK.fsOpenChoose₃ +choice
assert_computable PQZcash.Hinoki.ZK.openViewOf +choice
assert_computable PQZcash.Hinoki.ZK.openStage +choice
assert_computable PQZcash.Hinoki.ZK.fsPass₃ +choice
assert_computable PQZcash.Hinoki.ZK.fsJunk₃ +choice
assert_computable PQZcash.Hinoki.ZK.fsStopSim₃ +choice
assert_computable PQZcash.Hinoki.ZK.fsForgetSim₃ +choice
assert_computable PQZcash.Hinoki.ZK.fsFootprint₃
assert_computable PQZcash.Hinoki.ZK.fsOpenHybrid +choice
assert_computable PQZcash.Hinoki.ZK.openingEntries +choice
assert_computable PQZcash.Hinoki.ZK.firstOpening +choice
assert_computable PQZcash.Hinoki.ZK.blake2sFormat₃ +choice
assert_computable PQZcash.Hinoki.ZK.openHist +choice
assert_computable PQZcash.Hinoki.ZK.blake2sProver₃ +choice
assert_computable PQZcash.Hinoki.ZK.blake2sOpenFoot
assert_computable PQZcash.Hinoki.ZK.fsOpenSimProg +choice

-- The hashed prover of a game in rounds over the format that absorbs the first tree's opening
-- before the last chain of challenges (`FiatShamirOpenRounds.lean`, `Blake2sOpenBridge.lean`,
-- `RecoveryRomOpen.lean`, `Blake2sOpenLayout.lean`): the interactive input of the retry theorem
-- from the interleaved game, and the positions of the first opening for a row code.
assert_axioms PQZcash.Hinoki.ZK.stageView_view
assert_axioms PQZcash.Hinoki.ZK.stageView_view_append
assert_axioms PQZcash.Hinoki.ZK.forget_openViewOf_rounds
assert_axioms PQZcash.Hinoki.ZK.openView_forget_eq_interleaved_of_view
assert_axioms PQZcash.Hinoki.ZK.hint₃_of_interleaved_of_view
assert_axioms PQZcash.Hinoki.ZK.msgsFrom_headMsg_of_ne
assert_axioms PQZcash.Hinoki.ZK.msgsFrom_headMsg
assert_axioms PQZcash.Hinoki.ZK.length_headMsg_lt
assert_axioms PQZcash.Hinoki.ZK.Blake2sView₃.mk_congr
assert_axioms PQZcash.Hinoki.ZK.blake2sRoundsProver₃_view
assert_axioms PQZcash.Hinoki.ZK.blake2sRoundsProver₃_forget_view
assert_axioms PQZcash.Hinoki.ZK.Layout₃
assert_computable PQZcash.Hinoki.ZK.Rounds.Prover.openRules
assert_computable PQZcash.Hinoki.ZK.stageView
assert_computable PQZcash.Hinoki.ZK.headMap
assert_computable PQZcash.Hinoki.ZK.headMsg
assert_computable PQZcash.Hinoki.ZK.blake2sStageView +choice
assert_computable PQZcash.Hinoki.ZK.blake2sRoundsProver₃ +choice
assert_computable PQZcash.Hinoki.ZK.blake2sLayoutFormat₃ +choice

-- Transcript layouts given by rules, the hop to salts derived from one seed per tree, and the parts
-- of the retry theorem with proof-of-work searches for the format with an early opening
-- (`Blake2sChains.lean`, `Blake2sChainsBridge.lean`, `SaltSeedBlake2s.lean`, `OpenWork.lean`,
-- `Blake2sOpenWork.lean`). The keyed stream of the salts is a random oracle of the key and the
-- block index, one block of 32 bytes for each salt, and both seeds are drawn at the start of an
-- attempt, where the Rust draws the second at the second commitment. The list of search
-- widths is read from the Rust, not derived.
assert_axioms PQZcash.Hinoki.ZK.blake2s_seeded_open_error_bound
assert_axioms PQZcash.Hinoki.ZK.searchSeed_hit_prob_le
assert_axioms PQZcash.Hinoki.ZK.msgsFrom_snoc
assert_axioms PQZcash.Hinoki.ZK.mem_msgsFrom
assert_axioms PQZcash.Hinoki.ZK.ruleInputs_msgsFrom
assert_axioms PQZcash.Hinoki.ZK.Short.append
assert_axioms PQZcash.Hinoki.ZK.Short.cons
assert_axioms PQZcash.Hinoki.ZK.short_absorbs
assert_axioms PQZcash.Hinoki.ZK.short_digest
assert_axioms PQZcash.Hinoki.ZK.rootAt_sampleQuery
assert_axioms PQZcash.Hinoki.ZK.length_linkContext
assert_axioms PQZcash.Hinoki.ZK.map_uniform_fst
assert_axioms PQZcash.Hinoki.ZK.map_uniform_comp_injective
assert_axioms PQZcash.Hinoki.ZK.blake2sSaltExpand_ofFn
assert_axioms PQZcash.Hinoki.ZK.blake2sSaltExpand_uniform
assert_axioms PQZcash.Hinoki.ZK.chainInputs_disjoint
assert_axioms PQZcash.Hinoki.ZK.viewClean₃_of_shape
assert_axioms PQZcash.Hinoki.ZK.openClean_of_shape
assert_axioms PQZcash.Hinoki.ZK.overflowBound_eq_sum
assert_axioms PQZcash.Hinoki.ZK.blake2s_workReject_pow_le
assert_axioms PQZcash.Hinoki.ZK.Rules₃
assert_axioms PQZcash.Hinoki.ZK.Short
assert_axioms PQZcash.Hinoki.ZK.blake2sSaltSeedBound
assert_axioms PQZcash.Hinoki.ZK.OpenShape
assert_axioms PQZcash.Hinoki.ZK.blake2sOpenWorkBound
assert_computable PQZcash.Hinoki.ZK.ruleInputs
assert_computable PQZcash.Hinoki.ZK.Rules₃.layout +choice
assert_computable PQZcash.Hinoki.ZK.rulesProver₃ +choice
assert_computable PQZcash.Hinoki.ZK.absorbs
assert_computable PQZcash.Hinoki.ZK.rootAt
assert_computable PQZcash.Hinoki.ZK.linkContext
assert_computable PQZcash.Hinoki.ZK.rulesRoundsProver₃ +choice
assert_computable PQZcash.Hinoki.ZK.saltBlocks
assert_computable PQZcash.Hinoki.ZK.streamSalt
assert_computable PQZcash.Hinoki.ZK.blake2sSaltExpand
assert_computable PQZcash.Hinoki.ZK.workSteps
assert_computable PQZcash.Hinoki.ZK.hinokiCompactBits

-- Completeness, the level-1 half of the rank check, the header events and the assembled bound
-- (`GoodProbExtra.lean`, `GoodProbHeader.lean`, `GoodProbAssembled.lean`, `GoodProbLevel.lean`,
-- `GoodProbLevelStep.lean`, `GoodProbLevelBound.lean`, `GoodProbLevelNovel.lean`,
-- `GoodProbLevelRecovery.lean`, `GoodProbDecoder.lean`). The level-1 half is bounded given
-- `CoinFree`, a statement about the basis and the opened positions with no coin in it. That it
-- holds for the pruned singles outside an explicit set of positions (`CoinFreeIndepPruned`,
-- `PruneComplete.lean`) is not proved: it is supported by a numerical search only. The assembled
-- bounds also assume that the binding points are uniform under the header law (`hzlaw`) and that
-- the decoder's coins are within `δ` of the model law (`hdec`).
assert_computable PQZcash.Hinoki.ZK.GoodProb.supCount +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.supCount_insert_eq
assert_axioms PQZcash.Hinoki.ZK.GoodProb.supCount_insert_mul
assert_axioms PQZcash.Hinoki.ZK.GoodProb.supCount_mul_pow_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.posLaw_subset_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.posLaw_card_inter_ge_le
assert_computable PQZcash.Hinoki.ZK.GoodProb.posBlock +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.mem_posBlock
assert_axioms PQZcash.Hinoki.ZK.GoodProb.card_posBlock_le
assert_computable PQZcash.Hinoki.ZK.GoodProb.lev1Count +choice
assert_computable PQZcash.Hinoki.ZK.GoodProb.lev0Count +choice
assert_computable PQZcash.Hinoki.ZK.GoodProb.wide +choice
assert_computable PQZcash.Hinoki.ZK.GoodProb.extraWide +choice
assert_axioms PQZcash.Hinoki.ZK.GoodProb.patternLaw_block_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.wideBound
assert_axioms PQZcash.Hinoki.ZK.GoodProb.wide_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.extraWide_prob_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.wideBoundReal
assert_axioms PQZcash.Hinoki.ZK.GoodProb.wideTerm_ofReal
assert_axioms PQZcash.Hinoki.ZK.GoodProb.wideBoundReal_nonneg
assert_axioms PQZcash.Hinoki.ZK.GoodProb.wideBound_ofReal
assert_axioms PQZcash.Hinoki.ZK.GoodProb.recovery_wideBoundReal_sum_le
assert_axioms PQZcash.Hinoki.ZK.GoodProb.recovery_extraWide_prob_le

-- One round per squeeze and the loop that draws query positions, for the format with an early
-- opening, and the hashed prover, the simulator and the interactive statement for Recovery over
-- them (`SqueezeRounds.lean`, `PositionsLoop.lean`, `PositionsLoopLaw.lean`,
-- `PositionsLoopSqueeze.lean`, `RecoveryRomSqueeze.lean`). The decoder is abstract here. The loops
-- have a cap, which the Rust's do not; the probability of reaching it is not bounded here. The
-- prover's state holds uniform blocks for the rounds a loop does not reach. The simulator draws one
-- wide challenge per round. The interactive error is 0 because the coin laws are those of decoded
-- uniform blocks.
assert_axioms PQZcash.Hinoki.ZK.Rounds.atStart_zero
assert_axioms PQZcash.Hinoki.ZK.Rounds.atStart_append
assert_axioms PQZcash.Hinoki.ZK.Rounds.atStart_cons_of_lt
assert_axioms PQZcash.Hinoki.ZK.Rounds.regroup_of_lt
assert_axioms PQZcash.Hinoki.ZK.Rounds.regroup_cons_append
assert_axioms PQZcash.Hinoki.ZK.Rounds.regroup_append
assert_axioms PQZcash.Hinoki.ZK.Rounds.regroup_append₃
assert_axioms PQZcash.Hinoki.ZK.Rounds.regroup_take_prefix
assert_axioms PQZcash.Hinoki.ZK.Rounds.take_ofFn_fill
assert_axioms PQZcash.Hinoki.ZK.Rounds.swapHead_involutive
assert_axioms PQZcash.Hinoki.ZK.Rounds.fill_ofFn
assert_axioms PQZcash.Hinoki.ZK.Rounds.fill_uniform
assert_axioms PQZcash.Hinoki.ZK.Rounds.regroup_uniform
assert_axioms PQZcash.Hinoki.ZK.Rounds.headed_map_unflag
assert_axioms PQZcash.Hinoki.ZK.Rounds.splitRounds_map_unflag
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.rounds_congr
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.squeeze_rounds
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.squeezeL_rounds_mid
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.squeezeL_rounds
assert_axioms PQZcash.Hinoki.ZK.Rounds.length_regroup
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.interleaved_passed_of_length
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.squeeze_view
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.squeeze_flagStop_eq_false
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.squeeze_passed_of_view
assert_axioms PQZcash.Hinoki.ZK.Rounds.Prover.squeeze_successOnly_hvzk_error_bound
assert_axioms PQZcash.Hinoki.ZK.cutTape_running
assert_axioms PQZcash.Hinoki.ZK.cutTape_prefix
assert_axioms PQZcash.Hinoki.ZK.take_append_drop_of_prefix
assert_axioms PQZcash.Hinoki.ZK.cutTape_eq_take
assert_axioms PQZcash.Hinoki.ZK.cutTape_or_of_left
assert_axioms PQZcash.Hinoki.ZK.cutTape_or_of_right
assert_axioms PQZcash.Hinoki.ZK.ofFn_mixAt
assert_axioms PQZcash.Hinoki.ZK.take_ofFn_congr
assert_axioms PQZcash.Hinoki.ZK.cutLen_le
assert_axioms PQZcash.Hinoki.ZK.cutTape_ofFn
assert_axioms PQZcash.Hinoki.ZK.cutLen_congr
assert_axioms PQZcash.Hinoki.ZK.completeTape_of_prefix
assert_axioms PQZcash.Hinoki.ZK.completeTape_cutTape
assert_axioms PQZcash.Hinoki.ZK.cutTape_completeTape
assert_axioms PQZcash.Hinoki.ZK.forget_cut_loop
assert_axioms PQZcash.Hinoki.ZK.forgetView_map_congr
assert_axioms PQZcash.Hinoki.ZK.swapTail_involutive
assert_axioms PQZcash.Hinoki.ZK.mixAt_uniform
assert_axioms PQZcash.Hinoki.ZK.bind_mixAt_uniform
assert_axioms PQZcash.Hinoki.ZK.map_mixAt_uniform
assert_axioms PQZcash.Hinoki.ZK.loopTapes_map
assert_axioms PQZcash.Hinoki.ZK.compressView_eq_trim
assert_axioms PQZcash.Hinoki.ZK.msgsFrom_append_take
assert_axioms PQZcash.Hinoki.ZK.loopProver₃_view
assert_axioms PQZcash.Hinoki.ZK.forget_openViewOf_loop
assert_axioms PQZcash.Hinoki.ZK.loopState
assert_axioms PQZcash.Hinoki.ZK.openView_loop_forget_eq
assert_axioms PQZcash.Hinoki.ZK.PositionsLoop.card_toFinset_le_of_running
assert_axioms PQZcash.Hinoki.ZK.PositionsLoop.loopSet_card
assert_axioms PQZcash.Hinoki.ZK.PositionsLoop.toFinset_map
assert_axioms PQZcash.Hinoki.ZK.PositionsLoop.posStop_map
assert_axioms PQZcash.Hinoki.ZK.PositionsLoop.cutTape_map
assert_axioms PQZcash.Hinoki.ZK.PositionsLoop.loopSet_map
assert_axioms PQZcash.Hinoki.ZK.PositionsLoop.map_apply_of_injective
assert_axioms PQZcash.Hinoki.ZK.PositionsLoop.exists_perm_image_eq
assert_axioms PQZcash.Hinoki.ZK.PositionsLoop.loopLaw
assert_axioms PQZcash.Hinoki.ZK.PositionsLoop.loopLaw_map_perm
assert_axioms PQZcash.Hinoki.ZK.PositionsLoop.loopLaw_apply_eq
assert_axioms PQZcash.Hinoki.ZK.PositionsLoop.loopLaw_apply_eq_zero
assert_axioms PQZcash.Hinoki.ZK.PositionsLoop.loopLaw_apply_mul_choose
assert_axioms PQZcash.Hinoki.ZK.stageView_splitView_unflag
assert_computable PQZcash.Hinoki.ZK.Rounds.fill
assert_computable PQZcash.Hinoki.ZK.Rounds.regroup
assert_computable PQZcash.Hinoki.ZK.Rounds.atStart
assert_computable PQZcash.Hinoki.ZK.Rounds.swapHead
assert_computable PQZcash.Hinoki.ZK.Rounds.headed
assert_computable PQZcash.Hinoki.ZK.Rounds.splitRounds
assert_computable PQZcash.Hinoki.ZK.Rounds.splitView
assert_computable PQZcash.Hinoki.ZK.Rounds.unflag
assert_computable PQZcash.Hinoki.ZK.Rounds.flagStop
assert_computable PQZcash.Hinoki.ZK.Rounds.Prover.squeezeL
assert_computable PQZcash.Hinoki.ZK.Rounds.Prover.squeeze
assert_computable PQZcash.Hinoki.ZK.mixAt
assert_computable PQZcash.Hinoki.ZK.cutLen
assert_computable PQZcash.Hinoki.ZK.completeTape
assert_computable PQZcash.Hinoki.ZK.swapTail
assert_computable PQZcash.Hinoki.ZK.Blake2sView₃.trim +choice
assert_computable PQZcash.Hinoki.ZK.compressView +choice
assert_computable PQZcash.Hinoki.ZK.loopProver₃ +choice
assert_computable PQZcash.Hinoki.ZK.loopRules
assert_computable PQZcash.Hinoki.ZK.PositionsLoop.posStop +choice
assert_computable PQZcash.Hinoki.ZK.PositionsLoop.loopSet +choice
assert_computable PQZcash.Hinoki.ZK.PositionsLoop.stageStop +choice

-- The hashed prover of Recovery with one round per squeeze and the loop for positions, in the
-- format of any rules (`RecoveryRomFullLoop.lean`, `RecoveryRomFull.lean`), and the queries of a
-- stage with proof-of-work searches (`OpenWorkLayout.lean`).
assert_computable PQZcash.Hinoki.ZK.rulesLoopProver₃ +choice
assert_axioms PQZcash.Hinoki.ZK.wrun_len
assert_axioms PQZcash.Hinoki.ZK.mainQuery_ne
assert_axioms PQZcash.Hinoki.ZK.rootAt_digestQuery
assert_axioms PQZcash.Hinoki.ZK.rootAt_mainQuery

-- The decoder of the opening in the Rust's slot order and its laws (`LoopCap.lean`,
-- `BlockField.lean`, `RustDecoder.lean`, `RecoveryRomRust.lean`, `RustDecoderLaw.lean`,
-- `RustDecoderBias.lean`, `ShadowUnread.lean`). The decoder follows a reading of the Rust. The
-- loops for positions have a cap, which the Rust's do not; at the cap of 64 turns of Recovery it is
-- reached with probability at most 2^-280 + 2^-380. The reading of an Fq2 coin and the header are
-- parameters, and a fingerprint prime is an untested candidate. The completeness bounds are
-- conditional on the binding points being uniform on header blocks, and those named `_indep_` on
-- `CoinFreeIndepPruned`.
assert_computable PQZcash.Hinoki.ZK.BlockField.leNat +choice
assert_computable PQZcash.Hinoki.ZK.BlockField.byteEquiv
assert_computable PQZcash.Hinoki.ZK.BlockField.leEquiv +choice
assert_axioms PQZcash.Hinoki.ZK.BlockField.leEquiv_val
assert_axioms PQZcash.Hinoki.ZK.BlockField.leNat_lt
assert_computable PQZcash.Hinoki.ZK.BlockField.blockEquiv +choice
assert_computable PQZcash.Hinoki.ZK.BlockField.firstBytes
assert_axioms PQZcash.Hinoki.ZK.BlockField.map_firstBytes
assert_computable PQZcash.Hinoki.ZK.BlockField.leFin +choice
assert_axioms PQZcash.Hinoki.ZK.BlockField.map_leFin
assert_computable PQZcash.Hinoki.ZK.BlockField.f128OfBlock +choice
assert_computable PQZcash.Hinoki.ZK.BlockField.f128Equiv
assert_axioms PQZcash.Hinoki.ZK.BlockField.f128OfBlock_eq
assert_axioms PQZcash.Hinoki.ZK.BlockField.map_f128OfBlock
assert_computable PQZcash.Hinoki.ZK.BlockField.posOfBlock +choice
assert_axioms PQZcash.Hinoki.ZK.BlockField.map_posOfBlock
assert_axioms PQZcash.Hinoki.ZK.BlockField.bytes64
assert_computable PQZcash.Hinoki.ZK.BlockField.pairEquiv +choice
assert_computable PQZcash.Hinoki.ZK.BlockField.pallasOfBlocks +choice
assert_axioms PQZcash.Hinoki.ZK.BlockField.pairEquiv_val
assert_axioms PQZcash.Hinoki.ZK.BlockField.map_pallasOfBlocks

-- Instances with the decoder in the Rust's slot order, and the reduction that removes the shadow
-- blocks from the prover's state (`NovelCheckMini.lean`, `RecoveryRomRustPass.lean`,
-- `RecoveryRomFullRust.lean`, `ShadowFree.lean`, `RecoveryRomFullPallasMini.lean`). The instances
-- are consistency checks at a miniature. They show that one simulated interactive attempt passes
-- with nonzero probability (`romFailProb < 1`, no value proved here), and that the simulator
-- returns a view for some randomness. In them the trees have two rows and both are opened, the
-- binding points are constants, the binary circuit has no gate in the Pallas instance (so `hgates`
-- holds trivially), and the passing challenges are shown to exist and are not exhibited. The check
-- of the miniature is the pruned check with the reject of a zero among its 20 coins of `H0`.
-- `fsOpenSeededGame_shadow_free` takes `SameRuns` as a hypothesis; it is proved for the Recovery
-- prover with searches in `ShadowFreeWork.lean`.
assert_axioms PQZcash.Hinoki.ZK.Post
assert_axioms PQZcash.Hinoki.ZK.Post.mono
assert_axioms PQZcash.Hinoki.ZK.Post.bind
assert_axioms PQZcash.Hinoki.ZK.bind_congr_of_post
assert_axioms PQZcash.Hinoki.ZK.post_true
assert_axioms PQZcash.Hinoki.ZK.Unstopped
assert_axioms PQZcash.Hinoki.ZK.unstopped_nil
assert_axioms PQZcash.Hinoki.ZK.Unstopped.snoc
assert_axioms PQZcash.Hinoki.ZK.fsRoundsHalt_post
assert_axioms PQZcash.Hinoki.ZK.fsRoundsHalt_congr
assert_axioms PQZcash.Hinoki.ZK.OpenRules.End₁
assert_axioms PQZcash.Hinoki.ZK.OpenRules.Reach₁
assert_axioms PQZcash.Hinoki.ZK.OpenRules.End₂
assert_axioms PQZcash.Hinoki.ZK.OpenRules.Reach₂
assert_axioms PQZcash.Hinoki.ZK.OpenRules.End₃
assert_axioms PQZcash.Hinoki.ZK.SameRuns
assert_axioms PQZcash.Hinoki.ZK.fsOpenChoose₁_congr
assert_axioms PQZcash.Hinoki.ZK.fsOpenChoose₁_post
assert_axioms PQZcash.Hinoki.ZK.fsOpenChoose₂_congr
assert_axioms PQZcash.Hinoki.ZK.fsOpenChoose₂_post
assert_axioms PQZcash.Hinoki.ZK.fsOpenChoose₃_congr
assert_axioms PQZcash.Hinoki.ZK.honestTry₃_congr
assert_axioms PQZcash.Hinoki.ZK.loopState_map_const
assert_axioms PQZcash.Hinoki.ZK.fsOpenSeededGame_congr
assert_axioms PQZcash.Hinoki.ZK.fsOpenSeededGame_shadow_free

-- Proof-of-work searches in the random-oracle statement for Recovery (`SearchTape.lean`,
-- `SearchTapeOverflow.lean`, `OpenWorkRounds.lean`, `RecoveryRomWork.lean`, `OpenWorkChains.lean`,
-- `SearchTapeComplete.lean`, `RecoveryRomWorkComplete.lean`). The statement for a layout by rules
-- (`recovery_model_rom_shape_work_run_successOnly_finite_security`) is conditional on `OpenShape`,
-- which the next block proves for a layout with several chains. Each search has a cap in the model;
-- 58 of the Rust's 414 sites have none. The list of sites is a hypothesis on the schedules, read
-- from the Rust and not derived in Lean. The games with and without the model cap are not proved
-- close. A step of a schedule has lead blocks before its block of a `coin` round or its seed: the
-- digest and the root of a squeeze. The prover's message and the stop rule of the prover without
-- searches are read at the first round of a `coin` step (`gateDue`).
assert_computable PQZcash.Hinoki.ZK.gateDue
assert_computable PQZcash.Hinoki.ZK.inCoin
assert_axioms PQZcash.Hinoki.ZK.gateDue_or_inCoin_of_coinDue
assert_axioms PQZcash.Hinoki.ZK.inCoin_step
assert_axioms PQZcash.Hinoki.ZK.weaveFrom_gate_nil
assert_axioms PQZcash.Hinoki.ZK.weaveFrom_lead
assert_axioms PQZcash.Hinoki.ZK.inCoin_of_stageOk
assert_axioms PQZcash.Hinoki.ZK.wrun_snoc
assert_axioms PQZcash.Hinoki.ZK.mergeTapes_tapeLaw
assert_axioms PQZcash.Hinoki.ZK.map_mergeTapes_uniform
assert_axioms PQZcash.Hinoki.ZK.openTapes_merge_map
assert_axioms PQZcash.Hinoki.ZK.coinsOf_weave_of_stageOk
assert_axioms PQZcash.Hinoki.ZK.cutTape_merge_eq_weave
assert_computable PQZcash.Hinoki.ZK.mergeTapes +choice
assert_computable PQZcash.Hinoki.ZK.coinsOf
assert_computable PQZcash.Hinoki.ZK.weave +choice
assert_computable PQZcash.Hinoki.ZK.stageOk
assert_computable PQZcash.Hinoki.ZK.stopWith
assert_axioms PQZcash.Hinoki.ZK.pred_pow_mul_two_le
assert_axioms PQZcash.Hinoki.ZK.workReject_pow_le_of_accept
assert_axioms PQZcash.Hinoki.ZK.workReject_pow_mul_le
assert_axioms PQZcash.Hinoki.ZK.blake2s_work_modelCap_prob_le
assert_axioms PQZcash.Hinoki.ZK.circuit_workAccept
assert_axioms PQZcash.Hinoki.ZK.circuit_work_modelCap_prob_le
assert_axioms PQZcash.Hinoki.ZK.hinoki_compact_sum_le
assert_axioms PQZcash.Hinoki.ZK.hinoki_overflow_prob_le
assert_computable PQZcash.Hinoki.ZK.circuitWorkOk
assert_computable PQZcash.Hinoki.ZK.hinokiSites
assert_axioms PQZcash.Hinoki.ZK.msgsFrom_workMsg
assert_axioms PQZcash.Hinoki.ZK.weaveProver₃_view
assert_axioms PQZcash.Hinoki.ZK.forget_weave_core
assert_axioms PQZcash.Hinoki.ZK.forget_openViewOf_weave
assert_axioms PQZcash.Hinoki.ZK.openView_weave_forget_eq
assert_axioms PQZcash.Hinoki.ZK.hint_weave
assert_computable PQZcash.Hinoki.ZK.weaveProver₃ +choice
assert_computable PQZcash.Hinoki.ZK.weaveRules
assert_computable PQZcash.Hinoki.ZK.weaveOf +choice
assert_computable PQZcash.Hinoki.ZK.weaveView +choice
assert_computable PQZcash.Hinoki.ZK.weaveSim +choice
assert_computable PQZcash.Hinoki.ZK.workGood +choice
assert_axioms PQZcash.Hinoki.ZK.wrun_sound
assert_axioms PQZcash.Hinoki.ZK.coinsOf_length_add
assert_axioms PQZcash.Hinoki.ZK.weaveFrom_end
assert_axioms PQZcash.Hinoki.ZK.stageOk_weave_of_alive
assert_axioms PQZcash.Hinoki.ZK.WState.dead_prob_le_pot
assert_axioms PQZcash.Hinoki.ZK.WState.pot_step_coin
assert_axioms PQZcash.Hinoki.ZK.weaveFrom_dead_prob_le
assert_axioms PQZcash.Hinoki.ZK.weave_dead_prob_le
assert_axioms PQZcash.Hinoki.ZK.openTapes_union_prob_le
assert_axioms PQZcash.Hinoki.ZK.bind_none_prob_le
assert_axioms PQZcash.Hinoki.ZK.weaveView_ne_none_of_alive
assert_axioms PQZcash.Hinoki.ZK.weaveView_none_prob_le
assert_axioms PQZcash.Hinoki.ZK.weaveSim_fail_prob_le
assert_computable PQZcash.Hinoki.ZK.searchBlocks
assert_computable PQZcash.Hinoki.ZK.coinCount

-- Proof-of-work searches over the transcript chains, and the assembled random-oracle statement for
-- Recovery with searches (`WorkChains.lean`, `WorkChainsShape.lean`, `RecoveryRomFullWork.lean`,
-- `RecoveryRomFullWorkPallas.lean`, `RecoveryRomFullWorkMini.lean`,
-- `RecoveryRomFullWorkPallasMini.lean`). The shape condition is proved for a chain layout with
-- searches in both formats, so the statement over chains is no longer conditional on it. Every
-- search has a cap and each stage a fixed number of search blocks; the Rust has no cap at 58
-- sites. The schedules, tests, caps, bits and the assignment of steps to chains are parameters,
-- and the list of the Rust's 414 sites is not a term of these files (it is `recoveryWorkChains`,
-- in `RecoverySites.lean`, pinned below). The chain headers are parameters, and the
-- witness-binding chain is in the layout once where the Rust runs it twice. The shadow blocks are
-- still in the prover's state. The instances are consistency checks at a miniature with six
-- searches: they show the simulator with searches returns a view for some randomness, not that the
-- hashed real game publishes a proof. A squeeze of a chain is the three kinds of calls of the
-- Rust: the digest of the chain, the root of the stream on the digest and the blocks of the stream
-- on the root (`seedQuery`); a later block of a stream extends the last sample of the chain
-- (`extendLast`), and the message of its round is not hashed.
assert_computable PQZcash.Hinoki.ZK.leadOf

-- The gate relation at a circuit with gates, and how often an attempt of the miniatures passes
-- (`GateData.lean`, `RealPass.lean`, `RealPassAttempt.lean`, `RealPassMini.lean`,
-- `RealPassPallasMini.lean`). For a packed bridge and a circuit that reads only bits below the
-- first pad, `GateRel` holds exactly when the circuit of every context holds on the data bits
-- (`Bridge.Packed.gateRel_iff`); it fails for a circuit that reads a pad bit. That the compiled
-- circuit of Recovery reads no pad bit is a hypothesis (`hread`), from a reading of the Rust. The
-- lower bounds for the miniatures are on the probability that one simulated attempt without
-- proof-of-work searches keeps something. The values are crude. `RealPassWork.lean`, pinned below,
-- uses them for the real game with searches.
assert_axioms PQZcash.Hinoki.ZK.RealPass.prob_add_compl
assert_axioms PQZcash.Hinoki.ZK.RealPass.prob_univ
assert_axioms PQZcash.Hinoki.ZK.RealPass.mul_le_prodLaw_prob
assert_axioms PQZcash.Hinoki.ZK.RealPass.le_prodLaw_prob_of_forall
assert_axioms PQZcash.Hinoki.ZK.RealPass.le_prodLaw_prob_of_fst
assert_axioms PQZcash.Hinoki.ZK.RealPass.one_le_publish_add
assert_axioms PQZcash.Hinoki.ZK.RealPass.NoProgram
assert_axioms PQZcash.Hinoki.ZK.RealPass.noProgram_lift
assert_axioms PQZcash.Hinoki.ZK.RealPass.NoProgram.bind
assert_axioms PQZcash.Hinoki.ZK.RealPass.noProgram_retryLoop
assert_axioms PQZcash.Hinoki.ZK.RealPass.noProgram_seededTry
assert_axioms PQZcash.Hinoki.ZK.RealPass.NoProgram.none_notMem_support_run
assert_axioms PQZcash.Hinoki.ZK.RealPass.twoPhase_none_of_noProgram
assert_axioms PQZcash.Hinoki.ZK.RealPass.bind_none_eq_zero
assert_axioms PQZcash.Hinoki.ZK.RealPass.fsOpenSeededGame_none
assert_axioms PQZcash.Hinoki.ZK.RealPass.fsOpenSimGame_exhaust_prob_le
assert_axioms PQZcash.Hinoki.ZK.RealPass.fsOpenRunGame_exhaust_prob_le
assert_axioms PQZcash.Hinoki.ZK.RealPass.fsOpenSeededGame_publish_prob_ge

-- The statements generic in the geometry (Phase A, interactive layer; `notes/generic-geometry.md`).
-- Three kinds of statement, kept apart: (1) exact hiding given the public check
-- (`KeyOpeningHiding.lean`, at `2^16`, `2^17` and the key switch `2^13`; the `_checked` forms
-- condition on `checkOf`, the pruned check without the zero-coin rule, and the `_pruned` forms take
-- the check as a parameter); (2) the probability that the pruned check without the zero-coin rule
-- fails (`KeyOpeningComplete.lean`, at `2^16` and `2^17` only: `keySwitch_not_checkRoom`
-- says the sufficient condition used here fails at the key switch); (3) nothing end to end in
-- these files: the ROM statements at these sizes are in the Phase B block below. The 2,560-word
-- pad region of the `2^17` instance is NOT decided by the designers. The sharp positional rate
-- needs `CoinFreeIndepPruned` at each size; it is a hypothesis of the `_indep_prob_le` theorems of
-- the Phase B block and of nothing in this one.
-- LayoutSFamily.lean
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.lane₀ +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.lane₁ +choice
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.lane₀_top
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.blk
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.blk_cube
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.blk_home
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.blk_lane
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.blk_block
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.padNum +choice
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.padNum_lt
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.padNum_injective
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.homeSlot +choice
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.homeSlot_injective
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.homeSlot_ne
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.placement +choice
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.cube_first
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.lowFinal_of_low
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.pad_lane
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.pad_block
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.words
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.region
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.pos +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.copy +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.data +choice
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.card_padIdx
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.card_padIdx_eq
assert_axioms PQZcash.Hinoki.ZK.LayoutS.Family.card_padIdx_le_region
-- KeyOpening.lean
assert_computable PQZcash.Hinoki.ZK.Disclosures.Geometry.recovery16
assert_computable PQZcash.Hinoki.ZK.Disclosures.Geometry.recovery17
assert_computable PQZcash.Hinoki.ZK.Disclosures.Geometry.keySwitch
assert_axioms PQZcash.Hinoki.ZK.Disclosures.Geometry.recovery16_laterCount
assert_axioms PQZcash.Hinoki.ZK.Disclosures.Geometry.recovery17_laterCount
assert_axioms PQZcash.Hinoki.ZK.Disclosures.Geometry.keySwitch_laterCount
assert_axioms PQZcash.Hinoki.ZK.LayoutS.KeyOpening
assert_computable PQZcash.Hinoki.ZK.LayoutS.KeyOpening.dataOf
assert_computable PQZcash.Hinoki.ZK.LayoutS.KeyOpening.recovery15 +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.opening +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.recovery16
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.recovery17
assert_computable PQZcash.Hinoki.ZK.LayoutS.Family.keySwitch
assert_computable PQZcash.Hinoki.ZK.LayoutS.recovery16S +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.recovery17S +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.keySwitchS +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.KeyOpening.recovery16 +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.KeyOpening.recovery17 +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.KeyOpening.keySwitch +choice
assert_axioms PQZcash.Hinoki.ZK.LayoutS.KeyOpening.recovery16_fit
assert_axioms PQZcash.Hinoki.ZK.LayoutS.KeyOpening.recovery17_fit
assert_axioms PQZcash.Hinoki.ZK.LayoutS.KeyOpening.keySwitch_fit
assert_axioms PQZcash.Hinoki.ZK.LayoutS.KeyOpening.recovery15_fit
assert_axioms PQZcash.Hinoki.ZK.LayoutS.KeyOpening.recovery16_card_padIdx
assert_axioms PQZcash.Hinoki.ZK.LayoutS.KeyOpening.recovery17_card_padIdx
assert_axioms PQZcash.Hinoki.ZK.LayoutS.KeyOpening.keySwitch_card_padIdx

-- Game.lean
assert_axioms PQZcash.Hinoki.ZK.eventClose_iff_abs
-- SearchTapeOverflow.lean
assert_computable PQZcash.Hinoki.ZK.searchSites
assert_axioms PQZcash.Hinoki.ZK.hinokiSites_eq
assert_axioms PQZcash.Hinoki.ZK.blake2s_compact_cap_prob_le
assert_axioms PQZcash.Hinoki.ZK.compact_sum_le
assert_axioms PQZcash.Hinoki.ZK.search_overflow_prob_le

/-! ## The ledger (`Ledger/Model.lean`) -/

assert_axioms PQZcash.Ledger.Model.heightsMonotone_of_heightsStep

/-! ## Effects (`Ledger/Effects.lean`) -/

assert_computable PQZcash.Ledger.Effects.positionedOutputs
assert_computable PQZcash.Ledger.Effects.blocksBefore
assert_computable PQZcash.Ledger.Effects.nonZeroSpends
assert_axioms PQZcash.Ledger.Effects.nodup_positioned
assert_axioms PQZcash.Ledger.Effects.mem_positioned_iff
assert_axioms PQZcash.Ledger.Effects.takeWhile_prefix_takeWhile
assert_axioms PQZcash.Ledger.Effects.blocksBefore_prefix_take

/-! ## Multi-pool balance integrity (`Ledger/Balance.lean`) -/

assert_computable PQZcash.Ledger.Balance.shieldedBalance
assert_computable PQZcash.Ledger.Balance.transparentBalance
assert_computable PQZcash.Ledger.Balance.issuanceTotal
assert_computable PQZcash.Ledger.Balance.removedTotal
assert_axioms PQZcash.Ledger.Balance.sum_creditsFrom_none
assert_computable PQZcash.Ledger.Balance.chainValuePoolBalance
assert_computable PQZcash.Ledger.Balance.blockEnd
assert_axioms PQZcash.Ledger.Balance.take_blockEnd
assert_axioms PQZcash.Ledger.Balance.sum_subsidy_take
assert_axioms PQZcash.Ledger.Balance.blocksBefore_eq_filter
assert_axioms PQZcash.Ledger.Balance.sum_feeDelta_blocksBefore
assert_axioms PQZcash.Ledger.Balance.sum_chainValuePoolBalances_eq_issuance
assert_axioms PQZcash.Ledger.Balance.chainValuePoolBalance_eq_shieldedBalance
assert_axioms PQZcash.Ledger.Balance.shieldedBalance_nonneg
assert_axioms PQZcash.Ledger.Balance.balanceIntegrityBefore_of_balanceSubset

/-! ## Balance-subset, from pinned spends (`Ledger/BalanceSubset.lean`) -/

assert_computable PQZcash.Ledger.BalanceSubset.collect
assert_computable PQZcash.Ledger.BalanceSubset.findRepeat
assert_computable PQZcash.Ledger.BalanceSubset.balanceSubsetOrBreak
assert_axioms PQZcash.Ledger.BalanceSubset.coe_map_le_of_injective
assert_axioms PQZcash.Ledger.BalanceSubset.coe_map_positioned_le
assert_axioms PQZcash.Ledger.BalanceSubset.injective_of_findRepeat_eq_none

/-! ## A path in a rehashed tree (`Ledger/Merkle.lean`) -/

assert_computable PQZcash.Vocabulary.RehashedTree.pathRoot
assert_computable PQZcash.Vocabulary.RehashedTree.treeRoot
assert_computable PQZcash.Ledger.Merkle.leafOrCollision +choice
assert_axioms PQZcash.Ledger.Merkle.nodePos_add
assert_axioms PQZcash.Ledger.Merkle.testBit_add
assert_axioms PQZcash.Ledger.Merkle.leafOrCollision

/-! ## Pinning a spend of the IronwoodJoinSplit (`Ledger/IronwoodJoinSplit.lean`) -/

assert_computable PQZcash.Vocabulary.IronwoodJoinSplit.NoteTuple.note +choice
assert_computable PQZcash.Vocabulary.IronwoodJoinSplit.Creation.note +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.spentTuple +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.createdTuple +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.pinOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.spentNote_cmx
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.pinOrBreak
assert_computable PQZcash.Ledger.IronwoodJoinSplit.derivedKeys +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.nullifierEqOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.commitIvk_rivk
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.nullifierEqOrBreak
assert_computable PQZcash.Ledger.IronwoodJoinSplit.actionNullifierEqOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.actionNullifierEqOrBreak

/-! ## Key binding, ported from the Ironwood formalization (`Security/KeyBinding/Basic.lean`)

The entries are the Ironwood formalization's own, for the declarations ported. -/

assert_computable PQZcash.Vocabulary.RandomOracle.CollisionUpToSign.ofOpeningBreak +choice
assert_computable PQZcash.Vocabulary.RandomOracle.CollisionUpToSign.ofBreak +choice
assert_axioms PQZcash.Security.KeyBinding.Extractor.card_ivk_ge
assert_axioms PQZcash.Security.KeyBinding.commit_scalar_pm
assert_axioms PQZcash.Security.KeyBinding.rivk_eq_finalOracle
assert_axioms PQZcash.Security.KeyBinding.sameIvk_finalOracle_pm
assert_axioms PQZcash.Security.KeyBinding.openingBreak_finalOracle_pm
assert_axioms PQZcash.Security.KeyBinding.break_finalOracle_pm
assert_axioms PQZcash.Security.KeyBinding.residual_of_finalQuery_eq
assert_axioms PQZcash.Security.KeyBinding.nk_pinned
assert_axioms PQZcash.Security.KeyBinding.ak_pinned
assert_axioms PQZcash.Security.KeyBinding.qk_or_sk_pinned
assert_axioms PQZcash.Security.KeyBinding.collision_mem_shifted_pm

/-! ## Balance-subset for the Ironwood pool (`Ledger/IronwoodPool.lean`) -/

assert_computable PQZcash.Ledger.IronwoodPool.pinSpend +choice
assert_computable PQZcash.Ledger.IronwoodPool.pinAt +choice
assert_computable PQZcash.Ledger.IronwoodPool.repeatBreak +choice
assert_computable PQZcash.Ledger.IronwoodPool.balanceSubsetOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodPool.createdBefore_eq_append
assert_axioms PQZcash.Ledger.IronwoodPool.exists_anchor
assert_axioms PQZcash.Ledger.IronwoodPool.nf_ne
assert_axioms PQZcash.Ledger.IronwoodPool.action_positioned_ne
assert_axioms PQZcash.Ledger.IronwoodPool.balanceSubsetOrBreak

/-! ## The Ironwood pool in the model's ledger (`Ledger/IronwoodBalance.lean`) -/

assert_computable PQZcash.Ledger.IronwoodBalance.balanceSubsetOrBreak +choice
assert_computable PQZcash.Ledger.IronwoodBalance.ironwoodJoinSplitBundle +choice
assert_axioms PQZcash.Ledger.IronwoodBalance.Agrees.nonZeroSpends
assert_axioms PQZcash.Ledger.IronwoodBalance.Agrees.positionedOutputs
assert_axioms PQZcash.Ledger.IronwoodBalance.balanceSubsetOrBreak
assert_axioms PQZcash.Ledger.IronwoodBalance.ironwoodJoinSplitBundle_conserves
