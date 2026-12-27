# rust-placement-s-tz.md — S′ in the Rust: the structured placement on the trailing-zero layout

What was implemented of `s-trailing-zero.md` (the design, "the note" below), file by file, and the
measurements M1–M5 of its §6, with the commands that reproduce them. It replaces, for the
trailing-zero layout, the Rust half of `rust-placement-s.md`, whose old S was built on the full
`2^n` layout.

Repository `zakura-core/common`, paths under `crates/hinoki/src/` unless they start with
`crates/`. Revisions:

* upstream `origin/main` at `9e958c4c`;
* commit 1, the zero-coin reject, the split of public aborts from failures and the retry, rebased
  at `51fd6c3e`;
* **S′ at `adc8c024`**, one commit on `51fd6c3e`, on the local branch `hinoki-zk-placement-s-tz`
  (not pushed). Title: `feat(hinoki): the structured mask placement S on the trailing-zero
  layout, selected per key, with the public check`. It is `c4710d64` amended with the fixes of a
  review (§7). The fixes change no key, frame, digest, transcript or proof, so the measurements of
  §3 and §4, taken at `c4710d64`, stand.

Marks: **[measured]** printed by a test or a probe of the real key generation; **[read]** in the
source at `adc8c024`; **[derived]** computed by hand from measured counts with the formula cited.

## 0. Summary

* S′ is selected per key by the prefix of the ladder,
  `beep-mask-pallas-compact-s[/<region>[/<floor>]]:`. Every production ladder keeps the seeded
  mixer, so no production key, digest, known answer, fixture or stored file changes: the commit
  touches only `.rs` files, and the pinned-digest, stored-proof and known-answer tests pass
  unchanged.
* The defaults of the open decisions, each local to one place in the code: D1 rule (A) (region by
  rule, 2,176 words at N=5) and the explicit `/<region>` suffix; D2 the key switch stays seeded,
  and an optional `/<floor>` suffix lets S′ at floor 59 be built and measured; D3 the flag in
  byte 2 bit 7, `R − 16` in bits 3–6, the occupied words `E` bound in the key digest and in
  `bind_policy` for S′ keys only; D4 selectable, seeded by default; R1c a refusal at key
  generation that names the condition; `into_device` refuses an S′ key.
* At the four Recovery keys, built from the real key generations, S′ fits with the members of the
  design and the data words of `9e958c4c`: (8, 8, 80) at N=2, Orchard and Sapling with region
  2,048, and (8, 9, 80) at N=5 with region 2,176. At the key switch, S′ needs the floor: without
  it R1 fails, at 49 R1c fails, at 59 it holds, tight (59 of 59).
* **M1:** 2,000 real openings (400 per key, five keys), every one passed the check and is covered:
  `rank(A·P) + 1 = rank(A|W)`, with `rank(A·P)` = `V − 6` and `rank(A|W)` = `V − 5` at the measured
  views `V`, which is the note's prediction once its views are corrected (§3).
* **M2:** 0 failures of the check in 1,002 real openings per key and in 100,000 random tapes per key
  (95% bound on the rate `3.0 · 10⁻⁵` per key).
* **M3:** the check costs 6.9–7.8 ms at the Recovery keys and 11.1 ms at the key switch with the
  native build, 40–44 ms and 61 ms with the stock build, slightly less than the old S (7.0 / 7.7 /
  10.1 ms native, 45 / 47 / 65 ms stock).
* **M4:** with region 2,048 an S′ key and the seeded key of the same circuit have the same
  occupied words, code dimensions, queries, DEEP counts, coins and views (N=2, Orchard, Sapling);
  at N=5 S′ has one final word and one view more; at the key switch (floor 59) 4 + 2 queries and
  92 views more. Every S′ proof is 32 bytes shorter in its header (no mixer seed).
* **M5** (optional, D2): 400 openings of upstream's seeded key switch, all covered; the overfull
  first round of level 1 shows as dependence (`V − 6` / `V − 5` in 399 openings, `V − 7` / `V − 6`
  in one), not as a leak.
* Numbers of the note that the data words of `9e958c4c` change are listed in §3. None of them
  changes a decision: no layout condition fails where the note says it holds.

## 1. What is implemented, by file

| File | Lines (+/−) | What |
|---|---|---|
| `pcs/beep/placement_s.rs` (new) | 631 | The placement. `Blocks { cube, home, lane_end, final_words }` (`C`, `H`, `m₁`, `F′`) with `Blocks::occupied(region, data_words, block, floor) = max(region + ⌈a/128⌉, floor)`, `has_home_slots` (the rule's test `K ≤ 120 H`), and `for_key`, which checks G1, G2, R0, R1 and R1c with integers and returns the failing condition by name; R0 cannot fail under the rule for the cube and is kept as a guard. `check_lanes` (16 and 8 lanes), `check_region` (16 to 31 whole blocks) and `regions_by_rule` (16..=31). `Layout { active, words, lanes0, lanes1, blocks }`: the message is `words = 2^n` long, the occupied words end at `end() = 128 F′`, the data are the last `active` words before `end()`, and the words from `end()` on are zero. `mask` / `mask_with` place the pads and copies, and refuse a layout that is not valid before counting its pads, `extend_weights` gives the weights on the physical words, `on_pads` (tests) the functional on the pads. Unit tests: the members of the design at the counts of the five keys, the refusals, every pad has its own home and cancels from the opening, and the masked message opens to the data. |
| `pcs/beep/public_check.rs` (new) | 716 | The pruned public check, the code of `70382ecb` unchanged except one loop written with an iterator (clippy). Its hand-built tapes moved to the S′ counts: generic tapes of 33 / 26 positions (`spread(33, 100)`, `spread(26, 50)`), the low pair `[2, 3] + spread(31, 100)` and `[0] + spread(25, 50)`, eight cosets in the coset test, and the lane-end cases at 45 and 80 blocks. |
| `pcs/beep/structured_tests.rs` (new) | 914 | The tests of §2 below, the rank test (M1) and the measurement (M2, M3). |
| `pcs/beep/mod.rs` | +365 / −51 | `enum Placement { Seeded, Structured(Blocks) }` in the policy (`serde(skip)` under the device features). `Policy::new` is the seeded constructor as before; the range and security checks moved to a private `checked`, which both constructors call. `Policy::new_structured(…, region: Option<usize>, floor: usize) -> Result<Self, &'static str>`: an explicit region in words must be whole blocks in 16..=31, checked after the lanes; without one the rule takes the least `R` from 16 whose home blocks hold every copied pad, each `R` tried with its own counts (the counts depend on `E`, which depends on `R`). `counts()` gives the queries, DEEP counts and pins as `prove_or_verify` derives them. `occupied_words()` replaces `mask_layout().message_end()` in `final_message_words` and `code_dimension` (equal to it for seeded keys). The frame sets byte 2 to `4 \| (R − 16) << 3 \| 0x80` for S′. `absorb_structured_end` absorbs `E` as a `u64` after `data_words` in `update_key_digest` and in `bind_policy`, for S′ keys only. `Binding::mixer_seed` is an `Option`; `bind` keeps upstream's `opt_f` path; `prepare_message` and `physical_weights` dispatch on the placement, and a binding of the other placement has no weights. The transcript records a tape (points, coins, positions, the level-1 weights) when the key has a check; `beep::prove` runs the check and returns `ProveError::Retryable(PublicAbort::PublicCheck)` when it fails. The verifier does not run it. |
| `pcs/commitment.rs` | +36 | `NovelBasis::factors(log, point)`, the factors whose tensor product is `NovelBasis::at`, for the check; test `basis_vectors_are_the_products_of_their_factors`. |
| `pcs/mod.rs` | +1 / −1 | `CommittedWitness::mixer_seed: Option<Seed>`. |
| `proof/proof_encoding.rs` | +13 / −2 | The seed is written if there is one and read only if `key.beep.has_mixer_seed()`: an S′ header is 72 bytes, a seeded one 104. |
| `proof/keygen.rs` | +64 / −13 | The prefix `beep-mask-pallas-compact-s`, then nothing, `/<words>` or `/<words>/<blocks>`, then `:`. Numbers in plain digits, without a sign or a leading zero; this keeps the numbers plain and does not make a key's ladder unique (`-s:` and `-s/2048:` name one key). The structured constructor's refusal is the key-generation error. |
| `proof/mod.rs` | +13 | `OpeningProfile::ladder` documents the three forms. |
| `lowmem/mod.rs` | +7 | `HinokiKey::into_device` asserts that the key has a mixer seed: a device key cannot hold the placement, and the device prover has no check. |
| `error.rs` | +5 / −6 | `PublicAbort::PublicCheck` documented as the structured placement's check; message "the public check of the structured mask placement failed". |
| `proof/tests/mod.rs` | +84 | Key-level test (§2). |
| `proof/tests/binary_circuit.rs` | +1 / −1 | Reads the seed of a seeded key. |
| `crates/orchard/…/ironwood_join_split/testing.rs` | +29 | `recovery_proves_with_the_structured_mask_placement`: the N=2 relation under `beep-mask-pallas-compact-s:6-8~14-10` proves and verifies, has the packed words of the pinned seeded key, a different digest, and each key rejects the other's proof. |

Total 2,879 insertions and 74 deletions, of which about 1,500 lines are tests.

**Differences from the plan of the note's §8.**

* The floor is not in the frame: it changes `F′` and therefore `E`, which the digest and the
  binding absorb for S′ keys. Two S′ keys that differ only in their floor have the same frame and
  different digests and binding points (tested).
* The region rule does not compute the counts once at `R = 16` and recompute once (§2.1): it
  tries each `R` from 16 with its own counts and takes the first whose home blocks hold the
  copied pads. The result is the same at the five keys; the loop does not rely on the counts
  being monotone in `E`.
* Inside `new_structured` the policy is first built with a provisional placement that holds only
  the occupied words (`cube = lane_end = 0`), because the counts read only `E`; the real blocks
  replace it once `for_key` has accepted them. The constructor then recomputes the counts and
  refuses the key if they differ from the checked ones, so a later change that made the counts
  read the blocks would refuse keys rather than build unchecked ones. Nothing outside the
  constructor sees the provisional value.
* Clippy (1.97) flagged two index loops carried from `70382ecb` (`public_check.rs` step 3 and
  `structured_tests::views`); both are written with iterators now, and the mutants below still
  die.

## 2. Tests

All in the commit; none ignored unless said.

**Placement** (`placement_s.rs`): `the_family_has_the_members_of_the_design` (the five members at
their counts, including N=5 refused at region 16 with 990 copied pads for 960 slots, key switch
refused without a floor (R1) and at floor 49 (R1c)); `a_key_outside_the_family_is_refused_by_name`;
`every_pad_has_its_own_home_and_cancels_from_the_opening`; `the_masked_message_opens_to_the_data`.

**Policy and opening** (`structured_tests.rs`):

* `the_circuits_openings_are_the_members_of_the_family`: the members, counts, views and blocks
  of the five keys from `Policy::new_structured` at their data words; the size rule at the edge
  (63,488 data words stay at `2^16`, one more goes to `2^17`); N=5 refused at region 2,048 (G2)
  and the explicit 2,176 equal to the rule; region 2,560 at N=2 gives (8, 12, 80, 262); regions
  of 2,000, 1,920 and 4,096 words refused; a key without room refused (R1); the key switch without
  a floor (R1), at floor 49 (R1c), at work 0 with floor 59 (R1c); sixteen lanes at the second
  fold refused by the lane condition, with a region by the rule and with a named one.
* `a_seeded_policy_is_what_it_was_and_differs_from_a_structured_one`: the seeded frames are
  upstream's bytes; S′ frames and digests; equal `E` and views between S′ and seeded at N=2; two
  S′ key switch keys at floors 59 and 60, with one frame, have different digests and different
  binding points. Deleting the absorb of `E` in `bind_policy` fails this test.
* `a_structured_opening_verifies_without_a_seed`.
* **`openings_of_the_two_placements_reject_each_other`, the decisive case**: a seeded key and an
  S′ key with **equal occupied words** (`E` = 7,680, 5,600 data words at `2^13`, ladder `4-7~12-10`),
  whose frames differ only in the flag. Each accepts the other's proof length, and each rejects
  the other's proof; the binding points differ.
* `a_failed_public_check_is_a_retryable_error_of_the_prover_alone`.
* `structured_openings_verify_at_the_sizes_of_the_recovery_circuit` (release only).
* `the_pads_cover_an_opening_of_the_key_switch_size` (release only): one key switch opening,
  1,274 fields, rank 1,269.
* Ignored: `the_pads_cover_every_honest_opening_that_passes_the_check` (M1),
  `measure_the_public_check` (M2, M3).

**Public check** (`public_check.rs`), the forced-tape tests of the old S with their tapes moved:
`a_generic_opening_passes_and_a_short_tape_is_no_opening`,
`a_low_pair_of_positions_passes_only_the_pruned_check`, `dependent_points_and_zero_directions_fail`,
`a_fold_that_sends_a_deep_point_to_zero_fails`, `positions_that_carry_too_many_singles_fail`,
`two_vectors_in_the_weights_fail_the_rank_of_the_last_fold`,
`reciprocal_binding_points_fail_the_rank_of_the_links`,
`a_deep_point_of_the_last_fold_at_a_batched_vector_fails`. The mutants of `rust-placement-s.md`
§16, re-run on the moved tapes (release, `pcs::beep::`):

| mutant | what it removes | tests that fail |
|---|---|---|
| M1 | step 4, the rank test of each fold | 2 (`two_vectors…`, `reciprocal_binding_points…`) |
| M2 | step 2, the nonzero deltas | 1 (`a_fold_that_sends_a_deep_point_to_zero_fails`) |
| M8 | the rank 3 of the last fold, weakened to "at least 2" | 1 (`two_vectors…`) |
| M9 | the fold's own DEEP points in step 3 | 1 (`a_deep_point_of_the_last_fold…`); also after the loop was rewritten |
| M6 | the scalar of the weights in step 4 | 0: equivalent, as before |

**Key level** (`proof/tests/mod.rs`, `the_structured_placement_has_its_own_keys_and_proofs`): four
keys of one small circuit, seeded `4-7~12-10` and S′ `/2048/59`, `/2560/59`, `/2048/60`; each
verifies only its own proof (4 × 4); the refusals of `-s:` (R1), `/2048/49` (R1c), `/2000/59`
and `/4096/59` (region), and the malformed suffixes (`-s2560:`, `-s/:`, `/2048/:`, `/2048/59/1`,
`/+2560`, `/02560`, `/2048/059`, `-t:`).

**Orchard**: `recovery_proves_with_the_structured_mask_placement` (§1).

## 3. Numbers of the note that change

The note computed its tables from the data words of `8fd5d966`. At `9e958c4c` they are js2
30,916, Orchard 34,525, Sapling 51,931 (unchanged), N=5 69,332, key switch 3,692 (unchanged)
(`key-profiles-tz.md`). The real key generations at `c4710d64` [measured] give:

| quantity | note | measured |
|---|---|---|
| N=2 `F′`, `E` | 270, 34,560 | **258, 33,024** |
| N=2 code dimensions L0 / L1 | 2,160 / 270 | **2,064 / 258** |
| N=2 queries | 33 / 26 | **32 / 25** |
| N=2 coins (`h0Count`) | 91 | **90** |
| N=2 views | 1,074 | **1,039** |
| N=2 copied pads `K`, pads | 702, 1,790 | **690, 1,778** |
| N=2 first data word `s = E − a` | 2,100 | **2,108** |
| Orchard `F′`, `E` | 302, 38,656 | **286, 36,608** |
| Orchard dimensions | 2,416 / 302 | **2,288 / 286** |
| Orchard views | 1,106 | **1,090** |
| Orchard `K`, pads | 734, 1,822 | **718, 1,806** |
| Orchard `s` | 2,075 | **2,083** |
| N=5 at region 16: `F′`, `K` | 590, 1,022 of 960 | **558, 990 of 960** (still refused, G2) |
| N=5 (`R` = 17) `F′`, `E` | 591, 75,648 | **559, 71,552** |
| N=5 dimensions | 4,728 / 591 | **4,472 / 559** |
| N=5 views | 1,399 | **1,367** |
| N=5 `K`, pads | 1,015 of 1,080, 2,111 | **983 of 1,080, 2,079** |
| N=5 `s` | 2,199 | **2,220** |
| M1 prediction, `rank(A\|W)` / `rank(A·P)` | 1,069 / 1,068 (N=2), 1,101 / 1,100 (Orchard), 1,394 / 1,393 (N=5) | **1,034 / 1,033, 1,085 / 1,084, 1,362 / 1,361** (`V − 5` / `V − 6` with the measured views) |

[derived] The N=2 margins of §2.3 at 32 / 25 queries: R0 264, 142, 84, 57 of 512, 256, 128, 64;
R1 146, 62 (R1c 78), 37 (R1c 45) of 320, 160, 80. Orchard and N=5 keep their queries, so their
margins are the note's.

Unchanged and confirmed [measured]: Sapling in every column (`F′` 422, `E` 54,016, 36 / 27, 1,281
views, 854 copied, 1,942 pads, coins 94); Orchard and N=5 queries (33 / 26) and coins (91, 93);
the DEEP counts of all keys; the N=5 region of 2,176 words; the key switch at floor 59 (`F′` 59,
`E` 7,552, dimensions 472 / 59, queries 56 / 33, coins 111, 1,274 views, `C, H, m₁` = 10, 6, 59,
344 copied, 1,672 pads); the frames of §3. The key switch is refused without a floor (R1) and at
floor 49 (R1c), as §2.3 says.

Literals of the note's §5.3 that follow from these (`laterCount`, `card PadIdx`, `h0ExtraCount`,
`h2Count · 128 F′`, `goodCount`, `coinFreeBadPruned`, the tier-2 bound) were not recomputed here;
they follow from the measured `F′`, queries and DEEP counts of the table in §4.

## 4. Measurements

Machine: AMD Ryzen 7 PRO 8840HS, 16 threads; rustc 1.97.1. "Native" is `RUSTFLAGS="-C
target-cpu=native"` (the field multiplication uses `pclmulqdq`); "stock" is `cargo test
--release`. Keys: the policies of the real key generations, which `structured_tests::named`
reproduces from the data words and ladders (`HINOKI_S_KEY` = `js2`, `orchard`, `sapling`, `js5`,
`keyswitch`; the last is `-s/2048/59:4-7~12-10`). M4 printed them from the real key generations
(§4.4) and they agree in every field.

### 4.1 M1: the rank test

`the_pads_cover_every_honest_opening_that_passes_the_check`, native, real openings with fresh pads.
The test builds every field of the view as a row on the whole `2^n`-word message, checks that
it gives the field the prover sent both on the whole message and on the occupied words alone,
then computes `rank(A·P)` and `rank(A|W)` with four random data directions.

| key | openings | passed the check | covered | fields `V` | `rank(A·P)` | `rank(A\|W)` | predicted | median time per opening |
|---|---|---|---|---|---|---|---|---|
| N=2 | 400 | 400 | **400** | 1,039 | 1,033 | 1,034 | 1,034 / 1,033 | 0.9 s |
| Orchard | 400 | 400 | **400** | 1,090 | 1,084 | 1,085 | 1,085 / 1,084 | 0.9 s |
| Sapling | 400 | 400 | **400** | 1,281 | 1,275 | 1,276 | 1,276 / 1,275 | 1.2 s |
| N=5 | 400 | 400 | **400** | 1,367 | 1,361 | 1,362 | 1,362 / 1,361 | 1.6 s |
| key switch, floor 59 | 400 | 400 | **400** | 1,274 | 1,268 | 1,269 | 1,269 / 1,268 | 1.0 s |

**No refutation.** The ranks are the same in every opening of a key, and equal the note's
prediction `rank(A|W) = V − 5` once `V` is the measured view count (the note's own numbers for
N=2, Orchard and N=5 used its views; §3). The five fields of the view more than its rank are,
as before, relations among the sent fields that hold for every message. In every opening each
field of the view equals the prover's on the whole message and on the occupied words alone, and
the tail of the message is zero.

The test is on honest openings only, and no honest opening failed the check, so the direction
"check fails" was sampled only by the forced tapes of `public_check.rs` (§2).

### 4.2 M2: the rejection rate of the check

`measure_the_public_check` and the rank test, native build. A real opening is a whole run of the
prover's `prove_or_verify` with a tape, on a fresh commitment with fresh pads; a random tape has
uniform binding points, evaluation points, coins and distinct positions, and the weights that
follow from them for one fixed claim (the law of an honest tape when the hash is a random
oracle, without the grinding). The bound is the one-sided 95% bound `3/n` for a count of zero.

| key | real openings checked | failed | random tapes | failed | 95% bound from the tapes | time of the tapes (16 threads) |
|---|---|---|---|---|---|---|
| N=2 | 1,002 | 0 | 100,000 | 0 | `3.0 · 10⁻⁵` | 183 s |
| Orchard | 1,002 | 0 | 100,000 | 0 | `3.0 · 10⁻⁵` | 197 s |
| Sapling | 1,002 | 0 | 100,000 | 0 | `3.0 · 10⁻⁵` | 207 s |
| N=5 | 1,002 | 0 | 100,000 | 0 | `3.0 · 10⁻⁵` | 325 s |
| key switch, floor 59 | 1,002 | 0 | 100,000 | 0 | `3.0 · 10⁻⁵` | 168 s |

The real openings per key are the 400 of M1, the 400 of the M2 run and the 101 + 101 of M3.
Together, 500,000 tapes and 5,010 openings without a failure.

### 4.3 M3: the cost of the check

`measure_the_public_check`, 101 real openings per key, median (least, most) in ms, run one key
after the other with no other job of this work running. The time of the check includes the two
binding points and `NovelBasis::new`; "opening" is the BEEP opening before it, with its grinding,
without the commitment or the rest of the proof. The check runs on one thread.

Native build:

| key | `n` | check | opening | check / opening |
|---|---|---|---|---|
| N=2 | 16 | **6.92** (6.10, 9.04) | 32.6 (28.3, 47.7) | 21% |
| Orchard | 16 | 7.23 (6.71, 8.84) | 33.4 (30.4, 37.5) | 22% |
| Sapling | 16 | 7.82 (7.53, 10.70) | 33.7 (30.0, 39.2) | 23% |
| N=5 | 17 | **7.62** (7.02, 9.65) | 62.1 (56.2, 92.0) | 12% |
| key switch, floor 59 | 13 | **11.12** (10.06, 15.00) | 5.5 (4.6, 7.2) | 2.0 times |

Stock build:

| key | `n` | check | opening | check / opening |
|---|---|---|---|---|
| N=2 | 16 | **40.1** (37.6, 55.9) | 146 (135, 180) | 27% |
| Orchard | 16 | 40.3 (38.9, 63.2) | 138 (127, 195) | 29% |
| Sapling | 16 | 43.9 (42.3, 55.8) | 143 (130, 177) | 31% |
| N=5 | 17 | **44.3** (40.5, 376) | 298 (258, 2,863) | 15% |
| key switch, floor 59 | 13 | **60.6** (59.3, 68.1) | 20.0 (17.9, 22.6) | 3.0 times |

The 400-opening runs of M2 (native) agree: 6.64, 6.96, 7.71, 7.79 and 10.05 ms. The largest N=5
stock values are single outliers.

Against the old S (`rust-placement-s.md` §7: native 7.03 ms at `2^16`, 7.70 at `2^17`, 10.06 at
the key switch; stock 45.3, 46.9, 64.6) the check is about as costly natively and 5–10% cheaper
in the stock build, which follows the smaller query counts. The ratio to the opening grew
because the opening is several times faster at `9e958c4c` than at the base of the old S (32.6
against 199 ms natively at `2^16`), not because the check is slower. For scale, the whole N=2 test
`zero_value_input_can_omit_membership` (key generation, one proof, one verification) takes 6.6 s
in a stock release build. At the key switch the check still costs more than the opening, as
before.

### 4.4 M4: the S′ keys against the seeded keys, from the real key generations

A temporary probe (not committed) printed the policy at key generation and the proof lengths,
in the five tests of `key-profiles-tz.md` §7, once with the four Recovery ladders switched to
`beep-mask-pallas-compact-s:6-8~14-10` and the key switch to
`beep-mask-pallas-compact-s/2048/59:4-7~12-10`, once with the production ladders. With the S′
ladders the pinned-digest checks of the N=2, N=5 and key switch keys were bypassed by the probe;
all five tests passed, and every proof had `accepts_proof_len` true.

| | N=2 | Orchard | Sapling | N=5 | key switch (floor 59) |
|---|---|---|---|---|---|
| data words | 30,916 | 34,525 | 51,931 | 69,332 | 3,692 |
| `n` | 16 | 16 | 16 | 17 | 13 |
| region, `R` | 2,048, 16 | 2,048, 16 | 2,048, 16 | 2,176, 17 | 2,048, 16 |
| occupied words `E` (seeded) | 33,024 (same) | 36,608 (same) | 54,016 (same) | 71,552 (71,424) | 7,552 (5,760) |
| final words `F′` (seeded) | 258 (same) | 286 (same) | 422 (same) | 559 (558) | 59 (45) |
| code dimensions L0 / L1 | 2,064 / 258 | 2,288 / 286 | 3,376 / 422 | 4,472 / 559 (4,464 / 558) | 472 / 59 (360 / 45) |
| queries (seeded) | 32 / 25 (same) | 33 / 26 (same) | 36 / 27 (same) | 33 / 26 (same) | 56 / 33 (52 / 31) |
| DEEP points per fold | 6,6,6,5 / 5,5,5 | 6,6,6,5 / 5,5,5 | 6,6,6,5 / 5,5,5 | 6,6,6,6 / 6,5,5 | 5,5,5,5 / 5,5,5 |
| coins (seeded) | 90 (same) | 91 (same) | 94 (same) | 93 (same) | 111 (107) |
| views `V` (seeded) | 1,039 (same) | 1,090 (same) | 1,281 (same) | 1,367 (1,366) | 1,274 (1,182) |
| `C, H, m₁` | 8, 8, 80 | 8, 8, 80 | 8, 8, 80 | 8, 9, 80 | 10, 6, 59 |
| copied pads `K` = lane-pad + block-pad | 690 = 512 + 178 | 718 = 512 + 206 | 854 = 512 + 342 | 983 = 504 + 479 | 344 = 344 + 0 |
| home slots `120 H` | 960 | 960 | 960 | 1,080 | 720 |
| pads `128 C + 8 H + K` | 1,778 | 1,806 | 1,942 | 2,079 | 1,672 |
| frame, S′ | `f0 12 84 76 03 38` | `f0 12 84 76 03 38` | `f0 12 84 76 03 38` | `f1 12 8c 76 03 38` | `ed 0d 84 54 03 37` |
| frame, seeded | `f0 12 04 76 03 38` | same | same | `f1 12 04 76 03 38` | `ed 0d 04 54 03 37` |
| fixed bytes of the opening, S′ (seeded) | 18,592 (same) | 19,472 (same) | 22,656 (same) | 23,904 (23,888) | 23,376 (21,712) |
| opening bytes, S′ | 40,352 | 41,872 | 46,208 | 47,968 | 42,384, 42,480, 42,480 |
| opening bytes, seeded | 39,808 | 41,776 | 46,368 | 48,144 | 39,344, 39,440, 39,760 |
| whole proof bytes, S′ (seeded) | — | 63,072 (63,008) | 67,542 (67,734) | — | 58,726, 58,822, 58,822 (55,718, 55,814, 56,134) |

The copied pads split as `8 (m₁ − R)` lane-pad copies and `F′ − m₁` block-pad copies [derived from
the measured blocks]. "Fixed bytes" is the part of the opening that `accepts_proof_len` fixes
[derived from the measured counts with `mod.rs`: `(V − 2) · 16 + 2 (folds + 2) · 8 + 32 +
(q₀ + q₁) · 32`]; the rest is the multiproof siblings, 32 bytes each, which vary from proof to
proof (N=2: 680 siblings in the S′ proof, 663 in the seeded one, bounds 28 to 723). So the
difference of the opening lengths at N=2, Orchard and Sapling is the siblings of the drawn
positions, not the placement. The whole proof is the opening plus a header and the rest of the
proof; the header of an S′ proof has no mixer seed, 32 bytes less (Orchard: 63,072 − 41,872 =
21,200 against 63,008 − 41,776 = 21,232). The N=2 and N=5 tests do not serialize their proofs.

### 4.5 M5: the rank test at upstream's seeded key switch

A temporary test (not committed) ran the rank test of `structured_tests` on upstream's seeded key
switch policy (`4-7~12-10`, `n` = 13, 3,692 data words, `E` = 5,760, `F′` = 45), with the seeded
weights and the pads of the mixer: 2,048 pad anchors, and at each word the mixer visits the pad
it adds with its scale. The seeded key has no public check; every opening was tested. Native
build, 400 openings:

| openings | fields `V` | `rank(A·P)` / `rank(A\|W)` | openings | covered |
|---|---|---|---|---|
| 400 | 1,182 | 1,176 / 1,177 | 399 | 399 |
| | 1,182 | 1,175 / 1,176 | 1 | 1 |

All 400 are covered. The first round of level 1, which has more functionals than dimensions at
`F′ = 45` (note §2.3), shows as dependence among the sent fields, not as a leak, in these
openings. In one opening of 400 the view had one more relation on the pads; it was covered too.
This is a measurement on honest openings, not a proof, and says nothing about the openings that
the rank test did not draw.

## 5. Build and test results

At `adc8c024`, each under `systemd-run --user --scope -q -p MemoryMax=24G`:

| command | result |
|---|---|
| `cargo +nightly fmt --all -- --check` | clean |
| `cargo check --locked -p zakura-hinoki --all-targets --features device-key,device-prover,multicore,unstable-temporary-products` | clean (only the four existing `halo2_proofs` dead-code warnings) |
| `cargo clippy --locked -p zakura-hinoki --all-targets --features device-key,device-prover,multicore,unstable-temporary-products --no-deps -- -D warnings` | clean |
| `cargo check --locked -p zakura-orchard --all-targets --features recovery-circuit,key-switch-device,test-device-key,test-rigidity` | clean |
| `cargo test --locked -p zakura-hinoki` (debug) | 261 passed, 0 failed, 5 ignored; 167.9 s of tests |
| `cargo test --locked --release -p zakura-hinoki --lib pcs::beep::` | 37 passed, 0 failed, 2 ignored; 6.1 s |
| `cargo test --locked --release -p zakura-orchard --features recovery-circuit,test-rigidity --lib recovery::` | 138 passed, 0 failed; 147.9 s of tests |
| `git diff --stat origin/main..HEAD -- ':!*.rs'` | empty |

The five ignored tests of the debug run: the two measurements above, the two release-only tests,
and upstream's `transcript::tests::time_opening_work`. The pinned and stored tests that passed
include `recovery_circuit_and_verifying_key_are_pinned`, `keys_match_the_pinned_digests`,
`stored_join_split_proof_verifies` and the two `key_matches_the_pinned_digest` of the key switch.

## 6. To reproduce

`<common>` is a checkout of `common` at `adc8c024`.

```sh
cd <common>
# the checks of §5
cargo +nightly fmt --all -- --check
cargo test --locked -p zakura-hinoki
cargo test --locked --release -p zakura-orchard --features recovery-circuit,test-rigidity --lib recovery::

# M1, M2, M3 (native); for the stock rows of M3 drop RUSTFLAGS and CARGO_TARGET_DIR
export RUSTFLAGS="-C target-cpu=native" CARGO_TARGET_DIR=target/native
for key in js2 orchard sapling js5 keyswitch; do
  HINOKI_S_KEY=$key HINOKI_S_DRAWS=400 cargo test --locked --release -p zakura-hinoki --lib -- \
    --ignored --nocapture --exact \
    pcs::beep::structured_tests::the_pads_cover_every_honest_opening_that_passes_the_check
  HINOKI_S_KEY=$key HINOKI_S_PROOFS=400 HINOKI_S_TAPES=100000 cargo test --locked --release \
    -p zakura-hinoki --lib -- --ignored --nocapture --exact \
    pcs::beep::structured_tests::measure_the_public_check
  # M3: HINOKI_S_PROOFS=101 HINOKI_S_TAPES=0, the same test, with and without the native flags
done
```

Each run was wrapped in `systemd-run --user --scope -q -p MemoryMax=24G`. The rank test needs
about 1 s per opening natively.

M4: add to `Policy` a method that prints `data_words`, `packed_log`, `occupied_words()`,
`final_message_words()`, the two code dimensions, `counts()`, `view_count()`, `frame()` and the
blocks; call it from `HinokiKey`'s policy construction in `proof/keygen.rs` for both the seeded
and the structured constructor; print the opening length with `accepts_proof_len` at the end of
`beep::prove` and the length in `to_bytes`; switch the ladders of
`crates/orchard/…/ironwood_join_split/proof/mod.rs` (`PROFILE`) and
`crates/orchard/…/key_switch/authorization.rs` (`PROFILE`) as in §4.4 and let the two
pinned-digest checks pass; then run the five tests of `key-profiles-tz.md` §7 with
`--features recovery-circuit,test-rigidity`. M5: a test that runs the rank test of
`structured_tests` with a seeded key switch policy, the seeded weights
(`physical_weights(…, Some(seed))`) and the pads of the mixer (pad anchors `0..2048`, and at each
word the mixer visits, the pad it adds with its scale).

## 7. For the reviewer

* **How the two placements reject each other.** Three things separate them, and the decisive
  test has them all at equal `E`: the frame (byte 2 bit 7), which every transcript absorbs; the
  occupied words in the key digest and `bind_policy` (S′ only); and the parse of the header (the
  seed is read only for a seeded key). Inside `beep::prove_or_verify`, `physical_weights`
  returns no weights when the binding has a seed and the key has none, or the reverse.
* **The floor is not in the frame.** It is bound through `E`. A reviewer may prefer it in the
  frame; byte 4 bits 3–7 are free (note §3).
* **The key switch at floor 59 is tight in R1c** (59 of 59 at the last round of level 1); floor
  60 passes too (the key-level test builds it). Floor 59 is what the Lean's `CheckRoomHalf` needs (note §2.3). No production
  key uses it.
* **The provisional placement** in `new_structured` (§1): the counts are taken from a policy
  whose placement holds only the occupied words. `counts()` reads nothing else; the constructor
  recomputes them with the real blocks and refuses the key if they differ.
* **Aliases.** `-s:` and `-s/2048:` give the same key at the three `2^16` keys (same frame, same
  `E`); `-s:` and `-s/2176:` at N=5. This is intended: the region is a property of the key, and
  the suffix only names it. The parser's refusal of `+` and of leading zeros keeps the numbers
  plain; it does not claim one spelling per key.
* **The check is the prover's.** The verifier does not run it; a prover that skips it loses
  only its own hiding. It is a retryable abort, and no honest opening has failed it (M2).
* **`into_device` panics** on an S′ key (an `assert!`, as in the old S), since it returns the
  device key, not a `Result`. The device key's bytes have no field for the placement
  (`serde(skip)`), so a device key is seeded by construction.
* **Test-only cost.** The tape records the sent fields (`views`) only under `cfg(test)`; in a
  normal build the tape holds the points, coins, positions and the level-1 weights of an S′ key,
  and nothing for a seeded key.
* **What M1 does not show**, as before: no honest opening failed the check, so the direction
  "check fails" is covered only by the forced tapes of `public_check.rs`; the rank test is on
  honest openings only.
