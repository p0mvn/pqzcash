import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Rounds

/-!
# The ties of the opening's rounds

For a round of the opening whose block is behind a proof of work, and for the points that bind
the second level: if the round's challenge is in its set, the log of a run is bad in the
round's class. This file puts together the class of a round
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Class.lean`) and the state that the
round's block is sampled from (`…/Opening/Rounds.lean`).

* `tiedWay hyp read parse round` is the class of a round: `workWay` for a round behind a proof
  of work, with `parse` applied to the entries before the nonce, and `blockWay` for the points
  that bind the second level.
* `tied_bad` and `pin_bad` are the ties, for an accepted exchange from the opening's header
  whose queries are queries of a computation `G`. They take the set of the round at the log
  before each query that touches the opening's transcript (`Touches`): a sample from a state
  that starts with the header, or the work for a digest, which the log has, of such a state.

## The hypothesis

The ties take `Reads p round parse`: the transcript at the round's station fixes what the
exchange read before the round. It is not proved here.

## What is proved, and what is not

Proved: the two ties, for every computation `G` and every reading of the log. Not proved:
`Reads`, and that the set of the round at the log before a touching query is the set of the
opening's step. The points of a fold and the positions of a level's queries have no tie here.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Exchange Messages Policy Round Tier Part RoundByRound exchange rounds header
  policyHeader fieldBytes)

/-! ## The opening's header -/

/-- What the header of a claim fixes, with what came before a round. -/
def fixedOf (claim : PackedClaim) (extended : List F128) (before : Messages) : Fixed :=
  ⟨claim.root, claim.mixerSeed, claim.bindingValues, claim.target, extended, before⟩

/-- **A state of the opening's transcript for a claim**: it has the opening's context, and its
history starts with the header of the claim and its extended weights. -/
def HasHeader (p : Policy) (claim : PackedClaim) (extended : List F128) (s : Transcript) :
    Prop :=
  s.context = .opening ∧ ∃ trail, s.history = (header p claim extended).map .absorbed ++ trail

/-- A message of the header has 32 bytes at most. -/
theorem length_le_of_mem_header {p : Policy} {claim : PackedClaim} {extended : List F128}
    {message : List UInt8} (h : message ∈ header p claim extended) : message.length ≤ 32 := by
  unfold header policyHeader at h
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at h
  rcases h with (((rfl | rfl | rfl | rfl) | rfl | rfl) | ⟨x, -, rfl⟩) | rfl <;> simp [fieldBytes]

/-- The transcript after the header is valid. -/
theorem valid_header (p : Policy) (claim : PackedClaim) (extended : List F128) :
    ((Transcript.new .opening).absorbAll (header p claim extended)).Valid := by
  intro e he
  change e ∈ [] ++ (header p claim extended).map Transcript.Entry.absorbed at he
  rw [List.nil_append] at he
  obtain ⟨message, hmessage, rfl⟩ := List.mem_map.mp he
  exact lt_of_le_of_lt (length_le_of_mem_header hmessage) (by norm_num)

/-- **A query touches the opening's transcript for a claim**, after a log: it samples from a
state that starts with the claim's header, or it is the work for a digest, which the log has,
of such a state. -/
def Touches (p : Policy) (claim : PackedClaim) (extended : List F128) (before : blake3.Log)
    (x : blake3.Query) : Prop :=
  ∃ s : Transcript, HasHeader p claim extended s
    ∧ (x = ⟨.transcript, s.sampleQuery 16⟩
      ∨ ∃ digest bits nonce,
        (⟨⟨.transcript, s.digestQuery⟩, digest⟩ : Σ x : blake3.Query, blake3.range x.1) ∈ before
          ∧ x = ⟨.transcript, Transcript.workQuery digest bits nonce⟩)

/-- A query of a block from a state with the header touches the opening's transcript. -/
theorem touches_of_inBlock {p : Policy} {claim : PackedClaim} {extended : List F128}
    {s : Transcript} (hs : HasHeader p claim extended s) {count : ℕ} {x : blake3.Query}
    (h : InBlock count s x) (before : blake3.Log) : Touches p claim extended before x := by
  obtain ⟨blocks, -, rfl⟩ := h
  obtain ⟨hcontext, trail, htrail⟩ := hs
  have hhistory := history_afterSamples s blocks
  rw [htrail, List.append_assoc] at hhistory
  exact ⟨afterSamples s blocks, ⟨(context_afterSamples s blocks).trans hcontext, _, hhistory⟩,
    Or.inl rfl⟩

/-- A query that touches a block behind a proof of work of a state with the header touches the
opening's transcript. -/
theorem touches_of_touchesWork {p : Policy} {claim : PackedClaim} {extended : List F128}
    {t : Transcript} (ht : HasHeader p claim extended t) {bits count : ℕ} {nonce : UInt64}
    {before : blake3.Log} {x : blake3.Query} (h : TouchesWork bits count before (t, nonce) x) :
    Touches p claim extended before x := by
  rcases h with h | ⟨digest, hdigest, rfl⟩
  · obtain ⟨hcontext, trail, htrail⟩ := ht
    have hhistory : (afterWork t nonce).history
        = (header p claim extended).map Transcript.Entry.absorbed
          ++ (trail ++ [.absorbed (encodeU64 nonce.toNat)]) := by
      change t.history ++ [_] = _
      rw [htrail, List.append_assoc]
    exact touches_of_inBlock (s := afterWork t nonce) ⟨hcontext, _, hhistory⟩ h before
  · exact ⟨t, ht, Or.inr ⟨digest, bits, nonce, hdigest, rfl⟩⟩

/-! ## The classes -/

/-- **The class of a round**: for a round behind a proof of work, the blocks behind a passed
work that are in the set of the state that they are sampled from, with what came before read
from the entries before the nonce. For another round, the blocks with no proof of work. -/
noncomputable def tiedWay {p : Policy} (hyp : RoundByRound p) (read : Reading p)
    (parse : Round → List Transcript.Entry → Messages) (round : Round) : Way :=
  open Classical in
  if BehindWork round then workWay hyp read round fun trail => parse round trail.dropLast
  else blockWay hyp read round (parse round)

/-- The class of a round behind a proof of work. -/
theorem tiedWay_of_behindWork {p : Policy} (hyp : RoundByRound p) (read : Reading p)
    (parse : Round → List Transcript.Entry → Messages) {round : Round}
    (hwork : BehindWork round) :
    tiedWay hyp read parse round
      = workWay hyp read round fun trail => parse round trail.dropLast := by
  unfold tiedWay
  exact ite_eq_left_of_eq_true _ _ (eq_true hwork)

/-- The class of the points that bind the second level. -/
theorem tiedWay_pin {p : Policy} (hyp : RoundByRound p) (read : Reading p)
    (parse : Round → List Transcript.Entry → Messages) :
    tiedWay hyp read parse .pin = blockWay hyp read .pin (parse .pin) := by
  unfold tiedWay
  exact ite_eq_right_of_eq_false _ _ (eq_false id)

/-- The class of a round has the round's term. -/
theorem term_tiedWay {p : Policy} (hyp : RoundByRound p) (read : Reading p)
    (parse : Round → List Transcript.Entry → Messages) (round : Round) :
    (tiedWay hyp read parse round).term = roundTerm p round := by
  unfold tiedWay
  split <;> rfl

/-- A round behind a proof of work has one element at least. -/
theorem length_pos_of_behindWork (p : Policy) {round : Round} (hwork : BehindWork round) :
    0 < round.length p := by
  cases round with
  | binding => exact absurd hwork id
  | pin => exact absurd hwork id
  | queries tier => exact absurd hwork id
  | batch => exact Nat.succ_pos 2
  | join =>
    change 0 < 1 + Beep.pinSamples p + Tier.first.queries p
    omega
  | fold tier index part =>
    cases part with
    | points => exact absurd hwork id
    | challenge => exact Nat.one_pos
    | batch => exact Nat.succ_pos _

/-! ## The ties -/

/-- The history of the transcript after the header. -/
theorem history_header (p : Policy) (claim : PackedClaim) (extended : List F128) :
    ((Transcript.new .opening).absorbAll (header p claim extended)).history
      = (header p claim extended).map .absorbed :=
  List.nil_append _

/-- **The state of a station, for a run from the header**: it is valid, it starts with the
header, and `parse` reads from the entries after the header what came before the round. -/
theorem station_of_header {p : Policy} {round : Round}
    {parse : List Transcript.Entry → Messages} (hreads : Reads p round parse)
    {O : blake3.Tables} {known : List blake3.Query} {attempts : ℕ} {claim : PackedClaim}
    {extended bindingPoints : List F128} {e : Exchange} {m : Messages} {st : Stations}
    (he : e.transcript = (Transcript.new .opening).absorbAll (header p claim extended))
    (hpoints : bindingPoints.length = 2)
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st)
    {s : Exchange} (hstation : Station O p e m st round s) (hgrown : Grown e s) :
    s.transcript.Valid ∧ ∃ trail,
      s.transcript = openingState p (fixedOf claim extended (m.before round)) claim.context trail
        ∧ m.before round = parse trail := by
  have hcontext : s.transcript.context = .opening := by
    rw [hgrown.context, he]
    rfl
  obtain ⟨trail, htrail⟩ := hgrown.history
    (before := (header p claim extended).map Transcript.Entry.absorbed) (trail := []) (by
      rw [he, history_header, List.append_nil])
  rw [List.nil_append] at htrail
  refine ⟨hgrown.valid (he ▸ valid_header p claim extended), trail, ?_, ?_⟩
  · have hstate : s.transcript = ⟨s.transcript.context, s.transcript.history⟩ := rfl
    rw [hstate, hcontext, htrail]
    rfl
  · exact hreads O known attempts claim bindingPoints e m st s trail hpoints hran hstation (by
      rw [htrail, he, history_header])

/-- **A round behind a proof of work in its set makes the log bad.** Take an accepted exchange
from the opening's header, with weights for the whole committed message and two binding points,
whose queries are queries of a computation `G`. Take a round behind a proof of work whose
challenge is in the round's set, for what the header fixes and what came before the round, at
the log before each query that touches the opening's transcript. Then the log of `G` is bad in
the round's class, *or* a work in it was asked before its digest came out, *or* two digests in
it agree in their first 32 bytes. -/
theorem tied_bad {α : Type} {p : Policy} (hyp : RoundByRound p) (read : Reading p)
    {parse : Round → List Transcript.Entry → Messages} {round : Round}
    (hreads : Reads p round (parse round)) (G : Blake3Comp α) (O : blake3.Tables)
    {attempts : ℕ} {claim : PackedClaim} {extended bindingPoints : List F128}
    {e last : Exchange} {m : Messages}
    (he : e.transcript = (Transcript.new .opening).absorbAll (header p claim extended))
    (hextended : extended.length = 2 ^ p.packedLog) (hpoints : bindingPoints.length = 2)
    (hrun : (exchange (· * ·) attempts p p.firstSecurity p.secondSecurity claim extended
      bindingPoints).result O e = .ok (m, last))
    (hqueries : ∀ x ∈ Beep.Join.asked (exchange (· * ·) attempts p p.firstSecurity
      p.secondSecurity claim extended bindingPoints) O e, x ∈ G.queries O)
    (hround : round ∈ rounds p) (hwork : BehindWork round) {challenge : List F128}
    (hchallenge : m.challenge round = some challenge)
    (hset : ∀ after entry before, G.logFrom O [] = after ++ entry :: before →
      Touches p claim extended before entry.1 →
      challenge ∈ roundSet hyp read round before (fixedOf claim extended (m.before round))) :
    (tiedWay hyp read parse round).Bad (G.logFrom O []) ∨ WorkGuess (G.logFrom O [])
      ∨ (G.logFrom O []).HasProjCollision .transcript Transcript.half := by
  obtain ⟨st, hran⟩ := ran_of_exchange (Stepped.of_result hrun)
  obtain ⟨s, nonce, hstation, hgrown, hworked⟩ :=
    worked_of_ran hpoints hrun hran hround hwork hchallenge
  obtain ⟨hvalid, trail, hstate, hbefore⟩ :=
    station_of_header hreads he hpoints hran hstation hgrown
  have hheader : HasHeader p claim extended s.transcript := by
    rw [hstate]
    exact ⟨rfl, trail, rfl⟩
  have hgives : Gives p (fun trail => parse round trail.dropLast)
      (fixedOf claim extended (m.before round)) (afterWork s.transcript nonce) := by
    refine ⟨hextended, claim.context, trail ++ [.absorbed (encodeU64 nonce.toNat)], ?_, ?_⟩
    · rw [hstate]
      change (⟨.opening, (_ ++ trail) ++ [_]⟩ : Transcript) = _
      rw [List.append_assoc]
      rfl
    · change m.before round = parse round (trail ++ [_]).dropLast
      rw [List.dropLast_concat]
      exact hbefore
  rw [tiedWay_of_behindWork hyp read parse hwork]
  exact workWay_bad hyp read _ G O hvalid (by rw [hheader.1]; decide)
    (length_pos_of_behindWork p hwork) (hworked.mono hqueries) hgives
    fun after entry before hlog htouch =>
      hset after entry before hlog (touches_of_touchesWork hheader htouch)

/-- **The points that bind the second level in their set make the log bad.** Take an accepted
exchange as in `tied_bad`, with one such point at least, and suppose that the points are in
their set, for what the header fixes and what came before them, at the log before each query
that touches the opening's transcript. Then the log of `G` is bad in the class of the points. -/
theorem pin_bad {α : Type} {p : Policy} (hyp : RoundByRound p) (read : Reading p)
    {parse : Round → List Transcript.Entry → Messages} (hreads : Reads p .pin (parse .pin))
    (G : Blake3Comp α) (O : blake3.Tables) {attempts : ℕ} {claim : PackedClaim}
    {extended bindingPoints : List F128} {e last : Exchange} {m : Messages}
    (he : e.transcript = (Transcript.new .opening).absorbAll (header p claim extended))
    (hextended : extended.length = 2 ^ p.packedLog) (hpoints : bindingPoints.length = 2)
    (hrun : (exchange (· * ·) attempts p p.firstSecurity p.secondSecurity claim extended
      bindingPoints).result O e = .ok (m, last))
    (hqueries : ∀ x ∈ Beep.Join.asked (exchange (· * ·) attempts p p.firstSecurity
      p.secondSecurity claim extended bindingPoints) O e, x ∈ G.queries O)
    (hcount : 0 < Round.length p .pin)
    (hset : ∀ after entry before, G.logFrom O [] = after ++ entry :: before →
      Touches p claim extended before entry.1 →
      m.folded.pinPoints
        ∈ roundSet hyp read .pin before (fixedOf claim extended (m.before .pin))) :
    (tiedWay hyp read parse .pin).Bad (G.logFrom O []) := by
  obtain ⟨st, hran⟩ := ran_of_exchange (Stepped.of_result hrun)
  obtain ⟨hstation, hgrown, hstart, hsampled⟩ := sampled_pin hran
  obtain ⟨hvalid, trail, hstate, hbefore⟩ :=
    station_of_header hreads he hpoints hran hstation hgrown
  have hheader : HasHeader p claim extended st.rooted.transcript := by
    rw [hstate]
    exact ⟨rfl, trail, rfl⟩
  rw [tiedWay_pin]
  exact blockWay_bad hyp read _ G O hvalid hstart hcount (hsampled.mono hqueries)
    ⟨hextended, claim.context, trail, hstate, hbefore⟩
    fun after entry before hlog hin =>
      hset after entry before hlog (touches_of_inBlock hheader hin before)

end PQZcash.Hinoki.Composition.Opening
