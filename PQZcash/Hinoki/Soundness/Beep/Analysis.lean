import PQZcash.Hinoki.Soundness.Beep.Analysis.Exchange
import PQZcash.Hinoki.Soundness.Beep.Analysis.States

/-!
# The round-by-round soundness of the BEEP opening

`Beep.RoundByRound` (`PQZcash/Hinoki/Soundness/Beep.lean`) asks, for a word of the first level,
a claim and two binding points, for a set for each challenge of the verifier's exchange: no
larger than the round's error allows, and a function of what is fixed when the challenge is
sampled. This file defines the sets (`sets`), from the round lemmas of
`PQZcash/Hinoki/Soundness/Beep/Analysis/`, and proves that they are no larger than
`Round.setSize` (`Ranges.sets_bounded`).

## The sets

A level starts with a state: its word, the verifier's weights and its claim (`firstStart`,
`secondStart`). The state in front of each of its folds is `Setting.stateAt`, and the sets of a
fold's three challenges are those of `PQZcash/Hinoki/Soundness/Beep/Analysis/States.lean`,
taken at what the exchange read before the challenge (`Setting.partSet`). The first batch has
the set of the first word's list (`Beep.batchSet`), the points that bind the second level's
message have `Setting.pinSet` of the second word, the batch between the levels has the set of
the second word's list (`joinSet`), and the queries of a level have `Setting.farSet`: for the
first level with the message of the second word's list that has the prover's evaluations
(`pinned`), and for the second with the final message.

## What is proved, and what is not

Proved: `Ranges.sets_bounded`, for a policy within the ranges of `Ranges`, which every policy
of a key is (`ranges_of_ofFrame?`). Every set has the size of its round's error, whatever the
exchange read.

Not proved in this file as it stands: that an accepted exchange has the packed claim hold of a
candidate, or a challenge in its set.
-/

namespace PQZcash.Hinoki.Beep.Analysis

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Coding
open RingSwitch (PackedClaim)

/-! ## The levels of a policy -/

/-- **The level of a policy**, as far as its code goes: the basis of the committed message, the
level's code, and its explicit slack. -/
def setting (p : Policy) (tier : Tier) : Setting :=
  { size := p.packedLog, code := tier.code p, slack := tier.slack p }

/-- **The ranges of a policy** within which the analysis holds: its two levels are within the
ranges of `Setting.Valid`. Every policy of a key is (`ranges_of_ofFrame?`). -/
structure Ranges (p : Policy) : Prop where
  /-- The first level is within the ranges. -/
  first : (setting p .first).Valid
  /-- The second level is within the ranges. -/
  second : (setting p .second).Valid

/-- Each level of a policy within the ranges is within them. -/
theorem Ranges.valid {p : Policy} (h : Ranges p) : ∀ tier, (setting p tier).Valid
  | .first => h.first
  | .second => h.second

/-- **The policy of a key is within the ranges.** -/
theorem ranges_of_ofFrame? {logWords dataWords : ℕ} {frame : Vector UInt8 6} {p : Policy}
    (h : Policy.ofFrame? logWords dataWords frame = some p) : Ranges p where
  first :=
    { range := (Johnson.inRange_of_ofFrame? h).1
      size_le := (Johnson.basis_of_ofFrame? h).1
      log_le := le_refl _
      lanes_le := (Johnson.basis_of_ofFrame? h).2.1 }
  second :=
    { range := (Johnson.inRange_of_ofFrame? h).2
      size_le := (Johnson.basis_of_ofFrame? h).1
      log_le := Nat.sub_le _ _
      lanes_le := (Johnson.basis_of_ofFrame? h).2.2 }

/-- The lanes of the message whose evaluation the first fold of a level samples points for: the
very first fold of the opening folds a message that is still in rows of lanes. -/
def interleavedOf (p : Policy) : Tier → Option ℕ
  | .first => some (p.first.lanesLog - 1)
  | .second => none

/-- Those lanes are no more than the words that the first fold folds to. -/
theorem interleavedOf_le {p : Policy} (h : Ranges p) (tier : Tier) :
    ∀ lanesLog ∈ interleavedOf p tier, lanesLog ≤ (setting p tier).code.messageLog - 1 := by
  intro lanesLog hmem
  cases tier with
  | first =>
    have hlanes : p.first.lanesLog ≤ p.packedLog := h.first.lanes_le
    have heq : lanesLog = p.first.lanesLog - 1 := (Option.some.inj hmem).symm
    show lanesLog ≤ p.packedLog - 1
    omega
  | second => cases hmem

/-! ## The sets of the folds of a level -/

/-- A fold of which nothing was read. -/
def blank : Fold :=
  { points := [], evaluations := [], constant := 0, leading := 0, challenge := 0, batch := [] }

namespace Setting

variable (s : Setting)

/-- What the sets of the fold `index` take of the folds that were read: the level has such a
fold, it was read at least in part, and the weights in front of it are as many as the words of
the message there. -/
def Reached (interleaved : Option ℕ) (start : State s) (folds : List Fold) (index : ℕ) : Prop :=
  index < s.code.lanesLog ∧ index < folds.length
    ∧ (s.stateAt interleaved start folds index).weights.length
      = 2 ^ (s.code.messageLog - index)

/-- **The set of a challenge of the fold `index` of a level**, from the state that the level
starts with and the folds as far as they were read: the folds before `index`, and the fold
`index` as far as the challenge. A fold samples `samples` points. -/
def partSet (interleaved : Option ℕ) (samples : ℕ) (start : State s) (folds : List Fold)
    (index : ℕ) : Part → Set (List F128)
  | .points =>
    {z | s.Reached interleaved start folds index
      ∧ z ∈ s.foldPoints interleaved index (s.stateAt interleaved start folds index) samples}
  | .challenge =>
    {z | s.Reached interleaved start folds index
      ∧ ∃ α ∈ s.foldChallenge interleaved index (s.stateAt interleaved start folds index)
        (folds.getD index blank), z = [α]}
  | .batch =>
    {z | s.Reached interleaved start folds index
      ∧ (folds.getD index blank).evaluations.length = 2 * (folds.getD index blank).points.length
      ∧ (folds.getD index blank).points.length = samples
      ∧ z ∈ s.foldBatch interleaved index (s.stateAt interleaved start folds index)
        (folds.getD index blank)}

/-- The most challenges that the set of a fold's challenge has: the three errors of a fold. -/
def partSize (samples index : ℕ) : Part → ℕ
  | .points => (2 ^ 128 * s.bound) ^ 3 * (2 ^ s.logAt index - 1) ^ samples / (s.outside + 1) ^ 2
  | .challenge => s.outside + 1 + 2 * s.bound
  | .batch => s.bound * (2 ^ 128) ^ samples

variable {s}

/-- **The set of a challenge of a fold has the size of the fold's error**, whatever was read. -/
theorem Valid.encard_partSet_le (h : s.Valid) {interleaved : Option ℕ}
    (hlanes : ∀ lanesLog ∈ interleaved, lanesLog ≤ s.code.messageLog - 1) (samples : ℕ)
    (start : State s) (folds : List Fold) (index : ℕ) (part : Part) :
    (s.partSet interleaved samples start folds index part).encard
      ≤ ((s.partSize samples index part : ℕ) : ℕ∞) := by
  by_cases hreached : s.Reached interleaved start folds index
  · obtain ⟨hindex, -, hweights⟩ := hreached
    cases part with
    | points =>
      exact (Set.encard_le_encard fun z hz => hz.2).trans
        (h.encard_foldPoints_le hlanes hindex _ samples)
    | challenge =>
      have hsub : s.partSet interleaved samples start folds index .challenge
          ⊆ (fun α : F128 => [α]) '' s.foldChallenge interleaved index
            (s.stateAt interleaved start folds index) (folds.getD index blank) := by
        rintro z ⟨-, α, hα, rfl⟩
        exact ⟨α, hα, rfl⟩
      exact (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans
        (h.encard_foldChallenge_le interleaved hindex hweights _))
    | batch =>
      by_cases hshape : (folds.getD index blank).evaluations.length
          = 2 * (folds.getD index blank).points.length
          ∧ (folds.getD index blank).points.length = samples
      · have hbound := h.encard_foldBatch_le hlanes hindex hweights hshape.1
        rw [hshape.2] at hbound
        exact (Set.encard_le_encard fun z hz => hz.2.2.2).trans hbound
      · have hempty : s.partSet interleaved samples start folds index .batch = ∅ :=
          Set.eq_empty_of_forall_notMem fun z hz => hshape ⟨hz.2.1, hz.2.2.1⟩
        rw [hempty]
        simp
  · have hempty : s.partSet interleaved samples start folds index part = ∅ := by
      cases part <;> exact Set.eq_empty_of_forall_notMem fun z hz => hreached hz.1
    rw [hempty]
    simp

variable (s)

/-- The folds as far as a challenge of the fold `index` have the folds before `index`. -/
theorem getElem?_foldsBefore_of_lt (part : Part) (folds : List Fold) {index j : ℕ}
    (hj : j < index) (hindex : index < folds.length) :
    (foldsBefore index part folds)[j]? = folds[j]? := by
  rw [foldsBefore, List.getElem?_append_left (by rw [List.length_take]; omega),
    List.getElem?_take_of_lt hj]

/-- The folds as far as a challenge of the fold `index` end with that fold, as far as the
challenge. -/
theorem getD_foldsBefore (part : Part) {folds : List Fold} {index : ℕ} {fold : Fold}
    (hfold : folds[index]? = some fold) :
    (foldsBefore index part folds).getD index blank = fold.before part := by
  have hindex : index < folds.length := (List.getElem?_eq_some_iff.mp hfold).1
  rw [foldsBefore, hfold, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take,
    Nat.min_eq_left hindex.le, Nat.sub_self]
  rfl

/-- The folds as far as a challenge of the fold `index` are `index + 1`. -/
theorem length_foldsBefore (part : Part) {folds : List Fold} {index : ℕ} {fold : Fold}
    (hfold : folds[index]? = some fold) :
    (foldsBefore index part folds).length = index + 1 := by
  have hindex : index < folds.length := (List.getElem?_eq_some_iff.mp hfold).1
  rw [foldsBefore, hfold, List.length_append, List.length_take, Nat.min_eq_left hindex.le]
  rfl

/-- **A challenge of a fold that is in its set is in the set that the level has for it**, which
takes the folds only as far as the challenge. -/
theorem mem_partSet {interleaved : Option ℕ} {samples : ℕ} {start : State s}
    {folds : List Fold} {index : ℕ} {fold : Fold} (hfold : folds[index]? = some fold)
    (hindex : index < s.code.lanesLog)
    (hweights : (s.stateAt interleaved start folds index).weights.length
      = 2 ^ (s.code.messageLog - index))
    (hpoints : fold.points.length = samples)
    (hevaluations : fold.evaluations.length = 2 * samples)
    (hhit : fold.points ∈ s.foldPoints interleaved index
          (s.stateAt interleaved start folds index) fold.points.length
      ∨ fold.challenge ∈ s.foldChallenge interleaved index
          (s.stateAt interleaved start folds index) fold
      ∨ fold.batch ∈ s.foldBatch interleaved index
          (s.stateAt interleaved start folds index) fold) :
    ∃ part, fold.part part
      ∈ s.partSet interleaved samples start (foldsBefore index part folds) index part := by
  have hlt : index < folds.length := (List.getElem?_eq_some_iff.mp hfold).1
  have hstate : ∀ part, s.stateAt interleaved start (foldsBefore index part folds) index
      = s.stateAt interleaved start folds index := fun part =>
    s.stateAt_congr interleaved start fun j hj => getElem?_foldsBefore_of_lt part folds hj hlt
  have hreached : ∀ part, s.Reached interleaved start (foldsBefore index part folds) index :=
    fun part => ⟨hindex, by rw [length_foldsBefore part hfold]; omega, by
      rw [hstate part]; exact hweights⟩
  rcases hhit with hhit | hhit | hhit
  · refine ⟨.points, hreached .points, ?_⟩
    rw [hstate, ← hpoints]
    exact hhit
  · refine ⟨.challenge, hreached .challenge, fold.challenge, ?_, rfl⟩
    rw [hstate, getD_foldsBefore .challenge hfold]
    exact hhit
  · refine ⟨.batch, hreached .batch, ?_, ?_, ?_⟩
    · rw [getD_foldsBefore .batch hfold]
      show fold.evaluations.length = 2 * fold.points.length
      rw [hevaluations, hpoints]
    · rw [getD_foldsBefore .batch hfold]
      exact hpoints
    · rw [hstate, getD_foldsBefore .batch hfold]
      exact hhit

end Setting

/-! ## The states of the opening -/

section Policy

variable (p : Policy) (word : Fin (Johnson.firstCode p).positions → List F128)
  (claim : PackedClaim) (extended bindingPoints : List F128)

/-- The weights of the binding points: those of one evaluation of the whole committed message
at each. -/
def pins : List (List F128) :=
  bindingPoints.map
    (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
      p.first.lanesLog)

/-- **The state that the first level starts with**, after the first batch: the word of the
commitment, the weights of the claim batched with those of the binding points, and the claim
batched with the binding evaluations. -/
def firstStart (batch : List F128) : State (setting p .first) where
  word := Setting.lanesOf word
  weights := batchWeights (· * ·) extended batch (pins p bindingPoints)
  claim := firstClaim (· * ·) claim.target claim.bindingValues batch []

/-- **The state after the folds of the first level.** -/
def firstEnd (batch : List F128) (folds : List Fold) : State (setting p .first) :=
  (setting p .first).stateAt (interleavedOf p .first)
    (firstStart p word claim extended bindingPoints batch) folds folds.length

/-- **The state that the second level starts with**, after the batch between the levels: the
word of the second commitment, with the weights and the claim that the verifier computes. -/
def secondStart (second : Fin (Johnson.secondCode p).positions → List F128) (f : Folded) :
    State (setting p .second) where
  word := Setting.lanesOf second
  weights := joinWeights (· * ·) (setting p .second).basis p.secondLog
    (firstEnd p word claim extended bindingPoints f.batch f.first).weights f.join f.pinPoints
    (f.opening.rows.map (·.position))
  claim := joinClaim (· * ·) (firstEnd p word claim extended bindingPoints f.batch f.first).claim
    f.join f.pinClaims (foldedQueries (· * ·) f.first (f.opening.rows.map (·.row)))

/-- **The state after the folds of the second level.** -/
def secondEnd (second : Fin (Johnson.secondCode p).positions → List F128) (f : Folded) :
    State (setting p .second) :=
  (setting p .second).stateAt (interleavedOf p .second)
    (secondStart p word claim extended bindingPoints second f) f.second f.second.length

/-- The state that a level starts with. -/
def startOf (second : Fin (Johnson.secondCode p).positions → List F128) (f : Folded) :
    (tier : Tier) → State (setting p tier)
  | .first => firstStart p word claim extended bindingPoints f.batch
  | .second => secondStart p word claim extended bindingPoints second f

/-- The word of the second commitment, in what is fixed when a challenge is sampled: rows of no
lanes before the exchange has read the second root. -/
def secondOf (seen : Seen p) : Fin (Johnson.secondCode p).positions → List F128 :=
  seen.second.getD fun _ => []

/-- **The messages of the second word's list with the evaluations that the prover sent at the
binding points of the second level.** Outside the set of those points there is one at most. -/
def pinned (second : Fin (Johnson.secondCode p).positions → List F128) (f : Folded) :
    Set (List F128) :=
  {w | w ∈ (setting p .second).list (2 ^ p.second.lanesLog) (Setting.lanesOf second)
    ∧ (f.pinPoints.map ((setting p .second).basis.weights (· * ·) p.secondLog)).map
      (dot (· * ·) · w) = f.pinClaims}

/-- **The set of the batch between the levels**: the set of the second word's list, for the
claim after the first level's folds, the evaluations at the binding points of the second level,
and the values of the queried rows. -/
def joinSet (second : Fin (Johnson.secondCode p).positions → List F128) (f : Folded) :
    Set (List F128) :=
  {z | (firstEnd p word claim extended bindingPoints f.batch f.first).weights.length
        = 2 ^ p.secondLog
      ∧ f.pinPoints.length = pinSamples p ∧ f.pinClaims.length = f.pinPoints.length
      ∧ f.opening.rows.length = Tier.first.queries p
      ∧ z ∈ batchSet
        ((setting p .second).list (2 ^ p.second.lanesLog) (Setting.lanesOf second))
        (firstEnd p word claim extended bindingPoints f.batch f.first).weights
        (firstEnd p word claim extended bindingPoints f.batch f.first).claim
        (Setting.joinRows (setting p .second).basis p.secondLog f.pinPoints
          (f.opening.rows.map (·.position)))
        (f.pinClaims ++ foldedQueries (· * ·) f.first (f.opening.rows.map (·.row)))}

/-! ## The sets -/

/-- **The sets of the challenges of the exchange**, for a word of the first level, a claim, its
extended weights and the binding points. Each is a function of what is fixed when its challenge
is sampled. -/
noncomputable def sets : Sets p where
  elements := fun round seen =>
    match round with
    | .binding => ∅
    | .batch =>
      batchSet (listOf p word) extended claim.target (pins p bindingPoints)
        (bindingClaims claim.bindingValues)
    | .fold tier index part =>
      (setting p tier).partSet (interleavedOf p tier) (tier.samples p index)
        (startOf p word claim extended bindingPoints (secondOf p seen) seen.messages.folded tier)
        (seen.messages.folds tier) index part
    | .pin =>
      (setting p .second).pinSet (2 ^ p.second.lanesLog) (Setting.lanesOf (secondOf p seen))
        ((setting p .second).basis.weights (· * ·) p.secondLog) (pinSamples p)
    | .queries _ => ∅
    | .join => joinSet p word claim extended bindingPoints (secondOf p seen) seen.messages.folded
  positions := fun tier seen =>
    match tier with
    | .first =>
      (setting p .first).farSet
        (firstEnd p word claim extended bindingPoints seen.messages.folded.batch
          seen.messages.folded.first).word
        (pinned p (secondOf p seen) seen.messages.folded)
    | .second =>
      (setting p .second).farSet
        (secondEnd p word claim extended bindingPoints (secondOf p seen)
          seen.messages.folded).word
        {seen.messages.folded.final}

variable {p}

/-- The error of a fold's challenge is the size that its set has for the level. -/
theorem partSize_eq (tier : Tier) (index : ℕ) (part : Part) :
    (setting p tier).partSize (tier.samples p index) index part
      = Round.setSize p (.fold tier index part) := by
  cases tier <;> cases part <;> rfl

/-- A message of `2 ^ secondLog` words is a message of the second level, in rows of its
lanes. -/
theorem Ranges.second_words (h : Ranges p) :
    2 ^ (setting p .second).rank * 2 ^ p.second.lanesLog = 2 ^ p.secondLog := by
  have hlanes : p.second.lanesLog ≤ p.secondLog := h.second.lanes_le
  rw [← pow_add]
  congr 1
  show p.secondLog - p.second.lanesLog + p.second.lanesLog = p.secondLog
  omega

/-- A message of `2 ^ packedLog` words is a message of the first level, in rows of its
lanes. -/
theorem Ranges.first_words (h : Ranges p) :
    2 ^ (setting p .first).rank * 2 ^ p.first.lanesLog = 2 ^ p.packedLog := by
  have hlanes : p.first.lanesLog ≤ p.packedLog := h.first.lanes_le
  rw [← pow_add]
  congr 1
  show p.packedLog - p.first.lanesLog + p.first.lanesLog = p.packedLog
  omega

/-- The second level's message has no more words than the committed message. -/
theorem secondLog_le (p : Policy) : p.secondLog ≤ p.packedLog := Nat.sub_le _ _

/-- The list of a word of the first level has at most as many messages as the level's list
bound. -/
theorem Ranges.encard_listOf_le (h : Ranges p)
    (word : Fin (Johnson.firstCode p).positions → List F128) :
    (listOf p word).encard ≤ Tier.first.list p :=
  Johnson.encard_messages_le h.first.range h.first.size_le h.first.rank_le h.first.lanes_le word

/-- **The sets are no larger than the errors of the rounds allow**, whatever the exchange read:
`Sets.Bounded`. -/
theorem Ranges.sets_bounded (h : Ranges p)
    (word : Fin (Johnson.firstCode p).positions → List F128) (claim : PackedClaim)
    {extended bindingPoints : List F128} (hextended : extended.length = 2 ^ p.packedLog)
    (hpoints : bindingPoints.length = 2) :
    (sets p word claim extended bindingPoints).Bounded := by
  refine ⟨fun round seen => ?_, fun tier seen => ?_⟩
  · cases round with
    | binding =>
      show (∅ : Set (List F128)).encard ≤ _
      simp
    | batch =>
      have hbound := encard_batchSet_le (h.encard_listOf_le word) claim.target
        (weights := extended) (rows := pins p bindingPoints)
        (claims := bindingClaims claim.bindingValues)
        (by
          intro row hrow
          obtain ⟨z, -, rfl⟩ := List.mem_map.mp hrow
          rw [hextended]
          exact length_interleavedWeights h.first.lanes_le (le_refl _) z)
        (by rw [pins, List.length_map, hpoints]; rfl)
      rw [pins, List.length_map, hpoints] at hbound
      exact hbound
    | fold tier index part =>
      have hbound := (h.valid tier).encard_partSet_le (interleavedOf_le h tier)
        (tier.samples p index)
        (startOf p word claim extended bindingPoints (secondOf p seen) seen.messages.folded tier)
        (seen.messages.folds tier) index part
      rw [partSize_eq] at hbound
      exact hbound
    | pin =>
      exact h.second.encard_pinSet_le _
        (zeroEvader_weights h.second.size_le (secondLog_le p)) h.second_words (pinSamples p)
    | queries tier =>
      show (∅ : Set (List F128)).encard ≤ _
      simp
    | join =>
      set f := seen.messages.folded with hf
      by_cases hguard :
          (firstEnd p word claim extended bindingPoints f.batch f.first).weights.length
            = 2 ^ p.secondLog
          ∧ f.pinPoints.length = pinSamples p ∧ f.pinClaims.length = f.pinPoints.length
          ∧ f.opening.rows.length = Tier.first.queries p
      · obtain ⟨hweights, hpin, hclaims, hrows⟩ := hguard
        have hbound := encard_batchSet_le
          (h.second.encard_list_le (2 ^ p.second.lanesLog)
            (Setting.lanesOf (secondOf p seen)))
          (firstEnd p word claim extended bindingPoints f.batch f.first).claim
          (weights := (firstEnd p word claim extended bindingPoints f.batch f.first).weights)
          (rows := Setting.joinRows (setting p .second).basis p.secondLog f.pinPoints
            (f.opening.rows.map (·.position)))
          (claims := f.pinClaims ++ foldedQueries (· * ·) f.first (f.opening.rows.map (·.row)))
          (by
            intro row hrow
            rw [hweights]
            rcases List.mem_append.mp hrow with hrow | hrow
            · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hrow
              exact NovelBasis.length_weights (· * ·) (secondLog_le p) z
            · obtain ⟨position, -, rfl⟩ := List.mem_map.mp hrow
              exact NovelBasis.length_weights (· * ·) (secondLog_le p) _)
          (by
            simp only [Setting.joinRows, foldedQueries, List.length_append, List.length_map,
              hclaims])
        have hlength : (Setting.joinRows (setting p .second).basis p.secondLog f.pinPoints
            (f.opening.rows.map (·.position))).length
            = pinSamples p + Tier.first.queries p := by
          simp only [Setting.joinRows, List.length_append, List.length_map, hpin, hrows]
        rw [hlength] at hbound
        exact (Set.encard_le_encard fun z hz => hz.2.2.2.2).trans hbound
      · have hempty : joinSet p word claim extended bindingPoints (secondOf p seen) f = ∅ :=
          Set.eq_empty_of_forall_notMem fun z hz =>
            hguard ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1⟩
        show (joinSet p word claim extended bindingPoints (secondOf p seen) f).encard ≤ _
        rw [hempty]
        simp
  · cases tier with
    | first => exact Setting.card_farSet_le _ _ _
    | second => exact Setting.card_farSet_le _ _ _

end Policy

end PQZcash.Hinoki.Beep.Analysis
