import PQZcash.Hinoki.Soundness.Composition.Find.BitSumcheck
import PQZcash.Hinoki.Soundness.Composition.Find.Break
import PQZcash.Hinoki.Soundness.Composition.Find.Pallas

/-!
# The finders of the third and the fourth stage, as the break of a log takes them

`breakFinder` (`Find/Break.lean`) takes for a stage the two finders of its ties as one value, a
`StageFinders`: the finder of the stage's classes and the finder of its events. This file gives
that value for the third and for the fourth stage, from the stage's two finders
(`Find/Pallas.lean`, `Find/BitSumcheck.lean`), so that each parameter is filled in by one
application.

* `pallasStageFinders scales A P hdomain`, for `pallasStageTies P hdomain`.
* `bitSumcheckStageFinders scales A P hdomain`, for `bitSumcheckTies P hdomain`.
-/

namespace PQZcash.Hinoki.Composition

variable {key : Key}

/-- **The finders of the third stage's ties**: of its classes (`pallasStageWaysFinder`) and of
its events, of which there are none (`pallasStageExtraFinder`). -/
def pallasStageFinders (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    StageFinders (pallasStageTies (scales := scales) (A := A) P hdomain) where
  ways := pallasStageWaysFinder scales A P hdomain
  extra := pallasStageExtraFinder scales A P hdomain

/-- **The finders of the fourth stage's ties**: of its classes (`bitSumcheckWaysFinder`) and of
its events, of which there are none (`bitSumcheckExtraFinder`). -/
def bitSumcheckStageFinders (scales : ℕ) (A : Adversary) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    StageFinders (bitSumcheckTies (scales := scales) (A := A) P hdomain) where
  ways := bitSumcheckWaysFinder scales A P hdomain
  extra := bitSumcheckExtraFinder scales A P hdomain

end PQZcash.Hinoki.Composition
