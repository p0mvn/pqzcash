import PQZcash.Hinoki.Soundness.Beep.Analysis
import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Later
import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Points
import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Policy

/-!
# The ties of the opening, with what is proved taken out of their hypotheses

`openingTies` (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Stage.lean`) builds the
opening's `StageTies` from named hypotheses. This file gives the same structure with the
hypotheses that are proved since taken out.

`openingTiesOf` takes no hypothesis on the policy, on the game or on the transcript:

* the round-by-round soundness is `Beep.Analysis.roundByRound_of_policy?`;
* every round's proof of work has 64 bits at most (`work_le_of_policy?`);
* there is a point that binds the second level (`pin_pos_of_policy?`);
* the binding points come first in the log of the game that asks for them
  (`pointsFirst_logOf`);
* the transcript at a round's station fixes what the exchange read before, for every round
  (`reads_parseOf`).

## What it still takes

* `SecondRootAt`: the number of bytes of the opening's messages before its second root.
* `UntiedTies`: a class and a tie for the points of a fold and for the positions of a level's
  queries.

## What is proved, and what is not

Proved: the structure, from these two. Neither of the two is proved here.
-/

namespace PQZcash.Hinoki.Composition.Opening

open Beep (Policy Round Messages)

/-- **The ties of the opening, for a key's parts and an adversary**, with the round-by-round
soundness of the key's policy, the two conditions on its numbers, that the binding points come
first in the game's log, and that the transcript at a round fixes what was read before
proved. -/
noncomputable def openingTiesOf {key : Key} {A : Adversary} (P : KeyParts key) {offset : ℕ}
    (hoffset : SecondRootAt P.policy offset)
    (untied : UntiedTies key A P.policy
      (Beep.Analysis.roundByRound_of_policy? P.policy_eq) offset) :
    StageTies key A P.counts.opening (openingWrongOf key A) :=
  openingTies P (Beep.Analysis.roundByRound_of_policy? P.policy_eq)
    (fun round _ => work_le_of_policy? P.policy_eq round) (pin_pos_of_policy? P.policy_eq)
    (reads_parseOf P.policy) hoffset (fun O claim => pointsFirst_logOf A P.policy_eq O claim)
    untied

end PQZcash.Hinoki.Composition.Opening
