import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasGate
import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasPoint

/-!
# The ties of the third stage, with what is tied

The third stage has eight classes of challenges. This file puts the ties that are proved
together, and takes the rest.

* `pallasTiesOfTriples` is the stage's `StageTies`, from the ties of the checks of the
  products' triples. The point that batches the equations (`point_breaks`), the rounds of the
  gate sumcheck (`gateTies`), the projection (`projectionTies`) and the batch of the forms
  (`formsTies`) are proved.
* `verify_soundness_tied_exchange_prob_le` is the verifier's theorem with those ties.

## What is proved, and what is not

Proved: four of the stage's eight classes are tied, and they add no event of two queries. Not
proved: the ties of the checks of the products' triples, which stay hypotheses. They are the
products' own sacrifices (`ownClasses`, `ownWrongOf`), and the mix, the rounds and the
sacrifice of the check of the products in one batch (`batchClasses`, `batchWrongOf`). The
stage's lemma names their challenges as witnesses (`Pallas.TripleChecks`), and not as what the
exchange sampled, so their sets cannot yet be shown to be fixed by a state.
-/

namespace PQZcash.Hinoki.Composition

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {key : Key} {A : Adversary}

/-- **The ties of the third stage, from those of the checks of the products' triples.** The
ties of the point that batches the equations, of the rounds of the gate sumcheck, of the
projection and of the batch of the forms are proved. Those of the products' own sacrifices
and of the check of the products in one batch are taken. -/
noncomputable def pallasTiesOfTriples (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (own : StageTies key A (ownClasses P.counts) (ownWrongOf key A P))
    (batch : StageTies key A (batchClasses P.counts) (batchWrongOf key A P)) :
    StageTies key A P.counts.pallas (pallasWrongOf key A P) :=
  pallasTies P hdomain
    (pallasRestTies P (gateTies P hdomain) own (projectionTies P hdomain) batch
      (formsTies P hdomain))

/-- The events of two queries that the stage's ties add are those that the ties of the checks
of the products' triples add. -/
theorem length_extra_pallasTiesOfTriples (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (own : StageTies key A (ownClasses P.counts) (ownWrongOf key A P))
    (batch : StageTies key A (batchClasses P.counts) (batchWrongOf key A P)) :
    (pallasTiesOfTriples P hdomain own batch).extra.length
      = own.extra.length + batch.extra.length := by
  change (pallasRestTies P (gateTies P hdomain) own (projectionTies P hdomain) batch
    (formsTies P hdomain)).extra.length = _
  rw [length_extra_pallasRestTies]
  change 0 + (own.extra.length + (0 + (batch.extra.length + 0))) = _
  omega

/-- **Soundness of Hinoki's verifier, with the ties of the fourth stage and of the third
stage's point, gate sumcheck, projection and batch of forms proved.** As
`verify_soundness_prob_le`, for a key whose domain is shorter than `2 ^ 64` bytes. The
hypotheses about the ties are those of the checks of the products' triples in the third stage,
and of the fifth, the sixth and the seventh stage. -/
theorem verify_soundness_tied_exchange_prob_le (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (own : StageTies key A (ownClasses P.counts) (ownWrongOf key A P))
    (batch : StageTies key A (batchClasses P.counts) (batchWrongOf key A P))
    (bitz : StageTies key A P.counts.bitz (bitzWrongOf key A P))
    (ringSwitch : StageTies key A (sixthClasses P.counts) (ringSwitchWrongOf key A P))
    (opening : StageTies key A P.counts.opening (openingWrongOf key A))
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.TakesOnlyPrimes) {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    ((game key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ bound (epsilon ((∑ i, q i) + 2 * q .transcript) (terms key)
        (pairs + (own.extra.length + batch.extra.length + bitz.extra.length
          + ringSwitch.extra.length + opening.extra.length))) := by
  have h := verify_soundness_tied_bits_prob_le P hdomain
    (pallasTiesOfTriples P hdomain own batch) bitz ringSwitch opening hkey hrange htest hq
  rwa [length_extra_pallasTiesOfTriples] at h

end PQZcash.Hinoki.Composition
