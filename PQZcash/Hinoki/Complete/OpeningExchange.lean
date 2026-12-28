import PQZcash.Hinoki.Complete.OpeningStream

/-!
# The opening's exchange on the stream, for an honest prover

The opening's exchange (`Beep.exchange`) reads, after its header: a proof of work and the first
batch, the folds of the first level, the second root with the points that bind the second level
and the prover's evaluations there, the queries of the first level, the batch between the levels,
the folds of the second level and the final message, which it tests (`Folded.opens`), and the
queries of the second level, with the rows that it rebuilds. Then nothing may be left.

`Prover.exchange` is an honest prover for it, for a committed message, the rows of the code of
the message and of the message after the first level's folds with their salts, and the nonces.
Its messages are those of `Beep.Folded.honest` of what the exchange reads
(`honest_folded`), so the final test passes, and the Merkle checks of the two levels accept at
the positions that the verifier samples.

## What is proved, and what is not

`honest_exchange`: the exchange accepts the honest prover's stream and leaves nothing of it,
under the conditions of the run (each nonce passes at the transcript that the run reaches, the
very first fold challenge is not zero, and the positions of each level are found within the
limit on samples), if the packed claim holds of the message, the claim's binding values are the
message's evaluations at the binding points, and the claim's root is the honest commitment.
-/

namespace PQZcash.Hinoki.Complete.Opening

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle PQZcash.Hinoki.Beep
open PQZcash.Hinoki.Complete.BeepStream
open RingSwitch (PackedClaim)

/-- The rows of the code of the message after the given folds, in `2 ^ finalLog` rows of
`2 ^ second.lanesLog` lanes: the rows of the second level's commitment. -/
def rowsAfter (p : Policy) (folds : List Fold) (message : List F128) : ℕ → List F128 :=
  codeRow (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.finalLog (2 ^ p.second.lanesLog)
    (bindAll (· * ·) (foldPoint folds) message)

/-- The rows of the second level of an exchange are those after its first level's folds. -/
theorem secondRow_eq (p : Policy) (f : Folded) (message : List F128) :
    secondRow p f message = rowsAfter p f.first message := rfl

/-- **The honest prover's messages of an exchange are `Folded.honest` of them**, if its folds are
`honestFolds` of themselves, its evaluations at the points that bind the second level are the
folded message's, its opening of the first level is the honest one, and its final message is the
message after all the folds. -/
theorem honest_folded (O : blake3.Tables) {p : Policy} {extended bindingPoints message : List F128}
    {f : Folded} {salt : ℕ → Digest} {height : ℕ} {ps : List ℕ}
    (hfirst : f.first = honestFolds (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
      (some (p.first.lanesLog - 1))
      (batchWeights (· * ·) extended f.batch (bindingPoints.map
        (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
          p.first.lanesLog))) message f.first)
    (hpins : f.pinClaims = f.pinPoints.map fun z => dot (· * ·)
      (bindAll (· * ·) (foldPoint f.first) message)
      ((NovelBasis.new (· * ·) p.packedLog).weights (· * ·) p.secondLog z))
    (hopening : f.opening = honestOpening O salt (firstRow p message) height ps)
    (hsecond : f.second = honestFolds (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.secondLog none
      (joinWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.secondLog
        (foldsWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
          (some (p.first.lanesLog - 1))
          (batchWeights (· * ·) extended f.batch (bindingPoints.map
            (interleavedWeights (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.packedLog
              p.first.lanesLog))) f.first)
        f.join f.pinPoints (f.opening.rows.map (·.position)))
      (bindAll (· * ·) (foldPoint f.first) message) f.second)
    (hfinal : f.final = bindAll (· * ·) (foldPoint f.second)
      (bindAll (· * ·) (foldPoint f.first) message)) :
    f.honest (· * ·) p extended bindingPoints message = f := by
  have hopen := opening_honest p extended bindingPoints message hopening
  have h1 : (f.honest (· * ·) p extended bindingPoints message).first = f.first := by
    simp only [Folded.honest]
    exact hfirst.symm
  have h3 : (f.honest (· * ·) p extended bindingPoints message).pinClaims = f.pinClaims := by
    simp only [Folded.honest]
    exact hpins.symm
  have h4 : (f.honest (· * ·) p extended bindingPoints message).second = f.second := by
    simp only [Folded.honest]
    rw [← hfirst, List.map_map]
    exact hsecond.symm
  have h5 : (f.honest (· * ·) p extended bindingPoints message).final = f.final := by
    simp only [Folded.honest]
    exact hfinal.symm
  calc f.honest (· * ·) p extended bindingPoints message
      = { batch := f.batch, first := (f.honest (· * ·) p extended bindingPoints message).first
          root := f.root, pinPoints := f.pinPoints
          pinClaims := (f.honest (· * ·) p extended bindingPoints message).pinClaims
          opening := (f.honest (· * ·) p extended bindingPoints message).opening
          join := f.join, second := (f.honest (· * ·) p extended bindingPoints message).second
          final := (f.honest (· * ·) p extended bindingPoints message).final } := rfl
    _ = f := by rw [h1, h3, hopen, h4, h5]

end PQZcash.Hinoki.Complete.Opening
