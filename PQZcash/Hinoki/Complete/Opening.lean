import PQZcash.Hinoki.Beep.Complete
import PQZcash.Hinoki.Complete.OpeningMerkle

/-!
# The opening, for an honest prover

The seventh stage of Hinoki's verifier opens the packed claim that the ring switch leaves
(`Beep.exchange` in `PQZcash/Hinoki/Beep/Opening.lean`). Up to the final message it reads the
messages that `Beep.Folded` holds, and it makes two checks of them: the Merkle check of the first
level's queried rows against the root of the claim (`Beep.queries`), and the final test
(`Beep.Folded.opens`).

This file joins the two for an honest prover (`firstLevel_honest`). The prover commits to the
rows of the code of its message (`Beep.codeRow`) with salts, and the root of the claim is the root
of that tree (`firstRoot`). For the positions that the verifier sampled, it opens those rows
(`honestOpening`), and its other messages are `Beep.Folded.honest`.

## What is proved, and what is not

`firstLevel_honest` takes what `Beep.Folded.opens_honest` takes, and of the positions what the
verifier's sampling gives them: they increase, are rows of the table, and are not none. It is
for any functions of the hashes, and for the messages that the opening reads and the challenges
and positions that it samples. Nothing here is about the transcript, the proofs of work or the
bytes of a proof.
-/

namespace PQZcash.Hinoki.Complete.Opening

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Merkle PQZcash.Hinoki.Beep
open RingSwitch (PackedClaim)

/-! ## The first level -/

/-- **The rows of the first level's commitment, as an honest prover computes them**: the rows of
the code of its message, in `2 ^ secondLog` rows of `2 ^ first.lanesLog` lanes, with the
verifier's basis (`Beep.codeRow`). -/
def firstRow (p : Policy) (message : List F128) : ℕ → List F128 :=
  codeRow (· * ·) (NovelBasis.new (· * ·) p.packedLog) p.secondLog (2 ^ p.first.lanesLog) message

/-- **The root of the first level's commitment, as an honest prover computes it**: the root of
the tree of the leaves of its rows with their salts, of `2 ^ height` rows. -/
def firstRoot (O : blake3.Tables) (p : Policy) (salt : ℕ → Digest) (message : List F128)
    (height : ℕ) : Digest :=
  tree O (rowLeaf O salt (firstRow p message)) height 0

/-- **An honest prover's messages keep an honest opening of the first level**: the rows that
`Folded.honest` puts at the opening's positions are the rows of the code, which the opening
holds already. -/
theorem opening_honest (p : Policy) (extended bindingPoints message : List F128) {f : Folded}
    {O : blake3.Tables} {salt : ℕ → Digest} {height : ℕ} {ps : List ℕ}
    (hopening : f.opening = honestOpening O salt (firstRow p message) height ps) :
    (f.honest (· * ·) p extended bindingPoints message).opening = f.opening := by
  simp [Folded.honest, hopening, honestOpening, openRows, firstRow]

/-- **The first level of the opening, with an honest prover's messages.** Fix the functions of
the hashes, a message of which the packed claim holds and whose evaluations at the binding
points are the claim's binding values, and salts for the rows. Let the claim's root be the root
of the honest commitment, and the exchange's opening of the first level the honest opening at
positions that increase, are rows of the table and are not none. Then the Merkle check of the
first level and the final test both pass on an honest prover's messages, whatever the
challenges are. -/
theorem firstLevel_honest (O : blake3.Tables) {p : Policy}
    (hfolds : p.first.lanesLog + p.second.lanesLog ≤ p.packedLog) {claim : PackedClaim}
    {extended bindingPoints message : List F128} (hextended : extended.length = 2 ^ p.packedLog)
    (hmessage : message.length = 2 ^ p.packedLog)
    (hholds : HoldsOf extended claim.target message)
    (hbinding : evaluationsAt p bindingPoints message = bindingClaims claim.bindingValues)
    {salt : ℕ → Digest} {height : ℕ} (hroot : claim.root = firstRoot O p salt message height)
    {ps : List ℕ} (hne : ps ≠ []) (hinc : ps.Pairwise (· < ·))
    (hlt : ∀ position ∈ ps, position < 2 ^ height) {f : Folded}
    (hfirst : f.first.length = p.first.lanesLog) (hsecond : f.second.length = p.second.lanesLog)
    (hopening : f.opening = honestOpening O salt (firstRow p message) height ps) :
    ((f.honest (· * ·) p extended bindingPoints message).opening.verify claim.root
        height).runTables O = true
      ∧ (f.honest (· * ·) p extended bindingPoints message).opens (· * ·) p claim extended
        bindingPoints = true := by
  refine ⟨?_, Folded.opens_honest hfolds hextended hmessage hholds hbinding hfirst hsecond⟩
  rw [opening_honest p extended bindingPoints message hopening, hopening, hroot, firstRoot]
  exact verify_honestOpening O salt (firstRow p message) hne hinc hlt

end PQZcash.Hinoki.Complete.Opening
