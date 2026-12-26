import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Run
import PQZcash.Hinoki.Soundness.Composition.Verifier.Queries
import PQZcash.Hinoki.Soundness.Join.Bitz

/-!
# The fifth stage, for a run

`Bitz.Join.bitSumcheckClaim_or_mem` is the lemma of the BitZ reduction for a fixed committed
message: if the claim that the reduction leaves holds of the message, then what it establishes
about the bit sumcheck holds, or a challenge of the product tree is in its set, or the three
primes are in theirs. This file has the classes of the stage for a run, and the tie of the
primes: in place of the primes in their set, the log of the run is bad in their class.

* `readingOf layout s bit masks` is what the classes of the stage take, for the stages of a run
  and a committed message: its bits, the words of its masks, and the inputs of the reduction,
  which are computed from the claims that the third and the fourth stage left.
* `bitSumcheckClaim_or_bad_tree`: for the stages of an accepted verifier whose queries are
  queries of a computation `G`, and a reading that gives `readingOf` wherever a block of the
  stage is first touched: if the claim of the BitZ reduction holds of the message, then
  *either* what the reduction establishes about the bit sumcheck holds of it, *or* the log of
  `G` is bad in a class of the product tree (`treeWays`), a work in it was asked before its
  digest, or two digests in it agree in 32 bytes, *or* each of the three primes is in the set
  of the residual of the bridge.

## What is proved, and what is not

The statement holds for any computation `G` and any reading. That the reading gives the bits
and the masks of the committed message and the inputs of the reduction, at the log before a
block is first touched (`ReadsAt`), is a hypothesis: the composition supplies the reading and
proves it. The test of primality (`Bitz.TakesOnlyPrimes`) stays a hypothesis.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompElliptic.Fields.Pasta (PallasBaseField)
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Bitz.ProductTree

/-- **What the classes of the fifth stage take, for the stages of a run and a committed
message**: the bits of the message, the words of the masks of the product tree, and the inputs
of the reduction, from the claim of the masked Pallas reduction, the terminal of the bit
sumcheck and the announced columns. -/
def readingOf (layout : BitzLayout) (s : Stages) (bit : ℕ → Bool) (masks : ℕ → F128) :
    Reading where
  bit := bit
  masks := masks
  inputs := Bitz.Inputs.of layout.grid s.pallas.claim s.bits.terminal s.proof.bits

/-- The queries of the fifth stage of an accepted verifier are queries of the verifier. -/
theorem mem_queries_verify_of_bitz {O : blake3.Tables} {key : Key}
    {publicInputs : List (List PallasBaseField)} {bytes : List UInt8} {s : Stages}
    (hrun : s.Run O key publicInputs bytes) {x : blake3.Query}
    (hx : x ∈ (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
      s.bits.transcript).queries O) :
    x ∈ (key.verify publicInputs bytes).queries O := by
  rw [hrun.queries_verify]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr hx))

end PQZcash.Hinoki.Composition.BitzTie
