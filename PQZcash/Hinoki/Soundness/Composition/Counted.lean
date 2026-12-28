import PQZcash.Hinoki.Soundness.Composition
import PQZcash.Oracle.Charge

/-!
# The queries that a class counts

A verifier's game may ask queries that no challenge of a class can come from. The game of the
composition asks for the binding points of a commitment before each query that holds one, in the
context of the witness binding. A class whose challenges are sampled in another context has no
challenge among the answers to those queries, so its chance needs to count only the other
queries.

`Counted x` says that the query `x` is not a query to the transcript oracle in the context of
the witness binding. A class is bounded for a computation with at most `n` counted queries
(`ChargeBound Counted`), when its sets are empty for a state in that context.

## What is not here

Which classes have empty sets in the context of the witness binding, and the count of the game:
both are with the classes and the game.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **A query that is not for a binding point**: any query but one to the transcript oracle in
the context of the witness binding. -/
def Counted (x : blake3.Query) : Prop :=
  ¬∃ input : Context × List UInt8, x = ⟨.transcript, input⟩ ∧ input.1 = .witnessBinding

/-- A sample that is not counted is from a state in the context of the witness binding. -/
theorem context_of_not_counted {s : Transcript} {n : ℕ}
    (h : ¬Counted ⟨.transcript, s.sampleQuery n⟩) : s.context = .witnessBinding := by
  obtain ⟨input, hinput, hcontext⟩ := not_not.mp h
  have hquery : s.sampleQuery n = input := eq_of_heq (Sigma.mk.inj hinput).2
  rw [← hquery] at hcontext
  exact hcontext

/-- A sample from a state in the context of the witness binding is not counted. -/
theorem not_counted_sampleQuery {s : Transcript} (hs : s.context = .witnessBinding) (n : ℕ) :
    ¬Counted ⟨.transcript, s.sampleQuery n⟩ :=
  not_not.mpr ⟨s.sampleQuery n, rfl, hs⟩

end PQZcash.Hinoki.Composition
