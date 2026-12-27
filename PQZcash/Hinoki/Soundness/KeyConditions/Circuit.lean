import PQZcash.Hinoki.RingSwitch.Claim
import PQZcash.Hinoki.Soundness.BinaryGates.Circuit

/-!
# What `Circuit.read?` gives of the shapes that halo2 cannot build

`Circuit.read?` finds the parts of a binary circuit in its bytes
(`PQZcash/Hinoki/RingSwitch/Circuit.lean`), and the sixth stage of the verifier takes the
circuit of a key from it (`Key.ringSwitchSetup?`). It refuses a shape that halo2 cannot build,
and at which halo2's verifier stops where the Lean one would go on: a binding wider than 255
bits. This file proves that a circuit that `read?` returns does not have it, and so neither
does the circuit that the stage takes from a key.

## What is proved, and what is not

Proved: no binding of a circuit that `read?` returns is wider than 255 bits
(`width_le_of_read?`), and the circuit that the sixth stage takes from a key is one that
`read?` returned (`read?_of_ringSwitchSetup?`), so it has no wider binding either
(`width_le_of_ringSwitchSetup?`).

Not proved: that halo2 builds no such circuit. The docstring of `Circuit.readPlacement` gives
the lines of the Rust.
-/

namespace PQZcash.Hinoki.RingSwitch.Gates

/-! ## The width of a binding -/

/-- No binding of a placement that `Circuit.readPlacement` returns is wider than 255 bits. -/
theorem width_le_of_readPlacement {bytes : ByteArray} {bits position last : ℕ}
    {placement : Placement}
    (h : Circuit.readPlacement bytes bits position = some (some placement, last)) :
    ∀ binding ∈ placement.bindings, binding.width ≤ 255 := by
  unfold Circuit.readPlacement at h
  split at h
  · dsimp only at h
    split at h
    · obtain ⟨bindings, -, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · rename_i hall
        rw [Option.some.injEq, Prod.mk.injEq, Option.some.injEq] at h
        rw [← h.1]
        intro binding hbinding
        -- What was checked of every binding that was found is checked of this one.
        have hbound := Array.all_eq_true_iff_forall_mem.mp hall binding hbinding
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hbound
        exact hbound.1.2
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · -- Bytes that do not go on with a placement give no placement.
    rw [Option.some.injEq, Prod.mk.injEq] at h
    exact absurd h.1 (by simp)

/-- **No binding of a circuit that `Circuit.read?` returns is wider than 255 bits.** So
`boundConstant`, which takes a bit of a constant past its 256 for zero, reads no such bit, as
halo2's verifier reads none. A circuit that is not placed apart has no binding. -/
theorem width_le_of_read? {binary : Relation.BinarySection} {c : Circuit}
    (h : Circuit.read? binary = some c) : ∀ binding ∈ c.bindings, binding.width ≤ 255 := by
  obtain ⟨-, position, last, hplacement⟩ := of_read? h
  unfold Circuit.bindings
  cases hplaced : c.placement with
  | none => exact fun binding hbinding => absurd hbinding (Array.not_mem_empty binding)
  | some placement =>
    rw [hplaced] at hplacement
    exact width_le_of_readPlacement hplacement

/-! ## The circuit of a key -/

/-- The binary circuit that the sixth stage takes from a key is one that `Circuit.read?`
returned, for the binary section of the key's compiled circuit. -/
theorem read?_of_ringSwitchSetup? {key : Key} {setup : Setup} {c : Circuit}
    (hsetup : key.ringSwitchSetup? = some setup) (hcircuit : setup.circuit = some c) :
    ∃ binary, key.relation.binary = some binary ∧ Circuit.read? binary = some c := by
  unfold Key.ringSwitchSetup? at hsetup
  obtain ⟨layout, -, hsetup⟩ := Option.bind_eq_some_iff.mp hsetup
  split at hsetup
  · -- A key without a binary circuit gives the stage none.
    rw [Option.some.injEq] at hsetup
    rw [← hsetup] at hcircuit
    exact absurd hcircuit (by simp)
  · rename_i binary hbinary
    obtain ⟨found, hread, hsetup⟩ := Option.map_eq_some_iff.mp hsetup
    rw [← hsetup, Option.some.injEq] at hcircuit
    rw [← hcircuit]
    exact ⟨binary, hbinary, hread⟩

/-- No binding of the binary circuit that the sixth stage takes from a key is wider than 255
bits. -/
theorem width_le_of_ringSwitchSetup? {key : Key} {setup : Setup} {c : Circuit}
    (hsetup : key.ringSwitchSetup? = some setup) (hcircuit : setup.circuit = some c) :
    ∀ binding ∈ c.bindings, binding.width ≤ 255 := by
  obtain ⟨binary, -, hread⟩ := read?_of_ringSwitchSetup? hsetup hcircuit
  exact width_le_of_read? hread

end PQZcash.Hinoki.RingSwitch.Gates
