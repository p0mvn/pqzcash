import PQZcash.Hinoki.RingSwitch.Claim

/-!
# What the ring switch's setup of a key holds

The ring switch takes from a key its setup (`Key.ringSwitchSetup?`): the witness grid, the masks
that the committed message holds, and the binary circuit that `RingSwitch.Circuit.read?` reads
from the key's binary section. This file proves two facts of it that the honest prover's theorem
needs of every key.

* `counts_of_read?`: a circuit that `read?` returns has the section's numbers of gates and of
  products: `read?` takes the gates from the section, and refuses a circuit whose products the
  section does not count.
* `Key.masks_of_ringSwitchSetup?`: the masks of the setup's binary circuit are those of a layer of
  its rounds (`MaskLayout.forCircuit`), and its gates are the key's (`Relation.binaryGates`).
-/

namespace PQZcash.Hinoki

open RingSwitch

/-- **A circuit that `read?` returns has the section's numbers of gates and of products.** -/
theorem RingSwitch.Circuit.counts_of_read? {binary : Relation.BinarySection} {c : Circuit}
    (h : Circuit.read? binary = some c) : c.gates = binary.gates ∧ c.products = binary.products := by
  unfold Circuit.read? at h
  obtain ⟨-, h⟩ := Option.ite_none_left_eq_some.mp h
  obtain ⟨bindingsAt, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨placement, last⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hcond, h⟩ := Option.ite_none_right_eq_some.mp h
  rw [Option.some.injEq] at h
  rw [← h]
  exact ⟨rfl, hcond.2.2.2.2.1⟩

/-- **The masks of a key's binary circuit are a layer of its rounds, and its gates are the
key's**, for the setup of the ring switch of the key. -/
theorem Key.masks_of_ringSwitchSetup? {key : Key} {setup : Setup}
    (h : key.ringSwitchSetup? = some setup) :
    setup.masks.circuit = setup.circuit.map (fun c => MaskLayout.forCircuit (arity c.products))
      ∧ ∀ c, setup.circuit = some c → c.gates = key.relation.binaryGates := by
  unfold Key.ringSwitchSetup? at h
  obtain ⟨layout, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hbinary
    rw [Option.some.injEq] at h
    subst h
    refine ⟨rfl, fun c hc => absurd hc (by simp)⟩
  · rename_i binary hbinary
    obtain ⟨c, hread, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    obtain ⟨hgates, hproducts⟩ := Circuit.counts_of_read? hread
    refine ⟨?_, fun c' hc' => ?_⟩
    · simp [BinaryMasks.ofLayout, Relation.binaryArity, hbinary, hproducts]
    · obtain rfl := Option.some.inj hc'
      simp [Relation.binaryGates, hbinary, hgates]

end PQZcash.Hinoki
