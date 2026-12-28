import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.BindingLeads
import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.ReplayFamilies

/-!
# The computed twins of the families through the weights of the bound bits

The families of the scalar of the batch (`betaBlocks`), of a round of the opening's sumcheck
(`roundBlocks`), of the 128 weights of the trace packing (`deltaBlocks`) and of its last scalar
(`etaBlocks`) have leads that run the weights of the bound bits. Their replays are against the
oracles of the history with weights that solve the absorbed target (`bindingLeadReplay`), for the
claim whose target the entries spell (`claimOf`). The data of the leads holds no weights, so the
replay finds the data of exactly the runs that lead to the state, and the twins agree with
`Blocks.accept` with no hypothesis.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing

/-! ## The target and the claim -/

/-- The constant of the bindings of no weights is zero. -/
theorem boundConstant_empty (c : Circuit) : c.boundConstant #[] = 0 := by
  rw [boundConstant_eq]
  have hsum : ∀ (l : List BoundBit) (k : ℕ),
      sumFrom (fun index bound => (#[] : Array F128).getD index 0 * bound.constant) l k = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b l ih => intro k; rw [sumFrom, ih]; simp
  exact hsum _ 0

/-- The target of the binary claim, which the first part of the stage absorbs after the weights
of the bound bits. -/
def binaryTarget (setup : Setup) (c : Circuit) (m : BinaryMessages) (w : Array F128) : F128 :=
  (binaryClaim (· * ·) c setup.masks.gkr.words m
    (c.constant (Scale.of (· * ·) (projectionOf (· * ·) m)) (projectionOf (· * ·) m)) w).target

/-- The target is the part that does not take the weights and the constant of the bindings. -/
theorem binaryTarget_eq (setup : Setup) (c : Circuit) (m : BinaryMessages) (w : Array F128) :
    binaryTarget setup c m w = binaryTarget setup c m #[] + c.boundConstant w := by
  simp only [binaryTarget, binaryClaim, boundConstant_empty, add_zero]

/-- The claim of the BitZ reduction with a target and nothing else: the lead takes only its
target. -/
def claimOf (x : F128) : Bitz.SumClaim := { target := x, terms := #[], maskWeights := #[] }

/-! ## The scalar of the batch -/

/-- The number of entries of the sumcheck over the products of a circuit. -/
abbrev binaryOf (c : Circuit) : ℕ := binaryEntries c.gates c.products

/-- **The lead of the scalar of the batch replays**, through the weights. -/
theorem betaReplay (setup : Setup) (c : Circuit) :
    LeadReplay (betaLead setup c) (bindingLeadEntries c (binaryOf c) 0)
      (bindingLeadConsume c (binaryOf c) (binaryConsume c.gates c.products) Consume.none)
      (betaSpell c)
      (bindingTables c (binaryOf c) 0 (binarySpell c.gates c.products) (binaryTarget setup c))
      (bindingParam c (binaryOf c) 0 claimOf) :=
  bindingLeadReplay (A := Bitz.SumClaim.target) (Z := fun m => Pure.pure m) (fun _ => rfl)
    (plays_binaryExchange _ _) (spells_binaryExchange _ _) (fun m => Plays.pure m) (fun _ => rfl)
    (binaryTarget_eq setup c) ((spells_betaLead setup c).of_eq rfl)

/-- The replay of the lead of the scalar of the batch: its data at a state, if a run leaves
it. -/
def betaReach? (setup : Setup) (c : Circuit) (s : Transcript) : Option BinaryMessages :=
  plainReach? (betaLead setup c) (bindingLeadEntries c (binaryOf c) 0)
    (bindingLeadConsume c (binaryOf c) (binaryConsume c.gates c.products) Consume.none)
    (betaSpell c)
    (bindingTables c (binaryOf c) 0 (binarySpell c.gates c.products) (binaryTarget setup c))
    (bindingParam c (binaryOf c) 0 claimOf) s

/-- **The replay of the scalar of the batch finds the data of exactly the runs that leave the
state.** -/
theorem betaReach?_iff (setup : Setup) (c : Circuit) (s : Transcript) (d : BinaryMessages) :
    betaReach? setup c s = some d
      ↔ ∃ i : Lead (betaLead setup c), i.exchange.transcript = s ∧ i.data = d :=
  plainReach?_iff (betaReplay setup c) s d

/-- The computed blocks of the scalar of the batch at a state. -/
def betaAcceptOf (setup : Setup) (c : Circuit) (r : Reading) (s : Transcript)
    (block : List F128) : Bool :=
  Blocks.acceptOfPlain (betaReach? setup c) (betaMemTest setup c) r s block

/-- **The computed blocks of the scalar of the batch are `Blocks.accept` of its family.** -/
theorem betaAcceptOf_eq (setup : Setup) (c : Circuit) (r : Reading) (s : Transcript)
    (block : List F128) : betaAcceptOf setup c r s block = (betaBlocks setup c).accept r s block :=
  Blocks.acceptOfPlain_eq _ (betaReach?_iff setup c) _ (betaMemTest_iff setup c) r s block

end PQZcash.Hinoki.Composition.RingSwitchTie
