import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.ReplayLeads

/-!
# The computed twins of the families of the sixth stage, with no hypothesis

For each family whose lead plays back from its entries (`Plays.lean`), the replay of its lead
(`ReplayLeads.lean`) finds the data of exactly the runs that lead to a state. That is the lemma
that `Blocks.acceptOfWork_eq` and `weightsAcceptOf_eq` take, so the computed twin of the family's
`Blocks.accept` (or of `weightsAccept`) agrees with it at every argument, with no hypothesis.

The families of `betaLead`, `openingRoundLead`, `deltaLead` and `etaLead` are not here: those
leads run the weights of the bound bits, whose answers the history does not hold, and absorb a
target that depends on them.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open PQZcash.Fields
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing

/-! ## The sacrifice -/

/-- The replay of the lead of the sacrifice: its data at a state, if a run leads there. -/
def tauReach? (c : Circuit) (s : Transcript) :
    Option (List F128 × F128 × List Bitz.Round × F128 × F128) :=
  workReach? 1 (tauLead c ()) (tauEntries c) (tauConsume c) (tauSpell c) s

/-- **The replay of the sacrifice finds the data of exactly the runs that lead to the state.** -/
theorem tauReach?_iff (c : Circuit) (s : Transcript)
    (d : List F128 × F128 × List Bitz.Round × F128 × F128) :
    tauReach? c s = some d
      ↔ ∃ i : Reach 1 (tauLead c), afterWork i.exchange.transcript i.nonce = s ∧ i.data = d :=
  workReach?_iff (spells_tauLead c) (plays_tauLead c) s d

/-- The computed blocks of the sacrifice at a state. -/
def tauAcceptOf (setup : Setup) (c : Circuit) (r : List F128) (s : Transcript)
    (block : List F128) : Bool :=
  Blocks.acceptOfWork (tauReach? c) (tauMemTest setup c) r s block

/-- **The computed blocks of the sacrifice are `Blocks.accept` of its family.** -/
theorem tauAcceptOf_eq (setup : Setup) (c : Circuit) (r : List F128) (s : Transcript)
    (block : List F128) : tauAcceptOf setup c r s block = (tauBlocks setup c).accept r s block :=
  Blocks.acceptOfWork_eq _ (tauReach?_iff c) _ (tauMemTest_iff setup c) r s block

end PQZcash.Hinoki.Composition.RingSwitchTie
