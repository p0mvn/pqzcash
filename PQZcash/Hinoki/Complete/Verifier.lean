import PQZcash.Hinoki.Complete.LastStages
import PQZcash.Hinoki.Soundness.Join.RingSwitch.Bitz

/-!
# The verifier accepts an honest prover, from its fifth stage on

`Key.verify` runs seven stages on the bytes of a proof. This file joins the completeness of the
last two (`Complete.Key.lastStages_accept`) to the verifier's own run of the stages before them,
with the fifth stage, the BitZ reduction, as one named hypothesis (`BitzStageAccepts`), in the form
that the completeness of that stage will have: from what the bit sumcheck left, the verifier's
`Key.bitzReduction` accepts the proof's reduction stream, and the claim that it leaves holds of the
committed message (`RingSwitch.Join.BitzHolds`).

* `Key.verify_of_stages`: the verifier accepts if its stages do, one after another, on what each
  left.
* `Key.verify_accepts_of_bitSumcheck`: for bytes on which the verifier's run through the bit
  sumcheck accepts, if the fifth stage accepts with a claim that holds of the committed message,
  and the proof's opening stream is the honest prover's for what the fifth stage left, the
  verifier accepts.

## The conditions of the run

The final statement takes every condition of the honest prover's runs as a hypothesis: for the
last two stages, the conditions that their provers collect (`Stream.Sent.ok`, `BeepStream.Sent.ok`:
each nonce passes at the transcript that the run reaches, the sacrifice challenge of the ring
switch and the first fold challenge of the opening are not zero, and the positions of each level
are found within the limit on samples); for the fifth stage, that it accepts. This is the form of
the last two stages, and the form "accepts, or the honest prover stopped at a state of a list" of
the stages before converts to it: their honest prover stops only at such a state, so that it does
not is a condition of its run.

## What is not proved here

That the stages before the ring switch accept an honest proof on its bytes (the decoding, the
start, the masked Pallas reduction, the bit sumcheck, the BitZ reduction), and that bytes exist
whose decoded opening stream is the honest one for what those stages leave: `Key.verify_accepts_of_
bitSumcheck` takes the verifier's run through the bit sumcheck as given.
-/

namespace PQZcash.Hinoki.Complete

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing

/-- **The verifier accepts if its stages do**: if the verifier's run through the bit sumcheck
accepts the bytes, the BitZ reduction accepts what it left, the ring switch accepts what the
reduction left, and the opening accepts the packed claim and the bytes that the ring switch
left, then `Key.verify` accepts the bytes. -/
theorem Key.verify_of_stages (O : blake3.Tables) {key : Key}
    {publicInputs : List (List CompElliptic.Fields.Pasta.Fp)} {bytes : List UInt8}
    {through : BitSumcheck.Run} {bits : BitSumcheck.Output} {reduction : Bitz.Reduction}
    {output : Output} {opening : Beep.Output}
    (hbits : (key.bitSumcheckOfBytes publicInputs bytes).runTables O = some (.ok through))
    (hbitsOk : through.bits = .ok bits)
    (hreduction : (key.bitzReduction through.pallas.claim bits.terminal through.proof
      bits.transcript).runTables O = some (.ok reduction))
    (hswitch : (key.ringSwitch reduction through.proof).runTables O = some (.ok output))
    (hopening : (key.beepOpening output.packed output.rest).runTables O = some (.ok opening)) :
    (key.verify publicInputs bytes).runTables O = true := by
  unfold PQZcash.Hinoki.Key.verify
  rw [runTables_bind, Key.runTables_beepOfBytes, Key.runTables_ringSwitchOfBytes,
    Key.runTables_bitzOfBytes, hbits]
  simp only [Option.map_some, Except.map]
  rw [hbitsOk]
  simp only [hreduction, hswitch, hopening, runTables_pure, Beep.accepted]

/-- **The fifth stage accepts the honest prover**, for what the verifier's run through the bit
sumcheck left: the verifier's BitZ reduction (`Key.bitzReduction`) accepts the proof's reduction
stream with a reduction whose claim holds of the committed message for the key's layout
(`RingSwitch.Join.BitzHolds`) and has a weight for each mask of its transcript. The completeness of
the fifth stage gives it, for the honest prover's reduction stream and from the claim that the bit
sumcheck leaves (`Bitz.Join.BitSumcheckClaim`), where that prover is not stopped. -/
structure BitzStageAccepts (O : blake3.Tables) (key : Key) (layout : BitzLayout)
    (message : List F128) (through : BitSumcheck.Run) (bits : BitSumcheck.Output) where
  /-- What the fifth stage leaves. -/
  reduction : Bitz.Reduction
  /-- The verifier's fifth stage accepts with it. -/
  accepts : (key.bitzReduction through.pallas.claim bits.terminal through.proof
    bits.transcript).runTables O = some (.ok reduction)
  /-- Its claim holds of the committed message, for the key's layout. -/
  holds : RingSwitch.Join.BitzHolds layout reduction.claim message
  /-- Its claim has a weight for each mask of the transcript of the product tree. -/
  masks : reduction.claim.maskWeights.size = layout.gkr.words

/-- **The verifier accepts an honest prover, from its fifth stage on.** Fix the oracles, the honest
prover's nonces, a key with a layout of the BitZ reduction, a setup for the ring switch and a policy
that passes the check of its levels, and the committed message. Let the verifier's run through the
bit sumcheck accept the bytes of a proof, and the fifth stage accept the honest prover with a claim
that holds of the message (`BitzStageAccepts`). Let the proof's opening stream be the honest
prover's for what the fifth stage left, under the conditions of the last two stages
(`Key.lastStages_accept`). Then `Key.verify` accepts the bytes. -/
theorem Key.verify_accepts_of_bitSumcheck (O : blake3.Tables) (nonce : Transcript → ℕ → UInt64)
    {key : Key} {layout : BitzLayout} (hlayoutKey : key.bitz? = some layout) {setup : Setup}
    (hsetup : key.ringSwitchSetup? = some setup) {p : Beep.Policy}
    (hpolicy : key.policy? = some p) (hlevels : p.levelsCheck = true)
    (hstop : ∀ c, setup.circuit = some c → c.stop ≤ 2 ^ setup.grid.logBits)
    (hlayout : setup.masks.circuit
      = setup.circuit.map fun c => MaskLayout.forCircuit (arity c.products))
    {message : List F128} (hdata : message.length = p.dataWords)
    (hbinary : RingSwitch.Join.BinaryHolds setup.circuit setup.masks.witnessWords message)
    (htriples : ∀ c, setup.circuit = some c →
      Complete.RingSwitch.TriplesHold
        (fun k => masksOf setup.masks.witnessWords (wordOf message) (setup.masks.gkr.words + k))
        (1 + 2 * arity c.products))
    (hsquare : Complete.RingSwitch.BlindSquared setup message) (pad : ℕ → F128)
    {publicInputs : List (List CompElliptic.Fields.Pasta.Fp)} {bytes : List UInt8}
    {through : BitSumcheck.Run} {bits : BitSumcheck.Output}
    (hbits : (key.bitSumcheckOfBytes publicInputs bytes).runTables O = some (.ok through))
    (hbitsOk : through.bits = .ok bits)
    (h5 : BitzStageAccepts O key layout message through bits) {extended : Array F128}
    (hextend : Beep.Mask.extend (· * ·) p.maskLayout (Beep.blake3Mixer through.proof.mixerSeed)
      Beep.bounds.scales
      (honestPacked O nonce key setup h5.reduction message through.proof).weights = .ok extended)
    (hbinding : Beep.evaluationsAt p ((Beep.bindingPoints p
        (honestPacked O nonce key setup h5.reduction message through.proof)).runTables O).points
      (Opening.honestMessage p through.proof.mixerSeed pad message)
      = Beep.bindingClaims through.proof.bindingValues)
    {firstSalt secondSalt : ℕ → Digest}
    (hroot : through.proof.root = Opening.tree O (Opening.rowLeaf O firstSalt
      (Opening.firstRow p (Opening.honestMessage p through.proof.mixerSeed pad message)))
      p.firstSecurity.positions.log2 0)
    (hopening : through.proof.opening
      = (ringSwitchSent O nonce key setup h5.reduction message through.proof).bytes
        ++ (openingSent O nonce p (honestPacked O nonce key setup h5.reduction message through.proof)
          extended (Opening.honestMessage p through.proof.mixerSeed pad message) firstSalt
          secondSalt).bytes)
    (hok : (ringSwitchSent O nonce key setup h5.reduction message through.proof).ok
      ∧ (openingSent O nonce p (honestPacked O nonce key setup h5.reduction message through.proof)
        extended (Opening.honestMessage p through.proof.mixerSeed pad message) firstSalt
        secondSalt).ok) :
    (key.verify publicInputs bytes).runTables O = true := by
  have hclaim := (RingSwitch.Join.bitzHolds_iff_claimHolds hsetup hlayoutKey h5.reduction.claim
    message).mp h5.holds
  have harithmetic : h5.reduction.claim.maskWeights.size = setup.masks.gkr.words := by
    obtain ⟨layout', hlayout', -, hmasks⟩ := Key.of_ringSwitchSetup? hsetup
    rw [hlayoutKey, Option.some.injEq] at hlayout'
    subst hlayout'
    rw [hmasks]
    exact h5.masks
  obtain ⟨output, opening, hswitch, hopen⟩ := Key.lastStages_accept O nonce hsetup hpolicy hlevels
    hstop hlayout harithmetic hdata hclaim hbinary htriples hsquare pad hextend hbinding hroot
    hopening hok
  exact Key.verify_of_stages O hbits hbitsOk h5.accepts hswitch hopen

end PQZcash.Hinoki.Complete
