import PQZcash.Hinoki.Complete.Verifier

/-!
# The honest prover's proof

`Complete.Key.verify_accepts` (`PQZcash/Hinoki/Complete/Verifier.lean`) takes a proof whose
streams are the honest provers' for what the stages before them leave. This file builds that proof
as one value (`honestProof`), as a function of the oracles' tables: the header (the commitment's
root, the mixer's seed, the binding evaluations, the start's nonce), and then each stream in the
verifier's order, from the transcript that the stages before it leave.

* the Pallas stream: what `honestPallasReduction` writes from the start's transcript;
* the bit sumcheck: `honestBits` of the rounds that `honestBitSumcheck` sends, for what the
  verifier's third stage left;
* the reduction stream: a choice of the prover (`Choices.reduction`), until the fifth stage has an
  honest prover;
* the opening stream: what the honest provers of the ring switch and of the opening write, for what
  the verifier's fifth stage left.

Each stream is put into the proof after the ones before it (`withPallas`, `withBits`,
`withReduction`, `withOpening`), and a stage of the verifier reads only its own stream and the
fields before it, so the stages before a stream return on the whole proof what they return on the
proof without it (`startTranscript_honestProof`, `pallasReduction_honestProof`, …). That is what
makes the streams one proof.
-/

namespace PQZcash.Hinoki.Complete

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing

/-- **What an honest prover chooses**: the nonce of the start for the circuit transcript, the
nonces of the later proofs of work, the mixer's seed, the pads of the mask, the salts of the rows of
the two levels of the opening, and the reduction stream (until the fifth stage has a prover). -/
structure Choices where
  /-- The nonce of the start, for the circuit transcript after its header. -/
  startNonce : Transcript → UInt64
  /-- The nonces of the later proofs of work, for the transcript and the number of bits. -/
  nonce : Transcript → ℕ → UInt64
  /-- The seed of the mask mixer. -/
  seed : Vector UInt8 32
  /-- The pads of the compact mask. -/
  pad : ℕ → F128
  /-- The salts of the rows of the opening's first level. -/
  firstSalt : ℕ → Digest
  /-- The salts of the rows of the opening's second level. -/
  secondSalt : ℕ → Digest
  /-- The reduction stream. -/
  reduction : List UInt8

/-- A packed claim with only a root and a seed, which is all that the binding points read. -/
def bindingStub (root seed : Vector UInt8 32) : PackedClaim where
  root := root
  mixerSeed := seed
  bindingValues := Vector.replicate 32 0
  context := Vector.replicate 32 0
  weights := #[]
  target := 0

/-- **The root of the honest commitment**: the tree of the salted rows of the code of the message
that hides the committed message under the pads. -/
def honestRoot (O : blake3.Tables) (p : Beep.Policy) (message : List F128) (c : Choices) :
    Vector UInt8 32 :=
  Opening.tree O (Opening.rowLeaf O c.firstSalt
    (Opening.firstRow p (Opening.honestMessage p c.seed c.pad message)))
    p.firstSecurity.positions.log2 0

/-- **The honest binding evaluations**: the evaluations of the committed message at the binding
points that the witness binding samples, as two field elements in 32 bytes. -/
def honestBindingValues (O : blake3.Tables) (p : Beep.Policy) (message : List F128)
    (c : Choices) : Vector UInt8 32 :=
  Beep.bindingBytes
    ((Beep.evaluationsAt p ((Beep.bindingPoints p
      (bindingStub (honestRoot O p message c) c.seed)).runTables O).points
      (Opening.honestMessage p c.seed c.pad message)).getD 0 0)
    ((Beep.evaluationsAt p ((Beep.bindingPoints p
      (bindingStub (honestRoot O p message c) c.seed)).runTables O).points
      (Opening.honestMessage p c.seed c.pad message)).getD 1 0)

/-- The header of the honest proof without its nonce, and with empty streams. -/
def headerProof (O : blake3.Tables) (p : Beep.Policy) (message : List F128) (c : Choices) :
    Proof where
  root := honestRoot O p message c
  mixerSeed := c.seed
  bindingValues := honestBindingValues O p message c
  nonce := 0
  pallas := []
  bits := { columns := Vector.replicate 25 0, rounds := [] }
  reduction := []
  opening := []

/-- **The header of the honest proof**, with the nonce of the start for its circuit transcript. -/
def startProof (O : blake3.Tables) (key : Key) (publicInputs : List (List CompElliptic.Fields.Pasta.Fp))
    (p : Beep.Policy) (message : List F128) (c : Choices) : Proof :=
  { headerProof O p message c with
    nonce := c.startNonce
      (Verifier.circuitTranscript key.header publicInputs (headerProof O p message c)) }

section Streams

variable (O : blake3.Tables) (key : Key) (P : Composition.KeyParts key)
  (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (message : List F128) (c : Choices)

/-- **The proof with the honest Pallas stream**: what the honest prover of the third stage writes
from the transcript that the start leaves, for the slots of the message's bits and the pads of the
Pallas reduction. It is empty where that prover is stopped. -/
noncomputable def withPallas (q : Proof) : Proof :=
  { q with
    pallas :=
      match (honestPallasReduction O key publicInputs (startTranscript O key publicInputs q)
          (Bitz.Join.slotValues key.relation (Composition.bitsOfMessage P message))
          (Bitz.Bridge.pallasPad P.layout (Composition.bitsOfMessage P message))).result O
          (honestPallasStart key ((key.relation.batch publicInputs
            (startTranscript O key publicInputs q)).runTables O).2) with
      | .ok (_, e') => e'.bytes
      | .error _ => [] }

/-- **The proof with the honest bit sumcheck**: the honest prover's columns and rounds, for what
the verifier's third stage left. It is the proof's where that stage refuses or that prover is
stopped. -/
noncomputable def withBits (q : Proof) : Proof :=
  { q with
    bits :=
      match (key.pallasReduction publicInputs q (startTranscript O key publicInputs q)).runTables
          O with
      | .ok out =>
        match (honestBitSumcheck O key out.batch.words P.layout
            (Composition.bitsOfMessage P message)).result O out.transcript with
        | .ok (sent, _) =>
          honestBits key.relation out.batch.words P.layout (Composition.bitsOfMessage P message)
            sent.2.1
        | .error _ => q.bits
      | .error _ => q.bits }

/-- The proof with the prover's reduction stream. -/
def withReduction (q : Proof) : Proof := { q with reduction := c.reduction }

/-- **What the verifier's fifth stage leaves** on a proof, from its start: the reduction, if the
stages through the fifth accept. -/
def reductionOf (q : Proof) : Option Bitz.Reduction :=
  match (key.pallasReduction publicInputs q (startTranscript O key publicInputs q)).runTables O with
  | .ok out =>
    match (key.bitSumcheck out.batch.words q out.transcript).runTables O with
    | .ok bits =>
      match (key.bitzReduction out.claim bits.terminal q bits.transcript).runTables O with
      | some (.ok reduction) => some reduction
      | _ => none
    | .error _ => none
  | .error _ => none

/-- **The proof with the honest opening stream**: what the honest provers of the ring switch and of
the opening write, for what the verifier's fifth stage left and the extended weights of the packed
claim of the ring switch's honest run. It is empty where the fifth stage refuses or the weights do
not extend. -/
noncomputable def withOpening (q : Proof) : Proof :=
  { q with
    opening :=
      match reductionOf O key publicInputs q with
      | some reduction =>
        match Beep.Mask.extend (· * ·) P.policy.maskLayout (Beep.blake3Mixer q.mixerSeed)
            Beep.bounds.scales (honestPacked O c.nonce key P.setup reduction message q).weights with
        | .ok extended =>
          (ringSwitchSent O c.nonce key P.setup reduction message q).bytes
            ++ (openingSent O c.nonce P.policy (honestPacked O c.nonce key P.setup reduction message q)
              extended (Opening.honestMessage P.policy q.mixerSeed c.pad message) c.firstSalt
              c.secondSalt).bytes
        | .error _ => []
      | none => [] }

/-- **The honest prover's proof**: the header, and then the four streams in the verifier's order,
each from what the stages before it leave. -/
noncomputable def honestProof : Proof :=
  withOpening O key P publicInputs message c
    (withReduction c (withBits O key P publicInputs message
      (withPallas O key P publicInputs message (startProof O key publicInputs P.policy message c))))

end Streams

/-! ## The stages read only what comes before -/

/-- The start reads only the header, so its transcript is the same on the honest proof. -/
theorem startTranscript_honestProof (O : blake3.Tables) (key : Key) (P : Composition.KeyParts key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (message : List F128)
    (c : Choices) :
    startTranscript O key publicInputs (honestProof O key P publicInputs message c)
      = startTranscript O key publicInputs (startProof O key publicInputs P.policy message c) :=
  rfl

section Reads

variable (O : blake3.Tables) (key : Key) (P : Composition.KeyParts key)
  (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (message : List F128) (c : Choices)

/-- The proof through its Pallas stream. -/
noncomputable def pallasProof : Proof :=
  withPallas O key P publicInputs message (startProof O key publicInputs P.policy message c)

/-- The proof through its reduction stream. -/
noncomputable def reductionProof : Proof :=
  withReduction c (withBits O key P publicInputs message (pallasProof O key P publicInputs message c))

/-- **The third stage reads only the Pallas stream.** -/
theorem pallasReduction_congr {p q : Proof} (h : p.pallas = q.pallas) (t : Transcript) :
    key.pallasReduction publicInputs p t = key.pallasReduction publicInputs q t := by
  unfold Key.pallasReduction
  rw [h]

/-- **The fourth stage reads only the bit sumcheck.** -/
theorem bitSumcheck_congr {p q : Proof} (h : p.bits = q.bits)
    (words : Array CompElliptic.Fields.Pasta.Fp) (t : Transcript) :
    key.bitSumcheck words p t = key.bitSumcheck words q t := by
  unfold Key.bitSumcheck Key.bitSumcheckWithin
  rw [h]

/-- **The fifth stage reads the header, the bit sumcheck and the reduction stream.** -/
theorem bitzReduction_congr {p q : Proof} (hroot : p.root = q.root)
    (hseed : p.mixerSeed = q.mixerSeed) (hvalues : p.bindingValues = q.bindingValues)
    (hbits : p.bits = q.bits) (hreduction : p.reduction = q.reduction) (pallas : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (t : Transcript) :
    key.bitzReduction pallas terminal p t = key.bitzReduction pallas terminal q t := by
  unfold Key.bitzReduction Key.bitzReductionWithin Key.bitzReductionUsing Bitz.runExchange
    Bitz.header
  rw [hroot, hseed, hvalues, hbits, hreduction]

/-- **The honest prover of the ring switch starts from the header and the reduction stream.** -/
theorem ringSwitchSent_congr {p q : Proof} (hroot : p.root = q.root)
    (hseed : p.mixerSeed = q.mixerSeed) (hvalues : p.bindingValues = q.bindingValues)
    (hreduction : p.reduction = q.reduction) (nonce : Transcript → ℕ → UInt64) (setup : Setup)
    (reduction : Bitz.Reduction) :
    ringSwitchSent O nonce key setup reduction message p
      = ringSwitchSent O nonce key setup reduction message q := by
  unfold ringSwitchSent RingSwitch.start Bitz.header
  rw [hroot, hseed, hvalues, hreduction]

/-- The packed claim of the ring switch's honest run reads the same of the proof. -/
theorem honestPacked_congr {p q : Proof} (hroot : p.root = q.root)
    (hseed : p.mixerSeed = q.mixerSeed) (hvalues : p.bindingValues = q.bindingValues)
    (hreduction : p.reduction = q.reduction) (nonce : Transcript → ℕ → UInt64) (setup : Setup)
    (reduction : Bitz.Reduction) :
    honestPacked O nonce key setup reduction message p
      = honestPacked O nonce key setup reduction message q := by
  unfold honestPacked
  rw [ringSwitchSent_congr O key message hroot hseed hvalues hreduction]
  unfold Complete.RingSwitch.packedOf
  rw [hroot, hseed, hvalues]

end Reads

/-! ## What the header reads -/

/-- **The circuit transcript reads only the proof's root, seed and binding values.** -/
theorem circuitTranscript_congr (key : Verifier.KeyHeader)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) {p q : Proof}
    (hroot : p.root = q.root) (hseed : p.mixerSeed = q.mixerSeed)
    (hvalues : p.bindingValues = q.bindingValues) :
    Verifier.circuitTranscript key publicInputs p = Verifier.circuitTranscript key publicInputs q := by
  unfold Verifier.circuitTranscript Verifier.header
  rw [hroot, hseed, hvalues]

/-- **The binding points read only the claim's root and seed.** -/
theorem bindingPoints_congr (p : Beep.Policy) {claim claim' : PackedClaim}
    (hroot : claim.root = claim'.root) (hseed : claim.mixerSeed = claim'.mixerSeed) :
    Beep.bindingPoints p claim = Beep.bindingPoints p claim' := by
  unfold Beep.bindingPoints Beep.policyHeader
  rw [hroot, hseed]

/-- The witness binding samples as many points as it is asked for. -/
theorem length_samplePoints (O : blake3.Tables) :
    ∀ (n : ℕ) (t : Transcript), ((Beep.samplePoints n t).runTables O).points.length = n
  | 0, _ => rfl
  | n + 1, t => by
    simp only [Beep.samplePoints, runTables_bind, runTables_pure, List.length_cons]
    rw [length_samplePoints O n]

/-- The evaluations at the two binding points are two. -/
theorem evaluationsAt_bindingPoints (O : blake3.Tables) (p : Beep.Policy) (claim : PackedClaim)
    (message : List F128) :
    Beep.evaluationsAt p ((Beep.bindingPoints p claim).runTables O).points message
      = [(Beep.evaluationsAt p ((Beep.bindingPoints p claim).runTables O).points message).getD 0 0,
        (Beep.evaluationsAt p ((Beep.bindingPoints p claim).runTables O).points message).getD 1 0]
    := by
  have hlen : (Beep.evaluationsAt p ((Beep.bindingPoints p claim).runTables O).points
      message).length = 2 := by
    rw [Beep.evaluationsAt, List.length_map]
    exact length_samplePoints O 2 _
  match h : Beep.evaluationsAt p ((Beep.bindingPoints p claim).runTables O).points message,
    hlen with
  | [a, b], _ => rfl

/-! ## The fields of the honest proof -/

section Fields

variable (O : blake3.Tables) (key : Key) (P : Composition.KeyParts key)
  (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (message : List F128) (c : Choices)

/-- The header of the honest proof. -/
theorem honestProof_header :
    (honestProof O key P publicInputs message c).root = honestRoot O P.policy message c
      ∧ (honestProof O key P publicInputs message c).mixerSeed = c.seed
      ∧ (honestProof O key P publicInputs message c).bindingValues
        = honestBindingValues O P.policy message c
      ∧ (honestProof O key P publicInputs message c).nonce
        = c.startNonce (Verifier.circuitTranscript key.header publicInputs
          (headerProof O P.policy message c)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The honest proof's streams before the opening are those of the proof through the reduction
stream. -/
theorem honestProof_streams :
    (honestProof O key P publicInputs message c).pallas
        = (pallasProof O key P publicInputs message c).pallas
      ∧ (honestProof O key P publicInputs message c).bits
        = (reductionProof O key P publicInputs message c).bits
      ∧ (honestProof O key P publicInputs message c).reduction = c.reduction
      ∧ (reductionProof O key P publicInputs message c).pallas
        = (pallasProof O key P publicInputs message c).pallas := by
  simp only [honestProof, withOpening, withReduction, withBits, reductionProof, pallasProof,
    and_self]

end Fields

end PQZcash.Hinoki.Complete
