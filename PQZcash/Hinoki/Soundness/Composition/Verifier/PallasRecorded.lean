import PQZcash.Hinoki.Soundness.Composition.Challenges
import PQZcash.Hinoki.Soundness.Composition.Recorded
import PQZcash.Hinoki.Soundness.Pallas

/-!
# What the circuit transcript records of the masked Pallas exchange

The third stage's exchange (`Pallas.reduce`) keeps its stream in its state. This file shows
that the transcript records the steps that read the stream and sample
(`PQZcash/Hinoki/Soundness/Composition/Recorded.lean`), as far as it goes.

* `pallasFrame` is the frame: two states agree when they have the same transcript, layout,
  counts and forms, whatever is left of their streams.
* `recorded_pallasRead`, `recorded_pallasChallenge` and `recorded_pallasGrind`: a read absorbs
  the 32 bytes that it read, a challenge is the sample that the history gets, and a challenge
  behind a proof of work is the third of three entries, after the sample of the work and the
  nonce. Each is a fixed number of entries, of which the result is a function
  (`of_pallasRead`, `of_pallasGrind`).
* `recorded_pallasConstrain`: adding a form changes nothing of the transcript, and the forms
  of states that agree stay the same.
* `recorded_pallasMaskAt`, `recorded_pallasMaskedProduct` and `recorded_pallasMessage`: steps
  that are built from those. The last reads the count of the messages from the state.

## What is proved, and what is not

Proved: the seven steps above. Not proved: the same of `Pallas.sacrifice`, `Pallas.mul`,
`Pallas.gateRounds`, `Pallas.checkBatchedProducts`, `Pallas.finish` and `Pallas.reduce`, which
are built from these steps by `>>=`, loops and reads of the state, and so of the stage. Until
then no set of the third stage, and none of the fourth, which takes the weights that the third
left, is shown to be fixed by the state of its challenge.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Pallas (Exchange)

/-- **The frame of the masked Pallas exchange**: the state has the circuit transcript, and two
states agree when they are the same but for the bytes of the stream that are not read yet. -/
def pallasFrame : Frame Exchange where
  transcript e := e.transcript
  Agree e e' := e.transcript = e'.transcript ∧ e.layout = e'.layout ∧ e.messages = e'.messages
    ∧ e.products = e'.products ∧ e.checks = e'.checks
  transcript_eq h := h.1

/-- **What an accepted read leaves**: 32 bytes of the stream that are the encoding of the
element are absorbed. -/
theorem of_pallasRead {O : blake3.Tables} {e last : Exchange} {v : Fp}
    (h : Pallas.read.result O e = .ok (v, last)) :
    ∃ message rest, (ByteCodec.ofBytesList? message : Option Fp) = some v
      ∧ last = { e with bytes := rest, transcript := e.transcript.absorb message } := by
  unfold Pallas.read at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i message rest _
    split at h
    · rename_i value hvalue
      obtain ⟨_, state, hset, hpure⟩ := Step.of_result_bind h
      rw [Pallas.result_set, Except.ok.injEq, Prod.mk.injEq] at hset
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hpure
      exact ⟨message, rest, by rw [hvalue, hpure.1], by rw [← hpure.2, ← hset.2]⟩
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- **A read is recorded**: the transcript absorbs the bytes that it read. -/
theorem recorded_pallasRead : pallasFrame.Recorded Pallas.read := by
  refine Frame.Recorded.of_appended 1
    (fun entries => match entries with
      | [.absorbed message] => ((ByteCodec.ofBytesList? message : Option Fp)).getD 0
      | _ => 0) ?_ ?_
  · intro O e v last h
    obtain ⟨message, rest, hvalue, rfl⟩ := of_pallasRead h
    exact ⟨[.absorbed message], rfl, rfl, rfl, by simp [hvalue]⟩
  · intro O O' e e' v v' last last' hagree h h' htranscript
    obtain ⟨message, rest, -, rfl⟩ := of_pallasRead h
    obtain ⟨message', rest', -, rfl⟩ := of_pallasRead h'
    exact ⟨htranscript, hagree.2⟩

/-- A masked message is recorded. -/
theorem recorded_pallasMaskAt (index : ℕ) : pallasFrame.Recorded (Pallas.maskAt index) :=
  recorded_pallasRead.bind fun _ => Frame.Recorded.pure _

/-- **A message of the gate sumcheck is recorded.** It reads the count of the messages from
the state, which states that agree share. -/
theorem recorded_pallasMessage : pallasFrame.Recorded Pallas.message := by
  refine Frame.Recorded.of_state
    (fun e => if e.messages = e.layout.messages then Step.refuse else Pallas.maskAt e.messages)
    (fun e => if e.messages = e.layout.messages then e else { e with messages := e.messages + 1 })
    ?_ ?_ ?_ ?_
  · intro O e
    unfold Pallas.message
    rw [Step.result_bind, Step.result_get]
    dsimp only
    split
    · rw [Step.result_bind, Step.result_refuse, Step.result_refuse]
    · rw [Step.result_bind, Pallas.result_set]
  · intro e
    change (ite _ _ _ : Exchange).transcript = _
    split <;> rfl
  · rintro e e' ⟨ht, hl, hm, hp, hc⟩
    have hcond : (e.messages = e.layout.messages) ↔ (e'.messages = e'.layout.messages) := by
      rw [hm, hl]
    refine ⟨?_, by simp only [hm, hl]⟩
    by_cases hfull : e.messages = e.layout.messages
    · simp only [hfull, hcond.mp hfull, ↓reduceIte]
      exact ⟨ht, hl, hm, hp, hc⟩
    · simp only [hfull, mt hcond.mpr hfull, ↓reduceIte]
      exact ⟨ht, hl, congrArg (· + 1) hm, hp, hc⟩
  · intro e
    split
    · exact Frame.Recorded.refuse
    · exact recorded_pallasMaskAt _

/-! ## A challenge, with and without a proof of work -/

/-- The challenge that sampled bytes give: the integer that they spell, in the field. -/
def challengeOfBytes (bytes : List UInt8) : Fp := ((ofListLE bytes : ℕ) : Fp)

/-- **A challenge is recorded**: it is the sample that the history gets. -/
theorem recorded_pallasChallenge : pallasFrame.Recorded Pallas.challenge := by
  refine Frame.Recorded.of_appended 1
    (fun entries => match entries with
      | [.sampled bytes] => challengeOfBytes bytes
      | _ => 0) ?_ ?_
  · intro O e x last h
    rw [result_challenge, Except.ok.injEq, Prod.mk.injEq] at h
    refine ⟨[.sampled ((e.transcript.sample 64).runTables O).1.toList], rfl, ?_, ?_, ?_⟩
    · rw [← h.2]
      rfl
    · rw [← h.2]
      rfl
    · rw [← h.1]
      rfl
  · intro O O' e e' x x' last last' hagree h h' htranscript
    rw [result_challenge, Except.ok.injEq, Prod.mk.injEq] at h h'
    rw [← h.2] at htranscript ⊢
    rw [← h'.2] at htranscript ⊢
    exact ⟨htranscript, hagree.2⟩

/-- **What an accepted challenge behind a proof of work leaves**: the stream loses the 8 bytes
of the nonce, and the transcript gets the 32 bytes that the work sampled, the nonce, and the
64 bytes of the challenge. -/
theorem of_pallasGrind {O : blake3.Tables} {e last : Exchange} {x : Fp}
    (h : Pallas.grind.result O e = .ok (x, last)) :
    ∃ (nonce : UInt64) (rest : List UInt8) (seed : Vector UInt8 32) (bytes : Vector UInt8 64),
      x = challengeOfBytes bytes.toList
        ∧ last = { e with
          bytes := rest
          transcript := ⟨e.transcript.context,
            e.transcript.history ++ [.sampled seed.toList]
              ++ [.absorbed (encodeU64 nonce.toNat)] ++ [.sampled bytes.toList]⟩ } := by
  unfold Pallas.grind at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i nonce rest _
    obtain ⟨checked, state, hlift, h⟩ := Step.of_result_bind h
    have hlift' : (Except.ok ((e.transcript.checkCircuitWork
        (UInt64.ofNat (ofListLE nonce))).runTables O, e)
        : Except Exchange (Option Transcript × Exchange)) = .ok (checked, state) := by
      rw [← hlift]
      exact (Pallas.result_lift (O := O) _ e).symm
    rw [Except.ok.injEq, Prod.mk.injEq] at hlift'
    obtain ⟨hchecked, rfl⟩ := hlift'
    cases checked with
    | some transcript =>
      obtain ⟨_, state, hset, hchallenge⟩ := Step.of_result_bind h
      rw [Pallas.result_set, Except.ok.injEq, Prod.mk.injEq] at hset
      rw [← hset.2, result_challenge, Except.ok.injEq, Prod.mk.injEq] at hchallenge
      obtain ⟨ht, -, -⟩ := Transcript.of_checkCircuitWork hchecked
      refine ⟨UInt64.ofNat (ofListLE nonce), rest, ((e.transcript.sample 32).runTables O).1,
        ((transcript.sample 64).runTables O).1, ?_, ?_⟩
      · rw [← hchallenge.1]
        rfl
      · rw [← hchallenge.2, ht]
        rfl
    | none =>
      obtain ⟨sampled, state', -, hthrow⟩ := Step.of_result_bind h
      rw [Pallas.result_throw] at hthrow
      exact absurd hthrow (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-- **A challenge behind a proof of work is recorded**: it is the third of the three entries
that the history gets. -/
theorem recorded_pallasGrind : pallasFrame.Recorded Pallas.grind := by
  refine Frame.Recorded.of_appended 3
    (fun entries => match entries with
      | [_, _, .sampled bytes] => challengeOfBytes bytes
      | _ => 0) ?_ ?_
  · intro O e x last h
    obtain ⟨nonce, rest, seed, bytes, rfl, rfl⟩ := of_pallasGrind h
    exact ⟨[.sampled seed.toList, .absorbed (encodeU64 nonce.toNat), .sampled bytes.toList],
      rfl, rfl, by simp [pallasFrame], rfl⟩
  · intro O O' e e' x x' last last' hagree h h' htranscript
    obtain ⟨nonce, rest, seed, bytes, -, rfl⟩ := of_pallasGrind h
    obtain ⟨nonce', rest', seed', bytes', -, rfl⟩ := of_pallasGrind h'
    exact ⟨htranscript, hagree.2⟩

/-! ## The forms -/

/-- **Adding a form is recorded**: it changes nothing of the transcript, and the forms of
states that agree stay the same. -/
theorem recorded_pallasConstrain (value : Pallas.Affine) :
    pallasFrame.Recorded (Pallas.constrain value) := by
  have hresult : ∀ (O : blake3.Tables) (e : Exchange), (Pallas.constrain value).result O e
      = .ok ((), { e with checks := e.checks.push value }) := fun _ _ => rfl
  refine Frame.Recorded.of_appended 0 (fun _ => ()) ?_ ?_
  · intro O e u last h
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact ⟨[], rfl, rfl, (List.append_nil _).symm, rfl⟩
  · intro O O' e e' u u' last last' hagree h h' _
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h h'
    rw [← h.2, ← h'.2]
    obtain ⟨ht, hl, hm, hp, hc⟩ := hagree
    exact ⟨ht, hl, hm, hp, congrArg (·.push value) hc⟩

/-- **A product of two masked forms is recorded**: two reads, and two forms. -/
theorem recorded_pallasMaskedProduct (left right : Pallas.Affine) (start : ℕ) :
    pallasFrame.Recorded (Pallas.maskedProduct left right start) :=
  recorded_pallasRead.bind fun _ => recorded_pallasRead.bind fun _ =>
    (recorded_pallasConstrain _).bind fun _ => (recorded_pallasConstrain _).bind fun _ =>
      Frame.Recorded.pure _

end PQZcash.Hinoki.Composition
