module

public import PQZcash.Hinoki.ZK.FiatShamirTrees
public import PQZcash.Hinoki.ZK.JunkLoop

@[expose] public section

/-!
# Stages whose number of rounds is random

A proof of work makes the number of queries of a stage random: the prover asks the transcript oracle
at nonce `0, 1, …` until an answer is accepted. This file has the lemmas on such a stage that the
retry theorem with an early opening uses (`FiatShamirOpen.lean`).

* A stage is one chain of queries to the transcript oracle with a stop rule (`fsRoundsHalt`). The
  rule ends the stage when its schedule is complete, when a search for a nonce reached its cap, or
  when the prover aborts. A round of a search asks at the next nonce, and the rounds after a search
  read the accepted nonce as the number of blocks of that search.
* `cutTape` is the part of a tape that the chain consumed.
* `ViewClean`: the shape of the transcript inputs of a view. An input holds the first root, or it is
  an input of a search.
* `fsJunk₂_junkHit_le_of_clean`: the probability that a fixed cache holds an entry of a discarded
  attempt, on average over the blocks of the attempt. For a fixed view the bound fails, since the
  inputs of its searches are then fixed.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open MeasureTheory
open scoped ENNReal

universe uι ud

/-! ## The consumed blocks of a tape -/

/-- The blocks that a chain with the stop rule `stop` consumes from a tape. -/
def cutTape {B : Type*} (stop : List B → Bool) (tape : List B) : List B :=
  tape.take (haltLen stop [] tape)

/-- A chain consumes at most the tape. -/
theorem cutTape_length_le {B : Type*} (stop : List B → Bool) (tape : List B) :
    (cutTape stop tape).length ≤ tape.length := by
  rw [cutTape, List.length_take]
  exact Nat.min_le_right _ _

/-- The inputs of the first rounds of a chain are the inputs of the chain on the first blocks. -/
theorem chainInputs_take {T B : Type*} (next : List B → T) (bs tail : List B) (s : ℕ) :
    (chainInputs next bs tail).take s = chainInputs next bs (tail.take s) := by
  induction tail generalizing bs s with
  | nil => simp [chainInputs]
  | cons b tail ih =>
    cases s with
    | zero => simp [chainInputs]
    | succ s => simp [chainInputs, ih]

section Work

variable {ι : Type uι} {spec : OracleSpec.{uι, ud, 0} ι} {τ ℓ : ι}
  {Salt Row V Tr₁ Tr₂ R₁ R₂ Out : Type} {m₁ m₂ : ℕ}
  {F : FSFormat₂ spec τ ℓ Salt Row V Tr₁ Tr₂ R₁ R₂ Out m₁ m₂} {Ω : Type}

variable [Fintype Salt] [Nonempty Salt] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-! ## The inputs of the theorem, from the root of the first tree -/

section Guess

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]

variable (F) in
/-- The transcript inputs of a view are in order for a cache `K`: for all roots, the inputs of a
stage are distinct, no input of the first stage is one of the second, and an input that `K`
holds holds the first root (`rootOf`). A view of a prover without a search is in order for
every cache when each input holds the root. With a search it is not: two searches with the same
seed ask the same inputs, and an input of a search holds a digest and not the root. -/
structure ViewClean (rootOf : spec.domain τ → R₁) (v : V) (K : spec.Log) : Prop where
  nodup₁ : ∀ r₁, (F.inputs₁ r₁ v).Nodup
  nodup₂ : ∀ r₁ r₂, (F.inputs₂ r₁ r₂ v).Nodup
  disj : ∀ r₁ r₂, ∀ t ∈ F.inputs₁ r₁ v, t ∉ F.inputs₂ r₁ r₂ v
  root₁ : ∀ r₁, ∀ t ∈ F.inputs₁ r₁ v, (⟨τ, t⟩ : spec.Query) ∈ K.keys → rootOf t = r₁
  root₂ : ∀ r₁ r₂, ∀ t ∈ F.inputs₂ r₁ r₂ v, (⟨τ, t⟩ : spec.Query) ∈ K.keys → rootOf t = r₁

omit [Fintype Salt] [Nonempty Salt] in
/-- A fixed cache `K` rarely holds an entry of a discarded attempt whose view is in order for
`K`: with probability at most `ν₁ + qK τ * ρ + ν₂`, wherever the attempt stopped. `ν₁` and `ν₂`
bound the chance that `K` holds a new input of a tree, and `ρ` the chance that the first root
equals a fixed value. -/
theorem fsJunk₂_junkHit_le_of_clean {n₁ : ℕ} {qT₁ qT₂ qL qK : ι → ℕ}
    (hT₁ : ∀ d, (F.tree₁ d).QueryBound qT₁) (hT₂ : ∀ d, (F.tree₂ d).QueryBound qT₂)
    (rootOf : spec.domain τ → R₁) {ν₁ ν₂ ρ : ℝ≥0∞}
    (htree₁ : StageGuess ℓ F.tree₁ qL qK ν₁)
    (htree₂ : StageGuess ℓ F.tree₂
      (fun j => qL j + (qT₁ j + if j = τ then n₁ else 0)) qK ν₂)
    (hroot : ∀ L : spec.Log, (∀ j, L.count j ≤ qL j) → ∀ r₀ : R₁,
      ((uniform (Fin m₁ → spec.range ℓ)).bind fun d => (F.tree₁ d).runRandom L).toOuterMeasure
        {z | F.root₁ z.1 = r₀} ≤ ρ)
    (v : V) (hb₁ : (F.coins₁ v).length ≤ n₁) (st : ℕ ⊕ ℕ) {L K : spec.Log}
    (hL : ∀ j, L.count j ≤ qL j) (hK : ∀ j, K.count j ≤ qK j) (hv : ViewClean F rootOf v K) :
    ((fsJunk₂ F st v).run L).toOuterMeasure (junkHit L K) ≤ ν₁ + qK τ * ρ + ν₂ := by
  let Bad : Tr₁ → Prop := fun t₁ =>
    ∃ t, (⟨τ, t⟩ : spec.Query) ∈ K.keys ∧ rootOf t = F.root₁ t₁
  have hbad : ((uniform (Fin m₁ → spec.range ℓ)).bind fun d =>
      (F.tree₁ d).runRandom L).toOuterMeasure {z | Bad z.1} ≤ qK τ * ρ := by
    refine (prior_hit_prob_le _ (fun z : Tr₁ × spec.Log => F.root₁ z.1) τ rootOf ρ
      (hroot L hL) K).trans ?_
    gcongr
    exact hK τ
  have hE₁ : ∀ t₁ : Tr₁, ∀ x ∈ (F.tape₁ v t₁).keys, x ∈ K.keys → Bad t₁ := by
    intro t₁ x hx hxK
    obtain ⟨t, ht, rfl⟩ := mem_of_mem_keys_tapeEntries hx
    exact ⟨t, hxK, hv.root₁ _ t ht hxK⟩
  have hE₂ : ∀ (t₁ : Tr₁) (t₂ : Tr₂), ∀ x ∈ (F.tape₂ v t₁ t₂).keys, x ∈ K.keys → Bad t₁ := by
    intro t₁ t₂ x hx hxK
    obtain ⟨t, ht, rfl⟩ := mem_of_mem_keys_tapeEntries hx
    exact ⟨t, hxK, hv.root₂ _ _ t ht hxK⟩
  have hc₁ : ∀ (t₁ : Tr₁) (j : ι), OracleSpec.Log.count (F.tape₁ v t₁) j ≤
      if j = τ then n₁ else 0 := fun t₁ j => by
    refine (count_tapeEntries_le _ _ j).trans ?_
    split_ifs <;> omega
  have hpure : ∀ L₂ : spec.Log,
      ((ProgComp.pure () : ProgComp spec Unit).run L₂).toOuterMeasure (junkHit L₂ K) ≤ 0 :=
    fun L₂ => (junkHit_pure_eq_zero L₂ K).le
  have htake : ∀ (E : spec.Log) (s : ℕ) (x : spec.Query), x ∈ (E.take s).keys → x ∈ E.keys :=
    fun E s x hx => by
      rw [List.keys, List.mem_map] at hx ⊢
      obtain ⟨e, he, rfl⟩ := hx
      exact ⟨e, List.mem_of_mem_take he, rfl⟩
  cases st with
  | inl s =>
    have h := treeStage_junkHit_le hT₁
      (E := fun t₁ => (F.tape₁ v t₁).take s) (k := fun _ _ => ProgComp.pure ())
      (fun t j => (count_take_le _ _ j).trans (hc₁ t j)) L K hL Bad (ε₂ := 0)
      (fun t x hx hxK => hE₁ t x (htake _ _ _ hx) hxK) (fun d t L₂ _ _ => hpure L₂)
    exact h.trans (add_le_add (add_le_add (htree₁ L K hL hK) hbad) zero_le)
  | inr s =>
    have h := treeStage_junkHit_le hT₁ (E := F.tape₁ v)
      (k := fun _ t₁ => treeStage ℓ F.tree₂
        (fun t₂ => (F.tape₂ v t₁ t₂).take s) fun _ _ => ProgComp.pure ())
      hc₁ L K hL Bad (ε₂ := ν₂) hE₁ (fun d t₁ L₂ hL₂ hB => by
        have h₂ := treeStage_junkHit_le hT₂
          (E := fun t₂ => (F.tape₂ v t₁ t₂).take s)
          (k := fun _ _ => ProgComp.pure ())
          (e := fun j => if j = τ then (F.coins₂ v).length else 0)
          (fun t j => (count_take_le _ _ j).trans (count_tapeEntries_le _ _ j)) L₂ K hL₂
          (fun _ => False) (ε₂ := 0)
          (fun t₂ x hx hxK => hB (hE₂ t₁ t₂ x (htake _ _ _ hx) hxK))
          (fun d t L₃ _ _ => hpure L₃)
        refine h₂.trans ?_
        simp only [Set.ofPred_false, measure_empty, add_zero]
        exact htree₂ L₂ K hL₂ hK)
    exact h.trans (add_le_add (add_le_add (htree₁ L K hL hK) hbad) le_rfl)

end Guess

end Work

end PQZcash.Hinoki.ZK
