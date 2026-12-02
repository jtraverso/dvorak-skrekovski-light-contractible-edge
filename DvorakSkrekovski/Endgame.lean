/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.Lemma1
public import DvorakSkrekovski.Lemma8

/-!
# The end of the proof of Theorem 3

In a counterexample in which every non-contractible edge lies in a separating triangle
(Lemma 8), every vertex of degree three is joined only to vertices of degree at least `11`. If
some separating triangle `C` has a side `K` with at least two vertices, take one with `|K|`
minimum; the graph induced on `C ∪ K` is `3`-connected, and capping `C` gives a minor of `G`, so
Lemma 1 gives a light edge inside `K`. That edge lies in a separating triangle, which has a side
strictly inside `K`, hence a side with a single vertex of degree three, adjacent to both ends of
the light edge: a contradiction. If all sides are single vertices, Kotzig's theorem gives the
light edge directly.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

open LeanPool.K5MinorFreeChoosability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The graph induced on a side of a separating triangle -/

section Induced

variable {G : SimpleGraph V} {x₁ x₂ x₃ : V} {K : Finset V}

/-- The graph induced on a vertex set. -/
abbrev onSet (G : SimpleGraph V) (F : Finset V) : SimpleGraph {v : V // v ∈ F} :=
  G.comap (fun a => a.1)

theorem onSet_adj {F : Finset V} {a b : {v : V // v ∈ F}} : (onSet G F).Adj a b ↔ G.Adj a.1 b.1 :=
  Iff.rfl

theorem degree_onSet [DecidableRel G.Adj] {F : Finset V} [DecidableRel (onSet G F).Adj]
    {a : {v : V // v ∈ F}} (h : ∀ w, G.Adj a.1 w → w ∈ F) :
    (onSet G F).degree a = G.degree a.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have : G.neighborFinset a.1 = ((onSet G F).neighborFinset a).map (Function.Embedding.subtype _) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Function.Embedding.subtype_apply]
    constructor
    · intro hw
      exact ⟨⟨w, h w hw⟩, hw, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact hb
  rw [this, Finset.card_map]

/-- The graph induced on a separating triangle and one of its sides is `3`-connected. -/
theorem conn3_onSide (h3 : Conn3 G) (h12 : G.Adj x₁ x₂) (h13 : G.Adj x₁ x₃) (h23 : G.Adj x₂ x₃)
    (hKC : Disjoint K {x₁, x₂, x₃}) (hKcl : Closed G {x₁, x₂, x₃} K) (hK2 : 2 ≤ K.card)
    {q : V} (hqK : q ∉ K) (hqC : q ∉ ({x₁, x₂, x₃} : Finset V)) :
    Conn3 (onSet G (K ∪ {x₁, x₂, x₃})) := by
  classical
  set F := K ∪ {x₁, x₂, x₃} with hF
  set C : Finset V := {x₁, x₂, x₃} with hC
  have hCm : ∀ v, v ∈ C ↔ v = x₁ ∨ v = x₂ ∨ v = x₃ := fun v => by simp [hC]
  have hFm : ∀ v, v ∈ F ↔ v ∈ K ∨ v ∈ C := fun v => by simp [hF]
  have hcardF : F.card = K.card + 3 := by
    rw [hF, Finset.card_union_of_disjoint hKC, hC, Finset.card_insert_of_notMem
      (by simp [h12.ne, h13.ne]), Finset.card_pair h23.ne]
  refine ⟨by rw [Fintype.card_coe]; omega, fun T hT ⟨A, hA, hAT, hcl, q', hqA, hqT⟩ => ?_⟩
  set e : {v : V // v ∈ F} ↪ V := Function.Embedding.subtype _ with he
  -- a side avoiding the triangle is a side in `G`
  have key : ∀ S : Finset {v : V // v ∈ F}, S.Nonempty → Disjoint S T →
      Closed (onSet G F) T S → (∀ a ∈ S, a.1 ∉ C) → False := by
    intro S hS hST hSc hSC
    obtain ⟨s0, hs0⟩ := hS
    refine h3.false_of_closed (T := T.map e) (F := S.map e) (w := s0.1)
      (by rw [Finset.card_map]; exact hT) (Finset.mem_map_of_mem e hs0) ?_ ?_ (q := q) ?_ ?_
    · intro v hv hvT
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
      obtain ⟨b, hb, hab⟩ := Finset.mem_map.1 hvT
      have : b = a := Subtype.ext hab
      subst this
      exact Finset.disjoint_left.1 hST ha hb
    · intro v hv w hvw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
      have haK : a.1 ∈ K := ((hFm a.1).1 a.2).resolve_right (hSC a ha)
      have hwF : w ∈ F := by
        rcases hKcl a.1 haK w hvw with h | h
        · exact (hFm w).2 (Or.inl h)
        · exact (hFm w).2 (Or.inr h)
      rcases hSc a ha ⟨w, hwF⟩ hvw with h | h
      · exact Or.inl (Finset.mem_map_of_mem e h)
      · exact Or.inr (Finset.mem_map_of_mem e h)
    · intro h
      obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
      exact (hFm q).1 (ha ▸ a.2) |>.elim hqK hqC
    · intro h
      obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
      exact (hFm q).1 (ha ▸ a.2) |>.elim hqK hqC
  -- a vertex of the triangle outside `T`
  obtain ⟨c0, hc0C, hc0T⟩ : ∃ c0 : {v : V // v ∈ F}, c0.1 ∈ C ∧ c0 ∉ T := by
    by_contra hn
    push Not at hn
    have hsub : (C.attach.map ⟨fun c => (⟨c.1, (hFm c.1).2 (Or.inr c.2)⟩ : {v : V // v ∈ F}),
        fun c c' h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h')⟩) ⊆ T := by
      intro a ha
      obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 ha
      exact hn _ c.2
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_attach, hC, Finset.card_insert_of_notMem
      (by simp [h12.ne, h13.ne]), Finset.card_pair h23.ne] at this
    omega
  -- all triangle vertices outside `T` are on the same side
  have hsame : ∀ S : Finset {v : V // v ∈ F}, Closed (onSet G F) T S → c0 ∈ S →
      ∀ a : {v : V // v ∈ F}, a.1 ∈ C → a ∉ T → a ∈ S := by
    intro S hS hc0S a haC haT
    by_cases hac : a = c0
    · exact hac ▸ hc0S
    · have hadj : G.Adj c0.1 a.1 := by
        have hne : c0.1 ≠ a.1 := fun h => hac (Subtype.ext h).symm
        rcases (hCm _).1 hc0C with h | h | h <;> rcases (hCm _).1 haC with h' | h' | h' <;>
          rw [h, h'] at hne ⊢
        all_goals first | exact absurd rfl hne | assumption | exact SimpleGraph.Adj.symm ‹_›
      exact (hS c0 hc0S a hadj).resolve_right haT
  by_cases hc0A : c0 ∈ A
  · set B := Finset.univ \ (A ∪ T) with hB
    refine key B ⟨q', by simp [hB, hqA, hqT]⟩ ?_ hcl.compl ?_
    · rw [Finset.disjoint_left]
      intro a ha haT
      simp [hB] at ha
      exact ha.2 haT
    · intro a ha haC
      simp only [hB, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and,
        not_or] at ha
      exact ha.1 (hsame A hcl hc0A a haC ha.2)
  · refine key A hA hAT hcl (fun a ha haC => ?_)
    have haT : a ∉ T := fun h => Finset.disjoint_left.1 hAT ha h
    -- `a ∈ A` adjacent to the triangle forces `c0 ∈ A`
    by_cases hac : a = c0
    · exact hc0A (hac ▸ ha)
    · have hne : a.1 ≠ c0.1 := fun h => hac (Subtype.ext h)
      have hadj : G.Adj a.1 c0.1 := by
        rcases (hCm _).1 haC with h | h | h <;> rcases (hCm _).1 hc0C with h' | h' | h' <;>
          rw [h, h'] at hne ⊢
        all_goals first | exact absurd rfl hne | assumption | exact SimpleGraph.Adj.symm ‹_›
      exact hc0A ((hcl a ha c0 hadj).resolve_right hc0T)

end Induced

end DvorakSkrekovski
