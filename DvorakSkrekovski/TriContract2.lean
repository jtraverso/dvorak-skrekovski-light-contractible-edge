/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.TriContract

/-!
# Contracting a triangle of degree-three vertices: connectivity, planarity, degrees, transfer
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

open LeanPool.K5MinorFreeChoosability

variable {V : Type*} [Fintype V] [DecidableEq V]

section Tri

variable {G : SimpleGraph V} {x₁ x₂ x₃ y₁ y₂ y₃ : V}
  (h3 : Conn3 G) (h7 : 7 ≤ Fintype.card V)
  (hd12 : x₁ ≠ x₂) (hd13 : x₁ ≠ x₃) (hd23 : x₂ ≠ x₃)
  (hN1 : ∀ w, G.Adj x₁ w ↔ w = x₂ ∨ w = x₃ ∨ w = y₁)
  (hN2 : ∀ w, G.Adj x₂ w ↔ w = x₁ ∨ w = x₃ ∨ w = y₂)
  (hN3 : ∀ w, G.Adj x₃ w ↔ w = x₁ ∨ w = x₂ ∨ w = y₃)
  (hy1 : y₁ ≠ x₁ ∧ y₁ ≠ x₂ ∧ y₁ ≠ x₃) (hy2 : y₂ ≠ x₁ ∧ y₂ ≠ x₂ ∧ y₂ ≠ x₃)
  (hy3 : y₃ ≠ x₁ ∧ y₃ ≠ x₂ ∧ y₃ ≠ x₃) (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃)

/-- The preimage of a set of vertices of `G / C`. -/
def triPre (hd12 : x₁ ≠ x₂) (hd13 : x₁ ≠ x₃) (A : Finset {v : V // v ≠ x₂ ∧ v ≠ x₃}) :
    Finset V :=
  Finset.univ.filter (fun v => triMap hd12 hd13 v ∈ A)

theorem mem_triPre {A : Finset {v : V // v ≠ x₂ ∧ v ≠ x₃}} {v : V} :
    v ∈ triPre hd12 hd13 A ↔ triMap hd12 hd13 v ∈ A := by
  simp [triPre]

include hd23 hN1 hN2 hN3 hy1 hy2 hy3 in
theorem closed_triPre {T A : Finset {v : V // v ≠ x₂ ∧ v ≠ x₃}}
    (h : Closed (triContract G x₁ x₂ x₃) T A) :
    Closed G (triPre hd12 hd13 T) (triPre hd12 hd13 A) := by
  intro a ha w hw
  rw [mem_triPre] at ha
  rcases adj_triMap hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hw with e | e
  · exact Or.inl (mem_triPre hd12 hd13 |>.2 (e ▸ ha))
  · rcases h _ ha _ e with h' | h'
    · exact Or.inl ((mem_triPre hd12 hd13).2 h')
    · exact Or.inr ((mem_triPre hd12 hd13).2 h')

open Classical in
/-- The vertices of the triangle with a neighbour in a set. -/
noncomputable def triSides (G : SimpleGraph V) (x₁ x₂ x₃ : V) (A0 : Finset V) : Finset V :=
  ({x₁, x₂, x₃} : Finset V).filter (fun c => ∃ a ∈ A0, G.Adj a c)

theorem mem_triSides {A0 : Finset V} {c : V} :
    c ∈ triSides G x₁ x₂ x₃ A0 ↔ InC x₁ x₂ x₃ c ∧ ∃ a ∈ A0, G.Adj a c := by
  unfold triSides InC
  simp

theorem triSides_subset (A0 : Finset V) : triSides G x₁ x₂ x₃ A0 ⊆ {x₁, x₂, x₃} := by
  intro c hc
  have := (mem_triSides.1 hc).1
  unfold InC at this
  simpa using this

include hN1 hN2 hN3 in
/-- A vertex of the triangle has a single neighbour outside it. -/
theorem eq_of_adj_C {c a b : V} (hc : InC x₁ x₂ x₃ c) (ha : ¬ InC x₁ x₂ x₃ a)
    (hb : ¬ InC x₁ x₂ x₃ b) (hca : G.Adj c a) (hcb : G.Adj c b) : a = b := by
  unfold InC at ha hb
  rcases hc with rfl | rfl | rfl
  · rcases (hN1 a).1 hca with h | h | h <;> rcases (hN1 b).1 hcb with h' | h' | h' <;>
      first | (exfalso; tauto) | (rw [h, h'])
  · rcases (hN2 a).1 hca with h | h | h <;> rcases (hN2 b).1 hcb with h' | h' | h' <;>
      first | (exfalso; tauto) | (rw [h, h'])
  · rcases (hN3 a).1 hca with h | h | h <;> rcases (hN3 b).1 hcb with h' | h' | h' <;>
      first | (exfalso; tauto) | (rw [h, h'])

include h3 h7 hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 in
/-- **`G / C` is `3`-connected.** -/
theorem conn3_triContract : Conn3 (triContract G x₁ x₂ x₃) := by
  classical
  set X := triX hd12 hd13 with hX
  refine ⟨by rw [card_triContract hd23]; omega, fun T hT ⟨A, hA, hAT, hcl, q, hqA, hqT⟩ => ?_⟩
  have hcl0 := closed_triPre hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hcl
  have hval : ∀ a : {v : V // v ≠ x₂ ∧ v ≠ x₃}, triMap hd12 hd13 a.1 = a := triMap_val hd12 hd13
  have hpre : ∀ (S : Finset {v : V // v ≠ x₂ ∧ v ≠ x₃}) (a : {v : V // v ≠ x₂ ∧ v ≠ x₃}),
      a ∈ S → a.1 ∈ triPre hd12 hd13 S := fun S a ha =>
    (mem_triPre hd12 hd13).2 (by rw [hval]; exact ha)
  obtain ⟨a0, ha0⟩ := hA
  by_cases hXT : X ∈ T
  · -- the contracted vertex is in the separator
    have hXA : X ∉ A := fun h => Finset.disjoint_left.1 hAT h hXT
    set B := Finset.univ \ (A ∪ T) with hB
    have hclB : Closed (triContract G x₁ x₂ x₃) T B := hcl.compl
    have hqB : q ∈ B := by simp [hB, hqA, hqT]
    have hXB : X ∉ B := by simp [hB, hXT]
    set R := (T.erase X).map (Function.Embedding.subtype _) with hR
    have hRc : R.card ≤ 1 := by
      rw [hR, Finset.card_map, Finset.card_erase_of_mem hXT]
      omega
    -- for a side `S` avoiding `X`, its preimage is separated by `R` and its triangle neighbours
    have side : ∀ S : Finset {v : V // v ≠ x₂ ∧ v ≠ x₃}, Closed (triContract G x₁ x₂ x₃) T S →
        X ∉ S → Disjoint S T → ∀ s ∈ S, ∀ o : {v : V // v ≠ x₂ ∧ v ≠ x₃}, o ∉ S → o ∉ T →
        2 ≤ (triSides G x₁ x₂ x₃ (triPre hd12 hd13 S)).card := by
      intro S hS hXS hST s hs o hoS hoT
      by_contra hlt
      have hcl1 := closed_triPre hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hS
      have hnC : ∀ v ∈ triPre hd12 hd13 S, ¬ InC x₁ x₂ x₃ v := fun v hv hvC => by
        rw [mem_triPre, triMap_of_C hd12 hd13 hvC] at hv
        exact hXS hv
      refine h3.false_of_closed (T := R ∪ triSides G x₁ x₂ x₃ (triPre hd12 hd13 S))
        (F := triPre hd12 hd13 S) (w := s.1) ?_ (hpre S s hs) ?_ ?_ (q := o.1) ?_ ?_
      · calc (R ∪ _).card ≤ R.card + _ := Finset.card_union_le _ _
          _ ≤ 2 := by omega
      · intro v hv hvT
        rcases Finset.mem_union.1 hvT with h | h
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 h
          have := (mem_triPre hd12 hd13).1 hv
          rw [Function.Embedding.subtype_apply, hval] at this
          exact Finset.disjoint_left.1 hST this (Finset.mem_of_mem_erase hr)
        · have hvC : InC x₁ x₂ x₃ v := by
            exact (mem_triSides.1 h).1
          exact hnC v hv hvC
      · intro a ha w hw
        rcases hcl1 a ha w hw with h | h
        · exact Or.inl h
        · right
          rw [mem_triPre] at h
          by_cases hwC : InC x₁ x₂ x₃ w
          · exact Finset.mem_union_right _ (mem_triSides.2 ⟨hwC, a, ha, hw⟩)
          · refine Finset.mem_union_left _ (Finset.mem_map.2 ⟨triMap hd12 hd13 w, Finset.mem_erase.2
              ⟨fun e => hwC ((triMap_eq_X_iff hd12 hd13).1 e), h⟩, ?_⟩)
            exact triMap_of_not hd12 hd13 hwC
      · rw [mem_triPre, hval]
        exact hoS
      · intro h
        rcases Finset.mem_union.1 h with h | h
        · obtain ⟨r, hr, hro⟩ := Finset.mem_map.1 h
          rw [Function.Embedding.subtype_apply] at hro
          exact hoT (Subtype.ext hro ▸ Finset.mem_of_mem_erase hr)
        · have := (mem_triSides.1 h).1
          rcases this with h' | h' | h'
          · exact hoT (by rw [show o = X from Subtype.ext h']; exact hXT)
          · exact o.2.1 h'
          · exact o.2.2 h'
    have hBT : Disjoint B T := by
      rw [Finset.disjoint_left]
      intro v hv hvT
      simp [hB] at hv
      exact hv.2 hvT
    have h2A := side A hcl hXA hAT a0 ha0 q hqA hqT
    have h2B := side B hclB hXB hBT q hqB a0 (by simp [hB, ha0]) (Finset.disjoint_left.1 hAT ha0)
    have hdisj : Disjoint (triSides G x₁ x₂ x₃ (triPre hd12 hd13 A))
        (triSides G x₁ x₂ x₃ (triPre hd12 hd13 B)) := by
      rw [Finset.disjoint_left]
      intro c hcA hcB
      obtain ⟨hcC', a, ha, hac⟩ := mem_triSides.1 hcA
      obtain ⟨-, b, hb, hbc⟩ := mem_triSides.1 hcB
      have hanC : ¬ InC x₁ x₂ x₃ a := fun h => by
        rw [mem_triPre, triMap_of_C hd12 hd13 h] at ha
        exact hXA ha
      have hbnC : ¬ InC x₁ x₂ x₃ b := fun h => by
        rw [mem_triPre, triMap_of_C hd12 hd13 h] at hb
        exact hXB hb
      have := eq_of_adj_C hN1 hN2 hN3 hcC' hanC hbnC hac.symm hbc.symm
      subst this
      rw [mem_triPre] at ha hb
      simp [hB, ha] at hb
    have hsub := Finset.card_le_card (Finset.union_subset
      (triSides_subset (G := G) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) (triPre hd12 hd13 A))
      (triSides_subset (G := G) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) (triPre hd12 hd13 B)))
    rw [Finset.card_union_of_disjoint hdisj] at hsub
    have := Finset.card_le_three (a := x₁) (b := x₂) (c := x₃)
    omega
  · -- the contracted vertex is not in the separator
    have hsub : triPre hd12 hd13 T ⊆ T.map (Function.Embedding.subtype _) := by
      intro v hv
      rw [mem_triPre] at hv
      have hvC : ¬ InC x₁ x₂ x₃ v := fun h => hXT (by rw [triMap_of_C hd12 hd13 h] at hv; exact hv)
      exact Finset.mem_map.2 ⟨triMap hd12 hd13 v, hv, triMap_of_not hd12 hd13 hvC⟩
    refine h3.false_of_closed (T := triPre hd12 hd13 T) (F := triPre hd12 hd13 A) (w := a0.1)
      ?_ (hpre A a0 ha0) ?_ hcl0 (q := q.1) ?_ ?_
    · calc (triPre hd12 hd13 T).card ≤ (T.map (Function.Embedding.subtype _)).card :=
          Finset.card_le_card hsub
        _ = T.card := Finset.card_map _
        _ ≤ 2 := hT
    · intro v hv hv'
      rw [mem_triPre] at hv hv'
      exact Finset.disjoint_left.1 hAT hv hv'
    · rw [mem_triPre, hval]; exact hqA
    · rw [mem_triPre, hval]; exact hqT

end Tri

end DvorakSkrekovski
