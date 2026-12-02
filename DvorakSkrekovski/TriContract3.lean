/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.TriContract2

/-!
# Contracting a triangle of degree-three vertices: planarity, degrees, transfer (Lemma 4)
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

include hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 in
/-- **`G / C` is a minor of `G`.** -/
theorem isPlanar_triContract (hG : IsPlanar G) : IsPlanar (triContract G x₁ x₂ x₃) := by
  classical
  set π := triMap hd12 hd13 with hπ
  set X := triX hd12 hd13 with hX
  have hfib : ∀ (a : {v : V // v ≠ x₂ ∧ v ≠ x₃}) (v : V),
      v ∈ triPre hd12 hd13 {a} ↔ (a = X ∧ InC x₁ x₂ x₃ v) ∨ (a ≠ X ∧ v = a.1) := by
    intro a v
    rw [mem_triPre, Finset.mem_singleton]
    constructor
    · intro h
      by_cases hv : InC x₁ x₂ x₃ v
      · left
        exact ⟨h ▸ triMap_of_C hd12 hd13 hv, hv⟩
      · right
        refine ⟨fun e => hv ((triMap_eq_X_iff hd12 hd13).1 (h.trans e)), ?_⟩
        rw [← h, triMap_of_not hd12 hd13 hv]
    · rintro (⟨rfl, hv⟩ | ⟨-, rfl⟩)
      · exact triMap_of_C hd12 hd13 hv
      · exact triMap_val hd12 hd13 a
  have hadj12 : G.Adj x₁ x₂ := (hN1 x₂).2 (Or.inl rfl)
  have hadj23 : G.Adj x₂ x₃ := (hN2 x₃).2 (Or.inr (Or.inl rfl))
  refine IsPlanar.of_isMinor hG ⟨{
    branch := fun a => triPre hd12 hd13 {a}
    branch_nonempty := fun a => ⟨a.1, (mem_triPre hd12 hd13).2 (by
      rw [Finset.mem_singleton]; exact triMap_val hd12 hd13 a)⟩
    branch_connected := fun a => by
      rw [← connSet_iff_induce_connected]
      by_cases ha : a = X
      · have hset : (↑(triPre hd12 hd13 {a}) : Set V) = {x₁, x₂, x₃} := by
          ext v
          rw [Finset.mem_coe, hfib]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, InC]
          constructor
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · exact h
            · exact absurd ha h
          · intro h
            exact Or.inl ⟨ha, h⟩
        rw [hset]
        exact ((connSet_singleton G x₃).insert_adj (Set.mem_singleton x₃) hadj23).insert_adj
          (Set.mem_insert x₂ _) hadj12
      · have hset : (↑(triPre hd12 hd13 {a}) : Set V) = {a.1} := by
          ext v
          rw [Finset.mem_coe, hfib, Set.mem_singleton_iff]
          constructor
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · exact absurd h ha
            · exact h
          · intro h
            exact Or.inr ⟨ha, h⟩
        rw [hset]
        exact connSet_singleton G a.1
    branch_disjoint := fun a b hab => by
      rw [Finset.disjoint_left]
      intro v hva hvb
      rw [mem_triPre, Finset.mem_singleton] at hva hvb
      exact hab (hva.symm.trans hvb)
    branch_adjacent := fun a b hab => by
      have hmem : ∀ (c : {v : V // v ≠ x₂ ∧ v ≠ x₃}) (v : V), triMap hd12 hd13 v = c →
          v ∈ triPre hd12 hd13 {c} := fun c v h => (mem_triPre hd12 hd13).2 (by simp [h])
      have haX : ∀ c : {v : V // v ≠ x₂ ∧ v ≠ x₃}, c.1 = x₁ → c = X := fun c h => Subtype.ext h
      rcases triContract_adj.1 hab with ⟨-, (h | ⟨h1, h | h⟩) | (h | ⟨h1, h | h⟩)⟩
      · exact ⟨a.1, hmem a _ (triMap_val hd12 hd13 a), b.1, hmem b _ (triMap_val hd12 hd13 b), h⟩
      · exact ⟨x₂, hmem a _ (by rw [haX a h1]; exact triMap_of_C hd12 hd13 (Or.inr (Or.inl rfl))),
          b.1, hmem b _ (triMap_val hd12 hd13 b), h⟩
      · exact ⟨x₃, hmem a _ (by rw [haX a h1]; exact triMap_of_C hd12 hd13 (Or.inr (Or.inr rfl))),
          b.1, hmem b _ (triMap_val hd12 hd13 b), h⟩
      · exact ⟨a.1, hmem a _ (triMap_val hd12 hd13 a), b.1, hmem b _ (triMap_val hd12 hd13 b),
          h.symm⟩
      · exact ⟨a.1, hmem a _ (triMap_val hd12 hd13 a), x₂,
          hmem b _ (by rw [haX b h1]; exact triMap_of_C hd12 hd13 (Or.inr (Or.inl rfl))), h.symm⟩
      · exact ⟨a.1, hmem a _ (triMap_val hd12 hd13 a), x₃,
          hmem b _ (by rw [haX b h1]; exact triMap_of_C hd12 hd13 (Or.inr (Or.inr rfl))), h.symm⟩
  }⟩

/-- The third neighbour of a vertex of the triangle. -/
def yOf (x₁ x₂ y₁ y₂ y₃ : V) (c : V) : V := if c = x₁ then y₁ else if c = x₂ then y₂ else y₃

include hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 in
theorem yOf_spec {c d : V} (hc : InC x₁ x₂ x₃ c) (hd : ¬ InC x₁ x₂ x₃ d) (hcd : G.Adj c d) :
    d = yOf x₁ x₂ y₁ y₂ y₃ c := by
  unfold yOf InC at *
  rcases hc with rfl | rfl | rfl
  · rw [if_pos rfl]
    rcases (hN1 d).1 hcd with h | h | h <;> tauto
  · rw [if_neg (Ne.symm hd12), if_pos rfl]
    rcases (hN2 d).1 hcd with h | h | h <;> tauto
  · rw [if_neg (Ne.symm hd13), if_neg (Ne.symm hd23)]
    rcases (hN3 d).1 hcd with h | h | h <;> tauto

include hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 in
theorem yOf_adj {c : V} (hc : InC x₁ x₂ x₃ c) :
    G.Adj c (yOf x₁ x₂ y₁ y₂ y₃ c) ∧ ¬ InC x₁ x₂ x₃ (yOf x₁ x₂ y₁ y₂ y₃ c) := by
  unfold yOf InC at *
  rcases hc with rfl | rfl | rfl
  · rw [if_pos rfl]
    exact ⟨(hN1 _).2 (Or.inr (Or.inr rfl)), by tauto⟩
  · rw [if_neg (Ne.symm hd12), if_pos rfl]
    exact ⟨(hN2 _).2 (Or.inr (Or.inr rfl)), by tauto⟩
  · rw [if_neg (Ne.symm hd13), if_neg (Ne.symm hd23)]
    exact ⟨(hN3 _).2 (Or.inr (Or.inr rfl)), by tauto⟩

include hd12 hd13 hd23 hy12 hy13 hy23 in
theorem yOf_inj {c c' : V} (hc : InC x₁ x₂ x₃ c) (hc' : InC x₁ x₂ x₃ c')
    (h : yOf x₁ x₂ y₁ y₂ y₃ c = yOf x₁ x₂ y₁ y₂ y₃ c') : c = c' := by
  unfold yOf InC at *
  rcases hc with h1 | h1 | h1 <;> rcases hc' with h2 | h2 | h2 <;> rw [h1, h2] at h ⊢ <;>
    simp_all [Ne.symm hd12, Ne.symm hd13, Ne.symm hd23]

include hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 in
/-- The triangle is a clique. -/
theorem adj_C {c c' : V} (hc : InC x₁ x₂ x₃ c) (hc' : InC x₁ x₂ x₃ c') (hne : c ≠ c') :
    G.Adj c c' := by
  unfold InC at hc hc'
  rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | exact (hN1 _).2 (by tauto)
    | exact (hN2 _).2 (by tauto)
    | exact (hN3 _).2 (by tauto)

include hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 in
/-- A side of a separation that contains no vertex of the triangle. -/
theorem exists_side_noC {S : Finset V} (hs : IsSep G S) {c0 : V} (hc0 : InC x₁ x₂ x₃ c0)
    (hc0S : c0 ∉ S) : ∃ Q Q', IsSides G S Q Q' ∧ c0 ∈ Q' ∧ ∀ v ∈ Q, ¬ InC x₁ x₂ x₃ v := by
  obtain ⟨P, P', hP⟩ := hs.sides
  obtain ⟨Q, Q', hQ, hc0Q'⟩ : ∃ Q Q', IsSides G S Q Q' ∧ c0 ∈ Q' := by
    rcases hP.mem_or hc0S with h | h
    · exact ⟨P', P, hP.symm, h⟩
    · exact ⟨P, P', hP, h⟩
  refine ⟨Q, Q', hQ, hc0Q', fun v hv hvC => ?_⟩
  by_cases hvc : v = c0
  · exact (hQ.right hc0Q').2 (hvc ▸ hv)
  · have hadj := adj_C hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hvC hc0 hvc
    exact (hQ.right hc0Q').2 (hQ.memL_of_adj hv hadj (hQ.right hc0Q').1)

include hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 in
/-- Pushing a side avoiding the triangle to `G / C`. -/
theorem closed_push {S Q : Finset V} {Tc : Finset {v : V // v ≠ x₂ ∧ v ≠ x₃}}
    (hQC : ∀ v ∈ Q, ¬ InC x₁ x₂ x₃ v) (hcl : Closed G S Q)
    (hT1 : ∀ s ∈ S, ¬ InC x₁ x₂ x₃ s → triMap hd12 hd13 s ∈ Tc)
    (hT2 : (∃ q ∈ Q, ∃ c, InC x₁ x₂ x₃ c ∧ G.Adj q c) → triX hd12 hd13 ∈ Tc) :
    Closed (triContract G x₁ x₂ x₃) Tc (Q.image (triMap hd12 hd13)) := by
  intro a ha b hab
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
  have hqC := hQC q hq
  have hqv := triMap_of_not hd12 hd13 hqC
  by_cases hbX : b = triX hd12 hd13
  · subst hbX
    have := (triContract_adj_X hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3).1 hab.symm
    rw [hqv] at this
    right
    refine hT2 ⟨q, hq, ?_⟩
    rcases this with h | h | h
    · exact ⟨x₁, Or.inl rfl, h ▸ ((hN1 _).2 (Or.inr (Or.inr rfl))).symm⟩
    · exact ⟨x₂, Or.inr (Or.inl rfl), h ▸ ((hN2 _).2 (Or.inr (Or.inr rfl))).symm⟩
    · exact ⟨x₃, Or.inr (Or.inr rfl), h ▸ ((hN3 _).2 (Or.inr (Or.inr rfl))).symm⟩
  · have hb1 : b.1 ≠ x₁ := fun h => hbX (Subtype.ext h)
    have hbC : ¬ InC x₁ x₂ x₃ b.1 := by
      unfold InC
      rintro (h | h | h)
      · exact hb1 h
      · exact b.2.1 h
      · exact b.2.2 h
    have hG' := (triContract_adj_of_ne hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3
      (by rw [hqv]; exact fun h => hqC (Or.inl h)) hb1).1 hab
    rw [hqv] at hG'
    rcases hcl q hq b.1 hG' with h | h
    · exact Or.inl (Finset.mem_image.2 ⟨b.1, h, triMap_val hd12 hd13 b⟩)
    · exact Or.inr (triMap_val hd12 hd13 b ▸ hT1 _ h hbC)

end Tri

end DvorakSkrekovski
