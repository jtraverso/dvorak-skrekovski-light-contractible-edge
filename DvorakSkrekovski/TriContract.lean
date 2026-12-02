/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.Cuts
public import LeanPool.K5MinorFreeChoosability.Planar.MinorClosed

/-!
# Contracting a triangle of vertices of degree three (Lemmas 4 and 5)

Let `x₁x₂x₃` be a triangle of vertices of degree three in a `3`-connected graph `G` on at least
seven vertices, and let `yᵢ` be the third neighbour of `xᵢ`. The graph `G / C`
(`triContract`) lives on the vertices other than `x₂, x₃`, with `x₁` standing for the
contracted triangle; `π : V → V'` (`triMap`) is the contraction map.

* `conn3_triContract`: `G / C` is `3`-connected (Lemma 3 of the paper, second claim);
* `isPlanar_triContract`: it is a minor of `G`, hence planar if `G` is;
* degrees are preserved: `x₁` gets degree three and every other vertex keeps its degree;
* `sepContractible_of_triContract`, `sepContractible_of_triContract_x`: an edge of `G / C` lying
  in no separating triple comes from an edge of `G` lying in no separating triple (the direction
  of Lemma 4 used in Lemma 5).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

open LeanPool.K5MinorFreeChoosability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The contraction of the triangle `x₁x₂x₃` onto `x₁`. -/
def triContract (G : SimpleGraph V) (x₁ x₂ x₃ : V) : SimpleGraph {v : V // v ≠ x₂ ∧ v ≠ x₃} :=
  SimpleGraph.fromRel fun a b => G.Adj a.1 b.1 ∨ (a.1 = x₁ ∧ (G.Adj x₂ b.1 ∨ G.Adj x₃ b.1))

section Tri

variable {G : SimpleGraph V} {x₁ x₂ x₃ y₁ y₂ y₃ : V}
  (h3 : Conn3 G) (h7 : 7 ≤ Fintype.card V)
  (hd12 : x₁ ≠ x₂) (hd13 : x₁ ≠ x₃) (hd23 : x₂ ≠ x₃)
  (hN1 : ∀ w, G.Adj x₁ w ↔ w = x₂ ∨ w = x₃ ∨ w = y₁)
  (hN2 : ∀ w, G.Adj x₂ w ↔ w = x₁ ∨ w = x₃ ∨ w = y₂)
  (hN3 : ∀ w, G.Adj x₃ w ↔ w = x₁ ∨ w = x₂ ∨ w = y₃)
  (hy1 : y₁ ≠ x₁ ∧ y₁ ≠ x₂ ∧ y₁ ≠ x₃) (hy2 : y₂ ≠ x₁ ∧ y₂ ≠ x₂ ∧ y₂ ≠ x₃)
  (hy3 : y₃ ≠ x₁ ∧ y₃ ≠ x₂ ∧ y₃ ≠ x₃) (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃)

/-- The contracted vertex. -/
def triX (hd12 : x₁ ≠ x₂) (hd13 : x₁ ≠ x₃) : {v : V // v ≠ x₂ ∧ v ≠ x₃} := ⟨x₁, hd12, hd13⟩

/-- The contraction map. -/
def triMap (hd12 : x₁ ≠ x₂) (hd13 : x₁ ≠ x₃) (v : V) : {v : V // v ≠ x₂ ∧ v ≠ x₃} :=
  if h : v ≠ x₂ ∧ v ≠ x₃ then ⟨v, h⟩ else triX hd12 hd13

/-- Membership in the triangle. -/
def InC (x₁ x₂ x₃ v : V) : Prop := v = x₁ ∨ v = x₂ ∨ v = x₃

theorem triMap_of_not {v : V} (hv : ¬ InC x₁ x₂ x₃ v) : (triMap hd12 hd13 v).1 = v := by
  have h : v ≠ x₂ ∧ v ≠ x₃ := by unfold InC at hv; tauto
  unfold triMap
  rw [dif_pos h]

theorem triMap_of_C {v : V} (hv : InC x₁ x₂ x₃ v) : triMap hd12 hd13 v = triX hd12 hd13 := by
  unfold triMap
  split_ifs with h
  · apply Subtype.ext
    unfold InC at hv
    show v = x₁
    rcases hv with hv | hv | hv
    · exact hv
    · exact absurd hv h.1
    · exact absurd hv h.2
  · rfl

theorem triMap_val (a : {v : V // v ≠ x₂ ∧ v ≠ x₃}) : triMap hd12 hd13 a.1 = a := by
  unfold triMap
  rw [dif_pos a.2]

theorem triMap_eq_X_iff {v : V} : triMap hd12 hd13 v = triX hd12 hd13 ↔ InC x₁ x₂ x₃ v := by
  constructor
  · intro h
    by_contra hv
    have := triMap_of_not hd12 hd13 hv
    rw [h] at this
    exact hv (Or.inl this.symm)
  · exact triMap_of_C hd12 hd13

theorem triMap_inj {u v : V} (hu : ¬ InC x₁ x₂ x₃ u) (hv : ¬ InC x₁ x₂ x₃ v)
    (h : triMap hd12 hd13 u = triMap hd12 hd13 v) : u = v := by
  rw [← triMap_of_not hd12 hd13 hu, ← triMap_of_not hd12 hd13 hv, h]

theorem triContract_adj {a b : {v : V // v ≠ x₂ ∧ v ≠ x₃}} :
    (triContract G x₁ x₂ x₃).Adj a b ↔ a ≠ b ∧ ((G.Adj a.1 b.1 ∨ (a.1 = x₁ ∧
      (G.Adj x₂ b.1 ∨ G.Adj x₃ b.1))) ∨ (G.Adj b.1 a.1 ∨ (b.1 = x₁ ∧
      (G.Adj x₂ a.1 ∨ G.Adj x₃ a.1)))) :=
  SimpleGraph.fromRel_adj _ _ _

include hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 in
/-- Adjacent vertices of `G` map to equal or adjacent vertices of `G / C`. -/
theorem adj_triMap {u w : V} (h : G.Adj u w) :
    triMap hd12 hd13 u = triMap hd12 hd13 w ∨
      (triContract G x₁ x₂ x₃).Adj (triMap hd12 hd13 u) (triMap hd12 hd13 w) := by
  by_cases hu : InC x₁ x₂ x₃ u <;> by_cases hw : InC x₁ x₂ x₃ w
  · left; rw [triMap_of_C hd12 hd13 hu, triMap_of_C hd12 hd13 hw]
  · right
    rw [triMap_of_C hd12 hd13 hu]
    refine triContract_adj.2 ⟨fun e => hw ((triMap_eq_X_iff hd12 hd13).1 e.symm), Or.inl ?_⟩
    rw [show (triX hd12 hd13).1 = x₁ from rfl, triMap_of_not hd12 hd13 hw]
    rcases hu with rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl h⟩
    · exact Or.inr ⟨rfl, Or.inr h⟩
  · right
    rw [triMap_of_C hd12 hd13 hw]
    refine triContract_adj.2 ⟨fun e => hu ((triMap_eq_X_iff hd12 hd13).1 e), Or.inr ?_⟩
    rw [show (triX hd12 hd13).1 = x₁ from rfl, triMap_of_not hd12 hd13 hu]
    rcases hw with rfl | rfl | rfl
    · exact Or.inl h.symm
    · exact Or.inr ⟨rfl, Or.inl h.symm⟩
    · exact Or.inr ⟨rfl, Or.inr h.symm⟩
  · right
    refine triContract_adj.2 ⟨fun e => h.ne (triMap_inj hd12 hd13 hu hw e), Or.inl (Or.inl ?_)⟩
    rw [triMap_of_not hd12 hd13 hu, triMap_of_not hd12 hd13 hw]
    exact h

include hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 in
/-- Adjacency in `G / C` away from the contracted vertex. -/
theorem triContract_adj_of_ne {a b : {v : V // v ≠ x₂ ∧ v ≠ x₃}} (ha : a.1 ≠ x₁)
    (hb : b.1 ≠ x₁) : (triContract G x₁ x₂ x₃).Adj a b ↔ G.Adj a.1 b.1 := by
  rw [triContract_adj]
  constructor
  · rintro ⟨-, (h | ⟨h, -⟩) | (h | ⟨h, -⟩)⟩
    · exact h
    · exact absurd h ha
    · exact h.symm
    · exact absurd h hb
  · intro h
    exact ⟨fun e => h.ne (congrArg Subtype.val e), Or.inl (Or.inl h)⟩

include hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 in
/-- The neighbours of the contracted vertex are the images of `y₁, y₂, y₃`. -/
theorem triContract_adj_X {b : {v : V // v ≠ x₂ ∧ v ≠ x₃}} :
    (triContract G x₁ x₂ x₃).Adj (triX hd12 hd13) b ↔ b.1 = y₁ ∨ b.1 = y₂ ∨ b.1 = y₃ := by
  rw [triContract_adj, show (triX hd12 hd13).1 = x₁ from rfl]
  constructor
  · rintro ⟨hne, (h | ⟨-, h | h⟩) | (h | ⟨h, -⟩)⟩
    · rcases (hN1 _).1 h with h' | h' | h'
      · exact absurd h' b.2.1
      · exact absurd h' b.2.2
      · exact Or.inl h'
    · rcases (hN2 _).1 h with h' | h' | h'
      · exact absurd (Subtype.ext h'.symm) hne
      · exact absurd h' b.2.2
      · exact Or.inr (Or.inl h')
    · rcases (hN3 _).1 h with h' | h' | h'
      · exact absurd (Subtype.ext h'.symm) hne
      · exact absurd h' b.2.1
      · exact Or.inr (Or.inr h')
    · rcases (hN1 _).1 h.symm with h' | h' | h'
      · exact absurd h' b.2.1
      · exact absurd h' b.2.2
      · exact Or.inl h'
    · exact absurd (Subtype.ext h.symm) hne
  · intro h
    refine ⟨fun e => ?_, Or.inl ?_⟩
    · have : x₁ = b.1 := congrArg Subtype.val e
      rcases h with h | h | h <;> rw [← this] at h
      · exact hy1.1 h.symm
      · exact hy2.1 h.symm
      · exact hy3.1 h.symm
    · rcases h with h | h | h
      · exact Or.inl ((hN1 _).2 (Or.inr (Or.inr h)))
      · exact Or.inr ⟨rfl, Or.inl ((hN2 _).2 (Or.inr (Or.inr h)))⟩
      · exact Or.inr ⟨rfl, Or.inr ((hN3 _).2 (Or.inr (Or.inr h)))⟩

theorem card_triContract (hd23 : x₂ ≠ x₃) :
    Fintype.card {v : V // v ≠ x₂ ∧ v ≠ x₃} = Fintype.card V - 2 := by
  rw [Fintype.card_subtype]
  have : Finset.univ.filter (fun v : V => v ≠ x₂ ∧ v ≠ x₃) = Finset.univ \ {x₂, x₃} := by
    ext v
    simp
  rw [this, Finset.card_univ_sdiff, Finset.card_pair hd23]

end Tri

end DvorakSkrekovski
