/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.Endgame3
public import DvorakSkrekovski.TriContract5

/-!
# Theorem 3 of Dvořák–Škrekovski

Every `3`-connected planar graph with at least five vertices (that is, other than `K₄`) has an
edge of weight at most `13` lying in no separating triple, and one of weight at most `11` if the
minimum degree is at least four (`light_sepContractible`). By `conn3_contractEdge`, the
contraction of such an edge is `3`-connected.

The proof is by induction on the number of vertices and, for a fixed number of vertices, on the
number of non-edges, exactly as in the paper: a counterexample with the fewest vertices and then
the most edges has no triangle of degree-three vertices (Lemma 5, `triContract`), every
non-contractible edge lies in a separating triangle (Lemma 8), and `endgame` concludes.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

open LeanPool.K5MinorFreeChoosability

universe u

/-- Two vertices of degree three of a triangle have different third neighbours. -/
theorem third_ne {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h3 : Conn3 G)
    (h7 : 7 ≤ Fintype.card V) {p q r y : V}
    (hp : ∀ w, G.Adj p w ↔ w = q ∨ w = r ∨ w = y) (hq : ∀ w, G.Adj q w ↔ w = p ∨ w = r ∨ w = y) :
    False := by
  obtain ⟨o, ho⟩ := exists_not_mem_of_card_lt (s := {p, q, r, y}) (by
    have := Finset.card_le_four (a := p) (b := q) (c := r) (d := y)
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
  have hpq : p ≠ q := (G.ne_of_adj ((hp q).2 (Or.inl rfl)))
  refine h3.false_of_closed (T := {r, y}) (F := {p, q}) (by exact Finset.card_le_two) (w := p)
    (by simp) ?_ ?_ (q := o) (by simp [ho.1, ho.2.1]) (by simp [ho.2.2.1, ho.2.2.2])
  · intro v hv hvT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hvT
    rcases hv with rfl | rfl
    · rcases hvT with h | h
      · exact G.loopless.irrefl v (by rw [← h] at hp ⊢; exact ((hp _).2 (Or.inr (Or.inl rfl))))
      · exact G.loopless.irrefl v (by rw [← h] at hp ⊢; exact ((hp _).2 (Or.inr (Or.inr rfl))))
    · rcases hvT with h | h
      · exact G.loopless.irrefl v (by rw [← h] at hq ⊢; exact ((hq _).2 (Or.inr (Or.inl rfl))))
      · exact G.loopless.irrefl v (by rw [← h] at hq ⊢; exact ((hq _).2 (Or.inr (Or.inr rfl))))
  · intro v hv w hvw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl
    · rcases (hp w).1 hvw with h | h | h <;> simp [h]
    · rcases (hq w).1 hvw with h | h | h <;> simp [h]

/-- **Theorem 3**, by induction. -/
theorem main_aux (t : ℕ) (ht : t = 11 ∨ t = 13) (N : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = N → Conn3 G → IsPlanar G → 5 ≤ N → (t = 11 → ∀ v, 4 ≤ G.degree v) →
      ∃ x y, G.Adj x y ∧ G.degree x + G.degree y ≤ t ∧ SepContractible G x y := by
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  suffices H : ∀ m : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], nonEdges G = m → Fintype.card V = N → Conn3 G → IsPlanar G →
      5 ≤ N → (t = 11 → ∀ v, 4 ≤ G.degree v) →
      ∃ x y, G.Adj x y ∧ G.degree x + G.degree y ≤ t ∧ SepContractible G x y by
    intro V _ _ G _ hN h3 hG h5 h11
    exact H _ V G rfl hN h3 hG h5 h11
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro V _ _ G _ hm hN h3 hG h5 h11
  by_contra hbad
  push Not at hbad
  -- small graphs: every edge is light (Tutte's lemma)
  by_cases hsmall : N ≤ 6
  · obtain ⟨x, y, hxy, hc⟩ := exists_sepContractible h3
    have hx := G.degree_lt_card_verts x
    have hy := G.degree_lt_card_verts y
    exact hbad x y hxy (by rcases ht with rfl | rfl <;> omega) hc
  have h7 : 7 ≤ Fintype.card V := by omega
  -- Lemma 5: no triangle of vertices of degree three
  have hno3 : t = 13 → ∀ p q r, G.Adj p q → G.Adj p r → G.Adj q r → G.degree p = 3 →
      G.degree q = 3 → G.degree r = 3 → False := by
    intro ht13 p q r hpq hpr hqr dp dq dr
    obtain ⟨y₁, hy1q, hy1r, hN1⟩ := exists_third_nbr dp hpq hpr hqr.ne
    obtain ⟨y₂, hy2p, hy2r, hN2⟩ := exists_third_nbr dq hpq.symm hqr hpr.ne
    obtain ⟨y₃, hy3p, hy3q, hN3⟩ := exists_third_nbr dr hpr.symm hqr.symm hpq.ne
    have hy1p : y₁ ≠ p := (G.ne_of_adj ((hN1 y₁).2 (Or.inr (Or.inr rfl)))).symm
    have hy2q : y₂ ≠ q := (G.ne_of_adj ((hN2 y₂).2 (Or.inr (Or.inr rfl)))).symm
    have hy3r : y₃ ≠ r := (G.ne_of_adj ((hN3 y₃).2 (Or.inr (Or.inr rfl)))).symm
    have hy12 : y₁ ≠ y₂ := fun e => third_ne h3 h7 (p := p) (q := q) (r := r) (y := y₁) hN1
      (by rw [e]; exact hN2)
    have hy13 : y₁ ≠ y₃ := fun e => third_ne h3 h7 (p := p) (q := r) (r := q) (y := y₁)
      (fun w => by rw [hN1 w]; tauto) (fun w => by rw [hN3 w, e]; tauto)
    have hy23 : y₂ ≠ y₃ := fun e => third_ne h3 h7 (p := q) (q := r) (r := p) (y := y₂)
      (fun w => by rw [hN2 w]; tauto) (fun w => by rw [hN3 w, e]; tauto)
    have hd12 : p ≠ q := hpq.ne
    have hd13 : p ≠ r := hpr.ne
    have hd23 : q ≠ r := hqr.ne
    have hy1 : y₁ ≠ p ∧ y₁ ≠ q ∧ y₁ ≠ r := ⟨hy1p, hy1q, hy1r⟩
    have hy2 : y₂ ≠ p ∧ y₂ ≠ q ∧ y₂ ≠ r := ⟨hy2p, hy2q, hy2r⟩
    have hy3 : y₃ ≠ p ∧ y₃ ≠ q ∧ y₃ ≠ r := ⟨hy3p, hy3q, hy3r⟩
    letI : DecidableRel (triContract G p q r).Adj := Classical.decRel _
    obtain ⟨a, b, hab, hw, hc⟩ := ihN (N - 2) (by omega) {v : V // v ≠ q ∧ v ≠ r}
      (triContract G p q r) (by rw [card_triContract hd23, hN])
      (conn3_triContract h3 h7 hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3)
      (isPlanar_triContract hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hG) (by omega)
      (fun h => absurd (h.symm.trans ht13) (by norm_num))
    have hdC : ∀ c, InC p q r c → G.degree c = 3 := by
      unfold InC
      rintro c (rfl | rfl | rfl) <;> assumption
    obtain ⟨u, v, huv, hw', hc'⟩ := good_of_triContract h3 h7 hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2
      hy3 hy12 hy13 hy23 hdC t hab hw hc
    exact hbad u v huv hw' hc'
  -- maximality: adding an edge gives a graph with a light contractible edge
  have hmax : ∀ (b c : V) (_ : DecidableRel (addEdge G b c).Adj), b ≠ c → ¬ G.Adj b c →
      IsPlanar (addEdge G b c) → ∃ x y, (addEdge G b c).Adj x y ∧
        (addEdge G b c).degree x + (addEdge G b c).degree y ≤ t ∧
        SepContractible (addEdge G b c) x y := by
    intro b c inst hbc hn hpl
    exact ihm _ (hm ▸ nonEdges_addEdge_lt hbc hn) V (addEdge G b c) rfl hN (h3.addEdge b c) hpl
      h5 (fun h v => (h11 h v).trans (degree_le_of_le (le_addEdge b c) v))
  have hL8 : ∀ a b, G.Adj a b → ¬ SepContractible G a b →
      ∃ c, G.Adj a c ∧ G.Adj b c ∧ IsSep G {a, b, c} :=
    fun a b hab hn => lemma8 t h3 h11 hbad hno3 hmax ht hG hab hn
  exact endgame t ht h3 hG (by omega) h11 hbad hL8

/-- **Theorem 3** (Dvořák–Škrekovski), in terms of separating triples. -/
theorem light_sepContractible {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : Conn3 G) (hG : IsPlanar G) (h5 : 5 ≤ Fintype.card V) :
    (∃ x y, G.Adj x y ∧ G.degree x + G.degree y ≤ 13 ∧ SepContractible G x y) ∧
    ((∀ v, 4 ≤ G.degree v) →
      ∃ x y, G.Adj x y ∧ G.degree x + G.degree y ≤ 11 ∧ SepContractible G x y) :=
  ⟨main_aux 13 (Or.inr rfl) _ V G rfl h3 hG h5 (by norm_num),
    fun h4 => main_aux 11 (Or.inl rfl) _ V G rfl h3 hG h5 (fun _ => h4)⟩

end DvorakSkrekovski
