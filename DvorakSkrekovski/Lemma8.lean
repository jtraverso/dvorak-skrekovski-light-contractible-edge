/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.Key
public import DvorakSkrekovski.Faces
public import DvorakSkrekovski.Cap

/-!
# Lemma 8: non-contractible edges lie in separating triangles

We work in an edge-maximal counterexample: a `3`-connected planar graph `G` in which every edge of
weight at most `t` (`t = 13`, or `t = 11` when the minimum degree is at least four) lies in a
separating triple (`hbad`), such that adding an edge inside a face produces a graph with a light
edge in no separating triple (`hmax`), and (for `t = 13`) with no triangle of vertices of degree
three (`hno3`, Lemma 5). Then every edge lying in a separating triple lies in a separating
triangle (`lemma8`).

The proof follows Lemma 8 of Dvořák–Škrekovski, with the structural Lemmas 6–7 replaced by the
graph-theoretic `key_case_one` and `key_case_two`. In the paper's Case 1 the vertex `c` has
degree three and is adjacent to the light edge `xy`; then `cx` and `cy` are light as well, and
Lemma 3 makes `c, x, y` a triangle of vertices of degree three (`case1_false`), so the second
application of the maximality in the paper's Case 1 is not needed.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

open LeanPool.K5MinorFreeChoosability

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem isSep_comm {a b c : V} (h : IsSep G {a, b, c}) : IsSep G {b, a, c} := by
  rwa [Finset.insert_comm]

theorem not_sepContractible {u v : V} (h : ¬ SepContractible G u v) : ∃ w, IsSep G {u, v, w} := by
  unfold SepContractible at h
  push Not at h
  exact h

theorem degree_le_three {c x y z : V} (hN : ∀ w, G.Adj c w → w = x ∨ w = y ∨ w = z) :
    G.degree c ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc (G.neighborFinset c).card ≤ ({x, y, z} : Finset V).card := Finset.card_le_card (by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hN w hw)
    _ ≤ 3 := Finset.card_le_three

/-- A vertex of degree at least three whose neighbours lie among three distinct vertices is
adjacent to all three. -/
theorem nbr_iff_of_three {c x y z : V} (h3c : 3 ≤ G.degree c)
    (hN : ∀ w, G.Adj c w → w = x ∨ w = y ∨ w = z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∀ w, G.Adj c w ↔ w = x ∨ w = y ∨ w = z := by
  have hsub : G.neighborFinset c ⊆ {x, y, z} := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hN w hw
  have heq : G.neighborFinset c = {x, y, z} := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact h3c
  intro w
  rw [← SimpleGraph.mem_neighborFinset, heq]
  simp

section Counterexample

variable (t : ℕ) (h3 : Conn3 G) (h11 : t = 11 → ∀ v, 4 ≤ G.degree v)
  (hbad : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ t → ¬ SepContractible G u v)
  (hno3 : t = 13 → ∀ p q r, G.Adj p q → G.Adj p r → G.Adj q r → G.degree p = 3 →
    G.degree q = 3 → G.degree r = 3 → False)

include h3 h11 hbad hno3

/-- **Case 1 is impossible**: a vertex `c` of degree three adjacent to a light edge `xy` lying in
a separating triple. -/
theorem case1_false (ht : t = 11 ∨ t = 13) {c x y z : V}
    (hN : ∀ w, G.Adj c w → w = x ∨ w = y ∨ w = z) (hxy : G.Adj x y)
    (hlt : G.degree x + G.degree y ≤ t) (hs2 : IsSep G {x, y, z}) : False := by
  obtain ⟨hxy', hxz', hyz'⟩ := h3.ne_of_sep hs2
  have hc3 := h3.three_le_degree c
  have hcle := degree_le_three hN
  rcases ht with ht | ht
  · have := h11 ht c
    omega
  have hNc := nbr_iff_of_three hc3 hN hxy' hxz' hyz'
  have hcx : G.Adj c x := (hNc x).2 (Or.inl rfl)
  have hcy : G.Adj c y := (hNc y).2 (Or.inr (Or.inl rfl))
  have hx3 := h3.three_le_degree x
  have hy3 := h3.three_le_degree y
  obtain ⟨w1, hw1⟩ := not_sepContractible (hbad c x hcx (by omega))
  obtain ⟨w2, hw2⟩ := not_sepContractible (hbad c y hcy (by omega))
  have hNy := nbr_subset_of_two_seps h3 hNc hxy' hxz' hyz' hw1 hw2
  have hNc' : ∀ w, G.Adj c w ↔ w = y ∨ w = x ∨ w = z := fun w => by rw [hNc]; tauto
  have hNx := nbr_subset_of_two_seps h3 hNc' hxy'.symm hyz' hxz' hw2 hw1
  have hdy := degree_le_three hNy
  have hdx := degree_le_three hNx
  exact hno3 ht c x y hcx hcy hxy (by omega) (by omega) (by omega)

variable (hmax : ∀ (b c : V) (_ : DecidableRel (addEdge G b c).Adj), b ≠ c → ¬ G.Adj b c →
    IsPlanar (addEdge G b c) → ∃ x y, (addEdge G b c).Adj x y ∧
      (addEdge G b c).degree x + (addEdge G b c).degree y ≤ t ∧
      SepContractible (addEdge G b c) x y)

include hmax

/-- One round of the argument: with `{a, b, c}` separating, `ab` an edge and `bc` not, some
neighbour `y` of `a` has all its neighbours among `a, b, c`, and `{a, y, z}` separates for some
`z ∉ {b, c}`. -/
theorem round (ht : t = 11 ∨ t = 13) (hG : IsPlanar G) {a b c : V} (hab : G.Adj a b)
    (hs1 : IsSep G {a, b, c}) (hbc : ¬ G.Adj b c) :
    ∃ y z, G.Adj a y ∧ (∀ w, G.Adj y w → w = a ∨ w = b ∨ w = c) ∧ IsSep G {a, y, z} ∧
      z ≠ b ∧ z ≠ c := by
  classical
  obtain ⟨-, -, hbc'⟩ := h3.ne_of_sep hs1
  obtain ⟨x, y, hxy, hlt, hkill⟩ := hmax b c (Classical.decRel _) hbc' hbc
    (isPlanar_addEdge h3 hG hs1 hbc)
  -- `xy` is not the new edge
  have hsep' : IsSep (addEdge G b c) {a, b, c} := by
    obtain ⟨A, hA, hAS, hcl, q, hqA, hqS⟩ := hs1
    refine ⟨A, hA, hAS, hcl.addEdge hbc' (fun h => absurd (by simp) (Finset.disjoint_left.1 hAS h))
      (fun h => absurd (by simp) (Finset.disjoint_left.1 hAS h)), q, hqA, hqS⟩
  have hGxy : G.Adj x y := by
    rcases (addEdge_adj hbc').1 hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd (by rwa [Finset.insert_comm, Finset.pair_comm] at hsep') (hkill a)
    · exact absurd (by rwa [Finset.pair_comm, Finset.insert_comm, Finset.pair_comm] at hsep')
        (hkill a)
  have hle := le_addEdge (G := G) b c
  have hlt' : G.degree x + G.degree y ≤ t :=
    (Nat.add_le_add (degree_le_of_le hle x) (degree_le_of_le hle y)).trans hlt
  obtain ⟨z, hz⟩ := not_sepContractible (hbad x y hGxy hlt')
  by_cases hax : a = x
  · subst hax
    have hNy := key_case_two h3 hs1 hbc hGxy hz hkill
    obtain ⟨D, -, hDS, hbD, -, hcS2⟩ := exists_side_b hbc' hz hkill
    have hbS2 := hDS b hbD
    refine ⟨y, z, hGxy, hNy, hz, fun e => hbS2 (by simp [e]), fun e => hcS2 (by simp [e])⟩
  by_cases hay : a = y
  · subst hay
    have hz' : IsSep G {a, x, z} := isSep_comm hz
    have hkill' := sepContractible_comm hkill
    have hNx := key_case_two h3 hs1 hbc hGxy.symm hz' hkill'
    obtain ⟨D, -, hDS, hbD, -, hcS2⟩ := exists_side_b hbc' hz' hkill'
    have hbS2 := hDS b hbD
    refine ⟨x, z, hGxy.symm, hNx, hz', fun e => hbS2 (by simp [e]), fun e => hcS2 (by simp [e])⟩
  · exact (case1_false t h3 h11 hbad hno3 ht (key_case_one h3 hs1 hab hbc hGxy hz hkill hax hay)
      hGxy hlt' hz).elim

/-- The core of Lemma 8: `{a, b, c}` separating with `ab` an edge and `bc` not is impossible. -/
theorem lemma8_core (ht : t = 11 ∨ t = 13) (hG : IsPlanar G) {a b c : V} (hab : G.Adj a b)
    (hs1 : IsSep G {a, b, c}) (hbc : ¬ G.Adj b c) : False := by
  obtain ⟨hab', hac', hbc'⟩ := h3.ne_of_sep hs1
  obtain ⟨y, z, hay, hNy, hs2, hzb, hzc⟩ := round t h3 h11 hbad hno3 hmax ht hG hab hs1 hbc
  have hy3 := h3.three_le_degree y
  have hyle := degree_le_three hNy
  rcases ht with ht | ht
  · have := h11 ht y
    omega
  have hNy' := nbr_iff_of_three hy3 hNy hab' hac' hbc'
  obtain ⟨-, haz, hyz'⟩ := h3.ne_of_sep hs2
  have hyz : ¬ G.Adj y z := by
    intro h
    rcases (hNy' z).1 h with h' | h' | h'
    · exact haz h'.symm
    · exact hzb h'
    · exact hzc h'
  obtain ⟨b', z', hab'', hNb', hs3, -, -⟩ :=
    round t h3 h11 hbad hno3 hmax (Or.inr ht) hG hay hs2 hyz
  have hb'3 := h3.three_le_degree b'
  have hb'le := degree_le_three hNb'
  obtain ⟨hay', -, -⟩ := h3.ne_of_sep hs2
  have hNb'' := nbr_iff_of_three hb'3 hNb' hay' haz hyz'
  have hb'y : G.Adj b' y := (hNb'' y).2 (Or.inr (Or.inl rfl))
  have hb'a : b' ≠ a := (G.ne_of_adj hab'').symm
  rcases (hNy' b').1 hb'y.symm with h | h | h
  · exact hb'a h
  · -- `b' = b`: then `a`, `b`, `y` all have degree three
    subst h
    have hby : G.Adj b' y := hb'y
    obtain ⟨w, hw⟩ := not_sepContractible (hbad b' y hby (by omega))
    have hNb3 : ∀ w', G.Adj b' w' ↔ w' = y ∨ w' = a ∨ w' = z := fun w' => by
      rw [hNb'']; tauto
    have hNa := nbr_subset_of_two_seps h3 hNb3 hay'.symm hyz' haz hw (isSep_comm hs1)
    have hale := degree_le_three hNa
    have ha3 := h3.three_le_degree a
    exact hno3 ht a b' y hab hay hby (by omega) (by omega) (by omega)
  · -- `b' = c`: the edge `yc` of weight six is contractible (Lemma 2)
    subst h
    have hyc : G.Adj y b' := hb'y.symm
    have hcont := sepContractible_of_triangle_nbr h3 hNy hab
    exact hbad y b' hyc (by omega) hcont

/-- **Lemma 8.** In an edge-maximal counterexample every edge lying in a separating triple lies in
a separating triangle. -/
theorem lemma8 (ht : t = 11 ∨ t = 13) (hG : IsPlanar G) {a b : V} (hab : G.Adj a b)
    (hn : ¬ SepContractible G a b) :
    ∃ c, G.Adj a c ∧ G.Adj b c ∧ IsSep G {a, b, c} := by
  obtain ⟨c, hc⟩ := not_sepContractible hn
  by_cases hbc : G.Adj b c
  · by_cases hac : G.Adj a c
    · exact ⟨c, hac, hbc, hc⟩
    · exact (lemma8_core t h3 h11 hbad hno3 hmax ht hG hab.symm (isSep_comm hc) hac).elim
  · exact (lemma8_core t h3 h11 hbad hno3 hmax ht hG hab hc hbc).elim

end Counterexample

end DvorakSkrekovski
