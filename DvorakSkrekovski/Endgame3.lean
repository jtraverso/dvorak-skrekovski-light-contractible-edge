/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.Endgame2

/-!
# The end of the proof of Theorem 3: the final contradiction
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

open LeanPool.K5MinorFreeChoosability

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A side of a separating triangle `{x₁, x₂, x₃}` with `n` vertices. -/
def SideOfSize (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ x₁ x₂ x₃ : V, ∃ K : Finset V, G.Adj x₁ x₂ ∧ G.Adj x₁ x₃ ∧ G.Adj x₂ x₃ ∧ K.card = n ∧
    2 ≤ n ∧ Disjoint K {x₁, x₂, x₃} ∧ Closed G {x₁, x₂, x₃} K ∧
    ∃ q, q ∉ K ∧ q ∉ ({x₁, x₂, x₃} : Finset V)

/-- **The end of the proof of Theorem 3.** -/
theorem endgame (t : ℕ) (ht : t = 11 ∨ t = 13) (h3 : Conn3 G) (hG : IsPlanar G)
    (h5 : 5 ≤ Fintype.card V) (h11 : t = 11 → ∀ v, 4 ≤ G.degree v)
    (hbad : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ t → ¬ SepContractible G u v)
    (hL8 : ∀ a b, G.Adj a b → ¬ SepContractible G a b →
      ∃ c, G.Adj a c ∧ G.Adj b c ∧ IsSep G {a, b, c}) : False := by
  classical
  -- (E1) vertices of separating triangles have degree at least four
  have E1 : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → IsSep G {u, v, w} →
      4 ≤ G.degree u := by
    intro u v w huv huw hvw hs
    by_contra hlt
    have hd3 : G.degree u = 3 := by have := h3.three_le_degree u; omega
    obtain ⟨p, hpv, hpw, hN⟩ := exists_third_nbr hd3 huv huw hvw.ne
    obtain ⟨P, P', hP⟩ := hs.sides
    obtain ⟨e, he, hue⟩ := hP.exists_adj h3 Finset.card_le_three (by simp : u ∈ _)
    obtain ⟨e', he', hue'⟩ := hP.symm.exists_adj h3 Finset.card_le_three (by simp : u ∈ _)
    have hS : ∀ x, x = v ∨ x = w → x ∈ ({u, v, w} : Finset V) := by
      rintro x (rfl | rfl) <;> simp
    rcases (hN e).1 hue with h | h | h
    · exact (hP.left he).1 (hS e (Or.inl h))
    · exact (hP.left he).1 (hS e (Or.inr h))
    rcases (hN e').1 hue' with h' | h' | h'
    · exact (hP.right he').1 (hS e' (Or.inl h'))
    · exact (hP.right he').1 (hS e' (Or.inr h'))
    exact (hP.left he).2 (h.trans h'.symm ▸ he')
  -- (E2) a vertex of degree three has heavy neighbours
  have E2 : ∀ u v, G.degree u = 3 → G.Adj u v → t < G.degree u + G.degree v := by
    intro u v hu huv
    by_contra hle
    push Not at hle
    obtain ⟨c, huc, hvc, hs⟩ := hL8 u v huv (hbad u v huv hle)
    have := E1 u v c huv huc hvc hs
    omega
  -- (E3) a light edge of a separating triangle with a one-vertex side is impossible
  have E3 : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → IsSep G {u, v, w} →
      G.degree u + G.degree v ≤ t → ∀ D : Finset V, D.card = 1 → Disjoint D {u, v, w} →
      Closed G {u, v, w} D → False := by
    intro u v w huv huw hvw hs hlt D hD hDS hDcl
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 hD
    have hN : ∀ y, G.Adj z y → y = u ∨ y = v ∨ y = w := by
      intro y hzy
      rcases hDcl z (Finset.mem_singleton_self z) y hzy with h | h
      · exact absurd (Finset.mem_singleton.1 h) (G.ne_of_adj hzy).symm
      · simpa using h
    have hz3 := h3.three_le_degree z
    have hzle := degree_le_three hN
    rcases ht with ht | ht
    · have := h11 ht z
      omega
    obtain ⟨huv', huw', hvw'⟩ := h3.ne_of_sep hs
    have hNz := nbr_iff_of_three hz3 hN huv' huw' hvw'
    have hu := E2 z u (by omega) ((hNz u).2 (Or.inl rfl))
    have hv := E2 z v (by omega) ((hNz v).2 (Or.inr (Or.inl rfl)))
    omega
  -- a light edge lies in a separating triangle; both of its sides have at least two vertices
  have hlight : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ t →
      ∃ w, G.Adj u w ∧ G.Adj v w ∧ IsSep G {u, v, w} ∧ ∀ D : Finset V, D.Nonempty →
        Disjoint D {u, v, w} → Closed G {u, v, w} D → 2 ≤ D.card := by
    intro u v huv hlt
    obtain ⟨w, huw, hvw, hs⟩ := hL8 u v huv (hbad u v huv hlt)
    refine ⟨w, huw, hvw, hs, fun D hDne hDS hDcl => ?_⟩
    by_contra hlt2
    exact E3 u v w huv huw hvw hs hlt D (by have := hDne.card_pos; omega) hDS hDcl
  by_cases hex : ∃ n, SideOfSize G n
  · -- a side of minimum size
    set n0 := Nat.find hex with hn0
    obtain ⟨x₁, x₂, x₃, K, h12, h13, h23, hKc, hK2, hKC, hKcl, q, hqK, hqC⟩ := Nat.find_spec hex
    have hmin : ∀ n, SideOfSize G n → n0 ≤ n := fun n h => Nat.find_min' hex h
    set C : Finset V := {x₁, x₂, x₃} with hC
    set F := K ∪ C with hF
    have hm : ∀ {x : V}, x ∈ C → x ∈ F := fun h => Finset.mem_union_right _ h
    have h1 : x₁ ∈ F := hm (by simp [hC])
    have h2 : x₂ ∈ F := hm (by simp [hC])
    have h3' : x₃ ∈ F := hm (by simp [hC])
    obtain ⟨k, hk⟩ : K.Nonempty := Finset.card_pos.1 (by omega)
    set G' := onSet G F with hG'
    letI : DecidableRel G'.Adj := Classical.decRel _
    have hc3 : Conn3 G' := conn3_onSide h3 h12 h13 h23 hKC hKcl (by omega) hqK hqC
    have hcap := isPlanar_cap_onSide hG h3 hKC hKcl hk hqK hqC h1 h2 h3'
    have hcard : 5 ≤ Fintype.card {v : V // v ∈ F} := by
      rw [Fintype.card_coe, hF, Finset.card_union_of_disjoint hKC, hC,
        Finset.card_insert_of_notMem (by simp [h12.ne, h13.ne]), Finset.card_pair h23.ne]
      omega
    -- the vertices of `G'` other than `x₁, x₂, x₃` are in `K`, with the same degrees
    have hinK : ∀ a : {v : V // v ∈ F}, (a ≠ ⟨x₁, h1⟩ ∧ a ≠ ⟨x₂, h2⟩ ∧ a ≠ ⟨x₃, h3'⟩) →
        a.1 ∈ K := by
      intro a ha
      rcases Finset.mem_union.1 a.2 with h | h
      · exact h
      · exfalso
        simp only [hC, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact ha.1 (Subtype.ext h)
        · exact ha.2.1 (Subtype.ext h)
        · exact ha.2.2 (Subtype.ext h)
    have hdeg : ∀ a : {v : V // v ∈ F}, a.1 ∈ K → G'.degree a = G.degree a.1 := by
      intro a ha
      refine degree_onSet (fun w hw => ?_)
      rcases hKcl a.1 ha w hw with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    obtain ⟨u', v', huv', hu', hv', hlt'⟩ : ∃ u' v' : {v : V // v ∈ F}, G'.Adj u' v' ∧
        (u' ≠ ⟨x₁, h1⟩ ∧ u' ≠ ⟨x₂, h2⟩ ∧ u' ≠ ⟨x₃, h3'⟩) ∧
        (v' ≠ ⟨x₁, h1⟩ ∧ v' ≠ ⟨x₂, h2⟩ ∧ v' ≠ ⟨x₃, h3'⟩) ∧
        G'.degree u' + G'.degree v' ≤ t := by
      have L := exists_light_edge_avoiding (G := G') (x := ⟨x₁, h1⟩) (y := ⟨x₂, h2⟩)
        (z := ⟨x₃, h3'⟩) hc3 hcard h12 h13 h23 hcap
      rcases ht with ht | ht
      · obtain ⟨u', v', a, b, c, d⟩ := L.2 (fun w hw1 hw2 hw3 => by
          rw [hdeg w (hinK w ⟨hw1, hw2, hw3⟩)]
          exact h11 ht w.1)
        exact ⟨u', v', a, b, c, by omega⟩
      · obtain ⟨u', v', a, b, c, d⟩ := L.1
        exact ⟨u', v', a, b, c, by omega⟩
    have huK : u'.1 ∈ K := hinK u' hu'
    have hvK : v'.1 ∈ K := hinK v' hv'
    have hlt : G.degree u'.1 + G.degree v'.1 ≤ t := by
      rw [← hdeg u' huK, ← hdeg v' hvK]
      exact hlt'
    have huv : G.Adj u'.1 v'.1 := huv'
    generalize u'.1 = u at huK hlt huv
    generalize v'.1 = v at hvK hlt huv
    obtain ⟨w, huw, hvw, hs, hbig⟩ := hlight u v huv hlt
    obtain ⟨P, P', hP⟩ := hs.sides
    have hS : ∀ x, x ∈ ({u, v, w} : Finset V) ↔ x = u ∨ x = v ∨ x = w := fun x => by simp
    have hKnC : ∀ x ∈ K, x ∉ C := fun x hx hxC => Finset.disjoint_left.1 hKC hx hxC
    -- a triangle vertex outside `{u, v, w}`
    obtain ⟨c0, hc0C, hc0S⟩ : ∃ c0 ∈ C, c0 ∉ ({u, v, w} : Finset V) := by
      have notuv : ∀ c ∈ C, c ≠ u ∧ c ≠ v := fun c hc =>
        ⟨fun e => hKnC u huK (e ▸ hc), fun e => hKnC v hvK (e ▸ hc)⟩
      by_cases h1w : x₁ = w
      · refine ⟨x₂, by simp [hC], ?_⟩
        rw [hS]
        have := notuv x₂ (by simp [hC])
        rintro (h | h | h)
        · exact this.1 h
        · exact this.2 h
        · exact h12.ne (h1w.trans h.symm)
      · refine ⟨x₁, by simp [hC], ?_⟩
        rw [hS]
        have := notuv x₁ (by simp [hC])
        rintro (h | h | h)
        · exact this.1 h
        · exact this.2 h
        · exact h1w h
    obtain ⟨Q, Q', hQ, hc0Q'⟩ : ∃ Q Q', IsSides G {u, v, w} Q Q' ∧ c0 ∈ Q' := by
      rcases hP.mem_or hc0S with h | h
      · exact ⟨P', P, hP.symm, h⟩
      · exact ⟨P, P', hP, h⟩
    have hCadj : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → G.Adj c c' := by
      intro c hc c' hc' hne
      simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hc hc'
      rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl
      all_goals first | exact absurd rfl hne | assumption | exact SimpleGraph.Adj.symm ‹_›
    have hQC : ∀ x ∈ Q, x ∉ C := by
      intro x hx hxC
      have hxc0 : x ≠ c0 := fun e => (hQ.right hc0Q').2 (e ▸ hx)
      exact (hQ.right hc0Q').2 (hQ.memL_of_adj hx (hCadj x hxC c0 hc0C hxc0) (hQ.right hc0Q').1)
    set D := Q.filter (· ∈ K) with hD
    have hDm : ∀ x, x ∈ D ↔ x ∈ Q ∧ x ∈ K := fun x => by simp [hD]
    have hDcl : Closed G {u, v, w} D := by
      intro x hx y hxy
      have hx' := (hDm x).1 hx
      rcases hQ.closedL x hx'.1 y hxy with h | h
      · rcases hKcl x hx'.2 y hxy with h' | h'
        · exact Or.inl ((hDm y).2 ⟨h, h'⟩)
        · exact absurd h' (hQC y h)
      · exact Or.inr h
    have hDS : Disjoint D {u, v, w} :=
      Finset.disjoint_left.2 fun x hx => (hQ.left ((hDm x).1 hx).1).1
    have hDne : D.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hQK : ∀ x ∈ Q, x ∉ K := fun x hx hxK => by
        have : x ∈ D := (hDm x).2 ⟨hx, hxK⟩
        rw [hne] at this
        exact Finset.notMem_empty x this
      obtain ⟨q0, hq0⟩ := hQ.1
      refine h3.false_of_closed (T := {w}) (F := Q) (by simp) hq0 ?_ ?_ (q := u) ?_ ?_
      · intro x hx hxw
        exact (hQ.left hx).1 (by rw [Finset.mem_singleton.1 hxw]; simp)
      · intro x hx y hxy
        rcases hQ.closedL x hx y hxy with h | h
        · exact Or.inl h
        · rcases (hS y).1 h with hy | hy | hy <;> rw [hy] at hxy
          · rcases hKcl _ huK x hxy.symm with h' | h'
            · exact absurd h' (hQK x hx)
            · exact absurd h' (hQC x hx)
          · rcases hKcl _ hvK x hxy.symm with h' | h'
            · exact absurd h' (hQK x hx)
            · exact absurd h' (hQC x hx)
          · exact Or.inr (by rw [hy]; exact Finset.mem_singleton_self _)
      · exact fun h => (hQ.left h).1 (by simp)
      · intro h
        rw [Finset.mem_singleton] at h
        exact huw.ne h
    have hDK : D.card < K.card := by
      have hsub : D ⊆ K.erase u := by
        intro x hx
        have hx' := (hDm x).1 hx
        refine Finset.mem_erase.2 ⟨fun e => (hQ.left hx'.1).1 (by rw [e]; simp), hx'.2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem huK] at this
      have := Finset.card_pos.2 ⟨u, huK⟩
      omega
    have h2D := hbig D hDne hDS hDcl
    have hside : SideOfSize G D.card := ⟨u, v, w, D, huv, huw, hvw, rfl, h2D, hDS, hDcl, c0,
      fun h => hQC c0 ((hDm c0).1 h).1 hc0C, hc0S⟩
    have := hmin _ hside
    omega
  · -- every side of every separating triangle has one vertex: Kotzig's theorem
    push Not at hex
    obtain ⟨u, v, huv, hlt⟩ : ∃ u v, G.Adj u v ∧ G.degree u + G.degree v ≤ t := by
      have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
      rcases ht with ht | ht
      · obtain ⟨u, v, h, hw⟩ := Kotzig.light_edge_minDegree_four hG (h11 ht)
        exact ⟨u, v, h, by omega⟩
      · obtain ⟨u, v, h, hw⟩ := Kotzig.kotzig_borodin hG h3.three_le_degree
        exact ⟨u, v, h, by omega⟩
    obtain ⟨w, huw, hvw, hs, hbig⟩ := hlight u v huv hlt
    obtain ⟨P, P', hP⟩ := hs.sides
    have h2 := hbig P hP.1 (Finset.disjoint_left.2 fun x hx => (hP.left hx).1) hP.closedL
    obtain ⟨q, hq⟩ := hP.2.1
    exact hex P.card ⟨u, v, w, P, huv, huw, hvw, rfl, h2,
      Finset.disjoint_left.2 fun x hx => (hP.left hx).1, hP.closedL, q, (hP.right hq).2,
      (hP.right hq).1⟩

end DvorakSkrekovski
