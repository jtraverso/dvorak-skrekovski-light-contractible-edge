/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.TriContract3

/-!
# Contracting a triangle of degree-three vertices: degrees and the transfer of Lemma 4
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

include hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hy12 hy13 hy23 in
theorem degree_triX [DecidableRel (triContract G x₁ x₂ x₃).Adj] :
    (triContract G x₁ x₂ x₃).degree (triX hd12 hd13) = 3 := by
  have hv : ∀ {y : V}, ¬ InC x₁ x₂ x₃ y → (triMap hd12 hd13 y).1 = y :=
    fun h => triMap_of_not hd12 hd13 h
  have n1 : ¬ InC x₁ x₂ x₃ y₁ := by unfold InC; tauto
  have n2 : ¬ InC x₁ x₂ x₃ y₂ := by unfold InC; tauto
  have n3 : ¬ InC x₁ x₂ x₃ y₃ := by unfold InC; tauto
  have heq : (triContract G x₁ x₂ x₃).neighborFinset (triX hd12 hd13) =
      {triMap hd12 hd13 y₁, triMap hd12 hd13 y₂, triMap hd12 hd13 y₃} := by
    ext b
    rw [SimpleGraph.mem_neighborFinset,
      triContract_adj_X hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · left; apply Subtype.ext; rw [hv n1]; exact h
      · right; left; apply Subtype.ext; rw [hv n2]; exact h
      · right; right; apply Subtype.ext; rw [hv n3]; exact h
    · rintro (h | h | h) <;> rw [h]
      · exact Or.inl (hv n1)
      · exact Or.inr (Or.inl (hv n2))
      · exact Or.inr (Or.inr (hv n3))
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq]
  have i12 : triMap hd12 hd13 y₁ ≠ triMap hd12 hd13 y₂ := fun h =>
    hy12 (triMap_inj hd12 hd13 n1 n2 h)
  have i13 : triMap hd12 hd13 y₁ ≠ triMap hd12 hd13 y₃ := fun h =>
    hy13 (triMap_inj hd12 hd13 n1 n3 h)
  have i23 : triMap hd12 hd13 y₂ ≠ triMap hd12 hd13 y₃ := fun h =>
    hy23 (triMap_inj hd12 hd13 n2 n3 h)
  rw [Finset.card_insert_of_notMem (by simp [i12, i13]), Finset.card_pair i23]

include hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hy12 hy13 hy23 in
theorem degree_triMap [DecidableRel G.Adj] [DecidableRel (triContract G x₁ x₂ x₃).Adj] {v : V}
    (hvC : ¬ InC x₁ x₂ x₃ v) :
    (triContract G x₁ x₂ x₃).degree (triMap hd12 hd13 v) = G.degree v := by
  have hπv : ((triMap hd12 hd13) v).1 = v := triMap_of_not hd12 hd13 hvC
  have heq : (triContract G x₁ x₂ x₃).neighborFinset ((triMap hd12 hd13) v) = (G.neighborFinset v).image (triMap hd12 hd13) := by
    ext b
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro h
      by_cases hbX : b = triX hd12 hd13
      · subst hbX
        have := (triContract_adj_X hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3).1 h.symm
        rw [hπv] at this
        rcases this with rfl | rfl | rfl
        · exact ⟨x₁, (G.mem_neighborFinset _ _).2 ((hN1 _).2 (Or.inr (Or.inr rfl))).symm,
            triMap_of_C hd12 hd13 (Or.inl rfl)⟩
        · exact ⟨x₂, (G.mem_neighborFinset _ _).2 ((hN2 _).2 (Or.inr (Or.inr rfl))).symm,
            triMap_of_C hd12 hd13 (Or.inr (Or.inl rfl))⟩
        · exact ⟨x₃, (G.mem_neighborFinset _ _).2 ((hN3 _).2 (Or.inr (Or.inr rfl))).symm,
            triMap_of_C hd12 hd13 (Or.inr (Or.inr rfl))⟩
      · have hb1 : b.1 ≠ x₁ := fun h => hbX (Subtype.ext h)
        have := (triContract_adj_of_ne hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3
          (by rw [hπv]; exact fun h => hvC (Or.inl h)) hb1).1 h
        rw [hπv] at this
        exact ⟨b.1, (G.mem_neighborFinset _ _).2 this, triMap_val hd12 hd13 b⟩
    · rintro ⟨w, hw, rfl⟩
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases adj_triMap hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hw with h | h
      · exfalso
        by_cases hwC : InC x₁ x₂ x₃ w
        · rw [triMap_of_C hd12 hd13 hwC] at h
          exact hvC ((triMap_eq_X_iff hd12 hd13).1 h)
        · exact hw.ne (triMap_inj hd12 hd13 hvC hwC h)
      · exact h
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    heq]
  refine Finset.card_image_of_injOn (fun w hw w' hw' h => ?_)
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw hw'
  by_cases hwC : InC x₁ x₂ x₃ w <;> by_cases hw'C : InC x₁ x₂ x₃ w'
  · have e1 := yOf_spec hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hwC hvC hw.symm
    have e2 := yOf_spec hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hw'C hvC hw'.symm
    exact yOf_inj hd12 hd13 hd23 hy12 hy13 hy23 hwC hw'C (e1.symm.trans e2)
  · rw [triMap_of_C hd12 hd13 hwC] at h
    exact absurd ((triMap_eq_X_iff hd12 hd13).1 h.symm) hw'C
  · rw [triMap_of_C hd12 hd13 hw'C] at h
    exact absurd ((triMap_eq_X_iff hd12 hd13).1 h) hwC
  · exact triMap_inj hd12 hd13 hwC hw'C h

/-- Some vertex outside a set of at most four vertices of `G / C`. -/
theorem exists_out4 (h7 : 7 ≤ Fintype.card V) (hd23 : x₂ ≠ x₃)
    (a b c d : {v : V // v ≠ x₂ ∧ v ≠ x₃}) :
    ∃ o : {v : V // v ≠ x₂ ∧ v ≠ x₃}, o ≠ a ∧ o ≠ b ∧ o ≠ c ∧ o ≠ d := by
  obtain ⟨o, ho⟩ := exists_not_mem_of_card_lt (s := {a, b, c, d}) (by
    rw [card_triContract hd23]
    have := Finset.card_le_four (a := a) (b := b) (c := c) (d := d)
    omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
  exact ⟨o, ho⟩

include h3 h7 hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hy12 hy13 hy23 in
/-- **Lemma 4, edges away from the triangle.** -/
theorem sepContractible_of_triContract {u v : V} (hu : ¬ InC x₁ x₂ x₃ u)
    (hv : ¬ InC x₁ x₂ x₃ v)
    (hc : SepContractible (triContract G x₁ x₂ x₃) (triMap hd12 hd13 u) (triMap hd12 hd13 v)) :
    SepContractible G u v := by
  classical
  intro s hs
  have hπC : ∀ {w : V}, InC x₁ x₂ x₃ w → (triMap hd12 hd13) w = (triX hd12 hd13) := fun h => triMap_of_C hd12 hd13 h
  have hπinj : ∀ {w w' : V}, ¬ InC x₁ x₂ x₃ w → ¬ InC x₁ x₂ x₃ w' → (triMap hd12 hd13) w = (triMap hd12 hd13) w' → w = w' :=
    fun h h' e => triMap_inj hd12 hd13 h h' e
  have hπX : ∀ {w : V}, (triMap hd12 hd13) w = (triX hd12 hd13) → InC x₁ x₂ x₃ w := fun h => (triMap_eq_X_iff hd12 hd13).1 h
  have hSm : ∀ w, w ∈ ({u, v, s} : Finset V) ↔ w = u ∨ w = v ∨ w = s := fun w => by simp
  -- a vertex of the triangle outside the separator
  obtain ⟨c0, hc0, hc0S⟩ : ∃ c0, InC x₁ x₂ x₃ c0 ∧ c0 ∉ ({u, v, s} : Finset V) := by
    by_cases h1 : s = x₁
    · refine ⟨x₂, Or.inr (Or.inl rfl), ?_⟩
      rw [hSm]
      rintro (h | h | h)
      · exact hu (h ▸ Or.inr (Or.inl rfl))
      · exact hv (h ▸ Or.inr (Or.inl rfl))
      · exact hd12 (h1.symm.trans h.symm)
    · refine ⟨x₁, Or.inl rfl, ?_⟩
      rw [hSm]
      rintro (h | h | h)
      · exact hu (h ▸ Or.inl rfl)
      · exact hv (h ▸ Or.inl rfl)
      · exact h1 h.symm
  obtain ⟨Q, Q', hQ, hc0Q', hQC⟩ :=
    exists_side_noC hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hs hc0 hc0S
  set Tc : Finset {v : V // v ≠ x₂ ∧ v ≠ x₃} := {(triMap hd12 hd13) u, (triMap hd12 hd13) v, (triMap hd12 hd13) s} with hTc
  have hcl : Closed (triContract G x₁ x₂ x₃) Tc (Q.image (triMap hd12 hd13)) := by
    refine closed_push hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hQC hQ.closedL
      (fun w hw _ => ?_) (fun ⟨q, hq, c, hcC, hqc⟩ => ?_)
    · rcases (hSm w).1 hw with rfl | rfl | rfl <;> simp [hTc]
    · have hcS : c ∈ ({u, v, s} : Finset V) := by
        rcases hQ.closedL q hq c hqc with h | h
        · exact absurd hcC (hQC c h)
        · exact h
      rcases (hSm c).1 hcS with rfl | rfl | rfl
      · exact absurd hcC hu
      · exact absurd hcC hv
      · rw [hTc, ← hπC hcC]; simp
  have hdisj : ∀ q ∈ Q, (triMap hd12 hd13) q ∉ Tc := by
    intro q hq hqT
    have hqC := hQC q hq
    have hqS := (hQ.left hq).1
    simp only [hTc, Finset.mem_insert, Finset.mem_singleton] at hqT
    rcases hqT with h | h | h
    · exact hqS (by rw [hπinj hqC hu h]; simp)
    · exact hqS (by rw [hπinj hqC hv h]; simp)
    · by_cases hsC : InC x₁ x₂ x₃ s
      · exact hqC (hπX (h.trans (hπC hsC)))
      · exact hqS (by rw [hπinj hqC hsC h]; simp)
  have hsep : ∀ o, o ∉ Q.image (triMap hd12 hd13) → o ∉ Tc → IsSep (triContract G x₁ x₂ x₃) Tc := by
    intro o ho1 ho2
    obtain ⟨q, hq⟩ := hQ.1
    refine ⟨Q.image (triMap hd12 hd13), ⟨(triMap hd12 hd13) q, Finset.mem_image_of_mem _ hq⟩, Finset.disjoint_left.2 ?_, hcl, o,
      ho1, ho2⟩
    intro a ha
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 ha
    exact hdisj q' hq'
  have hnotQ : ∀ {w : V}, ¬ InC x₁ x₂ x₃ w → w ∉ Q → (triMap hd12 hd13) w ∉ Q.image (triMap hd12 hd13) := by
    intro w hw hwQ h
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h
    exact hwQ (hπinj (hQC q hq) hw e ▸ hq)
  by_cases hsC : InC x₁ x₂ x₃ s
  · by_cases hr : ∃ r ∈ Q', ¬ InC x₁ x₂ x₃ r
    · obtain ⟨r, hr, hrC⟩ := hr
      refine hc ((triMap hd12 hd13) s) (hsep ((triMap hd12 hd13) r) (hnotQ hrC (hQ.right hr).2) ?_)
      simp only [hTc, Finset.mem_insert, Finset.mem_singleton, not_or]
      have hrS := (hQ.right hr).1
      refine ⟨fun h => hrS (by rw [hπinj hrC hu h]; simp), fun h => hrS (by
        rw [hπinj hrC hv h]; simp), fun h => hrC (hπX (h.trans (hπC hsC)))⟩
    · -- `Q'` lies in the triangle: the contracted vertex is cut off by `u, v` and `y(s)`
      push Not at hr
      set w := yOf x₁ x₂ y₁ y₂ y₃ s with hw
      have hwC := (yOf_adj hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hsC).2
      have hall : ∀ m, InC x₁ x₂ x₃ m → yOf x₁ x₂ y₁ y₂ y₃ m = u ∨
          yOf x₁ x₂ y₁ y₂ y₃ m = v ∨ yOf x₁ x₂ y₁ y₂ y₃ m = w := by
        intro m hm
        by_cases hms : m = s
        · exact Or.inr (Or.inr (by rw [hms]))
        have hmS : m ∉ ({u, v, s} : Finset V) := by
          rw [hSm]
          rintro (h | h | h)
          · exact hu (h ▸ hm)
          · exact hv (h ▸ hm)
          · exact hms h
        have hmQ' : m ∈ Q' := (hQ.mem_or hmS).resolve_left (fun h => hQC m h hm)
        obtain ⟨hadj, hyC⟩ := yOf_adj hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hm
        rcases hQ.closedR m hmQ' _ hadj with h | h
        · exact absurd (hr _ h) hyC
        · rcases (hSm _).1 h with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd (h ▸ hsC) hyC
      obtain ⟨o, ho1, ho2, ho3, ho4⟩ := exists_out4 h7 hd23 (triX hd12 hd13) ((triMap hd12 hd13) u) ((triMap hd12 hd13) v) ((triMap hd12 hd13) w)
      refine hc ((triMap hd12 hd13) w) ⟨{(triX hd12 hd13)}, Finset.singleton_nonempty _, ?_, ?_, o, by simpa using ho1, ?_⟩
      · rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hu (hπX h.symm), fun h => hv (hπX h.symm), fun h => hwC (hπX h.symm)⟩
      · intro a ha b hab
        rw [Finset.mem_singleton] at ha
        subst ha
        right
        have hb := (triContract_adj_X hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3).1 hab
        have hbC : ¬ InC x₁ x₂ x₃ b.1 := by
          unfold InC
          rcases hb with h | h | h <;> rw [h] <;> tauto
        have hbm : ∃ m, InC x₁ x₂ x₃ m ∧ yOf x₁ x₂ y₁ y₂ y₃ m = b.1 := by
          rcases hb with h | h | h
          · exact ⟨x₁, Or.inl rfl, by simp [yOf, h]⟩
          · exact ⟨x₂, Or.inr (Or.inl rfl), by simp [yOf, Ne.symm hd12, h]⟩
          · exact ⟨x₃, Or.inr (Or.inr rfl), by simp [yOf, Ne.symm hd13, Ne.symm hd23, h]⟩
        obtain ⟨m, hm, hmb⟩ := hbm
        rw [← triMap_val hd12 hd13 b]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hall m hm with h | h | h <;> rw [hmb] at h <;> simp [h]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ho2, ho3, ho4⟩
  · refine hc ((triMap hd12 hd13) s) (hsep (triX hd12 hd13) (fun h => ?_) ?_)
    · obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h
      exact hQC q hq (hπX e)
    · simp only [hTc, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hu (hπX h.symm), fun h => hv (hπX h.symm), fun h => hsC (hπX h.symm)⟩

end Tri

end DvorakSkrekovski
