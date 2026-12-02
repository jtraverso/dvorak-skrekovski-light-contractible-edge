/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.TriContract4

/-!
# Contracting a triangle of degree-three vertices: edges at the contracted vertex, Lemma 5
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

include hd12 hd13 hd23 in
theorem exists_C_ne (c s : V) : ∃ c0, InC x₁ x₂ x₃ c0 ∧ c0 ≠ c ∧ c0 ≠ s := by
  unfold InC
  by_cases h1 : x₁ ≠ c ∧ x₁ ≠ s
  · exact ⟨x₁, Or.inl rfl, h1⟩
  by_cases h2 : x₂ ≠ c ∧ x₂ ≠ s
  · exact ⟨x₂, Or.inr (Or.inl rfl), h2⟩
  refine ⟨x₃, Or.inr (Or.inr rfl), ?_, ?_⟩
  · intro h
    apply h1
    refine ⟨fun e => ?_, fun e => ?_⟩
    · exact hd13 (e.trans h.symm)
    · apply h2
      refine ⟨fun e' => hd23 (e'.trans h.symm), fun e' => hd12 (e.trans e'.symm)⟩
  · intro h
    apply h1
    refine ⟨fun e => ?_, fun e => hd13 (e.trans h.symm)⟩
    apply h2
    refine ⟨fun e' => hd12 (e.trans e'.symm), fun e' => hd23 (e'.trans h.symm)⟩

include h3 h7 hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hy12 hy13 hy23 in
/-- **Lemma 4, edges at the contracted vertex.** -/
theorem sepContractible_of_triContract_X {c y : V} (hcC : InC x₁ x₂ x₃ c)
    (hyC : ¬ InC x₁ x₂ x₃ y) (hcy : G.Adj c y)
    (hc : SepContractible (triContract G x₁ x₂ x₃) (triX hd12 hd13) (triMap hd12 hd13 y)) :
    SepContractible G c y := by
  classical
  intro s hs
  obtain ⟨-, hcs, hys⟩ := h3.ne_of_sep hs
  have hπC : ∀ {w : V}, InC x₁ x₂ x₃ w → (triMap hd12 hd13) w = (triX hd12 hd13) := fun h => triMap_of_C hd12 hd13 h
  have hπinj : ∀ {w w' : V}, ¬ InC x₁ x₂ x₃ w → ¬ InC x₁ x₂ x₃ w' → (triMap hd12 hd13) w = (triMap hd12 hd13) w' → w = w' :=
    fun h h' e => triMap_inj hd12 hd13 h h' e
  have hπX : ∀ {w : V}, (triMap hd12 hd13) w = (triX hd12 hd13) → InC x₁ x₂ x₃ w := fun h => (triMap_eq_X_iff hd12 hd13).1 h
  have hSm : ∀ w, w ∈ ({c, y, s} : Finset V) ↔ w = c ∨ w = y ∨ w = s := fun w => by simp
  have hyeq := yOf_spec hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hcC hyC hcy
  obtain ⟨c0, hc0, hc0c, hc0s⟩ := exists_C_ne hd12 hd13 hd23 c s
  have hc0S : c0 ∉ ({c, y, s} : Finset V) := by
    rw [hSm]
    rintro (h | h | h)
    · exact hc0c h
    · exact hyC (h ▸ hc0)
    · exact hc0s h
  obtain ⟨Q, Q', hQ, hc0Q', hQC⟩ :=
    exists_side_noC hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hs hc0 hc0S
  have hnotQ : ∀ {w : V}, ¬ InC x₁ x₂ x₃ w → w ∉ Q → (triMap hd12 hd13) w ∉ Q.image (triMap hd12 hd13) := by
    intro w hw hwQ h
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h
    exact hwQ (hπinj (hQC q hq) hw e ▸ hq)
  -- the third neighbours of triangle vertices in `Q'` other than `c`
  have hyQ' : ∀ m, InC x₁ x₂ x₃ m → m ∈ Q' → m ≠ c → yOf x₁ x₂ y₁ y₂ y₃ m ∈ Q' ∨
      yOf x₁ x₂ y₁ y₂ y₃ m = s := by
    intro m hm hmQ hmc
    obtain ⟨hadj, hmyC⟩ := yOf_adj hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hm
    rcases hQ.closedR m hmQ _ hadj with h | h
    · exact Or.inl h
    · rcases (hSm _).1 h with h | h | h
      · exact absurd (h ▸ hcC) hmyC
      · exact absurd (yOf_inj hd12 hd13 hd23 hy12 hy13 hy23 hm hcC (h.trans hyeq)) hmc
      · exact Or.inr h
  -- the side `Q` of `G` gives a side of `G / C`
  have push : ∀ Tc : Finset {v : V // v ≠ x₂ ∧ v ≠ x₃}, (triX hd12 hd13) ∈ Tc → (triMap hd12 hd13) y ∈ Tc →
      (¬ InC x₁ x₂ x₃ s → (triMap hd12 hd13) s ∈ Tc) → (∀ q ∈ Q, (triMap hd12 hd13) q ∉ Tc) → ∀ r ∈ Q', ¬ InC x₁ x₂ x₃ r →
      (triMap hd12 hd13) r ∉ Tc → IsSep (triContract G x₁ x₂ x₃) Tc := by
    intro Tc hXT hyT hsT hdisj r hr hrC hrT
    obtain ⟨q, hq⟩ := hQ.1
    refine ⟨Q.image (triMap hd12 hd13), ⟨(triMap hd12 hd13) q, Finset.mem_image_of_mem _ hq⟩, Finset.disjoint_left.2 ?_, ?_, (triMap hd12 hd13) r,
      hnotQ hrC (hQ.right hr).2, hrT⟩
    · intro a ha
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 ha
      exact hdisj q' hq'
    · refine closed_push hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hQC hQ.closedL
        (fun w hw hwC => ?_) (fun _ => hXT)
      rcases (hSm w).1 hw with rfl | rfl | rfl
      · exact absurd hcC hwC
      · exact hyT
      · exact hsT hwC
  have hc0Qc : c0 ∈ Q' := hc0Q'
  by_cases hsC : InC x₁ x₂ x₃ s
  · -- the separator of `G / C` is `{(triX hd12 hd13), (triMap hd12 hd13) y}`
    rcases hyQ' c0 hc0 hc0Q' hc0c with h | h
    · have hy0C := (yOf_adj hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hc0).2
      refine hc (triX hd12 hd13) (push {(triX hd12 hd13), (triMap hd12 hd13) y, (triX hd12 hd13)} (by simp) (by simp) (fun h => absurd hsC h) ?_ _ h hy0C ?_)
      · intro q hq hqT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqT
        rcases hqT with h' | h' | h'
        · exact hQC q hq (hπX h')
        · exact (hQ.left hq).1 (by rw [hπinj (hQC q hq) hyC h']; simp)
        · exact hQC q hq (hπX h')
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun e => hy0C (hπX e), fun e => ?_, fun e => hy0C (hπX e)⟩
        have := hπinj hy0C hyC e
        exact (hQ.right h).1 (by rw [this]; simp)
    · exact absurd hsC (h ▸ (yOf_adj hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hc0).2)
  · -- the separator of `G / C` is `{(triX hd12 hd13), (triMap hd12 hd13) y, (triMap hd12 hd13) s}`
    obtain ⟨c1, hc1, hc1c, hc1c0⟩ := exists_C_ne hd12 hd13 hd23 c c0
    have hc1S : c1 ∉ ({c, y, s} : Finset V) := by
      rw [hSm]
      rintro (h | h | h)
      · exact hc1c h
      · exact hyC (h ▸ hc1)
      · exact hsC (h ▸ hc1)
    have hc1Q' : c1 ∈ Q' := (hQ.mem_or hc1S).resolve_left (fun h => hQC c1 h hc1)
    obtain ⟨r, hr, hrC, hrs⟩ : ∃ r ∈ Q', ¬ InC x₁ x₂ x₃ r ∧ r ≠ s := by
      have h0 := yOf_adj hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hc0
      have h1 := yOf_adj hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hc1
      rcases hyQ' c0 hc0 hc0Q' hc0c with h | h
      · exact ⟨_, h, h0.2, fun e => (hQ.right h).1 (by rw [e]; simp)⟩
      · rcases hyQ' c1 hc1 hc1Q' hc1c with h' | h'
        · exact ⟨_, h', h1.2, fun e => (hQ.right h').1 (by rw [e]; simp)⟩
        · exact absurd (yOf_inj hd12 hd13 hd23 hy12 hy13 hy23 hc0 hc1 (h.trans h'.symm))
            (Ne.symm hc1c0)
    refine hc ((triMap hd12 hd13) s) (push {(triX hd12 hd13), (triMap hd12 hd13) y, (triMap hd12 hd13) s} (by simp) (by simp) (fun _ => by simp) ?_ r hr hrC ?_)
    · intro q hq hqT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqT
      have hqC := hQC q hq
      rcases hqT with h' | h' | h'
      · exact hqC (hπX h')
      · exact (hQ.left hq).1 (by rw [hπinj hqC hyC h']; simp)
      · exact (hQ.left hq).1 (by rw [hπinj hqC hsC h']; simp)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun e => hrC (hπX e), fun e => ?_, fun e => hrs (hπinj hrC hsC e)⟩
      have := hπinj hrC hyC e
      exact (hQ.right hr).1 (by rw [this]; simp)

include h3 h7 hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hy12 hy13 hy23 in
/-- **Lemma 5, transfer.** A light edge of `G / C` lying in no separating triple gives such an
edge of `G`, of the same weight. -/
theorem good_of_triContract [DecidableRel G.Adj] [DecidableRel (triContract G x₁ x₂ x₃).Adj]
    (hdC : ∀ c, InC x₁ x₂ x₃ c → G.degree c = 3)
    (t : ℕ) {a b : {v : V // v ≠ x₂ ∧ v ≠ x₃}} (hab : (triContract G x₁ x₂ x₃).Adj a b)
    (hw : (triContract G x₁ x₂ x₃).degree a + (triContract G x₁ x₂ x₃).degree b ≤ t)
    (hc : SepContractible (triContract G x₁ x₂ x₃) a b) :
    ∃ u v, G.Adj u v ∧ G.degree u + G.degree v ≤ t ∧ SepContractible G u v := by
  have hdX := degree_triX hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hy12 hy13 hy23
    (G := G)
  have hdeg := hdC
  -- the vertices of `G / C` other than `X` are images of vertices outside the triangle
  have hnotX : ∀ c : {v : V // v ≠ x₂ ∧ v ≠ x₃}, c ≠ (triX hd12 hd13) → ¬ InC x₁ x₂ x₃ c.1 := by
    intro c hc hcC
    unfold InC at hcC
    rcases hcC with h | h | h
    · exact hc (Subtype.ext h)
    · exact c.2.1 h
    · exact c.2.2 h
  have hdegc : ∀ c : {v : V // v ≠ x₂ ∧ v ≠ x₃}, c ≠ (triX hd12 hd13) →
      (triContract G x₁ x₂ x₃).degree c = G.degree c.1 := by
    intro c hc
    have := degree_triMap hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hy12 hy13 hy23
      (G := G) (hnotX c hc)
    rwa [triMap_val] at this
  -- an edge at `X`
  have atX : ∀ b : {v : V // v ≠ x₂ ∧ v ≠ x₃}, (triContract G x₁ x₂ x₃).Adj (triX hd12 hd13) b →
      3 + (triContract G x₁ x₂ x₃).degree b ≤ t → SepContractible (triContract G x₁ x₂ x₃) (triX hd12 hd13) b →
      ∃ u v, G.Adj u v ∧ G.degree u + G.degree v ≤ t ∧ SepContractible G u v := by
    intro b hXb hwb hcb
    have hbX : b ≠ (triX hd12 hd13) := fun e => (triContract G x₁ x₂ x₃).loopless.irrefl _ (e ▸ hXb)
    have hb := (triContract_adj_X hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3).1 hXb
    obtain ⟨c, hcC, hcb⟩ : ∃ c, InC x₁ x₂ x₃ c ∧ G.Adj c b.1 := by
      rcases hb with h | h | h
      · exact ⟨x₁, Or.inl rfl, h ▸ (hN1 _).2 (Or.inr (Or.inr rfl))⟩
      · exact ⟨x₂, Or.inr (Or.inl rfl), h ▸ (hN2 _).2 (Or.inr (Or.inr rfl))⟩
      · exact ⟨x₃, Or.inr (Or.inr rfl), h ▸ (hN3 _).2 (Or.inr (Or.inr rfl))⟩
    refine ⟨c, b.1, hcb, by rw [hdeg c hcC, ← hdegc b hbX]; exact hwb, ?_⟩
    refine sepContractible_of_triContract_X h3 h7 hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hy12
      hy13 hy23 hcC (hnotX b hbX) hcb ?_
    rwa [triMap_val]
  by_cases haX : a = (triX hd12 hd13)
  · subst haX
    exact atX b hab (by rw [← hdX]; exact hw) hc
  by_cases hbX : b = (triX hd12 hd13)
  · subst hbX
    exact atX a hab.symm (by rw [← hdX]; omega) (sepContractible_comm hc)
  refine ⟨a.1, b.1, ?_, by rw [← hdegc a haX, ← hdegc b hbX]; exact hw, ?_⟩
  · exact (triContract_adj_of_ne hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3
      (fun h => haX (Subtype.ext h)) (fun h => hbX (Subtype.ext h))).1 hab
  · refine sepContractible_of_triContract h3 h7 hd12 hd13 hd23 hN1 hN2 hN3 hy1 hy2 hy3 hy12 hy13
      hy23 (hnotX a haX) (hnotX b hbX) ?_
    rwa [triMap_val, triMap_val]

end Tri

end DvorakSkrekovski
