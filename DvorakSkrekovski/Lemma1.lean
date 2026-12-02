/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.Cap
public import DvorakSkrekovski.Discharge

/-!
# Lemma 1: a light edge avoiding a facial triangle

Let `G ≠ K₄` be a `3`-connected planar graph and `xyz` a triangle bounding a face (expressed by
the planarity of the capped graph `capGraph G x y z`). If every vertex other than `x, y, z` has
degree at least `δ`, then `G` has an edge avoiding `x, y, z` of weight below `14` (for `δ = 3`)
or below `12` (for `δ = 4`) (`exists_light_edge_avoiding`).

As in the paper, a counterexample with the largest number of edges has all corners at `x, y, z`
spanned by edges (otherwise an edge from `x` to a vertex of the face is added,
`exists_nonadj_on_face`); then at most one of `x, y, z` has degree three. The paper concludes by
gluing copies of `G` into the faces of a double wheel and applying Kotzig's theorem; here the
contradiction comes from the discharging of `false_of_capped` on the capped graph.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability

/-- If a saturated vertex `x` has exactly the neighbours `k, y, z, w`, where `k` is adjacent only
to `x, y, z`, then `w` is adjacent to `y` and `z`. -/
theorem adj_of_degree_four {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (M : PlaneMap H) {x k y z w : W} (hky : k ≠ y) (hkz : k ≠ z) (hyz : y ≠ z)
    (hN : ∀ a, H.Adj x a ↔ a = k ∨ a = y ∨ a = z ∨ a = w)
    (hkN : ∀ a, H.Adj k a → a = x ∨ a = y ∨ a = z) (hw : w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ w ≠ k)
    (hsat : ∀ d : H.Dart, d.fst = x → H.Adj d.snd (M.rot d).snd) :
    H.Adj w y ∧ H.Adj w z := by
  classical
  have hxw : H.Adj x w := (hN w).2 (Or.inr (Or.inr (Or.inr rfl)))
  have hxk : H.Adj x k := (hN k).2 (Or.inl rfl)
  set dw : H.Dart := ⟨(x, w), hxw⟩ with hdw
  set dk : H.Dart := ⟨(x, k), hxk⟩ with hdk
  have hfst : ∀ e : H.Dart, (M.rot e).fst = e.fst := M.isRotationSystem.fst_apply
  set e1 := M.rot dw with he1
  set e0 := M.rot⁻¹ dw with he0
  have he1x : e1.fst = x := hfst dw
  have he0x : e0.fst = x := by rw [← hfst, he0, perm_apply_inv_self]
  have hnk : ¬ H.Adj w k := fun h => by
    rcases hkN w h.symm with h' | h' | h'
    · exact hw.1 h'
    · exact hw.2.1 h'
    · exact hw.2.2.1 h'
  -- the dart after `x → w` points to `y` or `z`
  have h1 : H.Adj w e1.snd := hsat dw rfl
  have h1' : e1.snd = y ∨ e1.snd = z := by
    have := (hN e1.snd).1 (he1x ▸ e1.adj)
    rcases this with h | h | h | h
    · exact absurd (h ▸ h1) hnk
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ h1) (H.loopless.irrefl w)
  -- the dart before `x → w` points to `y` or `z`
  have h0 : H.Adj e0.snd w := by
    have := hsat e0 he0x
    rwa [he0, perm_apply_inv_self] at this
  have h0' : e0.snd = y ∨ e0.snd = z := by
    have := (hN e0.snd).1 (he0x ▸ e0.adj)
    rcases this with h | h | h | h
    · exact absurd (h ▸ h0.symm) hnk
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ h0) (H.loopless.irrefl w)
  -- they are different darts
  have hne : e0.snd ≠ e1.snd := by
    intro h
    have he : e0 = e1 := by
      rw [SimpleGraph.Dart.ext_iff]
      exact Prod.ext (he0x.trans he1x.symm) h
    have h2 : M.rot e1 = dw := by rw [← he, he0, perm_apply_inv_self]
    have hsc : SameCycle M.rot dw dk := M.isRotationSystem.sameCycle dw dk rfl
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have key : ∀ m : ℕ, (M.rot ^ m) dw = dw ∨ (M.rot ^ m) dw = e1 := by
      intro m
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr rfl
        · exact Or.inl h2
    rcases key n with h | h <;> rw [hn] at h
    · exact hw.2.2.2 (congrArg (fun e : H.Dart => e.snd) h).symm
    · have := congrArg (fun e : H.Dart => e.snd) h
      change k = e1.snd at this
      rcases h1' with h' | h'
      · exact hky (this.trans h')
      · exact hkz (this.trans h')
  rcases h1' with h1' | h1' <;> rcases h0' with h0' | h0'
  · exact absurd (h0'.trans h1'.symm) hne
  · exact ⟨h1' ▸ h1, h0' ▸ h0.symm⟩
  · exact ⟨h0' ▸ h0.symm, h1' ▸ h1⟩
  · exact absurd (h0'.trans h1'.symm) hne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex of degree three in a `3`-connected graph, adjacent to `y` and `z`, has a third
neighbour `w`, and its neighbours are exactly `y, z, w`. -/
theorem exists_third_nbr {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V}
    (hdeg : G.degree x = 3) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z) :
    ∃ w, w ≠ y ∧ w ≠ z ∧ ∀ a, G.Adj x a ↔ a = y ∨ a = z ∨ a = w := by
  have hsub : ({y, z} : Finset V) ⊆ G.neighborFinset x := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [SimpleGraph.mem_neighborFinset]
    rcases ha with rfl | rfl
    · exact hxy
    · exact hxz
  obtain ⟨w, hw, hwyz⟩ : ∃ w ∈ G.neighborFinset x, w ∉ ({y, z} : Finset V) := by
    by_contra hn
    push Not at hn
    have := Finset.card_le_card (show G.neighborFinset x ⊆ {y, z} from hn)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hyz] at this
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwyz
  have heq : G.neighborFinset x = {y, z, w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact hw
    · rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg,
        Finset.card_insert_of_notMem (by simp [hyz, Ne.symm hwyz.1]),
        Finset.card_pair (Ne.symm hwyz.2)]
  refine ⟨w, hwyz.1, hwyz.2, fun a => ?_⟩
  rw [← SimpleGraph.mem_neighborFinset, heq]
  simp

/-- **Lemma 1, general form.** -/
theorem exists_light_edge_avoiding_aux (δ Wt : ℕ) (hδ3 : 3 ≤ δ) (hW : 11 ≤ Wt)
    (harith : ∀ (k s : ℕ) (L : ℚ), 6 ≤ k → s ≤ k → (0 < s → max δ (Wt - k) ≤ 5) → 0 ≤ L →
      (2 * s - k : ℚ) ≤ L → 0 ≤ (k : ℚ) - 6 - s * (6 / ((max δ (Wt - k) : ℕ) : ℚ) - 1) + L)
    (n : ℕ) : ∀ (G : SimpleGraph V) [DecidableRel G.Adj] {x y z : V}, nonEdges G = n →
      Conn3 G → 5 ≤ Fintype.card V → G.Adj x y → G.Adj x z → G.Adj y z →
      IsPlanar (capGraph G x y z) →
      (∀ v, v ≠ x → v ≠ y → v ≠ z → δ ≤ G.degree v) →
      ∃ u v, G.Adj u v ∧ (u ≠ x ∧ u ≠ y ∧ u ≠ z) ∧ (v ≠ x ∧ v ≠ y ∧ v ≠ z) ∧
        G.degree u + G.degree v < Wt := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ x y z hn h3 h5 hxy hxz hyz hcap hdeg
  by_contra hno
  push Not at hno
  have hxy' : x ≠ y := hxy.ne
  have hxz' : x ≠ z := hxz.ne
  have hyz' : y ≠ z := hyz.ne
  obtain ⟨M⟩ := hcap
  set H := capGraph G x y z with hH
  letI : DecidableRel H.Adj := Classical.decRel _
  have H3 : Conn3 H := conn3_capGraph h3 hxy' hxz' hyz'
  by_cases hsat : ∀ d : H.Dart, (d.fst = some x ∨ d.fst = some y ∨ d.fst = some z) →
      H.Adj d.snd (M.rot d).snd
  · -- the discharging contradiction
    have hdegH : ∀ v : V, (v ≠ x ∧ v ≠ y ∧ v ≠ z) → H.degree (some v) = G.degree v :=
      fun v hv => degree_capGraph_some hv
    have hdegS : ∀ v : V, (v = x ∨ v = y ∨ v = z) → H.degree (some v) = G.degree v + 1 :=
      fun v hv => degree_capGraph_special hv
    -- at most one of `x, y, z` has degree three
    have hthird : ∀ a b c : V, (a = x ∨ a = y ∨ a = z) → G.Adj a b → G.Adj a c → G.Adj b c →
        (b = x ∨ b = y ∨ b = z) → (c = x ∨ c = y ∨ c = z) → G.degree a = 3 →
        ∃ w, w ≠ b ∧ w ≠ c ∧ (∀ t, G.Adj a t ↔ t = b ∨ t = c ∨ t = w) ∧ G.Adj w b ∧
          G.Adj w c := by
      intro a b c ha hab hac hbc hb hc hdega
      obtain ⟨w, hwb, hwc, hN⟩ := exists_third_nbr hdega hab hac hbc.ne
      refine ⟨w, hwb, hwc, hN, ?_⟩
      have hwa : w ≠ a := fun e => G.loopless.irrefl a (e ▸ (hN w).2 (Or.inr (Or.inr rfl)))
      have hab' : a ≠ b := hab.ne
      have hac' : a ≠ c := hac.ne
      -- the three specials are `a, b, c`
      have hspec : ∀ t : V, (t = x ∨ t = y ∨ t = z) → (t = a ∨ t = b ∨ t = c) := by
        have hsub : ({a, b, c} : Finset V) ⊆ {x, y, z} := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
          rcases ht with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hc
        have heq : ({a, b, c} : Finset V) = {x, y, z} := by
          refine Finset.eq_of_subset_of_card_le hsub ?_
          have h3abc : ({a, b, c} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hab', hac']), Finset.card_pair hbc.ne]
          rw [h3abc]
          exact Finset.card_le_three
        intro t ht
        have : t ∈ ({x, y, z} : Finset V) := by simpa using ht
        rw [← heq] at this
        simpa using this
      have hNH : ∀ t, H.Adj (some a) t ↔ t = none ∨ t = some b ∨ t = some c ∨ t = some w := by
        intro t
        rcases t with _ | t
        · simp [hH, ha]
        · simp only [hH, capGraph_adj_some, hN, Option.some.injEq, reduceCtorEq, false_or]
      have hkN : ∀ t, H.Adj none t → t = some a ∨ t = some b ∨ t = some c := by
        intro t ht
        rcases t with _ | t
        · exact absurd ht capGraph_not_adj_none_none
        · simp only [hH, capGraph_adj_none_some] at ht
          simp only [Option.some.injEq]
          exact hspec t ht
      have hwsp : ¬ (w = a ∨ w = b ∨ w = c) := by
        rintro (h | h | h)
        · exact hwa h
        · exact hwb h
        · exact hwc h
      have := adj_of_degree_four M (x := some a) (k := none) (y := some b) (z := some c)
        (w := some w) (by simp) (by simp) (by simpa using hbc.ne) hNH hkN
        ⟨by simpa using hwa, by simpa using hwb, by simpa using hwc, by simp⟩
        (fun d hd => hsat d (by rw [hd]; simpa using ha))
      simpa [hH] using this
    have hpair : ∀ a b c : V, (a = x ∨ a = y ∨ a = z) → (b = x ∨ b = y ∨ b = z) →
        (c = x ∨ c = y ∨ c = z) → G.Adj a b → G.Adj a c → G.Adj b c →
        G.degree a = 3 → G.degree b = 3 → False := by
      intro a b c ha hb hc hab hac hbc hda hdb
      obtain ⟨w, hwb, hwc, hNa, hwb', hwc'⟩ := hthird a b c ha hab hac hbc hb hc hda
      obtain ⟨w', hw'a, hw'c, hNb, -, -⟩ := hthird b a c hb hab.symm hbc hac ha hc hdb
      have hww : w = w' := by
        rcases (hNb w).1 hwb'.symm with h | h | h
        · exact absurd h (fun e => G.loopless.irrefl a (e ▸ (hNa w).2 (Or.inr (Or.inr rfl))))
        · exact absurd h hwc
        · exact h
      subst hww
      obtain ⟨q, hq⟩ := exists_not_mem_of_card_lt (s := {a, b, c, w}) (by
        have := Finset.card_le_four (a := a) (b := b) (c := c) (d := w)
        omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      refine h3.false_of_closed (T := {c, w}) (F := {a, b}) (card_pair_le _ _) (w := a)
        (by simp) ?_ ?_ (q := q) (by simp [hq.1, hq.2.1]) (by simp [hq.2.2.1, hq.2.2.2])
      · intro v hv hvT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv hvT
        have haw : a ≠ w := G.ne_of_adj ((hNa w).2 (Or.inr (Or.inr rfl)))
        rcases hv with hv | hv <;> rcases hvT with h | h <;> rw [hv] at h
        · exact hac.ne h
        · exact haw h
        · exact hbc.ne h
        · exact hwb h.symm
      · intro v hv t hvt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with hv | hv <;> rw [hv] at hvt
        · rcases (hNa t).1 hvt with h | h | h <;> simp [h]
        · rcases (hNb t).1 hvt with h | h | h <;> simp [h]
    have hd3 : ∀ v, 3 ≤ G.degree v := h3.three_le_degree
    have hsum : 14 ≤ H.degree (some x) + H.degree (some y) + H.degree (some z) := by
      rw [hdegS x (Or.inl rfl), hdegS y (Or.inr (Or.inl rfl)), hdegS z (Or.inr (Or.inr rfl))]
      have h1 := hd3 x
      have h2 := hd3 y
      have h3' := hd3 z
      by_contra hlt
      have hxy3 : ¬ (G.degree x = 3 ∧ G.degree y = 3) := fun h =>
        hpair x y z (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hxy hxz hyz h.1 h.2
      have hxz3 : ¬ (G.degree x = 3 ∧ G.degree z = 3) := fun h =>
        hpair x z y (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hxz hxy hyz.symm
          h.1 h.2
      have hyz3 : ¬ (G.degree y = 3 ∧ G.degree z = 3) := fun h =>
        hpair y z x (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) hyz hxy.symm
          hxz.symm h.1 h.2
      omega
    refine false_of_capped M (k := none) (x₁ := some x) (x₂ := some y) (x₃ := some z)
      ⟨by simp, by simp, by simp, by simpa using hxy', by simpa using hxz', by simpa using hyz'⟩
      (fun t ht => ?_) (by simp [hH]) (by simp [hH]) (by simp [hH]) hsat hsum δ Wt hδ3 hW
      (fun v h0 h1 h2 h3' => ?_) (fun u v huv hu hv => ?_) harith
    · rcases t with _ | t
      · exact absurd ht capGraph_not_adj_none_none
      · simp only [hH, capGraph_adj_none_some] at ht
        simpa using ht
    · rcases v with _ | v
      · exact absurd rfl h0
      · rw [hdegH v ⟨fun e => h1 (congrArg some e), fun e => h2 (congrArg some e), fun e => h3' (congrArg some e)⟩]
        exact hdeg v (fun e => h1 (congrArg some e)) (fun e => h2 (congrArg some e)) (fun e => h3' (congrArg some e))
    · rcases u with _ | u
      · exact absurd rfl hu.1
      rcases v with _ | v
      · exact absurd rfl hv.1
      have hu' : u ≠ x ∧ u ≠ y ∧ u ≠ z :=
        ⟨fun e => hu.2.1 (congrArg some e), fun e => hu.2.2.1 (congrArg some e), fun e => hu.2.2.2 (congrArg some e)⟩
      have hv' : v ≠ x ∧ v ≠ y ∧ v ≠ z :=
        ⟨fun e => hv.2.1 (congrArg some e), fun e => hv.2.2.1 (congrArg some e), fun e => hv.2.2.2 (congrArg some e)⟩
      rw [hdegH u hu', hdegH v hv']
      exact hno u v (capGraph_adj_some.1 huv) hu' hv'
  · -- add an edge inside a face at `x`, `y` or `z`
    push Not at hsat
    obtain ⟨d, hdsp, hdn⟩ := hsat
    obtain ⟨q, hqc, hqn, hqne⟩ := exists_nonadj_on_face H3 M d hdn
    obtain ⟨a, ha, hda⟩ : ∃ a : V, (a = x ∨ a = y ∨ a = z) ∧ d.fst = some a := by
      rcases hdsp with h | h | h
      · exact ⟨x, Or.inl rfl, h⟩
      · exact ⟨y, Or.inr (Or.inl rfl), h⟩
      · exact ⟨z, Or.inr (Or.inr rfl), h⟩
    rw [hda] at hqn hqne
    obtain ⟨w, hqw⟩ : ∃ w : V, q.fst = some w := by
      rcases hq : q.fst with _ | w
      · exfalso
        rw [hq] at hqn
        exact hqn (capGraph_adj_some_none.2 ha)
      · exact ⟨w, rfl⟩
    rw [hqw] at hqn hqne
    have hGn : ¬ G.Adj a w := fun h => hqn (capGraph_adj_some.2 h)
    have haw : a ≠ w := fun e => hqne (by rw [e])
    set G' := addEdge G a w with hG'
    have hplan : IsPlanar (capGraph G' x y z) := by
      obtain ⟨P, -⟩ := exists_planeMap_addEdge M
        (G' := addEdge H (some a) (some w)) (fun s t => addEdge_adj (by simpa using haw)) hqn
        (M.rot d) q ((M.isRotationSystem.fst_apply d).trans hda) hqw hqc
      rw [hG', capGraph_addEdge haw]
      exact ⟨P⟩
    letI : DecidableRel G'.Adj := Classical.decRel _
    have hle : G ≤ G' := le_addEdge a w
    obtain ⟨u, v, huv, hu, hv, hlt⟩ := ih (nonEdges G') (hn ▸ nonEdges_addEdge_lt haw hGn) G'
      rfl (h3.addEdge a w) h5 (hle hxy) (hle hxz) (hle hyz) hplan
      (fun v h1 h2 h3' => (hdeg v h1 h2 h3').trans (degree_le_of_le hle v))
    have hua : u ≠ a := by rcases ha with rfl | rfl | rfl <;> tauto
    have hva : v ≠ a := by rcases ha with rfl | rfl | rfl <;> tauto
    have hGuv : G.Adj u v := by
      rcases (addEdge_adj haw).1 huv with h | h | h
      · exact h
      · exact absurd h.1 hua
      · exact absurd h.2 hva
    have := hno u v hGuv hu hv
    have h1 := degree_le_of_le hle u
    have h2 := degree_le_of_le hle v
    omega

/-- **Lemma 1** (Dvořák–Škrekovski). Let `G` be a `3`-connected planar graph with at least five
vertices and `xyz` a triangle bounding a face (the capped graph is planar). Then `G` has an edge
avoiding `x, y, z` of weight at most `13`, and of weight at most `11` if every vertex other than
`x, y, z` has degree at least `4`. -/
theorem exists_light_edge_avoiding {G : SimpleGraph V} [DecidableRel G.Adj] {x y z : V}
    (h3 : Conn3 G) (h5 : 5 ≤ Fintype.card V) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz : G.Adj y z) (hcap : IsPlanar (capGraph G x y z)) :
    (∃ u v, G.Adj u v ∧ (u ≠ x ∧ u ≠ y ∧ u ≠ z) ∧ (v ≠ x ∧ v ≠ y ∧ v ≠ z) ∧
      G.degree u + G.degree v ≤ 13) ∧
    ((∀ v, v ≠ x → v ≠ y → v ≠ z → 4 ≤ G.degree v) →
      ∃ u v, G.Adj u v ∧ (u ≠ x ∧ u ≠ y ∧ u ≠ z) ∧ (v ≠ x ∧ v ≠ y ∧ v ≠ z) ∧
        G.degree u + G.degree v ≤ 11) := by
  constructor
  · obtain ⟨u, v, h, hu, hv, hw⟩ := exists_light_edge_avoiding_aux 3 14 le_rfl (by norm_num)
      Kotzig.arith_three _ G rfl h3 h5 hxy hxz hyz hcap
      (fun v _ _ _ => h3.three_le_degree v)
    exact ⟨u, v, h, hu, hv, by omega⟩
  · intro h4
    obtain ⟨u, v, h, hu, hv, hw⟩ := exists_light_edge_avoiding_aux 4 12 (by norm_num)
      (by norm_num) Kotzig.arith_four _ G rfl h3 h5 hxy hxz hyz hcap h4
    exact ⟨u, v, h, hu, hv, by omega⟩

end DvorakSkrekovski
