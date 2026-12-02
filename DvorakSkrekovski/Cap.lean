/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.Faces

/-!
# Capping a triangle

`capGraph G x y z` adds to `G` a new vertex (`none`) adjacent exactly to `x, y, z`. A planar
graph whose triangle `xyz` bounds a face in some plane embedding is exactly one whose capped
graph is planar; this is how the hypothesis "`xyz` is the outer face" of Lemma 1 of
Dvořák–Škrekovski is expressed.

* adjacency and degrees in the capped graph;
* `conn3_capGraph`: capping a triangle of a `3`-connected graph keeps it `3`-connected;
* `exists_nonadj_on_face`: if two neighbours of `x`, consecutive around `x`, are not adjacent,
  the face between them contains a vertex `w ≠ x` not adjacent to `x`;
* degree monotonicity and the count of non-edges (used for edge-maximal counterexamples).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph `G` with a new vertex `none` adjacent exactly to `x, y, z`. -/
def capGraph (G : SimpleGraph V) (x y z : V) : SimpleGraph (Option V) :=
  SimpleGraph.fromRel fun a b =>
    (∃ u v, a = some u ∧ b = some v ∧ G.Adj u v) ∨ (a = none ∧ (b = some x ∨ b = some y ∨ b = some z))

variable {G : SimpleGraph V} {x y z : V}

@[simp] theorem capGraph_adj_some {u v : V} : (capGraph G x y z).Adj (some u) (some v) ↔ G.Adj u v := by
  unfold capGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, (⟨u', v', h1, h2, h⟩ | ⟨h, -⟩) | (⟨u', v', h1, h2, h⟩ | ⟨h, -⟩)⟩
    · cases h1; cases h2; exact h
    · cases h
    · cases h1; cases h2; exact h.symm
    · cases h
  · intro h
    exact ⟨fun e => h.ne (Option.some_injective _ e), Or.inl (Or.inl ⟨u, v, rfl, rfl, h⟩)⟩

@[simp] theorem capGraph_adj_none_some {v : V} :
    (capGraph G x y z).Adj none (some v) ↔ v = x ∨ v = y ∨ v = z := by
  unfold capGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, (⟨u', v', h1, -, -⟩ | ⟨-, h⟩) | (⟨u', v', -, h2, -⟩ | ⟨h, -⟩)⟩
    · cases h1
    · simpa using h
    · cases h2
    · cases h
  · intro h
    refine ⟨by simp, Or.inl (Or.inr ⟨rfl, by simpa using h⟩)⟩

@[simp] theorem capGraph_adj_some_none {v : V} :
    (capGraph G x y z).Adj (some v) none ↔ v = x ∨ v = y ∨ v = z := by
  rw [SimpleGraph.adj_comm]
  exact capGraph_adj_none_some

@[simp] theorem capGraph_not_adj_none_none : ¬ (capGraph G x y z).Adj none none :=
  (capGraph G x y z).loopless.irrefl none

theorem degree_capGraph_some [DecidableRel G.Adj] [DecidableRel (capGraph G x y z).Adj]
    {v : V} (hv : v ≠ x ∧ v ≠ y ∧ v ≠ z) :
    (capGraph G x y z).degree (some v) = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have : (capGraph G x y z).neighborFinset (some v) =
      (G.neighborFinset v).map Function.Embedding.some := by
    ext a
    rcases a with _ | a
    · simp only [SimpleGraph.mem_neighborFinset, capGraph_adj_some_none, Finset.mem_map,
        Function.Embedding.some_apply, reduceCtorEq, and_false, exists_false, iff_false]
      tauto
    · simp
  rw [this, Finset.card_map]

theorem degree_capGraph_special [DecidableRel G.Adj] [DecidableRel (capGraph G x y z).Adj]
    {v : V} (hv : v = x ∨ v = y ∨ v = z) :
    (capGraph G x y z).degree (some v) = G.degree v + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have : (capGraph G x y z).neighborFinset (some v) =
      insert none ((G.neighborFinset v).map Function.Embedding.some) := by
    ext a
    rcases a with _ | a
    · simp only [SimpleGraph.mem_neighborFinset, capGraph_adj_some_none, Finset.mem_insert,
        true_or, iff_true]
      exact hv
    · simp
  rw [this, Finset.card_insert_of_notMem (by simp), Finset.card_map]

/-- Capping a triangle keeps `3`-connectivity. -/
theorem conn3_capGraph (h3 : Conn3 G) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Conn3 (capGraph G x y z) := by
  classical
  refine ⟨by rw [Fintype.card_option]; have := h3.1; omega, fun T hT ⟨A, hA, hAT, hcl, q, hqA, hqT⟩ => ?_⟩
  set T' := T.preimage some (Option.some_injective _).injOn with hT'
  set A' := A.preimage some (Option.some_injective _).injOn with hA'
  have hT'c : T'.card ≤ 2 := by
    calc T'.card = (T.filter (· ∈ Set.range some)).card := Finset.card_preimage _ _ _
      _ ≤ T.card := Finset.card_filter_le _ _
      _ ≤ 2 := hT
  have hmA : ∀ v, v ∈ A' ↔ some v ∈ A := fun v => by simp [hA']
  have hmT : ∀ v, v ∈ T' ↔ some v ∈ T := fun v => by simp [hT']
  have hcl' : Closed G T' A' := by
    intro a ha w hw
    rw [hmA] at ha
    rcases hcl _ ha (some w) (capGraph_adj_some.2 hw) with h | h
    · exact Or.inl ((hmA w).2 h)
    · exact Or.inr ((hmT w).2 h)
  have hdisj : Disjoint A' T' := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact Finset.disjoint_left.1 hAT ((hmA v).1 hv) ((hmT v).1 hv')
  by_cases hA'ne : A'.Nonempty
  · rcases q with _ | q0
    · -- `q = none`: the capped vertex is outside, so `x, y, z ∉ A`
      have hspec : ∀ v, (v = x ∨ v = y ∨ v = z) → v ∉ A' := by
        intro v hv hvA
        rcases hcl _ ((hmA v).1 hvA) none (capGraph_adj_some_none.2 hv) with h | h
        · exact hqA h
        · exact hqT h
      -- one of `x, y, z` is outside `T'`
      obtain ⟨v, hv, hvT⟩ : ∃ v, (v = x ∨ v = y ∨ v = z) ∧ v ∉ T' := by
        by_contra hn
        push Not at hn
        have hsub : ({x, y, z} : Finset V) ⊆ T' := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          exact hn v hv
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz] at this
        omega
      exact h3.2 T' hT'c ⟨A', hA'ne, hdisj, hcl', v, hspec v hv, hvT⟩
    · exact h3.2 T' hT'c ⟨A', hA'ne, hdisj, hcl', q0, fun h => hqA ((hmA q0).1 h),
        fun h => hqT ((hmT q0).1 h)⟩
  · -- `A = {none}`
    have hAnone : none ∈ A := by
      obtain ⟨a, ha⟩ := hA
      rcases a with _ | a
      · exact ha
      · exact absurd ⟨a, (hmA a).2 ha⟩ hA'ne
    have hsub : ({some x, some y, some z} : Finset (Option V)) ⊆ T := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      have hadj : (capGraph G x y z).Adj none v := by
        rcases hv with rfl | rfl | rfl <;> simp
      rcases hcl none hAnone v hadj with h | h
      · exfalso
        rcases v with _ | v
        · exact capGraph_not_adj_none_none hadj
        · exact hA'ne ⟨v, (hmA v).2 h⟩
      · exact h
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair (by simpa using hyz)]
      at this
    omega

/-! ### Degrees and non-edges -/

theorem degree_le_of_le {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (h : G ≤ G') (v : V) : G.degree v ≤ G'.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card (fun w hw => ?_)
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact h hw

open Classical in
/-- The number of ordered pairs of distinct non-adjacent vertices. -/
noncomputable def nonEdges (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card

theorem nonEdges_addEdge_lt {b c : V} (hbc : b ≠ c) (hn : ¬ G.Adj b c) :
    nonEdges (addEdge G b c) < nonEdges G := by
  classical
  unfold nonEdges
  apply Finset.card_lt_card
  refine ⟨fun p hp => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, fun h => hp.2 (le_addEdge b c h)⟩
  · have hmem : (b, c) ∈ Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2) := by
      simp [hbc, hn]
    have := hsub hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2 ((addEdge_adj hbc).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- Adding an edge keeps `3`-connectivity. -/
theorem Conn3.addEdge (h3 : Conn3 G) (b c : V) : Conn3 (addEdge G b c) := by
  refine ⟨h3.1, fun T hT ⟨A, hA, hAT, hcl, q, hqA, hqT⟩ => h3.2 T hT ⟨A, hA, hAT, ?_, q, hqA, hqT⟩⟩
  intro a ha w hw
  exact hcl a ha w (le_addEdge b c hw)

/-- Capping commutes with adding an edge between vertices of `G`. -/
theorem capGraph_addEdge {u w : V} (huw : u ≠ w) :
    capGraph (addEdge G u w) x y z = addEdge (capGraph G x y z) (some u) (some w) := by
  ext a b
  rw [addEdge_adj (by simpa using huw)]
  rcases a with _ | a <;> rcases b with _ | b
  · simp
  · simp
  · simp
  · simp only [capGraph_adj_some, addEdge_adj huw, Option.some.injEq]

/-! ### A vertex not adjacent to `x` on a face at `x` -/

/-- If the neighbours `d.snd` and `(rot d).snd` of `x = d.fst` are not adjacent, the face of
`rot d` contains a dart leaving a vertex `w ≠ x` that is not adjacent to `x`. -/
theorem exists_nonadj_on_face {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (h3 : Conn3 H) (M : PlaneMap H) (d : H.Dart) (huv : ¬ H.Adj d.snd (M.rot d).snd) :
    ∃ q : H.Dart, SameCycle M.facePerm (M.rot d) q ∧ ¬ H.Adj d.fst q.fst ∧ q.fst ≠ d.fst := by
  classical
  set g1 := M.rot d with hg1
  have hg1x : g1.fst = d.fst := M.isRotationSystem.fst_apply d
  set t := M.facePerm g1 with ht
  set q := M.facePerm t with hq
  have htv : t.fst = g1.snd := pm_fst_facePerm M g1
  have hqw : q.fst = t.snd := pm_fst_facePerm M t
  have hsc : SameCycle M.facePerm g1 q := ⟨2, by simp [hq, ht, pow_two]⟩
  -- `w ≠ x`
  have hwx : t.snd ≠ d.fst := by
    intro h
    have htsym : t = g1.symm := by
      rw [SimpleGraph.Dart.ext_iff]
      exact Prod.ext htv (h.trans hg1x.symm)
    have hfix : M.rot g1.symm = g1.symm := by
      rw [← htsym, ht, M.facePerm_apply]
      exact congrArg M.rot htsym
    have h3d := h3.three_le_degree g1.snd
    obtain ⟨a, ha, hax⟩ : ∃ a ∈ H.neighborFinset g1.snd, a ≠ g1.fst := by
      by_contra hn
      push Not at hn
      have : H.neighborFinset g1.snd ⊆ {g1.fst} := fun a ha => Finset.mem_singleton.2 (hn a ha)
      have := Finset.card_le_card this
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton] at this
      omega
    rw [SimpleGraph.mem_neighborFinset] at ha
    have hsame : SameCycle M.rot g1.symm ⟨(g1.snd, a), ha⟩ :=
      M.isRotationSystem.sameCycle _ _ rfl
    have := hsame.eq_of_left hfix
    exact hax (congrArg (fun e : H.Dart => e.snd) this).symm
  refine ⟨q, hsc, fun hadj => ?_, by rw [hqw]; exact hwx⟩
  rw [hqw] at hadj
  set g2 : H.Dart := ⟨(d.fst, t.snd), hadj⟩ with hg2
  have hvw : g1.snd ≠ t.snd := fun h => t.adj.ne (htv.trans h)
  by_cases hd : SameCycle M.facePerm g1 g2
  · have := pm_simple M h3 hd (hg1x.trans rfl)
    exact hvw (by have h' := congrArg (fun e : H.Dart => e.snd) this; exact h')
  · have hfg2 : (M.facePerm g2).fst = t.snd := pm_fst_facePerm M g2
    rcases pm_two_faces M h3 (g₁ := g1) (g₂ := g2) (g₁' := q) (g₂' := M.facePerm g2)
      hg1x (hqw.trans hfg2.symm) (by rw [hg1x, hqw]; exact hwx.symm) hsc ⟨1, by simp⟩ hd
      with ⟨h, -⟩ | ⟨-, h⟩
    · exact hvw (h.trans hqw)
    · have hdg : g2 = d := M.rot.injective h
      have : t.snd = d.snd := by
        have h' := congrArg (fun e : H.Dart => e.snd) hdg
        exact h'
      have hadj' := t.adj
      rw [htv, this] at hadj'
      exact huv hadj'.symm

end DvorakSkrekovski
