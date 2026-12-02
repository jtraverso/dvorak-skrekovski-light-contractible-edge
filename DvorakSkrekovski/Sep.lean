/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import Kotzig.Main
public import LeanPool.K5MinorFreeChoosability.Wagner.Contractible

/-!
# Separations described by closed vertex sets

A set `A` is *closed relative to* `S` if every neighbour of a vertex of `A` lies in `A ∪ S`.
A vertex set `S` *separates* `G` (`IsSep G S`) if some nonempty `A` disjoint from `S` is closed
relative to `S` and misses some vertex outside `S`; this is the same as `G - S` being
disconnected (`threeConnected_iff_conn3`). All arguments about `3`-cuts in this development are
phrased with closed sets, which avoids walks.

* `Conn3 G`: at least four vertices and no separation by at most two vertices; it is equivalent
  to `Kotzig.ThreeConnected G` (`threeConnected_iff_conn3`).
* `SepContractible G u v`: no set `{u, v, w}` separates `G`. For an edge `uv` of a
  `3`-connected graph on at least five vertices this makes the contraction `G / uv`
  `3`-connected (`conn3_contractEdge`).
* `exists_sepContractible`: Tutte's lemma, from Thomassen's lemma of the registered entry
  *Kuratowski's theorem* (`exists_contractible_edge_of_noSmallSep`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

open LeanPool.K5MinorFreeChoosability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `A` is closed relative to `S`: every neighbour of a vertex of `A` lies in `A` or in `S`. -/
def Closed (G : SimpleGraph V) (S A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ w, G.Adj a w → w ∈ A ∨ w ∈ S

/-- `S` separates `G`. -/
def IsSep (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ A : Finset V, A.Nonempty ∧ Disjoint A S ∧ Closed G S A ∧ ∃ q, q ∉ A ∧ q ∉ S

/-- `3`-connectivity in terms of separations. -/
def Conn3 (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧ ∀ S : Finset V, S.card ≤ 2 → ¬ IsSep G S

/-- The edge `uv` lies in no separating set `{u, v, w}`. -/
def SepContractible (G : SimpleGraph V) (u v : V) : Prop := ∀ w, ¬ IsSep G {u, v, w}

/-- The contraction `G / uv` on the vertices other than `v`; `u` is the contracted vertex. -/
def contractEdge (G : SimpleGraph V) (u v : V) : SimpleGraph {w : V // w ≠ v} :=
  SimpleGraph.fromRel fun a b => G.Adj a.1 b.1 ∨ (a.1 = u ∧ G.Adj v b.1)

variable {G : SimpleGraph V}

theorem exists_not_mem_of_card_lt {s : Finset V} (h : s.card < Fintype.card V) :
    ∃ q, q ∉ s := by
  by_contra hn
  push Not at hn
  have : s = Finset.univ := Finset.eq_univ_of_forall hn
  rw [this, Finset.card_univ] at h
  exact lt_irrefl _ h

theorem Closed.mono_sep {S S' A : Finset V} (h : Closed G S A) (hS : S ⊆ S') :
    Closed G S' A :=
  fun a ha w hw => (h a ha w hw).imp_right (fun h => hS h)

/-- The complement of a closed set is closed. -/
theorem Closed.compl {S A : Finset V} (h : Closed G S A) :
    Closed G S (Finset.univ \ (A ∪ S)) := by
  intro a ha w hw
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at ha ⊢
  by_cases hwA : w ∈ A
  · rcases h w hwA a hw.symm with h1 | h1
    · exact absurd h1 ha.1
    · exact absurd h1 ha.2
  · by_cases hwS : w ∈ S
    · exact Or.inr hwS
    · exact Or.inl ⟨hwA, hwS⟩

/-- A closed set adjacent to a vertex `w ∉ S` contains it. -/
theorem Closed.mem_of_adj {S A : Finset V} (h : Closed G S A) {a w : V} (ha : a ∈ A)
    (haw : G.Adj a w) (hw : w ∉ S) : w ∈ A :=
  (h a ha w haw).resolve_right hw

/-- Every vertex of a separating set of size at most three of a `3`-connected graph has a
neighbour in every side. -/
theorem Conn3.exists_adj_of_closed (h3 : Conn3 G) {S A : Finset V} (hS : S.card ≤ 3)
    (hA : A.Nonempty) (hAS : Disjoint A S) (hcl : Closed G S A) (hq : ∃ q, q ∉ A ∧ q ∉ S)
    {s : V} (hs : s ∈ S) : ∃ a ∈ A, G.Adj s a := by
  by_contra hno
  push Not at hno
  apply h3.2 (S.erase s) (by rw [Finset.card_erase_of_mem hs]; omega)
  refine ⟨A, hA, Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hAS, ?_, ?_⟩
  · intro a ha w hw
    rcases hcl a ha w hw with h1 | h1
    · exact Or.inl h1
    · right
      refine Finset.mem_erase.2 ⟨?_, h1⟩
      rintro rfl
      exact hno a ha hw.symm
  · obtain ⟨q, hq1, hq2⟩ := hq
    exact ⟨q, hq1, fun h => hq2 (Finset.mem_of_mem_erase h)⟩

/-- A small separation of a `3`-connected graph is impossible. -/
theorem Conn3.not_sep (h3 : Conn3 G) {S A : Finset V} (hS : S.card ≤ 2) (hA : A.Nonempty)
    (hAS : Disjoint A S) (hcl : Closed G S A) {q : V} (hqA : q ∉ A) (hqS : q ∉ S) : False :=
  h3.2 S hS ⟨A, hA, hAS, hcl, q, hqA, hqS⟩

theorem Conn3.three_le_degree [DecidableRel G.Adj] (h3 : Conn3 G) (v : V) :
    3 ≤ G.degree v := by
  by_contra hlt
  have hc : ({v} ∪ G.neighborFinset v).card < Fintype.card V := by
    calc ({v} ∪ G.neighborFinset v).card ≤ ({v} : Finset V).card + (G.neighborFinset v).card :=
          Finset.card_union_le _ _
      _ < Fintype.card V := by
          rw [G.card_neighborFinset_eq_degree, Finset.card_singleton]
          have := h3.1
          omega
  obtain ⟨q, hq⟩ := exists_not_mem_of_card_lt hc
  rw [Finset.mem_union, not_or] at hq
  refine h3.not_sep (S := G.neighborFinset v) (A := {v})
    (by rw [G.card_neighborFinset_eq_degree]; omega) (Finset.singleton_nonempty v) ?_ ?_ hq.1 hq.2
  · simp
  · intro a ha w hw
    rw [Finset.mem_singleton] at ha
    subst ha
    exact Or.inr ((G.mem_neighborFinset _ _).2 hw)

/-! ### Agreement with `Kotzig.ThreeConnected` -/

theorem threeConnected_iff_conn3 (G : SimpleGraph V) : Kotzig.ThreeConnected G ↔ Conn3 G := by
  classical
  constructor
  · rintro ⟨h4, hc⟩
    refine ⟨h4, fun S hS ⟨A, ⟨a, ha⟩, hAS, hcl, q, hqA, hqS⟩ => ?_⟩
    have hconn := (connSet_iff_induce_connected G {v | v ∉ S}).2 (hc S hS)
    have haS : a ∉ S := Finset.disjoint_left.1 hAS ha
    obtain ⟨p, p', -, -, hpA, hp's, hp'A, hpp'⟩ :=
      (hconn.2 a haS q hqS).exit (P := (↑A : Set V)) ha hqA
    rcases hcl p hpA p' hpp' with h1 | h1
    · exact hp'A h1
    · exact hp's h1
  · rintro ⟨h4, hsep⟩
    refine ⟨h4, fun S hS => ?_⟩
    rw [← connSet_iff_induce_connected]
    obtain ⟨a, haS⟩ := exists_not_mem_of_card_lt (s := S) (by omega)
    set A := Finset.univ.filter (fun b => b ∉ S ∧ RIn G {v | v ∉ S} a b) with hAdef
    have hall : ∀ b, b ∉ S → b ∈ A := by
      intro b hb
      by_contra hbA
      refine hsep S hS ⟨A, ⟨a, ?_⟩, ?_, ?_, b, hbA, hb⟩
      · simp only [hAdef, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨haS, RIn.refl _⟩
      · rw [Finset.disjoint_left]
        intro x hx
        simp only [hAdef, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx.1
      · intro x hx w hw
        simp only [hAdef, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        by_cases hwS : w ∈ S
        · exact Or.inr hwS
        · exact Or.inl ⟨hwS, hx.2.tail hw hx.1 hwS⟩
    refine ⟨⟨a, haS⟩, fun x hx y hy => ?_⟩
    have hx' := hall x hx
    have hy' := hall y hy
    simp only [hAdef, Finset.mem_filter, Finset.mem_univ, true_and] at hx' hy'
    exact hx'.2.symm.trans hy'.2

/-! ### Contraction of a sep-contractible edge -/

theorem contractEdge_adj {u v : V} {a b : {w : V // w ≠ v}} :
    (contractEdge G u v).Adj a b ↔
      a ≠ b ∧ ((G.Adj a.1 b.1 ∨ (a.1 = u ∧ G.Adj v b.1)) ∨
        (G.Adj b.1 a.1 ∨ (b.1 = u ∧ G.Adj v a.1))) :=
  SimpleGraph.fromRel_adj _ _ _

theorem contractEdge_adj_of_adj {u v : V} {a b : {w : V // w ≠ v}} (h : G.Adj a.1 b.1) :
    (contractEdge G u v).Adj a b :=
  contractEdge_adj.2 ⟨fun e => h.ne (congrArg Subtype.val e), Or.inl (Or.inl h)⟩

theorem contractEdge_adj_u {u v : V} (hu : u ≠ v) {b : {w : V // w ≠ v}} (hbu : b.1 ≠ u)
    (h : G.Adj v b.1) : (contractEdge G u v).Adj ⟨u, hu⟩ b :=
  contractEdge_adj.2 ⟨fun e => hbu (congrArg Subtype.val e).symm, Or.inl (Or.inr ⟨rfl, h⟩)⟩

theorem card_ne (v : V) : Fintype.card {w : V // w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- **Contraction.** If `G` is `3`-connected with at least five vertices and the edge `uv` lies in
no separating triple, then `G / uv` is `3`-connected. -/
theorem conn3_contractEdge (h3 : Conn3 G) (h5 : 5 ≤ Fintype.card V) {u v : V} (huv : G.Adj u v)
    (hc : SepContractible G u v) : Conn3 (contractEdge G u v) := by
  classical
  have hune : u ≠ v := huv.ne
  set u' : {w : V // w ≠ v} := ⟨u, hune⟩ with hu'
  refine ⟨by rw [card_ne]; omega, fun T hT ⟨A', hA'ne, hA'T, hcl', q', hq'A, hq'T⟩ => ?_⟩
  set e : {w : V // w ≠ v} ↪ V := Function.Embedding.subtype _ with he
  set T0 := T.map e with hT0
  set A0 := A'.map e with hA0
  have memT0 : ∀ x : {w : V // w ≠ v}, x.1 ∈ T0 ↔ x ∈ T := fun x => by
    rw [hT0]; exact Finset.mem_map' e
  have memA0 : ∀ x : {w : V // w ≠ v}, x.1 ∈ A0 ↔ x ∈ A' := fun x => by
    rw [hA0]; exact Finset.mem_map' e
  have vT0 : v ∉ T0 := by
    intro h
    obtain ⟨x, -, hx⟩ := Finset.mem_map.1 h
    exact x.2 hx
  have vA0 : v ∉ A0 := by
    intro h
    obtain ⟨x, -, hx⟩ := Finset.mem_map.1 h
    exact x.2 hx
  have hdisj0 : ∀ x, x ∈ A0 → x ∉ T0 := by
    intro x hx hxT
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.disjoint_left.1 hA'T hy ((memT0 y).1 hxT)
  -- a `G`-neighbour `w ≠ v` of a vertex of `A0` lies in `A0 ∪ T0`
  have step : ∀ x ∈ A0, ∀ w, G.Adj x w → (hw : w ≠ v) → w ∈ A0 ∨ w ∈ T0 := by
    intro x hx w hxw hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    rcases hcl' y hy ⟨w, hw⟩ (contractEdge_adj_of_adj hxw) with h1 | h1
    · exact Or.inl ((memA0 ⟨w, hw⟩).2 h1)
    · exact Or.inr ((memT0 ⟨w, hw⟩).2 h1)
  have hq0A : q'.1 ∉ A0 := fun h => hq'A ((memA0 q').1 h)
  have hq0T : q'.1 ∉ T0 := fun h => hq'T ((memT0 q').1 h)
  obtain ⟨a0, ha0⟩ := hA'ne
  have hT0card : T0.card ≤ 2 := by rw [hT0, Finset.card_map]; exact hT
  by_cases huT : u' ∈ T
  · -- the separator of `G` is `T0 ∪ {v}`
    have hS : IsSep G (insert v T0) := by
      refine ⟨A0, ⟨a0.1, (memA0 a0).2 ha0⟩, ?_, ?_, q'.1, hq0A, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hx hxS
        rcases Finset.mem_insert.1 hxS with h | h
        · exact vA0 (h ▸ hx)
        · exact hdisj0 x hx h
      · intro x hx w hxw
        by_cases hw : w = v
        · exact Or.inr (Finset.mem_insert.2 (Or.inl hw))
        · rcases step x hx w hxw hw with h | h
          · exact Or.inl h
          · exact Or.inr (Finset.mem_insert_of_mem h)
      · rw [Finset.mem_insert, not_or]
        exact ⟨q'.2, hq0T⟩
    have huT0 : u ∈ T0 := (memT0 u').2 huT
    -- `insert v T0 ⊆ {u, v, w}` for some `w`
    obtain ⟨w, hw⟩ : ∃ w, insert v T0 = {u, v, w} ∨ (insert v T0).card ≤ 2 := by
      by_cases hc2 : T0.card ≤ 1
      · refine ⟨u, Or.inr ?_⟩
        calc (insert v T0).card ≤ T0.card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 := by omega
      · have hc2' : T0.card = 2 := by omega
        obtain ⟨w, hwT, hwu⟩ := Finset.exists_mem_ne (by omega : 1 < T0.card) u
        refine ⟨w, Or.inl ?_⟩
        have hT0eq : T0 = {u, w} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact huT0
            · exact hwT
          · rw [hc2', Finset.card_pair hwu.symm]
        rw [hT0eq]
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
    rcases hw with hw | hw
    · exact hc w (hw ▸ hS)
    · exact h3.2 _ hw hS
  · by_cases huA : u' ∈ A'
    · -- the side of `G` is `A0 ∪ {v}`
      refine h3.2 T0 hT0card ⟨insert v A0, ⟨v, Finset.mem_insert_self _ _⟩, ?_, ?_, q'.1, ?_, hq0T⟩
      · rw [Finset.disjoint_left]
        intro x hx hxT
        rcases Finset.mem_insert.1 hx with h | h
        · exact vT0 (h ▸ hxT)
        · exact hdisj0 x h hxT
      · intro x hx w hxw
        rcases Finset.mem_insert.1 hx with hxv | hx
        · -- `x = v`
          rw [hxv] at hxw
          by_cases hwu : w = u
          · exact Or.inl (Finset.mem_insert_of_mem (hwu ▸ (memA0 u').2 huA))
          · have hwv : w ≠ v := hxw.ne.symm
            rcases hcl' u' huA ⟨w, hwv⟩ (contractEdge_adj_u hune hwu hxw) with h1 | h1
            · exact Or.inl (Finset.mem_insert_of_mem ((memA0 ⟨w, hwv⟩).2 h1))
            · exact Or.inr ((memT0 ⟨w, hwv⟩).2 h1)
        · by_cases hw : w = v
          · exact Or.inl (Finset.mem_insert.2 (Or.inl hw))
          · rcases step x hx w hxw hw with h | h
            · exact Or.inl (Finset.mem_insert_of_mem h)
            · exact Or.inr h
      · rw [Finset.mem_insert, not_or]
        exact ⟨q'.2, hq0A⟩
    · refine h3.2 T0 hT0card ⟨A0, ⟨a0.1, (memA0 a0).2 ha0⟩, ?_, ?_, q'.1, hq0A, hq0T⟩
      · rw [Finset.disjoint_left]
        exact fun x hx => hdisj0 x hx
      · intro x hx w hxw
        by_cases hw : w = v
        · exfalso
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
          have hyu : y ≠ u' := fun h => huA (h ▸ hy)
          have hyu' : y.1 ≠ u := fun h => hyu (Subtype.ext h)
          have hadj : (contractEdge G u v).Adj y u' :=
            (contractEdge_adj_u hune hyu' (hw ▸ hxw).symm).symm
          rcases hcl' y hy u' hadj with h1 | h1
          · exact huA h1
          · exact huT h1
        · exact step x hx w hxw hw

/-! ### Tutte's lemma, from Thomassen's lemma of the Kuratowski entry -/

theorem noSmallSep_univ (h3 : Conn3 G) : NoSmallSep G Finset.univ := by
  intro A B hAB hcard hcross
  by_contra hn
  rw [not_or] at hn
  obtain ⟨p, hpA, hpB⟩ := Finset.not_subset.1 hn.1
  obtain ⟨q, hqB, hqA⟩ := Finset.not_subset.1 hn.2
  refine h3.2 (A ∩ B) hcard ⟨A \ B, ⟨p, Finset.mem_sdiff.2 ⟨hpA, hpB⟩⟩, ?_, ?_, q, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_inter.1 hx').2
  · intro x hx w hxw
    have hx' := Finset.mem_sdiff.1 hx
    have hw : w ∈ A ∪ B := hAB ▸ Finset.mem_univ w
    by_cases hwA : w ∈ A
    · by_cases hwB : w ∈ B
      · exact Or.inr (Finset.mem_inter.2 ⟨hwA, hwB⟩)
      · exact Or.inl (Finset.mem_sdiff.2 ⟨hwA, hwB⟩)
    · have hwB : w ∈ B := (Finset.mem_union.1 hw).resolve_left hwA
      exact absurd hxw (hcross x hx'.1 hx'.2 w hwB hwA)
  · intro h
    exact hqA (Finset.mem_sdiff.1 h).1
  · intro h
    exact hqA (Finset.mem_inter.1 h).1

theorem sepContractible_of_noSmallSep {x y : V} (hxy : G.Adj x y)
    (h : NoSmallSep (contractGraph G x y) (Finset.univ.erase y)) : SepContractible G x y := by
  intro w ⟨A, ⟨p, hp⟩, hAS, hcl, q, hqA, hqS⟩
  have hpS : p ∉ ({x, y, w} : Finset V) := Finset.disjoint_left.1 hAS hp
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqS hpS
  set A' := (A ∪ {x, w}).erase y with hA'
  set B' := (Finset.univ.erase y) \ A with hB'
  have key := h A' B' ?_ ?_ ?_
  · rcases key with hk | hk
    · have hpA' : p ∈ A' := Finset.mem_erase.2 ⟨hpS.2.1, Finset.mem_union_left _ hp⟩
      exact (Finset.mem_sdiff.1 (hk hpA')).2 hp
    · have hq : q ∈ B' :=
        Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hqS.2.1, Finset.mem_univ _⟩, hqA⟩
      have := Finset.mem_of_mem_erase (hk hq)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1 | h1
      · exact hqA h1
      · exact hqS.1 h1
      · exact hqS.2.2 h1
  · ext z
    simp only [hA', hB', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  · have hsub : A' ∩ B' ⊆ {x, w} := by
      intro z hz
      simp only [hA', hB', Finset.mem_inter, Finset.mem_erase, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_univ, and_true] at hz
      rcases hz.1.2 with h1 | h1
      · exact absurd h1 hz.2.2
      · exact h1
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · intro u hu huB v hv hvA hadj
    have huA : u ∈ A := by
      by_contra hn
      exact huB (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hu).1,
        Finset.mem_univ _⟩, hn⟩)
    have hv' := Finset.mem_sdiff.1 hv
    have hvy : v ≠ y := (Finset.mem_erase.1 hv'.1).1
    have hvx : v ≠ x := fun e => hvA (Finset.mem_erase.2 ⟨e ▸ hxy.ne, by simp [e]⟩)
    have hvw : v ≠ w := fun e => hvA (Finset.mem_erase.2 ⟨hvy, by simp [e]⟩)
    have hux : u ≠ x := fun e => Finset.disjoint_left.1 hAS huA (by simp [e])
    rcases (contractGraph_adj.1 hadj).2.2.2 with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
    · rcases hcl u huA v h1 with h2 | h2
      · exact hv'.2 h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with h2 | h2 | h2
        · exact hvx h2
        · exact hvy h2
        · exact hvw h2
    · exact hux h1
    · exact hvx h1

/-- **Tutte's lemma** (via Thomassen's lemma of the Kuratowski entry): a `3`-connected graph
has an edge lying in no separating triple. -/
theorem exists_sepContractible (h3 : Conn3 G) : ∃ x y, G.Adj x y ∧ SepContractible G x y := by
  obtain ⟨x, y, hxy, hns⟩ := exists_contractible_edge_of_noSmallSep (S := Finset.univ)
    (fun u _ _ => Finset.mem_univ u) (noSmallSep_univ h3)
    (by rw [Finset.card_univ]; have := h3.1; omega)
  exact ⟨x, y, hxy, sepContractible_of_noSmallSep hxy hns⟩

end DvorakSkrekovski
