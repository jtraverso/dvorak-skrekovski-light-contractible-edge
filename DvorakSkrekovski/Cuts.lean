/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.Sep

/-!
# Three-cuts of `3`-connected graphs

Purely graph-theoretic facts about separating triples, phrased with closed sets.

* `sepContractible_of_triangle_nbr` (Lemma 2 of Dvořák–Škrekovski): if `x` is a `3`-vertex with
  neighbours `a, b, c` and `ab` is an edge, then `xc` lies in no separating triple.
* `nbr_subset_of_two_seps` (Lemma 3): if `x` is a `3`-vertex with neighbours `a, b, c` and both
  `xa` and `xb` lie in separating triples `{x, a, w₁}`, `{x, b, w₂}`, then the neighbours of `b`
  are among `x, a, w₁`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The graph `G` with the edge `bc` added. -/
def addEdge (G : SimpleGraph V) (b c : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => G.Adj x y ∨ (x = b ∧ y = c)

theorem addEdge_adj {b c x y : V} (hbc : b ≠ c) :
    (addEdge G b c).Adj x y ↔ G.Adj x y ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = b) := by
  unfold addEdge
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, (h | h) | (h | h)⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
  · rintro (h | h | h)
    · exact ⟨h.ne, Or.inl (Or.inl h)⟩
    · exact ⟨by rw [h.1, h.2]; exact hbc, Or.inl (Or.inr h)⟩
    · exact ⟨by rw [h.1, h.2]; exact hbc.symm, Or.inr (Or.inr ⟨h.2, h.1⟩)⟩

theorem le_addEdge (b c : V) : G ≤ addEdge G b c := by
  intro x y h
  unfold addEdge
  rw [SimpleGraph.fromRel_adj]
  exact ⟨h.ne, Or.inl (Or.inl h)⟩

/-- A closed set of `G` not crossed by the new edge stays closed in `G + bc`. -/
theorem Closed.addEdge {S F : Finset V} {b c : V} (hbc : b ≠ c) (h : Closed G S F)
    (hb : b ∈ F → c ∈ F ∨ c ∈ S) (hc : c ∈ F → b ∈ F ∨ b ∈ S) :
    Closed (DvorakSkrekovski.addEdge G b c) S F := by
  intro v hv u hvu
  rcases (addEdge_adj hbc).1 hvu with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h v hv u h1
  · exact hb hv
  · exact hc hv

/-- Removing a vertex of the separator that has no neighbour in the closed set. -/
theorem Closed.erase_of_not_adj {S A : Finset V} (h : Closed G S A) {s : V}
    (hs : ∀ a ∈ A, ¬ G.Adj a s) : Closed G (S.erase s) A := by
  intro a ha w hw
  rcases h a ha w hw with h1 | h1
  · exact Or.inl h1
  · refine Or.inr (Finset.mem_erase.2 ⟨?_, h1⟩)
    rintro rfl
    exact hs a ha hw

/-- A closed set with a boundary of at most two vertices, missing a vertex, contradicts
`3`-connectivity. -/
theorem Conn3.false_of_closed (h3 : Conn3 G) {T F : Finset V} (hT : T.card ≤ 2) {w : V}
    (hw : w ∈ F) (hFT : ∀ v ∈ F, v ∉ T) (hcl : Closed G T F) {q : V} (hqF : q ∉ F)
    (hqT : q ∉ T) : False :=
  h3.not_sep hT ⟨w, hw⟩ (Finset.disjoint_left.2 hFT) hcl hqF hqT

theorem card_pair_le (a b : V) : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two

theorem card_triple_le (a b c : V) : ({a, b, c} : Finset V).card ≤ 3 := Finset.card_le_three

theorem sepContractible_comm {u v : V} (h : SepContractible G u v) : SepContractible G v u :=
  fun w hw => h w (by rwa [Finset.insert_comm] at hw)

/-! ### The two sides of a separation -/

/-- `E` and `E'` are the two sides of a separation with separator `S`: both nonempty and
closed, and every vertex lies in exactly one of `E`, `S`, `E'`. -/
def IsSides (G : SimpleGraph V) (S E E' : Finset V) : Prop :=
  E.Nonempty ∧ E'.Nonempty ∧ Closed G S E ∧ Closed G S E' ∧
    ∀ v, (v ∈ E ∧ v ∉ S ∧ v ∉ E') ∨ (v ∈ S ∧ v ∉ E ∧ v ∉ E') ∨ (v ∈ E' ∧ v ∉ S ∧ v ∉ E)

namespace IsSides

variable {S E E' : Finset V}

theorem symm (h : IsSides G S E E') : IsSides G S E' E := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h2, h1, h4, h3, fun v => ?_⟩
  rcases h5 v with h | h | h
  · exact Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2⟩)
  · exact Or.inr (Or.inl ⟨h.1, h.2.2, h.2.1⟩)
  · exact Or.inl ⟨h.1, h.2.1, h.2.2⟩

theorem left (h : IsSides G S E E') {v : V} (hv : v ∈ E) : v ∉ S ∧ v ∉ E' := by
  rcases h.2.2.2.2 v with h | h | h
  · exact ⟨h.2.1, h.2.2⟩
  · exact absurd hv h.2.1
  · exact absurd hv h.2.2

theorem right (h : IsSides G S E E') {v : V} (hv : v ∈ E') : v ∉ S ∧ v ∉ E := h.symm.left hv

theorem sep (h : IsSides G S E E') {v : V} (hv : v ∈ S) : v ∉ E ∧ v ∉ E' :=
  ⟨fun h' => (h.left h').1 hv, fun h' => (h.right h').1 hv⟩

theorem mem_or (h : IsSides G S E E') {v : V} (hv : v ∉ S) : v ∈ E ∨ v ∈ E' := by
  rcases h.2.2.2.2 v with h | h | h
  · exact Or.inl h.1
  · exact absurd h.1 hv
  · exact Or.inr h.1

theorem closedL (h : IsSides G S E E') : Closed G S E := h.2.2.1

theorem closedR (h : IsSides G S E E') : Closed G S E' := h.2.2.2.1

/-- A vertex of `E` adjacent to `u ∉ S` forces `u ∈ E`. -/
theorem memL_of_adj (h : IsSides G S E E') {v u : V} (hv : v ∈ E) (hvu : G.Adj v u)
    (hu : u ∉ S) : u ∈ E := h.closedL.mem_of_adj hv hvu hu

theorem memR_of_adj (h : IsSides G S E E') {v u : V} (hv : v ∈ E') (hvu : G.Adj v u)
    (hu : u ∉ S) : u ∈ E' := h.closedR.mem_of_adj hv hvu hu

/-- No edge between the two sides. -/
theorem not_adj (h : IsSides G S E E') {v u : V} (hv : v ∈ E) (hu : u ∈ E') : ¬ G.Adj v u :=
  fun hvu => (h.right hu).2 (h.memL_of_adj hv hvu (h.right hu).1)

theorem isSep (h : IsSides G S E E') : IsSep G S := by
  obtain ⟨p, hp⟩ := h.1
  obtain ⟨q, hq⟩ := h.2.1
  exact ⟨E, ⟨p, hp⟩, Finset.disjoint_left.2 fun v hv => (h.left hv).1, h.closedL, q,
    (h.right hq).2, (h.right hq).1⟩

/-- Every vertex of a separator of size at most three has a neighbour on each side. -/
theorem exists_adj (h : IsSides G S E E') (h3 : Conn3 G) (hS : S.card ≤ 3) {s : V}
    (hs : s ∈ S) : ∃ e ∈ E, G.Adj s e := by
  obtain ⟨q, hq⟩ := h.2.1
  exact h3.exists_adj_of_closed hS h.1 (Finset.disjoint_left.2 fun v hv => (h.left hv).1)
    h.closedL ⟨q, (h.right hq).2, (h.right hq).1⟩ hs

end IsSides

/-- The two sides of a separation. -/
theorem IsSep.sides {S : Finset V} (h : IsSep G S) : ∃ E E' : Finset V, IsSides G S E E' := by
  obtain ⟨A, hA, hAS, hcl, q, hqA, hqS⟩ := h
  refine ⟨A, Finset.univ \ (A ∪ S), hA, ⟨q, by simp [hqA, hqS]⟩, hcl, hcl.compl, fun v => ?_⟩
  by_cases hv : v ∈ A
  · exact Or.inl ⟨hv, Finset.disjoint_left.1 hAS hv, by simp [hv]⟩
  · by_cases hvS : v ∈ S
    · exact Or.inr (Or.inl ⟨hvS, hv, by simp [hvS]⟩)
    · exact Or.inr (Or.inr ⟨by simp [hv, hvS], hvS, hv⟩)

/-- A separating triple of a `3`-connected graph has three distinct elements. -/
theorem Conn3.ne_of_sep (h3 : Conn3 G) {x y z : V} (h : IsSep G {x, y, z}) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨fun e => h3.2 _ ?_ h, fun e => h3.2 _ ?_ h, fun e => h3.2 _ ?_ h⟩
  · refine (Finset.card_le_card (t := {y, z}) (fun a ha => ?_)).trans (card_pair_le _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with h | h | h <;> simp [h, e]
  · refine (Finset.card_le_card (t := {y, z}) (fun a ha => ?_)).trans (card_pair_le _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with h | h | h <;> simp [h, e]
  · refine (Finset.card_le_card (t := {x, z}) (fun a ha => ?_)).trans (card_pair_le _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with h | h | h <;> simp [h, e]

/-! ### Lemma 2 -/

/-- **Lemma 2.** If the neighbours of `x` are among `a, b, c` and `ab` is an edge, then `xc` lies
in no separating triple. -/
theorem sepContractible_of_triangle_nbr (h3 : Conn3 G) {x a b c : V}
    (hN : ∀ w, G.Adj x w → w = a ∨ w = b ∨ w = c) (hab : G.Adj a b) :
    SepContractible G x c := by
  intro w hsep
  obtain ⟨E, E', hs⟩ := hsep.sides
  have hxS : x ∈ ({x, c, w} : Finset V) := by simp
  -- the side not containing `a, b` is separated by `{c, w}`
  have side : ∀ F F' : Finset V, IsSides G {x, c, w} F F' → a ∉ F → b ∉ F → False := by
    intro F F' hF haF hbF
    obtain ⟨p, hp⟩ := hF.1
    obtain ⟨q, hq⟩ := hF.2.1
    have hc2 : Closed G (({x, c, w} : Finset V).erase x) F := by
      refine hF.closedL.erase_of_not_adj (fun v hv hvx => ?_)
      rcases hN v hvx.symm with rfl | rfl | rfl
      · exact haF hv
      · exact hbF hv
      · exact (hF.left hv).1 (by simp)
    refine h3.false_of_closed (T := ({x, c, w} : Finset V).erase x) ?_ hp
      (fun v hv hv' => (hF.left hv).1 (Finset.mem_of_mem_erase hv')) hc2 (hF.right hq).2
      (fun h => (hF.right hq).1 (Finset.mem_of_mem_erase h))
    rw [Finset.card_erase_of_mem hxS]
    have := card_triple_le x c w
    omega
  by_cases hA : a ∈ E ∨ b ∈ E
  · refine side E' E hs.symm (fun ha => ?_) (fun hb => ?_)
    · rcases hA with h | h
      · exact (hs.left h).2 ha
      · exact hs.not_adj h ha hab.symm
    · rcases hA with h | h
      · exact hs.not_adj h hb hab
      · exact (hs.left h).2 hb
  · push Not at hA
    exact side E E' hs hA.1 hA.2

/-! ### Lemma 3 -/

/-- **Lemma 3.** Let `x` have exactly the neighbours `a, b, c` (distinct), and let `{x, a, w₁}`
and `{x, b, w₂}` separate `G`. Then every neighbour of `b` is `x`, `a` or `w₁`. -/
theorem nbr_subset_of_two_seps (h3 : Conn3 G) {x a b c w₁ w₂ : V}
    (hN : ∀ w, G.Adj x w ↔ w = a ∨ w = b ∨ w = c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs1 : IsSep G {x, a, w₁}) (hs2 : IsSep G {x, b, w₂}) :
    ∀ w, G.Adj b w → w = x ∨ w = a ∨ w = w₁ := by
  obtain ⟨hxa, hxw1, haw1⟩ := h3.ne_of_sep hs1
  obtain ⟨hxb, hxw2, hbw2⟩ := h3.ne_of_sep hs2
  have hxc : x ≠ c := fun e => G.loopless.irrefl x ((hN x).2 (Or.inr (Or.inr e)))
  have hS1 : ∀ v, v ∈ ({x, a, w₁} : Finset V) ↔ v = x ∨ v = a ∨ v = w₁ := fun v => by simp
  have hS2 : ∀ v, v ∈ ({x, b, w₂} : Finset V) ↔ v = x ∨ v = b ∨ v = w₂ := fun v => by simp
  -- orient the sides of the first separation: `b ∈ P`, `c ∈ P'`
  obtain ⟨P, P', hP, hbP, hcP'⟩ : ∃ P P', IsSides G {x, a, w₁} P P' ∧ b ∈ P ∧ c ∈ P' := by
    obtain ⟨E, E', hs⟩ := hs1.sides
    obtain ⟨e, he, hxe⟩ := hs.exists_adj h3 (card_triple_le _ _ _) (by simp : x ∈ _)
    obtain ⟨e', he', hxe'⟩ := hs.symm.exists_adj h3 (card_triple_le _ _ _) (by simp : x ∈ _)
    have hea : e ≠ a := fun h => (hs.left he).1 (by simp [h])
    have hea' : e' ≠ a := fun h => (hs.right he').1 (by simp [h])
    rcases (hN e).1 hxe with h | h | h
    · exact absurd h hea
    · subst h
      rcases (hN e').1 hxe' with h' | h' | h'
      · exact absurd h' hea'
      · subst h'; exact absurd he (hs.right he').2
      · subst h'; exact ⟨E, E', hs, he, he'⟩
    · subst h
      rcases (hN e').1 hxe' with h' | h' | h'
      · exact absurd h' hea'
      · subst h'; exact ⟨E', E, hs.symm, he', he⟩
      · subst h'; exact absurd he (hs.right he').2
  obtain ⟨Q, Q', hQ, haQ, hcQ'⟩ : ∃ Q Q', IsSides G {x, b, w₂} Q Q' ∧ a ∈ Q ∧ c ∈ Q' := by
    obtain ⟨E, E', hs⟩ := hs2.sides
    obtain ⟨e, he, hxe⟩ := hs.exists_adj h3 (card_triple_le _ _ _) (by simp : x ∈ _)
    obtain ⟨e', he', hxe'⟩ := hs.symm.exists_adj h3 (card_triple_le _ _ _) (by simp : x ∈ _)
    have heb : e ≠ b := fun h => (hs.left he).1 (by simp [h])
    have heb' : e' ≠ b := fun h => (hs.right he').1 (by simp [h])
    rcases (hN e).1 hxe with h | h | h
    · subst h
      rcases (hN e').1 hxe' with h' | h' | h'
      · subst h'; exact absurd he (hs.right he').2
      · exact absurd h' heb'
      · subst h'; exact ⟨E, E', hs, he, he'⟩
    · exact absurd h heb
    · subst h
      rcases (hN e').1 hxe' with h' | h' | h'
      · subst h'; exact ⟨E', E, hs.symm, he', he⟩
      · exact absurd h' heb'
      · subst h'; exact absurd he (hs.right he').2
  -- locations of the named vertices
  have xS1 : x ∈ ({x, a, w₁} : Finset V) := by simp
  have aS1 : a ∈ ({x, a, w₁} : Finset V) := by simp
  have w1S1 : w₁ ∈ ({x, a, w₁} : Finset V) := by simp
  have xS2 : x ∈ ({x, b, w₂} : Finset V) := by simp
  have bS2 : b ∈ ({x, b, w₂} : Finset V) := by simp
  have w2S2 : w₂ ∈ ({x, b, w₂} : Finset V) := by simp
  have hcS2 := hQ.right hcQ'
  have haS2 := hQ.left haQ
  have hbS1 := hP.left hbP
  have hcS1 := hP.right hcP'
  -- `x` has no neighbour in `P ∩ Q'` or in `P ∩ Q`
  have hxP : ∀ v, v ∈ P → G.Adj v x → v = b := by
    intro v hv hvx
    rcases (hN v).1 hvx.symm with rfl | rfl | rfl
    · exact absurd aS1 (hP.left hv).1
    · rfl
    · exact absurd hv (hP.right hcP').2
  -- Step 1: `w₁ ≠ w₂`
  have hw12 : w₁ ≠ w₂ := by
    intro e
    subst e
    refine h3.false_of_closed (T := {x, w₁}) (F := P'.filter (· ∈ Q')) (card_pair_le _ _)
      (Finset.mem_filter.2 ⟨hcP', hcQ'⟩) ?_ ?_ (q := a) ?_ ?_
    · intro v hv hvT
      have hv := Finset.mem_filter.1 hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl
      · exact (hP.right hv.1).1 xS1
      · exact (hP.right hv.1).1 w1S1
    · intro v hv u hvu
      have hv := Finset.mem_filter.1 hv
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases hP.closedR v hv.1 u hvu with h1 | h1 <;>
        rcases hQ.closedR v hv.2 u hvu with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · rcases (hS2 u).1 h2 with rfl | rfl | rfl
        · exact absurd xS1 (hP.right h1).1
        · exact absurd hbP (hP.right h1).2
        · exact Or.inr (Or.inr rfl)
      · rcases (hS1 u).1 h1 with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd haQ (hQ.right h2).2
        · exact Or.inr (Or.inr rfl)
      · rcases (hS1 u).1 h1 with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · rcases (hS2 u).1 h2 with h | h | h
          · exact Or.inr (Or.inl h)
          · exact absurd h hab
          · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inr rfl)
    · simp only [Finset.mem_filter, not_and]
      exact fun h => absurd aS1 (hP.right h).1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hxa, haw1⟩
  -- Step 2: `w₁ ∈ Q'`
  have hw1Q' : w₁ ∈ Q' := by
    have hw1S2 : w₁ ∉ ({x, b, w₂} : Finset V) := by
      rw [hS2]
      rintro (h | h | h)
      · exact hxw1 h.symm
      · exact (hP.left hbP).1 (h ▸ w1S1)
      · exact hw12 h
    rcases hQ.mem_or hw1S2 with h | h
    · exfalso
      refine h3.false_of_closed (T := {x, w₂}) (F := P'.filter (· ∈ Q')) (card_pair_le _ _)
        (Finset.mem_filter.2 ⟨hcP', hcQ'⟩) ?_ ?_ (q := b) ?_ ?_
      · intro v hv hvT
        have hv := Finset.mem_filter.1 hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
        rcases hvT with rfl | rfl
        · exact (hP.right hv.1).1 xS1
        · exact (hQ.right hv.2).1 w2S2
      · intro v hv u hvu
        have hv := Finset.mem_filter.1 hv
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        rcases hP.closedR v hv.1 u hvu with h1 | h1 <;>
          rcases hQ.closedR v hv.2 u hvu with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · rcases (hS2 u).1 h2 with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hbP (hP.right h1).2
          · exact Or.inr (Or.inr rfl)
        · rcases (hS1 u).1 h1 with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd haQ (hQ.right h2).2
          · exact absurd h (hQ.right h2).2
        · rcases (hS2 u).1 h2 with h | h | h
          · exact Or.inr (Or.inl h)
          · exact absurd (h ▸ h1) hbS1.1
          · exact Or.inr (Or.inr h)
      · simp only [Finset.mem_filter, not_and]
        exact fun h => absurd hbP (hP.right h).2
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hxb, hbw2⟩
    · exact h
  -- symmetric: `w₂ ∈ P'`
  have hw2P' : w₂ ∈ P' := by
    have hw2S1 : w₂ ∉ ({x, a, w₁} : Finset V) := by
      rw [hS1]
      rintro (h | h | h)
      · exact hxw2 h.symm
      · exact (hQ.left haQ).1 (h ▸ w2S2)
      · exact hw12 h.symm
    rcases hP.mem_or hw2S1 with h | h
    · exfalso
      refine h3.false_of_closed (T := {x, w₁}) (F := P'.filter (· ∈ Q')) (card_pair_le _ _)
        (Finset.mem_filter.2 ⟨hcP', hcQ'⟩) ?_ ?_ (q := a) ?_ ?_
      · intro v hv hvT
        have hv := Finset.mem_filter.1 hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
        rcases hvT with rfl | rfl
        · exact (hP.right hv.1).1 xS1
        · exact (hP.right hv.1).1 w1S1
      · intro v hv u hvu
        have hv := Finset.mem_filter.1 hv
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        rcases hP.closedR v hv.1 u hvu with h1 | h1 <;>
          rcases hQ.closedR v hv.2 u hvu with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · rcases (hS2 u).1 h2 with rfl | rfl | rfl
          · exact absurd xS1 (hP.right h1).1
          · exact absurd hbP (hP.right h1).2
          · exact absurd h (hP.right h1).2
        · rcases (hS1 u).1 h1 with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd haQ (hQ.right h2).2
          · exact Or.inr (Or.inr rfl)
        · rcases (hS1 u).1 h1 with h | h | h
          · exact Or.inr (Or.inl h)
          · exact absurd (h ▸ h2) haS2.1
          · exact Or.inr (Or.inr h)
      · simp only [Finset.mem_filter, not_and]
        exact fun h => absurd aS1 (hP.right h).1
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hxa, haw1⟩
    · exact h
  -- Step 3: the corners `P ∩ Q'` and `P ∩ Q` are empty
  have corner1 : ∀ v, v ∈ P → v ∉ Q' := by
    intro v0 hv0P hv0Q
    refine h3.false_of_closed (T := {b, w₁}) (F := P.filter (· ∈ Q')) (card_pair_le _ _)
      (Finset.mem_filter.2 ⟨hv0P, hv0Q⟩) ?_ ?_ (q := c) ?_ ?_
    · intro v hv hvT
      have hv := Finset.mem_filter.1 hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl
      · exact (hQ.right hv.2).1 bS2
      · exact (hP.left hv.1).1 w1S1
    · intro v hv u hvu
      have hv := Finset.mem_filter.1 hv
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases hP.closedL v hv.1 u hvu with h1 | h1 <;>
        rcases hQ.closedR v hv.2 u hvu with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · rcases (hS2 u).1 h2 with rfl | rfl | rfl
        · exact absurd xS1 (hP.left h1).1
        · exact Or.inr (Or.inl rfl)
        · exact absurd hw2P' (hP.left h1).2
      · rcases (hS1 u).1 h1 with rfl | rfl | rfl
        · exact absurd (hxP v hv.1 hvu) (fun e => (hQ.right hv.2).1 (e ▸ bS2))
        · exact absurd haQ (hQ.right h2).2
        · exact Or.inr (Or.inr rfl)
      · rcases (hS1 u).1 h1 with rfl | rfl | rfl
        · exact absurd (hxP v hv.1 hvu) (fun e => (hQ.right hv.2).1 (e ▸ bS2))
        · exact absurd h2 haS2.1
        · exact Or.inr (Or.inr rfl)
    · simp only [Finset.mem_filter, not_and]
      exact fun h => absurd hcP' (hP.left h).2
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hbc.symm, fun e => hcS1.1 (e ▸ w1S1)⟩
  have corner2 : ∀ v, v ∈ P → v ∉ Q := by
    intro v0 hv0P hv0Q
    refine h3.false_of_closed (T := {a, b}) (F := P.filter (· ∈ Q)) (card_pair_le _ _)
      (Finset.mem_filter.2 ⟨hv0P, hv0Q⟩) ?_ ?_ (q := c) ?_ ?_
    · intro v hv hvT
      have hv := Finset.mem_filter.1 hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl
      · exact (hP.left hv.1).1 aS1
      · exact (hQ.left hv.2).1 bS2
    · intro v hv u hvu
      have hv := Finset.mem_filter.1 hv
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rcases hP.closedL v hv.1 u hvu with h1 | h1 <;>
        rcases hQ.closedL v hv.2 u hvu with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · rcases (hS2 u).1 h2 with rfl | rfl | rfl
        · exact absurd xS1 (hP.left h1).1
        · exact Or.inr (Or.inr rfl)
        · exact absurd hw2P' (hP.left h1).2
      · rcases (hS1 u).1 h1 with rfl | rfl | rfl
        · exact absurd (hxP v hv.1 hvu) (fun e => (hQ.left hv.2).1 (e ▸ bS2))
        · exact Or.inr (Or.inl rfl)
        · exact absurd hw1Q' (hQ.left h2).2
      · rcases (hS1 u).1 h1 with rfl | rfl | rfl
        · exact absurd (hxP v hv.1 hvu) (fun e => (hQ.left hv.2).1 (e ▸ bS2))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by
            rcases (hS2 u).1 h2 with h | h | h
            · exact absurd h hxw1.symm
            · exact absurd (h ▸ w1S1) hbS1.1
            · exact absurd h hw12))
    · simp only [Finset.mem_filter, not_and]
      exact fun h => absurd hcP' (hP.left h).2
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hac.symm, hbc.symm⟩
  -- hence `P = {b}`, and the neighbours of `b` lie in `{x, a, w₁}`
  have hPb : ∀ v, v ∈ P → v = b := by
    intro v hv
    have hvS2 : v ∈ ({x, b, w₂} : Finset V) := by
      by_contra hn
      rcases hQ.mem_or hn with h | h
      · exact corner2 v hv h
      · exact corner1 v hv h
    rcases (hS2 v).1 hvS2 with rfl | rfl | rfl
    · exact absurd xS1 (hP.left hv).1
    · rfl
    · exact absurd hw2P' (hP.left hv).2
  intro w hbw
  rcases hP.closedL b hbP w hbw with h | h
  · exact absurd (hPb w h) (G.ne_of_adj hbw).symm
  · exact (hS1 w).1 h

end DvorakSkrekovski
