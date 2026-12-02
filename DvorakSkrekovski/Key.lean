/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.Cuts

/-!
# The key configuration of Lemmas 6–8

Let `{a, b, c}` separate a `3`-connected graph `G`, with `ab` an edge and `bc` not an edge, and
let `xy` be an edge lying in a separating triple `{x, y, z}` of `G` but in no separating triple of
`G + bc`. Then:

* if `a ∉ {x, y}`, every neighbour of `c` is `x`, `y` or `z` (`key_case_one`);
* if `a = x`, every neighbour of `y` is `a`, `b` or `c` (`key_case_two`).

These are the conclusions of Lemma 7 of Dvořák–Škrekovski (`c` resp. `y` has degree three).
The paper derives them from the facial structure of the plane graph (Lemma 6); here they are
proved for arbitrary `3`-connected graphs, with closed sets only.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The separation `{x, y, z}` of `G` is destroyed by the edge `bc`: some side contains `b` but
not `c`. -/
theorem exists_side_b {b c x y z : V} (hbc : b ≠ c) (hs2 : IsSep G {x, y, z})
    (hkill : SepContractible (addEdge G b c) x y) :
    ∃ D : Finset V, Closed G {x, y, z} D ∧ (∀ v ∈ D, v ∉ ({x, y, z} : Finset V)) ∧ b ∈ D ∧
      c ∉ D ∧ c ∉ ({x, y, z} : Finset V) := by
  obtain ⟨E, E', hs⟩ := hs2.sides
  by_cases h1 : b ∈ E ∧ c ∈ E'
  · exact ⟨E, hs.closedL, fun v hv => (hs.left hv).1, h1.1, (hs.right h1.2).2, (hs.right h1.2).1⟩
  by_cases h2 : b ∈ E' ∧ c ∈ E
  · exact ⟨E', hs.closedR, fun v hv => (hs.right hv).1, h2.1, (hs.left h2.2).2,
      (hs.left h2.2).1⟩
  exfalso
  have hcl : Closed (addEdge G b c) {x, y, z} E := by
    refine hs.closedL.addEdge hbc (fun hb => ?_) (fun hc => ?_)
    · by_cases hcS : c ∈ ({x, y, z} : Finset V)
      · exact Or.inr hcS
      · rcases hs.mem_or hcS with h | h
        · exact Or.inl h
        · exact absurd ⟨hb, h⟩ h1
    · by_cases hbS : b ∈ ({x, y, z} : Finset V)
      · exact Or.inr hbS
      · rcases hs.mem_or hbS with h | h
        · exact Or.inl h
        · exact absurd ⟨h, hc⟩ h2
  obtain ⟨q, hq⟩ := hs.2.1
  exact hkill z ⟨E, hs.1, Finset.disjoint_left.2 fun v hv => (hs.left hv).1, hcl, q,
    (hs.right hq).2, (hs.right hq).1⟩

/-- A side of `{a, b, c}` disjoint from `{x, y, z}` is impossible when `{x, y, z}` separates `b`
from `c` (via the closed set `D`). -/
theorem false_of_side_avoiding (h3 : Conn3 G) {a b c : V} {S2 D E E' : Finset V}
    (hE : IsSides G {a, b, c} E E') (hES2 : ∀ v ∈ E, v ∉ S2) (hDcl : Closed G S2 D)
    (hbD : b ∈ D) (hcD : c ∉ D) (hcS2 : c ∉ S2) : False := by
  obtain ⟨e, he, hbe⟩ := hE.exists_adj h3 (card_triple_le _ _ _) (by simp : b ∈ _)
  have heD : e ∈ D := hDcl.mem_of_adj hbD hbe (hES2 e he)
  set F := E.filter (· ∈ D) with hF
  have hFcl : Closed G {a, b, c} F := by
    intro v hv u hvu
    have hv := Finset.mem_filter.1 hv
    rcases hE.closedL v hv.1 u hvu with h | h
    · exact Or.inl (Finset.mem_filter.2 ⟨h, hDcl.mem_of_adj hv.2 hvu (hES2 u h)⟩)
    · exact Or.inr h
  obtain ⟨q, hq⟩ := hE.2.1
  obtain ⟨f, hf, hcf⟩ := h3.exists_adj_of_closed (card_triple_le a b c) ⟨e, Finset.mem_filter.2
    ⟨he, heD⟩⟩ (Finset.disjoint_left.2 fun v hv => (hE.left (Finset.mem_filter.1 hv).1).1)
    hFcl ⟨q, fun h => (hE.right hq).2 (Finset.mem_filter.1 h).1, (hE.right hq).1⟩
    (by simp : c ∈ _)
  exact hcD (hDcl.mem_of_adj (Finset.mem_filter.1 hf).2 hcf.symm hcS2)

/-- **Case 1** (`a ∉ {x, y}`): every neighbour of `c` is `x`, `y` or `z`. -/
theorem key_case_one (h3 : Conn3 G) {a b c x y z : V} (hs1 : IsSep G {a, b, c})
    (hab : G.Adj a b) (hbc : ¬ G.Adj b c) (hxy : G.Adj x y) (hs2 : IsSep G {x, y, z})
    (hkill : SepContractible (addEdge G b c) x y) (hax : a ≠ x) (hay : a ≠ y) :
    ∀ w, G.Adj c w → w = x ∨ w = y ∨ w = z := by
  obtain ⟨-, -, hbc'⟩ := h3.ne_of_sep hs1
  obtain ⟨D, hDcl, hDS, hbD, hcD, hcS2⟩ := exists_side_b hbc' hs2 hkill
  have hS2 : ∀ v, v ∈ ({x, y, z} : Finset V) ↔ v = x ∨ v = y ∨ v = z := fun v => by simp
  have hS1 : ∀ v, v ∈ ({a, b, c} : Finset V) ↔ v = a ∨ v = b ∨ v = c := fun v => by simp
  have hbS2 : b ∉ ({x, y, z} : Finset V) := hDS b hbD
  have hxS1 : x ∉ ({a, b, c} : Finset V) := by
    rw [hS1]
    rintro (h | h | h)
    · exact hax h.symm
    · exact hbS2 (h ▸ by simp)
    · exact hcS2 (h ▸ by simp)
  have hyS1 : y ∉ ({a, b, c} : Finset V) := by
    rw [hS1]
    rintro (h | h | h)
    · exact hay h.symm
    · exact hbS2 (h ▸ by simp)
    · exact hcS2 (h ▸ by simp)
  -- the side `E'` contains `x, y`; the side `E` avoids them
  obtain ⟨E, E', hE, hxE', hyE'⟩ : ∃ E E', IsSides G {a, b, c} E E' ∧ x ∈ E' ∧ y ∈ E' := by
    obtain ⟨E0, E0', hs⟩ := hs1.sides
    rcases hs.mem_or hxS1 with h | h
    · exact ⟨E0', E0, hs.symm, h, hs.memL_of_adj h hxy hyS1⟩
    · exact ⟨E0, E0', hs, h, hs.memR_of_adj h hxy hyS1⟩
  have hxE : x ∉ E := (hE.right hxE').2
  have hyE : y ∉ E := (hE.right hyE').2
  -- `z ∈ E`
  have hzE : z ∈ E := by
    by_contra hzE
    refine false_of_side_avoiding h3 hE (S2 := {x, y, z}) (fun v hv hvS => ?_) hDcl hbD hcD hcS2
    rcases (hS2 v).1 hvS with rfl | rfl | rfl
    · exact hxE hv
    · exact hyE hv
    · exact hzE hv
  have haS2 : a ∉ ({x, y, z} : Finset V) := by
    rw [hS2]
    rintro (h | h | h)
    · exact hax h
    · exact hay h
    · exact (hE.left hzE).1 (h ▸ by simp)
  have haD : a ∈ D := hDcl.mem_of_adj hbD hab.symm haS2
  intro w hcw
  by_contra hw
  have hwS2 : w ∉ ({x, y, z} : Finset V) := by rw [hS2]; exact hw
  have hwD : w ∉ D := fun h => hcD (hDcl.mem_of_adj h hcw.symm hcS2)
  have hwS1 : w ∉ ({a, b, c} : Finset V) := by
    rw [hS1]
    rintro (rfl | rfl | rfl)
    · exact hwD haD
    · exact hbc hcw.symm
    · exact G.loopless.irrefl _ hcw
  rcases hE.mem_or hwS1 with hwE | hwE'
  · -- `{z, c}` separates
    set F := (E.filter (· ∉ D)).erase z with hF
    have hmemF : ∀ v, v ∈ F ↔ v ≠ z ∧ v ∈ E ∧ v ∉ D := fun v => by
      rw [hF, Finset.mem_erase, Finset.mem_filter]
    refine h3.false_of_closed (T := {z, c}) (F := F) (card_pair_le _ _)
      ((hmemF w).2 ⟨fun h => hwS2 (h ▸ by simp), hwE, hwD⟩) ?_ ?_ (q := b) ?_ ?_
    · intro v hv hvT
      have hv := (hmemF v).1 hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl
      · exact hv.1 rfl
      · exact (hE.left hv.2.1).1 (by simp)
    · intro v hv u hvu
      have hv := (hmemF v).1 hv
      have huD : u ∉ D := by
        intro huD
        rcases hDcl u huD v hvu.symm with h | h
        · exact hv.2.2 h
        · rcases (hS2 v).1 h with rfl | rfl | rfl
          · exact hxE hv.2.1
          · exact hyE hv.2.1
          · exact hv.1 rfl
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hE.closedL v hv.2.1 u hvu with h | h
      · by_cases huz : u = z
        · exact Or.inr (Or.inl huz)
        · exact Or.inl ((hmemF u).2 ⟨huz, h, huD⟩)
      · rcases (hS1 u).1 h with rfl | rfl | rfl
        · exact absurd haD huD
        · exact absurd hbD huD
        · exact Or.inr (Or.inr rfl)
    · exact fun h => ((hmemF b).1 h).2.2 hbD
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hbS2 (h ▸ by simp), hbc'⟩
  · -- `{x, y, c}` separates `G + bc`
    set F := E'.filter (fun v => v ∉ D ∧ v ≠ x ∧ v ≠ y) with hF
    have hmemF : ∀ v, v ∈ F ↔ v ∈ E' ∧ v ∉ D ∧ v ≠ x ∧ v ≠ y := fun v => by
      rw [hF, Finset.mem_filter]
    have hcl : Closed G {x, y, c} F := by
      intro v hv u hvu
      have hv := (hmemF v).1 hv
      have huD : u ∉ D := by
        intro huD
        rcases hDcl u huD v hvu.symm with h | h
        · exact hv.2.1 h
        · rcases (hS2 v).1 h with rfl | rfl | rfl
          · exact hv.2.2.1 rfl
          · exact hv.2.2.2 rfl
          · exact (hE.left hzE).2 hv.1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hE.closedR v hv.1 u hvu with h | h
      · by_cases hux : u = x
        · exact Or.inr (Or.inl hux)
        · by_cases huy : u = y
          · exact Or.inr (Or.inr (Or.inl huy))
          · exact Or.inl ((hmemF u).2 ⟨h, huD, hux, huy⟩)
      · rcases (hS1 u).1 h with rfl | rfl | rfl
        · exact absurd haD huD
        · exact absurd hbD huD
        · exact Or.inr (Or.inr (Or.inr rfl))
    have hcl' := hcl.addEdge hbc' (fun h => absurd hbD ((hmemF b).1 h).2.1)
      (fun h => absurd (by simp : c ∈ ({a, b, c} : Finset V)) (hE.right ((hmemF c).1 h).1).1)
    refine hkill c ⟨F, ⟨w, (hmemF w).2 ⟨hwE', hwD, fun h => hw (Or.inl h),
      fun h => hw (Or.inr (Or.inl h))⟩⟩, Finset.disjoint_left.2 fun v hv hvT => ?_, hcl', b,
      fun h => ((hmemF b).1 h).2.1 hbD, ?_⟩
    · have hv := (hmemF v).1 hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl | rfl
      · exact hv.2.2.1 rfl
      · exact hv.2.2.2 rfl
      · exact (hE.right hv.1).1 (by simp)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hbS2 (h ▸ by simp), fun h => hbS2 (h ▸ by simp), hbc'⟩

/-- **Case 2** (`a = x`): every neighbour of `y` is `a`, `b` or `c`. -/
theorem key_case_two (h3 : Conn3 G) {a b c y z : V} (hs1 : IsSep G {a, b, c})
    (hbc : ¬ G.Adj b c) (hay : G.Adj a y) (hs2 : IsSep G {a, y, z})
    (hkill : SepContractible (addEdge G b c) a y) :
    ∀ w, G.Adj y w → w = a ∨ w = b ∨ w = c := by
  obtain ⟨hab', hac', hbc'⟩ := h3.ne_of_sep hs1
  obtain ⟨D, hDcl, hDS, hbD, hcD, hcS2⟩ := exists_side_b hbc' hs2 hkill
  have hS2 : ∀ v, v ∈ ({a, y, z} : Finset V) ↔ v = a ∨ v = y ∨ v = z := fun v => by simp
  have hS1 : ∀ v, v ∈ ({a, b, c} : Finset V) ↔ v = a ∨ v = b ∨ v = c := fun v => by simp
  have hbS2 : b ∉ ({a, y, z} : Finset V) := hDS b hbD
  have hyS1 : y ∉ ({a, b, c} : Finset V) := by
    rw [hS1]
    rintro (h | h | h)
    · exact hay.ne h.symm
    · exact hbS2 (h ▸ by simp)
    · exact hcS2 (h ▸ by simp)
  obtain ⟨E, E', hE, hyE'⟩ : ∃ E E', IsSides G {a, b, c} E E' ∧ y ∈ E' := by
    obtain ⟨E0, E0', hs⟩ := hs1.sides
    rcases hs.mem_or hyS1 with h | h
    · exact ⟨E0', E0, hs.symm, h⟩
    · exact ⟨E0, E0', hs, h⟩
  have haS1 : a ∈ ({a, b, c} : Finset V) := by simp
  have hbS1 : b ∈ ({a, b, c} : Finset V) := by simp
  have hcS1 : c ∈ ({a, b, c} : Finset V) := by simp
  have hyE : y ∉ E := (hE.right hyE').2
  have hzE : z ∈ E := by
    by_contra hzE
    refine false_of_side_avoiding h3 hE (S2 := {a, y, z}) (fun v hv hvS => ?_) hDcl hbD hcD hcS2
    rcases (hS2 v).1 hvS with rfl | rfl | rfl
    · exact (hE.left hv).1 haS1
    · exact hyE hv
    · exact hzE hv
  have hzE' : z ∉ E' := (hE.left hzE).2
  have notS2 : ∀ w, w ∈ E' → w ≠ y → w ∉ ({a, y, z} : Finset V) := by
    intro w hw hwy
    rw [hS2]
    rintro (rfl | rfl | rfl)
    · exact (hE.right hw).1 haS1
    · exact hwy rfl
    · exact hzE' hw
  -- the neighbours of `b` in `E'` are `y`
  have hbN : ∀ w, w ∈ E' → G.Adj b w → w = y := by
    intro w hw hbw
    by_contra hwy
    have hwD : w ∈ D := hDcl.mem_of_adj hbD hbw (notS2 w hw hwy)
    set F := (E'.filter (· ∈ D)).erase y with hF
    have hmemF : ∀ v, v ∈ F ↔ v ≠ y ∧ v ∈ E' ∧ v ∈ D := fun v => by
      rw [hF, Finset.mem_erase, Finset.mem_filter]
    have hcl : Closed G {a, y, b} F := by
      intro v hv u hvu
      have hv := (hmemF v).1 hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hE.closedR v hv.2.1 u hvu with h | h
      · rcases hDcl v hv.2.2 u hvu with h' | h'
        · by_cases huy : u = y
          · exact Or.inr (Or.inr (Or.inl huy))
          · exact Or.inl ((hmemF u).2 ⟨huy, h, h'⟩)
        · rcases (hS2 u).1 h' with rfl | rfl | rfl
          · exact absurd haS1 (hE.right h).1
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd h hzE'
      · rcases (hS1 u).1 h with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · rcases hDcl v hv.2.2 u hvu with h' | h'
          · exact absurd h' hcD
          · exact absurd h' hcS2
    have hcl' := hcl.addEdge hbc' (fun h => absurd hbS1 (hE.right ((hmemF b).1 h).2.1).1)
      (fun h => absurd ((hmemF c).1 h).2.2 hcD)
    refine hkill b ⟨F, ⟨w, (hmemF w).2 ⟨hwy, hw, hwD⟩⟩, Finset.disjoint_left.2 fun v hv hvT => ?_,
      hcl', c, fun h => hcD ((hmemF c).1 h).2.2, ?_⟩
    · have hv := (hmemF v).1 hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl | rfl
      · exact (hE.right hv.2.1).1 haS1
      · exact hv.1 rfl
      · exact (hE.right hv.2.1).1 hbS1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hac'.symm, fun h => hcS2 (h ▸ by simp), hbc'.symm⟩
  -- the neighbours of `c` in `E'` are `y`
  have hcN : ∀ w, w ∈ E' → G.Adj c w → w = y := by
    intro w hw hcw
    by_contra hwy
    have hwD : w ∉ D := fun h => hcD (hDcl.mem_of_adj h hcw.symm hcS2)
    set F := (E'.filter (· ∉ D)).erase y with hF
    have hmemF : ∀ v, v ∈ F ↔ v ≠ y ∧ v ∈ E' ∧ v ∉ D := fun v => by
      rw [hF, Finset.mem_erase, Finset.mem_filter]
    have hcl : Closed G {a, y, c} F := by
      intro v hv u hvu
      have hv := (hmemF v).1 hv
      have huD : u ∉ D := by
        intro huD
        rcases hDcl u huD v hvu.symm with h | h
        · exact hv.2.2 h
        · exact notS2 v hv.2.1 hv.1 h
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hE.closedR v hv.2.1 u hvu with h | h
      · by_cases huy : u = y
        · exact Or.inr (Or.inr (Or.inl huy))
        · exact Or.inl ((hmemF u).2 ⟨huy, h, huD⟩)
      · rcases (hS1 u).1 h with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hbD huD
        · exact Or.inr (Or.inr (Or.inr rfl))
    have hcl' := hcl.addEdge hbc' (fun h => absurd hbD ((hmemF b).1 h).2.2)
      (fun h => absurd hcS1 (hE.right ((hmemF c).1 h).2.1).1)
    refine hkill c ⟨F, ⟨w, (hmemF w).2 ⟨hwy, hw, hwD⟩⟩, Finset.disjoint_left.2 fun v hv hvT => ?_,
      hcl', b, fun h => ((hmemF b).1 h).2.2 hbD, ?_⟩
    · have hv := (hmemF v).1 hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl | rfl
      · exact (hE.right hv.2.1).1 haS1
      · exact hv.1 rfl
      · exact (hE.right hv.2.1).1 hcS1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab'.symm, fun h => hbS2 (h ▸ by simp), hbc'⟩
  -- `E' = {y}`
  have hE'y : ∀ v, v ∈ E' → v = y := by
    intro v0 hv0
    by_contra hv0y
    refine h3.false_of_closed (T := {a, y}) (F := E'.erase y) (card_pair_le _ _)
      (Finset.mem_erase.2 ⟨hv0y, hv0⟩) ?_ ?_ (q := b) ?_ ?_
    · intro v hv hvT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with rfl | rfl
      · exact (hE.right (Finset.mem_of_mem_erase hv)).1 haS1
      · exact (Finset.mem_erase.1 hv).1 rfl
    · intro v hv u hvu
      have hv := Finset.mem_erase.1 hv
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      rcases hE.closedR v hv.2 u hvu with h | h
      · by_cases huy : u = y
        · exact Or.inr (Or.inr huy)
        · exact Or.inl ⟨huy, h⟩
      · rcases (hS1 u).1 h with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd (hbN v hv.2 hvu.symm) hv.1
        · exact absurd (hcN v hv.2 hvu.symm) hv.1
    · exact fun h => (hE.right (Finset.mem_of_mem_erase h)).1 hbS1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab'.symm, fun h => hbS2 (h ▸ by simp)⟩
  intro w hyw
  rcases hE.closedR y hyE' w hyw with h | h
  · exact absurd (hE'y w h) (G.ne_of_adj hyw).symm
  · exact (hS1 w).1 h

end DvorakSkrekovski
