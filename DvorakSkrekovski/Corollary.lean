/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.Main

/-!
# Ingredients of Corollary 1: the contraction is a planar minor, and the degree of the new vertex

The contraction `G / uv` is a minor of `G`, hence planar (`isPlanar_contractEdge`); the
contracted vertex has degree at most `deg u + deg v - 2` (`card_neighborSet_contractEdge_le`),
so a vertex obtained from an edge of weight at most `13` has degree at most `11`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

open LeanPool.K5MinorFreeChoosability

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem isPlanar_contractEdge (hG : IsPlanar G) {u v : V} (huv : G.Adj u v) :
    IsPlanar (contractEdge G u v) := by
  classical
  set br : {w : V // w ≠ v} → Finset V := fun a => if a.1 = u then {u, v} else {a.1} with hbr
  have hmem : ∀ a : {w : V // w ≠ v}, a.1 ∈ br a := by
    intro a
    simp only [hbr]
    split_ifs with h
    · rw [h]; simp
    · simp
  have hmemv : ∀ a : {w : V // w ≠ v}, a.1 = u → v ∈ br a := by
    intro a h
    simp [hbr, h]
  refine IsPlanar.of_isMinor hG ⟨{
    branch := br
    branch_nonempty := fun a => ⟨a.1, hmem a⟩
    branch_connected := fun a => by
      rw [← connSet_iff_induce_connected]
      simp only [hbr]
      split_ifs with h
      · simpa using (connSet_singleton G v).insert_adj (Set.mem_singleton v) huv
      · simpa using connSet_singleton G a.1
    branch_disjoint := fun a b hab => by
      rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [hbr] at hxa hxb
      split_ifs at hxa hxb with ha hb hb
      · exact hab (Subtype.ext (ha.trans hb.symm))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb
        rcases hxa with rfl | rfl
        · exact hb hxb.symm
        · exact b.2 hxb.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb
        rcases hxb with rfl | rfl
        · exact ha hxa.symm
        · exact a.2 hxa.symm
      · simp only [Finset.mem_singleton] at hxa hxb
        exact hab (Subtype.ext (hxa.symm.trans hxb))
    branch_adjacent := fun a b hab => by
      rcases contractEdge_adj.1 hab with ⟨-, (h | ⟨h1, h⟩) | (h | ⟨h1, h⟩)⟩
      · exact ⟨a.1, hmem a, b.1, hmem b, h⟩
      · exact ⟨v, hmemv a h1, b.1, hmem b, h⟩
      · exact ⟨a.1, hmem a, b.1, hmem b, h.symm⟩
      · exact ⟨a.1, hmem a, v, hmemv b h1, h.symm⟩
  }⟩

theorem card_neighborSet_contractEdge_le [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    Nat.card ((contractEdge G u v).neighborSet ⟨u, huv.ne⟩) ≤ G.degree u + G.degree v - 2 := by
  classical
  set T := ((G.neighborFinset u ∪ G.neighborFinset v).erase u).erase v with hT
  have hle : Nat.card ((contractEdge G u v).neighborSet ⟨u, huv.ne⟩) ≤ T.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe T]
    refine Fintype.card_le_of_injective (fun b => ⟨b.1.1, ?_⟩) ?_
    · have hb := b.2
      rw [SimpleGraph.mem_neighborSet, contractEdge_adj] at hb
      obtain ⟨hne, (h | ⟨-, h⟩) | (h | ⟨h1, h⟩)⟩ := hb
      · refine Finset.mem_erase.2 ⟨b.1.2, Finset.mem_erase.2 ⟨fun e => hne (Subtype.ext e.symm),
          Finset.mem_union_left _ ((G.mem_neighborFinset _ _).2 h)⟩⟩
      · refine Finset.mem_erase.2 ⟨b.1.2, Finset.mem_erase.2 ⟨fun e => hne (Subtype.ext e.symm),
          Finset.mem_union_right _ ((G.mem_neighborFinset _ _).2 h)⟩⟩
      · refine Finset.mem_erase.2 ⟨b.1.2, Finset.mem_erase.2 ⟨fun e => hne (Subtype.ext e.symm),
          Finset.mem_union_left _ ((G.mem_neighborFinset _ _).2 h.symm)⟩⟩
      · exact absurd (Subtype.ext h1) (fun e => hne e.symm)
    · intro b b' h
      exact Subtype.ext (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
  have hcard : T.card + 2 = (G.neighborFinset u ∪ G.neighborFinset v).card := by
    have hu : u ∈ G.neighborFinset u ∪ G.neighborFinset v :=
      Finset.mem_union_right _ ((G.mem_neighborFinset _ _).2 huv.symm)
    have hv : v ∈ (G.neighborFinset u ∪ G.neighborFinset v).erase u :=
      Finset.mem_erase.2 ⟨huv.ne.symm, Finset.mem_union_left _ ((G.mem_neighborFinset _ _).2 huv)⟩
    have e1 := Finset.card_erase_of_mem hu
    have e2 := Finset.card_erase_of_mem hv
    have p1 := Finset.card_pos.2 ⟨v, hv⟩
    have hT' : T.card = (((G.neighborFinset u ∪ G.neighborFinset v).erase u).erase v).card := by
      rw [hT]
    omega
  have hunion := Finset.card_union_le (G.neighborFinset u) (G.neighborFinset v)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hunion
  omega

end DvorakSkrekovski
