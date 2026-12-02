/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.Endgame

/-!
# The end of the proof of Theorem 3: capping a side, and the final contradiction
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

open LeanPool.K5MinorFreeChoosability

variable {V : Type*} [Fintype V] [DecidableEq V]

section Cap

variable {G : SimpleGraph V} {x₁ x₂ x₃ : V} {K : Finset V}

/-- Capping the triangle of the graph induced on a side gives a minor of `G`. -/
theorem isPlanar_cap_onSide (hG : IsPlanar G) (h3 : Conn3 G)
    (hKC : Disjoint K {x₁, x₂, x₃}) (hKcl : Closed G {x₁, x₂, x₃} K) {k : V} (hk : k ∈ K)
    {q : V} (hqK : q ∉ K) (hqC : q ∉ ({x₁, x₂, x₃} : Finset V))
    (h1 : x₁ ∈ K ∪ {x₁, x₂, x₃}) (h2 : x₂ ∈ K ∪ {x₁, x₂, x₃}) (h3' : x₃ ∈ K ∪ {x₁, x₂, x₃}) :
    IsPlanar (capGraph (onSet G (K ∪ {x₁, x₂, x₃})) ⟨x₁, h1⟩ ⟨x₂, h2⟩ ⟨x₃, h3'⟩) := by
  classical
  set C : Finset V := {x₁, x₂, x₃} with hC
  set F := K ∪ C with hF
  set K' := Finset.univ \ (K ∪ C) with hK'
  have hK'cl : Closed G C K' := hKcl.compl
  have hqK' : q ∈ K' := by simp [hK', hqK, hqC]
  set R := Finset.univ.filter (fun x => x ∈ K' ∧ RIn G (↑K' : Set V) q x) with hR
  have hRm : ∀ x, x ∈ R ↔ x ∈ K' ∧ RIn G (↑K' : Set V) q x := fun x => by simp [hR]
  have hRK' : ∀ x ∈ R, x ∈ K' := fun x hx => ((hRm x).1 hx).1
  have hRconn : ConnSet G (↑R : Set V) := by
    have := connSet_reach G (↑K' : Set V) (a := q) (by simpa using hqK')
    convert this using 1
    ext x
    simp [hRm]
  have hRcl : Closed G C R := by
    intro r hr w hrw
    rcases hK'cl r (hRK' r hr) w hrw with h | h
    · exact Or.inl ((hRm w).2 ⟨h, ((hRm r).1 hr).2.tail hrw (by simpa using hRK' r hr)
        (by simpa using h)⟩)
    · exact Or.inr h
  have hqR : q ∈ R := (hRm q).2 ⟨hqK', RIn.refl _⟩
  have hadjR : ∀ c ∈ C, ∃ r ∈ R, G.Adj c r := by
    intro c hc
    refine h3.exists_adj_of_closed Finset.card_le_three ⟨q, hqR⟩ ?_ hRcl ⟨k, ?_, ?_⟩ hc
    · rw [Finset.disjoint_left]
      intro x hx hxC
      have := hRK' x hx
      simp only [hK', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at this
      exact this.2 hxC
    · intro h
      have := hRK' k h
      simp [hK', hk] at this
    · exact Finset.disjoint_left.1 hKC hk
  have hRF : ∀ x ∈ R, x ∉ F := by
    intro x hx hxF
    have := hRK' x hx
    simp only [hK', Finset.mem_sdiff, Finset.mem_univ, true_and] at this
    exact this hxF
  refine IsPlanar.of_isMinor hG ⟨{
    branch := fun o => o.elim R (fun a => {a.1})
    branch_nonempty := fun o => by
      rcases o with _ | a
      · exact ⟨q, hqR⟩
      · exact Finset.singleton_nonempty _
    branch_connected := fun o => by
      rw [← connSet_iff_induce_connected]
      rcases o with _ | a
      · exact hRconn
      · simpa using connSet_singleton G a.1
    branch_disjoint := fun o o' hoo' => by
      rcases o with _ | a <;> rcases o' with _ | b
      · exact absurd rfl hoo'
      · simp only [Option.elim, Finset.disjoint_singleton_right]
        exact fun h => hRF b.1 h b.2
      · simp only [Option.elim, Finset.disjoint_singleton_left]
        exact fun h => hRF a.1 h a.2
      · simp only [Option.elim, Finset.disjoint_singleton]
        exact fun h => hoo' (congrArg some (Subtype.ext h))
    branch_adjacent := fun o o' hoo' => by
      rcases o with _ | a <;> rcases o' with _ | b
      · exact absurd hoo' capGraph_not_adj_none_none
      · have hb := capGraph_adj_none_some.1 hoo'
        have hbC : b.1 ∈ C := by
          rcases hb with h | h | h <;> rw [h] <;> simp [hC]
        obtain ⟨r, hr, hbr⟩ := hadjR b.1 hbC
        exact ⟨r, hr, b.1, Finset.mem_singleton_self _, hbr.symm⟩
      · have ha := capGraph_adj_some_none.1 hoo'
        have haC : a.1 ∈ C := by
          rcases ha with h | h | h <;> rw [h] <;> simp [hC]
        obtain ⟨r, hr, har⟩ := hadjR a.1 haC
        exact ⟨a.1, Finset.mem_singleton_self _, r, hr, har⟩
      · have h' := capGraph_adj_some.1 hoo'
        exact ⟨a.1, Finset.mem_singleton_self _, b.1, Finset.mem_singleton_self _, h'⟩
  }⟩

end Cap

end DvorakSkrekovski
