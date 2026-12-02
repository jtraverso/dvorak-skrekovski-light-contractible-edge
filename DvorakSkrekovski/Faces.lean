/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.Cuts
public import Kotzig.Discharging
public import LeanPool.K5MinorFreeChoosability.Wagner.EdgeAdd

/-!
# Two vertices of a three-cut share a face

In a plane map of a `3`-connected graph, if `{a, b, c}` separates the graph and `b`, `c` are not
adjacent, then some face passes through both `b` and `c` (`exists_common_face`); hence the edge
`bc` can be added inside that face and `G + bc` stays planar (`isPlanar_addEdge`).

The proof uses the combinatorial Jordan-curve facts of the registered entry *Kuratowski's
theorem*: faces of a plane map without separations of order at most two are simple
(`PlaneMap.eq_of_sameCycle_face_of_fst`), and two different faces through a vertex `z` meeting
again at `u` are the two faces along the edge `zu` (`PlaneMap.two_faces_share`). Around `b` the
rotation passes from neighbours on one side of the cut to neighbours on the other side; the face
at such a corner walks from one side to the other and therefore meets `a` or `c`; and two faces
through `b` and `a` would have to be the faces along an edge `ba` with consecutive darts.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem Conn3.connected (h3 : Conn3 G) : G.Connected := by
  classical
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by have := h3.1; omega)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨v0, fun v => ?_⟩
  by_contra h
  refine h3.2 ∅ (by simp) ⟨Finset.univ.filter (fun w => G.Reachable v0 w), ⟨v0, by simp⟩,
    by simp, ?_, v, by simp [h], by simp⟩
  intro a ha w hw
  left
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact ha.trans hw.reachable

/-- Along a cycle of a permutation, a predicate that holds somewhere and fails somewhere fails
right after a point where it holds. -/
theorem exists_transition {α : Type*} [Finite α] (π : Perm α) (P : α → Prop) {x y : α}
    (h : SameCycle π x y) (hx : P x) (hy : ¬ P y) : ∃ d, SameCycle π x d ∧ P d ∧ ¬ P (π d) := by
  by_contra hno
  push Not at hno
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  have key : ∀ k : ℕ, P ((π ^ k) x) := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hno _ ⟨k, by simp⟩ ih
  exact hy (key n)

section PM

variable (M : PlaneMap G)

theorem pm_fst_facePerm (d : G.Dart) : (M.facePerm d).fst = d.snd := by
  rw [M.facePerm_apply, M.isRotationSystem.fst_apply]
  rfl

theorem pm_facePerm_symm_eq (d : G.Dart) : M.facePerm d.symm = M.rot d := by
  rw [M.facePerm_apply, SimpleGraph.Dart.symm_symm]

/-- Faces of a plane map of a `3`-connected graph are simple. -/
theorem pm_simple (h3 : Conn3 G) {g g' : G.Dart} (hs : SameCycle M.facePerm g g')
    (hf : g.fst = g'.fst) : g = g' :=
  M.eq_of_sameCycle_face_of_fst (fun u _ _ => Finset.mem_univ u) (noSmallSep_univ h3)
    (numComponents_le_one_of_connected M.isRotationSystem h3.connected) hs hf

theorem pm_two_faces (h3 : Conn3 G) {g₁ g₂ g₁' g₂' : G.Dart}
    (hz : g₁.fst = g₂.fst) (hu : g₁'.fst = g₂'.fst) (hzu : g₁.fst ≠ g₁'.fst)
    (h₁ : SameCycle M.facePerm g₁ g₁') (h₂ : SameCycle M.facePerm g₂ g₂')
    (hdiff : ¬ SameCycle M.facePerm g₁ g₂) :
    (g₁.snd = g₁'.fst ∧ M.rot g₁ = g₂) ∨ (g₂.snd = g₁'.fst ∧ M.rot g₂ = g₁) :=
  M.two_faces_share (fun u _ _ => Finset.mem_univ u) (noSmallSep_univ h3)
    (numComponents_le_one_of_connected M.isRotationSystem h3.connected) hz hu hzu h₁ h₂ hdiff

/-- **Crossing a cut along a face.** Let the dart `q` leave a vertex `b ∈ S` towards a closed set
`Y` avoiding `S`, and let the dart before `q` on its face (`d.symm`, where `q = rot d`) start in a
set `X` disjoint from `Y`. Then the face of `q` passes through a vertex of `S` other than `b`. -/
theorem pm_face_crosses (h3 : Conn3 G) {S X Y : Finset V} (hYcl : Closed G S Y)
    (hYS : ∀ v ∈ Y, v ∉ S) (hXY : ∀ v ∈ X, v ∉ Y) {d : G.Dart} (hb : d.fst ∈ S)
    (hdX : d.snd ∈ X) (hqY : (M.rot d).snd ∈ Y) :
    ∃ g, SameCycle M.facePerm (M.rot d) g ∧ g.fst ∈ S ∧ g.fst ≠ d.fst := by
  classical
  set q := M.rot d with hqdef
  have hqb : q.fst = d.fst := M.isRotationSystem.fst_apply d
  set g : ℕ → G.Dart := fun k => (M.facePerm ^ k) q with hg
  have hgsucc : ∀ k, (g (k + 1)).fst = (g k).snd := fun k => by
    simp only [hg, pow_succ', Perm.mul_apply, pm_fst_facePerm]
  have hg0 : g 0 = q := by simp [hg]
  have hg1 : (g 1).fst = q.snd := by rw [hgsucc 0, hg0]
  have hex : ∃ k, 1 ≤ k ∧ (g k).fst ∈ S := by
    refine ⟨orderOf M.facePerm, orderOf_pos _, ?_⟩
    simp only [hg, pow_orderOf_eq_one, Perm.one_apply]
    rw [hqb]
    exact hb
  set i := Nat.find hex with hi
  obtain ⟨hi1, hiS⟩ := Nat.find_spec hex
  have hmin : ∀ j, 1 ≤ j → j < i → (g j).fst ∉ S := fun j hj hji hjS =>
    Nat.find_min hex hji ⟨hj, hjS⟩
  have hY : ∀ j, 1 ≤ j → j < i → (g j).fst ∈ Y := by
    intro j hj hji
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [hg1]
        exact hqY
      · rw [hgsucc]
        exact hYcl.mem_of_adj (ih hjpos (by omega)) (g j).adj (by
          rw [← hgsucc]; exact hmin (j + 1) (by omega) hji)
  have hsame : ∀ k, SameCycle M.facePerm q (g k) := fun k => ⟨k, by simp [hg]⟩
  refine ⟨g i, hsame i, hiS, fun hib => ?_⟩
  -- the face returns to `b` only at `q`
  have hgi : g i = q := (pm_simple M h3 (hsame i) (hqb.trans hib.symm)).symm
  have hi2 : 2 ≤ i := by
    by_contra hlt
    have hi1' : i = 1 := by omega
    have : (g 1).fst ∈ Y := by
      rw [hg1]
      exact hqY
    rw [← hi1'] at this
    exact hYS _ this hiS
  have hprev : M.facePerm (g (i - 1)) = q := by
    rw [← hgi]
    simp only [hg, ← Perm.mul_apply, ← pow_succ']
    congr 2
    omega
  have hgd : g (i - 1) = d.symm := by
    apply M.facePerm.injective
    rw [hprev, pm_facePerm_symm_eq]
  have := hY (i - 1) (by omega) (by omega)
  rw [hgd] at this
  exact hXY _ hdX this

end PM

/-- **Two vertices of a three-cut share a face.** -/
theorem exists_common_face (h3 : Conn3 G) (M : PlaneMap G) {a b c : V} {E E' : Finset V}
    (hs : IsSides G {a, b, c} E E') (hbc : ¬ G.Adj b c) :
    ∃ p q : G.Dart, p.fst = b ∧ q.fst = c ∧ SameCycle M.facePerm p q := by
  classical
  have hbS : b ∈ ({a, b, c} : Finset V) := by simp
  have hS : ∀ v, v ∈ ({a, b, c} : Finset V) ↔ v = a ∨ v = b ∨ v = c := fun v => by simp
  obtain ⟨e, he, hbe⟩ := hs.exists_adj h3 (card_triple_le _ _ _) hbS
  obtain ⟨e', he', hbe'⟩ := hs.symm.exists_adj h3 (card_triple_le _ _ _) hbS
  set gE : G.Dart := ⟨(b, e), hbe⟩
  set gE' : G.Dart := ⟨(b, e'), hbe'⟩
  have hrot : ∀ {d d' : G.Dart}, SameCycle M.rot d d' ↔ d.fst = d'.fst :=
    Kotzig.sameCycle_rot_iff M
  -- the neighbours of `b` lie in `E`, in `E'`, or are `a`
  have hnb : ∀ d : G.Dart, d.fst = b → d.snd ∈ E ∨ d.snd ∈ E' ∨ d.snd = a := by
    intro d hd
    by_cases hdS : d.snd ∈ ({a, b, c} : Finset V)
    · rcases (hS _).1 hdS with h | h | h
      · exact Or.inr (Or.inr h)
      · exact absurd (hd.trans h.symm) d.adj.ne
      · exact absurd (hd ▸ h ▸ d.adj) hbc
    · rcases hs.mem_or hdS with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  obtain ⟨d1, hd1c, hd1, hd1'⟩ := exists_transition M.rot (fun d => d.snd ∈ E')
    (hrot.2 rfl : SameCycle M.rot gE' gE) he' (hs.left he).2
  obtain ⟨d2, hd2c, hd2, hd2'⟩ := exists_transition M.rot (fun d => d.snd ∈ E)
    (hrot.2 rfl : SameCycle M.rot gE gE') he (hs.right he').2
  have hd1b : d1.fst = b := (hrot.1 hd1c).symm
  have hd2b : d2.fst = b := (hrot.1 hd2c).symm
  set q1 := M.rot d1 with hq1
  set q2 := M.rot d2 with hq2
  have hq1b : q1.fst = b := (M.isRotationSystem.fst_apply d1).trans hd1b
  have hq2b : q2.fst = b := (M.isRotationSystem.fst_apply d2).trans hd2b
  have hq1 : q1.snd ∈ E ∨ q1.snd = a := by
    rcases hnb q1 hq1b with h | h | h
    · exact Or.inl h
    · exact absurd h hd1'
    · exact Or.inr h
  have hq2 : q2.snd ∈ E' ∨ q2.snd = a := by
    rcases hnb q2 hq2b with h | h | h
    · exact absurd h hd2'
    · exact Or.inl h
    · exact Or.inr h
  have haE : a ∉ E := fun h => (hs.left h).1 (by simp)
  have haE' : a ∉ E' := fun h => (hs.right h).1 (by simp)
  have hab : b ≠ a := by
    intro h
    obtain ⟨hne, -, -⟩ := h3.ne_of_sep hs.isSep
    exact hne h.symm
  -- from a pure corner we get a face through `b` meeting `c`, or meeting `a`
  have pure : ∀ (d : G.Dart) (X Y : Finset V), d.fst = b → Closed G {a, b, c} Y →
      (∀ v ∈ Y, v ∉ ({a, b, c} : Finset V)) → (∀ v ∈ X, v ∉ Y) → d.snd ∈ X →
      (M.rot d).snd ∈ Y → (∃ p q : G.Dart, p.fst = b ∧ q.fst = c ∧ SameCycle M.facePerm p q) ∨
        ∃ g, SameCycle M.facePerm (M.rot d) g ∧ g.fst = a := by
    intro d X Y hdb hYcl hYS hXY hdX hqY
    obtain ⟨g, hgc, hgS, hgb⟩ := pm_face_crosses M h3 hYcl hYS hXY (hdb ▸ hbS) hdX hqY
    rw [hdb] at hgb
    rcases (hS _).1 hgS with h | h | h
    · exact Or.inr ⟨g, hgc, h⟩
    · exact absurd h hgb
    · exact Or.inl ⟨M.rot d, g, (M.isRotationSystem.fst_apply d).trans hdb, h, hgc⟩
  have hEcl := hs.closedL
  have hE'cl := hs.closedR
  have hES : ∀ v ∈ E, v ∉ ({a, b, c} : Finset V) := fun v hv => (hs.left hv).1
  have hE'S : ∀ v ∈ E', v ∉ ({a, b, c} : Finset V) := fun v hv => (hs.right hv).1
  have hEE' : ∀ v ∈ E, v ∉ E' := fun v hv => (hs.left hv).2
  have hE'E : ∀ v ∈ E', v ∉ E := fun v hv => (hs.right hv).2
  -- the face after the dart `b → a` contains a dart leaving `a`
  have hface_a : ∀ q : G.Dart, q.snd = a → ∃ g, SameCycle M.facePerm q g ∧ g.fst = a :=
    fun q hq => ⟨M.facePerm q, ⟨1, by simp⟩, (pm_fst_facePerm M q).trans hq⟩
  have hq12 : ¬ SameCycle M.facePerm q1 q2 → True := fun _ => trivial
  clear hq12
  rcases hq1 with hq1E | hq1a
  · rcases pure d1 E' E hd1b hEcl hES hE'E hd1 hq1E with hdone | ⟨g1, hg1c, hg1a⟩
    · exact hdone
    have hdiff : ¬ SameCycle M.facePerm q1 q2 := by
      intro h
      have := pm_simple M h3 h (hq1b.trans hq2b.symm)
      rcases hq2 with h2 | h2
      · exact hEE' _ hq1E (this ▸ h2)
      · exact haE (by rw [← h2, ← this]; exact hq1E)
    rcases hq2 with hq2E' | hq2a
    · rcases pure d2 E E' hd2b hE'cl hE'S hEE' hd2 hq2E' with hdone | ⟨g2, hg2c, hg2a⟩
      · exact hdone
      exfalso
      rcases pm_two_faces M h3 (hq1b.trans hq2b.symm) (hg1a.trans hg2a.symm)
        (by rw [hq1b, hg1a]; exact hab) hg1c hg2c hdiff with ⟨h, -⟩ | ⟨h, -⟩
      · exact haE (h.trans hg1a ▸ hq1E)
      · exact haE' (h.trans hg1a ▸ hq2E')
    · exfalso
      obtain ⟨g2, hg2c, hg2a⟩ := hface_a q2 hq2a
      rcases pm_two_faces M h3 (hq1b.trans hq2b.symm) (hg1a.trans hg2a.symm)
        (by rw [hq1b, hg1a]; exact hab) hg1c hg2c hdiff with ⟨h, -⟩ | ⟨-, h⟩
      · exact haE (h.trans hg1a ▸ hq1E)
      · have : q2 = d1 := M.rot.injective h
        rw [this] at hq2a
        exact haE' (hq2a ▸ hd1)
  · -- `q1` is the dart `b → a`; then `q2` is a pure corner
    rcases hq2 with hq2E' | hq2a
    · rcases pure d2 E E' hd2b hE'cl hE'S hEE' hd2 hq2E' with hdone | ⟨g2, hg2c, hg2a⟩
      · exact hdone
      exfalso
      have hdiff : ¬ SameCycle M.facePerm q2 q1 := by
        intro h
        have := pm_simple M h3 h (hq2b.trans hq1b.symm)
        exact haE' (by rw [← hq1a, ← this]; exact hq2E')
      obtain ⟨g1, hg1c, hg1a⟩ := hface_a q1 hq1a
      rcases pm_two_faces M h3 (hq2b.trans hq1b.symm) (hg2a.trans hg1a.symm)
        (by rw [hq2b, hg2a]; exact hab) hg2c hg1c hdiff with ⟨h, -⟩ | ⟨-, h⟩
      · exact haE' (h.trans hg2a ▸ hq2E')
      · have : q1 = d2 := M.rot.injective h
        rw [this] at hq1a
        exact haE (hq1a ▸ hd2)
    · exfalso
      have hq : q1 = q2 := by
        rw [SimpleGraph.Dart.ext_iff]
        exact Prod.ext (hq1b.trans hq2b.symm) (hq1a.trans hq2a.symm)
      have : d1 = d2 := M.rot.injective hq
      exact hEE' _ (this ▸ hd2) hd1

/-- Adding the edge between two non-adjacent vertices of a three-cut keeps a `3`-connected graph
planar. -/
theorem isPlanar_addEdge (h3 : Conn3 G) (hG : IsPlanar G) {a b c : V}
    (hs1 : IsSep G {a, b, c}) (hbc : ¬ G.Adj b c) : IsPlanar (addEdge G b c) := by
  obtain ⟨M⟩ := hG
  obtain ⟨E, E', hs⟩ := hs1.sides
  obtain ⟨-, -, hne⟩ := h3.ne_of_sep hs1
  obtain ⟨p, q, hp, hq, hf⟩ := exists_common_face h3 M hs hbc
  obtain ⟨P, -⟩ := exists_planeMap_addEdge M (fun x y => addEdge_adj hne) hbc p q hp hq hf
  exact ⟨P⟩

end DvorakSkrekovski
