/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DvorakSkrekovski.Faces
public import Kotzig.Main

/-!
# Discharging relative to a capped triangle

Let `M` be a plane map of a graph `H` with four special vertices `k, x₁, x₂, x₃`: the vertex `k`
is adjacent exactly to `x₁, x₂, x₃`, and every corner at each `xᵢ` is spanned by an edge (any two
neighbours of `xᵢ` consecutive in the rotation are adjacent). If the other (*interior*) vertices
have degree at least `δ`, no edge between interior vertices has weight below `W`, and
`deg x₁ + deg x₂ + deg x₃ ≥ 14`, then for `(δ, W) = (3, 14)` and `(4, 12)` Euler's formula is
violated (`false_of_capped`).

The charges are those of Kotzig's theorem (registered entry *Kotzig's theorem on light edges*):
every dart `d` carries `(1 - 6 / deg (tail d)) + (2 - 6 / |face d|)`, of total `-12 K`. Only
interior vertices of degree at most five take charge `(6 - d) / d` through their darts, and faces
pay `1` to corners at a vertex that is not small-interior between two small-interior
neighbours. Interior vertices and faces end nonnegative exactly as in Kotzig's theorem (the same
arithmetic lemmas `Kotzig.arith_three`, `Kotzig.arith_four` are used). The vertex `k` keeps
`-3`; a vertex `xᵢ` of degree `h` has at most `(h - 2) / 2` small interior neighbours, since they
are pairwise non-consecutive and the two darts `xᵢ → k`, `rot (xᵢ → k)` point to special
vertices, so it keeps at least `h / 2 - 5`. The special vertices thus keep more than `-12`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace DvorakSkrekovski

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

theorem perm_inv_apply_self' {α : Type*} (π : Perm α) (x : α) : π⁻¹ (π x) = x := by simp

/-- An interior vertex (outside `X`) of degree at most five. -/
def SmallI (H : SimpleGraph W) [DecidableRel H.Adj] (X : Finset W) (v : W) : Prop :=
  v ∉ X ∧ H.degree v ≤ 5

instance (X : Finset W) (v : W) : Decidable (SmallI H X v) := by
  unfold SmallI
  infer_instance

/-- The charge a small interior vertex takes through each of its darts. -/
noncomputable def takeI (H : SimpleGraph W) [DecidableRel H.Adj] (X : Finset W) (v : W) : ℚ :=
  if SmallI H X v then (6 - (H.degree v : ℚ)) / H.degree v else 0

variable (M : PlaneMap H) (X : Finset W)

/-- A dart whose tail is small interior, whose head is not, and whose successor on the face ends
at a small interior vertex. -/
def SpecI (x : H.Dart) : Prop :=
  SmallI H X x.fst ∧ ¬ SmallI H X x.snd ∧ SmallI H X (M.facePerm x).snd

instance (x : H.Dart) : Decidable (SpecI M X x) := by
  unfold SpecI
  infer_instance

/-- The charge a face gives through a dart. -/
noncomputable def specVal (x : H.Dart) : ℚ := if SpecI M X x then 1 else 0

/-- The vertex part of the charge after discharging. -/
noncomputable def vPart (d : H.Dart) : ℚ :=
  (1 - 6 / (H.degree d.fst : ℚ)) + takeI H X d.fst - takeI H X d.snd + specVal M X d.symm

theorem sum_splitI :
    ∑ d : H.Dart, ((1 - 6 / (H.degree d.fst : ℚ)) + (2 - 6 / (fLen M d : ℚ))) =
      ∑ d : H.Dart, vPart M X d + ∑ d : H.Dart, ((2 - 6 / (fLen M d : ℚ)) - specVal M X d) := by
  have h1 : ∑ d : H.Dart, takeI H X d.snd = ∑ d : H.Dart, takeI H X d.fst :=
    Equiv.sum_comp (dartSymm H) (fun d => takeI H X d.fst)
  have h2 : ∑ d : H.Dart, specVal M X d.symm = ∑ d : H.Dart, specVal M X d :=
    Equiv.sum_comp (dartSymm H) (specVal M X)
  simp only [vPart, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2]
  ring

theorem not_specI_facePerm {x : H.Dart} (h : SpecI M X x) : ¬ SpecI M X (M.facePerm x) := by
  intro h'
  have h1 := h'.1
  rw [fst_facePerm] at h1
  exact h.2.1 h1

theorem four_le_fLenI (hδ : ∀ v, 2 ≤ H.degree v)
    (hlight : ∀ u v, H.Adj u v → u ∉ X → v ∉ X → 11 ≤ H.degree u + H.degree v)
    {y : H.Dart} (h : SpecI M X y) : 4 ≤ fLen M y := by
  by_contra hlt
  obtain ⟨m, hm0, hm4, hm⟩ := exists_pow_eq_self M.facePerm y (n := 4)
    (by unfold fLen at hlt; omega)
  interval_cases m
  · exact facePerm_ne_self M y (by simpa using hm)
  · exact facePerm_facePerm_ne M hδ y (by simpa [pow_two] using hm)
  · have e : M.facePerm (M.facePerm (M.facePerm y)) = y := by simpa [pow_three] using hm
    have h1 := fst_facePerm M (M.facePerm y)
    have h2 := fst_facePerm M (M.facePerm (M.facePerm y))
    rw [e] at h2
    have hadj := (M.facePerm (M.facePerm y)).adj
    rw [h1, ← h2] at hadj
    have hw := hlight _ _ hadj h.2.2.1 h.1.1
    have := h.1.2
    have := h.2.2.2
    omega

theorem face_sum_nonnegI (hδ : ∀ v, 2 ≤ H.degree v)
    (hlight : ∀ u v, H.Adj u v → u ∉ X → v ∉ X → 11 ≤ H.degree u + H.degree v) :
    0 ≤ ∑ x : H.Dart, ((2 - 6 / (fLen M x : ℚ)) - specVal M X x) := by
  rw [← sum_avg_cls (SameCycle.setoid M.facePerm)]
  refine Finset.sum_nonneg (fun x _ => div_nonneg ?_ (Nat.cast_nonneg _))
  set O := cls (SameCycle.setoid M.facePerm) x with hO
  have hlen : ∀ y ∈ O, fLen M y = O.card := fun y hy => by
    unfold fLen
    rw [← cls_eq (mem_cls.1 hy)]
  have hℓ3 : 3 ≤ O.card := three_le_fLen M hδ x
  have h2t := card_add_card_le_of_not M.facePerm (O := O) (SpecI M X)
    (fun y hy => mem_cls.2 (sameCycle_apply_right.2 (mem_cls.1 hy)))
    (fun y _ h => not_specI_facePerm M X h)
  have h4 : 0 < (O.filter (SpecI M X)).card → 4 ≤ O.card := by
    intro hpos
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at hy
    rw [← hlen y hy.1]
    exact four_le_fLenI M X hδ hlight hy.2
  have hnat : 6 + (O.filter (SpecI M X)).card ≤ 2 * O.card := by
    rcases Nat.eq_zero_or_pos (O.filter (SpecI M X)).card with h0 | hpos
    · omega
    · have := h4 hpos
      omega
  have hsp : ∑ y ∈ O, specVal M X y = ((O.filter (SpecI M X)).card : ℚ) := by
    simp only [specVal]
    rw [Finset.sum_boole]
  rw [Finset.sum_sub_distrib, hsp, Finset.sum_congr rfl (fun y hy =>
    show (2 - 6 / (fLen M y : ℚ)) = 2 - 6 / (O.card : ℚ) by rw [hlen y hy]),
    Finset.sum_const, nsmul_eq_mul]
  have hmul : (O.card : ℚ) * (2 - 6 / O.card) = 2 * O.card - 6 := by
    have : (0 : ℚ) < O.card := by exact_mod_cast (by omega : 0 < O.card)
    field_simp
  rw [hmul]
  have hcast : ((6 + (O.filter (SpecI M X)).card : ℕ) : ℚ) ≤ ((2 * O.card : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hcast
  linarith

/-- The darts leaving `v`. -/
abbrev outDarts (v : W) : Finset H.Dart := Finset.univ.filter (fun d : H.Dart => d.fst = v)

theorem vsum_eq (v : W) (hpos : 0 < H.degree v) :
    ∑ d ∈ outDarts (H := H) v, vPart M X d = (H.degree v - 6 : ℚ) + H.degree v * takeI H X v -
      ∑ d ∈ outDarts (H := H) v, takeI H X d.snd + ∑ d ∈ outDarts (H := H) v, specVal M X d.symm := by
  have hFk : (outDarts (H := H) v).card = H.degree v := H.dart_fst_fiber_card_eq_degree v
  have hmem : ∀ d ∈ outDarts (H := H) v, d.fst = v := fun d hd => (Finset.mem_filter.1 hd).2
  simp only [vPart]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : ∑ d ∈ outDarts (H := H) v, (1 - 6 / (H.degree d.fst : ℚ)) = H.degree v - 6 := by
    rw [Finset.sum_congr rfl (fun d hd => show (1 - 6 / (H.degree d.fst : ℚ)) =
      1 - 6 / (H.degree v : ℚ) by rw [hmem d hd]), Finset.sum_const, hFk, nsmul_eq_mul]
    have : (0 : ℚ) < H.degree v := by exact_mod_cast hpos
    field_simp
  have hB : ∑ d ∈ outDarts (H := H) v, takeI H X d.fst = H.degree v * takeI H X v := by
    rw [Finset.sum_congr rfl (fun d hd => show takeI H X d.fst = takeI H X v by rw [hmem d hd]),
      Finset.sum_const, hFk, nsmul_eq_mul]
  rw [hA, hB]

/-- Interior vertices end nonnegative (Kotzig's vertex analysis). -/
theorem vsum_nonneg_interior (δ Wt : ℕ) (hδ3 : 3 ≤ δ) (hdeg : ∀ v, v ∉ X → δ ≤ H.degree v)
    (hlight : ∀ u v, H.Adj u v → u ∉ X → v ∉ X → Wt ≤ H.degree u + H.degree v) (hW : 11 ≤ Wt)
    (harith : ∀ (k s : ℕ) (L : ℚ), 6 ≤ k → s ≤ k → (0 < s → max δ (Wt - k) ≤ 5) → 0 ≤ L →
      (2 * s - k : ℚ) ≤ L → 0 ≤ (k : ℚ) - 6 - s * (6 / ((max δ (Wt - k) : ℕ) : ℚ) - 1) + L)
    {v : W} (hvX : v ∉ X) : 0 ≤ ∑ d ∈ outDarts (H := H) v, vPart M X d := by
  set F := outDarts (H := H) v with hF
  have hFk : F.card = H.degree v := H.dart_fst_fiber_card_eq_degree v
  have hk3 : 3 ≤ H.degree v := hδ3.trans (hdeg v hvX)
  have hmemF : ∀ d ∈ F, d.fst = v := fun d hd => (Finset.mem_filter.1 hd).2
  rw [vsum_eq M X v (by omega)]
  by_cases hv : H.degree v ≤ 5
  · have hC : ∑ d ∈ F, takeI H X d.snd = 0 := by
      refine Finset.sum_eq_zero (fun d hd => ?_)
      unfold takeI SmallI
      rw [if_neg]
      rintro ⟨hdX, hd5⟩
      have := hlight _ _ d.adj (by rw [hmemF d hd]; exact hvX) hdX
      rw [hmemF d hd] at this
      omega
    have hD : ∑ d ∈ F, specVal M X d.symm = 0 := by
      refine Finset.sum_eq_zero (fun d hd => ?_)
      unfold specVal
      rw [if_neg]
      rintro ⟨-, h2, -⟩
      have : d.symm.snd = v := hmemF d hd
      rw [this] at h2
      exact h2 ⟨hvX, hv⟩
    rw [hC, hD]
    have ht : takeI H X v = (6 - (H.degree v : ℚ)) / H.degree v := by
      unfold takeI
      rw [if_pos ⟨hvX, hv⟩]
    have hkpos : (0 : ℚ) < H.degree v := by exact_mod_cast (by omega : 0 < H.degree v)
    have hmul : (H.degree v : ℚ) * ((6 - H.degree v) / H.degree v) = 6 - H.degree v := by
      field_simp
    rw [ht, hmul]
    linarith
  · have htv : takeI H X v = 0 := by
      unfold takeI
      rw [if_neg (fun h => hv h.2)]
    rw [htv, mul_zero, add_zero]
    set k := H.degree v with hk
    set m := max δ (Wt - k) with hm
    set S := F.filter (fun d => SmallI H X d.snd) with hS
    have hsmall : ∀ d ∈ S, m ≤ H.degree d.snd ∧ H.degree d.snd ≤ 5 := by
      intro d hd
      have hd := Finset.mem_filter.1 hd
      have hl := hlight _ _ d.adj (by rw [hmemF d hd.1]; exact hvX) hd.2.1
      rw [hmemF d hd.1] at hl
      have := hdeg d.snd hd.2.1
      exact ⟨max_le this (by omega), hd.2.2⟩
    have hm3 : 3 ≤ m := hδ3.trans (le_max_left _ _)
    have hmpos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    have hC : ∑ d ∈ F, takeI H X d.snd ≤ S.card * (6 / (m : ℚ) - 1) := by
      have : ∑ d ∈ F, takeI H X d.snd = ∑ d ∈ S, (6 - (H.degree d.snd : ℚ)) / H.degree d.snd := by
        rw [hS, Finset.sum_filter (s := F)]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        unfold takeI
        rfl
      rw [this, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul S _ _ (fun d hd => ?_)
      obtain ⟨h1, -⟩ := hsmall d hd
      have hj : (0 : ℚ) < H.degree d.snd := by exact_mod_cast (by omega : 0 < H.degree d.snd)
      have hmj : (m : ℚ) ≤ H.degree d.snd := by exact_mod_cast h1
      rw [sub_div, div_self hj.ne']
      have : (6 : ℚ) / H.degree d.snd ≤ 6 / m :=
        div_le_div_of_nonneg_left (by norm_num) hmpos hmj
      linarith
    have hrotF : ∀ d ∈ F, M.rot d ∈ F := fun d hd =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (M.isRotationSystem.fst_apply d).trans (hmemF d hd)⟩
    have hcount := card_add_card_le M.rot hrotF
      (Finset.filter_subset (fun d : H.Dart => SmallI H X d.snd) F)
    rw [← hS, hFk] at hcount
    have hsub : S.filter (fun d => M.rot d ∈ S) ⊆ F.filter (fun d => SpecI M X d.symm) := by
      intro d hd
      have hd := Finset.mem_filter.1 hd
      have hd1 := Finset.mem_filter.1 hd.1
      have hd2 := Finset.mem_filter.1 hd.2
      refine Finset.mem_filter.2 ⟨hd1.1, hd1.2, ?_, ?_⟩
      · change ¬ SmallI H X d.fst
        rw [hmemF d hd1.1]
        exact fun h => hv h.2
      · rw [M.facePerm_apply, SimpleGraph.Dart.symm_symm]
        exact hd2.2
    have hL : ∑ d ∈ F, specVal M X d.symm =
        ((F.filter (fun d => SpecI M X d.symm)).card : ℚ) := by
      simp only [specVal]
      rw [Finset.sum_boole]
    have hL1 : (2 * S.card - k : ℚ) ≤ ∑ d ∈ F, specVal M X d.symm := by
      rw [hL]
      have := Finset.card_le_card hsub
      have h' : ((S.card + S.card : ℕ) : ℚ) ≤
          ((k + (S.filter (fun d => M.rot d ∈ S)).card : ℕ) : ℚ) := by
        exact_mod_cast hcount
      have h'' : (((S.filter (fun d => M.rot d ∈ S)).card : ℕ) : ℚ) ≤
          (((F.filter (fun d => SpecI M X d.symm)).card : ℕ) : ℚ) := by
        exact_mod_cast this
      push_cast at h' h''
      linarith
    have hL0 : 0 ≤ ∑ d ∈ F, specVal M X d.symm := by
      rw [hL]
      exact Nat.cast_nonneg _
    have hSk : S.card ≤ k := by
      rw [← hFk]
      exact Finset.card_le_card (Finset.filter_subset _ F)
    have hm5 : 0 < S.card → m ≤ 5 := by
      intro hpos
      obtain ⟨d, hd⟩ := Finset.card_pos.1 hpos
      obtain ⟨h1, h2⟩ := hsmall d hd
      omega
    have key : 0 ≤ (k : ℚ) - 6 - S.card * (6 / (m : ℚ) - 1) + ∑ d ∈ F, specVal M X d.symm :=
      harith k S.card _ (by omega) hSk hm5 hL0 hL1
    linarith

/-- A special vertex keeps at least `deg - 6 - τ s`, where `s` counts its small interior
neighbours and `τ = 6 / δ - 1`. -/
theorem vsum_ge_special (δ : ℕ) (hδ3 : 3 ≤ δ) (hdeg : ∀ v, v ∉ X → δ ≤ H.degree v)
    {x : W} (hxX : x ∈ X) (hpos : 0 < H.degree x) :
    (H.degree x - 6 : ℚ) - ((outDarts (H := H) x).filter (fun d => SmallI H X d.snd)).card *
      (6 / (δ : ℚ) - 1) ≤ ∑ d ∈ outDarts (H := H) x, vPart M X d := by
  rw [vsum_eq M X x hpos]
  have htx : takeI H X x = 0 := by
    unfold takeI
    rw [if_neg (fun h => h.1 hxX)]
  rw [htx, mul_zero, add_zero]
  have hL0 : 0 ≤ ∑ d ∈ outDarts (H := H) x, specVal M X d.symm :=
    Finset.sum_nonneg (fun d _ => by unfold specVal; split_ifs <;> norm_num)
  have hδpos : (0 : ℚ) < δ := by exact_mod_cast (by omega : 0 < δ)
  have hC : ∑ d ∈ outDarts (H := H) x, takeI H X d.snd ≤
      ((outDarts (H := H) x).filter (fun d => SmallI H X d.snd)).card * (6 / (δ : ℚ) - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (outDarts (H := H) x)
      (fun d => SmallI H X d.snd)]
    have h0 : ∑ d ∈ (outDarts (H := H) x).filter (fun d => ¬ SmallI H X d.snd),
        takeI H X d.snd = 0 := Finset.sum_eq_zero (fun d hd => by
          unfold takeI
          rw [if_neg (Finset.mem_filter.1 hd).2])
    rw [h0, add_zero, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ (fun d hd => ?_)
    have hd := (Finset.mem_filter.1 hd).2
    unfold takeI
    rw [if_pos hd]
    have h1 := hdeg d.snd hd.1
    have hj : (0 : ℚ) < H.degree d.snd := by exact_mod_cast (by omega : 0 < H.degree d.snd)
    have hmj : (δ : ℚ) ≤ H.degree d.snd := by exact_mod_cast h1
    rw [sub_div, div_self hj.ne']
    have : (6 : ℚ) / H.degree d.snd ≤ 6 / δ := div_le_div_of_nonneg_left (by norm_num) hδpos hmj
    linarith
  linarith

/-- At a saturated special vertex `x` adjacent to `k`, the small interior neighbours are pairwise
non-consecutive and avoid the darts `x → k` and `rot (x → k)`. -/
theorem two_mul_card_small_add_two_le {k x : W} (hkX : k ∈ X) (hxk : H.Adj x k)
    (hkN : ∀ w, H.Adj k w → w ∈ X)
    (hsat : ∀ d : H.Dart, d.fst = x → H.Adj d.snd (M.rot d).snd)
    (hlight : ∀ u v, H.Adj u v → u ∉ X → v ∉ X → 11 ≤ H.degree u + H.degree v) :
    2 * ((outDarts (H := H) x).filter (fun d => SmallI H X d.snd)).card + 2 ≤ H.degree x := by
  classical
  set F := outDarts (H := H) x with hF
  set S := F.filter (fun d => SmallI H X d.snd) with hS
  have hFk : F.card = H.degree x := H.dart_fst_fiber_card_eq_degree x
  have hmemF : ∀ d, d ∈ F ↔ d.fst = x := fun d => by simp [hF]
  have hrotfst : ∀ d : H.Dart, (M.rot d).fst = d.fst := M.isRotationSystem.fst_apply
  set kd : H.Dart := ⟨(x, k), hxk⟩ with hkd
  set r := M.rot kd with hr
  -- consecutive small neighbours are impossible
  have hnot2 : ∀ d ∈ S, M.rot d ∉ S := by
    intro d hd hrd
    have hd := Finset.mem_filter.1 hd
    have hrd := Finset.mem_filter.1 hrd
    have hadj := hsat d ((hmemF d).1 hd.1)
    have := hlight _ _ hadj hd.2.1 hrd.2.1
    have := hd.2.2
    have := hrd.2.2
    omega
  -- `rot (x → k)` and the dart before `x → k` point to special vertices
  have hrX : r.snd ∈ X := hkN _ (hsat kd rfl)
  have hprevX : (M.rot⁻¹ kd).snd ∈ X := by
    have h := hsat (M.rot⁻¹ kd) (by rw [← hrotfst, perm_apply_inv_self])
    rw [perm_apply_inv_self] at h
    exact hkN _ h.symm
  have hkdS : kd ∉ S := fun h => (Finset.mem_filter.1 h).2.1 hkX
  have hrS : r ∉ S := fun h => (Finset.mem_filter.1 h).2.1 hrX
  have hkd_img : kd ∉ S.image M.rot := by
    intro h
    obtain ⟨d, hd, hdk⟩ := Finset.mem_image.1 h
    have : d = M.rot⁻¹ kd := by rw [← hdk, perm_inv_apply_self']
    rw [this] at hd
    exact (Finset.mem_filter.1 hd).2.1 hprevX
  have hr_img : r ∉ S.image M.rot := by
    intro h
    obtain ⟨d, hd, hdr⟩ := Finset.mem_image.1 h
    exact hkdS (M.rot.injective hdr ▸ hd)
  have hrk : r ≠ kd := by
    intro h
    -- then `x` would have degree one
    have hdeg : ∀ d : H.Dart, d.fst = x → d = kd := by
      intro d hd
      have hsc : SameCycle M.rot kd d := M.isRotationSystem.sameCycle kd d hd.symm
      exact (hsc.eq_of_left h).symm
    have hxk' := hxk
    have h2 := hsat kd rfl
    rw [← hr, h] at h2
    exact H.loopless.irrefl _ h2
  have hdisj : Disjoint S (S.image M.rot) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨e, he, hed⟩ := Finset.mem_image.1 hd'
    exact hnot2 e he (hed ▸ hd)
  have hsub : S ∪ S.image M.rot ∪ {kd, r} ⊆ F := by
    intro d hd
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with (hd | hd) | hd | hd
    · exact (Finset.mem_filter.1 hd).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hd
      exact (hmemF _).2 ((hrotfst e).trans ((hmemF e).1 (Finset.mem_filter.1 he).1))
    · rw [hd]; exact (hmemF _).2 rfl
    · rw [hd]; exact (hmemF _).2 (hrotfst kd)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ M.rot.injective, Finset.card_pair hrk.symm, hFk] at hcard
  · omega
  · rw [Finset.disjoint_left]
    intro d hd hd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
    rcases Finset.mem_union.1 hd with hd | hd <;> rcases hd' with rfl | rfl
    · exact hkdS hd
    · exact hrS hd
    · exact hkd_img hd
    · exact hr_img hd

/-- **The capped discharging.** -/
theorem false_of_capped (M : PlaneMap H) {k x₁ x₂ x₃ : W}
    (hne : k ≠ x₁ ∧ k ≠ x₂ ∧ k ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃)
    (hkN : ∀ w, H.Adj k w → w = x₁ ∨ w = x₂ ∨ w = x₃)
    (hk1 : H.Adj x₁ k) (hk2 : H.Adj x₂ k) (hk3 : H.Adj x₃ k)
    (hsat : ∀ d : H.Dart, (d.fst = x₁ ∨ d.fst = x₂ ∨ d.fst = x₃) → H.Adj d.snd (M.rot d).snd)
    (hsum : 14 ≤ H.degree x₁ + H.degree x₂ + H.degree x₃)
    (δ Wt : ℕ) (hδ3 : 3 ≤ δ) (hW : 11 ≤ Wt)
    (hdeg : ∀ v, v ≠ k → v ≠ x₁ → v ≠ x₂ → v ≠ x₃ → δ ≤ H.degree v)
    (hlight : ∀ u v, H.Adj u v → (u ≠ k ∧ u ≠ x₁ ∧ u ≠ x₂ ∧ u ≠ x₃) →
      (v ≠ k ∧ v ≠ x₁ ∧ v ≠ x₂ ∧ v ≠ x₃) → Wt ≤ H.degree u + H.degree v)
    (harith : ∀ (k s : ℕ) (L : ℚ), 6 ≤ k → s ≤ k → (0 < s → max δ (Wt - k) ≤ 5) → 0 ≤ L →
      (2 * s - k : ℚ) ≤ L → 0 ≤ (k : ℚ) - 6 - s * (6 / ((max δ (Wt - k) : ℕ) : ℚ) - 1) + L) :
    False := by
  classical
  obtain ⟨hk1', hk2', hk3', h12, h13, h23⟩ := hne
  set X : Finset W := {k, x₁, x₂, x₃} with hX
  have hmemX : ∀ v, v ∈ X ↔ v = k ∨ v = x₁ ∨ v = x₂ ∨ v = x₃ := fun v => by simp [hX]
  have hnX : ∀ v, v ∉ X ↔ v ≠ k ∧ v ≠ x₁ ∧ v ≠ x₂ ∧ v ≠ x₃ := fun v => by
    rw [hmemX]; tauto
  have hdeg' : ∀ v, v ∉ X → δ ≤ H.degree v := fun v hv => by
    obtain ⟨a, b, c, d⟩ := (hnX v).1 hv
    exact hdeg v a b c d
  have hlightW : ∀ u v, H.Adj u v → u ∉ X → v ∉ X → Wt ≤ H.degree u + H.degree v :=
    fun u v h hu hv => hlight u v h ((hnX u).1 hu) ((hnX v).1 hv)
  have hlight11 : ∀ u v, H.Adj u v → u ∉ X → v ∉ X → 11 ≤ H.degree u + H.degree v :=
    fun u v h hu hv => hW.trans (hlightW u v h hu hv)
  have hkX : k ∈ X := by simp [hX]
  have hkN' : ∀ w, H.Adj k w → w ∈ X := fun w h => by
    rw [hmemX]
    rcases hkN w h with h | h | h <;> simp [h]
  -- degrees
  have hdegk : 3 ≤ H.degree k := by
    rw [← H.card_neighborFinset_eq_degree]
    have : ({x₁, x₂, x₃} : Finset W) ⊆ H.neighborFinset k := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact hk1.symm
      · exact hk2.symm
      · exact hk3.symm
    calc 3 = ({x₁, x₂, x₃} : Finset W).card := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_pair h23]
      _ ≤ _ := Finset.card_le_card this
  have hdeg2 : ∀ v, 2 ≤ H.degree v := by
    intro v
    by_cases hv : v ∈ X
    · rcases (hmemX v).1 hv with rfl | rfl | rfl | rfl
      · omega
      · have := two_mul_card_small_add_two_le M X hkX hk1 hkN' (fun d hd => hsat d (Or.inl hd))
          hlight11
        omega
      · have := two_mul_card_small_add_two_le M X hkX hk2 hkN'
          (fun d hd => hsat d (Or.inr (Or.inl hd))) hlight11
        omega
      · have := two_mul_card_small_add_two_le M X hkX hk3 hkN'
          (fun d hd => hsat d (Or.inr (Or.inr hd))) hlight11
        omega
    · exact (by omega : 2 ≤ 3).trans (hδ3.trans (hdeg' v hv))
  -- Euler's formula
  obtain ⟨d0⟩ : Nonempty H.Dart := ⟨⟨(x₁, k), hk1⟩⟩
  have hK : (1 : ℚ) ≤ numComponents M.rot (dartSymm H) := by
    exact_mod_cast one_le_numComponents M d0
  have hsumc := sum_charge M
  rw [sum_splitI M X] at hsumc
  have hFc := face_sum_nonnegI M X hdeg2 hlight11
  -- vertex parts
  have hV : ∑ d : H.Dart, vPart M X d =
      ∑ v : W, ∑ d ∈ outDarts (H := H) v, vPart M X d := by
    rw [← Finset.sum_fiberwise Finset.univ (fun d : H.Dart => d.fst)]
  have hsplitV : ∑ v : W, ∑ d ∈ outDarts (H := H) v, vPart M X d =
      ∑ v ∈ X, ∑ d ∈ outDarts (H := H) v, vPart M X d +
        ∑ v ∈ Finset.univ \ X, ∑ d ∈ outDarts (H := H) v, vPart M X d := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
      (Finset.subset_univ X)]
  have hint : 0 ≤ ∑ v ∈ Finset.univ \ X, ∑ d ∈ outDarts (H := H) v, vPart M X d :=
    Finset.sum_nonneg (fun v hv => vsum_nonneg_interior M X δ Wt hδ3 hdeg' hlightW hW harith
      (Finset.mem_sdiff.1 hv).2)
  -- special vertices
  have hτ : 6 / (δ : ℚ) - 1 ≤ 1 := by
    have : (3 : ℚ) ≤ δ := by exact_mod_cast hδ3
    have h2 : (6 : ℚ) / δ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hx : ∀ x, x = x₁ ∨ x = x₂ ∨ x = x₃ →
      (H.degree x : ℚ) / 2 - 5 ≤ ∑ d ∈ outDarts (H := H) x, vPart M X d := by
    intro x hx
    have hxX : x ∈ X := by rcases hx with rfl | rfl | rfl <;> simp [hX]
    have hxk : H.Adj x k := by rcases hx with rfl | rfl | rfl <;> assumption
    have hc := two_mul_card_small_add_two_le M X hkX hxk hkN'
      (fun d hd => hsat d (by rw [hd]; exact hx)) hlight11
    have hge := vsum_ge_special M X δ hδ3 hdeg' hxX (by omega)
    set s := ((outDarts (H := H) x).filter (fun d => SmallI H X d.snd)).card
    have hc' : (2 * s + 2 : ℚ) ≤ H.degree x := by exact_mod_cast hc
    have hs0 : (0 : ℚ) ≤ s := Nat.cast_nonneg _
    have hst : (s : ℚ) * (6 / δ - 1) ≤ s := by nlinarith [mul_nonneg hs0 (sub_nonneg.2 hτ)]
    linarith
  have hkv : (H.degree k : ℚ) - 6 ≤ ∑ d ∈ outDarts (H := H) k, vPart M X d := by
    have hge := vsum_ge_special M X δ hδ3 hdeg' hkX (by omega)
    have h0 : ((outDarts (H := H) k).filter (fun d => SmallI H X d.snd)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d hd hsm
      have : d.fst = k := (Finset.mem_filter.1 hd).2
      exact hsm.1 (hkN' _ (this ▸ d.adj))
    rw [h0] at hge
    simpa using hge
  have hXsum : ∑ v ∈ X, ∑ d ∈ outDarts (H := H) v, vPart M X d =
      ∑ d ∈ outDarts (H := H) k, vPart M X d + ∑ d ∈ outDarts (H := H) x₁, vPart M X d +
        ∑ d ∈ outDarts (H := H) x₂, vPart M X d + ∑ d ∈ outDarts (H := H) x₃, vPart M X d := by
    rw [hX, Finset.sum_insert (by simp [hk1', hk2', hk3']),
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    ring
  have h1 := hx x₁ (Or.inl rfl)
  have h2 := hx x₂ (Or.inr (Or.inl rfl))
  have h3 := hx x₃ (Or.inr (Or.inr rfl))
  have hdk : (3 : ℚ) ≤ H.degree k := by exact_mod_cast hdegk
  have hs14 : (14 : ℚ) ≤ H.degree x₁ + H.degree x₂ + H.degree x₃ := by exact_mod_cast hsum
  rw [hV, hsplitV, hXsum] at hsumc
  linarith

end DvorakSkrekovski
