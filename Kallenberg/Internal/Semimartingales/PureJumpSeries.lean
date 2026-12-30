/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.VariationJumps

/-! # Paths equal to the sum of their jumps, along a sequence of times

If a sequence of distinct times contains all the jump times of a path up to a horizon `k`, and the
path is the sum of its jumps, then its increment up to `σ ≤ k` is the series of the jumps along the
sequence; the partial sums are bounded by the variation. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

/-- Let `x` be the sum of its jumps, and let the times `τv n` be distinct when finite and contain
all the jump times of `x` up to `k`. Then the increment of `x` up to `σ ≤ k` is the absolutely
convergent series of its jumps at the times `τv n ≤ σ`. -/
theorem sub_apply_zero_eq_tsum_pathJump_of_cover {x : ℝ≥0 → ℝ}
    (hxvar : LocallyBoundedVariationOn x Set.univ) (hxrc : IsRightContinuous x)
    (hxpure : ∀ t, x t = x 0 + finiteVariationJumpPart (fun (r : ℝ≥0) (_ : Unit) => x r) t ())
    {τv : ℕ → WithTop ℝ≥0}
    (hdisj : ∀ n m, n ≠ m → τv n ≠ ⊤ → τv m ≠ ⊤ → τv n ≠ τv m)
    {k : ℕ} {σ : ℝ≥0} (hσk : σ ≤ (k : ℝ≥0))
    (hcover : ∀ s : ℝ≥0, s ≤ (k : ℝ≥0) → pathJump x s ≠ 0 → ∃ n, τv n = (s : WithTop ℝ≥0)) :
    let rho : ℕ → WithTop ℝ≥0 := fun n =>
      min (((k : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)
        (if τv n ≤ (k : WithTop ℝ≥0) then τv n else ⊤)
    let H : ℕ → ℝ := fun n =>
      if (rho n).untopD 0 ≤ σ then pathJump x ((rho n).untopD 0) else 0
    x σ - x 0 = ∑' n, H n ∧ Summable fun n => |H n| := by
  intro rho H
  have hpure_tsum : x σ - x 0 = ∑' s : Set.Iic σ, pathJump x (s : ℝ≥0) := by
    have hp := hxpure σ
    simp only [finiteVariationJumpPart] at hp
    linarith
  let F : ℝ≥0 → ℝ := fun s => if s ≤ σ then pathJump x s else 0
  have hF_eq : (∑' s : Set.Iic σ, pathJump x (s : ℝ≥0)) = ∑' s : ℝ≥0, F s := by
    have hsuppF : Function.support F ⊆ Set.Iic σ := by
      intro s hs
      by_contra hnot
      have hns : ¬ s ≤ σ := hnot
      exact hs (by simp [F, hns])
    have h1 : (∑' s : Set.Iic σ, F (s : ℝ≥0)) = ∑' s : ℝ≥0, F s :=
      tsum_subtype_eq_of_support_subset hsuppF
    have h2 : (∑' s : Set.Iic σ, F (s : ℝ≥0)) =
        ∑' s : Set.Iic σ, pathJump x (s : ℝ≥0) := by
      refine tsum_congr fun s => ?_
      have hs : (s : ℝ≥0) ≤ σ := s.2
      simp [F, hs]
    rw [← h2, h1]
  let D : Set ℕ := {n | τv n ≤ (k : WithTop ℝ≥0)}
  let g : D → ℝ≥0 := fun n => (τv (n : ℕ)).untopD 0
  have hD_val : ∀ n : D, τv (n : ℕ) = ((g n : ℝ≥0) : WithTop ℝ≥0) := by
    intro n
    have hle : τv (n : ℕ) ≤ (k : WithTop ℝ≥0) := n.2
    have hlt : τv (n : ℕ) < (⊤ : WithTop ℝ≥0) :=
      lt_of_le_of_lt hle (WithTop.coe_lt_top (k : ℝ≥0))
    cases hv : τv (n : ℕ) with
    | top => exact absurd hv (ne_of_lt hlt)
    | coe t =>
      dsimp [g]
      rw [hv, WithTop.untopD_coe]
  have hg_inj : Function.Injective g := by
    intro n m hnm
    have hval : τv (n : ℕ) = τv (m : ℕ) := by
      rw [hD_val n, hD_val m, hnm]
    by_contra hne
    have hne' : (n : ℕ) ≠ (m : ℕ) := fun h => hne (Subtype.ext h)
    have hn_top : τv (n : ℕ) ≠ ⊤ := by
      rw [hD_val n]; exact WithTop.coe_ne_top
    have hm_top : τv (m : ℕ) ≠ ⊤ := by
      rw [hD_val m]; exact WithTop.coe_ne_top
    exact hdisj (n : ℕ) (m : ℕ) hne' hn_top hm_top hval
  have hsupp_g : Function.support F ⊆ Set.range g := by
    intro s hs
    have hsσ : s ≤ σ := by
      by_contra hns
      exact hs (by simp [F, hns])
    have hsne : pathJump x s ≠ 0 := by
      by_contra hzero
      exact hs (by simp [F, hsσ, hzero])
    have hsk : s ≤ (k : ℝ≥0) := le_trans hsσ hσk
    obtain ⟨n, hn⟩ := hcover s hsk hsne
    have hnD : τv n ≤ (k : WithTop ℝ≥0) := by
      rw [hn]
      exact WithTop.coe_le_coe.mpr hsk
    refine ⟨⟨n, hnD⟩, ?_⟩
    dsimp [g]
    rw [hn, WithTop.untopD_coe]
  have hD_support : Function.support H ⊆ D := by
    intro n hnH
    by_contra hnD
    have hnotle : ¬ τv n ≤ (k : WithTop ℝ≥0) := hnD
    have hrho : rho n = (((k : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := by
      dsimp [rho]
      rw [ite_eq_right hnotle]
      simp
    have hnotσ : ¬ (rho n).untopD 0 ≤ σ := by
      rw [hrho]
      simp only [WithTop.untopD_coe]
      exact not_le.mpr (lt_of_le_of_lt hσk (lt_add_one (k : ℝ≥0)))
    have hzero : H n = 0 := by
      dsimp [H]
      exact ite_eq_right hnotσ
    exact hnH hzero
  have hH_eq : ∀ n : D, H (n : ℕ) = F (g n) := by
    intro n
    have hnle : τv (n : ℕ) ≤ (k : WithTop ℝ≥0) := n.2
    have hrho_eq : rho (n : ℕ) = τv (n : ℕ) := by
      dsimp [rho]
      rw [ite_eq_left hnle]
      refine min_eq_right ?_
      exact le_trans hnle (WithTop.coe_le_coe.mpr (by simp))
    have hrho_untop : (rho (n : ℕ)).untopD 0 = g n := by rw [hrho_eq]
    by_cases h : g n ≤ σ
    · have hH : H (n : ℕ) = pathJump x (g n) := by
        dsimp [H]
        rw [hrho_untop, ite_eq_left h]
      have hF : F (g n) = pathJump x (g n) := by
        dsimp [F]
        exact ite_eq_left h
      rw [hH, hF]
    · have hH : H (n : ℕ) = 0 := by
        dsimp [H]
        rw [hrho_untop]
        exact ite_eq_right h
      have hF : F (g n) = 0 := by
        dsimp [F]
        exact ite_eq_right h
      rw [hH, hF]
  have hreindex : (∑' n : D, F (g n)) = ∑' s : ℝ≥0, F s :=
    Function.Injective.tsum_eq hg_inj hsupp_g
  refine ⟨?_, ?_⟩
  · calc x σ - x 0 = ∑' s : Set.Iic σ, pathJump x (s : ℝ≥0) := hpure_tsum
      _ = ∑' s : ℝ≥0, F s := hF_eq
      _ = ∑' n : D, F (g n) := hreindex.symm
      _ = ∑' n : D, H (n : ℕ) := tsum_congr hH_eq |>.symm
      _ = ∑' n : ℕ, H n := tsum_subtype_eq_of_support_subset hD_support
  · let Fabs : ℝ≥0 → ℝ := fun s => if s ≤ σ then |pathJump x s| else 0
    have hsum_abs_Iic : Summable fun s : Set.Iic σ => |pathJump x (s : ℝ≥0)| :=
      summable_abs_pathJump hxvar hxrc σ
    have hsum_Fabs : Summable Fabs := by
      have hind := (summable_subtype_iff_indicator
        (f := fun s : ℝ≥0 => |pathJump x s|) (s := Set.Iic σ)).mp hsum_abs_Iic
      have heq : Fabs = (Set.Iic σ).indicator (fun s : ℝ≥0 => |pathJump x s|) := by
        funext s
        by_cases hs : s ≤ σ
        · have hmem : s ∈ (Set.Iic σ : Set ℝ≥0) := hs
          simp [Fabs, hs]
        · have hnot : s ∉ (Set.Iic σ : Set ℝ≥0) := hs
          simp [Fabs, hs]
      rw [heq]
      exact hind
    have hFabs_nonneg : ∀ s, 0 ≤ Fabs s := by
      intro s
      dsimp [Fabs]
      split_ifs with h
      · exact abs_nonneg _
      · exact le_rfl
    have hsupp_g_abs : Function.support Fabs ⊆ Set.range g := by
      intro s hs
      have hsσ : s ≤ σ := by
        by_contra hns
        exact hs (by simp [Fabs, hns])
      have hsne : pathJump x s ≠ 0 := by
        by_contra hzero
        exact hs (by simp [Fabs, hsσ, hzero])
      have hsk : s ≤ (k : ℝ≥0) := le_trans hsσ hσk
      obtain ⟨n, hn⟩ := hcover s hsk hsne
      have hnD : τv n ≤ (k : WithTop ℝ≥0) := by
        rw [hn]
        exact WithTop.coe_le_coe.mpr hsk
      refine ⟨⟨n, hnD⟩, ?_⟩
      dsimp [g]
      rw [hn, WithTop.untopD_coe]
    have hsum_g_abs : Summable fun n : D => Fabs (g n) := by
      refine summable_of_sum_le (c := ∑' s : ℝ≥0, Fabs s) (fun n => hFabs_nonneg (g n)) ?_
      intro u
      have hsum_u : (∑ n ∈ u, Fabs (g n)) = ∑ s ∈ u.image g, Fabs s := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        exact hg_inj hxy
      rw [hsum_u]
      exact hsum_Fabs.sum_le_tsum (u.image g) (fun s _ => hFabs_nonneg s)
    let G : ℕ → ℝ := fun n => if h : n ∈ D then Fabs (g ⟨n, h⟩) else 0
    have hsum_G : Summable G := by
      have hind := (summable_subtype_iff_indicator (f := G) (s := D)).mp ?_
      · have hG_eq : D.indicator G = G := by
          funext n
          by_cases hn : n ∈ D
          · simp [G, hn]
          · simp [G, hn]
        rwa [hG_eq] at hind
      · have hfun : (G ∘ Subtype.val : D → ℝ) = fun n : D => Fabs (g n) := by
          funext n
          dsimp [G, Function.comp_def]
          simp [n.2]
        rw [hfun]
        exact hsum_g_abs
    have hHabs_eq : (fun n : ℕ => |H n|) = G := by
      funext n
      by_cases hnD : n ∈ D
      · have h := hH_eq ⟨n, hnD⟩
        dsimp [G]
        rw [dite_eq_left hnD, h]
        dsimp [F, Fabs]
        by_cases hgσ : g ⟨n, hnD⟩ ≤ σ
        · simp [hgσ]
        · simp [hgσ]
      · have hnotle : ¬ τv n ≤ (k : WithTop ℝ≥0) := hnD
        have hrho : rho n = (((k : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := by
          dsimp [rho]
          rw [ite_eq_right hnotle]
          simp
        have hnotσ : ¬ (rho n).untopD 0 ≤ σ := by
          rw [hrho]
          simp only [WithTop.untopD_coe]
          exact not_le.mpr (lt_of_le_of_lt hσk (lt_add_one (k : ℝ≥0)))
        have hH0 : H n = 0 := by
          dsimp [H]
          exact ite_eq_right hnotσ
        dsimp [G]
        rw [dite_eq_right hnD, hH0, abs_zero]
    rw [hHabs_eq]
    exact hsum_G

/-- The partial sums of the jumps of `x` at distinct times `τv n ≤ σ` are bounded by the variation
of `x` on `[0, σ]`. -/
theorem abs_sum_range_pathJump_le_pathVariation {x : ℝ≥0 → ℝ}
    (hxvar : LocallyBoundedVariationOn x Set.univ) (hxrc : IsRightContinuous x)
    (hxcad : IsCadlag x) {τv : ℕ → WithTop ℝ≥0}
    (hdisj : ∀ n m, n ≠ m → τv n ≠ ⊤ → τv m ≠ ⊤ → τv n ≠ τv m)
    {k : ℕ} {σ : ℝ≥0} (hσk : σ ≤ (k : ℝ≥0)) (N : ℕ) :
    let rho : ℕ → WithTop ℝ≥0 := fun n =>
      min (((k : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)
        (if τv n ≤ (k : WithTop ℝ≥0) then τv n else ⊤)
    |∑ n ∈ Finset.range N,
        (if (rho n).untopD 0 ≤ σ then pathJump x ((rho n).untopD 0) else 0)| ≤
      pathVariation x σ := by
  intro rho
  let U : Finset ℕ := (Finset.range N).filter (fun n => (rho n).untopD 0 ≤ σ)
  let g : ℕ → ℝ≥0 := fun n => (rho n).untopD 0
  have hsum_filter : (∑ n ∈ Finset.range N,
      (if g n ≤ σ then pathJump x (g n) else 0)) =
      ∑ n ∈ U, pathJump x (g n) := by
    rw [← Finset.sum_filter]
  have hg_inj : Set.InjOn g (U : Set ℕ) := by
    intro n hnU m hmU hnm
    by_contra hne
    have hgn : g n ≤ σ := (Finset.mem_filter.mp hnU).2
    have hgm : g m ≤ σ := (Finset.mem_filter.mp hmU).2
    have hgnk : g n ≤ (k : ℝ≥0) := le_trans hgn hσk
    have hgmk : g m ≤ (k : ℝ≥0) := le_trans hgm hσk
    have hrho_n : rho n = τv n := by
      dsimp [rho]
      by_cases hτ : τv n ≤ (k : WithTop ℝ≥0)
      · rw [ite_eq_left hτ]
        refine min_eq_right ?_
        exact le_trans hτ (WithTop.coe_le_coe.mpr (by simp))
      · rw [ite_eq_right hτ]
        have hrho_val : rho n = (((k : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := by
          dsimp [rho]
          rw [ite_eq_right hτ]
          simp
        have hgn_val : g n = (k : ℝ≥0) + 1 := by
          dsimp [g]
          rw [hrho_val, WithTop.untopD_coe]
        rw [hgn_val] at hgnk
        exact absurd hgnk (not_le.mpr (lt_add_one (k : ℝ≥0)))
    have hrho_m : rho m = τv m := by
      dsimp [rho]
      by_cases hτ : τv m ≤ (k : WithTop ℝ≥0)
      · rw [ite_eq_left hτ]
        refine min_eq_right ?_
        exact le_trans hτ (WithTop.coe_le_coe.mpr (by simp))
      · rw [ite_eq_right hτ]
        have hrho_val : rho m = (((k : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := by
          dsimp [rho]
          rw [ite_eq_right hτ]
          simp
        have hgm_val : g m = (k : ℝ≥0) + 1 := by
          dsimp [g]
          rw [hrho_val, WithTop.untopD_coe]
        rw [hgm_val] at hgmk
        exact absurd hgmk (not_le.mpr (lt_add_one (k : ℝ≥0)))
    have hrho_fin_n : rho n = ((g n : ℝ≥0) : WithTop ℝ≥0) := by
      have hlt : rho n < (⊤ : WithTop ℝ≥0) := by
        dsimp [rho]
        exact lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top (((k : ℝ≥0) + 1 : ℝ≥0)))
      cases hv : rho n with
      | top => exact absurd hv (ne_of_lt hlt)
      | coe t =>
        dsimp [g]
        rw [hv, WithTop.untopD_coe]
    have hrho_fin_m : rho m = ((g m : ℝ≥0) : WithTop ℝ≥0) := by
      have hlt : rho m < (⊤ : WithTop ℝ≥0) := by
        dsimp [rho]
        exact lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top (((k : ℝ≥0) + 1 : ℝ≥0)))
      cases hv : rho m with
      | top => exact absurd hv (ne_of_lt hlt)
      | coe t =>
        dsimp [g]
        rw [hv, WithTop.untopD_coe]
    have hnle : τv n ≤ (k : WithTop ℝ≥0) := by
      rw [← hrho_n, hrho_fin_n]
      exact_mod_cast hgnk
    have hmle : τv m ≤ (k : WithTop ℝ≥0) := by
      rw [← hrho_m, hrho_fin_m]
      exact_mod_cast hgmk
    have hn_ne_top : τv n ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hnle (WithTop.coe_lt_top (k : ℝ≥0)))
    have hm_ne_top : τv m ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hmle (WithTop.coe_lt_top (k : ℝ≥0)))
    have hτn_val : τv n = ((g n : ℝ≥0) : WithTop ℝ≥0) := by
      have hg_eq : g n = (τv n).untopD 0 := by rw [← hrho_n]
      cases hv : τv n with
      | top => exact absurd hv hn_ne_top
      | coe t =>
        have hgt : g n = t := by rw [hg_eq, hv]; exact WithTop.untopD_coe 0 t
        rw [hgt]
    have hτm_val : τv m = ((g m : ℝ≥0) : WithTop ℝ≥0) := by
      have hg_eq : g m = (τv m).untopD 0 := by rw [← hrho_m]
      cases hv : τv m with
      | top => exact absurd hv hm_ne_top
      | coe t =>
        have hgt : g m = t := by rw [hg_eq, hv]; exact WithTop.untopD_coe 0 t
        rw [hgt]
    exact hdisj n m hne hn_ne_top hm_ne_top (by rw [hτn_val, hτm_val, hnm])
  have hsum_image : (∑ n ∈ U, pathJump x (g n)) =
      ∑ s ∈ U.image g, pathJump x s := by
    rw [Finset.sum_image]
    intro n hn m hm h
    exact hg_inj hn hm h
  have hT_le : ∀ s ∈ U.image g, s ≤ σ := by
    intro s hs
    obtain ⟨n, hnU, rfl⟩ := Finset.mem_image.mp hs
    exact (Finset.mem_filter.mp hnU).2
  have hsum_eq : (∑ n ∈ Finset.range N,
      (if g n ≤ σ then pathJump x (g n) else 0)) =
      ∑ s ∈ U.image g, pathJump x s := by
    rw [hsum_filter, hsum_image]
  change |∑ n ∈ Finset.range N, (if g n ≤ σ then pathJump x (g n) else 0)| ≤ pathVariation x σ
  rw [hsum_eq]
  calc |∑ s ∈ U.image g, pathJump x s|
      ≤ ∑ s ∈ U.image g, |pathJump x s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ pathVariation x σ :=
        sum_abs_pathJump_le_pathVariation hxvar hxrc hxcad hT_le

end Kallenberg.Internal.Semimartingales
