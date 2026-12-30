/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions

/-! # The condition on the modulus of continuity

Used for the statements of `Kallenberg.StochasticEquations.PathwiseComparison`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticEquations

/-! ### Monotonicity of the modulus of continuity and non-integrability of `h⁻¹` near `0` -/

/-- The modulus of continuity of a function `σ : ℝ → ℝ` on `ℝ` is monotone in the scale `h`. -/
private theorem modulusOfContinuityOn_univ_mono {σ : ℝ → ℝ} {h h' : ℝ} (hh : h ≤ h') :
    modulusOfContinuityOn Set.univ σ h ≤ modulusOfContinuityOn Set.univ σ h' := by
  unfold modulusOfContinuityOn
  refine iSup_le fun s ↦ iSup_le fun _hs ↦ iSup_le fun t ↦ iSup_le fun _ht ↦
    iSup_le fun hst ↦ ?_
  exact le_iSup₂_of_le s (Set.mem_univ s)
    (le_iSup₂_of_le t (Set.mem_univ t) (le_iSup_of_le (hst.trans hh) le_rfl))

/-- The modulus of continuity of a function `σ : ℝ → ℝ` on `ℝ` is monotone as a function of `h`. -/
private theorem modulusOfContinuityOn_univ_monotone (σ : ℝ → ℝ) :
    Monotone (fun h : ℝ ↦ modulusOfContinuityOn Set.univ σ h) :=
  fun _ _ hh ↦ modulusOfContinuityOn_univ_mono hh

/-- The function `h ↦ h⁻¹` is not Lebesgue integrable near `0`: the lintegral of `ofReal (h⁻¹)` over
`(0, δ]` is infinite for every `δ > 0`. -/
private theorem lintegral_ofReal_inv_eq_top {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ h in Set.Ioc (0 : ℝ) δ, ENNReal.ofReal h⁻¹ = ∞ := by
  by_contra hne
  have hint : IntegrableOn (fun h : ℝ ↦ h⁻¹) (Set.Ioc (0 : ℝ) δ) volume :=
    (lintegral_ofReal_ne_top_iff_integrable (f := fun h : ℝ ↦ h⁻¹)
      (μ := volume.restrict (Set.Ioc (0 : ℝ) δ))
      measurable_inv.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
        exact inv_nonneg.mpr hh.1.le)).mp hne
  have hii : IntervalIntegrable (fun h : ℝ ↦ h⁻¹) volume 0 δ := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hδ.le]
    exact hint
  rw [intervalIntegrable_inv_iff, Set.uIcc_of_le hδ.le] at hii
  rcases hii with h | h
  · exact hδ.ne' h.symm
  · exact h ⟨le_rfl, hδ.le⟩

/-! ### General consequences of the divergence condition -/

/-- For every `x y : ℝ`, the distance between `σ x` and `σ y` is bounded by the modulus of
continuity of `σ` on `ℝ` at the scale `|x - y|`. -/
theorem edist_le_modulus {σ : ℝ → ℝ} {x y : ℝ} :
    edist (σ x) (σ y) ≤ modulusOfContinuityOn Set.univ σ |x - y| := by
  unfold modulusOfContinuityOn
  have hdist : dist x y ≤ |x - y| := le_of_eq (Real.dist_eq x y)
  exact le_iSup₂_of_le x (Set.mem_univ x)
    (le_iSup₂_of_le y (Set.mem_univ y) (le_iSup_of_le hdist le_rfl))

/-- The modulus of continuity `h ↦ modulusOfContinuityOn Set.univ σ h` is measurable, being
monotone in `h`. -/
theorem measurable_modulusOfContinuityOn_univ (σ : ℝ → ℝ) :
    Measurable (fun h : ℝ ↦ modulusOfContinuityOn Set.univ σ h) :=
  (modulusOfContinuityOn_univ_monotone σ).measurable

/-- Used for [kallenberg2021], formula (9) of Chapter 33: if the inverse square of the modulus of
continuity of `σ` is not integrable near `0`, then the modulus of continuity tends to `0` at `0`. -/
theorem HasDivergentModulus.tendsto_modulus {σ : ℝ → ℝ} (hσ : HasDivergentModulus σ) :
    Tendsto (fun h : ℝ ↦ modulusOfContinuityOn Set.univ σ h) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro c hc
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ h in 𝓝[>] (0 : ℝ), c < modulusOfContinuityOn Set.univ σ h :=
    hnot.mono fun _ hh ↦ not_le.mp hh
  have hbound : ∀ h ∈ Set.Ioc (0 : ℝ) 1, c ≤ modulusOfContinuityOn Set.univ σ h := by
    intro h ⟨hhpos, _hhle⟩
    obtain ⟨h', hh'mem, hh'gt⟩ :=
      Filter.frequently_iff.mp hfreq (Ioo_mem_nhdsGT (half_pos hhpos))
    have hlt : h' < h := hh'mem.2.trans (half_lt_self hhpos)
    exact hh'gt.le.trans (modulusOfContinuityOn_univ_mono hlt.le)
  have hInt_le :
      ∫⁻ h in Set.Ioc (0 : ℝ) 1, (modulusOfContinuityOn Set.univ σ h)⁻¹ ^ 2 ≤ c⁻¹ ^ 2 := by
    calc
      ∫⁻ h in Set.Ioc (0 : ℝ) 1, (modulusOfContinuityOn Set.univ σ h)⁻¹ ^ 2
          ≤ ∫⁻ h in Set.Ioc (0 : ℝ) 1, c⁻¹ ^ 2 := by
            refine setLIntegral_mono' measurableSet_Ioc fun h hh ↦ ?_
            have hinv : (modulusOfContinuityOn Set.univ σ h)⁻¹ ≤ c⁻¹ :=
              (ENNReal.inv_le_inv).mpr (hbound h hh)
            exact ENNReal.pow_le_pow_left hinv
      _ = c⁻¹ ^ 2 * volume (Set.Ioc (0 : ℝ) 1) := setLIntegral_const _ _
      _ = c⁻¹ ^ 2 := by
            rw [Real.volume_Ioc]
            simp
  rw [hσ 1 one_pos] at hInt_le
  exact (not_le_of_gt (ENNReal.pow_lt_top (ENNReal.inv_lt_top.mpr hc))) hInt_le

/-- A function satisfying the divergence condition on its modulus of continuity is uniformly
continuous. -/
theorem HasDivergentModulus.uniformContinuous {σ : ℝ → ℝ} (hσ : HasDivergentModulus σ) :
    UniformContinuous σ := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hη : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  have hev := (ENNReal.tendsto_nhds_zero.mp (HasDivergentModulus.tendsto_modulus hσ)) (ENNReal.ofReal (ε / 2)) hη
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  refine ⟨δ, hδpos, fun x y hxy ↦ ?_⟩
  by_cases hx : x = y
  · subst hx
    simpa using hε
  · have hdistpos : 0 < dist x y := dist_pos.mpr hx
    have hmem : dist (dist x y) 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hdistpos] using hxy
    have hle : modulusOfContinuityOn Set.univ σ (dist x y) ≤ ENNReal.ofReal (ε / 2) :=
      hδ hmem hdistpos
    have hed : edist (σ x) (σ y) ≤ ENNReal.ofReal (ε / 2) :=
      (edist_le_modulus (σ := σ) (x := x) (y := y)).trans (by simpa [Real.dist_eq] using hle)
    rw [edist_dist] at hed
    have hdist_le : dist (σ x) (σ y) ≤ ε / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hed
    linarith

/-- A function satisfying the divergence condition on its modulus of continuity is continuous. -/
theorem HasDivergentModulus.continuous {σ : ℝ → ℝ} (hσ : HasDivergentModulus σ) :
    Continuous σ :=
  (HasDivergentModulus.uniformContinuous hσ).continuous

/-- A function satisfying the divergence condition on its modulus of continuity is measurable. -/
theorem HasDivergentModulus.measurable {σ : ℝ → ℝ} (hσ : HasDivergentModulus σ) :
    Measurable σ :=
  (HasDivergentModulus.continuous hσ).measurable

/-! ### Checking the divergence condition -/

/-- [kallenberg2021], formula (9) of Chapter 33: if `|σ x - σ y| ≤ K |x - y|^{1/2}` whenever
`|x - y| ≤ 1`, then `σ` satisfies the divergence condition on its modulus of continuity. -/
theorem hasDivergentModulus_of_abs_sub_le {σ : ℝ → ℝ} {K : ℝ}
    (hσ : ∀ x y, |x - y| ≤ 1 → |σ x - σ y| ≤ K * √|x - y|) :
    HasDivergentModulus σ := by
  intro ε hε
  let L : ℝ := |K| + 1
  have hLpos : 0 < L := by
    have : 0 ≤ |K| := abs_nonneg K
    dsimp only [L]
    linarith
  let δ : ℝ := min ε 1
  have hδpos : 0 < δ := lt_min hε one_pos
  have hδle1 : δ ≤ 1 := min_le_right ε 1
  have hδleε : δ ≤ ε := min_le_left ε 1
  have hbound : ∀ h ∈ Set.Ioc (0 : ℝ) δ,
      ENNReal.ofReal (L⁻¹ ^ 2 * h⁻¹) ≤ (modulusOfContinuityOn Set.univ σ h)⁻¹ ^ 2 := by
    intro h ⟨hh0, hhδ⟩
    have hh1 : h ≤ 1 := hhδ.trans hδle1
    have hw : modulusOfContinuityOn Set.univ σ h ≤ ENNReal.ofReal (L * √h) := by
      unfold modulusOfContinuityOn
      refine iSup_le fun s ↦ iSup_le fun _hs ↦ iSup_le fun t ↦ iSup_le fun _ht ↦
        iSup_le fun hst ↦ ?_
      have hst' : |s - t| ≤ h := by
        rwa [Real.dist_eq] at hst
      have hle1 : |s - t| ≤ 1 := hst'.trans hh1
      have hσ_le : |σ s - σ t| ≤ L * √h := by
        calc
          |σ s - σ t| ≤ K * √|s - t| := hσ s t hle1
          _ ≤ |K| * √|s - t| :=
                mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg _)
          _ ≤ |K| * √h :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hst') (abs_nonneg K)
          _ ≤ (|K| + 1) * √h := by
                exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg K]) (Real.sqrt_nonneg h)
          _ = L * √h := by rfl
      calc
        edist (σ s) (σ t) = ENNReal.ofReal |σ s - σ t| := by
          rw [edist_dist, Real.dist_eq]
        _ ≤ ENNReal.ofReal (L * √h) := ENNReal.ofReal_le_ofReal hσ_le
    have hLsqrt_pos : 0 < L * √h := mul_pos hLpos (Real.sqrt_pos.mpr hh0)
    have hinv : (ENNReal.ofReal (L * √h))⁻¹ ≤ (modulusOfContinuityOn Set.univ σ h)⁻¹ :=
      (ENNReal.inv_le_inv).mpr hw
    refine (ENNReal.pow_le_pow_left hinv).trans' ?_
    rw [← ENNReal.ofReal_inv_of_pos hLsqrt_pos,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hLsqrt_pos.le)]
    have halg : ((L * √h)⁻¹) ^ 2 = L⁻¹ ^ 2 * h⁻¹ := by
      calc
        ((L * √h)⁻¹) ^ 2 = ((√h)⁻¹ * L⁻¹) ^ 2 := by rw [mul_inv_rev]
        _ = ((√h)⁻¹) ^ 2 * (L⁻¹) ^ 2 := by rw [mul_pow]
        _ = ((√h) ^ 2)⁻¹ * (L⁻¹) ^ 2 := by rw [inv_pow]
        _ = h⁻¹ * (L⁻¹) ^ 2 := by rw [Real.sq_sqrt hh0.le]
        _ = L⁻¹ ^ 2 * h⁻¹ := by ring
    rw [halg]
  have hleft : ∫⁻ h in Set.Ioc (0 : ℝ) δ, ENNReal.ofReal (L⁻¹ ^ 2 * h⁻¹) = ∞ := by
    have hcpos : 0 < L⁻¹ ^ 2 := pow_pos (inv_pos.mpr hLpos) 2
    have hsplit : ∀ h : ℝ, ENNReal.ofReal (L⁻¹ ^ 2 * h⁻¹) =
        ENNReal.ofReal (L⁻¹ ^ 2) * ENNReal.ofReal h⁻¹ := fun h ↦
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ L⁻¹ ^ 2)
    have hconst : ∫⁻ h in Set.Ioc (0 : ℝ) δ, ENNReal.ofReal (L⁻¹ ^ 2 * h⁻¹)
        = ENNReal.ofReal (L⁻¹ ^ 2) * ∫⁻ h in Set.Ioc (0 : ℝ) δ, ENNReal.ofReal h⁻¹ := by
      simp_rw [hsplit]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hconst, lintegral_ofReal_inv_eq_top hδpos]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne'
  have hmono : ∫⁻ h in Set.Ioc (0 : ℝ) δ, ENNReal.ofReal (L⁻¹ ^ 2 * h⁻¹) ≤
      ∫⁻ h in Set.Ioc (0 : ℝ) ε, (modulusOfContinuityOn Set.univ σ h)⁻¹ ^ 2 := by
    calc
      ∫⁻ h in Set.Ioc (0 : ℝ) δ, ENNReal.ofReal (L⁻¹ ^ 2 * h⁻¹)
          ≤ ∫⁻ h in Set.Ioc (0 : ℝ) δ, (modulusOfContinuityOn Set.univ σ h)⁻¹ ^ 2 := by
            refine setLIntegral_mono' measurableSet_Ioc fun h hh ↦ ?_
            exact hbound h hh
      _ ≤ ∫⁻ h in Set.Ioc (0 : ℝ) ε, (modulusOfContinuityOn Set.univ σ h)⁻¹ ^ 2 :=
            lintegral_mono_set (Set.Ioc_subset_Ioc_right hδleε)
  rw [hleft] at hmono
  exact top_le_iff.mp hmono

/-- Check of [kallenberg2021], formula (9) of Chapter 33: a Lipschitz continuous function satisfies
the divergence condition on its modulus of continuity, since `|x - y| ≤ √|x - y|` for `|x - y| ≤ 1`.
-/
theorem hasDivergentModulus_of_lipschitzWith {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ) :
    HasDivergentModulus σ := by
  refine hasDivergentModulus_of_abs_sub_le (K := (K : ℝ)) fun x y hxy ↦ ?_
  calc
    |σ x - σ y| = dist (σ x) (σ y) := (Real.dist_eq _ _).symm
    _ ≤ (K : ℝ) * dist x y := hσ.dist_le_mul x y
    _ = (K : ℝ) * |x - y| := by rw [Real.dist_eq]
    _ ≤ (K : ℝ) * √|x - y| :=
          mul_le_mul_of_nonneg_left (Real.le_sqrt_self_iff.mpr hxy) K.coe_nonneg

end Kallenberg.Internal.StochasticEquations
