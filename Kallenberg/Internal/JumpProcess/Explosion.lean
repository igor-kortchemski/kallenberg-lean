/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.Markov.PathKernel
public import Kallenberg.Internal.Markov.Recurrence
public import Kallenberg.Internal.Process.HewittSavage
public import Kallenberg.Internal.JumpProcess.Yaglom
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Auxiliary results ([kallenberg2021], 13.5)

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.EmbeddedChain`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-- The first moment of the unit exponential law is `1`. -/
private lemma lintegral_id_expMeasure_one :
    ∫⁻ x : ℝ, ENNReal.ofReal x ∂(expMeasure (1 : ℝ)) = 1 := by
  have hnn : 0 ≤ᵐ[expMeasure (1 : ℝ)] (fun x : ℝ ↦ x) := by
    filter_upwards [ae_nonneg_expMeasure 1] with x hx using hx
  rw [lintegral_eq_lintegral_meas_lt (expMeasure (1 : ℝ)) hnn measurable_id.aemeasurable]
  have h1 : ∀ t : ℝ, 0 < t →
      (expMeasure (1 : ℝ)) {a : ℝ | t < a} = ENNReal.ofReal (Real.exp (-t)) := by
    intro t ht
    rw [show {a : ℝ | t < a} = Set.Ioi t from rfl,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change ENNReal.ofReal ((expMeasure (1 : ℝ)).real (Set.Ioi t)) = ENNReal.ofReal (Real.exp (-t))
    rw [measureReal_Ioi_expMeasure one_pos ht.le]
    norm_num
  have h2 : (∫⁻ t : ℝ in Set.Ioi 0, (expMeasure (1 : ℝ)) {a : ℝ | t < a})
      = ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ h1 t ht
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
  · simpa only [neg_one_mul, IntegrableOn] using (exp_neg_integrableOn_Ioi (0 : ℝ) one_pos)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (Real.exp_pos (-t)).le

/-- The identity is integrable under the unit exponential law. -/
private lemma integrable_id_expMeasure_one :
    Integrable (fun x : ℝ ↦ x) (expMeasure (1 : ℝ)) := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h : (fun x : ℝ ↦ ‖x‖ₑ) =ᵐ[expMeasure (1 : ℝ)] fun x : ℝ ↦ ENNReal.ofReal x := by
    filter_upwards [ae_nonneg_expMeasure 1] with x hx
    rw [Real.enorm_eq_ofReal hx]
  rw [lintegral_congr_ae h, lintegral_id_expMeasure_one]
  exact ENNReal.one_lt_top

/-- The mean of the unit exponential law is `1`. -/
private lemma integral_id_expMeasure_one :
    ∫ x : ℝ, x ∂(expMeasure (1 : ℝ)) = 1 := by
  have hnn : 0 ≤ᵐ[expMeasure (1 : ℝ)] (fun x : ℝ ↦ x) := by
    filter_upwards [ae_nonneg_expMeasure 1] with x hx using hx
  have h := ofReal_integral_eq_lintegral_ofReal integrable_id_expMeasure_one hnn
  rw [lintegral_id_expMeasure_one] at h
  have h' : ENNReal.ofReal (∫ x : ℝ, x ∂(expMeasure (1 : ℝ))) = ENNReal.ofReal 1 := by
    rw [h, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) zero_le_one).1 h'

/-- The Laplace transform of a finite partial sum of independent centered exponentials. -/
private lemma integral_exp_neg_partialSum (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (N : ℕ) :
    ∫ g : ℕ → ℝ, Real.exp (-(∑ n ∈ Finset.range N, max (g n) 0 * b n))
      ∂(Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ))) =
    ∏ n ∈ Finset.range N, (1 / (1 + b n)) := by
  let I : Finset ℕ := Finset.range N
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ))
  let f : (I → ℝ) → ℝ := fun y ↦ ∏ i : I, Real.exp (-(max (y i) 0 * b i.1))
  have hf : Measurable f := by
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    fun_prop
  have h1 : (fun g : ℕ → ℝ ↦ f (Finset.restrict I g)) =
      fun g ↦ Real.exp (-(∑ n ∈ Finset.range N, max (g n) 0 * b n)) := by
    funext g
    simp only [f, Finset.restrict]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_coe_sort I (fun n ↦ -(max (g n) 0 * b n)), Finset.sum_neg_distrib]
  have h2 : ∫ g : ℕ → ℝ, f (Finset.restrict I g) ∂Q =
      ∫ y : I → ℝ, f y ∂(Measure.pi fun _ : I ↦ (expMeasure (1 : ℝ))) := by
    have hφ : AEMeasurable (Finset.restrict I) Q := (Finset.measurable_restrict I).aemeasurable
    have hfm : AEStronglyMeasurable f (Measure.map (Finset.restrict I) Q) := by
      rw [Measure.infinitePi_map_restrict]
      exact hf.aestronglyMeasurable
    have h := integral_map (μ := Q) (φ := Finset.restrict I) hφ (f := f) hfm
    rw [Measure.infinitePi_map_restrict] at h
    exact h.symm
  have h3 : ∫ y : I → ℝ, f y ∂(Measure.pi fun _ : I ↦ (expMeasure (1 : ℝ))) =
      ∏ i : I, ∫ x : ℝ, Real.exp (-(max x 0 * b i.1)) ∂(expMeasure (1 : ℝ)) := by
    have := integral_fintype_prod_eq_prod (μ := fun _ : I ↦ (expMeasure (1 : ℝ)))
      (fun (i : I) (x : ℝ) ↦ Real.exp (-(max x 0 * b i.1)))
    simpa only [f] using this
  have h4 : ∀ i : I, ∫ x : ℝ, Real.exp (-(max x 0 * b i.1)) ∂(expMeasure (1 : ℝ)) =
      1 / (1 + b i.1) := by
    intro i
    have hcongr : (fun x : ℝ ↦ Real.exp (-(max x 0 * b i.1))) =ᵐ[expMeasure (1 : ℝ)]
        fun x : ℝ ↦ Real.exp (-(b i.1 * x)) := by
      filter_upwards [ae_nonneg_expMeasure 1] with x hx
      rw [max_eq_left hx, mul_comm]
    rw [integral_congr_ae hcongr]
    exact integral_exp_neg_expMeasure one_pos (hb i.1)
  calc ∫ g : ℕ → ℝ, Real.exp (-(∑ n ∈ Finset.range N, max (g n) 0 * b n))
        ∂(Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ)))
      = ∫ g : ℕ → ℝ, f (Finset.restrict I g) ∂Q := by rw [h1]
    _ = ∫ y : I → ℝ, f y ∂(Measure.pi fun _ : I ↦ (expMeasure (1 : ℝ))) := h2
    _ = ∏ i : I, ∫ x : ℝ, Real.exp (-(max x 0 * b i.1)) ∂(expMeasure (1 : ℝ)) := h3
    _ = ∏ i : I, (1 / (1 + b i.1)) := Finset.prod_congr rfl fun i _ ↦ h4 i
    _ = ∏ n ∈ Finset.range N, (1 / (1 + b n)) := by
        simpa only [I] using (Finset.prod_coe_sort I (fun n ↦ 1 / (1 + b n)))

/-- The product of `(1 + b n)⁻¹` tends to zero when the series of `min (b n) 1` diverges. -/
private lemma tendsto_prod_inv_one_add (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hdiv : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, min (b n) 1) atTop atTop) :
    Tendsto (fun N ↦ ∏ n ∈ Finset.range N, (1 + b n)⁻¹) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, Real.log (1 + b n)) atTop atTop := by
    refine tendsto_atTop_mono' (l := atTop) (f₁ := fun N ↦ (2/3 : ℝ) * ∑ n ∈ Finset.range N, min (b n) 1)
      (f₂ := fun N ↦ ∑ n ∈ Finset.range N, Real.log (1 + b n)) ?_
      (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2/3) hdiv)
    filter_upwards with N
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have h1 := Real.le_log_one_add_of_nonneg (hb n)
    have h2 : (2 / 3) * min (b n) 1 ≤ 2 * b n / (b n + 2) := by
      rcases le_total (b n) 1 with hle | hle
      · rw [min_eq_left hle]
        have hden : 0 < b n + 2 := by linarith [hb n]
        rw [le_div_iff₀ hden]
        nlinarith [hb n, hle]
      · rw [min_eq_right hle]
        have hden : 0 < b n + 2 := by linarith
        rw [le_div_iff₀ hden]
        nlinarith [hle]
    linarith
  have hprod : ∀ N, (∏ n ∈ Finset.range N, (1 + b n)⁻¹) =
      Real.exp (-(∑ n ∈ Finset.range N, Real.log (1 + b n))) := by
    intro N
    calc ∏ n ∈ Finset.range N, (1 + b n)⁻¹
        = ∏ n ∈ Finset.range N, Real.exp (-Real.log (1 + b n)) := by
          refine Finset.prod_congr rfl fun n _ ↦ ?_
          rw [Real.exp_neg, Real.exp_log (by linarith [hb n])]
      _ = Real.exp (∑ n ∈ Finset.range N, -Real.log (1 + b n)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(∑ n ∈ Finset.range N, Real.log (1 + b n))) := by
          rw [Finset.sum_neg_distrib]
  have hneg : Tendsto (fun N ↦ -(∑ n ∈ Finset.range N, Real.log (1 + b n))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hlog
  have hlim : Tendsto (fun N ↦ Real.exp (-(∑ n ∈ Finset.range N, Real.log (1 + b n))))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hneg
  simpa only [hprod] using hlim

/-- Convergence direction: if the reciprocal-rate series is finite, the weighted
exponential sum is almost surely finite. -/
private lemma ae_tsum_lt_top_of_tsum_ne_top (β : ℕ → ℝ≥0∞) (hβ : ∑' n, β n ≠ ∞) :
    ∀ᵐ g ∂(Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ))),
      ∑' n, ENNReal.ofReal (g n) * β n < ∞ := by
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ))
  have hF_meas : ∀ n, Measurable (fun g : ℕ → ℝ ↦ ENNReal.ofReal (g n) * β n) :=
    fun n ↦ ((measurable_pi_apply n).ennreal_ofReal).mul measurable_const
  have hlin : ∫⁻ g, (∑' n, ENNReal.ofReal (g n) * β n) ∂Q = ∑' n, β n := by
    calc ∫⁻ g, (∑' n, ENNReal.ofReal (g n) * β n) ∂Q
        = ∑' n, ∫⁻ g, ENNReal.ofReal (g n) * β n ∂Q := by
          rw [lintegral_tsum fun n ↦ (hF_meas n).aemeasurable]
      _ = ∑' n, (∫⁻ g, ENNReal.ofReal (g n) ∂Q) * β n := by
          refine tsum_congr fun n ↦ ?_
          rw [lintegral_mul_const'' (β n) ((measurable_pi_apply n).ennreal_ofReal.aemeasurable)]
      _ = ∑' n, β n := by
          refine tsum_congr fun n ↦ ?_
          have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ (expMeasure (1 : ℝ))) n
          have hcomp : ∫⁻ g : ℕ → ℝ, ENNReal.ofReal (g n) ∂Q =
              ∫⁻ x : ℝ, ENNReal.ofReal x ∂(expMeasure (1 : ℝ)) := by
            rw [← hmap]
            exact (lintegral_map measurable_id.ennreal_ofReal (measurable_pi_apply n)).symm
          rw [hcomp, lintegral_id_expMeasure_one, one_mul]
  have hne : ∫⁻ g, (∑' n, ENNReal.ofReal (g n) * β n) ∂Q ≠ ∞ := by
    rw [hlin]; exact hβ
  exact ae_lt_top (Measurable.tsum hF_meas) hne

/-- Under the infinite product of unit exponential laws, each coordinate is almost surely positive.
-/
private lemma ae_pos_eval_infinitePi (n : ℕ) :
    ∀ᵐ g ∂(Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ))), 0 < g n := by
  have hpos : ∀ᵐ x ∂(expMeasure (1 : ℝ)), 0 < x := by
    rw [ae_iff]
    have hcompl : {x : ℝ | ¬ 0 < x} = (Set.Ioi 0)ᶜ := by ext x; simp
    rw [hcompl, measure_compl measurableSet_Ioi (measure_ne_top _ _)]
    have h1 : (expMeasure (1 : ℝ)) (Set.Ioi 0) = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      change ENNReal.ofReal ((expMeasure (1 : ℝ)).real (Set.Ioi 0)) = 1
      rw [measureReal_Ioi_expMeasure one_pos le_rfl]
      norm_num
    rw [h1, measure_univ, tsub_self]
  have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ (expMeasure (1 : ℝ))) n
  have hpos' : ∀ᵐ x ∂((Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ))).map
      (fun g : ℕ → ℝ ↦ g n)), 0 < x := by
    rwa [hmap]
  exact ae_of_ae_map (measurable_pi_apply n).aemeasurable hpos'

/-- `min (β n) 1` is the `ofReal` of the real `min ((β n).toReal) 1`. -/
private lemma min_ennreal_one_eq (b : ℝ) :
    min (ENNReal.ofReal b) 1 = ENNReal.ofReal (min b 1) := by
  rcases le_total b 1 with h | h
  · rw [min_eq_left h, min_eq_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
  · rw [min_eq_right h, min_eq_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h),
      ENNReal.ofReal_one]

/-- If all terms `β n` are finite and their sum is infinite, then the sum of `min (β n) 1` is
infinite. -/
private lemma tsum_min_one_eq_top_of_tsum_eq_top (β : ℕ → ℝ≥0∞) (hfin : ∀ n, β n ≠ ∞)
    (hβ : ∑' n, β n = ∞) : ∑' n, min (β n) 1 = ∞ := by
  by_contra hmin
  let A : Set ℕ := {n | 1 < β n}
  have hAfin : A.Finite := by
    by_contra hAinf
    have hinf : Infinite ↥A := Set.infinite_coe_iff.mpr hAinf
    have hle : ∑' n : ↥A, (1 : ℝ≥0∞) ≤ ∑' n : ↥A, min (β n.1) 1 := by
      refine ENNReal.tsum_le_tsum fun n ↦ ?_
      exact le_min (le_of_lt n.2) le_rfl
    have htop : ∑' n : ↥A, min (β n.1) 1 = ∞ := by
      have hconst : ∑' _ : ↥A, (1 : ℝ≥0∞) = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
      rw [hconst] at hle
      exact le_antisymm le_top hle
    have hle2 : ∑' n : ↥A, min (β n.1) 1 ≤ ∑' n, min (β n) 1 := by
      rw [show (∑' n : ↥A, min (β n.1) 1) = ∑' n, A.indicator (fun k ↦ min (β k) 1) n from
        tsum_subtype A (fun k ↦ min (β k) 1)]
      refine ENNReal.tsum_le_tsum fun n ↦ ?_
      by_cases hn : n ∈ A
      · simp [Set.indicator_of_mem hn]
      · simp [Set.indicator_of_notMem hn]
    have htot : ∑' n, min (β n) 1 = ∞ := le_antisymm le_top (by rw [htop] at hle2; exact hle2)
    exact hmin htot
  let s : Finset ℕ := hAfin.toFinset
  have hnotA : ∀ n ∉ s, n ∉ A := fun n hn hnA ↦ hn (hAfin.mem_toFinset.mpr hnA)
  have hcompl : ∑' n : ↥(s : Set ℕ)ᶜ, β n = ∑' n : ↥(s : Set ℕ)ᶜ, min (β n) 1 := by
    refine tsum_congr fun n ↦ ?_
    have hn_not_s : n.1 ∉ s := by
      simpa only [Finset.mem_coe, Set.mem_compl_iff] using n.2
    have hnA : n.1 ∉ A := hnotA n.1 hn_not_s
    have hle : β n.1 ≤ 1 := le_of_not_gt hnA
    exact (min_eq_left hle).symm
  have hle_total : ∑' n : ↥(s : Set ℕ)ᶜ, min (β n) 1 ≤ ∑' n, min (β n) 1 := by
    rw [show (∑' n : ↥(s : Set ℕ)ᶜ, min (β n) 1) =
      ∑' n, (s : Set ℕ)ᶜ.indicator (fun k ↦ min (β k) 1) n from
      tsum_subtype (s : Set ℕ)ᶜ (fun k ↦ min (β k) 1)]
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    by_cases hn : n ∈ (s : Set ℕ)
    · rw [Set.indicator_of_notMem (by simpa using hn)]
      exact zero_le
    · rw [Set.indicator_of_mem (by simpa using hn)]
  have hfin_s : ∑ n ∈ s, β n ≠ ∞ := by
    refine ne_of_lt ?_
    exact ENNReal.sum_lt_top.mpr fun n _ ↦ lt_top_iff_ne_top.mpr (hfin n)
  have hsplit := ENNReal.sum_add_tsum_compl s β
  rw [hcompl, hβ] at hsplit
  have hsum_lt : ∑ n ∈ s, β n + ∑' n : ↥(s : Set ℕ)ᶜ, min (β n) 1 < ∞ := by
    have h1 : ∑' n : ↥(s : Set ℕ)ᶜ, min (β n) 1 < ∞ :=
      lt_of_le_of_lt hle_total (lt_top_iff_ne_top.mpr hmin)
    exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin_s, h1⟩
  exact hsum_lt.ne hsplit

/-- Divergence direction: if the reciprocal-rate series is infinite, the weighted
exponential sum is almost surely infinite. -/
private lemma ae_tsum_eq_top_of_tsum_eq_top (β : ℕ → ℝ≥0∞) (hβ : ∑' n, β n = ∞) :
    ∀ᵐ g ∂(Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ))),
      ∑' n, ENNReal.ofReal (g n) * β n = ∞ := by
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ))
  let F : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n g ↦ ENNReal.ofReal (g n) * β n
  by_cases hinf : ∃ n, β n = ∞
  · obtain ⟨n₀, hn₀⟩ := hinf
    filter_upwards [ae_pos_eval_infinitePi n₀] with g hg
    have hterm : F n₀ g = ∞ := by
      simp only [F, hn₀]
      exact ENNReal.mul_top (ENNReal.ofReal_pos.2 hg).ne'
    exact ENNReal.tsum_eq_top_of_eq_top ⟨n₀, hterm⟩
  · have hfin : ∀ n, β n ≠ ∞ := fun n hn ↦ hinf ⟨n, hn⟩
    let b : ℕ → ℝ := fun n ↦ (β n).toReal
    have hb : ∀ n, 0 ≤ b n := fun n ↦ ENNReal.toReal_nonneg
    have hβb : ∀ n, β n = ENNReal.ofReal (b n) := fun n ↦ (ENNReal.ofReal_toReal (hfin n)).symm
    have hmin_top : ∑' n, min (β n) 1 = ∞ :=
      tsum_min_one_eq_top_of_tsum_eq_top β hfin hβ
    have hdiv : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, min (b n) 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro r
      obtain ⟨M, hM⟩ := exists_nat_gt r
      have htop : (⨆ N : ℕ, ∑ n ∈ Finset.range N, min (β n) 1) = ∞ := by
        rw [← ENNReal.tsum_eq_iSup_nat]
        exact hmin_top
      obtain ⟨N, hN⟩ := (iSup_eq_top.mp htop) (M : ℝ≥0∞) (by simp)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hmin_eq : ∀ k, min (β k) 1 = ENNReal.ofReal (min (b k) 1) := by
        intro k
        rw [hβb k, min_ennreal_one_eq]
      have hsum_eq : ∑ k ∈ Finset.range N, min (β k) 1 =
          ENNReal.ofReal (∑ k ∈ Finset.range N, min (b k) 1) := by
        rw [Finset.sum_congr rfl fun k _ ↦ hmin_eq k,
          ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ le_min (hb k) zero_le_one)]
      have hMN : ENNReal.ofReal (M : ℝ) <
          ENNReal.ofReal (∑ k ∈ Finset.range N, min (b k) 1) := by
        simpa only [ENNReal.ofReal_natCast, hsum_eq] using hN
      have hMN' : (M : ℝ) < ∑ k ∈ Finset.range N, min (b k) 1 :=
        ((ENNReal.ofReal_lt_ofReal_iff' (p := (M : ℝ))
          (q := ∑ k ∈ Finset.range N, min (b k) 1)).1 hMN).1
      have hle : ∑ k ∈ Finset.range N, min (b k) 1 ≤ ∑ k ∈ Finset.range n, min (b k) 1 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) ?_
        intro k _ _; exact le_min (hb k) zero_le_one
      linarith
    let Y : ℕ → (ℕ → ℝ) → ℝ := fun n g ↦ max (g n) 0 * b n
    have hY_meas : ∀ n, Measurable (fun g : ℕ → ℝ ↦ Y n g) := fun n ↦
      ((measurable_pi_apply n).max measurable_const).mul measurable_const
    have hmax_ofReal : ∀ x : ℝ, ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
      intro x
      rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx]
      · rw [max_eq_left hx]
    have hF_eq : ∀ n g, F n g = ENNReal.ofReal (Y n g) := by
      intro n g
      simp only [F, Y]
      rw [hβb n, ENNReal.ofReal_mul' (hb n), hmax_ofReal]
    have hY_ae : ∀ᵐ g ∂Q, ∑' n, ENNReal.ofReal (Y n g) = ∞ := by
      by_contra hnot
      let S : (ℕ → ℝ) → ℝ≥0∞ := fun g ↦ ∑' n, ENNReal.ofReal (Y n g)
      have hS_meas : Measurable S := Measurable.tsum (fun n ↦ (hY_meas n).ennreal_ofReal)
      have hpos_measure : Q {g | S g ≠ ∞} ≠ 0 := by
        intro h0
        apply hnot
        rw [ae_iff]
        simpa only [ne_eq] using h0
      have hcover : {g | S g ≠ ∞} ⊆ ⋃ M : ℕ, {g | S g < (M : ℝ≥0∞)} := by
        intro g hg
        have hlt : S g < ∞ := lt_top_iff_ne_top.mpr hg
        obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hlt.ne
        exact Set.mem_iUnion.mpr ⟨M, hM⟩
      have hex : ∃ M : ℕ, Q {g | S g < (M : ℝ≥0∞)} ≠ 0 := by
        by_contra hall
        have hall' : ∀ M : ℕ, Q {g | S g < (M : ℝ≥0∞)} = 0 :=
          fun M ↦ by by_contra hM; exact hall ⟨M, hM⟩
        have hnull : Q (⋃ M : ℕ, {g | S g < (M : ℝ≥0∞)}) = 0 :=
          measure_iUnion_null hall'
        have hle : Q {g | S g ≠ ∞} ≤ Q (⋃ M : ℕ, {g | S g < (M : ℝ≥0∞)}) :=
          measure_mono hcover
        exact hpos_measure (le_zero_iff.mp (hle.trans hnull.le))
      obtain ⟨M, hM⟩ := hex
      let A : Set (ℕ → ℝ) := {g | S g < (M : ℝ≥0∞)}
      have hA_meas : MeasurableSet A := measurableSet_lt hS_meas measurable_const
      have hM_real : 0 < Q.real A := by
        have hne : Q.real A ≠ 0 := fun hzero ↦
          hM ((measureReal_eq_zero_iff (measure_ne_top Q A)).mp hzero)
        exact lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      have hlower : ∀ N, Q.real A * Real.exp (-(M : ℝ)) ≤
          ∫ g, Real.exp (-(∑ n ∈ Finset.range N, Y n g)) ∂Q := by
        intro N
        let T : (ℕ → ℝ) → ℝ := fun g ↦ ∑ n ∈ Finset.range N, Y n g
        have hT_nonneg : ∀ g, 0 ≤ T g := fun g ↦
          Finset.sum_nonneg fun n _ ↦ mul_nonneg (le_max_right _ _) (hb n)
        have hT_meas : Measurable T := by
          refine Finset.measurable_sum _ fun n _ ↦ hY_meas n
        have h_int_left : Integrable (fun g : ℕ → ℝ ↦ Real.exp (-(T g))) Q := by
          refine Integrable.of_mem_Icc 0 1 ?_ ?_
          · exact (Real.continuous_exp.measurable.comp hT_meas.neg).aemeasurable
          · filter_upwards with g
            exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hT_nonneg g))⟩
        have h_int_const : Integrable (fun _ : ℕ → ℝ ↦ Real.exp (-(M : ℝ))) Q :=
          integrable_const _
        have hmono : (∫ g in A, Real.exp (-(M : ℝ)) ∂Q) ≤
            ∫ g in A, Real.exp (-(T g)) ∂Q := by
          refine setIntegral_mono_on h_int_const.integrableOn h_int_left.integrableOn hA_meas fun g hg ↦ ?_
          have hTlt : T g < (M : ℝ) := by
            have hsum_eq : ∑ n ∈ Finset.range N, ENNReal.ofReal (Y n g) = ENNReal.ofReal (T g) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ mul_nonneg (le_max_right _ _) (hb n))]
            have hleS : ENNReal.ofReal (T g) ≤ S g := by
              rw [← hsum_eq]
              exact ENNReal.sum_le_tsum (Finset.range N)
            have hltM : ENNReal.ofReal (T g) < ENNReal.ofReal (M : ℝ) := by
              calc ENNReal.ofReal (T g) ≤ S g := hleS
                _ < (M : ℝ≥0∞) := hg
                _ = ENNReal.ofReal (M : ℝ) := by simp
            exact ((ENNReal.ofReal_lt_ofReal_iff' (p := T g) (q := (M : ℝ))).1 hltM).1
          exact Real.exp_le_exp.mpr (neg_le_neg hTlt.le)
        have hset : (∫ g in A, Real.exp (-(M : ℝ)) ∂Q) = Q.real A * Real.exp (-(M : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul]
        have hle_int : (∫ g in A, Real.exp (-(T g)) ∂Q) ≤
            ∫ g, Real.exp (-(T g)) ∂Q :=
          setIntegral_le_integral h_int_left
            (ae_of_all _ fun g ↦ (Real.exp_pos (-(T g))).le)
        rw [← hset]
        exact hmono.trans hle_int
      have hlim : Tendsto (fun N ↦ ∏ n ∈ Finset.range N, (1 / (1 + b n))) atTop (𝓝 0) := by
        simpa only [one_div] using tendsto_prod_inv_one_add b hb hdiv
      have hc : 0 < Q.real A * Real.exp (-(M : ℝ)) := mul_pos hM_real (Real.exp_pos _)
      have hfreq : ∀ᶠ N in atTop,
          (∏ n ∈ Finset.range N, (1 / (1 + b n))) < Q.real A * Real.exp (-(M : ℝ)) :=
        (tendsto_order.1 hlim).2 _ hc
      obtain ⟨N, hN⟩ := hfreq.exists
      have hlow := hlower N
      have heq : ∫ g, Real.exp (-(∑ n ∈ Finset.range N, Y n g)) ∂Q =
          ∏ n ∈ Finset.range N, (1 / (1 + b n)) := integral_exp_neg_partialSum b hb N
      rw [heq] at hlow
      linarith
    filter_upwards [hY_ae] with g hg
    calc ∑' n, F n g = ∑' n, ENNReal.ofReal (Y n g) := tsum_congr fun n ↦ hF_eq n g
      _ = ∞ := hg

/-- Combining both directions for the weighted exponential sum. -/
lemma ae_exp_tsum_eq_top_iff (β : ℕ → ℝ≥0∞) :
    ∀ᵐ g ∂(Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ))),
      (∑' n, ENNReal.ofReal (g n) * β n = ∞) ↔ (∑' n, β n = ∞) := by
  by_cases h : ∑' n, β n = ∞
  · filter_upwards [ae_tsum_eq_top_of_tsum_eq_top β h] with g hg
    exact ⟨fun _ ↦ h, fun _ ↦ hg⟩
  · filter_upwards [ae_tsum_lt_top_of_tsum_ne_top β h] with g hg
    exact ⟨fun hF ↦ absurd hF hg.ne, fun hB ↦ absurd hB h⟩

/-- Partial sums in `ℝ≥0∞` tend to infinity iff the series is infinite. -/
private lemma tendsto_sum_range_nhds_top_iff (f : ℕ → ℝ≥0∞) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, f k) atTop (𝓝 ∞) ↔ ∑' k, f k = ∞ := by
  constructor
  · intro h
    rw [ENNReal.tsum_eq_iSup_nat, iSup_eq_top]
    intro a ha
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt ha.ne
    have hfreq := (ENNReal.tendsto_nhds_top_iff_nat.1 h) M
    obtain ⟨N, hN⟩ := hfreq.exists
    exact ⟨N, lt_trans hM hN⟩
  · intro h
    refine ENNReal.tendsto_nhds_top fun M ↦ ?_
    rw [ENNReal.tsum_eq_iSup_nat] at h
    obtain ⟨N, hN⟩ := (iSup_eq_top.mp h) (M : ℝ≥0∞) (by simp)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun k _ _ ↦ zero_le)

/-- The holding sums tend to infinity iff the series of inverse rates weighted by the clocks is
infinite. -/
private lemma tendsto_holdingSum_iff_tsum_div_eq_top
    {S : Type*} [MeasurableSpace S] (α : Kernel S S) (y : ℕ → S) (g : ℕ → ℝ) :
    Tendsto (holdingSum α y g) atTop (𝓝 ∞) ↔
      ∑' n, ENNReal.ofReal (g n) / α (y n) Set.univ = ∞ := by
  rw [show holdingSum α y g = fun n ↦
    ∑ k ∈ Finset.range n, ENNReal.ofReal (g k) / α (y k) Set.univ from rfl]
  exact tendsto_sum_range_nhds_top_iff _

/-- The joint law of a chain with its clocks is `chainClockLaw`. -/
theorem map_chain_clocks_eq {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ} (h : IsChainWithClocks α.jumpKernel Y γ P) :
    P.map (fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)) = chainClockLaw α (P.map (Y 0)) := by
  have hY : P.map (fun ω n ↦ Y n ω) = (P.map (Y 0)).bind α.jumpKernel.pathKernel :=
    Kallenberg.Internal.Markov.map_path_eq_bind_pathKernel (κ := α.jumpKernel) h.chain
  have hγ : P.map (fun ω n ↦ γ n ω) = Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1) :=
    Kallenberg.Internal.Process.map_seq_eq_infinitePi h.measurable_clock h.iIndepFun_clock
      (fun n ↦ (h.hasLaw_clock n).map_eq)
  have hYmeas : Measurable fun ω n ↦ Y n ω := measurable_pi_iff.2 h.measurable_chain
  have hγmeas : Measurable fun ω n ↦ γ n ω := measurable_pi_iff.2 h.measurable_clock
  have hprod : P.map (fun ω ↦ (fun n ↦ Y n ω, fun n ↦ γ n ω)) =
      (P.map (fun ω n ↦ Y n ω)).prod (P.map (fun ω n ↦ γ n ω)) :=
    h.indepFun.symm.map_prod_eq_prod_map_map hYmeas.aemeasurable hγmeas.aemeasurable
  rw [hprod, hY, hγ, chainClockLaw]

/-- [kallenberg2021], Proposition 13.5: almost surely, the holding sums tend to infinity iff the
series of inverse rates diverges. -/
theorem tendsto_holdingSum_iff {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ}
    (hfin : α.IsPointwiseFinite)
    (hY : IsChainWithClocks α.jumpKernel Y γ P) :
    ∀ᵐ ω ∂P, Tendsto (holdingSum α (fun k ↦ Y k ω) fun k ↦ γ k ω) atTop (𝓝 ∞) ↔
      ∑' n, (α (Y n ω) Set.univ)⁻¹ = ∞ := by
  have _ := hfin
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ (expMeasure (1 : ℝ))
  let b : Ω → (ℕ → S) × (ℕ → ℝ) := fun ω ↦ ((fun n ↦ Y n ω), (fun n ↦ γ n ω))
  have hb_meas : Measurable b :=
    (measurable_pi_iff.2 hY.measurable_chain).prodMk (measurable_pi_iff.2 hY.measurable_clock)
  let PropPair : (ℕ → S) × (ℕ → ℝ) → Prop := fun p ↦
    Tendsto (holdingSum α p.1 p.2) atTop (𝓝 ∞) ↔ ∑' n, (α (p.1 n) Set.univ)⁻¹ = ∞
  change ∀ᵐ ω ∂P, PropPair (b ω)
  refine MeasureTheory.ae_of_ae_map (f := b) (p := PropPair) hb_meas.aemeasurable ?_
  rw [map_chain_clocks_eq hY, chainClockLaw]
  let μpath : Measure (ℕ → S) := (P.map (Y 0)).bind α.jumpKernel.pathKernel
  have hterm_meas : ∀ n, Measurable (fun p : (ℕ → S) × (ℕ → ℝ) ↦
      ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ) := by
    intro n
    have h1 : Measurable (fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    have h2 : Measurable (fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.2 n) :=
      (measurable_pi_apply n).comp measurable_snd
    exact (h2.ennreal_ofReal).div ((α.measurable_coe MeasurableSet.univ).comp h1)
  have hbeta_meas : ∀ n, Measurable (fun p : (ℕ → S) × (ℕ → ℝ) ↦
      (α (p.1 n) Set.univ)⁻¹) := by
    intro n
    have h1 : Measurable (fun p : (ℕ → S) × (ℕ → ℝ) ↦ p.1 n) :=
      (measurable_pi_apply n).comp measurable_fst
    exact ((α.measurable_coe MeasurableSet.univ).comp h1).inv
  have hA_meas : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) |
      ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞} :=
    (Measurable.tsum hterm_meas) (measurableSet_singleton ∞)
  have hB_meas : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) |
      ∑' n, (α (p.1 n) Set.univ)⁻¹ = ∞} :=
    (Measurable.tsum hbeta_meas) (measurableSet_singleton ∞)
  have hR_meas : MeasurableSet {p : (ℕ → S) × (ℕ → ℝ) |
      (∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) ↔
        (∑' n, (α (p.1 n) Set.univ)⁻¹ = ∞)} := by
    have hset : {p : (ℕ → S) × (ℕ → ℝ) |
        (∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) ↔
          (∑' n, (α (p.1 n) Set.univ)⁻¹ = ∞)} =
        ({p | ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞} ∩
          {p | ∑' n, (α (p.1 n) Set.univ)⁻¹ = ∞}) ∪
        ({p | ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞}ᶜ ∩
          {p | ∑' n, (α (p.1 n) Set.univ)⁻¹ = ∞}ᶜ) := by
      ext p
      by_cases h1 : ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞ <;>
        by_cases h2 : ∑' n, (α (p.1 n) Set.univ)⁻¹ = ∞ <;> simp [h1, h2]
    rw [hset]
    exact (hA_meas.inter hB_meas).union (hA_meas.compl.inter hB_meas.compl)
  have hR : ∀ᵐ p ∂(μpath.prod Q),
      (∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞) ↔
        (∑' n, (α (p.1 n) Set.univ)⁻¹ = ∞) := by
    rw [Measure.ae_prod_iff_ae_ae hR_meas]
    filter_upwards with y
    filter_upwards [ae_exp_tsum_eq_top_iff (fun n ↦ (α (y n) Set.univ)⁻¹)] with g hg
    simpa only [ENNReal.div_eq_inv_mul, mul_comm] using hg
  filter_upwards [hR] with p hp
  exact (tendsto_holdingSum_iff_tsum_div_eq_top α p.1 p.2).trans hp

/-- [kallenberg2021], Proposition 13.5, last assertion: if the initial state `x` is recurrent for
the chain, then the holding sums tend to infinity almost surely. -/
theorem tendsto_holdingSum_of_isRecurrentState {S : Type*} [MeasurableSpace S] {α : Kernel S S}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → S} {γ : ℕ → Ω → ℝ}
    (hfin : α.IsPointwiseFinite)
    (hY : IsChainWithClocks α.jumpKernel Y γ P) {x : S} (hxm : MeasurableSet {x})
    (h0 : P.map (Y 0) = Measure.dirac x)
    (hx : α.jumpKernel.IsRecurrentState x) :
    ∀ᵐ ω ∂P, Tendsto (holdingSum α (fun k ↦ Y k ω) fun k ↦ γ k ω) atTop (𝓝 ∞) := by
  have hYmeas : Measurable (fun ω n ↦ Y n ω) := measurable_pi_iff.2 hY.measurable_chain
  have hpath : P.map (fun ω n ↦ Y n ω) = α.jumpKernel.pathKernel x := by
    rw [Kallenberg.Internal.Markov.map_path_eq_bind_pathKernel (κ := α.jumpKernel) hY.chain, h0,
      Measure.dirac_bind (Kernel.measurable _)]
  have hocc_path : ∀ᵐ w ∂(α.jumpKernel.pathKernel x), occupation x w = ⊤ :=
    (Kallenberg.Internal.Markov.isRecurrentState_iff_ae (α.jumpKernel) hxm).1 hx
  have hocc : ∀ᵐ ω ∂P, occupation x (fun k ↦ Y k ω) = ⊤ := by
    refine MeasureTheory.ae_of_ae_map (μ := P) (f := fun ω n ↦ Y n ω)
      (p := fun w ↦ occupation x w = ⊤) hYmeas.aemeasurable ?_
    rwa [hpath]
  have hsum_of_occ : ∀ y : ℕ → S, occupation x y = ⊤ →
      ∑' n, (α (y n) Set.univ)⁻¹ = ∞ := by
    intro y hy
    have hc : (α x Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ne_of_lt (hfin x))
    let A : Set ℕ := {n : ℕ | 1 ≤ n ∧ y n = x}
    have hA : Infinite ↥A := by
      rw [Set.infinite_coe_iff, ← Set.encard_eq_top_iff]
      exact hy
    have hconst : ∑' _ : ↥A, (α x Set.univ)⁻¹ = ∞ :=
      ENNReal.tsum_const_eq_top_of_ne_zero hc
    have hle : ∑' n : ↥A, (α (y n.1) Set.univ)⁻¹ ≤ ∑' n : ℕ, (α (y n) Set.univ)⁻¹ := by
      rw [show (∑' n : ↥A, (α (y n.1) Set.univ)⁻¹) =
          ∑' n, A.indicator (fun k ↦ (α (y k) Set.univ)⁻¹) n from
        tsum_subtype A (fun k ↦ (α (y k) Set.univ)⁻¹)]
      refine ENNReal.tsum_le_tsum fun n ↦ ?_
      by_cases hn : n ∈ A
      · rw [Set.indicator_of_mem hn]
      · rw [Set.indicator_of_notMem hn]; exact zero_le
    have hEq : ∑' n : ↥A, (α (y n.1) Set.univ)⁻¹ = ∑' _ : ↥A, (α x Set.univ)⁻¹ := by
      refine tsum_congr fun n ↦ ?_
      rw [n.2.2]
    rw [hEq, hconst] at hle
    exact le_antisymm le_top hle
  have hsum_ae : ∀ᵐ ω ∂P, ∑' n, (α (Y n ω) Set.univ)⁻¹ = ∞ := by
    filter_upwards [hocc] with ω hω
    exact hsum_of_occ (fun n ↦ Y n ω) hω
  have hiff := tendsto_holdingSum_iff hfin hY
  filter_upwards [hiff, hsum_ae] with ω hω hωsum
  exact hω.mpr hωsum

end Kallenberg.Internal.JumpProcess
