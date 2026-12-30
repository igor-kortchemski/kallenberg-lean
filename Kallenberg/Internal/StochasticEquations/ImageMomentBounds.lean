/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
public import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
public import Kallenberg.StochasticCalculus.Inequalities
public import Kallenberg.StochasticCalculus.LocalMartingales
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.StoppedProcess
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! # The moment estimate for the images of two processes

Used for the statements of `Kallenberg.StochasticEquations.StrongSolutions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

open ContinuousMap

/-! ### The running norm of a continuous path -/

namespace ContinuousMap

section RunningNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- The running norm of a continuous path is finite at every finite time. -/
theorem runningNorm_lt_top (x : C(ℝ≥0, E)) (t : ℝ≥0) : x.runningNorm t < ⊤ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ≥0) t)
    x.continuous.continuousOn
  refine lt_of_le_of_lt (iSup₂_le fun s hs => ?_) (ENNReal.ofReal_lt_top (r := max C 0))
  have hbound : ‖x s‖ ≤ max C 0 := (hC s ⟨zero_le, hs⟩).trans (le_max_left _ _)
  have hbound' : ‖x s‖ ≤ ‖(max C 0 : ℝ)‖ := by
    rw [Real.norm_of_nonneg (le_max_right C 0)]
    exact hbound
  calc ‖x s‖ₑ ≤ ‖(max C 0 : ℝ)‖ₑ := enorm_le_iff_norm_le.mpr hbound'
    _ = ENNReal.ofReal (max C 0) := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (le_max_right C 0)]

/-- The running norm of a continuous path is nondecreasing in time. -/
theorem runningNorm_mono (x : C(ℝ≥0, E)) : Monotone fun t : ℝ≥0 => x.runningNorm t := by
  intro s t hst
  refine iSup₂_le fun u hu => ?_
  exact le_iSup₂_of_le u (hu.trans hst) le_rfl

/-- The running norm of a continuous path is continuous in time. -/
theorem continuous_runningNorm (x : C(ℝ≥0, E)) :
    Continuous fun t : ℝ≥0 => x.runningNorm t := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hg : Continuous fun s : ℝ≥0 => ‖x s‖ₑ := x.continuous.enorm
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have ha_ne_top : a ≠ ⊤ := ne_top_of_lt (lt_trans ha (x.runningNorm_lt_top t₀))
    have hlt : a < ⨆ s : ℝ≥0, ⨆ (_ : s ≤ t₀), ‖x s‖ₑ := by simpa only [runningNorm] using ha
    obtain ⟨s₀, hs₀⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hs₀le, has₀⟩ := lt_iSup_iff.mp hs₀
    rcases lt_or_eq_of_le hs₀le with hlt_s₀ | heq_s₀
    · filter_upwards [Ioi_mem_nhds hlt_s₀] with t ht
      exact has₀.trans_le (le_iSup₂_of_le (f := fun s (_ : s ≤ t) => ‖x s‖ₑ) s₀ ht.le le_rfl)
    · have has₀' : a < ‖x t₀‖ₑ := by simpa [heq_s₀] using has₀
      have hmem : {t : ℝ≥0 | a < ‖x t‖ₑ} ∈ 𝓝 t₀ :=
        (hg.continuousAt).eventually (lt_mem_nhds has₀')
      filter_upwards [hmem] with t ht
      exact ht.trans_le (le_iSup₂_of_le (f := fun s (_ : s ≤ t) => ‖x s‖ₑ) t le_rfl le_rfl)
  · intro b hb
    by_cases hb_top : b = ⊤
    · subst b
      exact Eventually.of_forall fun t => x.runningNorm_lt_top t
    have hG_lt_b : x.runningNorm t₀ < b := hb
    obtain ⟨c, hc1, hc2⟩ := exists_between hG_lt_b
    have hgt_c : ‖x t₀‖ₑ < c :=
      (le_iSup₂_of_le (f := fun s (_ : s ≤ t₀) => ‖x s‖ₑ) t₀ le_rfl le_rfl).trans_lt hc1
    have hmem : {s : ℝ≥0 | ‖x s‖ₑ < c} ∈ 𝓝 t₀ :=
      (hg.continuousAt).eventually (gt_mem_nhds hgt_c)
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hmem
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
    have ht_dist : dist t t₀ < δ := by simpa [Metric.mem_ball] using ht
    refine lt_of_le_of_lt ?_ hc2
    by_cases htt : t ≤ t₀
    · exact (x.runningNorm_mono htt).trans hc1.le
    · have ht_gt : t₀ < t := lt_of_not_ge htt
      refine iSup₂_le fun s hs => ?_
      by_cases hst : s ≤ t₀
      · exact (le_iSup₂_of_le (f := fun u (_ : u ≤ t₀) => ‖x u‖ₑ) s hst le_rfl).trans hc1.le
      · have hs_gt : t₀ < s := lt_of_not_ge hst
        have hdist : dist s t₀ < δ := by
          rw [NNReal.dist_eq] at ht_dist ⊢
          have hs_coe : (t₀ : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs_gt.le
          have ht_coe : (t₀ : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht_gt.le
          rw [abs_of_nonneg (by linarith : 0 ≤ (t : ℝ) - (t₀ : ℝ))] at ht_dist
          rw [abs_of_nonneg (by linarith : 0 ≤ (s : ℝ) - (t₀ : ℝ))]
          have hcoes : ((s : ℝ) - (t₀ : ℝ)) ≤ ((t : ℝ) - (t₀ : ℝ)) := by
            exact sub_le_sub_right (NNReal.coe_le_coe.2 hs) _
          exact lt_of_le_of_lt hcoes ht_dist
        exact (hδsub (by simpa [Metric.mem_ball] using hdist)).le

/-- Rational approximation of the running norm of a continuous path. -/
theorem runningNorm_eq_iSup_rat (x : C(ℝ≥0, E)) (t : ℝ≥0) :
    x.runningNorm t =
      ⨆ q : ℚ≥0, if (q : ℝ≥0) ≤ t then ‖x (q : ℝ≥0)‖ₑ else 0 := by
  have hle : ∀ s : ℝ≥0, s ≤ t →
      ‖x s‖ₑ ≤ ⨆ q : ℚ≥0, if (q : ℝ≥0) ≤ t then ‖x (q : ℝ≥0)‖ₑ else 0 := by
    intro s hst
    refine le_of_forall_lt fun a ha => ?_
    have hmem : {u : ℝ≥0 | a < ‖x u‖ₑ} ∈ 𝓝 s :=
      (x.continuous.enorm.continuousAt).eventually (lt_mem_nhds ha)
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hmem
    by_cases ht0 : t = 0
    · subst ht0
      have hs0 : s = 0 := le_antisymm hst zero_le
      subst hs0
      refine lt_of_lt_of_le ha ?_
      calc ‖x 0‖ₑ = (if ((0 : ℚ≥0) : ℝ≥0) ≤ 0 then ‖x ((0 : ℚ≥0) : ℝ≥0)‖ₑ else 0) := by simp
        _ ≤ ⨆ q : ℚ≥0, if (q : ℝ≥0) ≤ 0 then ‖x (q : ℝ≥0)‖ₑ else 0 :=
            le_iSup (fun q : ℚ≥0 => if (q : ℝ≥0) ≤ 0 then ‖x (q : ℝ≥0)‖ₑ else 0) 0
    · have ht_pos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
      have hmin_pos : max (0 : ℝ) ((s : ℝ) - ε) < min (t : ℝ) ((s : ℝ) + ε) := by
        have h1 : max (0 : ℝ) ((s : ℝ) - ε) < (t : ℝ) := by
          have hs_lt_t : s < t ∨ s = t := lt_or_eq_of_le hst
          rcases hs_lt_t with hlt | hst_eq
          · have hlt' : (s : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hlt
            exact max_lt (by exact_mod_cast ht_pos) (by linarith)
          · subst hst_eq
            exact max_lt (by exact_mod_cast ht_pos) (by linarith)
        have h2 : max (0 : ℝ) ((s : ℝ) - ε) < (s : ℝ) + ε := by
          have h0 : (0 : ℝ) ≤ (s : ℝ) := NNReal.coe_nonneg s
          exact max_lt (by linarith) (by linarith)
        exact lt_min h1 h2
      obtain ⟨q, hq⟩ := exists_rat_btwn hmin_pos
      have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) :=
        le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq.1)
      let qn : ℚ≥0 := ⟨q, by exact_mod_cast hq_nonneg⟩
      have hq_le_t : (qn : ℝ≥0) ≤ t := by
        rw [← NNReal.coe_le_coe]
        have h1 : (q : ℝ) ≤ (t : ℝ) := le_of_lt (lt_of_lt_of_le hq.2 (min_le_left _ _))
        exact h1
      have hq_lt : a < ‖x (qn : ℝ≥0)‖ₑ := by
        refine hεsub ?_
        rw [Metric.mem_ball, NNReal.dist_eq]
        have hqcoe : (((qn : ℚ≥0) : ℝ≥0) : ℝ) = (q : ℝ) := rfl
        rw [hqcoe]
        have h1 : (s : ℝ) - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq.1
        have h2 : (q : ℝ) < (s : ℝ) + ε := lt_of_lt_of_le hq.2 (min_le_right _ _)
        rw [abs_lt]
        exact ⟨by linarith, by linarith⟩
      refine lt_of_lt_of_le hq_lt ?_
      calc ‖x (qn : ℝ≥0)‖ₑ
          = (if (qn : ℝ≥0) ≤ t then ‖x (qn : ℝ≥0)‖ₑ else 0) := by simp [hq_le_t]
        _ ≤ ⨆ q : ℚ≥0, if (q : ℝ≥0) ≤ t then ‖x (q : ℝ≥0)‖ₑ else 0 :=
            le_iSup (fun q : ℚ≥0 => if (q : ℝ≥0) ≤ t then ‖x (q : ℝ≥0)‖ₑ else 0) qn
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun s hs => hle s hs
  · refine iSup_le fun q => ?_
    by_cases hq : (q : ℝ≥0) ≤ t
    · simp only [hq, ↓reduceIte]
      exact le_iSup₂_of_le (f := fun s (_ : s ≤ t) => ‖x s‖ₑ) (q : ℝ≥0) hq le_rfl
    · simp only [hq, ↓reduceIte]
      exact zero_le

/-- At a fixed time, the running norm of a continuous path is measurable in the path. -/
theorem measurable_runningNorm [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    Measurable fun x : C(ℝ≥0, E) => x.runningNorm t := by
  have hfun : (fun x : C(ℝ≥0, E) => x.runningNorm t) =
      fun x => ⨆ q : ℚ≥0, if (q : ℝ≥0) ≤ t then ‖x (q : ℝ≥0)‖ₑ else 0 := by
    funext x
    exact runningNorm_eq_iSup_rat x t
  rw [hfun]
  refine Measurable.iSup fun q => ?_
  by_cases hq : (q : ℝ≥0) ≤ t
  · simp only [hq, ↓reduceIte]
    exact measurable_enorm.comp (ContinuousMap.measurable_eval (q : ℝ≥0))
  · simp only [hq, ↓reduceIte]
    exact measurable_const

/-- The running norm of a continuous path is jointly measurable in time and path. -/
theorem measurable_runningNorm_uncurry [MeasurableSpace E] [BorelSpace E] :
    Measurable fun p : ℝ≥0 × C(ℝ≥0, E) => p.2.runningNorm p.1 := by
  have hfun : (fun p : ℝ≥0 × C(ℝ≥0, E) => p.2.runningNorm p.1) =
      fun p => ⨆ q : ℚ≥0, if (q : ℝ≥0) ≤ p.1 then ‖p.2 (q : ℝ≥0)‖ₑ else 0 := by
    funext p
    exact runningNorm_eq_iSup_rat p.2 p.1
  rw [hfun]
  refine Measurable.iSup fun q => ?_
  have hmeas_eval : Measurable fun p : ℝ≥0 × C(ℝ≥0, E) => ‖p.2 (q : ℝ≥0)‖ₑ :=
    measurable_enorm.comp ((ContinuousMap.measurable_eval (q : ℝ≥0)).comp measurable_snd)
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst) hmeas_eval measurable_const

/-- At a fixed time, the running norm of a measurable family of continuous paths is measurable. -/
theorem measurable_runningNorm_comp [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → C(ℝ≥0, E)}
    (hX : Measurable X) (t : ℝ≥0) :
    Measurable fun ω => (X ω).runningNorm t :=
  (measurable_runningNorm t).comp hX

/-- The running norm of a measurable family of continuous paths is jointly measurable in time and
the sample space. -/
theorem measurable_runningNorm_uncurry_comp [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {X : Ω → C(ℝ≥0, E)}
    (hX : Measurable X) :
    Measurable fun p : ℝ≥0 × Ω => (X p.2).runningNorm p.1 :=
  measurable_runningNorm_uncurry.comp (measurable_fst.prodMk (hX.comp measurable_snd))

end RunningNorm

end ContinuousMap

namespace Kallenberg.Internal.StochasticEquations

/-! ### A moment inequality in `[0, ∞]` -/

/-- For `p ≥ 1` and `u, v ∈ [0, ∞]`, `(u + v)^p ≤ 2 u^p + C v^p` for a constant `C`
depending only on `p`. -/
theorem rpow_add_le_two_mul_add {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ u v : ℝ≥0∞, (u + v) ^ p ≤ 2 * u ^ p + C * v ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let lamReal : ℝ := Real.rpow 2 (1 / p) - 1
  have hlam_pos : 0 < lamReal := by
    have h1 : (1 : ℝ) < Real.rpow 2 (1 / p) := by
      refine Real.one_lt_rpow (by norm_num) ?_
      positivity
    linarith
  have h1lamR_inv_nonneg : 0 ≤ 1 + lamReal⁻¹ := by
    have : 0 ≤ lamReal⁻¹ := inv_nonneg.mpr hlam_pos.le
    linarith
  let Creal : ℝ := Real.rpow (1 + lamReal⁻¹) p
  have hC_nonneg : 0 ≤ Creal := Real.rpow_nonneg h1lamR_inv_nonneg _
  let C : ℝ≥0 := ⟨Creal, hC_nonneg⟩
  refine ⟨C, ?_⟩
  let lam : ℝ≥0∞ := ENNReal.ofReal lamReal
  have hlam_ne_zero : lam ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hlam_pos
  have hlam_ne_top : lam ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1lam_real : (1 : ℝ) + lamReal = Real.rpow 2 (1 / p) := by
    dsimp [lamReal]
    ring
  have h1lam : 1 + lam = ENNReal.ofReal (Real.rpow 2 (1 / p)) := by
    calc 1 + lam = ENNReal.ofReal 1 + ENNReal.ofReal lamReal := by rw [ENNReal.ofReal_one]
      _ = ENNReal.ofReal (1 + lamReal) := (ENNReal.ofReal_add zero_le_one hlam_pos.le).symm
      _ = ENNReal.ofReal (Real.rpow 2 (1 / p)) := by rw [h1lam_real]
  have h1lam_rpow : (1 + lam) ^ p = 2 := by
    rw [h1lam]
    have h1 : (0 : ℝ) ≤ Real.rpow 2 (1 / p) := Real.rpow_nonneg (by norm_num) _
    rw [ENNReal.ofReal_rpow_of_nonneg h1 hp0.le]
    have hmul : (Real.rpow 2 (1 / p)) ^ p = 2 := by
      calc (Real.rpow 2 (1 / p)) ^ p = Real.rpow 2 (1 / p * p) :=
            (Real.rpow_mul (x := (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2) (1 / p) p).symm
        _ = Real.rpow 2 1 := by rw [show 1 / p * p = 1 by field_simp]
        _ = 2 := Real.rpow_one 2
    rw [hmul]
    norm_num
  have hC_eq : (1 + lam⁻¹) ^ p = (C : ℝ≥0∞) := by
    have hinv : lam⁻¹ = ENNReal.ofReal lamReal⁻¹ := by
      change (ENNReal.ofReal lamReal)⁻¹ = ENNReal.ofReal lamReal⁻¹
      rw [ENNReal.ofReal_inv_of_pos hlam_pos]
    have hsum : 1 + lam⁻¹ = ENNReal.ofReal (1 + lamReal⁻¹) := by
      calc 1 + lam⁻¹ = ENNReal.ofReal 1 + ENNReal.ofReal lamReal⁻¹ := by rw [ENNReal.ofReal_one, hinv]
        _ = ENNReal.ofReal (1 + lamReal⁻¹) :=
            (ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr hlam_pos.le)).symm
    rw [hsum, ENNReal.ofReal_rpow_of_nonneg h1lamR_inv_nonneg hp0.le]
    have hto : Real.toNNReal Creal = C := Real.toNNReal_of_nonneg hC_nonneg
    change ENNReal.ofReal Creal = ↑C
    rw [ENNReal.ofReal, hto]
  intro u v
  by_cases h : v ≤ lam * u
  · have hsum : u + v ≤ (1 + lam) * u := by
      calc u + v ≤ u + lam * u := add_le_add le_rfl h
        _ = (1 + lam) * u := by rw [add_mul, one_mul]
    calc (u + v) ^ p ≤ ((1 + lam) * u) ^ p := ENNReal.rpow_le_rpow hsum hp0.le
      _ = (1 + lam) ^ p * u ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ = 2 * u ^ p := by rw [h1lam_rpow]
      _ ≤ 2 * u ^ p + (C : ℝ≥0∞) * v ^ p := le_add_right le_rfl
  · have hlt : lam * u < v := lt_of_not_ge h
    have hmu : u ≤ lam⁻¹ * v := by
      have hlam_inv_ne_zero : lam⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hlam_ne_top
      have hlam_inv_ne_top : lam⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hlam_ne_zero
      have hmul : lam⁻¹ * (lam * u) = u := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hlam_ne_zero hlam_ne_top, one_mul]
      rw [← hmul]
      exact (ENNReal.mul_lt_mul_right hlam_inv_ne_zero hlam_inv_ne_top hlt).le
    have hsum : u + v ≤ (1 + lam⁻¹) * v := by
      calc u + v ≤ lam⁻¹ * v + v := add_le_add hmu le_rfl
        _ = (1 + lam⁻¹) * v := by rw [add_mul, one_mul, add_comm]
    calc (u + v) ^ p ≤ ((1 + lam⁻¹) * v) ^ p := ENNReal.rpow_le_rpow hsum hp0.le
      _ = (1 + lam⁻¹) ^ p * v ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ = (C : ℝ≥0∞) * v ^ p := by rw [hC_eq]
      _ ≤ 2 * u ^ p + (C : ℝ≥0∞) * v ^ p := le_add_left le_rfl

/-! ### Power mean and finite sum inequalities in `[0, ∞]` -/

/-- Power mean (Jensen) inequality in `[0, ∞]` for a finite measure: for `q ≥ 1`,
`(∫ f)^q ≤ (μ univ)^(q - 1) * ∫ f^q`. -/
theorem lintegral_rpow_le_univ_rpow_mul_lintegral_rpow {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ a, f a ∂μ) ^ q ≤ (μ Set.univ) ^ (q - 1) * ∫⁻ a, f a ^ q ∂μ := by
  rcases eq_or_lt_of_le hq with rfl | hq_gt
  · simp [ENNReal.rpow_one, ENNReal.rpow_zero]
  · let r : ℝ := Real.conjExponent q
    have hpq : Real.HolderConjugate q r := Real.HolderConjugate.conjExponent hq_gt
    have hg : AEMeasurable (fun _ : α => (1 : ℝ≥0∞)) μ := aemeasurable_const
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf hg
    have hH' : (∫⁻ a, f a ∂μ) ≤
        (∫⁻ a, f a ^ q ∂μ) ^ (1 / q) * (μ Set.univ) ^ (1 / r) := by
      simpa [Pi.mul_apply] using hH
    have hpow := ENNReal.rpow_le_rpow hH' hpq.pos.le
    refine hpow.trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le]
    have hleft : ((∫⁻ a, f a ^ q ∂μ) ^ (1 / q)) ^ q = ∫⁻ a, f a ^ q ∂μ := by
      rw [← ENNReal.rpow_mul]
      have hsimp : 1 / q * q = 1 := by field_simp
      rw [hsimp, ENNReal.rpow_one]
    have hright : ((μ Set.univ) ^ (1 / r)) ^ q = (μ Set.univ) ^ (q - 1) := by
      rw [← ENNReal.rpow_mul]
      congr 1
      dsimp [r, Real.conjExponent]
      have hqne : q ≠ 1 := ne_of_gt hq_gt
      field_simp [hqne]
    rw [hleft, hright, mul_comm]

/-- For `p ≥ 1`, the `p`-th power of a finite sum in `[0, ∞]` is bounded by a constant times
the sum of the `p`-th powers. -/
theorem finset_sum_rpow_le {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, x i) ^ p ≤
      (((2 : ℝ≥0) ^ ((s.card : ℝ) * (p - 1)) : ℝ≥0) : ℝ≥0∞) * ∑ i ∈ s, x i ^ p := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpm1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  induction s using Finset.induction_on with
  | empty =>
      simp [ENNReal.zero_rpow_of_pos hp0]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      let K : ℝ≥0 := (2 : ℝ≥0) ^ ((s.card : ℝ) * (p - 1))
      have hK_one : (1 : ℝ≥0) ≤ K :=
        NNReal.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hpm1)
      have hstep : (x a + ∑ i ∈ s, x i) ^ p ≤
          (2 : ℝ≥0∞) ^ (p - 1) * (x a ^ p + (∑ i ∈ s, x i) ^ p) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow (x a) (∑ i ∈ s, x i) hp
      have hK_enn : (1 : ℝ≥0∞) ≤ (K : ℝ≥0∞) := by exact_mod_cast hK_one
      have hA : x a ^ p ≤ (K : ℝ≥0∞) * x a ^ p := by
        calc x a ^ p = (1 : ℝ≥0∞) * x a ^ p := by rw [one_mul]
          _ ≤ (K : ℝ≥0∞) * x a ^ p := by gcongr
      have hS : (∑ i ∈ s, x i) ^ p ≤ (K : ℝ≥0∞) * ∑ i ∈ s, x i ^ p := ih
      have hsum : x a ^ p + (∑ i ∈ s, x i) ^ p ≤
          (K : ℝ≥0∞) * (x a ^ p + ∑ i ∈ s, x i ^ p) := by
        calc x a ^ p + (∑ i ∈ s, x i) ^ p
            ≤ (K : ℝ≥0∞) * x a ^ p + (K : ℝ≥0∞) * ∑ i ∈ s, x i ^ p := add_le_add hA hS
          _ = (K : ℝ≥0∞) * (x a ^ p + ∑ i ∈ s, x i ^ p) := by rw [mul_add]
      calc (x a + ∑ i ∈ s, x i) ^ p
          ≤ (2 : ℝ≥0∞) ^ (p - 1) * (x a ^ p + (∑ i ∈ s, x i) ^ p) := hstep
        _ ≤ (2 : ℝ≥0∞) ^ (p - 1) * ((K : ℝ≥0∞) * (x a ^ p + ∑ i ∈ s, x i ^ p)) :=
            mul_le_mul_right hsum _
        _ = (((2 : ℝ≥0) ^ (((s.card + 1 : ℕ) : ℝ) * (p - 1)) : ℝ≥0) : ℝ≥0∞) *
              (x a ^ p + ∑ i ∈ s, x i ^ p) := by
            have hK' : (2 : ℝ≥0) ^ (((s.card + 1 : ℕ) : ℝ) * (p - 1)) =
                (2 : ℝ≥0) ^ (p - 1) * K := by
              dsimp [K]
              rw [← NNReal.rpow_add_of_nonneg (2 : ℝ≥0) hpm1
                (mul_nonneg (Nat.cast_nonneg _) hpm1)]
              congr 1
              push_cast
              ring
            rw [hK']
            have h2 : (2 : ℝ≥0∞) ^ (p - 1) = ↑((2 : ℝ≥0) ^ (p - 1)) := by
              simpa using (ENNReal.coe_rpow_of_nonneg (2 : ℝ≥0) hpm1).symm
            rw [h2, ← mul_assoc, ← ENNReal.coe_mul]

/-! ### Stopped processes and deterministic moment bounds -/

/-- The supremum over all times of a process stopped at the constant time `t` is its running
supremum up to `t`. -/
theorem totalSup_stoppedProcess_const {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    totalSup (stoppedProcess X (fun _ ↦ (t : WithTop ℝ≥0))) ω = runningSup X t ω := by
  unfold totalSup runningSup
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u => ?_
    rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
    calc ‖X (min u t) ω‖ₑ
        ≤ ⨆ (_ : min u t ≤ t), ‖X (min u t) ω‖ₑ :=
          le_iSup (fun _ => ‖X (min u t) ω‖ₑ) (min_le_right u t)
      _ ≤ ⨆ s : ℝ≥0, ⨆ (_ : s ≤ t), ‖X s ω‖ₑ :=
          le_iSup (fun s : ℝ≥0 => ⨆ (_ : s ≤ t), ‖X s ω‖ₑ) (min u t)
  · refine iSup_le fun s => iSup_le fun hs => ?_
    rw [← min_eq_left hs, ← Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply X t s ω]
    exact le_iSup (fun u : ℝ≥0 => ‖stoppedProcess X (fun _ => (t : WithTop ℝ≥0)) u ω‖ₑ) s

private lemma ofReal_integral_le_lintegral_enorm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ‖f a‖ₑ ∂μ := by
  by_cases hint : Integrable f μ
  · calc ENNReal.ofReal (∫ a, f a ∂μ) ≤ ENNReal.ofReal (∫ a, ‖f a‖ ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hint hint.norm fun a ↦ Real.le_norm_self (f a))
      _ = ∫⁻ a, ‖f a‖ₑ ∂μ := ofReal_integral_norm_eq_lintegral_enorm hint
  · rw [integral_undef hint]
    simp

private lemma terminalValue_stoppedProcess_integral_le {Ω : Type*} (V : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    terminalValue (stoppedProcess
      (fun u ω ↦ ∫ s in Set.Ioc 0 u, V s ω ∂lebesgueNNReal)
      (fun _ ↦ (t : WithTop ℝ≥0))) ω ≤
        ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂lebesgueNNReal := by
  refine iSup_le fun u ↦ ?_
  rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
  calc ENNReal.ofReal (∫ s in Set.Ioc 0 (min u t), V s ω ∂lebesgueNNReal)
      ≤ ∫⁻ s in Set.Ioc 0 (min u t), ‖V s ω‖ₑ ∂lebesgueNNReal :=
        ofReal_integral_le_lintegral_enorm
    _ ≤ ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂lebesgueNNReal := by
        apply lintegral_mono_set
        exact Set.Ioc_subset_Ioc_right (min_le_right _ _)

private lemma lintegral_lintegral_runningNorm_rpow_swap {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] {d : ℕ} {Z : Ω → C(ℝ≥0, Fin d → ℝ)} (hZ : Measurable Z) (t : ℝ≥0) {q : ℝ} :
    (∫⁻ ω, ∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ^ q ∂lebesgueNNReal ∂P) =
      ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, (Z ω).runningNorm s ^ q ∂P ∂lebesgueNNReal := by
  let _ : SigmaFinite lebesgueNNReal :=
    Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hmeas : Measurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦ (Z ω).runningNorm s ^ q) :=
    ((ContinuousMap.measurable_runningNorm_uncurry_comp hZ).pow_const q)
  exact (lintegral_lintegral_swap (μ := lebesgueNNReal.restrict (Set.Ioc 0 t)) (ν := P)
    hmeas.aemeasurable).symm

private lemma lintegral_terminalValue_stoppedProcess_sq_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] {d : ℕ} {Z : Ω → C(ℝ≥0, Fin d → ℝ)} (hZ : Measurable Z)
    (V : ℝ≥0 → Ω → ℝ) (C : ℝ≥0) {p : ℝ} (hp : 2 ≤ p) (t : ℝ≥0)
    (hV : ∀ s ≤ t, ∀ ω, ‖V s ω‖ₑ ≤ C * (Z ω).runningNorm s) :
    (∫⁻ ω, terminalValue (stoppedProcess
        (fun u ω ↦ ∫ s in Set.Ioc 0 u, V s ω * V s ω ∂lebesgueNNReal)
        (fun _ ↦ (t : WithTop ℝ≥0))) ω ^ (p / 2) ∂P) ≤
      (C : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p / 2 - 1) *
        ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, (Z ω).runningNorm s ^ p ∂P ∂lebesgueNNReal := by
  let _ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hp0 : 0 ≤ p := by positivity
  have hq : 1 ≤ p / 2 := by linarith
  have hpoint (ω : Ω) : terminalValue (stoppedProcess
      (fun u ω ↦ ∫ s in Set.Ioc 0 u, V s ω * V s ω ∂lebesgueNNReal)
      (fun _ ↦ (t : WithTop ℝ≥0))) ω ^ (p / 2) ≤
      (C : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p / 2 - 1) *
        ∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ^ p ∂lebesgueNNReal := by
    have hterm := terminalValue_stoppedProcess_integral_le (fun s ω ↦ V s ω * V s ω) t ω
    have hsq : (∫⁻ s in Set.Ioc 0 t, ‖V s ω * V s ω‖ₑ ∂lebesgueNNReal) ≤
        ∫⁻ s in Set.Ioc 0 t, ((C : ℝ≥0∞) ^ 2 * (Z ω).runningNorm s ^ 2) ∂lebesgueNNReal := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [enorm_mul]
      calc ‖V s ω‖ₑ * ‖V s ω‖ₑ ≤ (C * (Z ω).runningNorm s) * (C * (Z ω).runningNorm s) :=
          mul_le_mul (hV s hs.2 ω) (hV s hs.2 ω) zero_le zero_le
        _ = (C : ℝ≥0∞) ^ 2 * (Z ω).runningNorm s ^ 2 := by
          simp only [pow_two]
          ring
    have hR : Measurable fun s ↦ (Z ω).runningNorm s :=
      (ContinuousMap.measurable_runningNorm_uncurry_comp hZ).comp
        (measurable_id.prodMk measurable_const)
    have hj := lintegral_rpow_le_univ_rpow_mul_lintegral_rpow
      (lebesgueNNReal.restrict (Set.Ioc 0 t))
      (f := fun s ↦ (Z ω).runningNorm s ^ (2 : ℕ))
      ((hR.pow_const (2 : ℕ)).aemeasurable) hq
    have hCpow : ((C : ℝ≥0∞) ^ (2 : ℕ)) ^ (p / 2) = (C : ℝ≥0∞) ^ p := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 1
      ring
    have hpow : (∫⁻ s in Set.Ioc 0 t, ((Z ω).runningNorm s ^ (2 : ℕ)) ^ (p / 2)
        ∂lebesgueNNReal) = ∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ^ p ∂lebesgueNNReal := by
      apply lintegral_congr
      intro s
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 1
      ring
    calc terminalValue (stoppedProcess
          (fun u ω ↦ ∫ s in Set.Ioc 0 u, V s ω * V s ω ∂lebesgueNNReal)
          (fun _ ↦ (t : WithTop ℝ≥0))) ω ^ (p / 2)
        ≤ (∫⁻ s in Set.Ioc 0 t, ‖V s ω * V s ω‖ₑ ∂lebesgueNNReal) ^ (p / 2) :=
          ENNReal.rpow_le_rpow hterm (by positivity)
      _ ≤ (∫⁻ s in Set.Ioc 0 t, ((C : ℝ≥0∞) ^ 2 * (Z ω).runningNorm s ^ 2)
          ∂lebesgueNNReal) ^ (p / 2) := ENNReal.rpow_le_rpow hsq (by positivity)
      _ = (C : ℝ≥0∞) ^ p * (∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ^ 2
          ∂lebesgueNNReal) ^ (p / 2) := by
          rw [lintegral_const_mul _ ((hR.pow_const (2 : ℕ))),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hCpow]
      _ ≤ (C : ℝ≥0∞) ^ p * ((lebesgueNNReal (Set.Ioc 0 t)) ^ (p / 2 - 1) *
          ∫⁻ s in Set.Ioc 0 t, ((Z ω).runningNorm s ^ 2) ^ (p / 2) ∂lebesgueNNReal) := by
          rw [Measure.restrict_apply_univ] at hj
          gcongr
      _ = (C : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p / 2 - 1) *
          ∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ^ p ∂lebesgueNNReal := by
          rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, hpow]
          simp only [ENNReal.coe_zero, tsub_zero, mul_assoc]
  calc ∫⁻ ω, terminalValue (stoppedProcess
        (fun u ω ↦ ∫ s in Set.Ioc 0 u, V s ω * V s ω ∂lebesgueNNReal)
        (fun _ ↦ (t : WithTop ℝ≥0))) ω ^ (p / 2) ∂P
      ≤ ∫⁻ ω, (C : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p / 2 - 1) *
        (∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ^ p ∂lebesgueNNReal) ∂P :=
        lintegral_mono hpoint
    _ = (C : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p / 2 - 1) *
        ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, (Z ω).runningNorm s ^ p ∂P ∂lebesgueNNReal := by
      have hinner : Measurable fun ω ↦ ∫⁻ s in Set.Ioc 0 t,
          (Z ω).runningNorm s ^ p ∂lebesgueNNReal :=
        ((ContinuousMap.measurable_runningNorm_uncurry_comp hZ).pow_const p).lintegral_prod_left'
      rw [lintegral_const_mul _ hinner, lintegral_lintegral_runningNorm_rpow_swap P hZ t]

private lemma lintegral_runningSup_integral_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] {d : ℕ} {Z : Ω → C(ℝ≥0, Fin d → ℝ)} (hZ : Measurable Z)
    (V : ℝ≥0 → Ω → ℝ) (C : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) (t : ℝ≥0)
    (hV : ∀ s ≤ t, ∀ ω, ‖V s ω‖ₑ ≤ C * (Z ω).runningNorm s) :
    (∫⁻ ω, runningSup (fun u ω ↦ ∫ s in Set.Ioc 0 u, V s ω ∂lebesgueNNReal) t ω ^ p ∂P) ≤
      (C : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p - 1) *
        ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, (Z ω).runningNorm s ^ p ∂P ∂lebesgueNNReal := by
  let _ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hp0 : 0 ≤ p := by positivity
  have hpoint (ω : Ω) : runningSup (fun u ω ↦ ∫ s in Set.Ioc 0 u, V s ω ∂lebesgueNNReal) t ω ^ p ≤
      (C : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p - 1) *
        ∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ^ p ∂lebesgueNNReal := by
    have hR : Measurable fun s ↦ (Z ω).runningNorm s :=
      (ContinuousMap.measurable_runningNorm_uncurry_comp hZ).comp
        (measurable_id.prodMk measurable_const)
    have hsup : runningSup (fun u ω ↦ ∫ s in Set.Ioc 0 u, V s ω ∂lebesgueNNReal) t ω ≤
        (C : ℝ≥0∞) * ∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ∂lebesgueNNReal := by
      refine iSup₂_le fun u hu ↦ ?_
      calc ‖∫ s in Set.Ioc 0 u, V s ω ∂lebesgueNNReal‖ₑ
          ≤ ∫⁻ s in Set.Ioc 0 u, ‖V s ω‖ₑ ∂lebesgueNNReal := enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ s in Set.Ioc 0 u, (C : ℝ≥0∞) * (Z ω).runningNorm s ∂lebesgueNNReal := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hV s (hs.2.trans hu) ω
        _ ≤ ∫⁻ s in Set.Ioc 0 t, (C : ℝ≥0∞) * (Z ω).runningNorm s ∂lebesgueNNReal :=
          lintegral_mono_set (Set.Ioc_subset_Ioc_right hu)
        _ = (C : ℝ≥0∞) * ∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ∂lebesgueNNReal :=
          lintegral_const_mul _ hR
    have hj := lintegral_rpow_le_univ_rpow_mul_lintegral_rpow
      (lebesgueNNReal.restrict (Set.Ioc 0 t)) hR.aemeasurable hp
    rw [Measure.restrict_apply_univ, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc] at hj
    simp only [ENNReal.coe_zero, tsub_zero] at hj
    calc runningSup (fun u ω ↦ ∫ s in Set.Ioc 0 u, V s ω ∂lebesgueNNReal) t ω ^ p
        ≤ ((C : ℝ≥0∞) * ∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ∂lebesgueNNReal) ^ p :=
          ENNReal.rpow_le_rpow hsup hp0
      _ = (C : ℝ≥0∞) ^ p * (∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ∂lebesgueNNReal) ^ p :=
          ENNReal.mul_rpow_of_nonneg _ _ hp0
      _ ≤ (C : ℝ≥0∞) ^ p * ((t : ℝ≥0∞) ^ (p - 1) *
          ∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ^ p ∂lebesgueNNReal) := by
          gcongr
      _ = (C : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p - 1) *
          ∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ^ p ∂lebesgueNNReal := by rw [mul_assoc]
  calc ∫⁻ ω, runningSup (fun u ω ↦ ∫ s in Set.Ioc 0 u, V s ω ∂lebesgueNNReal) t ω ^ p ∂P
      ≤ ∫⁻ ω, (C : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p - 1) *
        (∫⁻ s in Set.Ioc 0 t, (Z ω).runningNorm s ^ p ∂lebesgueNNReal) ∂P := lintegral_mono hpoint
    _ = (C : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p - 1) *
        ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, (Z ω).runningNorm s ^ p ∂P ∂lebesgueNNReal := by
      have hinner : Measurable fun ω ↦ ∫⁻ s in Set.Ioc 0 t,
          (Z ω).runningNorm s ^ p ∂lebesgueNNReal :=
        ((ContinuousMap.measurable_runningNorm_uncurry_comp hZ).pow_const p).lintegral_prod_left'
      rw [lintegral_const_mul _ hinner, lintegral_lintegral_runningNorm_rpow_swap P hZ t]

private lemma lintegral_runningSup_stochasticIntegral_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    [𝓕.IsRightContinuous] (hComp : 𝓕.IsCompleteFor P)
    {M V N : ℝ≥0 → Ω → ℝ} (hTime : IsCovariation 𝓕 P M M fun t _ ↦ (t : ℝ))
    (hN : IsStochasticIntegral 𝓕 P M V N) (κ : ℝ≥0) {p : ℝ}
    (hκ : ∀ A Q : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P A → (∀ᵐ ω ∂P, A 0 ω = 0) →
      IsCovariation 𝓕 P A A Q → ∫⁻ ω, totalSup A ω ^ p ∂P ≤ κ * ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P)
    {d : ℕ} {Z : Ω → C(ℝ≥0, Fin d → ℝ)} (hZ : Measurable Z) (C : ℝ≥0)
    (hp : 2 ≤ p) (t : ℝ≥0) (hV : ∀ s ≤ t, ∀ ω, ‖V s ω‖ₑ ≤ C * (Z ω).runningNorm s) :
    ∫⁻ ω, runningSup N t ω ^ p ∂P ≤
      κ * ((C : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p / 2 - 1) *
        ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, (Z ω).runningNorm s ^ p ∂P ∂lebesgueNNReal) := by
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (t : WithTop ℝ≥0)
  let Q : ℝ≥0 → Ω → ℝ := fun u ω ↦ ∫ s in Set.Ioc 0 u, V s ω * V s ω ∂lebesgueNNReal
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 t
  have hQ : IsCovariation 𝓕 P N N Q := by
    have h := Kallenberg.isCovariation_isStochasticIntegral hComp hN hN hTime
    have hEq : finiteVariationIntegral (fun u ω ↦ V u ω * V u ω) (fun u _ ↦ (u : ℝ)) = Q := by
      funext u ω
      exact Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral u ω
    rwa [hEq] at h
  have hNτ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess N τ) :=
    Kallenberg.Internal.StochasticCalculus.isContinuousLocalMartingale_stoppedProcess hComp
      hN.isContinuousLocalMartingale hτ
  have hQτ : IsCovariation 𝓕 P (stoppedProcess N τ) (stoppedProcess N τ) (stoppedProcess Q τ) :=
    (Kallenberg.isCovariation_stoppedProcess hComp hN.isContinuousLocalMartingale
      hN.isContinuousLocalMartingale hQ hτ).2
  have hzero : ∀ᵐ ω ∂P, stoppedProcess N τ 0 ω = 0 := by
    filter_upwards [hN.zero] with ω hω
    simpa [stoppedProcess] using hω
  calc ∫⁻ ω, runningSup N t ω ^ p ∂P
      = ∫⁻ ω, totalSup (stoppedProcess N τ) ω ^ p ∂P := by
        apply lintegral_congr
        intro ω
        rw [totalSup_stoppedProcess_const]
    _ ≤ κ * ∫⁻ ω, terminalValue (stoppedProcess Q τ) ω ^ (p / 2) ∂P := hκ _ _ hNτ hzero hQτ
    _ ≤ κ * ((C : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p / 2 - 1) *
        ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, (Z ω).runningNorm s ^ p ∂P ∂lebesgueNNReal) := by
      gcongr
      exact lintegral_terminalValue_stoppedProcess_sq_rpow_le P hZ V C hp t hV

/-! ### Pathwise decomposition and a monotone Lipschitz bound -/

private lemma runningNorm_le_add_sum_runningSup {Ω : Type*} {d r : ℕ}
    (X Y S T : Ω → C(ℝ≥0, Fin d → ℝ))
    (N : Fin d → Fin r → ℝ≥0 → Ω → ℝ) (D : Fin d → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω)
    (hrep : ∀ s ≤ t, ∀ i, (S ω - T ω) s i = (X ω 0 - Y ω 0) i +
      (∑ j, N i j s ω) + D i s ω) :
    (S ω - T ω).runningNorm t ≤ ‖X ω 0 - Y ω 0‖ₑ +
      ((∑ i, ∑ j, runningSup (N i j) t ω) + ∑ i, runningSup (D i) t ω) := by
  let U : (Fin d × Fin r) ⊕ Fin d → ℝ≥0∞ := fun k ↦ match k with
    | Sum.inl (i, j) => runningSup (N i j) t ω
    | Sum.inr i => runningSup (D i) t ω
  have hsum : (∑ k, U k) = (∑ i, ∑ j, runningSup (N i j) t ω) + ∑ i, runningSup (D i) t ω := by
    simp only [U, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [← hsum]
  refine iSup₂_le fun s hs ↦ ?_
  have hcoord (i : Fin d) : ‖(S ω - T ω) s i‖ₑ ≤ ‖X ω 0 - Y ω 0‖ₑ + ∑ k, U k := by
    rw [hrep s hs i]
    calc ‖(X ω 0 - Y ω 0) i + (∑ j, N i j s ω) + D i s ω‖ₑ
        ≤ ‖(X ω 0 - Y ω 0) i‖ₑ + ‖∑ j, N i j s ω‖ₑ + ‖D i s ω‖ₑ :=
          (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)
      _ ≤ ‖X ω 0 - Y ω 0‖ₑ + (∑ j, runningSup (N i j) t ω) + runningSup (D i) t ω := by
          have hi : ‖(X ω 0 - Y ω 0) i‖ₑ ≤ ‖X ω 0 - Y ω 0‖ₑ := by
            rw [enorm_le_iff_norm_le]
            exact norm_le_pi_norm _ i
          have hN : ‖∑ j, N i j s ω‖ₑ ≤ ∑ j, runningSup (N i j) t ω :=
            (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
              le_iSup₂ (f := fun u (_ : u ≤ t) ↦ ‖N i j u ω‖ₑ) s hs)
          have hD : ‖D i s ω‖ₑ ≤ runningSup (D i) t ω :=
            le_iSup₂ (f := fun u (_ : u ≤ t) ↦ ‖D i u ω‖ₑ) s hs
          exact add_le_add (add_le_add hi hN) hD
      _ ≤ ‖X ω 0 - Y ω 0‖ₑ +
          ((∑ i', ∑ j, runningSup (N i' j) t ω) + ∑ i', runningSup (D i') t ω) := by
          have hNrow : (∑ j, runningSup (N i j) t ω) ≤
              ∑ i', ∑ j, runningSup (N i' j) t ω :=
            Finset.single_le_sum_of_canonicallyOrdered
              (f := fun i' ↦ ∑ j, runningSup (N i' j) t ω) (Finset.mem_univ i)
          have hDrow : runningSup (D i) t ω ≤ ∑ i', runningSup (D i') t ω :=
            Finset.single_le_sum_of_canonicallyOrdered
              (f := fun i' ↦ runningSup (D i') t ω) (Finset.mem_univ i)
          simpa only [add_assoc] using add_le_add le_rfl (add_le_add hNrow hDrow)
      _ = ‖X ω 0 - Y ω 0‖ₑ + ∑ k, U k := by
          simp only [U, Fintype.sum_sum_type, Fintype.sum_prod_type]
  let A : ℝ≥0∞ := ‖X ω 0 - Y ω 0‖ₑ + ∑ k, U k
  change ‖(S ω - T ω) s‖ₑ ≤ A
  by_cases hA : A = ⊤
  · exact hA ▸ le_top
  ·
    rw [enorm_eq_nnnorm, ← ENNReal.coe_toNNReal hA, ENNReal.coe_le_coe, pi_nnnorm_le_iff]
    intro i
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hA, ← enorm_eq_nnnorm]
    exact hcoord i

private noncomputable def monotoneLipschitzBound {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hLip : IsLipschitzCoefficients σ b) : ℕ → ℝ≥0
  | 0 => (hLip 0).choose
  | n + 1 => max (monotoneLipschitzBound hLip n) (hLip (n + 1)).choose

private lemma monotoneLipschitzBound_monotone {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hLip : IsLipschitzCoefficients σ b) : Monotone (monotoneLipschitzBound hLip) := by
  apply monotone_nat_of_le_succ
  intro n
  change monotoneLipschitzBound hLip n ≤ max (monotoneLipschitzBound hLip n) (hLip (n + 1)).choose
  exact le_max_left _ _

private lemma monotoneLipschitzBound_spec {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hLip : IsLipschitzCoefficients σ b) {n : ℕ} {t : ℝ≥0} (ht : t ≤ n)
    (x y : C(ℝ≥0, Fin d → ℝ)) :
    (∀ i j, ‖σ t x i j - σ t y i j‖ₑ ≤ monotoneLipschitzBound hLip n * (x - y).runningNorm t) ∧
      ∀ i, ‖b t x i - b t y i‖ₑ ≤ monotoneLipschitzBound hLip n * (x - y).runningNorm t := by
  induction n generalizing t with
  | zero =>
      have ht0 : t = 0 := le_antisymm (by exact_mod_cast ht) zero_le
      subst t
      simpa only [monotoneLipschitzBound] using (hLip 0).choose_spec 0 le_rfl x y
  | succ n ih =>
      by_cases htn : t ≤ n
      · have h := ih htn
        have hle : monotoneLipschitzBound hLip n ≤ monotoneLipschitzBound hLip (n + 1) :=
          le_max_left _ _
        exact ⟨fun i j ↦ (h.1 i j).trans (mul_le_mul (by exact_mod_cast hle) le_rfl zero_le zero_le),
          fun i ↦ (h.2 i).trans (mul_le_mul (by exact_mod_cast hle) le_rfl zero_le zero_le)⟩
      · have h := (hLip (n + 1)).choose_spec t (by exact_mod_cast ht) x y
        have hle : (hLip (n + 1)).choose ≤ monotoneLipschitzBound hLip (n + 1) := by
          simpa only [monotoneLipschitzBound] using le_max_right (monotoneLipschitzBound hLip n) (hLip (n + 1)).choose
        exact ⟨fun i j ↦ (h.1 i j).trans (mul_le_mul (by exact_mod_cast hle) le_rfl zero_le zero_le),
          fun i ↦ (h.2 i).trans (mul_le_mul (by exact_mod_cast hle) le_rfl zero_le zero_le)⟩

/-! ### Measurability and finite-sum assembly -/

private lemma integrableOn_of_lintegral_enorm_le {f : ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ≥0∞} {t : ℝ≥0}
    (hf : Measurable f) (hg : ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal < ∞)
    (hfg : ∀ s, ‖f s‖ₑ ≤ ‖g s‖ₑ) : IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal := by
  refine ⟨hf.aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  exact (lintegral_mono hfg).trans_lt hg

private lemma lintegral_sum_rpow_le_of_forall {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] (U : ι → Ω → ℝ≥0∞) {A I : ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (hmeas : ∀ k, AEMeasurable (fun ω ↦ U k ω ^ p) P)
    (hU : ∀ k, ∫⁻ ω, U k ω ^ p ∂P ≤ A * I) :
    ∫⁻ ω, (∑ k, U k ω) ^ p ∂P ≤
      (2 : ℝ≥0∞) ^ ((Fintype.card ι : ℝ) * (p - 1)) * (Fintype.card ι : ℝ≥0∞) * (A * I) := by
  have hp0 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hpoint (ω : Ω) : (∑ k, U k ω) ^ p ≤
      (2 : ℝ≥0∞) ^ ((Fintype.card ι : ℝ) * (p - 1)) * ∑ k, U k ω ^ p := by
    have hpow : (((2 : ℝ≥0) ^ ((Fintype.card ι : ℝ) * (p - 1)) : ℝ≥0) : ℝ≥0∞) =
        (2 : ℝ≥0∞) ^ ((Fintype.card ι : ℝ) * (p - 1)) :=
      ENNReal.coe_rpow_of_nonneg _ (mul_nonneg (Nat.cast_nonneg _) hp0)
    simpa only [Finset.card_univ, hpow] using
      (finset_sum_rpow_le Finset.univ (fun k ↦ U k ω) hp)
  have hsum : AEMeasurable (fun ω ↦ ∑ k, U k ω ^ p) P :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ hmeas k
  calc ∫⁻ ω, (∑ k, U k ω) ^ p ∂P
      ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ ((Fintype.card ι : ℝ) * (p - 1)) * ∑ k, U k ω ^ p ∂P :=
        lintegral_mono hpoint
    _ = (2 : ℝ≥0∞) ^ ((Fintype.card ι : ℝ) * (p - 1)) * ∑ k, ∫⁻ ω, U k ω ^ p ∂P := by
        rw [lintegral_const_mul'' _ hsum, lintegral_finsetSum' _ fun k _ ↦ hmeas k]
    _ ≤ (2 : ℝ≥0∞) ^ ((Fintype.card ι : ℝ) * (p - 1)) * ∑ _k : ι, A * I := by
        gcongr with k
        exact hU k
    _ = (2 : ℝ≥0∞) ^ ((Fintype.card ι : ℝ) * (p - 1)) * (Fintype.card ι : ℝ≥0∞) * (A * I) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- [kallenberg2021], Lemma 32.5: moment comparison of the images of two continuous adapted
processes. -/
theorem exists_lintegral_runningNorm_sub_le {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hLip : IsLipschitzCoefficients σ b) {p : ℝ} (hp : 2 ≤ p) :
    ∃ c : ℝ≥0 → ℝ≥0, Monotone c ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
        (X Y S T : Ω → C(ℝ≥0, Fin d → ℝ)), IsProbabilityMeasure P → 𝓕.IsRightContinuous → 𝓕.IsCompleteFor P →
          IsFiltrationBrownianVec 𝓕 P (fun t ω ↦ B ω t) → Adapted 𝓕 (fun t ω ↦ X ω t) → Adapted 𝓕 (fun t ω ↦ Y ω t) →
            IsSDEImage σ b 𝓕 P B X S → IsSDEImage σ b 𝓕 P B Y T → ∀ t : ℝ≥0,
              ∫⁻ ω, (S ω - T ω).runningNorm t ^ p ∂P ≤ 2 * ∫⁻ ω, ‖X ω 0 - Y ω 0‖ₑ ^ p ∂P +
                c t * ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, (X ω - Y ω).runningNorm s ^ p ∂P ∂lebesgueNNReal := by
  classical
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 ≤ p := by positivity
  obtain ⟨Cadd, hCadd⟩ := rpow_add_le_two_mul_add hp1
  obtain ⟨κ, hκpos, hκ⟩ := exists_lintegral_totalSup_rpow_le.{u} (p := p) (by linarith)
  let C : ℕ → ℝ≥0 := monotoneLipschitzBound hLip
  let nCard : ℕ := Fintype.card ((Fin d × Fin r) ⊕ Fin d)
  let K : ℝ≥0 := (2 : ℝ≥0) ^ ((nCard : ℝ) * (p - 1))
  let A : ℕ → ℝ≥0 := fun n ↦ (1 + κ) * C n ^ p * (1 + n) ^ p
  let c : ℝ≥0 → ℝ≥0 := fun t ↦ Cadd * K * nCard * A ⌈t⌉₊
  have hCmono : Monotone C := monotoneLipschitzBound_monotone hLip
  have hAmono : Monotone A := by
    intro m n hmn
    dsimp [A]
    have hCpow : C m ^ p ≤ C n ^ p := NNReal.rpow_le_rpow (hCmono hmn) hp0
    have hnpow : (1 + (m : ℝ≥0)) ^ p ≤ (1 + (n : ℝ≥0)) ^ p := by
      apply NNReal.rpow_le_rpow _ hp0
      exact add_le_add le_rfl (by exact_mod_cast hmn)
    gcongr
  refine ⟨c, ?_, ?_⟩
  · intro s t hst
    exact mul_le_mul le_rfl (hAmono (Nat.ceil_mono hst)) zero_le zero_le
  · intro Ω m P 𝓕 B X Y S T hP hRC hComp hB hX hY hSX hSY t
    let _ : IsProbabilityMeasure P := hP
    let _ : 𝓕.IsRightContinuous := hRC
    let _ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
    let Z : Ω → C(ℝ≥0, Fin d → ℝ) := fun ω ↦ X ω - Y ω
    have hZadapt : Adapted 𝓕 fun s ω ↦ Z ω s := by
      intro s
      exact (hX s).sub (hY s)
    have hZ : Measurable Z := measurable_of_adapted_eval hZadapt
    obtain ⟨hIntX, JX, hJX, hrepX⟩ := (isSDEImage_iff hσ hb hComp hB hX).mp hSX
    obtain ⟨hIntY, JY, hJY, hrepY⟩ := (isSDEImage_iff hσ hb hComp hB hY).mp hSY
    let V : Fin d → Fin r → ℝ≥0 → Ω → ℝ := fun i j s ω ↦
      1 * σ s (X ω) i j + (-1) * σ s (Y ω) i j
    let N : Fin d → Fin r → ℝ≥0 → Ω → ℝ := fun i j s ω ↦
      1 * JX i j s ω + (-1) * JY i j s ω
    let W : Fin d → ℝ≥0 → Ω → ℝ := fun i s ω ↦ b s (X ω) i - b s (Y ω) i
    let D : Fin d → ℝ≥0 → Ω → ℝ := fun i u ω ↦ ∫ s in Set.Ioc 0 u, W i s ω ∂lebesgueNNReal
    let U : ((Fin d × Fin r) ⊕ Fin d) → Ω → ℝ≥0∞ := fun k ω ↦ match k with
      | Sum.inl (i, j) => runningSup (N i j) t ω
      | Sum.inr i => runningSup (D i) t ω
    let I : ℝ≥0∞ := ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, (Z ω).runningNorm s ^ p ∂P ∂lebesgueNNReal
    have hNint (i : Fin d) (j : Fin r) : IsStochasticIntegral 𝓕 P
        (fun s ω ↦ B ω s j) (V i j) (N i j) := by
      exact Kallenberg.isStochasticIntegral_linear_integrand hComp (hJX i j) (hJY i j) 1 (-1)
    have hV (i : Fin d) (j : Fin r) (s : ℝ≥0) (hs : s ≤ t) (ω : Ω) :
        ‖V i j s ω‖ₑ ≤ C ⌈t⌉₊ * (Z ω).runningNorm s := by
      have hsceil : s ≤ (⌈t⌉₊ : ℝ≥0) := hs.trans (Nat.le_ceil t)
      simpa only [V, Z, C, one_mul, neg_one_mul, sub_eq_add_neg] using
        (monotoneLipschitzBound_spec hLip hsceil (X ω) (Y ω)).1 i j
    have hW (i : Fin d) (s : ℝ≥0) (hs : s ≤ t) (ω : Ω) :
        ‖W i s ω‖ₑ ≤ C ⌈t⌉₊ * (Z ω).runningNorm s := by
      have hsceil : s ≤ (⌈t⌉₊ : ℝ≥0) := hs.trans (Nat.le_ceil t)
      exact (monotoneLipschitzBound_spec hLip hsceil (X ω) (Y ω)).2 i
    have htime (q : ℝ) (hq0 : 0 ≤ q) (hqp : q ≤ p) :
        (t : ℝ≥0∞) ^ q ≤ ((1 + (⌈t⌉₊ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ^ p := by
      have ht' : t ≤ 1 + (⌈t⌉₊ : ℝ≥0) := (Nat.le_ceil t).trans (by simp)
      have ht : (t : ℝ≥0∞) ≤ ((1 + (⌈t⌉₊ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
        exact_mod_cast ht'
      exact (ENNReal.rpow_le_rpow ht hq0).trans
        (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hqp)
    have hκ' : ∀ M Q : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M →
        (∀ᵐ ω ∂P, M 0 ω = 0) → IsCovariation 𝓕 P M M Q →
        ∫⁻ ω, totalSup M ω ^ p ∂P ≤ κ * ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P := by
      intro M Q hM h0 hQ
      exact (hκ Ω m P 𝓕 hComp M Q hM h0 hQ).1
    have hBcoord := Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec hComp hB
    have hNmoment (i : Fin d) (j : Fin r) :
        ∫⁻ ω, runningSup (N i j) t ω ^ p ∂P ≤ (A ⌈t⌉₊ : ℝ≥0∞) * I := by
      have htimeN : (t : ℝ≥0∞) ^ (p / 2 - 1) ≤
          ((1 + (⌈t⌉₊ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ^ p := htime _ (by linarith) (by linarith)
      calc ∫⁻ ω, runningSup (N i j) t ω ^ p ∂P
          ≤ κ * ((C ⌈t⌉₊ : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p / 2 - 1) * I) := by
            apply lintegral_runningSup_stochasticIntegral_rpow_le hComp
              (by simpa using hBcoord.2 j j) (hNint i j) κ hκ' hZ (C ⌈t⌉₊) hp t
            exact hV i j
        _ ≤ κ * ((C ⌈t⌉₊ : ℝ≥0∞) ^ p *
            ((1 + (⌈t⌉₊ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ^ p * I) := by gcongr
        _ ≤ (1 + κ : ℝ≥0∞) * ((C ⌈t⌉₊ : ℝ≥0∞) ^ p *
            ((1 + (⌈t⌉₊ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ^ p * I) := by
            gcongr
            exact le_add_left le_rfl
        _ = (A ⌈t⌉₊ : ℝ≥0∞) * I := by
            simp only [A, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one,
              ENNReal.coe_rpow_of_nonneg _ hp0, mul_assoc]
    have hbX (i : Fin d) : IsStronglyProgressive 𝓕 fun s ω ↦ b s (X ω) i :=
      isStronglyProgressive_comp_of_isProgressiveFunctional
        (hb.apply (continuous_apply i)) hX
    have hbY (i : Fin d) : IsStronglyProgressive 𝓕 fun s ω ↦ b s (Y ω) i :=
      isStronglyProgressive_comp_of_isProgressiveFunctional
        (hb.apply (continuous_apply i)) hY
    have hWprog (i : Fin d) : IsStronglyProgressive 𝓕 (W i) := (hbX i).sub (hbY i)
    have hDprog (i : Fin d) : IsStronglyProgressive 𝓕 (D i) :=
      isStronglyProgressive_integral_Ioc (hWprog i)
    have hintX (i : Fin d) (ω : Ω) (hω : ∀ u : ℝ≥0,
        ∫⁻ s in Set.Ioc 0 u, (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ)
          ∂lebesgueNNReal < ∞) (u : ℝ≥0) :
        IntegrableOn (fun s ↦ b s (X ω) i) (Set.Ioc 0 u) lebesgueNNReal := by
      apply integrableOn_of_lintegral_enorm_le
        ((IsStronglyProgressive.measurable_uncurry (hbX i)).comp
          (measurable_id.prodMk measurable_const)) (hω u)
      intro s
      exact (Finset.single_le_sum_of_canonicallyOrdered
        (f := fun i' ↦ ‖b s (X ω) i'‖ₑ) (Finset.mem_univ i)).trans (le_add_left le_rfl)
    have hintY (i : Fin d) (ω : Ω) (hω : ∀ u : ℝ≥0,
        ∫⁻ s in Set.Ioc 0 u, (∑ i, ∑ j, ‖σ s (Y ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (Y ω) i‖ₑ)
          ∂lebesgueNNReal < ∞) (u : ℝ≥0) :
        IntegrableOn (fun s ↦ b s (Y ω) i) (Set.Ioc 0 u) lebesgueNNReal := by
      apply integrableOn_of_lintegral_enorm_le
        ((IsStronglyProgressive.measurable_uncurry (hbY i)).comp
          (measurable_id.prodMk measurable_const)) (hω u)
      intro s
      exact (Finset.single_le_sum_of_canonicallyOrdered
        (f := fun i' ↦ ‖b s (Y ω) i'‖ₑ) (Finset.mem_univ i)).trans (le_add_left le_rfl)
    have hDcont (i : Fin d) : ∀ᵐ ω ∂P, Continuous fun u ↦ D i u ω := by
      filter_upwards [hIntX, hIntY] with ω hωX hωY
      apply continuous_integral_Ioc
      intro u
      exact (hintX i ω hωX u).sub (hintY i ω hωY u)
    have hDmoment (i : Fin d) : ∫⁻ ω, runningSup (D i) t ω ^ p ∂P ≤ (A ⌈t⌉₊ : ℝ≥0∞) * I := by
      have htimeD : (t : ℝ≥0∞) ^ (p - 1) ≤
          ((1 + (⌈t⌉₊ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ^ p := htime _ (by linarith) (by linarith)
      calc ∫⁻ ω, runningSup (D i) t ω ^ p ∂P
          ≤ (C ⌈t⌉₊ : ℝ≥0∞) ^ p * (t : ℝ≥0∞) ^ (p - 1) * I :=
            lintegral_runningSup_integral_rpow_le P hZ (W i) (C ⌈t⌉₊) hp1 t (hW i)
        _ ≤ (C ⌈t⌉₊ : ℝ≥0∞) ^ p *
            ((1 + (⌈t⌉₊ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ^ p * I := by gcongr
        _ = (1 : ℝ≥0∞) * ((C ⌈t⌉₊ : ℝ≥0∞) ^ p *
            ((1 + (⌈t⌉₊ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ^ p * I) := by rw [one_mul]
        _ ≤ (1 + κ : ℝ≥0∞) * ((C ⌈t⌉₊ : ℝ≥0∞) ^ p *
            ((1 + (⌈t⌉₊ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ^ p * I) :=
            mul_le_mul (le_add_right le_rfl) le_rfl zero_le zero_le
        _ = (A ⌈t⌉₊ : ℝ≥0∞) * I := by
            simp only [A, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one,
              ENNReal.coe_rpow_of_nonneg _ hp0, mul_assoc]
    have hNsup (i : Fin d) (j : Fin r) : AEMeasurable (fun ω ↦ runningSup (N i j) t ω) P := by
      apply Kallenberg.Internal.StochasticCalculus.aemeasurable_runningSup (N i j)
      · intro u
        exact (((hNint i j).isContinuousLocalMartingale.stronglyAdapted u).measurable.mono
          (𝓕.le u) le_rfl).aemeasurable
      · exact (hNint i j).isContinuousLocalMartingale.continuous.mono fun ω hω ↦ hω.isRightContinuous
    have hDsup (i : Fin d) : AEMeasurable (fun ω ↦ runningSup (D i) t ω) P := by
      apply Kallenberg.Internal.StochasticCalculus.aemeasurable_runningSup (D i)
      · intro u
        exact (((hDprog i).stronglyAdapted u).measurable.mono (𝓕.le u) le_rfl).aemeasurable
      · exact (hDcont i).mono fun ω hω ↦ hω.isRightContinuous
    have hNmeas (i : Fin d) (j : Fin r) : AEMeasurable (fun ω ↦ runningSup (N i j) t ω ^ p) P :=
      (hNsup i j).pow_const p
    have hDmeas (i : Fin d) : AEMeasurable (fun ω ↦ runningSup (D i) t ω ^ p) P :=
      (hDsup i).pow_const p
    have hUsup : ∀ k, AEMeasurable (fun ω ↦ U k ω) P := by
      rintro (⟨i, j⟩ | i)
      · exact hNsup i j
      · exact hDsup i
    have hUmeas : ∀ k, AEMeasurable (fun ω ↦ U k ω ^ p) P := by
      rintro (⟨i, j⟩ | i)
      · exact hNmeas i j
      · exact hDmeas i
    have hUbound : ∀ k, ∫⁻ ω, U k ω ^ p ∂P ≤ (A ⌈t⌉₊ : ℝ≥0∞) * I := by
      rintro (⟨i, j⟩ | i)
      · exact hNmoment i j
      · exact hDmoment i
    have hrep : ∀ᵐ ω ∂P, ∀ s ≤ t, ∀ i, (S ω - T ω) s i = (X ω 0 - Y ω 0) i +
        (∑ j, N i j s ω) + D i s ω := by
      filter_upwards [hrepX, hrepY, hIntX, hIntY] with ω hωX hωY hωIntX hωIntY
      intro s hs i
      change S ω s i - T ω s i = _
      rw [hωX s i, hωY s i]
      have hDval : D i s ω = (∫ u in Set.Ioc 0 s, b u (X ω) i ∂lebesgueNNReal) -
          ∫ u in Set.Ioc 0 s, b u (Y ω) i ∂lebesgueNNReal := by
        simpa only [D, W] using
          integral_sub (hintX i ω hωIntX s) (hintY i ω hωIntY s)
      rw [hDval]
      simp only [N, one_mul, neg_one_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Pi.sub_apply]
      abel
    have hpath : ∀ᵐ ω ∂P, (S ω - T ω).runningNorm t ≤ ‖X ω 0 - Y ω 0‖ₑ + ∑ k, U k ω := by
      filter_upwards [hrep] with ω hω
      have h := runningNorm_le_add_sum_runningSup X Y S T N D t ω hω
      simpa only [U, Fintype.sum_sum_type, Fintype.sum_prod_type] using h
    have hXY0 : Measurable fun ω ↦ X ω 0 - Y ω 0 :=
      ((hX 0).sub (hY 0)).mono (𝓕.le 0) le_rfl
    have hinit : Measurable fun ω ↦ ‖X ω 0 - Y ω 0‖ₑ ^ p :=
      (measurable_enorm.comp hXY0).pow_const p
    have hsum : AEMeasurable (fun ω ↦ ∑ k, U k ω ^ p) P :=
      Finset.aemeasurable_fun_sum _ fun k _ ↦ hUmeas k
    have hsumPow : AEMeasurable (fun ω ↦ (∑ k, U k ω) ^ p) P :=
      (Finset.aemeasurable_fun_sum _ fun k _ ↦ hUsup k).pow_const p
    have hKcast : (K : ℝ≥0∞) = (2 : ℝ≥0∞) ^ ((nCard : ℝ) * (p - 1)) := by
      exact ENNReal.coe_rpow_of_nonneg _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp1))
    have hncard : nCard = Fintype.card ((Fin d × Fin r) ⊕ Fin d) := rfl
    change ∫⁻ ω, (S ω - T ω).runningNorm t ^ p ∂P ≤ 2 * ∫⁻ ω, ‖X ω 0 - Y ω 0‖ₑ ^ p ∂P +
      c t * I
    calc ∫⁻ ω, (S ω - T ω).runningNorm t ^ p ∂P
        ≤ ∫⁻ ω, (‖X ω 0 - Y ω 0‖ₑ + ∑ k, U k ω) ^ p ∂P := by
          apply lintegral_mono_ae
          filter_upwards [hpath] with ω hω
          exact ENNReal.rpow_le_rpow hω hp0
      _ ≤ ∫⁻ ω, (2 * ‖X ω 0 - Y ω 0‖ₑ ^ p + Cadd * (∑ k, U k ω) ^ p) ∂P := by
          apply lintegral_mono
          intro ω
          exact hCadd _ _
      _ = 2 * (∫⁻ ω, ‖X ω 0 - Y ω 0‖ₑ ^ p ∂P) + Cadd * ∫⁻ ω, (∑ k, U k ω) ^ p ∂P := by
          rw [lintegral_add_left' (hinit.aemeasurable.const_mul 2),
            lintegral_const_mul _ hinit, lintegral_const_mul'' _ hsumPow]
      _ ≤ 2 * (∫⁻ ω, ‖X ω 0 - Y ω 0‖ₑ ^ p ∂P) +
          Cadd * ((K : ℝ≥0∞) * (nCard : ℝ≥0∞) * ((A ⌈t⌉₊ : ℝ≥0∞) * I)) := by
          have hsumBound := lintegral_sum_rpow_le_of_forall U hp1 hUmeas hUbound
          rw [← hKcast, ← hncard] at hsumBound
          gcongr
      _ = 2 * (∫⁻ ω, ‖X ω 0 - Y ω 0‖ₑ ^ p ∂P) + c t * I := by
          simp only [c, ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc]

end Kallenberg.Internal.StochasticEquations
