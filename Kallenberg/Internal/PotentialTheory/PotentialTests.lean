/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.PotentialTheory.GreenSymmetry
import Kallenberg.PotentialTheory.SuperharmonicFunctions
import Kallenberg.Internal.PotentialTheory.PotentialKilledTransition
import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results: Recovery on continuous local tests

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Sweeping`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- For an interior point `y` of `D`, the killed transition of a bounded continuous function `f`
tends to `f y` as the time tends to `0` from the right. -/
theorem PotentialTests.killedTransitionENNReal_tendsto_of_mem
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hc : Continuous f) {M : ℝ≥0} (hb : ∀ y, f y ≤ (M : ℝ≥0∞))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) :
    Tendsto (fun s : ℝ≥0 ↦
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y)
      (𝓝[>] 0) (𝓝 (f y)) := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hS (s : ℝ≥0) : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      (s : WithTop ℝ≥0) < domainExitTime D ω} :=
    measurableSet_lt (WithTop.measurable_coe.comp measurable_const) (measurable_domainExitTime hD)
  let F : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun s ω ↦
    {ω | (s : WithTop ℝ≥0) < domainExitTime D ω}.indicator (fun ω ↦ f (ω.1 s)) ω
  have hF_eq : ∀ s : ℝ≥0, killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y =
      ∫⁻ ω, F s ω ∂Q y := fun s ↦ (lintegral_indicator (hS s) (fun ω ↦ f (ω.1 s))).symm
  have hmeas : ∀ s : ℝ≥0, Measurable (F s) := fun s ↦
    (hc.measurable.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval s)).indicator (hS s)
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ∀ᵐ ω ∂Q y, F s ω ≤ (M : ℝ≥0∞) := by
    refine Eventually.of_forall fun s ↦ ae_of_all _ fun ω ↦ ?_
    by_cases hω : (s : WithTop ℝ≥0) < domainExitTime D ω
    · simp only [F]
      rw [Set.indicator_of_mem (show ω ∈ {ω | (s : WithTop ℝ≥0) < domainExitTime D ω} from hω)]
      exact hb (ω.1 s)
    · simp only [F]
      rw [Set.indicator_of_notMem (show ω ∉ {ω | (s : WithTop ℝ≥0) < domainExitTime D ω} from hω)]
      exact zero_le
  have hfin : ∫⁻ ω, (M : ℝ≥0∞) ∂Q y ≠ ∞ := by
    rw [lintegral_const, @measure_univ _ _ (Q y) (hT.isMarkovKernel.isProbabilityMeasure y), mul_one]
    exact ENNReal.coe_ne_top
  have hlim : ∀ᵐ ω ∂Q y, Tendsto (fun s : ℝ≥0 ↦ F s ω) (𝓝[>] (0 : ℝ≥0)) (𝓝 (f (ω.1 0))) := by
    filter_upwards [hT.ae_eval_zero y] with ω hω0
    have hpos : (0 : WithTop ℝ≥0) < domainExitTime D ω :=
      domainExitTime_pos_of_mem hD (by rw [hω0]; exact hy)
    have hlt : ∀ᶠ s : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), (s : WithTop ℝ≥0) < domainExitTime D ω := by
      cases hζ : domainExitTime D ω with
      | top => exact Eventually.of_forall fun s ↦ WithTop.coe_lt_top s
      | coe c =>
        have hc' : (0 : ℝ≥0) < c := WithTop.coe_lt_coe.1 (by simpa [hζ] using hpos)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hc')] with s hs
        exact WithTop.coe_lt_coe.2 hs
    have hcont : Tendsto (fun s : ℝ≥0 ↦ f (ω.1 s)) (𝓝[>] (0 : ℝ≥0)) (𝓝 (f (ω.1 0))) :=
      ((hc.comp ω.2).tendsto 0).mono_left nhdsWithin_le_nhds
    refine hcont.congr' ?_
    filter_upwards [hlt] with s hs
    simp only [F]
    rw [Set.indicator_of_mem (show ω ∈ {ω | (s : WithTop ℝ≥0) < domainExitTime D ω} from hs)]
  have hDCT := tendsto_lintegral_filter_of_dominated_convergence (μ := Q y)
    (F := F) (f := fun ω ↦ f (ω.1 0)) (bound := fun _ ↦ (M : ℝ≥0∞))
    (Eventually.of_forall hmeas) hbound hfin hlim
  have hlim_eq : ∫⁻ ω, f (ω.1 0) ∂Q y = f y := by
    calc
      ∫⁻ ω, f (ω.1 0) ∂Q y = ∫⁻ _ω : ContinuousPath (EuclideanSpace ℝ (Fin d)), f y ∂Q y := by
        refine lintegral_congr_ae ?_
        filter_upwards [hT.ae_eval_zero y] with ω hω
        rw [hω]
      _ = f y := by
        rw [lintegral_const, @measure_univ _ _ (Q y) (hT.isMarkovKernel.isProbabilityMeasure y), mul_one]
  rw [← hlim_eq]
  simpa only [hF_eq] using hDCT

/-- If `t` lies in the ball of radius `ε` around `0`, then `(0, t]` lies in that ball. -/
private lemma PotentialTests.Ioc_subset_ball_inter_of_mem_ball
    {t : ℝ≥0} {ε : ℝ} (hball_t : t ∈ Metric.ball (0 : ℝ≥0) ε) :
    Set.Ioc 0 t ⊆ Metric.ball (0 : ℝ≥0) ε ∩ Set.Ioi 0 := by
  intro s hs
  refine ⟨?_, hs.1⟩
  rw [Metric.mem_ball, NNReal.dist_eq]
  have ht_dist : dist t (0 : ℝ≥0) < ε := Metric.mem_ball.1 hball_t
  have ht_lt : (t : ℝ) < ε := by
    rwa [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg] at ht_dist
  have hs_le : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs.2
  simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
  exact lt_of_le_of_lt hs_le ht_lt

/-- If a function on `ℝ≥0` tends to `L` as `s → 0+`, then its averages over `(0, t]`
tend to `L` as `t → 0+`. -/
theorem PotentialTests.tendsto_inv_mul_lintegral_Ioc
    {g : ℝ≥0 → ℝ≥0∞} {L : ℝ≥0∞} (hg : Tendsto g (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal)
      (𝓝[>] 0) (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨a', haa', ha'L⟩ := exists_between ha
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), a' < g s := (tendsto_order.1 hg).1 a' ha'L
    rcases Metric.mem_nhdsWithin_iff.1 hev with ⟨ε, hε, hball⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ≥0) hε),
      self_mem_nhdsWithin] with t hball_t ht_pos
    have htIoc_sub := PotentialTests.Ioc_subset_ball_inter_of_mem_ball hball_t
    have hmono : (a' : ℝ≥0∞) * (t : ℝ≥0∞) ≤ ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal := by
      calc
        (a' : ℝ≥0∞) * (t : ℝ≥0∞) = ∫⁻ _s in Set.Ioc 0 t, (a' : ℝ≥0∞) ∂lebesgueNNReal := by
          rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
          simp
        _ ≤ ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
          exact le_of_lt (hball (htIoc_sub hs))
    have hpos_t : (t : ℝ≥0∞) ≠ 0 := by
      rw [ENNReal.coe_ne_zero]
      exact ne_of_gt ht_pos
    have hcancel : (t : ℝ≥0∞)⁻¹ * ((a' : ℝ≥0∞) * (t : ℝ≥0∞)) = (a' : ℝ≥0∞) := by
      rw [mul_comm a' (t : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel hpos_t ENNReal.coe_ne_top, one_mul]
    calc a < a' := haa'
      _ = (t : ℝ≥0∞)⁻¹ * ((a' : ℝ≥0∞) * (t : ℝ≥0∞)) := hcancel.symm
      _ ≤ (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal := by gcongr
  · intro b hb
    obtain ⟨b', hLb', hb'b⟩ := exists_between hb
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), g s < b' := (tendsto_order.1 hg).2 b' hLb'
    rcases Metric.mem_nhdsWithin_iff.1 hev with ⟨ε, hε, hball⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ≥0) hε),
      self_mem_nhdsWithin] with t hball_t ht_pos
    have htIoc_sub := PotentialTests.Ioc_subset_ball_inter_of_mem_ball hball_t
    have hmono : ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal ≤ (b' : ℝ≥0∞) * (t : ℝ≥0∞) := by
      calc
        ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal ≤ ∫⁻ _s in Set.Ioc 0 t, (b' : ℝ≥0∞) ∂lebesgueNNReal := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
          exact le_of_lt (hball (htIoc_sub hs))
        _ = (b' : ℝ≥0∞) * (t : ℝ≥0∞) := by
          rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
          simp
    have hpos_t : (t : ℝ≥0∞) ≠ 0 := by
      rw [ENNReal.coe_ne_zero]
      exact ne_of_gt ht_pos
    have hcancel : (t : ℝ≥0∞)⁻¹ * ((b' : ℝ≥0∞) * (t : ℝ≥0∞)) = (b' : ℝ≥0∞) := by
      rw [mul_comm b' (t : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel hpos_t ENNReal.coe_ne_top, one_mul]
    calc (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal
        ≤ (t : ℝ≥0∞)⁻¹ * ((b' : ℝ≥0∞) * (t : ℝ≥0∞)) := by gcongr
      _ = (b' : ℝ≥0∞) := hcancel
      _ < b := hb'b

/-- If `c` is a nonnegative constant, the killed transition commutes with multiplication by `c`. -/
private lemma PotentialTests.killedTransitionENNReal_const_mul
    (hD : IsOpen D) (t : ℝ≥0) (c : ℝ≥0∞)
    {h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h)
    (y : EuclideanSpace ℝ (Fin d)) :
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t (fun z ↦ c * h z) y =
      c * killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t h y := by
  have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      (t : WithTop ℝ≥0) < domainExitTime D ω} :=
    measurableSet_lt (WithTop.measurable_coe.comp measurable_const) (measurable_domainExitTime hD)
  have hhω : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ h (ω.1 t) :=
    hh.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t)
  have hind : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}.indicator (fun ω ↦ h (ω.1 t)) ω :=
    hhω.indicator hS
  calc
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t (fun z ↦ c * h z) y
        = ∫⁻ ω, {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}.indicator
            (fun ω ↦ c * h (ω.1 t)) ω ∂Q y :=
          (lintegral_indicator hS (fun ω ↦ c * h (ω.1 t))).symm
    _ = ∫⁻ ω, c * ({ω | (t : WithTop ℝ≥0) < domainExitTime D ω}.indicator
            (fun ω ↦ h (ω.1 t)) ω) ∂Q y := by
          refine lintegral_congr fun ω ↦ ?_
          by_cases hω : ω ∈ {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}
          · rw [Set.indicator_of_mem (f := fun ω ↦ c * h (ω.1 t)) hω,
              Set.indicator_of_mem (f := fun ω ↦ h (ω.1 t)) hω]
          · rw [Set.indicator_of_notMem (f := fun ω ↦ c * h (ω.1 t)) hω,
              Set.indicator_of_notMem (f := fun ω ↦ h (ω.1 t)) hω, mul_zero]
    _ = c * ∫⁻ ω, {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}.indicator
            (fun ω ↦ h (ω.1 t)) ω ∂Q y :=
          lintegral_const_mul c hind
    _ = c * killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t h y := by
          rw [lintegral_indicator hS (fun ω ↦ h (ω.1 t))]
          rfl

/-- The Green potential of the Dirac measure at `x` is the Green function `g^D(x, ·)`. -/
private lemma PotentialTests.greenPotential_dirac
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (x : EuclideanSpace ℝ (Fin d)) :
    greenPotential Q D (Measure.dirac x) = fun z ↦ greenFunction Q D x z := by
  funext z
  have hmeas : Measurable fun w : EuclideanSpace ℝ (Fin d) ↦ greenFunction Q D z w :=
    (measurable_greenFunction hQ hD).comp (measurable_const.prodMk measurable_id)
  calc
    greenPotential Q D (Measure.dirac x) z
        = ∫⁻ w, greenFunction Q D z w ∂Measure.dirac x := rfl
    _ = greenFunction Q D z x := lintegral_dirac' x hmeas
    _ = greenFunction Q D x z := greenFunction_comm hQ hD z x

/-- For `y ∈ D`, the killed transition of `f` at time `s` is bounded by `M g^D(x, y)`. -/
theorem PotentialTests.killedTransitionENNReal_le_greenFunction
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {M : ℝ≥0}
    (hw : ∀ y, f y ≤ (M : ℝ≥0∞) * greenFunction Q D x y)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) (s : ℝ≥0) :
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y ≤
      (M : ℝ≥0∞) * greenFunction Q D x y := by
  have hexc : IsExcessiveOn Q (greenPotential Q D (Measure.dirac x)) D :=
    isExcessiveOn_greenPotential hQ hD (Measure.dirac x)
  have hgp := PotentialTests.greenPotential_dirac hQ hD x
  have hgf_meas : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ greenFunction Q D x z :=
    (measurable_greenFunction hQ hD).comp (measurable_const.prodMk measurable_id)
  have hmono : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y ≤
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s
        (fun z ↦ (M : ℝ≥0∞) * greenFunction Q D x z) y :=
    killedTransitionENNReal_mono s hw y
  calc
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y
        ≤ killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s
            (fun z ↦ (M : ℝ≥0∞) * greenFunction Q D x z) y := hmono
    _ = (M : ℝ≥0∞) * killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s
            (fun z ↦ greenFunction Q D x z) y :=
          PotentialTests.killedTransitionENNReal_const_mul hD s (M : ℝ≥0∞) hgf_meas y
    _ = (M : ℝ≥0∞) * killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s
            (greenPotential Q D (Measure.dirac x)) y := by rw [hgp]
    _ ≤ (M : ℝ≥0∞) * greenPotential Q D (Measure.dirac x) y := by
          gcongr
          exact hexc.le s y hy
    _ = (M : ℝ≥0∞) * greenFunction Q D x y := by rw [hgp]

/-- The killed transition operator is jointly measurable in time and the starting point. -/
theorem PotentialTests.measurable_killedTransitionENNReal_prod
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) p.1 f p.2 := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have potentialTestsMarkov : IsMarkovKernel Q := hT.isMarkovKernel
  let κ : Kernel (ℝ≥0 × EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    Q.comap Prod.snd measurable_snd
  have hsm : Measurable fun p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      f (p.2.1 p.1) :=
    hf.comp (measurable_uncurry_of_continuous_of_measurable
      (u := fun (s : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 s)
      (fun ω ↦ ω.2) (fun s ↦ Kallenberg.Internal.LocalTime.measurable_continuousPath_eval s))
  have hset : MeasurableSet
      {p : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        (p.1.1 : WithTop ℝ≥0) < domainExitTime D p.2} :=
    measurableSet_lt (WithTop.measurable_coe.comp (measurable_fst.comp measurable_fst))
      ((measurable_domainExitTime hD).comp measurable_snd)
  let F : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun p ↦ {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      (p.1.1 : WithTop ℝ≥0) < domainExitTime D ω}.indicator
      (fun ω ↦ f (ω.1 p.1.1)) p.2
  have hF : Measurable F := by
    have hsm' : Measurable fun p : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        f (p.2.1 p.1.1) :=
      hsm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hEq : F = {p : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        (p.1.1 : WithTop ℝ≥0) < domainExitTime D p.2}.indicator
        (fun p ↦ f (p.2.1 p.1.1)) := by
      funext p
      by_cases hp : (p.1.1 : WithTop ℝ≥0) < domainExitTime D p.2
      · rw [Set.indicator_of_mem (f := fun p ↦ f (p.2.1 p.1.1))
          (show p ∈ {p | (p.1.1 : WithTop ℝ≥0) < domainExitTime D p.2} from hp)]
        simp only [F]
        rw [Set.indicator_of_mem (f := fun ω ↦ f (ω.1 p.1.1))
          (show p.2 ∈ {ω | (p.1.1 : WithTop ℝ≥0) < domainExitTime D ω} from hp)]
      · rw [Set.indicator_of_notMem (f := fun p ↦ f (p.2.1 p.1.1))
          (show p ∉ {p | (p.1.1 : WithTop ℝ≥0) < domainExitTime D p.2} from hp)]
        simp only [F]
        rw [Set.indicator_of_notMem (f := fun ω ↦ f (ω.1 p.1.1))
          (show p.2 ∉ {ω | (p.1.1 : WithTop ℝ≥0) < domainExitTime D ω} from hp)]
    rw [hEq]
    exact hsm'.indicator hset
  have hint : Measurable fun a : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ ω, F (a, ω) ∂κ a := hF.lintegral_kernel_prod_right' (κ := κ)
  have hEq : (fun a : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ ∫⁻ ω, F (a, ω) ∂κ a) =
      fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) p.1 f p.2 := by
    funext p
    have hSp : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        (p.1 : WithTop ℝ≥0) < domainExitTime D ω} :=
      measurableSet_lt (WithTop.measurable_coe.comp measurable_const) (measurable_domainExitTime hD)
    change (∫⁻ ω, F (p, ω) ∂Q p.2) = _
    show (∫⁻ ω, {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        (p.1 : WithTop ℝ≥0) < domainExitTime D ω}.indicator (fun ω ↦ f (ω.1 p.1)) ω ∂Q p.2) =
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) p.1 f p.2
    exact lintegral_indicator hSp (fun ω ↦ f (ω.1 p.1))
  rw [← hEq]
  exact hint

/-- For each time `t`, the time average of the killed transition is measurable in the starting
point. -/
theorem PotentialTests.measurable_lintegral_Ioc_killedTransitionENNReal
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : Measurable f) (t : ℝ≥0) :
    Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ s in Set.Ioc 0 t,
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y ∂lebesgueNNReal := by
  have hJ := PotentialTests.measurable_killedTransitionENNReal_prod hQ hD hf
  have hH : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 ↦
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) p.2 f p.1 :=
    hJ.comp measurable_swap
  have hSet : MeasurableSet ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.Ioc (0 : ℝ≥0) t) :=
    MeasurableSet.univ.prod measurableSet_Ioc
  have hG : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 ↦
      (Set.univ ×ˢ Set.Ioc (0 : ℝ≥0) t).indicator
        (fun p ↦ killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) p.2 f p.1) p :=
    hH.indicator hSet
  have hEq : (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ s in Set.Ioc 0 t,
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y ∂lebesgueNNReal) =
      fun y : EuclideanSpace ℝ (Fin d) ↦
        ∫⁻ s, (Set.univ ×ˢ Set.Ioc (0 : ℝ≥0) t).indicator
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 ↦
            killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) p.2 f p.1) (y, s)
          ∂lebesgueNNReal := by
    funext y
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem (f := fun s ↦
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y) hs,
        Set.indicator_of_mem (f := fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 ↦
          killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) p.2 f p.1)
          (show (y, s) ∈ Set.univ ×ˢ Set.Ioc (0 : ℝ≥0) t from ⟨trivial, hs⟩)]
    · rw [Set.indicator_of_notMem (f := fun s ↦
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y) hs,
        Set.indicator_of_notMem (f := fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 ↦
          killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) p.2 f p.1)
          (show (y, s) ∉ Set.univ ×ˢ Set.Ioc (0 : ℝ≥0) t from fun h ↦ hs h.2)]
  rw [hEq]
  exact hG.lintegral_prod_right'

/-- Multiplication by `t⁻¹` cancels a factor `t : ℝ≥0` in `ℝ≥0∞`. -/
private lemma PotentialTests.inv_mul_mul_le (t : ℝ≥0) (c : ℝ≥0∞) :
    (t : ℝ≥0∞)⁻¹ * (c * (t : ℝ≥0∞)) ≤ c := by
  by_cases ht : t = 0
  · subst ht
    simp
  · have ht0 : (t : ℝ≥0∞) ≠ 0 := by rwa [ENNReal.coe_ne_zero]
    rw [mul_comm c (t : ℝ≥0∞), ← mul_assoc,
      ENNReal.inv_mul_cancel ht0 ENNReal.coe_ne_top, one_mul]

/-- For `y ∈ D`, the time average of the killed transition is bounded by `M g^D(x, y)`. -/
theorem PotentialTests.inv_mul_lintegral_Ioc_le_greenFunction
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {M : ℝ≥0}
    (hw : ∀ y, f y ≤ (M : ℝ≥0∞) * greenFunction Q D x y)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) (t : ℝ≥0) :
    (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 t,
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y
          ∂lebesgueNNReal ≤
      (M : ℝ≥0∞) * greenFunction Q D x y := by
  have hstep : ∀ s ∈ Set.Ioc 0 t,
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y ≤
        (M : ℝ≥0∞) * greenFunction Q D x y :=
    fun s _ ↦ PotentialTests.killedTransitionENNReal_le_greenFunction hQ hD hw hy s
  have hmono : ∫⁻ s in Set.Ioc 0 t,
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y ∂lebesgueNNReal ≤
      ((M : ℝ≥0∞) * greenFunction Q D x y) * (t : ℝ≥0∞) := by
    calc
      _ ≤ ∫⁻ _s in Set.Ioc 0 t, (M : ℝ≥0∞) * greenFunction Q D x y ∂lebesgueNNReal :=
        setLIntegral_mono' measurableSet_Ioc hstep
      _ = ((M : ℝ≥0∞) * greenFunction Q D x y) * (t : ℝ≥0∞) := by
        rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        simp
  calc
    (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 t,
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y ∂lebesgueNNReal ≤
        (t : ℝ≥0∞)⁻¹ * (((M : ℝ≥0∞) * greenFunction Q D x y) * (t : ℝ≥0∞)) := by
      gcongr
    _ ≤ (M : ℝ≥0∞) * greenFunction Q D x y := PotentialTests.inv_mul_mul_le t _

/-- Supporting computation for the proof of [kallenberg2021], Theorem 34.11: recovery of the
integral of a continuous local test `f` dominated by `M g^D(x, ·)` from the time averages of the
killed transition operator. -/
theorem PotentialTests.recover
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [SigmaFinite μ] (hm : μ Dᶜ = 0) {x : EuclideanSpace ℝ (Fin d)}
    (hx' : greenPotential Q D μ x < ⊤) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (hc : Continuous f) {M : ℝ≥0} (hb : ∀ y, f y ≤ M)
    (hw : ∀ y, f y ≤ (M : ℝ≥0∞) * greenFunction Q D x y) :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ * ∫⁻ y, ∫⁻ s in Set.Ioc 0 t,
        killedTransitionENNReal Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
          (domainExitTime D) s f y ∂lebesgueNNReal ∂μ)
      (𝓝[>] 0) (𝓝 (∫⁻ y, f y ∂μ)) := by
  have hm_D : ∀ᵐ y ∂μ, y ∈ D := by
    rw [ae_iff]
    change μ Dᶜ = 0
    exact hm
  have hf : Measurable f := hc.measurable
  have hgf_meas : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ greenFunction Q D x y :=
    (measurable_greenFunction hQ hD).comp (measurable_const.prodMk measurable_id)
  let F : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun t y ↦
    (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 t,
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y ∂lebesgueNNReal
  have hmeas_F : ∀ t : ℝ≥0, Measurable (F t) := fun t ↦
    (PotentialTests.measurable_lintegral_Ioc_killedTransitionENNReal hQ hD hf t).const_mul _
  have h_eq : ∀ t : ℝ≥0,
      (t : ℝ≥0∞)⁻¹ * ∫⁻ y, ∫⁻ s in Set.Ioc 0 t,
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y ∂lebesgueNNReal ∂μ =
      ∫⁻ y, F t y ∂μ := fun t ↦
    (lintegral_const_mul (t : ℝ≥0∞)⁻¹
      (PotentialTests.measurable_lintegral_Ioc_killedTransitionENNReal hQ hD hf t)).symm
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), ∀ᵐ y ∂μ, F t y ≤ (M : ℝ≥0∞) * greenFunction Q D x y := by
    refine Eventually.of_forall fun t ↦ ?_
    filter_upwards [hm_D] with y hy
    exact PotentialTests.inv_mul_lintegral_Ioc_le_greenFunction hQ hD hw hy t
  have hfin : ∫⁻ y, (M : ℝ≥0∞) * greenFunction Q D x y ∂μ ≠ ∞ := by
    rw [lintegral_const_mul _ hgf_meas]
    change (M : ℝ≥0∞) * greenPotential Q D μ x ≠ ∞
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hx'.ne
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun t : ℝ≥0 ↦ F t y) (𝓝[>] 0) (𝓝 (f y)) := by
    filter_upwards [hm_D] with y hy
    exact PotentialTests.tendsto_inv_mul_lintegral_Ioc
      (PotentialTests.killedTransitionENNReal_tendsto_of_mem hQ hD hc hb hy)
  have hDCT := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
    (F := F) (f := f) (bound := fun y ↦ (M : ℝ≥0∞) * greenFunction Q D x y)
    (Eventually.of_forall hmeas_F) hbound hfin hlim
  refine hDCT.congr' ?_
  filter_upwards with t
  exact (h_eq t).symm

end Kallenberg.Internal.PotentialTheory
