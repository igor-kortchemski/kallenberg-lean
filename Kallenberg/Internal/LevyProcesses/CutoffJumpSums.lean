/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.PoissonMoments
public import Kallenberg.Internal.LevyProcesses.JumpCutoff

/-! # The mean of a real Lévy process without its cut-off jumps

* `exists_mean_and_intensity`: a real Lévy process without its cut-off jumps is integrable, with a
  mean linear in time. In the Lévy–Itô representation it is the sum of a Gaussian part and of a
  limit of compensated integrals of bounded jumps, which have mean zero and bounded second moments.
* `cutoffMass`, `tsum_largeJumpCutoff_eq_cutoffMass`: the sum of the cut-off jumps up to a fixed
  time, as a measurable function of the point measure of the jumps.
* `tsum_largeJumpCutoff_shift`: the increments of the sum of the cut-off jumps. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-! ### Mean zero of elementary compensated Poisson integrals -/

private lemma isElementaryAbsLE_max_zero {S : Type*} [MeasurableSpace S] [Bornology S]
    {f g : S → ℝ} (hg : IsElementaryAbsLE f g) : IsElementaryAbsLE f (fun s => max (g s) 0) := by
  obtain ⟨C, hC⟩ := hg.exists_abs_le
  refine ⟨hg.measurable.max measurable_const, ⟨C, fun s => ?_⟩, ?_, fun s => ?_⟩
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact (max_le (le_abs_self (g s)) (abs_nonneg (g s))).trans (hC s)
  · apply hg.isBounded_support.subset
    intro s hs
    simp only [Function.mem_support, ne_eq] at hs ⊢
    intro hgs
    exact hs (by simp [hgs])
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact (max_le (le_abs_self (g s)) (abs_nonneg (g s))).trans (hg.abs_le_abs s)

private lemma isElementaryAbsLE_neg_max_zero {S : Type*} [MeasurableSpace S] [Bornology S]
    {f g : S → ℝ} (hg : IsElementaryAbsLE f g) : IsElementaryAbsLE f (fun s => max (-g s) 0) := by
  obtain ⟨C, hC⟩ := hg.exists_abs_le
  refine ⟨hg.measurable.neg.max measurable_const, ⟨C, fun s => ?_⟩, ?_, fun s => ?_⟩
  · rw [abs_of_nonneg (le_max_right _ _)]
    calc max (-g s) 0 ≤ |g s| := by
          refine max_le ?_ (abs_nonneg _)
          rw [← abs_neg]
          exact le_abs_self _
      _ ≤ C := hC s
  · apply hg.isBounded_support.subset
    intro s hs
    simp only [Function.mem_support, ne_eq] at hs ⊢
    intro hgs
    exact hs (by simp [hgs])
  · rw [abs_of_nonneg (le_max_right _ _)]
    calc max (-g s) 0 ≤ |g s| := by
          refine max_le ?_ (abs_nonneg _)
          rw [← abs_neg]
          exact le_abs_self _
      _ ≤ |f s| := hg.abs_le_abs s

/-- Elementary compensated integrals have mean zero. -/
private lemma integral_elementaryIntegral_eq_zero {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {g : S → ℝ}
    (hξ : IsPoissonProcess ξ μ P) (hg : IsElementaryAbsLE g g) :
    ∫ ω, elementaryIntegral ξ (fun _ ↦ μ) g ω ∂P = 0 := by
  let gp : S → ℝ := fun s => max (g s) 0
  let gn : S → ℝ := fun s => max (-g s) 0
  have hgp : IsElementaryAbsLE g gp := isElementaryAbsLE_max_zero hg
  have hgn : IsElementaryAbsLE g gn := isElementaryAbsLE_neg_max_zero hg
  have hgpμ : Integrable gp μ := Kallenberg.Internal.PointProcesses.integrable_of_isElementaryAbsLE ‹μ.IsBoundedlyFinite› hgp
  have hgnμ : Integrable gn μ := Kallenberg.Internal.PointProcesses.integrable_of_isElementaryAbsLE ‹μ.IsBoundedlyFinite› hgn
  have hξb := Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hμb : ∀ᵐ ω ∂P, μ.IsBoundedlyFinite := Eventually.of_forall fun _ => ‹μ.IsBoundedlyFinite›
  have hpinfo := Kallenberg.Internal.PointProcesses.aemeasurable_elementaryIntegral hξ.measurable (measurable_const (a := μ)) hξb hμb hgp
  have hninfo := Kallenberg.Internal.PointProcesses.aemeasurable_elementaryIntegral hξ.measurable (measurable_const (a := μ)) hξb hμb hgn
  have hpint : ∀ᵐ ω ∂P, Integrable gp (ξ ω) := hpinfo.2.mono fun ω h => h.1
  have hnint : ∀ᵐ ω ∂P, Integrable gn (ξ ω) := hninfo.2.mono fun ω h => h.1
  let A : Ω → ℝ := fun ω => ∫ s, gp s ∂ξ ω
  let B : Ω → ℝ := fun ω => ∫ s, gn s ∂ξ ω
  let a : ℝ := ∫ s, gp s ∂μ
  let b : ℝ := ∫ s, gn s ∂μ
  have hAmeas : AEStronglyMeasurable A P := by
    have h1 : A =ᵐ[P] fun ω => elementaryIntegral ξ (fun _ ↦ μ) gp ω + a := by
      filter_upwards [] with ω
      simp [elementaryIntegral, A, a]
    exact ((hpinfo.1.aestronglyMeasurable.add aestronglyMeasurable_const)).congr h1.symm
  have hBmeas : AEStronglyMeasurable B P := by
    have h1 : B =ᵐ[P] fun ω => elementaryIntegral ξ (fun _ ↦ μ) gn ω + b := by
      filter_upwards [] with ω
      simp [elementaryIntegral, B, b]
    exact ((hninfo.1.aestronglyMeasurable.add aestronglyMeasurable_const)).congr h1.symm
  have hA_nonneg : ∀ ω, 0 ≤ A ω := fun ω => integral_nonneg fun s => le_max_right _ _
  have hB_nonneg : ∀ ω, 0 ≤ B ω := fun ω => integral_nonneg fun s => le_max_right _ _
  have ha_nonneg : 0 ≤ a := integral_nonneg fun s => le_max_right _ _
  have hb_nonneg : 0 ≤ b := integral_nonneg fun s => le_max_right _ _
  have hA_lin : ∫⁻ ω, ‖A ω‖ₑ ∂P = ENNReal.ofReal a := by
    have h1 : ∫⁻ ω, ‖A ω‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (A ω) ∂P := by
      refine lintegral_congr fun ω => ?_
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hA_nonneg ω)]
    rw [h1]
    have hEqω : ∀ᵐ ω ∂P, ENNReal.ofReal (A ω) = ∫⁻ s, ENNReal.ofReal (gp s) ∂ξ ω := by
      filter_upwards [hpint] with ω hω
      exact ofReal_integral_eq_lintegral_ofReal hω
        (Eventually.of_forall fun s => le_max_right _ _)
    rw [lintegral_congr_ae hEqω,
      Kallenberg.Internal.PointProcesses.lintegral_lintegral_of_isPoissonProcess
        (f := fun s => ENNReal.ofReal (gp s)) hξ
        (ENNReal.measurable_ofReal.comp hgp.measurable)]
    exact (ofReal_integral_eq_lintegral_ofReal hgpμ
      (Eventually.of_forall fun s => le_max_right _ _)).symm
  have hB_lin : ∫⁻ ω, ‖B ω‖ₑ ∂P = ENNReal.ofReal b := by
    have h1 : ∫⁻ ω, ‖B ω‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (B ω) ∂P := by
      refine lintegral_congr fun ω => ?_
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hB_nonneg ω)]
    rw [h1]
    have hEqω : ∀ᵐ ω ∂P, ENNReal.ofReal (B ω) = ∫⁻ s, ENNReal.ofReal (gn s) ∂ξ ω := by
      filter_upwards [hnint] with ω hω
      exact ofReal_integral_eq_lintegral_ofReal hω
        (Eventually.of_forall fun s => le_max_right _ _)
    rw [lintegral_congr_ae hEqω,
      Kallenberg.Internal.PointProcesses.lintegral_lintegral_of_isPoissonProcess
        (f := fun s => ENNReal.ofReal (gn s)) hξ
        (ENNReal.measurable_ofReal.comp hgn.measurable)]
    exact (ofReal_integral_eq_lintegral_ofReal hgnμ
      (Eventually.of_forall fun s => le_max_right _ _)).symm
  have hAint : Integrable A P := by
    refine ⟨hAmeas, ?_⟩
    rw [HasFiniteIntegral, hA_lin]
    exact ENNReal.ofReal_lt_top
  have hBint : Integrable B P := by
    refine ⟨hBmeas, ?_⟩
    rw [HasFiniteIntegral, hB_lin]
    exact ENNReal.ofReal_lt_top
  have hAint_eq : ∫ ω, A ω ∂P = a := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hA_nonneg) hAmeas]
    rw [show (∫⁻ ω, ENNReal.ofReal (A ω) ∂P) = ENNReal.ofReal a from by
      rw [← hA_lin]
      exact lintegral_congr fun ω => by
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hA_nonneg ω)]]
    exact ENNReal.toReal_ofReal ha_nonneg
  have hBint_eq : ∫ ω, B ω ∂P = b := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hB_nonneg) hBmeas]
    rw [show (∫⁻ ω, ENNReal.ofReal (B ω) ∂P) = ENNReal.ofReal b from by
      rw [← hB_lin]
      exact lintegral_congr fun ω => by
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hB_nonneg ω)]]
    exact ENNReal.toReal_ofReal hb_nonneg
  have hg_eq : ∀ s, g s = gp s - gn s := by
    intro s
    by_cases hs : 0 ≤ g s
    · simp [gp, gn, hs]
    · have hs' : g s ≤ 0 := le_of_not_ge hs
      simp [gp, gn, hs']
  have hIgμ : (∫ s, g s ∂μ) = a - b := by
    calc ∫ s, g s ∂μ = ∫ s, (gp s - gn s) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun s => hg_eq s)
      _ = a - b := integral_sub hgpμ hgnμ
  have hEI_eq : elementaryIntegral ξ (fun _ ↦ μ) g =ᵐ[P] fun ω => A ω - B ω - (a - b) := by
    filter_upwards [hpint, hnint] with ω hpω hnω
    have hIg : (∫ s, g s ∂ξ ω) = A ω - B ω := by
      calc ∫ s, g s ∂ξ ω = ∫ s, (gp s - gn s) ∂ξ ω :=
            integral_congr_ae (Eventually.of_forall fun s => hg_eq s)
        _ = A ω - B ω := integral_sub hpω hnω
    simp [elementaryIntegral, hIg, hIgμ]
  have hEIint : Integrable (elementaryIntegral ξ (fun _ ↦ μ) g) P :=
    (Kallenberg.Internal.PointProcesses.integral_sq_compensated_elementary hξ hg).1.integrable one_le_two
  have hsplit : (∫ ω, (A ω - B ω - (a - b)) ∂P) =
      (∫ ω, A ω ∂P) - (∫ ω, B ω ∂P) - ∫ ω, (a - b) ∂P := by
    have h1 : (∫ ω, (A ω - B ω - (a - b)) ∂P) =
        (∫ ω, (A ω - B ω) ∂P) - ∫ ω, (a - b) ∂P :=
      integral_sub (μ := P) (f := fun ω => A ω - B ω) (g := fun _ : Ω => (a - b))
        (hAint.sub hBint) (integrable_const _)
    have h2 : (∫ ω, (A ω - B ω) ∂P) = (∫ ω, A ω ∂P) - ∫ ω, B ω ∂P :=
      integral_sub (μ := P) (f := A) (g := B) hAint hBint
    calc (∫ ω, (A ω - B ω - (a - b)) ∂P)
        = (∫ ω, (A ω - B ω) ∂P) - ∫ ω, (a - b) ∂P := h1
      _ = ((∫ ω, A ω ∂P) - ∫ ω, B ω ∂P) - ∫ ω, (a - b) ∂P := by rw [h2]
      _ = (∫ ω, A ω ∂P) - (∫ ω, B ω ∂P) - ∫ ω, (a - b) ∂P := rfl
  calc ∫ ω, elementaryIntegral ξ (fun _ ↦ μ) g ω ∂P
      = ∫ ω, (A ω - B ω - (a - b)) ∂P := integral_congr_ae hEI_eq
    _ = (∫ ω, A ω ∂P) - (∫ ω, B ω ∂P) - ∫ ω, (a - b) ∂P := hsplit
    _ = a - b - (a - b) * P.real Set.univ := by
        rw [integral_const, hAint_eq, hBint_eq, smul_eq_mul, mul_comm]
    _ = 0 := by
        simp [measureReal_def]

/-! ### Shell sets of jumps and the elementary shell integrand -/

/-- The set of small jumps `r < |x| ≤ 1` in the shell. -/
private def levySmallSet (r : ℝ) : Set (JumpVector (EuclideanSpace ℝ (Fin 1))) :=
  {x | r < ‖x.val‖ ∧ ‖x.val‖ ≤ 1}

/-- The set of medium jumps `1 < |x| < 2`. -/
private def levyMediumSet : Set (JumpVector (EuclideanSpace ℝ (Fin 1))) :=
  {x | 1 < ‖x.val‖ ∧ ‖x.val‖ < 2}

/-- The elementary integrand `Φ_r` giving the compensated small jump plus the compensated medium
jump. -/
private noncomputable def levyShellFunction (t : ℝ≥0) (r : ℝ) :
    ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) → ℝ :=
  fun p =>
    (Set.Ioc 0 t ×ˢ levySmallSet r).indicator (fun p => p.2.val 0) p +
      (Set.Ioc 0 t ×ˢ levyMediumSet).indicator
        (fun p => p.2.val 0 - largeJumpCutoff (p.2.val 0)) p

private lemma measurable_levySmallSet (r : ℝ) :
    MeasurableSet (levySmallSet r) := by
  have h : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin 1)) => ‖x.val‖ :=
    (JumpVector.measurable_val (E := EuclideanSpace ℝ (Fin 1))).norm
  exact (measurableSet_lt measurable_const h).inter (measurableSet_le h measurable_const)

private lemma measurable_levyMediumSet :
    MeasurableSet (levyMediumSet) := by
  have h : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin 1)) => ‖x.val‖ :=
    (JumpVector.measurable_val (E := EuclideanSpace ℝ (Fin 1))).norm
  exact (measurableSet_lt measurable_const h).inter (measurableSet_lt h measurable_const)

private lemma isBounded_levySmallSet {r : ℝ} (hr : 0 < r) :
    Bornology.IsBounded (levySmallSet r) :=
  (isBounded_setOf_lt_norm (E := EuclideanSpace ℝ (Fin 1)) hr).subset fun _ hx => hx.1

private lemma isBounded_levyMediumSet :
    Bornology.IsBounded (levyMediumSet) :=
  (isBounded_setOf_lt_norm (E := EuclideanSpace ℝ (Fin 1)) zero_lt_one).subset fun _ hx => hx.1

private lemma abs_sub_jumpCutoff_le (x : ℝ) : |x - largeJumpCutoff x| ≤ |x| := by
  have h0 : (0 : ℝ) ≤ max 0 (min 1 (|x| - 1)) := le_max_left _ _
  have h1 : max (0 : ℝ) (min 1 (|x| - 1)) ≤ 1 :=
    max_le (by norm_num) (min_le_left _ _)
  have hfun : x - largeJumpCutoff x = x * (1 - max 0 (min 1 (|x| - 1))) := by
    unfold largeJumpCutoff
    ring
  rw [hfun, abs_mul]
  have h2 : |1 - max (0 : ℝ) (min 1 (|x| - 1))| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact mul_le_of_le_one_right (abs_nonneg x) h2

private lemma levyShellFunction_isElementaryAbsLE (t : ℝ≥0) {r : ℝ} (hr0 : 0 < r) :
    IsElementaryAbsLE (levyShellFunction t r) (levyShellFunction t r) := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hcoord : Measurable (fun p : ℝ≥0 × JumpVector E => p.2.val 0) := by
    have h : Measurable (fun v : E => v.ofLp 0) := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
    exact h.comp (JumpVector.measurable_val.comp measurable_snd)
  have hA1 : MeasurableSet (Set.Ioc 0 t ×ˢ levySmallSet r) :=
    measurableSet_Ioc.prod (measurable_levySmallSet r)
  have hA2 : MeasurableSet (Set.Ioc 0 t ×ˢ levyMediumSet) :=
    measurableSet_Ioc.prod measurable_levyMediumSet
  have hmeas : Measurable (levyShellFunction t r) := by
    unfold levyShellFunction
    exact (hcoord.indicator hA1).add ((hcoord.sub (continuous_largeJumpCutoff.measurable.comp hcoord)).indicator hA2)
  have hsupp : Bornology.IsBounded (Function.support (levyShellFunction t r)) := by
    have hb1 : Bornology.IsBounded (Set.Ioc 0 t ×ˢ levySmallSet r) :=
      (Metric.isBounded_Ioc 0 t).prod (isBounded_levySmallSet hr0)
    have hb2 : Bornology.IsBounded (Set.Ioc 0 t ×ˢ levyMediumSet) :=
      (Metric.isBounded_Ioc 0 t).prod isBounded_levyMediumSet
    refine (hb1.union hb2).subset ?_
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp
    by_contra hnot
    have hp1 : p ∉ Set.Ioc 0 t ×ˢ levySmallSet r := fun h => hnot (Or.inl h)
    have hp2 : p ∉ Set.Ioc 0 t ×ˢ levyMediumSet := fun h => hnot (Or.inr h)
    apply hp
    simp [levyShellFunction, Set.indicator, hp1, hp2]
  refine ⟨hmeas, ⟨2, fun p => ?_⟩, hsupp, fun p => le_rfl⟩
  unfold levyShellFunction
  by_cases h1 : p ∈ Set.Ioc 0 t ×ˢ levySmallSet r
  · have h2 : p ∉ Set.Ioc 0 t ×ˢ levyMediumSet := by
      rintro ⟨-, hx⟩
      exact absurd hx.1 (not_lt.mpr h1.2.2)
    rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
    have hle : |p.2.val 0| ≤ ‖p.2.val‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (x := p.2.val) (0 : Fin 1)
    exact (hle.trans h1.2.2).trans (by norm_num)
  · have h1' : (Set.Ioc 0 t ×ˢ levySmallSet r).indicator (fun p => p.2.val 0) p = 0 :=
      Set.indicator_of_notMem h1 _
    rw [h1', zero_add]
    by_cases h2 : p ∈ Set.Ioc 0 t ×ˢ levyMediumSet
    · rw [Set.indicator_of_mem h2]
      have hle : |p.2.val 0 - largeJumpCutoff (p.2.val 0)| ≤ |p.2.val 0| := abs_sub_jumpCutoff_le _
      have hnorm : |p.2.val 0| ≤ ‖p.2.val‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (x := p.2.val) (0 : Fin 1)
      exact (hle.trans hnorm).trans h2.2.2.le
    · rw [Set.indicator_of_notMem h2]
      simp

/-- The integral of a function of the jump over the jumps in `(0, t]`, for the intensity `λ ⊗ ν`, is
`t` times its integral for `ν`. -/
lemma setLIntegral_levyIntensity_Ioc_prod_univ {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {ν : Measure E} [SFinite ν] (t : ℝ≥0) {f : JumpVector E → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p in Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E)),
        f p.2 ∂(levyIntensity ν) = (t : ℝ≥0∞) * ∫⁻ x, f x ∂(ν.comap JumpVector.val) := by
  let : SFinite (ν.comap JumpVector.val) := sfinite_comap_jumpVector_val (ν := ν)
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hmeas : Measurable fun p : ℝ≥0 × JumpVector E => f p.2 :=
    hf.comp measurable_snd
  rw [levyIntensity, setLIntegral_prod _ hmeas.aemeasurable]
  simp only [Measure.restrict_univ]
  rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  rw [show ((0 : ℝ≥0) : ℝ≥0∞) = 0 by simp, tsub_zero, mul_comm]

private lemma levyShellFunction_sq_pointwise_le (t : ℝ≥0) {r : ℝ}
    (p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) :
    ENNReal.ofReal (levyShellFunction t r p ^ 2) ≤
      4 * (Set.Ioc 0 t ×ˢ Set.univ).indicator
        (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) => min (‖p.2.val‖ₑ ^ 2) 1) p := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hcoord_le : |p.2.val 0| ≤ ‖p.2.val‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (x := p.2.val) (0 : Fin 1)
  by_cases ht : p.1 ∈ Set.Ioc 0 t
  · have hind : (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E))).indicator
        (fun p : ℝ≥0 × JumpVector E => min (‖p.2.val‖ₑ ^ 2) 1) p =
        min (‖p.2.val‖ₑ ^ 2) 1 := by
      rw [Set.indicator_of_mem (show p ∈ Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E)) from ⟨ht, trivial⟩)]
    rw [hind]
    by_cases h1 : p ∈ Set.Ioc 0 t ×ˢ levySmallSet r
    · have h2 : p ∉ Set.Ioc 0 t ×ˢ levyMediumSet := by
        rintro ⟨-, hx⟩
        exact absurd hx.1 (not_lt.mpr h1.2.2)
      have hval : levyShellFunction t r p = p.2.val 0 := by
        unfold levyShellFunction
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
      rw [hval]
      have hsq_eq : ENNReal.ofReal ((p.2.val 0) ^ 2) = ‖p.2.val 0‖ₑ ^ 2 := by
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [hsq_eq]
      have hle1 : ‖p.2.val 0‖ₑ ^ 2 ≤ ‖p.2.val‖ₑ ^ 2 := by
        have h := PiLp.enorm_apply_le (p := 2) (x := p.2.val) (0 : Fin 1)
        gcongr
      have hle2 : ‖p.2.val 0‖ₑ ^ 2 ≤ 1 := by
        have hle : ‖p.2.val 0‖ₑ ≤ 1 := by
          have h2e : ‖p.2.val 0‖ₑ ≤ ‖p.2.val‖ₑ := by
            simpa using PiLp.enorm_apply_le (p := 2) (x := p.2.val) (0 : Fin 1)
          have h1e : ‖p.2.val‖ₑ ≤ 1 := by
            rw [enorm_eq_nnnorm]
            exact_mod_cast h1.2.2
          exact h2e.trans h1e
        calc ‖p.2.val 0‖ₑ ^ 2 ≤ 1 ^ 2 := by gcongr
          _ = 1 := by norm_num
      have hmin : ‖p.2.val 0‖ₑ ^ 2 ≤ min (‖p.2.val‖ₑ ^ 2) 1 := le_min hle1 hle2
      exact hmin.trans (le_mul_of_one_le_left' (by norm_num))
    · have h1' : (Set.Ioc 0 t ×ˢ levySmallSet r).indicator
          (fun p : ℝ≥0 × JumpVector E => p.2.val 0) p = 0 :=
        Set.indicator_of_notMem h1 _
      by_cases h2 : p ∈ Set.Ioc 0 t ×ˢ levyMediumSet
      · have hval : levyShellFunction t r p = p.2.val 0 - largeJumpCutoff (p.2.val 0) := by
          unfold levyShellFunction
          rw [h1', zero_add, Set.indicator_of_mem h2]
        rw [hval]
        have habs : |p.2.val 0 - largeJumpCutoff (p.2.val 0)| ≤ 2 := by
          exact (abs_sub_jumpCutoff_le _).trans (hcoord_le.trans h2.2.2.le)
        have hsq : (p.2.val 0 - largeJumpCutoff (p.2.val 0)) ^ 2 ≤ 4 := by
          have h1' : (p.2.val 0 - largeJumpCutoff (p.2.val 0)) ^ 2 ≤ 2 ^ 2 := by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
          have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
          linarith
        have hle1 : (1 : ℝ≥0∞) ≤ ‖p.2.val‖ₑ := by
          rw [enorm_eq_nnnorm]
          exact_mod_cast h2.2.1.le
        have hmin : (1 : ℝ≥0∞) ≤ min (‖p.2.val‖ₑ ^ 2) 1 := by
          refine le_min ?_ le_rfl
          calc (1 : ℝ≥0∞) = 1 * 1 := by simp
            _ ≤ ‖p.2.val‖ₑ * ‖p.2.val‖ₑ := by gcongr
            _ = ‖p.2.val‖ₑ ^ 2 := (sq _).symm
        calc ENNReal.ofReal ((p.2.val 0 - largeJumpCutoff (p.2.val 0)) ^ 2)
            ≤ ENNReal.ofReal 4 := ENNReal.ofReal_le_ofReal hsq
          _ = 4 := by norm_num
          _ = 4 * 1 := by ring
          _ ≤ 4 * min (‖p.2.val‖ₑ ^ 2) 1 := by gcongr
      · have h2' : (Set.Ioc 0 t ×ˢ levyMediumSet).indicator
            (fun p : ℝ≥0 × JumpVector E => p.2.val 0 - largeJumpCutoff (p.2.val 0)) p = 0 :=
          Set.indicator_of_notMem h2 _
        have hval : levyShellFunction t r p = 0 := by
          unfold levyShellFunction
          rw [h1', h2', add_zero]
        rw [hval]
        simp
  · have hind : (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E))).indicator
        (fun p : ℝ≥0 × JumpVector E => min (‖p.2.val‖ₑ ^ 2) 1) p = 0 := by
      rw [Set.indicator_of_notMem]
      rintro ⟨h, -⟩
      exact ht h
    rw [hind]
    have h1 : p ∉ Set.Ioc 0 t ×ˢ levySmallSet r := fun h => ht h.1
    have h2 : p ∉ Set.Ioc 0 t ×ˢ levyMediumSet := fun h => ht h.1
    have hval : levyShellFunction t r p = 0 := by
      unfold levyShellFunction
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
    rw [hval]
    simp

private lemma lintegral_ofReal_sq_levyShellFunction_le {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    (hν : ν.IsLevyMeasure) (t : ℝ≥0) {r : ℝ} :
    ∫⁻ p, ENNReal.ofReal (levyShellFunction t r p ^ 2) ∂(levyIntensity ν) ≤
      4 * (t : ℝ≥0∞) * ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := by
  let E := EuclideanSpace ℝ (Fin 1)
  have : SigmaFinite ν := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_isLevyMeasure hν
  have : SFinite ν := inferInstance
  have hA : MeasurableSet (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E))) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hfun : Measurable fun x : JumpVector E => min (‖x.val‖ₑ ^ 2) (1 : ℝ≥0∞) :=
    Measurable.min (((JumpVector.measurable_val (E := E)).enorm).pow_const 2)
      measurable_const
  have hmeas : Measurable fun p : ℝ≥0 × JumpVector E => min (‖p.2.val‖ₑ ^ 2) 1 :=
    hfun.comp measurable_snd
  have hf_meas : Measurable fun x : E => min (‖x‖ₑ ^ 2) (1 : ℝ≥0∞) :=
    Measurable.min (measurable_id.enorm.pow_const 2) measurable_const
  calc ∫⁻ p, ENNReal.ofReal (levyShellFunction t r p ^ 2) ∂(levyIntensity ν)
      ≤ ∫⁻ p, 4 * (Set.Ioc 0 t ×ˢ Set.univ).indicator
          (fun p : ℝ≥0 × JumpVector E => min (‖p.2.val‖ₑ ^ 2) 1) p ∂(levyIntensity ν) :=
        lintegral_mono (levyShellFunction_sq_pointwise_le t)
    _ = 4 * ∫⁻ p, (Set.Ioc 0 t ×ˢ Set.univ).indicator
          (fun p : ℝ≥0 × JumpVector E => min (‖p.2.val‖ₑ ^ 2) 1) p ∂(levyIntensity ν) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ = 4 * ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ,
          min (‖p.2.val‖ₑ ^ 2) 1 ∂(levyIntensity ν) := by
        rw [lintegral_indicator hA]
    _ = 4 * ((t : ℝ≥0∞) * ∫⁻ x : JumpVector E, min (‖x.val‖ₑ ^ 2) 1
          ∂(ν.comap JumpVector.val)) := by
        rw [setLIntegral_levyIntensity_Ioc_prod_univ (ν := ν) (t := t)
          (f := fun x : JumpVector E => min (‖x.val‖ₑ ^ 2) 1) hfun]
    _ = 4 * (t : ℝ≥0∞) * ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := by
        have h1 : ∫⁻ x : JumpVector E, min (‖x.val‖ₑ ^ 2) 1 ∂(ν.comap JumpVector.val) =
            ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := by
          rw [lintegral_comap_jumpVector_val (ν := ν)
            (f := fun x : E => min (‖x‖ₑ ^ 2) 1) hf_meas]
          have hcomp : ∫⁻ x in ({0} : Set E)ᶜ, min (‖x‖ₑ ^ 2) (1 : ℝ≥0∞) ∂ν =
              ∫⁻ x, min (‖x‖ₑ ^ 2) (1 : ℝ≥0∞) ∂ν := by
            have h1 := lintegral_add_compl (μ := ν)
              (f := fun x : E => min (‖x‖ₑ ^ 2) (1 : ℝ≥0∞))
              (measurableSet_singleton (0 : E))
            have h0 : ∫⁻ x in ({0} : Set E), min (‖x‖ₑ ^ 2) (1 : ℝ≥0∞) ∂ν = 0 := by
              rw [← lintegral_indicator (measurableSet_singleton (0 : E))]
              have hfun : ({0} : Set E).indicator (fun x : E => min (‖x‖ₑ ^ 2) (1 : ℝ≥0∞)) =
                  fun _ => (0 : ℝ≥0∞) := by
                funext x
                by_cases hx : x = 0
                · subst hx
                  simp
                · simp [Set.indicator, hx]
              rw [hfun]
              simp
            rw [h0, zero_add] at h1
            exact h1
          simpa [Set.compl_singleton_eq] using hcomp
        rw [h1, mul_assoc]

/-! ### Integrability on bounded sets of the jump space -/

/-- The set of the jumps `x` with `|x| > 1`, in dimension one. -/
def levyBigSet : Set (JumpVector (EuclideanSpace ℝ (Fin 1))) :=
  {x | 1 < ‖x.val‖}

/-- The set of the jumps `x` with `|x| > 1` is measurable. -/
lemma measurableSet_levyBigSet :
    MeasurableSet (levyBigSet) := by
  have h : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin 1)) => ‖x.val‖ :=
    (JumpVector.measurable_val (E := EuclideanSpace ℝ (Fin 1))).norm
  exact measurableSet_lt measurable_const h

private lemma isBounded_levyBigSet :
    Bornology.IsBounded (levyBigSet) :=
  (isBounded_setOf_lt_norm (E := EuclideanSpace ℝ (Fin 1)) zero_lt_one).subset fun _ hx => hx

private lemma integrableOn_of_bound_of_isBoundedlyFinite {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))}
    (hbf : ρ.IsBoundedlyFinite) {B : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {f : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) → F} (hf : Measurable f) {C : ℝ}
    (hC : ∀ p ∈ B, ‖f p‖ ≤ C) : IntegrableOn f B ρ := by
  have : IsFiniteMeasure (ρ.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hbf.measure_lt_top_of_isBounded hBb⟩
  refine Integrable.of_bound hf.aestronglyMeasurable.restrict C ?_
  filter_upwards [ae_restrict_mem hB] with p hp
  exact hC p hp

private lemma integrableOn_coord_of_isPointMeasure
    {ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))}
 (hpt : ρ.IsPointMeasure)
    {B : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) :
    IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) => p.2.val 0) B ρ := by
  change Integrable (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) => p.2.val 0) (ρ.restrict B)
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp
    (integrableOn_jump_of_isPointMeasure hpt hB hBb)
  convert h using 1
  ext p
  simp [EuclideanSpace.proj]

private lemma measurable_coord0 :
    Measurable (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) => p.2.val 0) := by
  have h : Measurable (fun v : EuclideanSpace ℝ (Fin 1) => v.ofLp 0) := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  exact h.comp (JumpVector.measurable_val.comp measurable_snd)

/-- The cut-off jump is a measurable function of the point `(s, x)`. -/
lemma measurable_largeJumpCutoff_val :
    Measurable (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) => largeJumpCutoff (p.2.val 0)) :=
  continuous_largeJumpCutoff.measurable.comp measurable_coord0

private lemma measurable_sub_cutoff0 :
    Measurable (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) =>
      p.2.val 0 - largeJumpCutoff (p.2.val 0)) :=
  measurable_coord0.sub measurable_largeJumpCutoff_val

private def levyHighSet : Set (JumpVector (EuclideanSpace ℝ (Fin 1))) :=
  {x | 2 ≤ ‖x.val‖}

private lemma measurable_levyHighSet :
    MeasurableSet (levyHighSet) := by
  have h : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin 1)) => ‖x.val‖ :=
    (JumpVector.measurable_val (E := EuclideanSpace ℝ (Fin 1))).norm
  exact measurableSet_le measurable_const h

private lemma isBounded_levyHighSet :
    Bornology.IsBounded (levyHighSet) :=
  isBounded_levyBigSet.subset fun x hx => by
    change (1 : ℝ) < ‖x.val‖
    change (2 : ℝ) ≤ ‖x.val‖ at hx
    linarith

private lemma norm_eq_abs_coord0 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  conv_lhs => rw [← toEuclideanOne_coordinate v]
  rw [norm_toEuclideanOne, Real.norm_eq_abs]

private lemma integrableOn_real_of_isPointMeasure_isBoundedlyFinite
    {ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))}
    (hbf : ρ.IsBoundedlyFinite) (hpt : ρ.IsPointMeasure)
    {B : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B)
    {f : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) → ℝ} (hf : Measurable f) :
    IntegrableOn f B ρ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  exact lintegral_lt_top_of_isPointMeasure hbf hpt hB
    (hbf.measure_lt_top_of_isBounded hBb) (continuous_enorm.measurable.comp hf)
    (fun _ => enorm_lt_top)

private lemma integral_shellFunction_split
    {ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))} (hbf : ρ.IsBoundedlyFinite)
    (t : ℝ≥0) {r : ℝ} (hr0 : 0 < r) :
    ∫ p, levyShellFunction t r p ∂ρ =
      (∫ p in Set.Ioc 0 t ×ˢ levySmallSet r, p.2.val 0 ∂ρ) +
        ∫ p in Set.Ioc 0 t ×ˢ levyMediumSet,
          (p.2.val 0 - largeJumpCutoff (p.2.val 0)) ∂ρ := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hA1 : MeasurableSet (Set.Ioc 0 t ×ˢ levySmallSet r) :=
    measurableSet_Ioc.prod (measurable_levySmallSet r)
  have hA2 : MeasurableSet (Set.Ioc 0 t ×ˢ levyMediumSet) :=
    measurableSet_Ioc.prod measurable_levyMediumSet
  have hb1 : Bornology.IsBounded (Set.Ioc 0 t ×ˢ levySmallSet r) :=
    (Metric.isBounded_Ioc 0 t).prod (isBounded_levySmallSet hr0)
  have hb2 : Bornology.IsBounded (Set.Ioc 0 t ×ˢ levyMediumSet) :=
    (Metric.isBounded_Ioc 0 t).prod isBounded_levyMediumSet
  have hcoord : ∀ p ∈ (Set.Ioc 0 t ×ˢ levySmallSet r), ‖p.2.val 0‖ ≤ 1 := by
    intro p hp
    have h1 : |p.2.val 0| ≤ ‖p.2.val‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (x := p.2.val) (0 : Fin 1)
    rw [Real.norm_eq_abs]
    exact (h1.trans hp.2.2)
  have hmed : ∀ p ∈ (Set.Ioc 0 t ×ˢ levyMediumSet),
      ‖p.2.val 0 - largeJumpCutoff (p.2.val 0)‖ ≤ 2 := by
    intro p hp
    rw [Real.norm_eq_abs]
    have h1 : |p.2.val 0| ≤ ‖p.2.val‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (x := p.2.val) (0 : Fin 1)
    exact (abs_sub_jumpCutoff_le _).trans (h1.trans (le_of_lt hp.2.2))
  have hint1_on : IntegrableOn (fun p : ℝ≥0 × JumpVector E => p.2.val 0) (Set.Ioc 0 t ×ˢ levySmallSet r) ρ :=
    integrableOn_of_bound_of_isBoundedlyFinite hbf hA1 hb1 measurable_coord0 hcoord
  have hint2_on : IntegrableOn (fun p : ℝ≥0 × JumpVector E => p.2.val 0 - largeJumpCutoff (p.2.val 0))
      (Set.Ioc 0 t ×ˢ levyMediumSet) ρ :=
    integrableOn_of_bound_of_isBoundedlyFinite hbf hA2 hb2 measurable_sub_cutoff0 hmed
  have hint1 : Integrable ((Set.Ioc 0 t ×ˢ levySmallSet r).indicator (fun p => p.2.val 0)) ρ := by
    rw [integrable_indicator_iff hA1]
    exact hint1_on
  have hint2 : Integrable ((Set.Ioc 0 t ×ˢ levyMediumSet).indicator
      (fun p => p.2.val 0 - largeJumpCutoff (p.2.val 0))) ρ := by
    rw [integrable_indicator_iff hA2]
    exact hint2_on
  have hsplit : levyShellFunction t r = fun p =>
      (Set.Ioc 0 t ×ˢ levySmallSet r).indicator (fun p => p.2.val 0) p +
        (Set.Ioc 0 t ×ˢ levyMediumSet).indicator
          (fun p => p.2.val 0 - largeJumpCutoff (p.2.val 0)) p := rfl
  rw [hsplit, integral_add hint1 hint2]
  rw [← integral_indicator hA1, ← integral_indicator hA2]

private lemma compensatedJumpSum_coord_split {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    (hν : ν.IsLevyMeasure) {t : ℝ≥0} {r : ℝ} (hr0 : 0 < r)
    {ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))} (hbf : ρ.IsBoundedlyFinite)
    (hpt : ρ.IsPointMeasure) :
    (compensatedJumpSum ρ (levyIntensity ν) (jumpsAbove (EuclideanSpace ℝ (Fin 1)) r) t) 0 =
      (∫ p in Set.Ioc 0 t ×ˢ levySmallSet r, p.2.val 0 ∂ρ) -
        (∫ p in Set.Ioc 0 t ×ˢ levySmallSet r, p.2.val 0 ∂(levyIntensity ν)) +
          ∫ p in Set.Ioc 0 t ×ˢ levyBigSet, p.2.val 0 ∂ρ := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hset1 : jumpsAbove E r ∩ smallJumps E t = Set.Ioc 0 t ×ˢ levySmallSet r := by
    ext p
    simp [jumpsAbove, smallJumps, levySmallSet, Set.mem_Ioc, and_assoc, and_comm]
  have hset2 : largeJumps E t = Set.Ioc 0 t ×ˢ levyBigSet := by
    ext p
    simp [largeJumps, levyBigSet, Set.mem_Ioc]
  have hA1 : MeasurableSet (Set.Ioc 0 t ×ˢ levySmallSet r) :=
    measurableSet_Ioc.prod (measurable_levySmallSet r)
  have hA2 : MeasurableSet (Set.Ioc 0 t ×ˢ levyBigSet) :=
    measurableSet_Ioc.prod measurableSet_levyBigSet
  have hb1 : Bornology.IsBounded (Set.Ioc 0 t ×ˢ levySmallSet r) :=
    (Metric.isBounded_Ioc 0 t).prod (isBounded_levySmallSet hr0)
  have hb2 : Bornology.IsBounded (Set.Ioc 0 t ×ˢ levyBigSet) :=
    (Metric.isBounded_Ioc 0 t).prod isBounded_levyBigSet
  have hfvec : Measurable (fun p : ℝ≥0 × JumpVector E => p.2.val) :=
    JumpVector.measurable_val.comp measurable_snd
  have hρ1 : IntegrableOn (fun p : ℝ≥0 × JumpVector E => p.2.val) (Set.Ioc 0 t ×ˢ levySmallSet r) ρ := by
    refine integrableOn_of_bound_of_isBoundedlyFinite (C := 1) hbf hA1 hb1 hfvec ?_
    intro p hp
    exact hp.2.2
  have hρ2 : IntegrableOn (fun p : ℝ≥0 × JumpVector E => p.2.val) (Set.Ioc 0 t ×ˢ levyBigSet) ρ :=
    integrableOn_jump_of_isPointMeasure hpt hA2 hb2
  have hμ1 : IntegrableOn (fun p : ℝ≥0 × JumpVector E => p.2.val) (Set.Ioc 0 t ×ˢ levySmallSet r)
      (levyIntensity ν) := by
    refine integrableOn_of_bound_of_isBoundedlyFinite (C := 1)
      (isBoundedlyFinite_levyIntensity hν) hA1 hb1 hfvec ?_
    intro p hp
    exact hp.2.2
  have hproj : ∀ (ν' : Measure (ℝ≥0 × JumpVector E)) (A : Set (ℝ≥0 × JumpVector E))
      (hA : IntegrableOn (fun p : ℝ≥0 × JumpVector E => p.2.val) A ν'),
      (∫ p in A, p.2.val ∂ν') 0 = ∫ p in A, p.2.val 0 ∂ν' := by
    intro ν' A hA
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm (μ := ν'.restrict A) hA
    simpa [EuclideanSpace.proj] using h.symm
  unfold compensatedJumpSum
  rw [hset1, hset2]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply]
  rw [hproj ρ _ hρ1, hproj ρ _ hρ2, hproj (levyIntensity ν) _ hμ1]

private lemma cutoffIntegral_eq_bigSet
    {ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))}
 (t : ℝ≥0) :
    (∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin 1)))),
        largeJumpCutoff (p.2.val 0) ∂ρ) =
      ∫ p in Set.Ioc 0 t ×ˢ levyBigSet, largeJumpCutoff (p.2.val 0) ∂ρ := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hA : MeasurableSet (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E))) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hB : MeasurableSet (Set.Ioc 0 t ×ˢ levyBigSet) :=
    measurableSet_Ioc.prod measurableSet_levyBigSet
  have h1 : ∫ p in Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E)),
      largeJumpCutoff (p.2.val 0) ∂ρ =
      ∫ p, (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E))).indicator
        (fun p => largeJumpCutoff (p.2.val 0)) p ∂ρ :=
    (integral_indicator hA).symm
  have h2 : ∫ p, (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E))).indicator
        (fun p => largeJumpCutoff (p.2.val 0)) p ∂ρ =
      ∫ p, (Set.Ioc 0 t ×ˢ levyBigSet).indicator
        (fun p => largeJumpCutoff (p.2.val 0)) p ∂ρ := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E))
    · rw [Set.indicator_of_mem hp]
      by_cases hb : p ∈ Set.Ioc 0 t ×ˢ levyBigSet
      · rw [Set.indicator_of_mem hb]
      · rw [Set.indicator_of_notMem hb]
        have hnot : ¬ (1 < ‖p.2.val‖) := fun h => hb ⟨hp.1, h⟩
        have hnorm : ‖p.2.val‖ = |p.2.val 0| := norm_eq_abs_coord0 p.2.val
        have hle : |p.2.val 0| ≤ 1 := by
          rw [← hnorm]
          exact (le_of_not_gt hnot)
        exact largeJumpCutoff_eq_zero_of_abs_le_one hle
    · rw [Set.indicator_of_notMem hp]
      have hb : p ∉ Set.Ioc 0 t ×ˢ levyBigSet := fun h => hp ⟨h.1, trivial⟩
      rw [Set.indicator_of_notMem hb]
  have h3 : ∫ p, (Set.Ioc 0 t ×ˢ levyBigSet).indicator
        (fun p => largeJumpCutoff (p.2.val 0)) p ∂ρ =
      ∫ p in Set.Ioc 0 t ×ˢ levyBigSet, largeJumpCutoff (p.2.val 0) ∂ρ :=
    integral_indicator hB
  rw [h1, h2, h3]

private lemma integral_large_sub_cutoff_eq_medium
    {ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))}
    (hbf : ρ.IsBoundedlyFinite) (hpt : ρ.IsPointMeasure) (t : ℝ≥0) :
    (∫ p in Set.Ioc 0 t ×ˢ levyBigSet, p.2.val 0 ∂ρ) -
      (∫ p in Set.Ioc 0 t ×ˢ levyBigSet, largeJumpCutoff (p.2.val 0) ∂ρ) =
      ∫ p in Set.Ioc 0 t ×ˢ levyMediumSet, (p.2.val 0 - largeJumpCutoff (p.2.val 0)) ∂ρ := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hBbig : MeasurableSet (Set.Ioc 0 t ×ˢ levyBigSet) :=
    measurableSet_Ioc.prod measurableSet_levyBigSet
  have hBmed : MeasurableSet (Set.Ioc 0 t ×ˢ levyMediumSet) :=
    measurableSet_Ioc.prod measurable_levyMediumSet
  have hBhigh : MeasurableSet (Set.Ioc 0 t ×ˢ levyHighSet) :=
    measurableSet_Ioc.prod measurable_levyHighSet
  have hbBig : Bornology.IsBounded (Set.Ioc 0 t ×ˢ levyBigSet) :=
    (Metric.isBounded_Ioc 0 t).prod isBounded_levyBigSet
  have hbMed : Bornology.IsBounded (Set.Ioc 0 t ×ˢ levyMediumSet) :=
    (Metric.isBounded_Ioc 0 t).prod isBounded_levyMediumSet
  have hbHigh : Bornology.IsBounded (Set.Ioc 0 t ×ˢ levyHighSet) :=
    (Metric.isBounded_Ioc 0 t).prod isBounded_levyHighSet
  have hdisj : Disjoint (Set.Ioc 0 t ×ˢ levyMediumSet)
      (Set.Ioc 0 t ×ˢ levyHighSet) := by
    rw [Set.disjoint_left]
    intro p h1 h2
    have hlt : ‖p.2.val‖ < 2 := h1.2.2
    have hge : 2 ≤ ‖p.2.val‖ := h2.2
    linarith
  have hunion : (Set.Ioc 0 t ×ˢ levyBigSet) =
      (Set.Ioc 0 t ×ˢ levyMediumSet) ∪ (Set.Ioc 0 t ×ˢ levyHighSet) := by
    ext p
    constructor
    · intro hp
      by_cases h2 : (2 : ℝ) ≤ ‖p.2.val‖
      · exact Or.inr ⟨hp.1, h2⟩
      · exact Or.inl ⟨hp.1, hp.2, lt_of_not_ge h2⟩
    · rintro (⟨hp1, hp2⟩ | ⟨hp1, hp2⟩)
      · exact ⟨hp1, hp2.1⟩
      · refine ⟨hp1, ?_⟩
        change (1 : ℝ) < ‖p.2.val‖
        change (2 : ℝ) ≤ ‖p.2.val‖ at hp2
        linarith
  have hx_int : ∀ B : Set (ℝ≥0 × JumpVector E), MeasurableSet B → Bornology.IsBounded B →
      IntegrableOn (fun p : ℝ≥0 × JumpVector E => p.2.val 0) B ρ := fun B hB hBb =>
    integrableOn_coord_of_isPointMeasure hpt hB hBb
  have hg_int : ∀ B : Set (ℝ≥0 × JumpVector E), MeasurableSet B → Bornology.IsBounded B →
      IntegrableOn (fun p : ℝ≥0 × JumpVector E => largeJumpCutoff (p.2.val 0)) B ρ := fun B hB hBb =>
    integrableOn_real_of_isPointMeasure_isBoundedlyFinite hbf hpt hB hBb measurable_largeJumpCutoff_val
  have hxBig := hx_int _ hBbig hbBig
  have hgBig := hg_int _ hBbig hbBig
  have hxMed := hx_int _ hBmed hbMed
  have hxHigh := hx_int _ hBhigh hbHigh
  have hgMed := hg_int _ hBmed hbMed
  have hgHigh := hg_int _ hBhigh hbHigh
  have hx_union : ∫ p in Set.Ioc 0 t ×ˢ levyBigSet, p.2.val 0 ∂ρ =
      (∫ p in Set.Ioc 0 t ×ˢ levyMediumSet, p.2.val 0 ∂ρ) +
        ∫ p in Set.Ioc 0 t ×ˢ levyHighSet, p.2.val 0 ∂ρ := by
    rw [hunion, setIntegral_union hdisj hBhigh hxMed hxHigh]
  have hg_union : ∫ p in Set.Ioc 0 t ×ˢ levyBigSet, largeJumpCutoff (p.2.val 0) ∂ρ =
      (∫ p in Set.Ioc 0 t ×ˢ levyMediumSet, largeJumpCutoff (p.2.val 0) ∂ρ) +
        ∫ p in Set.Ioc 0 t ×ˢ levyHighSet, largeJumpCutoff (p.2.val 0) ∂ρ := by
    rw [hunion, setIntegral_union hdisj hBhigh hgMed hgHigh]
  have hhigh_eq : ∫ p in Set.Ioc 0 t ×ˢ levyHighSet, p.2.val 0 ∂ρ =
      ∫ p in Set.Ioc 0 t ×ˢ levyHighSet, largeJumpCutoff (p.2.val 0) ∂ρ := by
    refine setIntegral_congr_fun hBhigh fun p hp => ?_
    have h2 : 2 ≤ |p.2.val 0| := by
      rw [← norm_eq_abs_coord0 p.2.val]
      exact hp.2
    exact (largeJumpCutoff_eq_self_of_two_le_abs h2).symm
  have hmed_sub : ∫ p in Set.Ioc 0 t ×ˢ levyMediumSet, (p.2.val 0 - largeJumpCutoff (p.2.val 0)) ∂ρ =
      (∫ p in Set.Ioc 0 t ×ˢ levyMediumSet, p.2.val 0 ∂ρ) -
        ∫ p in Set.Ioc 0 t ×ˢ levyMediumSet, largeJumpCutoff (p.2.val 0) ∂ρ :=
    integral_sub hxMed hgMed
  rw [hx_union, hg_union, hhigh_eq, hmed_sub]
  ring

private noncomputable def levyMediumDrift (ν : Measure (EuclideanSpace ℝ (Fin 1))) : ℝ :=
  ∫ x in levyMediumSet, (x.val 0 - largeJumpCutoff (x.val 0)) ∂(ν.comap JumpVector.val)

private lemma integral_medium_levyIntensity_eq {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    [SFinite ν] (t : ℝ≥0) :
    ∫ p in Set.Ioc 0 t ×ˢ levyMediumSet,
        (p.2.val 0 - largeJumpCutoff (p.2.val 0)) ∂(levyIntensity ν) =
      (t : ℝ) * levyMediumDrift ν := by
  rw [levyIntensity]
  have : SFinite (ν.comap JumpVector.val) := sfinite_comap_jumpVector_val (ν := ν)
  have h := setIntegral_Ioc_prod_lebesgueNNReal (κ := ν.comap JumpVector.val) 0 t levyMediumSet
    (fun x : JumpVector (EuclideanSpace ℝ (Fin 1)) => x.val 0 - largeJumpCutoff (x.val 0))
  rw [h]
  simp [levyMediumDrift]

/-! ### The centered small-jump part is integrable, with mean zero -/

/-- The compensated elementary integral of the shell function, for a point measure of jumps. -/
private lemma integral_shellFunction_sub_eq {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    (hν : ν.IsLevyMeasure) (t : ℝ≥0) {r : ℝ} (hr0 : 0 < r)
    {ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))} (hbf : ρ.IsBoundedlyFinite)
    (hpt : ρ.IsPointMeasure) :
    (∫ p, levyShellFunction t r p ∂ρ) - ∫ p, levyShellFunction t r p ∂levyIntensity ν =
      (compensatedJumpSum ρ (levyIntensity ν) (jumpsAbove (EuclideanSpace ℝ (Fin 1)) r) t) 0 -
        (∫ p in Set.Ioc 0 t ×ˢ levyBigSet, largeJumpCutoff (p.2.val 0) ∂ρ) - (t : ℝ) * levyMediumDrift ν := by
  have : SigmaFinite ν := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_isLevyMeasure hν
  rw [integral_shellFunction_split hbf t hr0,
    integral_shellFunction_split (isBoundedlyFinite_levyIntensity hν) t hr0,
    integral_medium_levyIntensity_eq, compensatedJumpSum_coord_split hν hr0 hbf hpt,
    ← integral_large_sub_cutoff_eq_medium hbf hpt t]
  ring

/-- A limit in probability of centered variables with bounded second moments is integrable and
centered. -/
private lemma integrable_and_integral_eq_zero_of_tendstoInMeasure {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {W : Ω → ℝ} {C : ℝ}
    (hf : ∀ n, MemLp (f n) 2 P) (hC : ∀ n, ∫ ω, f n ω ^ 2 ∂P ≤ C) (h0 : ∀ n, ∫ ω, f n ω ∂P = 0)
    (hW : TendstoInMeasure P f atTop W) : Integrable W P ∧ ∫ ω, W ω ∂P = 0 := by
  have hsq : ∀ n, ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C := by
    intro n
    have h1 : ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, f n ω ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hf n).integrable_sq (ae_of_all _ fun ω ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hUI : UniformIntegrable f 1 P := by
    refine uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n ↦ (hf n).aestronglyMeasurable) fun ε hε ↦ ?_
    let K : ℝ≥0 := (ENNReal.ofReal C / ε).toNNReal + 1
    have hK0 : (K : ℝ≥0∞) ≠ 0 := by simp [K]
    have hKtop : (K : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    have hKε : ENNReal.ofReal C / ε ≤ K := by
      have hne : ENNReal.ofReal C / ε ≠ ∞ := (ENNReal.div_lt_top ENNReal.ofReal_ne_top hε.ne').ne
      calc ENNReal.ofReal C / ε = ((ENNReal.ofReal C / ε).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hne).symm
        _ ≤ K := by exact_mod_cast le_self_add
    refine ⟨K, fun n ↦ ?_⟩
    rw [eLpNorm_one_eq_lintegral_enorm ((hf n).aestronglyMeasurable.indicator₀
      (nullMeasurableSet_le aemeasurable_const (hf n).aestronglyMeasurable.aemeasurable.nnnorm))]
    calc ∫⁻ ω, ‖{x | K ≤ ‖f n x‖₊}.indicator (f n) ω‖ₑ ∂P
        ≤ ∫⁻ ω, (K : ℝ≥0∞)⁻¹ * ‖f n ω‖ₑ ^ 2 ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          by_cases hω : K ≤ ‖f n ω‖₊
          · rw [Set.indicator_of_mem (show ω ∈ {x | K ≤ ‖f n x‖₊} from hω)]
            have h1 : (K : ℝ≥0∞) ≤ ‖f n ω‖ₑ := by
              rw [enorm_eq_nnnorm]
              exact_mod_cast hω
            calc ‖f n ω‖ₑ = (K : ℝ≥0∞)⁻¹ * (K * ‖f n ω‖ₑ) := by
                  rw [← mul_assoc, ENNReal.inv_mul_cancel hK0 hKtop, one_mul]
              _ ≤ (K : ℝ≥0∞)⁻¹ * ‖f n ω‖ₑ ^ 2 := by
                  rw [sq]
                  gcongr
          · rw [Set.indicator_of_notMem (show ω ∉ {x | K ≤ ‖f n x‖₊} from hω)]
            simp
      _ = (K : ℝ≥0∞)⁻¹ * ∫⁻ ω, ‖f n ω‖ₑ ^ 2 ∂P := lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hK0)
      _ ≤ (K : ℝ≥0∞)⁻¹ * ENNReal.ofReal C := by
          gcongr
          exact hsq n
      _ ≤ ε := by
          by_cases hεt : ε = ∞
          · rw [hεt]; exact le_top
          rw [ENNReal.inv_mul_le_iff hK0 hKtop]
          exact (ENNReal.div_le_iff hε.ne' hεt).1 hKε
  have hWint : Integrable W P := hUI.integrable_of_tendstoInMeasure hW
  refine ⟨hWint, ?_⟩
  have hL1 := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    (fun n ↦ (hf n).aestronglyMeasurable) (memLp_one_iff_integrable.2 hWint) hUI.unifIntegrable hW
  have hlim := tendsto_integral_of_L1' W (Eventually.of_forall fun n ↦ (hf n).integrable one_le_two) hL1
  simp only [h0] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- The compensated small-jump part of a Lévy–Itô representation, after removal of the cut-off
jumps, is integrable with mean zero. -/
private lemma integrable_and_integral_smallPart {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (EuclideanSpace ℝ (Fin 1))} (hν : ν.IsLevyMeasure)
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))}
    (hη : IsPoissonProcess η (levyIntensity ν) P)
    (hηpt : ∀ᵐ ω ∂P, (η ω).IsBoundedlyFinite ∧ (η ω).IsPointMeasure)
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hZ : IsCompensatedJumpIntegral Z η P) (t : ℝ≥0) :
    Integrable (fun ω ↦ (Z t ω) 0 - (∫ p in Set.Ioc 0 t ×ˢ levyBigSet, largeJumpCutoff (p.2.val 0) ∂η ω) -
        (t : ℝ) * levyMediumDrift ν) P ∧
      ∫ ω, ((Z t ω) 0 - (∫ p in Set.Ioc 0 t ×ˢ levyBigSet, largeJumpCutoff (p.2.val 0) ∂η ω) -
        (t : ℝ) * levyMediumDrift ν) ∂P = 0 := by
  have hbf : (levyIntensity ν).IsBoundedlyFinite := isBoundedlyFinite_levyIntensity hν
  have hbind : P.bind η = levyIntensity ν := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hη
  have hfix : (P.bind η).fixedSites = ∅ := by
    rw [hbind]
    exact (isJumpIntensity_levyIntensity hν).1
  have hlim := ((isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfix).1 hZ).2 t
  rw [hbind] at hlim
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hr0 : ∀ n, 0 < r n := fun n ↦ by positivity
  have hr1 : ∀ n, r n ≤ 1 := fun n ↦ by
    simp only [r]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hr : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n ↦ hr0 n⟩
  have hel : ∀ n, IsElementaryAbsLE (levyShellFunction t (r n)) (levyShellFunction t (r n)) := fun n ↦
    levyShellFunction_isElementaryAbsLE t (hr0 n)
  let D : ℝ≥0∞ := 4 * (t : ℝ≥0∞) * ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν
  have hD : D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top) hν.lintegral_lt_top.ne
  refine integrable_and_integral_eq_zero_of_tendstoInMeasure (C := D.toReal)
    (f := fun n ↦ elementaryIntegral η (fun _ ↦ levyIntensity ν) (levyShellFunction t (r n)))
    (fun n ↦ (Kallenberg.Internal.PointProcesses.integral_sq_compensated_elementary hη (hel n)).1) (fun n ↦ ?_)
    (fun n ↦ integral_elementaryIntegral_eq_zero hη (hel n)) ?_
  · have h1 := (Kallenberg.Internal.PointProcesses.integral_sq_compensated_elementary hη (hel n)).2
    refine h1.trans_le ?_
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p ↦ sq_nonneg _)
      ((hel n).measurable.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_mono hD (lintegral_ofReal_sq_levyShellFunction_le hν t)
  · intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((hlim ε hε).comp hr)
      (fun _ ↦ zero_le) fun n ↦ ?_
    refine measure_mono_ae ?_
    filter_upwards [hηpt] with ω hω h
    refine le_trans (show ε ≤ _ from h) ?_
    have h2 := integral_shellFunction_sub_eq hν t (hr0 n) hω.1 hω.2
    simp only [elementaryIntegral]
    rw [h2, edist_sub_right, edist_sub_right]
    exact PiLp.edist_apply_le _ _ 0

/-- The mean of a coordinate of `σ B_t` for a Brownian motion `B` in dimension one. -/
private lemma integrable_and_integral_toEuclideanLin_brownian {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hB : IsBrownianVec B P)
    (σ : Matrix (Fin 1) (Fin 1) ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ (Matrix.toEuclideanLin σ (B t ω)) 0) P ∧
      ∫ ω, (Matrix.toEuclideanLin σ (B t ω)) 0 ∂P = 0 := by
  have hlaw := (hB.isBrownianReal 0).hasLaw_eval t
  have h1 : Integrable (fun ω ↦ B t ω 0) P := by
    have h2 : Integrable (id : ℝ → ℝ) (P.map fun ω ↦ B t ω 0) := by
      rw [hlaw.map_eq]
      exact memLp_one_iff_integrable.1 (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
    exact h2.comp_aemeasurable hlaw.aemeasurable
  have h3 : ∫ ω, B t ω 0 ∂P = 0 := hlaw.integral_eq.trans integral_id_gaussianReal
  have h4 : ∀ ω, (Matrix.toEuclideanLin σ (B t ω)) 0 = σ 0 0 * B t ω 0 := by
    intro ω
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp only [h4]
  exact ⟨h1.const_mul _, by rw [integral_const_mul, h3, mul_zero]⟩

/-- For a real Lévy process with càdlàg paths, the process without its cut-off jumps is integrable
with a mean linear in time, and the intensity of the jump measure is `λ ⊗ ν` for the Lévy measure
`ν` of the law at time `1`. -/
lemma exists_mean_and_intensity {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (hLm : ∀ t, Measurable (jumpSumProcess X t)) :
    ∃ (T : LevyTriple 1) (β : ℝ), HasCharacteristics ((P.map (X 1)).map toEuclideanOne) T ∧
      (∀ t : ℝ≥0, Integrable (subJumpSumProcess X t) P ∧
        ∫ ω, subJumpSumProcess X t ω ∂P = (t : ℝ) * β) ∧
      ∀ ζ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))), Measurable ζ →
        (∀ᵐ ω ∂P, ζ ω = jumpPointMeasure fun r ↦ toEuclideanOne (X r ω)) →
          P.bind ζ = levyIntensity T.levy := by
  obtain ⟨Ω', m', P', π, b, σ, ν, B, η, hP', hπ, -, hrep⟩ := exists_isLevyItoRepresentation_real hX hcad
  have hpsd : (σ * σ.transpose).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose σ
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let T : LevyTriple 1 :=
    { cov := σ * σ.transpose
      drift := b
      levy := ν
      posSemidef := hpsd
      isLevyMeasure := hrep.isLevyMeasure }
  have hjump := ae_eq_jumpMeasure_of_isLevyItoRepresentation hrep
  obtain ⟨Z, hZ, hXeq⟩ := hrep.ae_eq
  have hcad' := hπ.quasiMeasurePreserving.ae hcad
  have hηpt : ∀ᵐ ω ∂P', (η ω).IsBoundedlyFinite ∧ (η ω).IsPointMeasure := by
    filter_upwards [hjump] with ω hω
    rw [hω.2]
    exact ⟨isBoundedlyFinite_jumpPointMeasure hω.1, isPointMeasure_jumpPointMeasure hω.1⟩
  have hdecomp : ∀ t : ℝ≥0, (fun ω ↦ subJumpSumProcess X t (π ω)) =ᵐ[P'] fun ω ↦
      (t : ℝ) * (b 0 + levyMediumDrift ν) + (Matrix.toEuclideanLin σ (B t ω)) 0 +
        ((Z t ω) 0 - (∫ p in Set.Ioc 0 t ×ˢ levyBigSet, largeJumpCutoff (p.2.val 0) ∂η ω) -
          (t : ℝ) * levyMediumDrift ν) := by
    intro t
    filter_upwards [hjump, hXeq, hcad', hηpt] with ω h1 h2 h3 h4
    have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (h2 t)
    simp only [toEuclideanOne_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h5
    have h6 : jumpSumProcess X t (π ω) =
        ∫ p in Set.Ioc 0 t ×ˢ levyBigSet, largeJumpCutoff (p.2.val 0) ∂η ω := by
      rw [← cutoffIntegral_eq_bigSet t, h1.2]
      exact (integral_jumpPointMeasure_toEuclideanOne h3 t).symm
    simp only [subJumpSumProcess]
    rw [h5, h6]
    ring
  refine ⟨T, b 0 + levyMediumDrift ν, ?_, ?_, ?_⟩
  · have h := hasCharacteristics_of_isLevyItoRepresentation hrep (T := T) rfl rfl rfl
    have hmap : P'.map (fun ω ↦ toEuclideanOne (X 1 (π ω))) = (P.map (X 1)).map toEuclideanOne := by
      rw [← hπ.map_eq, Measure.map_map (hXm 1) hπ.measurable,
        Measure.map_map measurable_toEuclideanOne ((hXm 1).comp hπ.measurable)]
      rfl
    rwa [← hmap]
  · intro t
    have hMm : Measurable (subJumpSumProcess X t) := (hXm t).sub (hLm t)
    obtain ⟨h1, h2⟩ := integrable_and_integral_smallPart hrep.isLevyMeasure hrep.isPoissonProcess hηpt hZ t
    obtain ⟨h3, h4⟩ := integrable_and_integral_toEuclideanLin_brownian hrep.isBrownianVec σ t
    have h5 : Integrable (fun _ : Ω' ↦ (t : ℝ) * (b 0 + levyMediumDrift ν)) P' := integrable_const _
    have hint : Integrable (subJumpSumProcess X t ∘ π) P' :=
      ((h5.add h3).add h1).congr (hdecomp t).symm
    refine ⟨(hπ.integrable_comp hMm.aestronglyMeasurable).1 hint, ?_⟩
    have h6 : ∫ ω, subJumpSumProcess X t ω ∂P = ∫ ω, subJumpSumProcess X t (π ω) ∂P' := by
      conv_lhs => rw [← hπ.map_eq]
      exact integral_map hπ.measurable.aemeasurable hMm.aestronglyMeasurable
    have h7 : Integrable (fun ω ↦ (t : ℝ) * (b 0 + levyMediumDrift ν) +
        (Matrix.toEuclideanLin σ (B t ω)) 0) P' := h5.add h3
    rw [h6, integral_congr_ae (hdecomp t), integral_add h7 h1, integral_add h5 h3, h2, h4]
    simp
  · intro ζ hζ hζX
    ext A hA
    change P.bind ζ A = levyIntensity ν A
    have hζA : Measurable fun ω ↦ ζ ω A := (Measure.measurable_coe hA).comp hζ
    rw [Measure.bind_apply hA hζ.aemeasurable,
      ← Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hrep.isPoissonProcess,
      Measure.bind_apply hA hrep.isPoissonProcess.measurable.aemeasurable, ← hπ.lintegral_comp hζA]
    refine lintegral_congr_ae ?_
    filter_upwards [hπ.quasiMeasurePreserving.ae hζX, hjump] with ω h1 h2
    rw [h1, h2.2]
    rfl

/-! ### The sum of the cut-off jumps as a measurable function of the path -/

/-- The integral of the cutoff over the jumps up to time `t`, as a function of the measure of the
jumps. -/
noncomputable def cutoffMass (t : ℝ≥0) (ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))) : ℝ :=
  (∫⁻ p in Set.Ioc 0 t ×ˢ levyBigSet, ENNReal.ofReal (largeJumpCutoff (p.2.val 0)) ∂ρ).toReal -
    (∫⁻ p in Set.Ioc 0 t ×ˢ levyBigSet, ENNReal.ofReal (-largeJumpCutoff (p.2.val 0)) ∂ρ).toReal

/-- The map `cutoffMass t` is measurable on the space of measures. -/
lemma measurable_cutoffMass (t : ℝ≥0) : Measurable (cutoffMass t) := by
  have hA : MeasurableSet (Set.Ioc 0 t ×ˢ levyBigSet) := measurableSet_Ioc.prod measurableSet_levyBigSet
  have h1 : ∀ f : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) → ℝ≥0∞, Measurable f →
      Measurable fun ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) ↦
        ∫⁻ p in Set.Ioc 0 t ×ˢ levyBigSet, f p ∂ρ := by
    intro f hf
    simp only [← lintegral_indicator hA]
    exact Measure.measurable_lintegral (hf.indicator hA)
  exact (h1 _ measurable_largeJumpCutoff_val.ennreal_ofReal).ennreal_toReal.sub
    (h1 _ measurable_largeJumpCutoff_val.neg.ennreal_ofReal).ennreal_toReal

/-- For a càdlàg path, the sum of the cut-off jumps is the integral over the large jumps. -/
private lemma tsum_jumpCutoff_eq_setIntegral {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    ∑' s : Set.Iic t, largeJumpCutoff (pathJump x s) =
      ∫ p in Set.Ioc 0 t ×ˢ levyBigSet, largeJumpCutoff (p.2.val 0) ∂jumpPointMeasure fun r ↦ toEuclideanOne (x r) := by
  have hy : IsCadlag fun r ↦ toEuclideanOne (x r) := hx.continuous_comp continuous_toEuclideanOne
  rw [← cutoffIntegral_eq_bigSet t,
    integral_jumpPointMeasure_toEuclideanOne hx t]

private lemma integrableOn_jumpCutoff_jumpPointMeasure {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ largeJumpCutoff (p.2.val 0))
      (Set.Ioc 0 t ×ˢ levyBigSet) (jumpPointMeasure fun r ↦ toEuclideanOne (x r)) := by
  have hy : IsCadlag fun r ↦ toEuclideanOne (x r) := hx.continuous_comp continuous_toEuclideanOne
  exact integrableOn_real_of_isPointMeasure_isBoundedlyFinite (isBoundedlyFinite_jumpPointMeasure hy)
    (isPointMeasure_jumpPointMeasure hy) (measurableSet_Ioc.prod measurableSet_levyBigSet)
    ((Metric.isBounded_Ioc 0 t).prod isBounded_levyBigSet) measurable_largeJumpCutoff_val

/-- For a càdlàg path, the sum of the cut-off jumps up to time `t` is `cutoffMass t` of the measure
of the jumps. -/
lemma tsum_largeJumpCutoff_eq_cutoffMass {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    ∑' s : Set.Iic t, largeJumpCutoff (pathJump x s) =
      cutoffMass t (jumpPointMeasure fun r ↦ toEuclideanOne (x r)) := by
  rw [tsum_jumpCutoff_eq_setIntegral hx t,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrableOn_jumpCutoff_jumpPointMeasure hx t)]
  rfl

/-- The increments of the sum of the cut-off jumps are the sums of the cut-off jumps of the shifted
path. -/
lemma tsum_largeJumpCutoff_shift {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (s u : ℝ≥0) :
    (∑' r : Set.Iic (s + u), largeJumpCutoff (pathJump x r)) - ∑' r : Set.Iic s, largeJumpCutoff (pathJump x r) =
      ∑' r : Set.Iic u, largeJumpCutoff (pathJump (fun v ↦ x (s + v) - x s) r) := by
  have hy : IsCadlag fun r ↦ toEuclideanOne (x r) := hx.continuous_comp continuous_toEuclideanOne
  have hB := measurableSet_levyBigSet
  have hshift : (fun r ↦ toEuclideanOne (x (s + r) - x s)) =
      fun r ↦ toEuclideanOne (x (s + r)) - toEuclideanOne (x s) := funext fun r ↦ (toEuclideanOne_sub _ _).symm
  have hg : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ (p.1 - s, p.2) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  rw [tsum_jumpCutoff_eq_setIntegral hx, tsum_jumpCutoff_eq_setIntegral hx,
    tsum_jumpCutoff_eq_setIntegral (isCadlag_shift_sub hx s), hshift, jumpPointMeasure_shift hy s,
    setIntegral_map (measurableSet_Ioc.prod hB) measurable_largeJumpCutoff_val.aestronglyMeasurable hg.aemeasurable,
    Measure.restrict_restrict (hg (measurableSet_Ioc.prod hB))]
  have hset : (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ (p.1 - s, p.2)) ⁻¹'
      (Set.Ioc 0 u ×ˢ levyBigSet) ∩ Set.Ioi s ×ˢ Set.univ = Set.Ioc s (s + u) ×ˢ levyBigSet := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioi, Set.mem_univ, and_true,
      tsub_pos_iff_lt, tsub_le_iff_left]
    tauto
  have hunion : Set.Ioc 0 (s + u) ×ˢ levyBigSet =
      Set.Ioc 0 s ×ˢ levyBigSet ∪ Set.Ioc s (s + u) ×ˢ levyBigSet := by
    rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc zero_le le_self_add]
  have hdisj : Disjoint (Set.Ioc 0 s ×ˢ levyBigSet) (Set.Ioc s (s + u) ×ˢ levyBigSet) :=
    Set.disjoint_prod.2 (Or.inl (Set.Ioc_disjoint_Ioc_of_le le_rfl))
  have hint := integrableOn_jumpCutoff_jumpPointMeasure hx (s + u)
  rw [hunion] at hint
  rw [hset, hunion, setIntegral_union hdisj (measurableSet_Ioc.prod hB) hint.left_of_union hint.right_of_union]
  ring

end Kallenberg.Internal.LevyProcesses
