/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.RegenerativeSetFiveCases
public import Kallenberg.Internal.Feller.LevyProcess
public import Kallenberg.InfinitelyDivisible.LevyKhinchin
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
public import Kallenberg.Internal.LevyProcesses.EuclideanLine
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import all Kallenberg.Internal.LocalTime.RegenerativeSetFiveCases

/-! # Auxiliary results: Laplace exponent with killing

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.InverseExcursions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Kallenberg.Internal.LocalTime

/-! ### The Laplace kernel of a subordinator -/

/-- The Laplace kernel `t ↦ E e^{-u Y_t}` of a process `Y`. -/
private noncomputable def laplaceKernel {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (Y : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (t : ℝ≥0) : ℝ :=
  ∫ ω, Real.exp (-((u : ℝ) * Y t ω)) ∂P

private lemma aestronglyMeasurable_exp_mul {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℝ≥0 → Ω → ℝ} (hYaem : ∀ t, AEMeasurable (Y t) P) (u : ℝ≥0) (t : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ Real.exp (-((u : ℝ) * Y t ω))) P := by
  have hcont : Continuous fun x : ℝ ↦ Real.exp (-((u : ℝ) * x)) := by fun_prop
  exact (hcont.measurable.comp_aemeasurable (hYaem t)).aestronglyMeasurable

private lemma integrable_exp_mul {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hY : IsSubordinator Y P)
    (hYaem : ∀ t, AEMeasurable (Y t) P) (u : ℝ≥0) (t : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (-((u : ℝ) * Y t ω))) P := by
  refine Integrable.of_bound (aestronglyMeasurable_exp_mul hYaem u t) 1 ?_
  filter_upwards [hY.nonneg t] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg u.coe_nonneg hω)

private lemma laplaceKernel_nonneg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (Y : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (t : ℝ≥0) :
    0 ≤ laplaceKernel P Y u t :=
  integral_nonneg_of_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)

private lemma laplaceKernel_le_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hY : IsSubordinator Y P)
    (hYaem : ∀ t, AEMeasurable (Y t) P) (u : ℝ≥0) (t : ℝ≥0) :
    laplaceKernel P Y u t ≤ 1 := by
  calc
    laplaceKernel P Y u t = ∫ ω, Real.exp (-((u : ℝ) * Y t ω)) ∂P := rfl
    _ ≤ ∫ _, (1 : ℝ) ∂P := by
      refine integral_mono_ae (integrable_exp_mul hY hYaem u t) (integrable_const 1) ?_
      filter_upwards [hY.nonneg t] with ω hω
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg u.coe_nonneg hω)
    _ = 1 := by simp

private lemma laplaceKernel_mul {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsSubordinator Y P) (u : ℝ≥0) (s t : ℝ≥0) :
    laplaceKernel P Y u (s + t) = laplaceKernel P Y u s * laplaceKernel P Y u t := by
  obtain ⟨hP, hYaem⟩ :=
    Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable hY.toIsLevyProcess
  have : IsProbabilityMeasure P := hP
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-((u : ℝ) * x))
  have hφ : Measurable φ := by fun_prop
  have hstat0 : IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (fun ω ↦ Y (0 + t) ω - Y 0 ω) P P :=
    hY.hasStationaryIncrements s 0 t
  have hY0 : (fun ω ↦ Y (0 + t) ω - Y 0 ω) =ᵐ[P] Y t := by
    filter_upwards [hY.zero] with ω hω
    simp [hω]
  have hstat : IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω) (Y t) P P :=
    hstat0.trans (IdentDistrib.of_ae_eq hstat0.aemeasurable_snd hY0)
  have hstat_fun : IdentDistrib (fun ω ↦ φ (Y (s + t) ω - Y s ω)) (fun ω ↦ φ (Y t ω)) P P :=
    hstat.comp hφ
  have hIntEq : ∫ ω, φ (Y (s + t) ω - Y s ω) ∂P = ∫ ω, φ (Y t ω) ∂P :=
    hstat_fun.integral_eq
  have hind : (Y s) ⟂ᵢ[P] (fun ω ↦ Y (s + t) ω - Y s ω) :=
    hY.hasIndepIncrements.indepFun_eval_sub (r := 0) (s := s) (t := s + t)
      zero_le (le_add_of_nonneg_right zero_le) hY.zero
  have hind_fun : (fun ω ↦ φ (Y s ω)) ⟂ᵢ[P] (fun ω ↦ φ (Y (s + t) ω - Y s ω)) :=
    hind.comp hφ hφ
  have h1 : AEStronglyMeasurable (fun ω ↦ φ (Y s ω)) P :=
    (hφ.comp_aemeasurable (hYaem s)).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun ω ↦ φ (Y (s + t) ω - Y s ω)) P :=
    (hφ.comp_aemeasurable ((hYaem (s + t)).sub (hYaem s))).aestronglyMeasurable
  have hmul_int := hind_fun.integral_mul_eq_mul_integral h1 h2
  calc
    laplaceKernel P Y u (s + t)
        = ∫ ω, Real.exp (-((u : ℝ) * Y (s + t) ω)) ∂P := rfl
    _ = ∫ ω, Real.exp (-((u : ℝ) * Y s ω)) *
          Real.exp (-((u : ℝ) * (Y (s + t) ω - Y s ω))) ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [← Real.exp_add]
      congr 1
      ring
    _ = (∫ ω, Real.exp (-((u : ℝ) * Y s ω)) ∂P) *
          (∫ ω, Real.exp (-((u : ℝ) * (Y (s + t) ω - Y s ω))) ∂P) := by
      simpa [Pi.mul_apply] using hmul_int
    _ = laplaceKernel P Y u s * laplaceKernel P Y u t := by
      rw [hIntEq]
      rfl

private lemma laplaceKernel_antitone {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsSubordinator Y P) (u : ℝ≥0) :
    Antitone (laplaceKernel P Y u) := by
  obtain ⟨hP, hYaem⟩ :=
    Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable hY.toIsLevyProcess
  have : IsProbabilityMeasure P := hP
  intro s t hst
  have hts : t = s + (t - s) := (add_tsub_cancel_of_le hst).symm
  rw [hts, laplaceKernel_mul hY u s (t - s)]
  calc
    laplaceKernel P Y u s * laplaceKernel P Y u (t - s)
        ≤ laplaceKernel P Y u s * 1 := by
      exact mul_le_mul_of_nonneg_left (laplaceKernel_le_one hY hYaem u (t - s))
        (laplaceKernel_nonneg Y u s)
    _ = laplaceKernel P Y u s := mul_one _

private lemma laplaceKernel_one_pos {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsSubordinator Y P) (u : ℝ≥0) :
    0 < laplaceKernel P Y u 1 := by
  obtain ⟨hP, hYaem⟩ :=
    Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable hY.toIsLevyProcess
  have : IsProbabilityMeasure P := hP
  exact integral_exp_pos (integrable_exp_mul hY hYaem u 1)

private lemma laplaceKernel_one_eq_of_hasNonnegCharacteristics {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ} (hY : IsSubordinator Y P) {c : ℝ≥0} {ν : Measure ℝ}
    (hchar : HasNonnegCharacteristics (P.map (Y 1)) c ν) (u : ℝ≥0) :
    laplaceKernel P Y u 1 =
      Real.exp (-((c : ℝ) * (u : ℝ) + ∫ x : ℝ, (1 - Real.exp (-((u : ℝ) * x))) ∂ν)) := by
  obtain ⟨hP, hYaem⟩ :=
    Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable hY.toIsLevyProcess
  have : IsProbabilityMeasure P := hP
  rcases hchar with ⟨T, hdrift, hlevy, horth⟩
  let uE : EuclideanSpace ℝ (Fin 1) := toEuclideanOne (u : ℝ)
  have huE : uE ∈ nonnegOrthant 1 := by
    intro i
    fin_cases i
    simp [uE, Kallenberg.Internal.LevyProcesses.toEuclideanOne_apply, u.coe_nonneg]
  have hlap := HasOrthantCharacteristics.laplaceTransform_eq horth huE
  have hmap : (P.map (Y 1)).map toEuclideanOne = P.map (fun ω ↦ toEuclideanOne (Y 1 ω)) := by
    simpa [Function.comp_def] using
      AEMeasurable.map_map_of_aemeasurable (g := toEuclideanOne) (f := Y 1) (μ := P)
        Kallenberg.Internal.LevyProcesses.measurable_toEuclideanOne.aemeasurable (hYaem 1)
  have hlapP : laplaceTransform ((P.map (Y 1)).map toEuclideanOne) uE =
      laplaceKernel P Y u 1 := by
    unfold laplaceTransform laplaceKernel
    rw [hmap]
    rw [integral_map (φ := fun ω ↦ toEuclideanOne (Y 1 ω))
      (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-inner ℝ uE x)) ?_ ?_]
    · apply integral_congr_ae
      filter_upwards with ω
      rw [Kallenberg.Internal.LevyProcesses.inner_toEuclideanOne]
    · exact Kallenberg.Internal.LevyProcesses.measurable_toEuclideanOne.comp_aemeasurable (hYaem 1)
    · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦
        Real.exp (-inner ℝ uE x)).aestronglyMeasurable
  rw [← hlapP, hlap]
  congr 1
  rw [hdrift, Kallenberg.Internal.LevyProcesses.inner_toEuclideanOne]
  have hInt_map : ∫ x : EuclideanSpace ℝ (Fin 1), (1 - Real.exp (-⟪uE, x⟫)) ∂T.levy =
      ∫ y : ℝ, (1 - Real.exp (-((u : ℝ) * y))) ∂ν := by
    rw [hlevy]
    rw [integral_map (φ := toEuclideanOne)
      (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.exp (-⟪uE, x⟫))
      Kallenberg.Internal.LevyProcesses.measurable_toEuclideanOne.aemeasurable ?_]
    · apply integral_congr_ae
      filter_upwards with y
      rw [Kallenberg.Internal.LevyProcesses.inner_toEuclideanOne]
    · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦
        1 - Real.exp (-⟪uE, x⟫)).aestronglyMeasurable
  rw [hInt_map]
  ring

private lemma one_sub_expNeg_toReal {u : ℝ≥0} {z : ℝ≥0∞} (hz : z ≠ ∞) :
    1 - Real.exp (-((u : ℝ) * ENNReal.toReal z)) =
      1 - ENNReal.expNeg ((u : ℝ≥0∞) * z) := by
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal (p := u)]
  conv_rhs => rw [← ENNReal.ofReal_toReal hz]
  rw [← ENNReal.ofReal_mul u.coe_nonneg]
  exact (ENNReal.expNeg_ofReal (mul_nonneg u.coe_nonneg ENNReal.toReal_nonneg)).symm

private lemma ae_nonneg_one_sub_exp_neg {u : ℝ≥0} (T : OrthantPair 1) :
    0 ≤ᵐ[T.levy] fun x : EuclideanSpace ℝ (Fin 1) ↦
      1 - Real.exp (-⟪toEuclideanOne (u : ℝ), x⟫) := by
  let uE : EuclideanSpace ℝ (Fin 1) := toEuclideanOne (u : ℝ)
  have huE : uE ∈ nonnegOrthant 1 := by
    intro i
    fin_cases i
    simp [uE, Kallenberg.Internal.LevyProcesses.toEuclideanOne_apply, u.coe_nonneg]
  rw [Filter.EventuallyLE, ae_iff]
  refine measure_mono_null ?_ T.levy_compl
  intro x hx
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, not_le] at hx
  rw [Set.mem_compl_iff]
  intro hxorth
  have huE' : ∀ i, 0 ≤ uE i := huE
  have hxorth' : ∀ i, 0 ≤ x i := hxorth
  have hinner : 0 ≤ inner ℝ uE x :=
    Kallenberg.Internal.LimitTheorems.inner_nonneg_of_nonneg huE' hxorth'
  have hexp : Real.exp (-inner ℝ uE x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hinner)
  have hnonneg : 0 ≤ 1 - Real.exp (-inner ℝ uE x) := sub_nonneg.mpr hexp
  linarith

private lemma ofReal_integral_one_sub_exp_neg_eq_lintegral {ρ : Measure ℝ≥0∞}
    {T : OrthantPair 1} {u : ℝ≥0}
    (hlevy : T.levy = ((ρ.restrict {∞}ᶜ).map ENNReal.toReal).map toEuclideanOne) :
    ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 1),
        (1 - Real.exp (-⟪toEuclideanOne (u : ℝ), x⟫)) ∂T.levy) =
      ∫⁻ x, ENNReal.ofReal (1 - ENNReal.expNeg ((u : ℝ≥0∞) * x)) ∂(ρ.restrict {∞}ᶜ) := by
  let uE : EuclideanSpace ℝ (Fin 1) := toEuclideanOne (u : ℝ)
  have huE : uE ∈ nonnegOrthant 1 := by
    intro i
    fin_cases i
    simp [uE, Kallenberg.Internal.LevyProcesses.toEuclideanOne_apply, u.coe_nonneg]
  have hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.exp (-⟪uE, x⟫)) T.levy :=
    Kallenberg.Internal.InfinitelyDivisible.integrable_one_sub_exp_neg_inner T huE
  have h_nonneg : 0 ≤ᵐ[T.levy] fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.exp (-⟪uE, x⟫) :=
    ae_nonneg_one_sub_exp_neg T
  rw [ofReal_integral_eq_lintegral_ofReal hInt h_nonneg]
  rw [hlevy]
  rw [lintegral_map'
    (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (1 - Real.exp (-⟪uE, x⟫)))
    (g := toEuclideanOne) (μ := (ρ.restrict {∞}ᶜ).map ENNReal.toReal) ?_ ?_]
  · simp only [Kallenberg.Internal.LevyProcesses.inner_toEuclideanOne, uE]
    rw [lintegral_map'
      (f := fun y : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-((u : ℝ) * y))))
      (g := ENNReal.toReal) (μ := ρ.restrict {∞}ᶜ) ?_ ?_]
    · refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_singleton (∞ : ℝ≥0∞)).compl] with z hz
      rw [one_sub_expNeg_toReal hz]
    · exact (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun y : ℝ ↦
        1 - Real.exp (-((u : ℝ) * y)))).measurable.aemeasurable
    · exact ENNReal.measurable_toReal.aemeasurable
  · exact (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦
      1 - Real.exp (-⟪uE, x⟫))).measurable.aemeasurable
  · exact Kallenberg.Internal.LevyProcesses.measurable_toEuclideanOne.aemeasurable

private lemma lintegral_one_sub_expNeg_eq_of_restrict {u : ℝ≥0} (hu : 0 < u) (ρ : Measure ℝ≥0∞) :
    ∫⁻ x, ENNReal.ofReal (1 - ENNReal.expNeg ((u : ℝ≥0∞) * x)) ∂ρ =
      ∫⁻ x, ENNReal.ofReal (1 - ENNReal.expNeg ((u : ℝ≥0∞) * x)) ∂(ρ.restrict {∞}ᶜ) + ρ {∞} := by
  have hInfMeas : MeasurableSet ({∞} : Set ℝ≥0∞) := measurableSet_singleton ∞
  have hfun_top : ∀ z ∈ ({∞} : Set ℝ≥0∞),
      ENNReal.ofReal (1 - ENNReal.expNeg ((u : ℝ≥0∞) * z)) = 1 := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    have hu0 : (u : ℝ≥0∞) ≠ 0 := by exact_mod_cast hu.ne'
    rw [ENNReal.mul_top hu0, ENNReal.expNeg_top, sub_zero]
    simp
  have htop : ∫⁻ x in ({∞} : Set ℝ≥0∞),
      ENNReal.ofReal (1 - ENNReal.expNeg ((u : ℝ≥0∞) * x)) ∂ρ = ρ {∞} := by
    rw [setLIntegral_congr_fun hInfMeas hfun_top, setLIntegral_one]
  have hsplit := lintegral_add_compl (μ := ρ)
    (f := fun x : ℝ≥0∞ ↦ ENNReal.ofReal (1 - ENNReal.expNeg ((u : ℝ≥0∞) * x))) hInfMeas
  rw [← hsplit, htop, add_comm]

private lemma ae_expNeg_killed {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ≥0 → Ω → ℝ≥0∞} {Y : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {q : ℝ≥0}
    (hk : IsKilledSubordinator T Y ζ q P) {u : ℝ≥0} (hu : 0 < u) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ENNReal.expNeg ((u : ℝ≥0∞) * T s ω) =
      if (s : ℝ≥0∞) < ζ ω then Real.exp (-((u : ℝ) * Y s ω)) else 0 := by
  filter_upwards [hk.ae_eq, hk.isSubordinator.nonneg s] with ω hX hY
  by_cases h : (s : ℝ≥0∞) < ζ ω
  · rw [(hX s).1 h, ite_eq_left h]
    rw [← ENNReal.ofReal_coe_nnreal (p := u), ← ENNReal.ofReal_mul u.coe_nonneg]
    exact ENNReal.expNeg_ofReal (mul_nonneg u.coe_nonneg hY)
  · rw [(hX s).2 (le_of_not_gt h), ite_eq_right h]
    have hu0 : (u : ℝ≥0∞) ≠ 0 := by exact_mod_cast hu.ne'
    rw [ENNReal.mul_top hu0, ENNReal.expNeg_top]

private lemma integral_expNeg_killed_eq_mul_laplaceKernel {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {T : ℝ≥0 → Ω → ℝ≥0∞} {Y : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {q : ℝ≥0}
    (hk : IsKilledSubordinator T Y ζ q P) {u : ℝ≥0} (hu : 0 < u) (s : ℝ≥0) :
    ∫ ω, ENNReal.expNeg ((u : ℝ≥0∞) * T s ω) ∂P =
      Real.exp (-((q : ℝ) * (s : ℝ))) * laplaceKernel P Y u s := by
  classical
  obtain ⟨hP, hYaem⟩ :=
    Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable hk.isSubordinator.toIsLevyProcess
  have : IsProbabilityMeasure P := hP
  let ζ' : Ω → ℝ≥0∞ := hk.aemeasurable.mk ζ
  have hζ'm : Measurable ζ' := hk.aemeasurable.measurable_mk
  have hζ'ae : ζ =ᵐ[P] ζ' := hk.aemeasurable.ae_eq_mk
  have hζ_indep' : IndepFun ζ' (fun ω t ↦ Y t ω) P :=
    hk.indepFun.congr hζ'ae Filter.EventuallyEq.rfl
  have hae : ∀ᵐ ω ∂P, ENNReal.expNeg ((u : ℝ≥0∞) * T s ω) =
      if (s : ℝ≥0∞) < ζ' ω then Real.exp (-((u : ℝ) * Y s ω)) else 0 := by
    filter_upwards [ae_expNeg_killed hk hu s, hζ'ae] with ω hω hζω
    rw [hω, hζω]
  let A : Set Ω := {ω | (s : ℝ≥0∞) < ζ' ω}
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hζ'm
  let X : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hXm : Measurable X := measurable_const.indicator hAm
  let Yfun : Ω → ℝ := fun ω ↦ Real.exp (-((u : ℝ) * Y s ω))
  have hae_mul : ∀ᵐ ω ∂P, ENNReal.expNeg ((u : ℝ≥0∞) * T s ω) = X ω * Yfun ω := by
    filter_upwards [hae] with ω hω
    rw [hω]
    by_cases h : (s : ℝ≥0∞) < ζ' ω
    · simp [X, Yfun, A, h]
    · simp [X, Yfun, A, h]
  let φ : ℝ≥0∞ → ℝ := (Set.Ioi (s : ℝ≥0∞)).indicator (fun _ ↦ (1 : ℝ))
  have hφ : Measurable φ := measurable_const.indicator measurableSet_Ioi
  let ψ : (ℝ≥0 → ℝ) → ℝ := fun y ↦ Real.exp (-((u : ℝ) * y s))
  have hψ : Measurable ψ := by fun_prop
  have hφζ' : φ ∘ ζ' = X := by
    funext ω
    by_cases h : (s : ℝ≥0∞) < ζ' ω
    · simp [φ, X, A, h]
    · simp [φ, X, A, h]
  have hindXY : X ⟂ᵢ[P] Yfun := by
    have h1 : φ ∘ ζ' = X := hφζ'
    have h2 : ψ ∘ (fun ω t ↦ Y t ω) = Yfun := rfl
    rw [← h1, ← h2]
    exact hζ_indep'.comp hφ hψ
  have hX_aesm : AEStronglyMeasurable X P := hXm.aestronglyMeasurable
  have hY_aesm : AEStronglyMeasurable Yfun P := aestronglyMeasurable_exp_mul hYaem u s
  have hmul_int := hindXY.integral_mul_eq_mul_integral hX_aesm hY_aesm
  have hIntX : ∫ ω, X ω ∂P = Real.exp (-((q : ℝ) * (s : ℝ))) := by
    change ∫ ω, A.indicator (1 : Ω → ℝ) ω ∂P = _
    rw [integral_indicator_one hAm, measureReal_def]
    have hAmeasure : P A = ENNReal.ofReal (Real.exp (-((q : ℝ) * (s : ℝ)))) := by
      have hAeq : A =ᵐ[P] {ω | (s : ℝ≥0∞) < ζ ω} := by
        filter_upwards [hζ'ae] with ω hζω
        simp [A, hζω]
      rw [measure_congr hAeq, hk.measure_lt s]
    rw [hAmeasure, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hIntY : ∫ ω, Yfun ω ∂P = laplaceKernel P Y u s := rfl
  rw [integral_congr_ae hae_mul]
  calc
    ∫ ω, (X * Yfun) ω ∂P = (∫ ω, X ω ∂P) * (∫ ω, Yfun ω ∂P) := hmul_int
    _ = Real.exp (-((q : ℝ) * (s : ℝ))) * laplaceKernel P Y u s := by rw [hIntX, hIntY]

private lemma real_integral_one_sub_exp_neg_eq {ρ : Measure ℝ≥0∞} {T : OrthantPair 1} {u : ℝ≥0}
    (hlevy : T.levy = ((ρ.restrict {∞}ᶜ).map ENNReal.toReal).map toEuclideanOne) :
    ∫ y : ℝ, (1 - Real.exp (-((u : ℝ) * y))) ∂((ρ.restrict {∞}ᶜ).map ENNReal.toReal) =
      ∫ x : EuclideanSpace ℝ (Fin 1),
        (1 - Real.exp (-⟪toEuclideanOne (u : ℝ), x⟫)) ∂T.levy := by
  rw [hlevy]
  rw [integral_map (φ := toEuclideanOne)
    (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.exp (-⟪toEuclideanOne (u : ℝ), x⟫))
    Kallenberg.Internal.LevyProcesses.measurable_toEuclideanOne.aemeasurable ?_]
  · apply integral_congr_ae
    filter_upwards with y
    rw [Kallenberg.Internal.LevyProcesses.inner_toEuclideanOne]
  · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦
      1 - Real.exp (-⟪toEuclideanOne (u : ℝ), x⟫)).aestronglyMeasurable

/-- Check of `HasExtendedSubordinatorCharacteristics`: such a process is an extended subordinator,
and its Laplace transform is `E e^{-u T_s} = exp (-s (c u + ∫ (1 - e^{-u x}) ρ(dx)))` for `u > 0`,
where `e^{-∞} = 0`. The mass of `ρ` at `∞` is the killing rate. -/
theorem isExtendedSubordinator_and_integral_expNeg_of_hasExtendedSubordinatorCharacteristics
    {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {T : ℝ≥0 → Ω → ℝ≥0∞} {c : ℝ≥0} {ρ : Measure ℝ≥0∞}
    (hT : HasExtendedSubordinatorCharacteristics T c ρ P) :
    IsExtendedSubordinator T P ∧ ∀ u : ℝ≥0, 0 < u → ∀ s : ℝ≥0,
      ∫ ω, ENNReal.expNeg (u * T s ω) ∂P =
        ENNReal.expNeg (s * (c * u + ∫⁻ x, ENNReal.ofReal (1 - ENNReal.expNeg (u * x)) ∂ρ)) := by
  rcases hT with ⟨_hρ0, Y, ζ, q, hρq, hk, hchar⟩
  refine ⟨⟨Y, ζ, q, hk⟩, ?_⟩
  intro u hu s
  obtain ⟨hP, hYaem⟩ :=
    Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable
      hk.isSubordinator.toIsLevyProcess
  have : IsProbabilityMeasure P := hP
  have hchar_orig := hchar
  rcases hchar with ⟨Tpair, hdrift, hlevy, horth⟩
  let uE : EuclideanSpace ℝ (Fin 1) := toEuclideanOne (u : ℝ)
  let I_c : ℝ := ∫ x : EuclideanSpace ℝ (Fin 1), (1 - Real.exp (-⟪uE, x⟫)) ∂Tpair.levy
  have hI_eq : ∫ y : ℝ, (1 - Real.exp (-((u : ℝ) * y))) ∂((ρ.restrict {∞}ᶜ).map ENNReal.toReal) =
      I_c := by
    simpa [I_c, uE] using real_integral_one_sub_exp_neg_eq (u := u) hlevy
  have hI_c_nonneg : 0 ≤ I_c := by
    simpa [I_c, uE] using integral_nonneg_of_ae (ae_nonneg_one_sub_exp_neg (u := u) Tpair)
  have hg1 : laplaceKernel P Y u 1 = Real.exp (-((c : ℝ) * (u : ℝ) + I_c)) := by
    have h := laplaceKernel_one_eq_of_hasNonnegCharacteristics hk.isSubordinator hchar_orig u
    rw [hI_eq] at h
    exact h
  have hmul : ∀ s t : ℝ≥0, laplaceKernel P Y u (s + t) =
      laplaceKernel P Y u s * laplaceKernel P Y u t :=
    laplaceKernel_mul hk.isSubordinator u
  have hanti : Antitone (laplaceKernel P Y u) :=
    laplaceKernel_antitone hk.isSubordinator u
  have hle_one : ∀ t : ℝ≥0, laplaceKernel P Y u t ≤ 1 :=
    fun t ↦ laplaceKernel_le_one hk.isSubordinator hYaem u t
  have hg1_pos : 0 < laplaceKernel P Y u 1 :=
    laplaceKernel_one_pos hk.isSubordinator u
  obtain ⟨rate, hrate⟩ :=
    exists_eq_exp_of_antitone_of_mul hmul hanti hle_one zero_lt_one hg1_pos
  have hrate1 : laplaceKernel P Y u 1 = Real.exp (-(rate : ℝ)) := by
    simpa using hrate 1
  have hrate_eq : (rate : ℝ) = (c : ℝ) * (u : ℝ) + I_c := by
    have h : Real.exp (-(rate : ℝ)) = Real.exp (-((c : ℝ) * (u : ℝ) + I_c)) := by
      rw [← hrate1, hg1]
    linarith [Real.exp_eq_exp.mp h]
  have hI_lintegral :
      ∫⁻ x, ENNReal.ofReal (1 - ENNReal.expNeg ((u : ℝ≥0∞) * x)) ∂(ρ.restrict {∞}ᶜ) =
        ENNReal.ofReal I_c := by
    simpa [I_c, uE] using (ofReal_integral_one_sub_exp_neg_eq_lintegral (u := u) hlevy).symm
  have hIρ :
      ∫⁻ x, ENNReal.ofReal (1 - ENNReal.expNeg ((u : ℝ≥0∞) * x)) ∂ρ =
        ENNReal.ofReal I_c + (q : ℝ≥0∞) := by
    rw [lintegral_one_sub_expNeg_eq_of_restrict hu ρ, hI_lintegral, hρq]
  have hcoeu : (c : ℝ≥0∞) * (u : ℝ≥0∞) = ENNReal.ofReal ((c : ℝ) * (u : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := c), ← ENNReal.ofReal_coe_nnreal (p := u),
      ← ENNReal.ofReal_mul c.coe_nonneg]
  have hqu : (q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := q)]
  have hcu_nonneg : 0 ≤ (c : ℝ) * (u : ℝ) := mul_nonneg c.coe_nonneg u.coe_nonneg
  have hq_nonneg : 0 ≤ (q : ℝ) := q.coe_nonneg
  have harg_nonneg : 0 ≤ (c : ℝ) * (u : ℝ) + I_c + (q : ℝ) := by linarith
  have hsum :
      (c : ℝ≥0∞) * (u : ℝ≥0∞) + (ENNReal.ofReal I_c + (q : ℝ≥0∞)) =
        ENNReal.ofReal ((c : ℝ) * (u : ℝ) + I_c + (q : ℝ)) := by
    rw [hcoeu, hqu, ← add_assoc, ← ENNReal.ofReal_add hcu_nonneg hI_c_nonneg,
      ← ENNReal.ofReal_add (add_nonneg hcu_nonneg hI_c_nonneg) hq_nonneg]
  have hRHS :
      ENNReal.expNeg ((s : ℝ≥0∞) * ((c : ℝ≥0∞) * (u : ℝ≥0∞) +
          ∫⁻ x, ENNReal.ofReal (1 - ENNReal.expNeg ((u : ℝ≥0∞) * x)) ∂ρ)) =
        Real.exp (-((s : ℝ) * ((c : ℝ) * (u : ℝ) + I_c + (q : ℝ)))) := by
    rw [hIρ, hsum, ← ENNReal.ofReal_coe_nnreal (p := s), ← ENNReal.ofReal_mul s.coe_nonneg]
    exact ENNReal.expNeg_ofReal (mul_nonneg s.coe_nonneg harg_nonneg)
  rw [integral_expNeg_killed_eq_mul_laplaceKernel hk hu s, hrate s, hRHS, ← Real.exp_add]
  congr 1
  rw [hrate_eq]
  ring

end Kallenberg.Internal.LocalTime
