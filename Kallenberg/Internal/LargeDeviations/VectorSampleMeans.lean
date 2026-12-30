/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.LargeDeviationExponentialMoments
public import Kallenberg.Internal.LargeDeviations.LargeDeviationExtendedReals
public import Kallenberg.Internal.LargeDeviations.GoodRateExponentialTightness
public import Kallenberg.Internal.LargeDeviations.CumulantChangeOfMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.MGFAnalytic

/-! # Auxiliary results: Sample means in a Euclidean space

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.SampleMeans`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology Function

namespace Kallenberg.Internal.LargeDeviations

/-! ### Elementary facts about finite cumulant functions -/

section CumulantFacts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

private lemma measurable_exp_inner (u : E) :
    Measurable (fun x : E => Real.exp ⟪u, x⟫) := by
  fun_prop

omit [BorelSpace E] [IsProbabilityMeasure μ] in
private lemma lintegral_exp_inner_lt_top {u : E}
    (hΛ : cumulantFunction μ u < ⊤) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ⟪u, x⟫) ∂μ < ⊤ := by
  have h := hΛ
  simp only [cumulantFunction, cumulantFunctional, ENNReal.log_lt_top_iff] at h
  exact h

omit [IsProbabilityMeasure μ] in
private lemma integrable_exp_inner {u : E}
    (hΛ : cumulantFunction μ u < ⊤) :
    Integrable (fun x : E => Real.exp ⟪u, x⟫) μ := by
  have hlt := lintegral_exp_inner_lt_top (μ := μ) hΛ
  exact (lintegral_ofReal_ne_top_iff_integrable (measurable_exp_inner u).aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.exp_pos _).le)).1 (ne_of_lt hlt)

private lemma lintegral_exp_inner_ne_zero (u : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ⟪u, x⟫) ∂μ ≠ 0 := by
  have hmeas : Measurable (fun x : E => ENNReal.ofReal (Real.exp ⟪u, x⟫)) :=
    ENNReal.continuous_ofReal.measurable.comp (measurable_exp_inner u)
  have hpos : 0 < ∫⁻ x, ENNReal.ofReal (Real.exp ⟪u, x⟫) ∂μ := by
    rw [lintegral_pos_iff_support hmeas]
    have hsupp : Function.support (fun x : E => ENNReal.ofReal (Real.exp ⟪u, x⟫)) = Set.univ := by
      ext x
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    rw [hsupp, measure_univ]
    exact one_pos
  exact hpos.ne'

private lemma cumulantFunction_ne_bot {u : E} :
    cumulantFunction μ u ≠ ⊥ := by
  intro h
  rw [cumulantFunction, cumulantFunctional] at h
  exact lintegral_exp_inner_ne_zero (μ := μ) u (ENNReal.log_eq_bot_iff.mp h)

private lemma cumulantFunction_eq_coe_toReal {u : E}
    (hΛ : cumulantFunction μ u < ⊤) :
    (((cumulantFunction μ u).toReal : ℝ) : EReal) = cumulantFunction μ u :=
  EReal.coe_toReal (ne_of_lt hΛ) (cumulantFunction_ne_bot (μ := μ))

private lemma exp_toReal_cumulantFunction {u : E}
    (hΛ : cumulantFunction μ u < ⊤) :
    Real.exp (cumulantFunction μ u).toReal = ∫ x : E, Real.exp ⟪u, x⟫ ∂μ := by
  have hInt : Integrable (fun x : E => Real.exp ⟪u, x⟫) μ := integrable_exp_inner (μ := μ) hΛ
  have hpos : 0 < ∫ x : E, Real.exp ⟪u, x⟫ ∂μ := integral_exp_pos hInt
  have hlint : ∫⁻ x, ENNReal.ofReal (Real.exp ⟪u, x⟫) ∂μ =
      ENNReal.ofReal (∫ x : E, Real.exp ⟪u, x⟫ ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun x => (Real.exp_pos _).le)).symm
  have hlog : cumulantFunction μ u =
      (Real.log (∫ x : E, Real.exp ⟪u, x⟫ ∂μ) : EReal) := by
    rw [cumulantFunction, cumulantFunctional, hlint,
      ENNReal.log_ofReal_of_pos hpos]
  have hreal : (cumulantFunction μ u).toReal = Real.log (∫ x : E, Real.exp ⟪u, x⟫ ∂μ) := by
    rw [hlog, EReal.toReal_coe]
  rw [hreal, Real.exp_log hpos]

end CumulantFacts

/-! ### Lower semicontinuity of the rate -/

section LegendreTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

private lemma toENNReal_cumulantTransform_eq_iSup
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) (x : E) :
    (cumulantTransform μ x).toENNReal =
      ⨆ u : E, ENNReal.ofReal (⟪u, x⟫ - (cumulantFunction μ u).toReal) := by
  calc
    (cumulantTransform μ x).toENNReal
        = (⨆ u : E, (((⟪u, x⟫ - (cumulantFunction μ u).toReal : ℝ) : EReal))).toENNReal := by
          congr 1
          rw [cumulantTransform, legendreFenchel]
          refine iSup_congr fun u => ?_
          conv_lhs => rw [← cumulantFunction_eq_coe_toReal (μ := μ) (hΛ u)]
          rw [← EReal.coe_sub]
    _ = ⨆ u : E, ENNReal.ofReal (⟪u, x⟫ - (cumulantFunction μ u).toReal) := by
          rw [toENNReal_iSup]
          simp only [EReal.real_coe_toENNReal]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_ofReal_inner_sub (u : E) (c : ℝ) :
    Continuous (fun x : E => ENNReal.ofReal (⟪u, x⟫ - c)) :=
  ENNReal.continuous_ofReal.comp ((by fun_prop : Continuous fun x : E => (⟪u, x⟫ : ℝ)).sub continuous_const)

private lemma lowerSemicontinuous_cumulantTransform_toENNReal
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) :
    LowerSemicontinuous (fun x : E => (cumulantTransform μ x).toENNReal) := by
  have hfun : (fun x : E => (cumulantTransform μ x).toENNReal) =
      fun x : E => ⨆ u : E, ENNReal.ofReal (⟪u, x⟫ - (cumulantFunction μ u).toReal) := by
    ext x
    exact toENNReal_cumulantTransform_eq_iSup hΛ x
  rw [hfun]
  exact lowerSemicontinuous_iSup fun u =>
    (continuous_ofReal_inner_sub u (cumulantFunction μ u).toReal).lowerSemicontinuous

end LegendreTransform

/-! ### Exponential moments of sums and Chernoff bounds -/

section Chernoff

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : MeasurableSpace Ω} {P : Measure Ω}
  {ξ : ℕ → Ω → E} {μ : Measure E} [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma inner_sampleMean_eq (u : E) (ξ : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    ⟪u, sampleMean ξ n ω⟫ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ⟪u, ξ k ω⟫ := by
  rw [sampleMean, inner_smul_right, inner_sum]

omit [FiniteDimensional ℝ E] in
/-- Chernoff's bound: the probability that the sample mean is in the half-space `{y | t ≤ ⟪u, y⟫}`
is at most `exp (n (Λ(u) - t))`. -/
private lemma measure_inner_sampleMean_ge_le
    (hξ : iIndepFun ξ P) (hμ : ∀ n, HasLaw (ξ n) μ P)
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤)
    {n : ℕ} (hn : 1 ≤ n) (u : E) (t : ℝ) :
    P {ω | t ≤ ⟪u, sampleMean ξ n ω⟫} ≤
      ENNReal.ofReal (Real.exp (n * ((cumulantFunction μ u).toReal - t))) := by
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_le_sum_le_exp hξ hμ (f := fun y ↦ ⟪u, y⟫) (by fun_prop)
    (cumulantFunction_eq_coe_toReal (μ := μ) (hΛ u)).ge t n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Set.mem_ofPred_eq, inner_sampleMean_eq, inv_mul_eq_div, le_div_iff₀ hn'] at hω
  rwa [Set.mem_ofPred_eq, mul_comm]

end Chernoff

/-! ### Compact upper bound -/

section CompactUpper

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : MeasurableSpace Ω} {P : Measure Ω}
  {ξ : ℕ → Ω → E} {μ : Measure E} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma measure_map_sampleMean_apply
    (hμ : ∀ n, HasLaw (ξ n) μ P) (n : ℕ) {U : Set E}
    (hU : MeasurableSet U) :
    (P.map (sampleMean ξ n)) U = P {ω | sampleMean ξ n ω ∈ U} := by
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_sampleMean (fun k => (hμ k).aemeasurable) n) hU]
  rfl

private lemma limsup_map_sampleMean_le_of_forall_gt
    (hξ : iIndepFun ξ P) (hμ : ∀ n, HasLaw (ξ n) μ P)
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) {K : Set E} (hK : IsCompact K) (R : ℝ)
    (hR : ∀ x ∈ K, (R : EReal) < ((cumulantTransform μ x).toENNReal : EReal)) :
    limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log ((P.map (sampleMean ξ n)) K)) atTop ≤ ((-R : ℝ) : EReal) := by
  have hspeed := tendsto_inv_natCast_nhdsGT_zero
  refine limsup_mul_log_measure_le_of_isCompact (μ := fun n : ℕ => P.map (sampleMean ξ n)) hspeed hK ?_
  intro x hxK
  have hxI := hR x hxK
  have hR_lt_transform : (R : EReal) < cumulantTransform μ x := by
    by_cases hR0 : 0 ≤ R
    · have hcast : (((cumulantTransform μ x).toENNReal : ℝ≥0∞) : EReal) = cumulantTransform μ x :=
        EReal.coe_toENNReal (cumulantTransform_nonneg μ x)
      simpa [hcast] using hxI
    · have hRneg : R < 0 := lt_of_not_ge hR0
      exact (EReal.coe_lt_coe_iff.2 hRneg).trans_le (cumulantTransform_nonneg μ x)
  rw [cumulantTransform, legendreFenchel] at hR_lt_transform
  obtain ⟨u, hu⟩ := lt_iSup_iff.mp hR_lt_transform
  rw [← cumulantFunction_eq_coe_toReal (μ := μ) (hΛ u), ← EReal.coe_sub] at hu
  have hRreal : R < ⟪u, x⟫ - (cumulantFunction μ u).toReal := EReal.coe_lt_coe_iff.1 hu
  let Λu : ℝ := (cumulantFunction μ u).toReal
  let U : Set E := {y | R < ⟪u, y⟫ - Λu}
  have hU_open : IsOpen U := by
    have hcont : Continuous (fun y : E => ⟪u, y⟫ - Λu) := by fun_prop
    exact isOpen_lt continuous_const hcont
  have hxU : x ∈ U := hRreal
  refine ⟨U, hU_open.mem_nhds hxU, ?_⟩
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hbound_sets : ∀ᶠ n : ℕ in atTop,
      (P.map (sampleMean ξ n)) U ≤
        ENNReal.ofReal (Real.exp ((-R) / ((n : ℝ)⁻¹))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hmap := measure_map_sampleMean_apply hμ n hU_meas
    rw [hmap]
    have hsub : {ω | sampleMean ξ n ω ∈ U} ⊆
        {ω | Λu + R ≤ ⟪u, sampleMean ξ n ω⟫} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, U] at hω ⊢
      linarith
    have hcher := measure_inner_sampleMean_ge_le hξ hμ hΛ hn u (Λu + R)
    have hsub_le : P {ω | sampleMean ξ n ω ∈ U} ≤
        P {ω | Λu + R ≤ ⟪u, sampleMean ξ n ω⟫} := measure_mono hsub
    refine hsub_le.trans ?_
    refine hcher.trans (le_of_eq ?_)
    congr 2
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [div_eq_mul_inv]
    field_simp [hn0]
    ring
  exact limsup_mul_log_le_of_eventually_le hspeed (C := 1) ENNReal.one_ne_top
    (by simpa using hbound_sets)

private lemma limsup_map_sampleMean_le_of_isCompact
    (hξ : iIndepFun ξ P) (hμ : ∀ n, HasLaw (ξ n) μ P)
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) {K : Set E} (hK : IsCompact K) :
    limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log ((P.map (sampleMean ξ n)) K)) atTop ≤
      -(((⨅ x ∈ K, (cumulantTransform μ x).toENNReal : ℝ≥0∞) : ℝ≥0∞) : EReal) := by
  let I : E → ℝ≥0∞ := fun x => (cumulantTransform μ x).toENNReal
  refine (EReal.le_of_forall_lt_iff_le).1 fun z hz => ?_
  have hz' : ((-z : ℝ) : EReal) < ((⨅ x ∈ K, I x : ℝ≥0∞) : EReal) := by
    have h := EReal.neg_lt_comm.mp hz
    simpa [I] using h
  refine (limsup_map_sampleMean_le_of_forall_gt hξ hμ hΛ hK (-z) ?_).trans_eq ?_
  · intro x hxK
    exact hz'.trans_le (EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le x hxK))
  · simp

end CompactUpper

/-! ### Exponential tightness -/

section ExponentialTightness

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : MeasurableSpace Ω} {P : Measure Ω}
  {ξ : ℕ → Ω → E} {μ : Measure E} [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ E] in
private lemma measure_abs_inner_sampleMean_ge_le
    (hξ : iIndepFun ξ P) (hμ : ∀ n, HasLaw (ξ n) μ P)
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤)
    {n : ℕ} (hn : 1 ≤ n) (e : E) (t : ℝ) :
    P {ω | t ≤ |⟪e, sampleMean ξ n ω⟫|} ≤
      ENNReal.ofReal (Real.exp (n * ((cumulantFunction μ e).toReal - t))) +
        ENNReal.ofReal (Real.exp (n * ((cumulantFunction μ (-e)).toReal - t))) := by
  have hsub : {ω | t ≤ |⟪e, sampleMean ξ n ω⟫|} ⊆
      {ω | t ≤ ⟪e, sampleMean ξ n ω⟫} ∪ {ω | t ≤ ⟪-e, sampleMean ξ n ω⟫} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_total 0 ⟪e, sampleMean ξ n ω⟫ with hc | hc
    · left
      simpa [abs_of_nonneg hc] using hω
    · right
      have habs : |⟪e, sampleMean ξ n ω⟫| = -⟪e, sampleMean ξ n ω⟫ := abs_of_nonpos hc
      rw [inner_neg_left]
      linarith
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  have h1 := measure_inner_sampleMean_ge_le hξ hμ hΛ hn e t
  have h2 := measure_inner_sampleMean_ge_le hξ hμ hΛ hn (-e) t
  exact add_le_add h1 h2

private lemma isExponentiallyTight_sampleMean
    (hξ : iIndepFun ξ P) (hμ : ∀ n, HasLaw (ξ n) μ P)
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) :
    IsExponentiallyTight (fun n : ℕ ↦ P.map (sampleMean ξ n)) (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop := by
  rw [isExponentiallyTight_iff]
  intro r
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  let d : ℕ := Module.finrank ℝ E
  let Λ : E → ℝ := fun u => (cumulantFunction μ u).toReal
  let C : ℝ := ∑ i : Fin d, (|Λ (b i)| + |Λ (-b i)|)
  have hΛ_le : ∀ i : Fin d, Λ (b i) ≤ C ∧ Λ (-b i) ≤ C := by
    intro i
    have hterm_nonneg : 0 ≤ |Λ (b i)| + |Λ (-b i)| := by positivity
    have hsum_nonneg : 0 ≤ ∑ j : Fin d, (|Λ (b j)| + |Λ (-b j)|) :=
      Finset.sum_nonneg fun _ _ => by positivity
    constructor
    · have h1 : Λ (b i) ≤ |Λ (b i)| := le_abs_self _
      have h2 : |Λ (b i)| ≤ |Λ (b i)| + |Λ (-b i)| := by linarith [abs_nonneg (Λ (-b i))]
      have h3 : |Λ (b i)| + |Λ (-b i)| ≤ C := by
        exact Finset.single_le_sum (f := fun j : Fin d => |Λ (b j)| + |Λ (-b j)|)
          (fun j _ => by positivity) (Finset.mem_univ i)
      exact h1.trans (h2.trans h3)
    · have h1 : Λ (-b i) ≤ |Λ (-b i)| := le_abs_self _
      have h2 : |Λ (-b i)| ≤ |Λ (b i)| + |Λ (-b i)| := by linarith [abs_nonneg (Λ (b i))]
      have h3 : |Λ (b i)| + |Λ (-b i)| ≤ C := by
        exact Finset.single_le_sum (f := fun j : Fin d => |Λ (b j)| + |Λ (-b j)|)
          (fun j _ => by positivity) (Finset.mem_univ i)
      exact h1.trans (h2.trans h3)
  have hspeed := tendsto_inv_natCast_nhdsGT_zero
  by_cases hd : d = 0
  · -- In dimension zero, the unit closed ball is the whole space.
    let K : Set E := Metric.closedBall 0 1
    have hK : IsCompact K := isCompact_closedBall 0 1
    refine ⟨K, hK, ?_⟩
    have hKc : Kᶜ = ∅ := by
      ext x
      simp only [K, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_empty_iff_false, iff_false, not_le]
      have hx : ‖x‖ ≤ Real.sqrt (Fintype.card (Fin d)) * ⨆ i : Fin d, ‖⟪b i, x⟫‖ :=
        b.norm_le_card_mul_iSup_norm_inner x
      have hcard : Fintype.card (Fin d) = 0 := by simp [d, hd]
      have hx0 : ‖x‖ ≤ 0 := by simpa [hcard] using hx
      linarith
    have hzero : ∀ n : ℕ, (P.map (sampleMean ξ n)) Kᶜ = 0 := by
      intro n
      rw [hKc, measure_empty]
    have hbound : ∀ᶠ n : ℕ in atTop,
        (P.map (sampleMean ξ n)) Kᶜ ≤
          (0 : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((-r - 1) / ((n : ℝ)⁻¹))) := by
      filter_upwards with n
      rw [hzero n, zero_mul]
    have hlim := limsup_mul_log_le_of_eventually_le hspeed
      (a := fun n : ℕ => (P.map (sampleMean ξ n)) Kᶜ) (C := 0) (by simp)
      (r := -r - 1) hbound
    exact hlim.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  · have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let R : ℝ := (|C + r| + 1) * Real.sqrt d
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
    let t : ℝ := R / Real.sqrt d
    have ht : t = |C + r| + 1 := by
      dsimp [t, R]
      field_simp [hsqrt_pos.ne']
    have hRnonneg : 0 ≤ R := by positivity
    let K : Set E := Metric.closedBall 0 R
    have hK : IsCompact K := isCompact_closedBall 0 R
    refine ⟨K, hK, ?_⟩
    have hsubset : Kᶜ ⊆ ⋃ i : Fin d, {y : E | t ≤ |⟪b i, y⟫|} := by
      intro y hy
      simp only [K, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      have hnorm : ‖y‖ ≤ Real.sqrt (d : ℝ) * ⨆ i : Fin d, ‖⟪b i, y⟫‖ := by
        simpa [d] using b.norm_le_card_mul_iSup_norm_inner y
      have h1 : t < ‖y‖ / Real.sqrt (d : ℝ) := by
        dsimp [t]
        exact div_lt_div_of_pos_right hy hsqrt_pos
      have h2 : ‖y‖ / Real.sqrt (d : ℝ) ≤ ⨆ i : Fin d, ‖⟪b i, y⟫‖ := by
        calc
          ‖y‖ / Real.sqrt (d : ℝ) ≤ (Real.sqrt (d : ℝ) * ⨆ i : Fin d, ‖⟪b i, y⟫‖) /
              Real.sqrt (d : ℝ) := div_le_div_of_nonneg_right hnorm hsqrt_pos.le
          _ = ⨆ i : Fin d, ‖⟪b i, y⟫‖ := by field_simp [hsqrt_pos.ne']
      have hlt : t < ⨆ i : Fin d, ‖⟪b i, y⟫‖ := h1.trans_le h2
      have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hlt
      exact ⟨i, by simpa [Real.norm_eq_abs] using hi.le⟩
    have hbound_event : ∀ᶠ n : ℕ in atTop,
        (P.map (sampleMean ξ n)) Kᶜ ≤
          (2 * (d : ℝ≥0∞)) * ENNReal.ofReal (Real.exp ((C - t) / ((n : ℝ)⁻¹))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hmap := measure_map_sampleMean_apply hμ n hK.isClosed.measurableSet.compl
      rw [hmap]
      have hsubset_pre : {ω | sampleMean ξ n ω ∈ Kᶜ} ⊆
          ⋃ i : Fin d, {ω | t ≤ |⟪b i, sampleMean ξ n ω⟫|} := by
        intro ω hω
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hsubset hω)
        exact Set.mem_iUnion.2 ⟨i, hi⟩
      have hunion : P {ω | sampleMean ξ n ω ∈ Kᶜ} ≤
          ∑ i : Fin d, P {ω | t ≤ |⟪b i, sampleMean ξ n ω⟫|} := by
        have hle := measure_biUnion_finset_le (μ := P) (Finset.univ : Finset (Fin d))
          (fun i : Fin d => {ω | t ≤ |⟪b i, sampleMean ξ n ω⟫|})
        have hset : (⋃ i : Fin d, {ω | t ≤ |⟪b i, sampleMean ξ n ω⟫|}) =
            ⋃ i ∈ (Finset.univ : Finset (Fin d)), {ω | t ≤ |⟪b i, sampleMean ξ n ω⟫|} := by
          simp
        rw [← hset] at hle
        exact (measure_mono hsubset_pre).trans hle
      have hcoord : ∀ i : Fin d, P {ω | t ≤ |⟪b i, sampleMean ξ n ω⟫|} ≤
          2 * ENNReal.ofReal (Real.exp (n * (C - t))) := by
        intro i
        have hbase := measure_abs_inner_sampleMean_ge_le hξ hμ hΛ hn (b i) t
        have hle1 : (cumulantFunction μ (b i)).toReal ≤ C := (hΛ_le i).1
        have hle2 : (cumulantFunction μ (-b i)).toReal ≤ C := (hΛ_le i).2
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hexp1 : Real.exp (n * ((cumulantFunction μ (b i)).toReal - t)) ≤
            Real.exp (n * (C - t)) := by
          apply Real.exp_le_exp.mpr
          have : 0 ≤ (n : ℝ) := by positivity
          nlinarith
        have hexp2 : Real.exp (n * ((cumulantFunction μ (-b i)).toReal - t)) ≤
            Real.exp (n * (C - t)) := by
          apply Real.exp_le_exp.mpr
          have : 0 ≤ (n : ℝ) := by positivity
          nlinarith
        have hterm1 : ENNReal.ofReal (Real.exp (n * ((cumulantFunction μ (b i)).toReal - t))) ≤
            ENNReal.ofReal (Real.exp (n * (C - t))) := ENNReal.ofReal_le_ofReal hexp1
        have hterm2 : ENNReal.ofReal (Real.exp (n * ((cumulantFunction μ (-b i)).toReal - t))) ≤
            ENNReal.ofReal (Real.exp (n * (C - t))) := ENNReal.ofReal_le_ofReal hexp2
        refine hbase.trans ?_
        calc
          ENNReal.ofReal (Real.exp (n * ((cumulantFunction μ (b i)).toReal - t))) +
              ENNReal.ofReal (Real.exp (n * ((cumulantFunction μ (-b i)).toReal - t)))
              ≤ ENNReal.ofReal (Real.exp (n * (C - t))) +
                  ENNReal.ofReal (Real.exp (n * (C - t))) := add_le_add hterm1 hterm2
          _ = 2 * ENNReal.ofReal (Real.exp (n * (C - t))) := by ring
      have hsum : ∑ i : Fin d, P {ω | t ≤ |⟪b i, sampleMean ξ n ω⟫|} ≤
          ∑ _i : Fin d, 2 * ENNReal.ofReal (Real.exp (n * (C - t))) :=
        Finset.sum_le_sum fun i _ => hcoord i
      have hsum2 : ∑ _i : Fin d, 2 * ENNReal.ofReal (Real.exp (n * (C - t))) =
          (2 * (d : ℝ≥0∞)) * ENNReal.ofReal (Real.exp (n * (C - t))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hexp_eq : n * (C - t) = (C - t) / ((n : ℝ)⁻¹) := by
        rw [div_eq_mul_inv, inv_inv]
        ring
      refine (hunion.trans hsum).trans ?_
      rw [hsum2, hexp_eq]
    have hlim := limsup_mul_log_le_of_eventually_le hspeed
      (a := fun n : ℕ => (P.map (sampleMean ξ n)) Kᶜ)
      (C := 2 * (d : ℝ≥0∞)) (by finiteness) (r := C - t) hbound_event
    have hCt : C - t = C - (|C + r| + 1) := by rw [ht]
    have hlt : C - t < -r := by
      rw [hCt]
      have hle : C + r ≤ |C + r| := le_abs_self _
      linarith
    exact hlim.trans_lt (EReal.coe_lt_coe_iff.2 hlt)

end ExponentialTightness

/-! ### Differentiability of the cumulant function and exponential tilts -/

section TiltedDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
private lemma integrableExpSet_tilted_eq_univ
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) (u v : E) :
    integrableExpSet (fun t : E => ⟪v, t⟫) (μ.tilted (fun t : E => ⟪u, t⟫)) = Set.univ := by
  ext s
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have hInt_u : Integrable (fun t : E => Real.exp ⟪u, t⟫) μ :=
    integrable_exp_inner (μ := μ) (hΛ u)
  rw [integrable_tilted_iff (μ := μ) (f := fun t : E => ⟪u, t⟫) (E := ℝ) hInt_u
    (fun t : E => Real.exp (s * ⟪v, t⟫))]
  have hEq : (fun t : E => Real.exp ⟪u, t⟫ • Real.exp (s * ⟪v, t⟫)) =
      fun t : E => Real.exp ⟪u + s • v, t⟫ := by
    ext t
    rw [smul_eq_mul, ← Real.exp_add]
    congr 1
    simp [inner_add_left, inner_smul_left]
  have hInt_r : Integrable (fun t : E => Real.exp ⟪u + s • v, t⟫) μ :=
    integrable_exp_inner (μ := μ) (hΛ (u + s • v))
  rw [hEq]
  exact hInt_r

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_toReal_cumulantFunction_line
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) (u v : E) :
    HasDerivAt (fun s : ℝ => (cumulantFunction μ (u + s • v)).toReal)
      (∫ t : E, ⟪v, t⟫ ∂(μ.tilted (fun t : E => ⟪u, t⟫))) 0 := by
  let ν : Measure E := μ.tilted (fun t : E => ⟪u, t⟫)
  let Y : E → ℝ := fun t => ⟪v, t⟫
  have hInt_u : Integrable (fun t : E => Real.exp ⟪u, t⟫) μ :=
    integrable_exp_inner (μ := μ) (hΛ u)
  have hνprob : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hInt_u
  have hset : integrableExpSet Y ν = Set.univ :=
    integrableExpSet_tilted_eq_univ hΛ u v
  have hmem : (0 : ℝ) ∈ interior (integrableExpSet Y ν) := by
    rw [hset, interior_univ]
    exact Set.mem_univ _
  have hmgf := hasDerivAt_mgf (X := Y) (μ := ν) hmem
  have hfun : (fun t : E => Y t * Real.exp (0 * Y t)) = Y := by
    ext t
    simp
  rw [hfun] at hmgf
  have hmgf_zero : mgf Y ν 0 = 1 := by simp [mgf]
  have hlogder : HasDerivAt (fun s : ℝ => Real.log (mgf Y ν s)) (∫ t : E, Y t ∂ν) 0 := by
    have hne : mgf Y ν 0 ≠ 0 := by rw [hmgf_zero]; norm_num
    have h := hmgf.log hne
    simpa [hmgf_zero] using h
  have hmgf_eq : ∀ s : ℝ, mgf Y ν s =
      Real.exp (cumulantFunction μ (u + s • v)).toReal /
        Real.exp (cumulantFunction μ u).toReal := by
    intro s
    rw [mgf]
    have hint := integral_exp_tilted (μ := μ) (f := fun t : E => ⟪u, t⟫)
      (g := fun t : E => s * ⟪v, t⟫)
    have hnum' : ∫ t : E, Real.exp (((fun t : E => ⟪u, t⟫) + (fun t : E => s * ⟪v, t⟫)) t) ∂μ =
        ∫ t : E, Real.exp ⟪u + s • v, t⟫ ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp [inner_add_left, inner_smul_left]
    have hden : ∫ t : E, Real.exp ⟪u, t⟫ ∂μ =
        Real.exp (cumulantFunction μ u).toReal :=
      (exp_toReal_cumulantFunction (μ := μ) (hΛ u)).symm
    have hnumexp : ∫ t : E, Real.exp ⟪u + s • v, t⟫ ∂μ =
        Real.exp (cumulantFunction μ (u + s • v)).toReal :=
      (exp_toReal_cumulantFunction (μ := μ) (hΛ (u + s • v))).symm
    dsimp [ν, Y]
    rw [hint, hnum', hnumexp, hden]
  have hlog_eq : ∀ s : ℝ, Real.log (mgf Y ν s) =
      (cumulantFunction μ (u + s • v)).toReal - (cumulantFunction μ u).toReal := by
    intro s
    rw [hmgf_eq s, Real.log_div (Real.exp_ne_zero _) (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp]
  have hdiff : HasDerivAt (fun s : ℝ =>
      (cumulantFunction μ (u + s • v)).toReal - (cumulantFunction μ u).toReal)
      (∫ t : E, Y t ∂ν) 0 := by
    refine hlogder.congr_of_eventuallyEq ?_
    filter_upwards with s
    exact (hlog_eq s).symm
  have hmain : HasDerivAt (fun s : ℝ => (cumulantFunction μ (u + s • v)).toReal)
      (∫ t : E, Y t ∂ν) 0 := by
    simpa using hdiff.add_const ((cumulantFunction μ u).toReal)
  simpa [ν, Y] using hmain

end TiltedDerivative

/-! ### Lower semicontinuity and coercivity -/

section Coercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
private lemma lowerSemicontinuous_cumulantFunction :
    LowerSemicontinuous (fun u : E => cumulantFunction μ u) := by
  let F : E → ℝ≥0∞ := fun u => ∫⁻ x : E, ENNReal.ofReal (Real.exp ⟪u, x⟫) ∂μ
  have hF : LowerSemicontinuous F := by
    rw [lowerSemicontinuous_iff_le_liminf]
    intro u
    let g : E → E → ℝ≥0∞ := fun v x => ENNReal.ofReal (Real.exp ⟪v, x⟫)
    have hmeas : ∀ v : E, AEMeasurable (g v) μ := by
      intro v
      exact (ENNReal.continuous_ofReal.measurable.comp (measurable_exp_inner v)).aemeasurable
    have hfatou := lintegral_liminf_le' (μ := μ) (f := g) (u := 𝓝 u) hmeas
    have hlim : (fun x : E => liminf (fun v : E => g v x) (𝓝 u)) = fun x : E => g u x := by
      ext x
      have hinner : Continuous (fun v : E => ⟪v, x⟫) := by fun_prop
      have hcont : Continuous (fun v : E => ENNReal.ofReal (Real.exp ⟪v, x⟫)) :=
        ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hinner)
      exact hcont.continuousAt.tendsto.liminf_eq
    simpa [F, g, hlim] using hfatou
  have hlog : LowerSemicontinuous (fun y : ℝ≥0∞ => ENNReal.log y) :=
    ENNReal.continuous_log.lowerSemicontinuous
  have hcomp : LowerSemicontinuous (fun u : E => ENNReal.log (F u)) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    have hset : (fun u : E => ENNReal.log (F u)) ⁻¹' Set.Ioi y =
        F ⁻¹' Set.Ioi (EReal.exp y) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Ioi]
      have hiff : ENNReal.log (EReal.exp y) < ENNReal.log (F u) ↔ EReal.exp y < F u :=
        ENNReal.logOrderIso.lt_iff_lt
      simpa only [EReal.log_exp] using hiff
    rw [hset]
    exact hF.isOpen_preimage (EReal.exp y)
  simpa [Function.comp_def, cumulantFunction, cumulantFunctional, F] using hcomp

omit [FiniteDimensional ℝ E] in
private lemma lowerSemicontinuous_toReal_cumulantFunction
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) :
    LowerSemicontinuous (fun u : E => (cumulantFunction μ u).toReal) := by
  intro u y hy
  have hylt : ((y : ℝ) : EReal) < cumulantFunction μ u := by
    rw [← cumulantFunction_eq_coe_toReal (μ := μ) (hΛ u)]
    exact EReal.coe_lt_coe_iff.2 hy
  filter_upwards [lowerSemicontinuous_cumulantFunction (μ := μ) u (y : EReal) hylt] with v hv
  rw [← cumulantFunction_eq_coe_toReal (μ := μ) (hΛ v)] at hv
  exact EReal.coe_lt_coe_iff.1 hv

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma exists_radius_closedBall_measure_ge_half :
    ∃ R : ℝ, 0 ≤ R ∧ (2⁻¹ : ℝ≥0∞) ≤ μ (Metric.closedBall (0 : E) R) := by
  have hmono : Monotone (fun n : ℕ => Metric.closedBall (0 : E) (n : ℝ)) := by
    intro m n hmn
    exact Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hunion : (⋃ n : ℕ, Metric.closedBall (0 : E) (n : ℝ)) = Set.univ := by
    simp [Metric.iUnion_closedBall_nat]
  rw [hunion, measure_univ] at hlim
  have hhalflt : (2⁻¹ : ℝ≥0∞) < 1 := by norm_num
  have hev := hlim.eventually (Ioi_mem_nhds hhalflt)
  obtain ⟨n, hn⟩ := eventually_atTop.1 hev
  exact ⟨(n : ℝ), by positivity, le_of_lt (hn n le_rfl)⟩

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
private lemma cumulantFunction_ge_of_closedBall
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) {R : ℝ}
    (hμR : (2⁻¹ : ℝ≥0∞) ≤ μ (Metric.closedBall (0 : E) R)) (u : E) :
    (-Real.log 2 - R * ‖u‖ : ℝ) ≤ (cumulantFunction μ u).toReal := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(R * ‖u‖)))
  have hconst_le : ∀ x ∈ Metric.closedBall (0 : E) R,
      (fun _ : E => c) x ≤ ENNReal.ofReal (Real.exp ⟪u, x⟫) := by
    intro x hx
    have hxnorm : ‖x‖ ≤ R := by simpa using hx
    have hinner : -(R * ‖u‖) ≤ ⟪u, x⟫ := by
      have h1 : -(‖u‖ * ‖x‖) ≤ ⟪u, x⟫ := by
        have habs := abs_real_inner_le_norm u x
        have hneg : - (‖u‖ * ‖x‖) ≤ - |⟪u, x⟫| := neg_le_neg habs
        exact hneg.trans (neg_abs_le _)
      have h2 : -(‖u‖ * R) ≤ -(‖u‖ * ‖x‖) := by
        have hmul : ‖u‖ * ‖x‖ ≤ ‖u‖ * R := mul_le_mul_of_nonneg_left hxnorm (norm_nonneg u)
        linarith
      calc
        -(R * ‖u‖) = -(‖u‖ * R) := by ring
        _ ≤ -(‖u‖ * ‖x‖) := h2
        _ ≤ ⟪u, x⟫ := h1
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hinner)
  have h1 : ∫⁻ x in Metric.closedBall (0 : E) R, c ∂μ ≤
      ∫⁻ x in Metric.closedBall (0 : E) R, ENNReal.ofReal (Real.exp ⟪u, x⟫) ∂μ :=
    setLIntegral_mono' measurableSet_closedBall hconst_le
  have h2 : ∫⁻ x in Metric.closedBall (0 : E) R, ENNReal.ofReal (Real.exp ⟪u, x⟫) ∂μ ≤
      ∫⁻ x : E, ENNReal.ofReal (Real.exp ⟪u, x⟫) ∂μ := setLIntegral_le_lintegral _ _
  have h3 : c * (2⁻¹ : ℝ≥0∞) ≤ ∫⁻ x in Metric.closedBall (0 : E) R, c ∂μ := by
    rw [setLIntegral_const]
    exact mul_le_mul_right hμR c
  have hLin : c * (2⁻¹ : ℝ≥0∞) ≤ ∫⁻ x : E, ENNReal.ofReal (Real.exp ⟪u, x⟫) ∂μ :=
    h3.trans (h1.trans h2)
  have hlogc : ENNReal.log c = ((-(R * ‖u‖) : ℝ) : EReal) := by
    dsimp [c]
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
    simp [EReal.coe_neg, EReal.coe_mul]
  have hlog2 : ENNReal.log (2 : ℝ≥0∞) = (Real.log 2 : EReal) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
      ENNReal.log_ofReal_of_pos (by norm_num)]
  have hloghalf : ENNReal.log (2⁻¹ : ℝ≥0∞) = (-Real.log 2 : ℝ) := by
    rw [ENNReal.log_inv, hlog2]
    simp
  have hlog_eq : ENNReal.log (c * (2⁻¹ : ℝ≥0∞)) =
      ((-Real.log 2 - R * ‖u‖ : ℝ) : EReal) := by
    rw [ENNReal.log_mul_add, hlogc, hloghalf]
    norm_cast
    ring
  have hlog_le : ENNReal.log (c * (2⁻¹ : ℝ≥0∞)) ≤ cumulantFunction μ u := by
    rw [cumulantFunction, cumulantFunctional]
    exact ENNReal.log_le_log hLin
  have hlog_le' : ((-Real.log 2 - R * ‖u‖ : ℝ) : EReal) ≤ cumulantFunction μ u := by
    rwa [hlog_eq] at hlog_le
  have hto := EReal.toReal_le_toReal hlog_le' (EReal.coe_ne_bot _) (ne_of_lt (hΛ u))
  rw [EReal.toReal_coe] at hto
  exact hto

end Coercivity

/-! ### Existence of a minimizer for the regularized dual -/

section RegularizedMinimizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

private noncomputable def regularizedDual (μ : Measure E) (x : E) (σ : ℝ) (u : E) : ℝ :=
  (cumulantFunction μ u).toReal + (-⟪u, x⟫ + σ ^ 2 * ‖u‖ ^ 2 / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_regularizedDual_quadratic (x : E) (σ : ℝ) :
    Continuous (fun u : E => -⟪u, x⟫ + σ ^ 2 * ‖u‖ ^ 2 / 2) := by
  have hinner : Continuous (fun u : E => ⟪u, x⟫) := by fun_prop
  have hnorm : Continuous (fun u : E => ‖u‖) := continuous_norm
  have hquad : Continuous (fun u : E => σ ^ 2 * ‖u‖ ^ 2 / 2) :=
    (continuous_const.mul (hnorm.pow 2)).div_const 2
  exact hinner.neg.add hquad

omit [FiniteDimensional ℝ E] in
private lemma lowerSemicontinuous_regularizedDual
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) (x : E) (σ : ℝ) :
    LowerSemicontinuous (regularizedDual μ x σ) := by
  have hΛlsc := lowerSemicontinuous_toReal_cumulantFunction (μ := μ) hΛ
  have hcont := continuous_regularizedDual_quadratic (E := E) x σ
  have h := hΛlsc.add hcont.lowerSemicontinuous
  change LowerSemicontinuous (fun z : E =>
    (cumulantFunction μ z).toReal + (-⟪z, x⟫ + σ ^ 2 * ‖z‖ ^ 2 / 2))
  exact h

omit [FiniteDimensional ℝ E] in
private lemma exists_radius_regularizedDual_pos
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) (x : E) {σ : ℝ} (hσ : 0 < σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E, M < ‖u‖ → 0 < regularizedDual μ x σ u := by
  obtain ⟨R, hRnonneg, hμR⟩ := exists_radius_closedBall_measure_ge_half (μ := μ) (E := E)
  let A : ℝ := R + ‖x‖
  have hA_nonneg : 0 ≤ A := by positivity
  let S : ℝ := Real.log 2 + A ^ 2 / σ ^ 2 + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSpos : 0 < S := by positivity
  let M : ℝ := (2 / σ) * Real.sqrt S
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨M, hM_nonneg, fun u hMu => ?_⟩
  let r : ℝ := ‖u‖
  have hr_nonneg : 0 ≤ r := norm_nonneg u
  have hrpos : 0 < r := lt_of_le_of_lt hM_nonneg hMu
  have hΛ_lower : (-Real.log 2 - R * r : ℝ) ≤ (cumulantFunction μ u).toReal := by
    simpa [r] using cumulantFunction_ge_of_closedBall (μ := μ) hΛ hμR u
  have hinner_lower : -r * ‖x‖ ≤ -⟪u, x⟫ := by
    have hle : ⟪u, x⟫ ≤ ‖u‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm u x)
    simpa [r] using neg_le_neg hle
  have hAM : A * r ≤ (σ ^ 2 / 4) * r ^ 2 + A ^ 2 / σ ^ 2 := by
    have hsq := sq_nonneg ((σ / 2) * r - A / σ)
    have hσne : σ ≠ 0 := hσ.ne'
    have hcalc : ((σ / 2) * r - A / σ) ^ 2 =
        (σ ^ 2 / 4) * r ^ 2 - A * r + A ^ 2 / σ ^ 2 := by
      field_simp [hσne]
      ring
    linarith
  have hF_lower : (σ ^ 2 / 4) * r ^ 2 - Real.log 2 - A ^ 2 / σ ^ 2 ≤
      regularizedDual μ x σ u := by
    dsimp [regularizedDual]
    have hquad_eq : σ ^ 2 * ‖u‖ ^ 2 / 2 = (σ ^ 2 / 2) * r ^ 2 := by
      dsimp [r]
      ring
    rw [hquad_eq]
    have hA_mul : A * r = R * r + r * ‖x‖ := by
      dsimp [A]
      ring
    nlinarith [hΛ_lower, hinner_lower, hAM]
  have hM2 : M ^ 2 = (4 / σ ^ 2) * S := by
    dsimp [M]
    rw [mul_pow, Real.sq_sqrt hSpos.le]
    have hσne : σ ≠ 0 := hσ.ne'
    field_simp [hσne]
    ring
  have hfactor_pos : 0 < σ ^ 2 / 4 := by positivity
  have hr2_gt : M ^ 2 < r ^ 2 := by nlinarith
  have hquarter_S : S < (σ ^ 2 / 4) * r ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hr2_gt hfactor_pos
    have hMquarter : (σ ^ 2 / 4) * M ^ 2 = S := by
      rw [hM2]
      have hσne : σ ≠ 0 := hσ.ne'
      field_simp [hσne]
    rwa [hMquarter] at hmul
  have hlower_pos : 0 < (σ ^ 2 / 4) * r ^ 2 - Real.log 2 - A ^ 2 / σ ^ 2 := by
    dsimp [S] at hquarter_S
    linarith
  exact lt_of_lt_of_le hlower_pos hF_lower

private lemma exists_minimizer_regularizedDual
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) (x : E) {σ : ℝ} (hσ : 0 < σ) :
    ∃ u₀ : E, ∀ u : E, regularizedDual μ x σ u₀ ≤ regularizedDual μ x σ u := by
  obtain ⟨M, hM_nonneg, hMpos⟩ := exists_radius_regularizedDual_pos (μ := μ) hΛ x hσ
  let K : Set E := Metric.closedBall (0 : E) M
  have hKcompact : IsCompact K := isCompact_closedBall 0 M
  have hKne : K.Nonempty := ⟨0, by simp [K, hM_nonneg]⟩
  have hlsc : LowerSemicontinuousOn (regularizedDual μ x σ) K :=
    (lowerSemicontinuous_regularizedDual (μ := μ) hΛ x σ).lowerSemicontinuousOn K
  obtain ⟨u₀, hu₀K, hu₀min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hKne hKcompact hlsc
  refine ⟨u₀, fun u => ?_⟩
  by_cases huK : u ∈ K
  · exact hu₀min huK
  · have hnot : ¬ ‖u‖ ≤ M := by
      simpa [K, Metric.mem_closedBall, dist_zero_right] using huK
    have hMu : M < ‖u‖ := not_le.mp hnot
    have hu_pos := hMpos u hMu
    have hzero_mem : (0 : E) ∈ K := by simp [K, hM_nonneg]
    have hu₀_le_zero : regularizedDual μ x σ u₀ ≤ regularizedDual μ x σ 0 := hu₀min hzero_mem
    have hzero_val : regularizedDual μ x σ 0 = 0 := by
      simp [regularizedDual, cumulantFunction, cumulantFunctional]
    linarith

end RegularizedMinimizer

/-! ### First-order condition and the tilted mean -/

section FirstOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

private lemma integrable_id_tilted
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) (u : E) :
    Integrable (fun t : E => t) (μ.tilted (fun t : E => ⟪u, t⟫)) := by
  let ν : Measure E := μ.tilted (fun t : E => ⟪u, t⟫)
  have hInt_u : Integrable (fun t : E => Real.exp ⟪u, t⟫) μ :=
    integrable_exp_inner (μ := μ) (hΛ u)
  have hνprob : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hInt_u
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  have hcoord : ∀ i, Integrable (fun t : E => ⟪b i, t⟫) ν := by
    intro i
    have hset := integrableExpSet_tilted_eq_univ (μ := μ) hΛ u (b i)
    have hmem : (0 : ℝ) ∈ interior (integrableExpSet (fun t : E => ⟪b i, t⟫) ν) := by
      rw [show (fun t : E => ⟪b i, t⟫) = (fun t : E => ⟪b i, t⟫) from rfl]
      rw [show integrableExpSet (fun t : E => ⟪b i, t⟫) ν =
        integrableExpSet (fun t : E => ⟪b i, t⟫) (μ.tilted (fun t : E => ⟪u, t⟫)) from rfl]
      rw [hset, interior_univ]
      exact Set.mem_univ _
    exact integrable_of_mem_interior_integrableExpSet hmem
  have hterm : ∀ i, Integrable (fun t : E => ⟪b i, t⟫ • b i) ν :=
    fun i => (hcoord i).smul_const (b i)
  have hsum : Integrable (fun t : E => ∑ i : Fin (Module.finrank ℝ E), ⟪b i, t⟫ • b i) ν :=
    integrable_finsetSum Finset.univ fun i _ => hterm i
  have heq : (fun t : E => ∑ i : Fin (Module.finrank ℝ E), ⟪b i, t⟫ • b i) =
      fun t : E => t := by
    ext t
    exact b.sum_repr' t
  have hsum' : Integrable (fun t : E => t) ν := by
    rwa [heq] at hsum
  simpa [ν] using hsum'

omit [FiniteDimensional ℝ E] in
private lemma regularizedDual_directional_deriv_zero
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) (x : E) {σ : ℝ}
    {u₀ : E} (hmin : ∀ u : E, regularizedDual μ x σ u₀ ≤ regularizedDual μ x σ u) (v : E) :
    (∫ t : E, ⟪v, t⟫ ∂(μ.tilted (fun t : E => ⟪u₀, t⟫))) - ⟪v, x⟫ +
      σ ^ 2 * ⟪u₀, v⟫ = 0 := by
  let ν : Measure E := μ.tilted (fun t : E => ⟪u₀, t⟫)
  let D : ℝ := ∫ t : E, ⟪v, t⟫ ∂ν
  have hΛline := hasDerivAt_toReal_cumulantFunction_line (μ := μ) hΛ u₀ v
  have hline : HasDerivAt (fun s : ℝ => u₀ + s • v) v 0 := by
    have hsmul : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h := (hasDerivAt_const (x := (0 : ℝ)) (c := u₀)).add hsmul
    have hfun : (fun s : ℝ => u₀ + s • v) =
        ((fun _ : ℝ => u₀) + fun s : ℝ => s • v) := by
      ext s
      rfl
    rw [hfun]
    simpa only [zero_add] using h
  have hinner_line : HasDerivAt (fun s : ℝ => ⟪u₀ + s • v, x⟫) ⟪v, x⟫ 0 := by
    have h := hline.inner ℝ (hasDerivAt_const (x := (0 : ℝ)) (c := x))
    simpa using h
  have hinner_neg : HasDerivAt (fun s : ℝ => -⟪u₀ + s • v, x⟫) (-⟪v, x⟫) 0 :=
    hinner_line.neg
  have hnorm_line : HasDerivAt (fun s : ℝ => ‖u₀ + s • v‖ ^ 2) (2 * ⟪u₀, v⟫) 0 := by
    have h := hline.norm_sq
    simpa using h
  have hquad0 : HasDerivAt (fun s : ℝ => (σ ^ 2 / 2) * ‖u₀ + s • v‖ ^ 2)
      ((σ ^ 2 / 2) * (2 * ⟪u₀, v⟫)) 0 :=
    hnorm_line.const_mul (σ ^ 2 / 2)
  have hquad : HasDerivAt (fun s : ℝ => σ ^ 2 * ‖u₀ + s • v‖ ^ 2 / 2)
      (σ ^ 2 * ⟪u₀, v⟫) 0 := by
    have hder : (σ ^ 2 / 2) * (2 * ⟪u₀, v⟫) = σ ^ 2 * ⟪u₀, v⟫ := by ring
    rw [hder] at hquad0
    refine hquad0.congr_of_eventuallyEq ?_
    filter_upwards with s
    ring
  have htotal : HasDerivAt (fun s : ℝ => regularizedDual μ x σ (u₀ + s • v))
      (D - ⟪v, x⟫ + σ ^ 2 * ⟪u₀, v⟫) 0 := by
    have hsum := hΛline.add (hinner_neg.add hquad)
    have hsum' : HasDerivAt (fun s : ℝ =>
        (cumulantFunction μ (u₀ + s • v)).toReal +
          (-⟪u₀ + s • v, x⟫ + σ ^ 2 * ‖u₀ + s • v‖ ^ 2 / 2))
        (D + (-⟪v, x⟫ + σ ^ 2 * ⟪u₀, v⟫)) 0 := by
      have hsum0 : HasDerivAt (fun s : ℝ =>
          (cumulantFunction μ (u₀ + s • v)).toReal) D 0 := hΛline
      exact hsum0.add (hinner_neg.add hquad)
    have hfun : (fun s : ℝ => regularizedDual μ x σ (u₀ + s • v)) =
        fun s : ℝ => (cumulantFunction μ (u₀ + s • v)).toReal +
          (-⟪u₀ + s • v, x⟫ + σ ^ 2 * ‖u₀ + s • v‖ ^ 2 / 2) := by
      ext s
      rfl
    rw [hfun]
    convert hsum' using 1
    ring
  have hloc : IsLocalMin (fun s : ℝ => regularizedDual μ x σ (u₀ + s • v)) 0 :=
    Filter.Eventually.of_forall fun s => by simpa using hmin (u₀ + s • v)
  have hzero := hloc.hasDerivAt_eq_zero htotal
  simpa [D, ν] using hzero

private lemma integral_id_tilted_eq
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) (x : E) {σ : ℝ}
    {u₀ : E} (hmin : ∀ u : E, regularizedDual μ x σ u₀ ≤ regularizedDual μ x σ u) :
    ∫ t : E, t ∂(μ.tilted (fun t : E => ⟪u₀, t⟫)) = x - σ ^ 2 • u₀ := by
  let ν : Measure E := μ.tilted (fun t : E => ⟪u₀, t⟫)
  have hInt : Integrable (fun t : E => t) ν := integrable_id_tilted (μ := μ) hΛ u₀
  refine ext_inner_left (𝕜 := ℝ) fun v => ?_
  have hinner_int : (∫ t : E, ⟪v, t⟫ ∂ν) = ⟪v, ∫ t : E, t ∂ν⟫ := by
    have h := (innerSL ℝ v).integral_comp_comm hInt
    simpa [innerSL_apply_apply] using h
  have hder := regularizedDual_directional_deriv_zero (μ := μ) hΛ x hmin v
  dsimp [ν] at hinner_int hder ⊢
  rw [hinner_int] at hder
  rw [inner_sub_right, inner_smul_right]
  have hcomm : ⟪v, u₀⟫ = ⟪u₀, v⟫ := (real_inner_comm v u₀).symm
  rw [hcomm]
  linarith

end FirstOrder

/-! ### The exponential tilt density -/

section TiltDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

private noncomputable def exponentialTiltDensity (μ : Measure E) (u : E) : E → ℝ≥0 :=
  fun t => Real.toNNReal (Real.exp (⟪u, t⟫ - (cumulantFunction μ u).toReal))

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
private lemma measurable_exponentialTiltDensity (u : E) :
    Measurable (exponentialTiltDensity μ u) := by
  have hinner : Continuous (fun t : E => (⟪u, t⟫ : ℝ)) := by fun_prop
  have harg : Continuous (fun t : E => Real.exp (⟪u, t⟫ - (cumulantFunction μ u).toReal)) :=
    Real.continuous_exp.comp (hinner.sub continuous_const)
  exact continuous_real_toNNReal.measurable.comp harg.measurable

omit [FiniteDimensional ℝ E] in
private lemma tilted_eq_withDensity_exponentialTiltDensity {u : E}
    (hΛu : cumulantFunction μ u < ⊤) :
    μ.tilted (fun t : E => ⟪u, t⟫) =
      μ.withDensity fun t : E => (exponentialTiltDensity μ u t : ℝ≥0∞) := by
  rw [Measure.tilted]
  congr 1
  ext t
  have hden : ∫ x : E, Real.exp ⟪u, x⟫ ∂μ =
      Real.exp (cumulantFunction μ u).toReal := (exp_toReal_cumulantFunction (μ := μ) hΛu).symm
  rw [hden, ← Real.exp_sub]
  simp [exponentialTiltDensity, ENNReal.ofNNReal_toNNReal]

omit [FiniteDimensional ℝ E] in
omit [BorelSpace E] [IsProbabilityMeasure μ] in
private lemma real_log_exponentialTiltDensity (u t : E) :
    Real.log (exponentialTiltDensity μ u t : ℝ) =
      ⟪u, t⟫ - (cumulantFunction μ u).toReal := by
  dsimp [exponentialTiltDensity]
  rw [max_eq_left (Real.exp_pos _).le, Real.log_exp]

private lemma integrable_log_exponentialTiltDensity
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) (u : E) :
    Integrable (fun t : E => Real.log (exponentialTiltDensity μ u t : ℝ))
      (μ.tilted (fun t : E => ⟪u, t⟫)) := by
  let ν : Measure E := μ.tilted (fun t : E => ⟪u, t⟫)
  have hInt_id : Integrable (fun t : E => t) ν := integrable_id_tilted (μ := μ) hΛ u
  have hInner : Integrable (fun t : E => ⟪u, t⟫) ν := by
    have h := (innerSL ℝ u).integrable_comp hInt_id
    simpa [ν, innerSL_apply_apply] using h
  have hInt : Integrable (fun t : E => ⟪u, t⟫ - (cumulantFunction μ u).toReal) ν :=
    hInner.sub (integrable_const _)
  have hEq : (fun t : E => Real.log (exponentialTiltDensity μ u t : ℝ)) =
      fun t : E => ⟪u, t⟫ - (cumulantFunction μ u).toReal := by
    ext t
    exact real_log_exponentialTiltDensity (μ := μ) u t
  have hInt' : Integrable (fun t : E => Real.log (exponentialTiltDensity μ u t : ℝ)) ν := by
    rw [hEq]
    exact hInt
  simpa [ν] using hInt'

private lemma integral_log_exponentialTiltDensity
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤) (x : E) {σ : ℝ} {u₀ : E}
    (hmin : ∀ u : E, regularizedDual μ x σ u₀ ≤ regularizedDual μ x σ u) :
    ∫ t : E, Real.log (exponentialTiltDensity μ u₀ t : ℝ)
        ∂(μ.tilted (fun t : E => ⟪u₀, t⟫)) =
      ⟪u₀, x - σ ^ 2 • u₀⟫ - (cumulantFunction μ u₀).toReal := by
  let ν : Measure E := μ.tilted (fun t : E => ⟪u₀, t⟫)
  have hνprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_tilted (integrable_exp_inner (μ := μ) (hΛ u₀))
  have hInt_id : Integrable (fun t : E => t) ν := integrable_id_tilted (μ := μ) hΛ u₀
  have hInner : Integrable (fun t : E => ⟪u₀, t⟫) ν := by
    have h := (innerSL ℝ u₀).integrable_comp hInt_id
    simpa [ν, innerSL_apply_apply] using h
  have hlog_eq : (fun t : E => Real.log (exponentialTiltDensity μ u₀ t : ℝ)) =
      fun t : E => (⟪u₀, t⟫ - (cumulantFunction μ u₀).toReal) := by
    ext t
    exact real_log_exponentialTiltDensity (μ := μ) u₀ t
  have hinner_int : (∫ t : E, ⟪u₀, t⟫ ∂ν) = ⟪u₀, ∫ t : E, t ∂ν⟫ := by
    have h := (innerSL ℝ u₀).integral_comp_comm hInt_id
    simpa [innerSL_apply_apply] using h
  have hmean := integral_id_tilted_eq (μ := μ) hΛ x hmin
  calc
    ∫ t : E, Real.log (exponentialTiltDensity μ u₀ t : ℝ)
        ∂(μ.tilted (fun t : E => ⟪u₀, t⟫))
        = ∫ t : E, (⟪u₀, t⟫ - (cumulantFunction μ u₀).toReal) ∂ν := by
          rw [show (fun t : E => Real.log (exponentialTiltDensity μ u₀ t : ℝ)) =
            fun t : E => (⟪u₀, t⟫ - (cumulantFunction μ u₀).toReal) from hlog_eq]
    _ = (∫ t : E, ⟪u₀, t⟫ ∂ν) - ∫ _ : E, (cumulantFunction μ u₀).toReal ∂ν :=
          integral_sub hInner (integrable_const _)
    _ = ⟪u₀, x - σ ^ 2 • u₀⟫ - (cumulantFunction μ u₀).toReal := by
          rw [hinner_int, hmean]
          simp

end TiltDensity

/-! ### Strong law under a tilted law and the open lower bound -/

section OpenLowerBound

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → E} {μ : Measure E}
  [IsProbabilityMeasure μ]

private lemma ae_eventually_sum_mem_open
    {ν : Measure E} [IsProbabilityMeasure ν] (hInt_id : Integrable (fun t : E => t) ν)
    {G : Set E} (hG : IsOpen G) {m₀ : E} (hm₀G : m₀ ∈ G) (hmean : ∫ t : E, t ∂ν = m₀) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => ν), ∀ᶠ n : ℕ in atTop,
      (fun i : Fin n => z i) ∈ {v : Fin n → E | (n : ℝ)⁻¹ • ∑ i : Fin n, v i ∈ G} := by
  let Pν : Measure (ℕ → E) := Measure.infinitePi (fun _ : ℕ => ν)
  let X : ℕ → (ℕ → E) → E := fun i z => z i
  have hmp : ∀ i : ℕ, MeasurePreserving (fun z : ℕ → E => z i) Pν ν :=
    fun i => measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i
  have hint : Integrable (X 0) Pν := by
    have h := (hmp 0).integrable_comp_of_integrable hInt_id
    simpa [X, Pν, Function.comp_def] using h
  have hX_indep : iIndepFun X Pν := by
    have h := iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ (s : E) => s)
      (by fun_prop)
    simpa [X, Pν] using h
  have hindep : Pairwise ((· ⟂ᵢ[Pν] ·) on X) := fun i j hij => hX_indep.indepFun hij
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) Pν Pν := fun i =>
    ⟨(hmp i).measurable.aemeasurable, (hmp 0).measurable.aemeasurable,
      (hmp i).map_eq.trans (hmp 0).map_eq.symm⟩
  have hint_eval : ∫ z, X 0 z ∂Pν = m₀ := by
    have h := integral_map (μ := Pν) (φ := fun z : ℕ → E => z 0) (hmp 0).measurable.aemeasurable
      (f := fun t : E => t) aestronglyMeasurable_id
    rw [(hmp 0).map_eq, hmean] at h
    simpa [X] using h.symm
  have hslln := strong_law_ae X hint hindep hident
  rw [hint_eval] at hslln
  filter_upwards [hslln] with z hz
  have hz' : ∀ᶠ n : ℕ in atTop, sampleMean X n z ∈ G := hz.eventually (hG.mem_nhds hm₀G)
  filter_upwards [hz'] with n hn
  have hEq : (n : ℝ)⁻¹ • ∑ i : Fin n, z i = sampleMean X n z := by
    rw [sampleMean_eq_smul_sum_fin]
  rwa [hEq]

private lemma liminf_rate_ge_of_mem_open
    (hξ : iIndepFun ξ P) (hμ : ∀ n : ℕ, HasLaw (ξ n) μ P)
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤)
    {G : Set E} (hG : IsOpen G) {x : E} (hxG : x ∈ G)
    (hfin : cumulantTransform μ x < ⊤) :
    -cumulantTransform μ x ≤
      liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((P.map (sampleMean ξ n)) G)) atTop := by
  let L : ℝ := (cumulantTransform μ x).toReal
  have hxnonneg : 0 ≤ cumulantTransform μ x := cumulantTransform_nonneg μ x
  have hxnebot : cumulantTransform μ x ≠ ⊥ := by
    intro h
    rw [h] at hxnonneg
    exact not_le_of_gt EReal.bot_lt_zero hxnonneg
  have hLcast : ((L : ℝ) : EReal) = cumulantTransform μ x :=
    EReal.coe_toReal (ne_of_lt hfin) hxnebot
  have hLnonneg : 0 ≤ L := by
    rw [← EReal.coe_nonneg, hLcast]
    exact hxnonneg
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hG x hxG
  let S : ℝ := Real.sqrt (2 * L)
  have hSnonneg : 0 ≤ S := Real.sqrt_nonneg _
  let σ : ℝ := δ / (2 * (S + 1))
  have hdenpos : 0 < 2 * (S + 1) := by positivity
  have hσpos : 0 < σ := div_pos hδpos hdenpos
  obtain ⟨u₀, hmin⟩ := exists_minimizer_regularizedDual (μ := μ) hΛ x hσpos
  let xσ : E := x - σ ^ 2 • u₀
  have hterm_le_L : (⟪u₀, x⟫ - (cumulantFunction μ u₀).toReal : ℝ) ≤ L := by
    have hterm_ereal : (((⟪u₀, x⟫ - (cumulantFunction μ u₀).toReal : ℝ)) : EReal) ≤
        cumulantTransform μ x := by
      rw [cumulantTransform, legendreFenchel]
      have hle := le_iSup (fun u : E =>
        ((⟪u, x⟫ : EReal) - cumulantFunction μ u)) u₀
      rw [← cumulantFunction_eq_coe_toReal (μ := μ) (hΛ u₀), ← EReal.coe_sub] at hle
      exact hle
    have hterm_ereal' : (((⟪u₀, x⟫ - (cumulantFunction μ u₀).toReal : ℝ)) : EReal) ≤
        ((L : ℝ) : EReal) := by rwa [hLcast]
    exact EReal.coe_le_coe_iff.1 hterm_ereal'
  have hmin_zero : regularizedDual μ x σ u₀ ≤ 0 := by
    have hle0 := hmin 0
    have hzero : regularizedDual μ x σ 0 = 0 := by
      simp [regularizedDual, cumulantFunction, cumulantFunctional]
    linarith
  have hσsq_norm_le : σ ^ 2 * ‖u₀‖ ^ 2 ≤ 2 * L := by
    have hreg : regularizedDual μ x σ u₀ =
        ((⟪u₀, x⟫ - (cumulantFunction μ u₀).toReal : ℝ) * (-1)) +
          σ ^ 2 * ‖u₀‖ ^ 2 / 2 := by
      simp [regularizedDual]
      ring
    nlinarith [hterm_le_L, hmin_zero, hreg]
  have hσu_le_S : σ * ‖u₀‖ ≤ S := by
    apply le_of_sq_le_sq _ hSnonneg
    rw [mul_pow, Real.sq_sqrt (by linarith [hLnonneg])]
    nlinarith [hσsq_norm_le]
  have hσS_lt : σ * S < δ := by
    have hSeq : σ * S = (δ * S) / (2 * (S + 1)) := by
      dsimp [σ]
      ring
    rw [hSeq, div_lt_iff₀ hdenpos]
    have hSlt : S < S + 1 := by linarith
    nlinarith [hδpos, hSnonneg]
  have hxσG : xσ ∈ G := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : xσ - x = -(σ ^ 2 • u₀) := by
      dsimp [xσ]
      abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg σ)]
    calc
      σ ^ 2 * ‖u₀‖ = σ * (σ * ‖u₀‖) := by ring
      _ ≤ σ * S := mul_le_mul_of_nonneg_left hσu_le_S hσpos.le
      _ < δ := hσS_lt
  let ν : Measure E := μ.tilted (fun t : E => ⟪u₀, t⟫)
  have hνprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_tilted (integrable_exp_inner (μ := μ) (hΛ u₀))
  have hInt_id : Integrable (fun t : E => t) ν := integrable_id_tilted (μ := μ) hΛ u₀
  have hmeanν : ∫ t : E, t ∂ν = xσ := integral_id_tilted_eq (μ := μ) hΛ x hmin
  let g : E → ℝ≥0 := exponentialTiltDensity μ u₀
  have hg : Measurable g := measurable_exponentialTiltDensity (μ := μ) u₀
  have hνeq : ν = μ.withDensity fun t : E => (g t : ℝ≥0∞) :=
    tilted_eq_withDensity_exponentialTiltDensity (μ := μ) (hΛ u₀)
  have hlog : Integrable (fun t : E => Real.log (g t : ℝ)) ν :=
    integrable_log_exponentialTiltDensity (μ := μ) hΛ u₀
  let A : ∀ n : ℕ, Set (Fin n → E) := fun n =>
    {v : Fin n → E | (n : ℝ)⁻¹ • ∑ i : Fin n, v i ∈ G}
  have hA : ∀ n : ℕ, MeasurableSet (A n) := by
    intro n
    have hScont : Continuous (fun v : Fin n → E => (n : ℝ)⁻¹ • ∑ i : Fin n, v i) := by fun_prop
    exact hG.measurableSet.preimage hScont.measurable
  have hAν : ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => ν), ∀ᶠ n : ℕ in atTop,
      (fun i : Fin n => z i) ∈ A n := by
    have h := ae_eventually_sum_mem_open (ν := ν) hInt_id hG hxσG hmeanν
    simpa [A] using h
  have hprod := neg_integral_log_le_liminf_log_measure
    (μ := μ) (ν := ν) (g := g) (hξ := hξ) (hμ := hμ) hg hνeq hlog hA hAν
  have hmeasure_eq : ∀ n : ℕ, P {ω | (fun i : Fin n => ξ i ω) ∈ A n} =
      (P.map (sampleMean ξ n)) G := by
    intro n
    have hseteq : {ω | (fun i : Fin n => ξ i ω) ∈ A n} =
        {ω | sampleMean ξ n ω ∈ G} := by
      ext ω
      change (n : ℝ)⁻¹ • ∑ i : Fin n, ξ i.val ω ∈ G ↔ sampleMean ξ n ω ∈ G
      rw [sampleMean_eq_smul_sum_fin]
    rw [hseteq, ← measure_map_sampleMean_apply hμ n hG.measurableSet]
  simp_rw [hmeasure_eq] at hprod
  have hlog_integral_eq := integral_log_exponentialTiltDensity (μ := μ) hΛ x hmin
  have hintegral_le_L : ∫ t : E, Real.log (g t : ℝ) ∂ν ≤ L := by
    have hlog_eq_g : (fun t : E => Real.log (g t : ℝ)) =
        fun t : E => Real.log (exponentialTiltDensity μ u₀ t : ℝ) := rfl
    rw [hlog_eq_g, hlog_integral_eq]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hsquare_nonneg : 0 ≤ σ ^ 2 * ‖u₀‖ ^ 2 := by positivity
    nlinarith [hterm_le_L, hsquare_nonneg]
  have hneg_le : ((-L : ℝ) : EReal) ≤
      ((-∫ t : E, Real.log (g t : ℝ) ∂ν : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 (neg_le_neg hintegral_le_L)
  calc
    -cumulantTransform μ x = ((-L : ℝ) : EReal) := by
      rw [EReal.coe_neg, hLcast]
    _ ≤ ((-∫ t : E, Real.log (g t : ℝ) ∂ν : ℝ) : EReal) := hneg_le
    _ ≤ liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((P.map (sampleMean ξ n)) G)) atTop := hprod

private lemma le_liminf_map_sampleMean_of_isOpen
    (hξ : iIndepFun ξ P) (hμ : ∀ n : ℕ, HasLaw (ξ n) μ P)
    (hΛ : ∀ u : E, cumulantFunction μ u < ⊤)
    {G : Set E} (hG : IsOpen G) :
    -(((⨅ x ∈ G, (cumulantTransform μ x).toENNReal : ℝ≥0∞) : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((P.map (sampleMean ξ n)) G)) atTop := by
  let J : ℝ≥0∞ := ⨅ x ∈ G, (cumulantTransform μ x).toENNReal
  have hJ_nonneg : (0 : EReal) ≤ (J : EReal) := EReal.coe_ennreal_nonneg J
  refine (EReal.ge_of_forall_gt_iff_ge (x := liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log ((P.map (sampleMean ξ n)) G)) atTop) (y := -((J : ℝ≥0∞) : EReal))).1 ?_
  intro z hz
  have hnegJ_le_zero : -(J : EReal) ≤ (0 : EReal) := EReal.neg_le_zero.mpr hJ_nonneg
  have hzneg_ereal : (z : EReal) < 0 := hz.trans_le hnegJ_le_zero
  have hzneg : z < 0 := EReal.coe_lt_coe_iff.mp hzneg_ereal
  have hzpos : 0 < -z := neg_pos.mpr hzneg
  have hJ_lt : ((J : ℝ≥0∞) : EReal) < ((-z : ℝ) : EReal) := by
    have hz' : -(-(z : EReal)) < -(J : EReal) := by simpa using hz
    have h := EReal.neg_lt_comm.mp hz'
    simpa [J] using h
  let t : ℝ≥0∞ := ENNReal.ofReal (-z)
  have ht_ne_top : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcastt : (t : EReal) = ((-z : ℝ) : EReal) := by
    dsimp [t]
    simp [max_eq_left hzpos.le]
  have hJ_lt_t : J < t := by
    have h := hJ_lt
    rw [← hcastt] at h
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.1 h
  have hinf_lt : (⨅ x ∈ G, (cumulantTransform μ x).toENNReal) < t := hJ_lt_t
  obtain ⟨x, hxlt⟩ := iInf_lt_iff.1 hinf_lt
  have hxG : x ∈ G := by
    by_contra hx
    have htop : (⨅ (_ : x ∈ G), (cumulantTransform μ x).toENNReal) = ⊤ := by
      simp [hx]
    rw [htop] at hxlt
    exact not_lt_of_ge le_top hxlt
  have hIx_lt : (cumulantTransform μ x).toENNReal < t := by
    simpa [hxG] using hxlt
  have hfin : cumulantTransform μ x < ⊤ := by
    by_contra hnot
    have htop : cumulantTransform μ x = ⊤ := le_antisymm le_top (not_lt.mp hnot)
    have : (cumulantTransform μ x).toENNReal = ⊤ := by rw [htop, EReal.toENNReal_top]
    rw [this] at hIx_lt
    exact not_lt_of_ge le_top hIx_lt
  have hpoint := liminf_rate_ge_of_mem_open (μ := μ) hξ hμ hΛ hG hxG hfin
  have hz_le_neg : z ≤ -cumulantTransform μ x := by
    have hIcast : ((cumulantTransform μ x).toENNReal : EReal) = cumulantTransform μ x :=
      EReal.coe_toENNReal (cumulantTransform_nonneg μ x)
    have hltE : ((cumulantTransform μ x).toENNReal : EReal) < (t : EReal) :=
      EReal.coe_ennreal_lt_coe_ennreal_iff.2 hIx_lt
    rw [hIcast, hcastt] at hltE
    have hlt' : -(-cumulantTransform μ x) < -(z : EReal) := by
      simpa [EReal.coe_neg] using hltE
    have hzlt : (z : EReal) < -cumulantTransform μ x := by
      simpa using (EReal.neg_lt_comm.mp hlt')
    exact le_of_lt hzlt
  exact hz_le_neg.trans hpoint

end OpenLowerBound

/-! ### Theorem: Varadhan's theorem for sample means in a Euclidean space -/

/-- [kallenberg2021], Theorem 24.5 (Varadhan): the sample means of independent identically
distributed random vectors in a finite-dimensional real inner product space satisfy a large
deviation principle with speed `1 / n` and good rate `Λ*`, when every exponential moment is finite.
-/
theorem hasLargeDeviationPrinciple_sampleMean {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → E} (hξ : iIndepFun ξ P)
    (hident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    (hΛ : ∀ u, cumulantFunction (P.map (ξ 0)) u < ⊤) :
    HasLargeDeviationPrinciple (fun n ↦ P.map (sampleMean ξ n)) (fun n ↦ (n : ℝ)⁻¹) atTop
        (fun x ↦ (cumulantTransform (P.map (ξ 0)) x).toENNReal) ∧
      IsGoodRateFunction fun x ↦ (cumulantTransform (P.map (ξ 0)) x).toENNReal := by
  let μ : Measure E := P.map (ξ 0)
  have hPprob : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hμprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hident 0).aemeasurable_fst).2 hPprob
  have hμ : ∀ n : ℕ, HasLaw (ξ n) μ P := fun n =>
    ⟨(hident n).aemeasurable_fst, (hident n).map_eq⟩
  let I : E → ℝ≥0∞ := fun x => (cumulantTransform μ x).toENNReal
  have hweak : HasWeakLargeDeviationPrinciple (fun n : ℕ => P.map (sampleMean ξ n))
      (fun n : ℕ => (n : ℝ)⁻¹) atTop I := by
    refine ⟨tendsto_inv_natCast_nhdsGT_zero, ?_, ?_⟩
    · intro G hG
      exact le_liminf_map_sampleMean_of_isOpen (μ := μ) hξ hμ hΛ hG
    · intro K hK
      exact limsup_map_sampleMean_le_of_isCompact (μ := μ) hξ hμ hΛ hK
  have htight : IsExponentiallyTight (fun n : ℕ => P.map (sampleMean ξ n))
      (fun n : ℕ => (n : ℝ)⁻¹) atTop :=
    isExponentiallyTight_sampleMean (μ := μ) hξ hμ hΛ
  have hlsc : LowerSemicontinuous I :=
    lowerSemicontinuous_cumulantTransform_toENNReal (μ := μ) hΛ
  have hboth := isGoodRateFunction_and_hasLargeDeviationPrinciple_of_weak_of_isExponentiallyTight
    (μ := fun n : ℕ => P.map (sampleMean ξ n)) (ε := fun n : ℕ => (n : ℝ)⁻¹) (l := atTop)
    (I := I) hlsc hweak htight
  exact ⟨hboth.2, hboth.1⟩

end Kallenberg.Internal.LargeDeviations
