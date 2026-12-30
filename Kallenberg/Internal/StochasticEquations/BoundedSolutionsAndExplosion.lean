/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
public import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Internal.Brownian.FutureIncrements
public import Kallenberg.Internal.FunctionalConvergence.Independence
public import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals

/-! # Existence of the image S_X for bounded coefficients; an exploding solution

Used for the statements of `Kallenberg.StochasticEquations.StochasticEquations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

open ContinuousMap

namespace Kallenberg.Internal.StochasticEquations

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- The integral `t ↦ ∫_{(0, t]} f` of a bounded measurable real function is continuous for
`lebesgueNNReal`. -/
private lemma continuous_setIntegral_Ioc_of_bounded_measurable {f : ℝ≥0 → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ s, |f s| ≤ C) :
    Continuous fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ ↦ f r.toNNReal) volume a b :=
    fun a b => (intervalIntegrable_const (c := C)).mono_fun'
      (hf.comp measurable_real_toNNReal).aestronglyMeasurable
      (ae_of_all _ fun r ↦ hC r.toNNReal)
  have hcont : Continuous fun r : ℝ ↦ ∫ x in (0 : ℝ)..r, f x.toNNReal ∂volume :=
    intervalIntegral.continuous_primitive hint 0
  have hcomp : Continuous fun t : ℝ≥0 ↦ ∫ x in (0 : ℝ)..(t : ℝ), f x.toNNReal ∂volume :=
    hcont.comp continuous_subtype_val
  convert hcomp using 1
  funext t
  exact (Kallenberg.Internal.BrownianCalculus.setIntegral_Ioc_lebesgueNNReal_eq (g := f) (a := 0) (b := t)
    (show (0 : ℝ≥0) ≤ t from bot_le))

section SDEImage

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {d r : ℕ}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
  {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
  {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

omit [IsProbabilityMeasure P] in
/-- Bounded coefficients have finite combined Lebesgue integral on every finite time interval. -/
private lemma lintegral_coefficients_lt_top {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hbdd : IsBoundedCoefficients σ b) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t,
        (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal < ∞ := by
  obtain ⟨K, hK⟩ := hbdd
  let K' : ℝ := max K 0
  let M : ℝ≥0∞ := ENNReal.ofReal K'
  let C : ℝ≥0∞ := ((d * r : ℕ) : ℝ≥0∞) * M ^ 2 + (d : ℝ≥0∞) * M
  have hC : C < ∞ := by
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  have hbound : ∀ (s : ℝ≥0) (ω : Ω),
      (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) ≤ C := by
    intro s ω
    have h1 : ∀ i j, ‖σ s (X ω) i j‖ₑ ^ 2 ≤ M ^ 2 := by
      intro i j
      have hle : |σ s (X ω) i j| ≤ K' := ((hK s (X ω)).1 i j).trans (le_max_left K 0)
      calc ‖σ s (X ω) i j‖ₑ ^ 2 = (ENNReal.ofReal |σ s (X ω) i j|) ^ 2 := by
            rw [Real.enorm_eq_ofReal_abs]
        _ ≤ M ^ 2 := by
            gcongr
            exact ENNReal.ofReal_le_ofReal hle
    have h2 : ∀ i, ‖b s (X ω) i‖ₑ ≤ M := by
      intro i
      have hle : |b s (X ω) i| ≤ K' := ((hK s (X ω)).2 i).trans (le_max_left K 0)
      calc ‖b s (X ω) i‖ₑ = ENNReal.ofReal |b s (X ω) i| := Real.enorm_eq_ofReal_abs _
        _ ≤ M := ENNReal.ofReal_le_ofReal hle
    calc (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ)
        = (∑ i : Fin d, ∑ j : Fin r, ‖σ s (X ω) i j‖ₑ ^ 2) +
            ∑ i : Fin d, ‖b s (X ω) i‖ₑ := rfl
      _ ≤ (∑ i : Fin d, ∑ j : Fin r, M ^ 2) + ∑ i : Fin d, M := by
          refine add_le_add ?_ ?_
          · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
          · exact Finset.sum_le_sum fun i _ => h2 i
      _ = ((d * r : ℕ) : ℝ≥0∞) * M ^ 2 + (d : ℝ≥0∞) * M := by
          simp [Finset.sum_const, Finset.card_univ, Nat.cast_mul, mul_assoc]
      _ = C := rfl
  filter_upwards with ω
  intro t
  calc ∫⁻ s in Set.Ioc 0 t,
        (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal
      ≤ ∫⁻ s in Set.Ioc 0 t, C ∂lebesgueNNReal :=
        setLIntegral_mono measurable_const (fun s _ => hbound s ω)
    _ = C * lebesgueNNReal (Set.Ioc 0 t) := setLIntegral_const _ _
    _ ≤ C * lebesgueNNReal (Set.Iic t) := by
        gcongr
        exact Set.Ioc_subset_Iic_self
    _ = C * (t : ℝ≥0∞) := by rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
    _ < ∞ := ENNReal.mul_lt_top hC ENNReal.coe_lt_top

/-- For bounded progressive coefficients and a continuous adapted process `X`, the image `S_X` may
be chosen adapted. -/
theorem exists_isSDEImage_adapted [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t) (hσ : IsProgressiveFunctional σ)
    (hb : IsProgressiveFunctional b) (hbdd : IsBoundedCoefficients σ b)
    {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
    ∃ S : Ω → C(ℝ≥0, Fin d → ℝ), IsSDEImage σ b 𝓕 P B X S ∧ Adapted 𝓕 fun t ω ↦ S ω t := by
  obtain ⟨K, hK⟩ := hbdd
  let K' : ℝ := max K 0
  have hInt := lintegral_coefficients_lt_top (m := m) (P := P) (σ := σ) (b := b) (X := X) ⟨K, hK⟩
  have hσprog : IsStronglyProgressive 𝓕 fun t ω ↦ σ t (X ω) :=
    isStronglyProgressive_comp_of_isProgressiveFunctional hσ hX
  have hbprog : IsStronglyProgressive 𝓕 fun t ω ↦ b t (X ω) :=
    isStronglyProgressive_comp_of_isProgressiveFunctional hb hX
  have hcoord : ∀ j : Fin r, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ B ω t j) := by
    intro j
    simpa using (Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hB).1 j
  have hJexists : ∀ (i : Fin d) (j : Fin r),
      ∃ I : ℝ≥0 → Ω → ℝ,
        IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ σ t (X ω) i j) I ∧
          ∀ ω, Continuous fun t ↦ I t ω := by
    intro i j
    have hentry : Continuous fun M : Matrix (Fin d) (Fin r) ℝ ↦ M i j :=
      (continuous_apply j).comp (continuous_apply i)
    have hVprog : IsStronglyProgressive 𝓕 (fun t ω ↦ σ t (X ω) i j) := fun t =>
      hentry.comp_stronglyMeasurable (hσprog t)
    have hMbound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ C : ℝ, ∀ s ≤ t, |σ s (X ω) i j| ≤ C := by
      filter_upwards with ω t
      refine ⟨K', fun s _ ↦ ?_⟩
      exact ((hK s (X ω)).1 i j).trans (le_max_left K 0)
    have hMI : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ σ t (X ω) i j) :=
      Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 (hcoord j) hVprog hMbound
    obtain ⟨I, hI, hcont⟩ := exists_isStochasticIntegral h𝓕 (hcoord j) hMI
    refine ⟨I, hI, fun ω => (hcont ω).1⟩
  choose J hJstoch hJcont using hJexists
  have hdrift_cont : ∀ (ω : Ω) (i : Fin d),
      Continuous fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal := by
    intro ω i
    have hbmeas : Measurable (Function.uncurry b) :=
      (ContinuousMap.IsProgressiveFunctional.stronglyMeasurable_uncurry hb).measurable
    have hbω : Measurable fun s : ℝ≥0 ↦ b s (X ω) :=
      hbmeas.comp (measurable_id.prodMk measurable_const)
    have hbi : Measurable fun s : ℝ≥0 ↦ b s (X ω) i :=
      (continuous_apply i).measurable.comp hbω
    have hC : ∀ s : ℝ≥0, |b s (X ω) i| ≤ K' := fun s =>
      ((hK s (X ω)).2 i).trans (le_max_left K 0)
    exact continuous_setIntegral_Ioc_of_bounded_measurable hbi hC
  let path : Ω → ℝ≥0 → Fin d → ℝ := fun ω t i ↦
    X ω 0 i + ∑ j : Fin r, J i j t ω +
      ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal
  have hpath_cont : ∀ ω : Ω, Continuous (path ω) := by
    intro ω
    refine continuous_pi fun i => ?_
    change Continuous fun t : ℝ≥0 => X ω 0 i + ∑ j : Fin r, J i j t ω +
      ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal
    have hJsum : Continuous fun t : ℝ≥0 ↦ ∑ j : Fin r, J i j t ω :=
      continuous_finsetSum Finset.univ fun j _ ↦ hJcont i j ω
    have hconst : Continuous fun _ : ℝ≥0 => X ω 0 i := continuous_const
    have h := hconst.add (hJsum.add (hdrift_cont ω i))
    convert h using 1
    funext t
    simp [Pi.add_apply, add_assoc]
  let S : Ω → C(ℝ≥0, Fin d → ℝ) := fun ω => ⟨path ω, hpath_cont ω⟩
  have hS : IsSDEImage σ b 𝓕 P B X S := by
    rw [isSDEImage_iff hσ hb h𝓕 hB hX]
    refine ⟨hInt, J, hJstoch, ?_⟩
    filter_upwards with ω
    intro t i
    rfl
  have hSadapt : Adapted 𝓕 fun t ω ↦ S ω t := by
    intro t
    refine (@measurable_pi_iff Ω (Fin d) (fun _ : Fin d ↦ ℝ) (𝓕 t) _
      (fun ω ↦ S ω t)).mpr fun i => ?_
    have hX0 : Measurable[𝓕 t] fun ω : Ω ↦ X ω 0 i :=
      ((continuous_apply i).measurable.comp (hX 0)).mono
        (𝓕.mono (show (0 : ℝ≥0) ≤ t from bot_le)) le_rfl
    have hJsum : Measurable[𝓕 t] fun ω : Ω ↦ ∑ j : Fin r, J i j t ω :=
      Finset.measurable_fun_sum _ fun j _ =>
        ((hJstoch i j).isContinuousLocalMartingale.toIsLocalMartingale.stronglyAdapted t).measurable
    have hbi_prog : IsStronglyProgressive 𝓕 fun s ω => b s (X ω) i := fun s =>
      (continuous_apply i).comp_stronglyMeasurable (hbprog s)
    have hdrift : Measurable[𝓕 t] fun ω : Ω ↦
        ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal :=
      (stronglyMeasurable_integral_Ioc_of_isStronglyProgressive hbi_prog t).measurable
    have h := hX0.add (hJsum.add hdrift)
    convert h using 1
    funext ω
    simp [S, path, add_assoc]
  exact ⟨S, hS, hSadapt⟩

/-- Check of `IsSDEImage`: for bounded progressive coefficients and a continuous adapted process
`X`, the right-hand side `S_X` of the equation exists, and it is almost surely unique. -/
theorem exists_isSDEImage_and_unique [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t) (hσ : IsProgressiveFunctional σ)
    (hb : IsProgressiveFunctional b) (hbdd : IsBoundedCoefficients σ b)
    {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
    (∃ S, IsSDEImage σ b 𝓕 P B X S) ∧
      ∀ S S', IsSDEImage σ b 𝓕 P B X S → IsSDEImage σ b 𝓕 P B X S' → ∀ᵐ ω ∂P, S ω = S' ω := by
  constructor
  · obtain ⟨S, hS, -⟩ := exists_isSDEImage_adapted h𝓕 hB hσ hb hbdd hX
    exact ⟨S, hS⟩
  · intro S S' hS hS'
    obtain ⟨-, J, hJstoch, hJeq⟩ := (isSDEImage_iff hσ hb h𝓕 hB hX).mp hS
    obtain ⟨-, J', hJ'stoch, hJ'eq⟩ := (isSDEImage_iff hσ hb h𝓕 hB hX).mp hS'
    have hind : ∀ i j, Indistinguishable P (J i j) (J' i j) := fun i j =>
      isStochasticIntegral_unique h𝓕 (hJstoch i j) (hJ'stoch i j)
    have hJall : ∀ᵐ ω ∂P, ∀ (i : Fin d) (j : Fin r) (t : ℝ≥0), J i j t ω = J' i j t ω :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => hind i j
    filter_upwards [hJeq, hJ'eq, hJall] with ω hEq hEq' hJω
    apply ContinuousMap.ext
    intro t
    funext i
    rw [hEq t i, hEq' t i]
    simp only [add_right_inj, add_left_inj]
    exact Finset.sum_congr rfl fun j _ => hJω i j t

end SDEImage

section ZeroIntegrandAndExplosion

/-- The finite-variation integral of the zero integrand is zero. -/
private lemma finiteVariationIntegral_zero_integrand {Ω : Type*} (C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    finiteVariationIntegral (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) C t ω = 0 := by
  simp [finiteVariationIntegral, pathIntegral]

/-- The zero process is a version of the stochastic integral of the zero integrand. -/
private lemma isStochasticIntegral_zero_integrand {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsStochasticIntegral 𝓕 P M (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) := by
  have hzero : IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ (0 : ℝ)) :=
    (Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ))
      measurable_const).1
  have hMI : IsMartingaleIntegrand 𝓕 P M (fun _ _ ↦ (0 : ℝ)) :=
    Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 hM
      (isStronglyProgressive_const 𝓕 (0 : ℝ))
      (ae_of_all _ fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
  refine ⟨hM, hMI, hzero, ?_, ?_⟩
  · filter_upwards with ω
    rfl
  · intro N C hN hC
    have h0N : IsCovariation 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) N
        (fun _ _ ↦ (0 : ℝ)) :=
      (Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ))
        measurable_const).2.2 N hN
    have hind : Indistinguishable P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ))
        (finiteVariationIntegral (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) C) := by
      refine .of_forall fun ω t ↦ ?_
      exact (finiteVariationIntegral_zero_integrand C t ω).symm
    exact Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 h0N
      (Indistinguishable.refl P _) (Indistinguishable.refl P N) hind

/-- The real integral of `(1 - x)⁻²` on `[0, t]` for `t < 1`. -/
private lemma integral_inv_one_sub_sq {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ∫ x in (0 : ℝ)..t, ((1 - x)⁻¹) ^ 2 = (1 - t)⁻¹ - 1 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun y : ℝ ↦ (1 - y)⁻¹) (((1 - x)⁻¹) ^ 2) x := by
    intro x hx
    have hxlt : x < 1 := by
      rw [Set.uIcc_of_le h0] at hx
      exact lt_of_le_of_lt hx.2 h1
    have hne : 1 - x ≠ 0 := by linarith
    have h : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    convert h.inv hne using 1
    field_simp [hne]
  have hint : IntervalIntegrable (fun y : ℝ ↦ ((1 - y)⁻¹) ^ 2) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h0]
    refine ContinuousOn.pow ?_ 2
    refine ContinuousOn.inv₀ ?_ ?_
    · exact continuousOn_const.sub continuousOn_id
    · intro x hx
      have hxlt : x < 1 := lt_of_le_of_lt hx.2 h1
      linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- Along the exploding path `t ↦ (1 - t)⁻¹`, the value of `functionalAlong` for the diffusion
coefficient is zero at every time. -/
private lemma functionalAlong_scalarDiffusion_zero {Ω : Type*} (t : ℝ≥0) (ω : Ω) (i j : Fin 1) :
    functionalAlong (scalarDiffusion fun _ ↦ 0)
      (fun t (_ : Ω) (_ : Fin 1) ↦ (1 - (t : ℝ))⁻¹) t ω i j = 0 := by
  simp [functionalAlong, scalarDiffusion, stateFunctional]

/-- Along the exploding path `t ↦ (1 - t)⁻¹`, for `s < 1` the value of `functionalAlong` for the
drift `x ↦ x ^ 2` is `(1 - s)⁻²`. -/
private lemma functionalAlong_scalarDrift_inv_one_sub {Ω : Type*} (s : ℝ≥0) (hs : s < 1) (ω : Ω)
    (i : Fin 1) :
    functionalAlong (scalarDrift fun x ↦ x ^ 2)
      (fun t (_ : Ω) (_ : Fin 1) ↦ (1 - (t : ℝ))⁻¹) s ω i = ((1 - (s : ℝ))⁻¹) ^ 2 := by
  have hne : ∀ u : ℝ≥0, 1 - ((min u s : ℝ≥0) : ℝ) ≠ 0 := by
    intro u
    have hle : (min u s : ℝ≥0) ≤ s := min_le_right _ _
    have hlt : ((min u s : ℝ≥0) : ℝ) < 1 := (NNReal.coe_le_coe.mpr hle).trans_lt hs
    linarith
  have hbase : Continuous fun u : ℝ≥0 ↦ 1 - ((min u s : ℝ≥0) : ℝ) :=
    continuous_const.sub (continuous_subtype_val.comp (continuous_id.min continuous_const))
  have hcont : Continuous fun u : ℝ≥0 ↦
      (fun _ : Fin 1 ↦ (1 - ((min u s : ℝ≥0) : ℝ))⁻¹ : Fin 1 → ℝ) := by
    refine continuous_pi fun i => ?_
    exact hbase.inv₀ hne
  unfold functionalAlong scalarDrift stateFunctional
  rw [ContinuousMap.ofPath, dite_eq_left hcont]
  simp [ContinuousMap.coe_mk, min_self]

section ExplodingSolution

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- Check of `IsSDESolutionBefore` and `IsExplosionTime`: the equation `dX = X² dt`, with no
Brownian term, has from `1` the solution `X_t = 1 / (1 - t)`, which explodes at the time `1`. -/
theorem isSDESolutionBefore_inv_one_sub [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hW : IsFiltrationBrownianVec 𝓕 P W) :
    IsSDESolutionBefore (scalarDiffusion fun _ ↦ 0) (scalarDrift fun x ↦ x ^ 2) 𝓕 P W
        (fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0))
        (fun t _ _ ↦ (1 - (t : ℝ))⁻¹) ∧
      IsExplosionTime P (fun _ : Ω ↦ ((1 : ℝ≥0) : WithTop ℝ≥0))
        fun t _ (_ : Fin 1) ↦ (1 - (t : ℝ))⁻¹ := by
  let X : ℝ≥0 → Ω → Fin 1 → ℝ := fun t _ _ ↦ (1 - (t : ℝ))⁻¹
  let ζ : Ω → WithTop ℝ≥0 := fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)
  let seq : ℕ → Ω → WithTop ℝ≥0 :=
    fun n _ ↦ ((((n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) : ℝ≥0) : WithTop ℝ≥0)
  have hseq : IsAnnouncedBy 𝓕 P ζ seq := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      exact isStoppingTime_const 𝓕 ((n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0))
    · filter_upwards with ω
      intro m n hmn
      apply WithTop.coe_le_coe.mpr
      rw [← NNReal.coe_le_coe]
      push_cast
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ hm hn]
      have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      nlinarith
    · filter_upwards with ω
      have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)) atTop
          (𝓝 (1 : ℝ≥0)) := by
        simpa using tendsto_natCast_div_add_atTop (𝕜 := ℝ≥0) (1 : ℝ≥0)
      exact (WithTop.continuous_coe.tendsto (1 : ℝ≥0)).comp hnat
    · filter_upwards with ω _
      intro n
      have hlt : (n : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast Nat.lt_succ_self n
      simpa [seq, ζ] using WithTop.coe_lt_coe.mpr hlt
  have hpos : ∀ᵐ ω ∂P, 0 < ζ ω := by
    filter_upwards with ω
    change (0 : WithTop ℝ≥0) < ((1 : ℝ≥0) : WithTop ℝ≥0)
    exact WithTop.coe_lt_coe.mpr zero_lt_one
  have hadapted : Adapted 𝓕 X := by
    intro t
    exact measurable_const
  have hcontinuousOn : ∀ᵐ ω ∂P,
      ContinuousOn (fun t ↦ X t ω) {t | (t : WithTop ℝ≥0) < ζ ω} := by
    filter_upwards with ω
    have hset : {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} = {t : ℝ≥0 | t < 1} := by
      ext t
      change ((t : WithTop ℝ≥0) < ((1 : ℝ≥0) : WithTop ℝ≥0)) ↔ t < (1 : ℝ≥0)
      exact WithTop.coe_lt_coe
    rw [hset]
    refine continuousOn_pi.mpr fun i => ?_
    have hbase : ContinuousOn (fun t : ℝ≥0 ↦ 1 - (t : ℝ)) {t : ℝ≥0 | t < 1} :=
      continuousOn_const.sub continuous_subtype_val.continuousOn
    refine ContinuousOn.inv₀ hbase ?_
    intro t ht
    have ht1 : (t : ℝ) < 1 := by exact_mod_cast ht
    linarith
  have hσprog : IsProgressiveFunctional (scalarDiffusion fun _ ↦ 0) := by
    have hfun : (fun x : Fin 1 → ℝ ↦ Matrix.of fun _ _ ↦ (fun _ : ℝ ↦ (0 : ℝ)) (x 0)) =
        fun _ : Fin 1 → ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
      funext x
      ext i j
      simp
    unfold scalarDiffusion
    rw [hfun]
    exact isProgressiveFunctional_stateFunctional stronglyMeasurable_const
  have hbprog : IsProgressiveFunctional (scalarDrift fun x ↦ x ^ 2) := by
    refine isProgressiveFunctional_stateFunctional ?_
    have hcont : Continuous fun x : Fin 1 → ℝ ↦ (fun _ : Fin 1 ↦ (x 0) ^ 2) :=
      continuous_pi fun i => (continuous_apply 0).pow 2
    exact hcont.stronglyMeasurable
  have hInt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω →
      ∫⁻ s in Set.Ioc 0 t,
        (∑ i, ∑ j, ‖functionalAlong (scalarDiffusion fun _ ↦ 0) X s ω i j‖ₑ ^ 2 +
          ∑ i, ‖functionalAlong (scalarDrift fun x ↦ x ^ 2) X s ω i‖ₑ)
        ∂lebesgueNNReal < ∞ := by
    filter_upwards with ω
    intro t ht
    have ht1_nn : t < 1 := by
      apply WithTop.coe_lt_coe.mp
      simpa [ζ] using ht
    have ht1 : (t : ℝ) < 1 := by exact_mod_cast ht1_nn
    let M : ℝ≥0∞ := ENNReal.ofReal (((1 - (t : ℝ))⁻¹) ^ 2)
    have hM : M < ∞ := ENNReal.ofReal_lt_top
    have hF_le : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t,
        (∑ i, ∑ j, ‖functionalAlong (scalarDiffusion fun _ ↦ 0) X s ω i j‖ₑ ^ 2 +
          ∑ i, ‖functionalAlong (scalarDrift fun x ↦ x ^ 2) X s ω i‖ₑ) ≤ M := by
      intro s hs
      have hs1_nn : s < 1 := lt_of_le_of_lt hs.2 ht1_nn
      have hs1 : (s : ℝ) < 1 := by exact_mod_cast hs1_nn
      have hsig : ∀ i j : Fin 1,
          ‖functionalAlong (scalarDiffusion fun _ ↦ 0) X s ω i j‖ₑ ^ 2 = 0 := by
        intro i j
        have hz : functionalAlong (scalarDiffusion fun _ ↦ 0) X s ω i j = 0 := by
          simpa [X] using functionalAlong_scalarDiffusion_zero (Ω := Ω) s ω i j
        simp [hz]
      have hbval : ∀ i : Fin 1,
          functionalAlong (scalarDrift fun x ↦ x ^ 2) X s ω i = ((1 - (s : ℝ))⁻¹) ^ 2 := by
        intro i
        simpa [X] using functionalAlong_scalarDrift_inv_one_sub (Ω := Ω) s hs1_nn ω i
      have hsum_sig : (∑ i : Fin 1, ∑ j : Fin 1,
          ‖functionalAlong (scalarDiffusion fun _ ↦ 0) X s ω i j‖ₑ ^ 2) = 0 := by
        simp [hsig]
      have hsum_b : (∑ i : Fin 1,
          ‖functionalAlong (scalarDrift fun x ↦ x ^ 2) X s ω i‖ₑ) ≤ M := by
        have hsingle : (∑ i : Fin 1,
            ‖functionalAlong (scalarDrift fun x ↦ x ^ 2) X s ω i‖ₑ) =
            ‖functionalAlong (scalarDrift fun x ↦ x ^ 2) X s ω 0‖ₑ := by simp
        rw [hsingle, hbval 0]
        have hsq_nonneg : 0 ≤ ((1 - (s : ℝ))⁻¹) ^ 2 := sq_nonneg _
        rw [Real.enorm_eq_ofReal hsq_nonneg]
        have hs_le_t : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs.2
        have hden_s : 0 < 1 - (s : ℝ) := by linarith
        have hden_t : 0 < 1 - (t : ℝ) := by linarith
        have hinv_le : (1 - (s : ℝ))⁻¹ ≤ (1 - (t : ℝ))⁻¹ :=
          (inv_le_inv₀ hden_s hden_t).mpr (by linarith)
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.mpr hden_s.le) hinv_le 2)
      rw [hsum_sig, zero_add]
      exact hsum_b
    calc ∫⁻ s in Set.Ioc 0 t,
          (∑ i, ∑ j, ‖functionalAlong (scalarDiffusion fun _ ↦ 0) X s ω i j‖ₑ ^ 2 +
            ∑ i, ‖functionalAlong (scalarDrift fun x ↦ x ^ 2) X s ω i‖ₑ) ∂lebesgueNNReal
        ≤ ∫⁻ s in Set.Ioc 0 t, M ∂lebesgueNNReal :=
          setLIntegral_mono measurable_const hF_le
      _ = M * lebesgueNNReal (Set.Ioc 0 t) := setLIntegral_const _ _
      _ ≤ M * lebesgueNNReal (Set.Iic t) := by
          gcongr
          exact Set.Ioc_subset_Iic_self
      _ = M * (t : ℝ≥0∞) := by rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
      _ < ∞ := ENNReal.mul_lt_top hM ENNReal.coe_lt_top
  let J : Fin 1 → Fin 1 → ℝ≥0 → Ω → ℝ := fun _ _ _ _ ↦ 0
  have hJsem : ∀ i j : Fin 1,
      IsSemimartingaleIntegralBefore 𝓕 P ζ (fun t ω ↦ W t ω j)
        (fun t ω ↦ functionalAlong (scalarDiffusion fun _ ↦ 0) X t ω i j) (J i j) := by
    intro i j
    refine ⟨seq, hseq, fun n => ?_⟩
    have hWj : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ W t ω j) := by
      simpa using
        (Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hW).1 j
    have hMclm : IsContinuousLocalMartingale 𝓕 P
        (stoppedProcess (fun t ω ↦ W t ω j) (seq n)) :=
      Kallenberg.Internal.StochasticCalculus.isContinuousLocalMartingale_stoppedProcess h𝓕 hWj
        (hseq.isStoppingTime n)
    have hVzero : (fun t ω ↦ functionalAlong (scalarDiffusion fun _ ↦ 0) X t ω i j) =
        fun _ _ ↦ (0 : ℝ) := by
      funext t ω
      simpa [X] using functionalAlong_scalarDiffusion_zero (Ω := Ω) t ω i j
    have hMI : IsMartingaleIntegrand 𝓕 P
        (stoppedProcess (fun t ω ↦ W t ω j) (seq n)) (fun _ _ ↦ (0 : ℝ)) :=
      Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 hMclm
        (isStronglyProgressive_const 𝓕 (0 : ℝ))
        (ae_of_all _ fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
    have hSI : IsStochasticIntegral 𝓕 P
        (stoppedProcess (fun t ω ↦ W t ω j) (seq n)) (fun _ _ ↦ (0 : ℝ))
        (fun _ _ ↦ (0 : ℝ)) :=
      isStochasticIntegral_zero_integrand h𝓕 hMclm
    have hSM : IsSemimartingaleIntegral 𝓕 P
        (stoppedProcess (fun t ω ↦ W t ω j) (seq n)) (fun _ _ ↦ (0 : ℝ))
        (fun _ _ ↦ (0 : ℝ)) :=
      ((Kallenberg.isSemimartingaleIntegral_special_cases h𝓕
        (V := fun _ _ ↦ (0 : ℝ)) (Y := fun _ _ ↦ (0 : ℝ))).1 _ hMclm hMI).mpr hSI
    simpa [hVzero, J] using hSM
  have hJeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → ∀ i : Fin 1,
      X t ω i = X 0 ω i + ∑ j, J i j t ω +
        ∫ s in Set.Ioc 0 t,
          functionalAlong (scalarDrift fun x ↦ x ^ 2) X s ω i ∂lebesgueNNReal := by
    filter_upwards with ω
    intro t ht i
    have ht1_nn : t < 1 := by
      apply WithTop.coe_lt_coe.mp
      simpa [ζ] using ht
    have ht1 : (t : ℝ) < 1 := by exact_mod_cast ht1_nn
    have hint_eq : ∫ s in Set.Ioc 0 t,
        functionalAlong (scalarDrift fun x ↦ x ^ 2) X s ω i ∂lebesgueNNReal =
        (1 - (t : ℝ))⁻¹ - 1 := by
      have hcongr : Set.EqOn
          (fun s : ℝ≥0 ↦ functionalAlong (scalarDrift fun x ↦ x ^ 2) X s ω i)
          (fun s : ℝ≥0 ↦ ((1 - (s : ℝ))⁻¹) ^ 2) (Set.Ioc 0 t) := by
        intro s hs
        have hs1_nn : s < 1 := lt_of_le_of_lt hs.2 ht1_nn
        have hs1 : (s : ℝ) < 1 := by exact_mod_cast hs1_nn
        simpa [X] using functionalAlong_scalarDrift_inv_one_sub (Ω := Ω) s hs1_nn ω i
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
      rw [Kallenberg.Internal.BrownianCalculus.integral_Ioc_lebesgueNNReal_eq
        (F := fun x : ℝ ↦ ((1 - x)⁻¹) ^ 2) (a := 0) (b := t) (bot_le)]
      exact integral_inv_one_sub_sq (NNReal.coe_nonneg t) ht1
    rw [hint_eq]
    have hJzero : (∑ j : Fin 1, J i j t ω) = 0 := by simp [J]
    rw [hJzero]
    simp [X]
  have hsol : IsSDESolutionBefore (scalarDiffusion fun _ ↦ 0) (scalarDrift fun x ↦ x ^ 2)
      𝓕 P W ζ X :=
    { isRightContinuous := inferInstance
      isCompleteFor := h𝓕
      isFiltrationBrownianVec := hW
      isPredictableTime := ⟨seq, hseq⟩
      pos := hpos
      adapted := hadapted
      continuousOn := hcontinuousOn
      isSDEImageBefore :=
        { isProgressiveFunctional_sigma := hσprog
          isProgressiveFunctional_b := hbprog
          lintegral_lt_top := hInt
          exists_integral := ⟨J, hJsem, hJeq⟩ } }
  have hexpl : IsExplosionTime P ζ X := by
    filter_upwards with ω
    intro _ K
    let t : ℝ≥0 := Real.toNNReal (1 - 1 / (|K| + 1))
    have hden_pos : 0 < |K| + 1 := by positivity
    have ht_nonneg : 0 ≤ 1 - 1 / (|K| + 1) := by
      have hle : 1 / (|K| + 1) ≤ 1 := by
        rw [div_le_one hden_pos]
        linarith [abs_nonneg K]
      linarith
    have ht_coe : (t : ℝ) = 1 - 1 / (|K| + 1) := Real.coe_toNNReal _ ht_nonneg
    have ht_lt_one : (t : ℝ) < 1 := by
      rw [ht_coe]
      have hpos' : 0 < 1 / (|K| + 1) := one_div_pos.mpr hden_pos
      linarith
    refine ⟨t, ?_, ?_⟩
    · change (t : WithTop ℝ≥0) < ((1 : ℝ≥0) : WithTop ℝ≥0)
      exact WithTop.coe_lt_coe.mpr (by exact_mod_cast ht_lt_one)
    · have hd : 1 - (1 - 1 / (|K| + 1)) = 1 / (|K| + 1) := by ring
      have hval : (1 - (t : ℝ))⁻¹ = |K| + 1 := by
        rw [ht_coe, hd, one_div, inv_inv]
      have hnorm : ‖X t ω‖ = |K| + 1 := by
        change ‖(fun _ : Fin 1 ↦ (1 - (t : ℝ))⁻¹ : Fin 1 → ℝ)‖ = |K| + 1
        rw [show ‖(fun _ : Fin 1 ↦ (1 - (t : ℝ))⁻¹ : Fin 1 → ℝ)‖ =
          ‖(1 - (t : ℝ))⁻¹‖ by simp]
        rw [hval, Real.norm_eq_abs, abs_of_pos hden_pos]
      rw [hnorm]
      linarith [le_abs_self K]
  exact ⟨hsol, hexpl⟩

end ExplodingSolution

end ZeroIntegrandAndExplosion

section BasicTriple

/-- A measure-preserving map is measure-preserving for the completed measure on the domain. -/
private lemma measurePreserving_completion_of_measurePreserving {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {ν : Measure E} {f : Ω → E} (hf : MeasurePreserving f P ν) :
    MeasurePreserving (α := NullMeasurableSpace Ω P) f P.completion ν := by
  have h1 : Measurable (α := NullMeasurableSpace Ω P) f :=
    fun A hA => (hf.measurable hA).nullMeasurableSet
  refine ⟨h1, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply h1 hA]
  exact hf.measure_preimage hA.nullMeasurableSet

/-- For every initial law `μ`, there is a basic triple `(𝓕, B, ξ)` in `Type` whose initial variable
has law `μ`. -/
theorem exists_isBasicTriple {d r : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (ξ : Ω → Fin d → ℝ),
      IsProbabilityMeasure P ∧ IsBasicTriple 𝓕 P B ξ ∧ P.map ξ = μ := by
  obtain ⟨E, mE, ν, W, hν, hWm, _, hWc, hW⟩ :=
    Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous r
  let Ω₀ := (Fin d → ℝ) × E
  let P₀ : Measure Ω₀ := μ.prod ν
  let 𝓦 : Filtration ℝ≥0 mE := Filtration.induced W hWm
  let 𝓕₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) :=
    (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin d → ℝ))).comap Prod.fst measurable_fst ⊔
      𝓦.comap Prod.snd measurable_snd
  let Wbar : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin r) := fun t ω ↦ W t ω.2
  have hfst : MeasurePreserving (Prod.fst : Ω₀ → Fin d → ℝ) P₀ μ := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Ω₀ → E) P₀ ν := measurePreserving_snd
  have hind : Indep ((inferInstance : MeasurableSpace (Fin d → ℝ)).comap
      (Prod.fst : Ω₀ → Fin d → ℝ)) (mE.comap (Prod.snd : Ω₀ → E)) P₀ :=
    (IndepFun_iff_Indep _ _ _).1 (indepFun_prod (X := id) (Y := id) measurable_id measurable_id)
  have hWbarBrown : IsBrownianVec Wbar P₀ :=
    Kallenberg.Internal.BrownianCalculus.isBrownianVec_comp_measurePreserving hsnd hWm hW
  have hWbarIndep : HasIndepFutureIncrements Wbar 𝓕₀ P₀ := by
    have hWi := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced hWm hW
    refine ⟨fun t => ?_, fun s => ?_⟩
    · have h1 : Measurable[(𝓦 t).comap (Prod.snd : Ω₀ → E)] fun ω : Ω₀ ↦ W t ω.2 :=
        (hWi.adapted t).comp (comap_measurable _)
      exact h1.mono le_sup_right le_rfl
    · have hF : MeasurableSpace.comap (fun e (t : ℝ≥0) ↦ W (s + t) e - W s e) inferInstance ≤ mE :=
        (Measurable.of_eval fun t ↦ (hWm _).sub (hWm _)).comap_le
      have h2 := Kallenberg.Internal.FunctionalConvergence.indep_comap_of_measurePreserving hsnd hF
        (𝓦.le s) (hWi.indep s)
      rw [MeasurableSpace.comap_comp] at h2
      have hF' : MeasurableSpace.comap
          (fun (ω : Ω₀) (t : ℝ≥0) ↦ W (s + t) ω.2 - W s ω.2) inferInstance ≤
          mE.comap (Prod.snd : Ω₀ → E) :=
        MeasurableSpace.comap_comp.symm.le.trans (MeasurableSpace.comap_mono hF)
      have hXle : ((⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin d → ℝ))).comap
          Prod.fst measurable_fst) s ≤ (inferInstance : MeasurableSpace Ω₀) :=
        Filtration.le _ s
      have hWle : (𝓦.comap Prod.snd measurable_snd) s ≤ (inferInstance : MeasurableSpace Ω₀) :=
        Filtration.le _ s
      have hHle : MeasurableSpace.comap
          (fun (ω : Ω₀) (t : ℝ≥0) ↦ W (s + t) ω.2 - W s ω.2) inferInstance ≤
          (inferInstance : MeasurableSpace Ω₀) :=
        hF'.trans measurable_snd.comap_le
      refine (Kallenberg.Internal.FunctionalConvergence.indep_sup_left_of_indep_sup hXle hWle hHle ?_
        h2.symm).symm
      exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind (sup_le
        (MeasurableSpace.comap_mono (Filtration.le 𝓦 s)) hF'))
        (MeasurableSpace.comap_mono
          (Filtration.le (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin d → ℝ))) s))
  have hF₀ : IsFiltrationBrownianVec 𝓕₀ P₀ Wbar := ⟨hWbarBrown, hWbarIndep⟩
  let P : Measure (NullMeasurableSpace Ω₀ P₀) := P₀.completion
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω₀ P₀)) :=
    𝓕₀.augmentation P₀
  let ξ : NullMeasurableSpace Ω₀ P₀ → Fin d → ℝ :=
    fun ω ↦ Prod.fst (α := Fin d → ℝ) (β := E) ω
  let B : NullMeasurableSpace Ω₀ P₀ → C(ℝ≥0, EuclideanSpace ℝ (Fin r)) :=
    fun ω ↦ ⟨fun t ↦ W t (Prod.snd (α := Fin d → ℝ) (β := E) ω), hWc _⟩
  have hP : IsProbabilityMeasure P := ⟨measure_univ (μ := P₀)⟩
  have hmap : P.map ξ = μ := by
    have h := measurePreserving_completion_of_measurePreserving hfst
    exact h.map_eq
  have hB₂ : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t := by
    have h := Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_augmentation hF₀
    change IsFiltrationBrownianVec (𝓕₀.augmentation P₀) P₀.completion
      (fun t (ω : NullMeasurableSpace Ω₀ P₀) ↦ W t (Prod.snd (α := Fin d → ℝ) (β := E) ω))
    exact h
  obtain ⟨⟨hrc, hcomp, hle⟩, -⟩ := Kallenberg.augmentation_isLeast 𝓕₀ P₀
  have hξ₀ : Measurable[𝓕₀ 0] ξ := by
    have h : Measurable[(inferInstance : MeasurableSpace (Fin d → ℝ)).comap
        (Prod.fst : Ω₀ → Fin d → ℝ)] (Prod.fst : Ω₀ → Fin d → ℝ) :=
      comap_measurable _
    exact h.mono (by unfold 𝓕₀; exact le_sup_left) le_rfl
  have hξ : Measurable[𝓕 0] ξ := hξ₀.mono (hle 0) le_rfl
  refine ⟨NullMeasurableSpace Ω₀ P₀, inferInstance, P, 𝓕, B, ξ, hP, ?_, hmap⟩
  exact { isRightContinuous := hrc
          isCompleteFor := hcomp
          isFiltrationBrownianVec := hB₂
          measurable_initial := hξ }

end BasicTriple

end Kallenberg.Internal.StochasticEquations
