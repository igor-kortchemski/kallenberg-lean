/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.ImageMomentBounds
public import Kallenberg.Internal.StochasticEquations.GronwallInequality
public import Kallenberg.Internal.StochasticEquations.BoundedSolutionsAndExplosion
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
public import Kallenberg.Process.LawsAndPaths
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Strong solutions and the stochastic flow for Lipschitz coefficients

Used for the statements of `Kallenberg.StochasticEquations.StrongSolutions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

open ContinuousMap

namespace Kallenberg.Internal.StochasticEquations

/-! ### Completeness, paths that agree almost surely -/

private lemma ae_eq_path_of_forall_eval {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [TopologicalSpace E] [T2Space E]
    {f g : Ω → C(ℝ≥0, E)} (h : ∀ t, ∀ᵐ ω ∂P, f ω t = g ω t) : ∀ᵐ ω ∂P, f ω = g ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have _ : Countable D := hDc.to_subtype
  filter_upwards [ae_all_iff.2 fun t : D ↦ h t] with ω hω
  exact DFunLike.coe_injective (Continuous.ext_on hDd (f ω).continuous (g ω).continuous fun t ht ↦ hω ⟨t, ht⟩)

private lemma ae_eq_of_tendsto_lintegral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {f g : Ω → Fin d → ℝ} {v : ℕ → Ω → Fin d → ℝ} (hf : Measurable f) (hv : ∀ n, Measurable (v n))
    (hvg : ∀ᵐ ω ∂P, Tendsto (fun n ↦ v n ω) atTop (𝓝 (g ω))) {p : ℝ} (hp : 0 < p)
    (hl : Tendsto (fun n ↦ ∫⁻ ω, ‖f ω - v n ω‖ₑ ^ p ∂P) atTop (𝓝 0)) : ∀ᵐ ω ∂P, f ω = g ω := by
  have hmeas (n : ℕ) : Measurable fun ω ↦ ‖f ω - v n ω‖ₑ ^ p := ((hf.sub (hv n)).enorm).pow_const p
  have h1 : ∫⁻ ω, liminf (fun n ↦ ‖f ω - v n ω‖ₑ ^ p) atTop ∂P = 0 :=
    le_antisymm ((lintegral_liminf_le hmeas).trans hl.liminf_eq.le) zero_le
  have h2 := (lintegral_eq_zero_iff (Measurable.liminf hmeas)).1 h1
  filter_upwards [h2, hvg] with ω hω hvω
  have h3 : Tendsto (fun n ↦ ‖f ω - v n ω‖ₑ ^ p) atTop (𝓝 (‖f ω - g ω‖ₑ ^ p)) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp ((tendsto_const_nhds.sub hvω).enorm)
  have h4 : ‖f ω - g ω‖ₑ ^ p = 0 := h3.liminf_eq.symm.trans hω
  have h5 := (ENNReal.rpow_eq_zero_iff_of_pos hp).1 h4
  exact sub_eq_zero.1 (enorm_eq_zero.1 h5)

/-! ### Variables of `𝓕 0` come out of stochastic integrals -/

section Initial

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- A variable `ξ` of `𝓕 0`, integrable or not, comes out of the stochastic integral:
`(ξ V) · M = ξ (V · M)`. For the indicator of a set of `𝓕 0`, this is the localization of the
integral on that set. -/
theorem isStochasticIntegral_mul_initial {M V I : ℝ≥0 → Ω → ℝ} (hI : IsStochasticIntegral 𝓕 P M V I) {ξ : Ω → ℝ}
    (hξ : Measurable[𝓕 0] ξ) : IsStochasticIntegral 𝓕 P M (fun t ω ↦ ξ ω * V t ω) fun t ω ↦ ξ ω * I t ω := by
  refine ⟨hI.integrator, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t
    have h1 : StronglyMeasurable[𝓕 t] ξ := (hξ.mono (𝓕.mono zero_le) le_rfl).stronglyMeasurable
    exact (h1.comp_measurable measurable_snd).mul (hI.integrand.isStronglyProgressive t)
  · filter_upwards [hI.integrand.lt_top] with ω hω t
    have h1 : increasingIntegral (fun s ω ↦ ‖ξ ω * V s ω‖ₑ ^ 2) (covariation 𝓕 P M M) t ω =
        ‖ξ ω‖ₑ ^ 2 * increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (covariation 𝓕 P M M) t ω := by
      unfold increasingIntegral
      rw [← lintegral_const_mul' _ _ (by finiteness)]
      simp only [enorm_mul, mul_pow]
    rw [h1]
    exact ENNReal.mul_lt_top (by finiteness) (hω t)
  · exact Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.mul_initial hI.isContinuousLocalMartingale.toIsLocalMartingale hξ
  · filter_upwards [hI.isContinuousLocalMartingale.continuous] with ω hω using continuous_const.mul hω
  · filter_upwards [hI.zero] with ω hω
    simp [hω]
  · intro N C hN hC
    have h := hI.isCovariation N C hN hC
    have hEq (t : ℝ≥0) (ω : Ω) : finiteVariationIntegral (fun t ω ↦ ξ ω * V t ω) C t ω = ξ ω * finiteVariationIntegral V C t ω :=
      Kallenberg.Internal.StochasticCalculus.pathIntegral_const_mul (ξ ω) (fun s ↦ V s ω) (fun s ↦ C s ω) t
    refine ⟨?_, ?_, ?_, ?_⟩
    · filter_upwards [h.continuous] with ω hω
      simp only [hEq]
      exact continuous_const.mul hω
    · filter_upwards [h.zero] with ω hω
      rw [hEq, hω, mul_zero]
    · filter_upwards [h.hasLocallyFiniteVariation] with ω hω
      simp only [hEq]
      exact Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_const_mul hω (ξ ω)
    · have h2 := Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.mul_initial h.isLocalMartingale hξ
      convert h2 using 3 with t ω
      rw [hEq]
      ring

variable {d r : ℕ} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
  {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

open scoped Classical in
/-- Two solutions of the equation `(σ, b)` for the same Brownian motion can be glued along a set `A`
of `𝓕 0`: the process equal to `X` on `A` and to `Y` off `A` is a solution. -/
theorem isSDESolution_piecewise (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) {X Y : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hX : IsSDESolution σ b 𝓕 P B X) (hY : IsSDESolution σ b 𝓕 P B Y) {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) :
    IsSDESolution σ b 𝓕 P B fun ω ↦ if ω ∈ A then X ω else Y ω := by
  obtain ⟨hRC, hC, hB, hXa, hXi, J, hJ, hJX⟩ := (isSDESolution_iff hσ hb).1 hX
  obtain ⟨-, -, -, hYa, hYi, J', hJ', hJY⟩ := (isSDESolution_iff hσ hb).1 hY
  have h1 : Measurable[𝓕 0] (A.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hA
  have h2 : Measurable[𝓕 0] (Aᶜ.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hA.compl
  refine (isSDESolution_iff hσ hb).2 ⟨hRC, hC, hB, fun t ↦ ?_, ?_, fun i j t ω ↦
    1 * (A.indicator (fun _ ↦ (1 : ℝ)) ω * J i j t ω) + 1 * (Aᶜ.indicator (fun _ ↦ (1 : ℝ)) ω * J' i j t ω), fun i j ↦ ?_, ?_⟩
  · have h3 : Measurable[𝓕 t] fun ω ↦ if ω ∈ A then X ω t else Y ω t := Measurable.ite (𝓕.mono (zero_le (a := t)) _ hA) (hXa t) (hYa t)
    convert h3 using 2 with ω
    by_cases hω : ω ∈ A <;> simp [hω]
  · filter_upwards [hXi, hYi] with ω h3 h4
    by_cases hω : ω ∈ A
    · simpa only [hω, ite_true] using h3
    · simpa only [hω, ite_false] using h4
  · have h3 := Kallenberg.isStochasticIntegral_linear_integrand hC (isStochasticIntegral_mul_initial (hJ i j) h1)
      (isStochasticIntegral_mul_initial (hJ' i j) h2) 1 1
    convert h3 using 1
    funext t ω
    by_cases hω : ω ∈ A <;> simp [hω]
  · filter_upwards [hJX, hJY] with ω h3 h4 t i
    by_cases hω : ω ∈ A
    · simpa [hω] using h3 t i
    · simpa [hω] using h4 t i

/-- A random continuous path which is almost surely equal to a solution of the equation `(σ, b)` is
a solution. It is adapted since the filtration is complete. -/
theorem isSDESolution_congr (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) {X Y : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hX : IsSDESolution σ b 𝓕 P B X) (hXY : ∀ᵐ ω ∂P, Y ω = X ω) : IsSDESolution σ b 𝓕 P B Y := by
  obtain ⟨hRC, hC, hB, hXa, hXi, J, hJ, hJX⟩ := (isSDESolution_iff hσ hb).1 hX
  have hYa : Adapted 𝓕 fun t ω ↦ Y ω t := fun t ↦ measurable_of_ae_eq_of_isCompleteFor hC (hXa t) (hXY.mono fun ω h ↦ by simp only [h])
  refine (isSDESolution_iff hσ hb).2 ⟨hRC, hC, hB, hYa, ?_, J, fun i j ↦ ?_, ?_⟩
  · filter_upwards [hXi, hXY] with ω h1 h2
    rwa [h2]
  · have hEnt {Z : Ω → C(ℝ≥0, Fin d → ℝ)} (hZ : Adapted 𝓕 fun t ω ↦ Z ω t) : IsStronglyProgressive 𝓕 fun t ω ↦ σ t (Z ω) i j :=
      isStronglyProgressive_comp_of_isProgressiveFunctional
        (hσ.apply (f := fun M : Matrix (Fin d) (Fin r) ℝ ↦ M i j) ((continuous_apply j).comp (continuous_apply i))) hZ
    have hint : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ B ω t j) fun t ω ↦ σ t (Y ω) i j := by
      refine ⟨hEnt hYa, ?_⟩
      filter_upwards [(hJ i j).integrand.lt_top, hXY] with ω h1 h2 t
      simpa only [increasingIntegral, h2] using h1 t
    exact (Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_congr_ae hC (hJ i j).integrand hint
      (hXY.mono fun ω h ↦ ae_of_all _ fun s ↦ by rw [h])).1 (hJ i j)
  · filter_upwards [hJX, hXY] with ω h1 h2
    simpa only [h2] using h1

end Initial

/-! ### Moments of the images for bounded coefficients -/

section Moments

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

private lemma enorm_setIntegral_Ioc_le {f : ℝ≥0 → ℝ} {K : ℝ≥0} (hf : ∀ s, ‖f s‖ₑ ≤ K) {u t : ℝ≥0} (hut : u ≤ t) :
    ‖∫ s in Set.Ioc 0 u, f s ∂lebesgueNNReal‖ₑ ≤ K * t := by
  calc ‖∫ s in Set.Ioc 0 u, f s ∂lebesgueNNReal‖ₑ ≤ ∫⁻ s in Set.Ioc 0 u, ‖f s‖ₑ ∂lebesgueNNReal := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ _ in Set.Ioc 0 u, (K : ℝ≥0∞) ∂lebesgueNNReal := lintegral_mono fun s ↦ hf s
    _ = K * u := by rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ENNReal.coe_zero, tsub_zero]
    _ ≤ K * t := by gcongr

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

private lemma lintegral_runningSup_integral_lt_top [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M V N : ℝ≥0 → Ω → ℝ}
    (hTime : IsCovariation 𝓕 P M M fun t _ ↦ (t : ℝ)) (hN : IsStochasticIntegral 𝓕 P M V N) {K : ℝ≥0}
    (hV : ∀ s ω, ‖V s ω‖ₑ ≤ K) {p : ℝ} (hp : 0 < p) (t : ℝ≥0) : ∫⁻ ω, runningSup N t ω ^ p ∂P < ∞ := by
  obtain ⟨κ, -, hκ⟩ := Kallenberg.exists_lintegral_totalSup_rpow_le.{u} hp
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (t : WithTop ℝ≥0)
  let Q : ℝ≥0 → Ω → ℝ := fun u ω ↦ ∫ s in Set.Ioc 0 u, V s ω * V s ω ∂lebesgueNNReal
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 t
  have hQ : IsCovariation 𝓕 P N N Q := by
    have h := Kallenberg.isCovariation_isStochasticIntegral h𝓕 hN hN hTime
    have hEq : finiteVariationIntegral (fun u ω ↦ V u ω * V u ω) (fun u _ ↦ (u : ℝ)) = Q := by
      funext u ω
      exact Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral u ω
    rwa [hEq] at h
  have hNτ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess N τ) :=
    Kallenberg.Internal.StochasticCalculus.isContinuousLocalMartingale_stoppedProcess h𝓕 hN.isContinuousLocalMartingale hτ
  have hQτ : IsCovariation 𝓕 P (stoppedProcess N τ) (stoppedProcess N τ) (stoppedProcess Q τ) :=
    (Kallenberg.isCovariation_stoppedProcess h𝓕 hN.isContinuousLocalMartingale hN.isContinuousLocalMartingale hQ hτ).2
  have hzero : ∀ᵐ ω ∂P, stoppedProcess N τ 0 ω = 0 := by
    filter_upwards [hN.zero] with ω hω
    simpa [stoppedProcess] using hω
  have hterm (ω : Ω) : terminalValue (stoppedProcess Q τ) ω ≤ ((K * K : ℝ≥0) : ℝ≥0∞) * t := by
    refine iSup_le fun u ↦ ?_
    rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
    refine (Real.ofReal_le_enorm _).trans (enorm_setIntegral_Ioc_le (fun s ↦ ?_) (min_le_right u t))
    rw [enorm_mul, ENNReal.coe_mul]
    exact mul_le_mul' (hV s ω) (hV s ω)
  calc ∫⁻ ω, runningSup N t ω ^ p ∂P ≤ ∫⁻ ω, totalSup (stoppedProcess N τ) ω ^ p ∂P :=
        lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (totalSup_stoppedProcess_const N t ω).ge hp.le
    _ ≤ κ * ∫⁻ ω, terminalValue (stoppedProcess Q τ) ω ^ (p / 2) ∂P := (hκ Ω m P 𝓕 h𝓕 _ _ hNτ hzero hQτ).1
    _ ≤ κ * ∫⁻ _, (((K * K : ℝ≥0) : ℝ≥0∞) * t) ^ (p / 2) ∂P := by
        gcongr with ω
        exact hterm ω
    _ < ∞ := by
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.mul_lt_top (by finiteness) (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by finiteness))

variable {d r : ℕ} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
  {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- For bounded coefficients, the image `S_X` of a continuous adapted process `X` satisfies
`E (S_X - X_0)*_t^p < ∞` for `p ≥ 1`, with no condition on the moments of `X_0`. -/
theorem lintegral_runningNorm_image_sub_initial_lt_top [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t) (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients σ b) {X S : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω ↦ X ω t)
    (hS : IsSDEImage σ b 𝓕 P B X S) {p : ℝ} (hp : 1 ≤ p) (t : ℝ≥0) :
    ∫⁻ ω, (S ω - ContinuousMap.const ℝ≥0 (X ω 0)).runningNorm t ^ p ∂P < ∞ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K₀, hK₀⟩ := hbdd
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ t x, (∀ i j, ‖σ t x i j‖ₑ ≤ K) ∧ ∀ i, ‖b t x i‖ₑ ≤ K := by
    refine ⟨K₀.toNNReal, fun t x ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
    · rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hK₀ t x).1 i j)
    · rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hK₀ t x).2 i)
  obtain ⟨-, J, hJ, hJS⟩ := (isSDEImage_iff hσ hb h𝓕 hB hX).1 hS
  have hBc := Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hB
  let U : Fin d × Fin r → Ω → ℝ≥0∞ := fun k ω ↦ runningSup (J k.1 k.2) t ω
  have hUm (k : Fin d × Fin r) : AEMeasurable (U k) P := by
    refine Kallenberg.Internal.StochasticCalculus.aemeasurable_runningSup _ (fun u ↦ ?_) ?_ t
    · exact (((hJ k.1 k.2).isContinuousLocalMartingale.stronglyAdapted u).measurable.mono (𝓕.le u) le_rfl).aemeasurable
    · exact (hJ k.1 k.2).isContinuousLocalMartingale.continuous.mono fun ω hω ↦ hω.isRightContinuous
  have hUi (k : Fin d × Fin r) : ∫⁻ ω, U k ω ^ p ∂P < ∞ :=
    lintegral_runningSup_integral_lt_top h𝓕 (by simpa using hBc.2 k.2 k.2) (hJ k.1 k.2) (fun s ω ↦ (hK s (X ω)).1 k.1 k.2) hp0 t
  have hpath : ∀ᵐ ω ∂P, (S ω - ContinuousMap.const ℝ≥0 (X ω 0)).runningNorm t ≤ (∑ k, U k ω) + K * t := by
    filter_upwards [hJS] with ω hω
    refine iSup₂_le fun s hs ↦ enorm_pi_le fun i ↦ ?_
    have h1 : (S ω - ContinuousMap.const ℝ≥0 (X ω 0)) s i = ∑ j, J i j s ω + ∫ u in Set.Ioc 0 s, b u (X ω) i ∂lebesgueNNReal := by
      change S ω s i - X ω 0 i = _
      rw [hω s i]
      ring
    rw [h1]
    refine (enorm_add_le _ _).trans (add_le_add ?_ (enorm_setIntegral_Ioc_le (fun u ↦ (hK u (X ω)).2 i) hs))
    calc ‖∑ j, J i j s ω‖ₑ ≤ ∑ j, ‖J i j s ω‖ₑ := enorm_sum_le _ _
      _ ≤ ∑ j, U (i, j) ω := Finset.sum_le_sum fun j _ ↦ le_iSup₂ (f := fun u (_ : u ≤ t) ↦ ‖J i j u ω‖ₑ) s hs
      _ ≤ ∑ i, ∑ j, U (i, j) ω := Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ ∑ j, U (i, j) ω) (Finset.mem_univ i)
      _ = ∑ k, U k ω := (Fintype.sum_prod_type fun k ↦ U k ω).symm
  obtain ⟨C, hC⟩ := rpow_add_le_two_mul_add hp
  let K' : ℝ≥0 := (2 : ℝ≥0) ^ (((Finset.univ : Finset (Fin d × Fin r)).card : ℝ) * (p - 1))
  calc ∫⁻ ω, (S ω - ContinuousMap.const ℝ≥0 (X ω 0)).runningNorm t ^ p ∂P
      ≤ ∫⁻ ω, (2 * (K' * ∑ k, U k ω ^ p) + C * (K * t) ^ p) ∂P := by
        refine lintegral_mono_ae (hpath.mono fun ω hω ↦ ?_)
        refine (ENNReal.rpow_le_rpow hω hp0.le).trans ((hC _ _).trans ?_)
        gcongr
        exact finset_sum_rpow_le Finset.univ (fun k ↦ U k ω) hp
    _ = 2 * (K' * ∑ k, ∫⁻ ω, U k ω ^ p ∂P) + C * (K * t) ^ p := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness),
          lintegral_finsetSum' _ fun k _ ↦ (hUm k).pow_const p]
        simp
    _ < ∞ := by
        refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by finiteness) (ENNReal.mul_lt_top (by finiteness)
          (ENNReal.sum_lt_top.2 fun k _ ↦ hUi k)), ENNReal.mul_lt_top (by finiteness)
          (ENNReal.rpow_lt_top_of_nonneg hp0.le (by finiteness))⟩

private lemma runningNorm_sub_comm {E : Type*} [NormedAddCommGroup E] (x y : C(ℝ≥0, E)) (t : ℝ≥0) :
    (x - y).runningNorm t = (y - x).runningNorm t := by
  unfold runningNorm
  simp only [ContinuousMap.sub_apply, enorm_sub_rev]

private lemma measurable_runningNorm_sub {X Y : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Measurable X) (hY : Measurable Y) (t : ℝ≥0) :
    Measurable fun ω ↦ (X ω - Y ω).runningNorm t := by
  refine measurable_runningNorm_comp (X := fun ω ↦ X ω - Y ω) ?_ t
  exact ContinuousMap.measurable_iff_eval.2 fun s ↦ (ContinuousMap.measurable_iff_eval.1 hX s).sub (ContinuousMap.measurable_iff_eval.1 hY s)

private lemma lintegral_runningNorm_solution_sub_lt_top (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients σ b) {X Y : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : IsSDESolution σ b 𝓕 P B X) (hY : IsSDESolution σ b 𝓕 P B Y)
    {p : ℝ} (hp : 1 ≤ p) (h0 : ∫⁻ ω, ‖X ω 0 - Y ω 0‖ₑ ^ p ∂P < ∞) (t : ℝ≥0) :
    ∫⁻ ω, (X ω - Y ω).runningNorm t ^ p ∂P < ∞ := by
  have hp0 : 0 < p := by linarith
  have _ := hX.isRightContinuous
  have hXa : Adapted 𝓕 fun t ω ↦ X ω t := hX.adapted
  have hYa : Adapted 𝓕 fun t ω ↦ Y ω t := hY.adapted
  have hXm : Measurable X := measurable_of_adapted_eval hXa
  have hYm : Measurable Y := measurable_of_adapted_eval hYa
  have h1 := lintegral_runningNorm_image_sub_initial_lt_top hX.isCompleteFor hX.isFiltrationBrownianVec hσ hb hbdd hXa
    hX.isSDEImageBefore hp t
  have h2 := lintegral_runningNorm_image_sub_initial_lt_top hX.isCompleteFor hX.isFiltrationBrownianVec hσ hb hbdd hYa
    hY.isSDEImageBefore hp t
  have hcm {Z : Ω → C(ℝ≥0, Fin d → ℝ)} (hZ : Measurable Z) : Measurable fun ω ↦ ContinuousMap.const ℝ≥0 (Z ω 0) :=
    ContinuousMap.measurable_iff_eval.2 fun s ↦ ContinuousMap.measurable_iff_eval.1 hZ 0
  obtain ⟨C, hC⟩ := rpow_add_le_two_mul_add hp
  let a : Ω → ℝ≥0∞ := fun ω ↦ (X ω - ContinuousMap.const ℝ≥0 (X ω 0)).runningNorm t
  let c : Ω → ℝ≥0∞ := fun ω ↦ (Y ω - ContinuousMap.const ℝ≥0 (Y ω 0)).runningNorm t
  have ha : Measurable fun ω ↦ a ω ^ p := (measurable_runningNorm_sub hXm (hcm hXm) t).pow_const p
  have hc : Measurable fun ω ↦ c ω ^ p := (measurable_runningNorm_sub hYm (hcm hYm) t).pow_const p
  have hpt (ω : Ω) : (X ω - Y ω).runningNorm t ≤ a ω + (‖X ω 0 - Y ω 0‖ₑ + c ω) := by
    refine iSup₂_le fun s hs ↦ ?_
    have h3 : (X ω - Y ω) s = (X ω - ContinuousMap.const ℝ≥0 (X ω 0)) s + ((X ω 0 - Y ω 0) + (ContinuousMap.const ℝ≥0 (Y ω 0) - Y ω) s) := by
      simp
    rw [h3]
    refine (enorm_add_le _ _).trans (add_le_add (le_iSup₂ (f := fun u (_ : u ≤ t) ↦ ‖(X ω - ContinuousMap.const ℝ≥0 (X ω 0)) u‖ₑ) s hs)
      ((enorm_add_le _ _).trans (add_le_add le_rfl ?_)))
    simp only [c]
    rw [runningNorm_sub_comm]
    exact le_iSup₂ (f := fun u (_ : u ≤ t) ↦ ‖(ContinuousMap.const ℝ≥0 (Y ω 0) - Y ω) u‖ₑ) s hs
  calc ∫⁻ ω, (X ω - Y ω).runningNorm t ^ p ∂P
      ≤ ∫⁻ ω, (2 * a ω ^ p + C * (2 * ‖X ω 0 - Y ω 0‖ₑ ^ p + C * c ω ^ p)) ∂P := by
        refine lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow (hpt ω) hp0.le).trans ((hC _ _).trans ?_)
        gcongr
        exact hC _ _
    _ = 2 * ∫⁻ ω, a ω ^ p ∂P + C * (2 * ∫⁻ ω, ‖X ω 0 - Y ω 0‖ₑ ^ p ∂P + C * ∫⁻ ω, c ω ^ p ∂P) := by
        rw [lintegral_add_left (ha.const_mul 2), lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness),
          lintegral_add_right _ (hc.const_mul _), lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness)]
    _ < ∞ := by
        refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by finiteness) h1, ENNReal.mul_lt_top (by finiteness)
          (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by finiteness) h0, ENNReal.mul_lt_top (by finiteness) h2⟩)⟩

end Moments

/-! ### Dependence on the initial value -/

/-- Step for [kallenberg2021], formula (10) in the proof of Theorem 32.3: for bounded progressive
coefficients with the Lipschitz condition (8), and `p ≥ 2`, two solutions `X` and `Y` of the
equation `(σ, b)`, for the same Brownian motion, satisfy
`E (X - Y)*_t^p ≤ 2 E |X_0 - Y_0|^p e^{c_t t}` for all `t`. The nondecreasing function `c` depends
only on `σ`, `b` and `p`. The moments have values in `[0, ∞]`. -/
theorem lintegral_runningSup_solution_sub_le {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients σ b) (hLip : IsLipschitzCoefficients σ b) {p : ℝ} (hp : 2 ≤ p) :
    ∃ c : ℝ≥0 → ℝ≥0, Monotone c ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
        (X Y : Ω → C(ℝ≥0, Fin d → ℝ)), IsProbabilityMeasure P → IsSDESolution σ b 𝓕 P B X → IsSDESolution σ b 𝓕 P B Y → ∀ t : ℝ≥0,
          ∫⁻ ω, (X ω - Y ω).runningNorm t ^ p ∂P ≤
            2 * (∫⁻ ω, ‖X ω 0 - Y ω 0‖ₑ ^ p ∂P) * ENNReal.ofReal (Real.exp (c t * t)) := by
  obtain ⟨c, hc, h⟩ := exists_lintegral_runningNorm_sub_le.{u} hσ hb hLip hp
  refine ⟨c, hc, fun Ω m P 𝓕 B X Y hP hX hY T ↦ ?_⟩
  by_cases h0 : ∫⁻ ω, ‖X ω 0 - Y ω 0‖ₑ ^ p ∂P = ∞
  · have h1 : ENNReal.ofReal (Real.exp (c T * T)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    rw [h0, ENNReal.mul_top two_ne_zero, ENNReal.top_mul h1]
    exact le_top
  · have hmono : Monotone fun t ↦ ∫⁻ ω, (X ω - Y ω).runningNorm t ^ p ∂P := fun s t hst ↦
      lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (runningNorm_mono _ hst) (by linarith)
    have hfin := lintegral_runningNorm_solution_sub_lt_top hσ hb hbdd hX hY (by linarith) (lt_top_iff_ne_top.2 h0) T
    have h2 := lintegral_gronwall (c := (c T : ℝ≥0∞)) hmono hfin (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h0) ENNReal.coe_ne_top
      fun t ht ↦ (h Ω m P 𝓕 B X Y X Y hP hX.isRightContinuous hX.isCompleteFor hX.isFiltrationBrownianVec hX.adapted hY.adapted
        hX.isSDEImageBefore hY.isSDEImageBefore t).trans (by gcongr; exact hc ht)
    simpa using h2

/-! ### Existence of a solution: the Picard iterations -/

section Picard

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

private lemma lintegral_pow_div_factorial (n : ℕ) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((s : ℝ) ^ n / n.factorial) ∂lebesgueNNReal =
      ENNReal.ofReal ((t : ℝ) ^ (n + 1) / (n + 1).factorial) := by
  have hc : Continuous fun s : ℝ≥0 ↦ (s : ℝ) ^ n / n.factorial := by fun_prop
  have hi : IntegrableOn (fun s : ℝ≥0 ↦ (s : ℝ) ^ n / n.factorial) (Set.Ioc 0 t) lebesgueNNReal := by
    refine Measure.integrableOn_of_bounded (M := (t : ℝ) ^ n / n.factorial)
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; finiteness)
      hc.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (by positivity)]
    have : (s : ℝ) ≤ t := hs.2
    gcongr
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun s ↦ by positivity),
    Kallenberg.Internal.BrownianCalculus.integral_Ioc_lebesgueNNReal_eq (F := fun x ↦ x ^ n / n.factorial) zero_le,
    intervalIntegral.integral_div, integral_pow]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  simp

private lemma sum_rpow_two_le (n : ℕ) : ∀ a : ℕ → ℝ≥0∞,
    (∑ k ∈ Finset.range n, a k) ^ (2 : ℝ) ≤ ∑ k ∈ Finset.range n, 2 ^ (k + 1) * a k ^ (2 : ℝ) := by
  induction n with
  | zero => intro a; simp
  | succ n ih =>
    intro a
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ one_le_two).trans ?_
    have h2 : (2 : ℝ≥0∞) ^ ((2 : ℝ) - 1) = 2 := by norm_num
    rw [h2, mul_add, zero_add, pow_one]
    refine add_le_add ((mul_le_mul_right (ih fun k ↦ a (k + 1)) 2).trans_eq ?_) le_rfl
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

private lemma tsum_rpow_two_le (a : ℕ → ℝ≥0∞) : (∑' k, a k) ^ (2 : ℝ) ≤ ∑' k, 2 ^ (k + 1) * a k ^ (2 : ℝ) :=
  le_of_tendsto' ((ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.tendsto_nat_tsum a))
    fun n ↦ (sum_rpow_two_le n a).trans (ENNReal.sum_le_tsum _)

private lemma tsum_factorial_lt_top {M : ℝ≥0∞} (hM : M < ∞) (K T : ℝ≥0) :
    ∑' k : ℕ, 2 ^ (k + 1) * (M * (K : ℝ≥0∞) ^ k * ENNReal.ofReal ((T : ℝ) ^ k / k.factorial)) < ∞ := by
  have h (k : ℕ) : 2 ^ (k + 1) * (M * (K : ℝ≥0∞) ^ k * ENNReal.ofReal ((T : ℝ) ^ k / k.factorial)) =
      2 * M * ENNReal.ofReal ((2 * K * T : ℝ) ^ k / k.factorial) := by
    rw [show (2 * K * T : ℝ) ^ k / k.factorial = 2 ^ k * (K : ℝ) ^ k * ((T : ℝ) ^ k / k.factorial) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
    ring
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (Real.summable_pow_div_factorial _)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by finiteness) hM) ENNReal.ofReal_lt_top

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {d r : ℕ} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
  {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

private lemma isSDEImage_initial [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t) (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    {X S : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω ↦ X ω t) (hS : IsSDEImage σ b 𝓕 P B X S) :
    ∀ᵐ ω ∂P, S ω 0 = X ω 0 := by
  obtain ⟨-, J, hJ, hJS⟩ := (isSDEImage_iff hσ hb h𝓕 hB hX).1 hS
  filter_upwards [hJS, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (hJ i j).zero] with ω h1 h2
  funext i
  rw [h1 0 i]
  simp [h2]

/-- Step for [kallenberg2021], Theorem 32.3, the existence: for bounded progressive coefficients
with the Lipschitz condition (8), a right-continuous complete filtration `𝓕` and an `𝓕 0`-measurable
variable `ξ`, integrable or not, the equation `(σ, b)` has a solution started at `ξ`. -/
theorem exists_isSDESolution_initial [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t) (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients σ b) (hLip : IsLipschitzCoefficients σ b) {ξ : Ω → Fin d → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    ∃ X : Ω → C(ℝ≥0, Fin d → ℝ), IsSDESolution σ b 𝓕 P B X ∧ ∀ᵐ ω ∂P, X ω 0 = ξ ω := by
  classical
  let Ad := {X : Ω → C(ℝ≥0, Fin d → ℝ) // Adapted 𝓕 fun t ω ↦ X ω t}
  choose S hS hSa using fun X : Ad ↦ exists_isSDEImage_adapted h𝓕 hB hσ hb hbdd X.2
  let Z : ℕ → Ad := fun n ↦ Nat.rec ⟨fun ω ↦ ContinuousMap.const ℝ≥0 (ξ ω), fun t ↦ hξ.mono (𝓕.mono zero_le) le_rfl⟩
    (fun _ X ↦ ⟨S X, hSa X⟩) n
  let X : ℕ → Ω → C(ℝ≥0, Fin d → ℝ) := fun n ↦ (Z n).1
  have hXa (n : ℕ) : Adapted 𝓕 fun t ω ↦ X n ω t := (Z n).2
  have hXm (n : ℕ) : Measurable (X n) := measurable_of_adapted_eval (hXa n)
  have hXs (n : ℕ) : IsSDEImage σ b 𝓕 P B (X n) (X (n + 1)) := hS (Z n)
  have hinit (n : ℕ) : ∀ᵐ ω ∂P, X n ω 0 = ξ ω := by
    induction n with
    | zero => exact ae_of_all _ fun ω ↦ rfl
    | succ n ih =>
      filter_upwards [ih, isSDEImage_initial h𝓕 hB hσ hb (hXa n) (hXs n)] with ω h1 h2
      rw [h2, h1]
  obtain ⟨c, hcm, hc⟩ := exists_lintegral_runningNorm_sub_le.{u} hσ hb hLip (p := 2) le_rfl
  -- the estimate, for two processes with the same initial values
  have hest {U V U' V' : Ω → C(ℝ≥0, Fin d → ℝ)} (hU : Adapted 𝓕 fun t ω ↦ U ω t) (hV : Adapted 𝓕 fun t ω ↦ V ω t)
      (hU' : IsSDEImage σ b 𝓕 P B U U') (hV' : IsSDEImage σ b 𝓕 P B V V') (h0 : ∀ᵐ ω ∂P, U ω 0 = V ω 0) (t : ℝ≥0) :
      ∫⁻ ω, (U' ω - V' ω).runningNorm t ^ (2 : ℝ) ∂P ≤
        c t * ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, (U ω - V ω).runningNorm s ^ (2 : ℝ) ∂P ∂lebesgueNNReal := by
    refine (hc Ω m P 𝓕 B U V U' V' inferInstance inferInstance h𝓕 hB hU hV hU' hV' t).trans_eq ?_
    have h1 : ∫⁻ ω, ‖U ω 0 - V ω 0‖ₑ ^ (2 : ℝ) ∂P = 0 := by
      rw [lintegral_congr_ae (g := fun _ ↦ 0) (h0.mono fun ω h ↦ by simp [h])]
      simp
    rw [h1, mul_zero, zero_add]
  let D : ℕ → ℝ≥0 → ℝ≥0∞ := fun n t ↦ ∫⁻ ω, (X (n + 1) ω - X n ω).runningNorm t ^ (2 : ℝ) ∂P
  have hD0 (t : ℝ≥0) : D 0 t < ∞ :=
    lintegral_runningNorm_image_sub_initial_lt_top h𝓕 hB hσ hb hbdd (hXa 0) (hXs 0) one_le_two t
  have hDb (T : ℝ≥0) (n : ℕ) : ∀ t ≤ T, D n t ≤ D 0 T * (c T : ℝ≥0∞) ^ n * ENNReal.ofReal ((t : ℝ) ^ n / n.factorial) := by
    induction n with
    | zero =>
      intro t ht
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ENNReal.ofReal_one]
      exact lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (runningNorm_mono _ ht) zero_le_two
    | succ n ih =>
      intro t ht
      calc D (n + 1) t ≤ c t * ∫⁻ s in Set.Ioc 0 t, D n s ∂lebesgueNNReal :=
            hest (hXa (n + 1)) (hXa n) (hXs (n + 1)) (hXs n) (by filter_upwards [hinit (n + 1), hinit n] with ω h1 h2; rw [h1, h2]) t
        _ ≤ c T * ∫⁻ s in Set.Ioc 0 t, D 0 T * (c T : ℝ≥0∞) ^ n * ENNReal.ofReal ((s : ℝ) ^ n / n.factorial) ∂lebesgueNNReal := by
            refine mul_le_mul' (ENNReal.coe_le_coe.2 (hcm ht)) (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ih s (hs.2.trans ht))
        _ = D 0 T * (c T : ℝ≥0∞) ^ (n + 1) * ENNReal.ofReal ((t : ℝ) ^ (n + 1) / (n + 1).factorial) := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (hD0 T).ne (by finiteness)), lintegral_pow_div_factorial]
            ring
  let W : ℝ≥0 → Ω → ℝ≥0∞ := fun T ω ↦ ∑' k, (X (k + 1) ω - X k ω).runningNorm T
  have hWm (T : ℝ≥0) : Measurable (W T) := Measurable.tsum fun k ↦ measurable_runningNorm_sub (hXm (k + 1)) (hXm k) T
  have hW2 (T : ℝ≥0) : ∫⁻ ω, W T ω ^ (2 : ℝ) ∂P < ∞ := by
    calc ∫⁻ ω, W T ω ^ (2 : ℝ) ∂P ≤ ∫⁻ ω, ∑' k, 2 ^ (k + 1) * (X (k + 1) ω - X k ω).runningNorm T ^ (2 : ℝ) ∂P :=
          lintegral_mono fun ω ↦ tsum_rpow_two_le _
      _ = ∑' k, 2 ^ (k + 1) * D k T := by
          rw [lintegral_tsum fun k ↦ (((measurable_runningNorm_sub (hXm (k + 1)) (hXm k) T).pow_const _).const_mul _).aemeasurable]
          exact tsum_congr fun k ↦ lintegral_const_mul' _ _ (by finiteness)
      _ ≤ ∑' k : ℕ, 2 ^ (k + 1) * (D 0 T * (c T : ℝ≥0∞) ^ k * ENNReal.ofReal ((T : ℝ) ^ k / k.factorial)) :=
          ENNReal.tsum_le_tsum fun k ↦ mul_le_mul' le_rfl (hDb T k T le_rfl)
      _ < ∞ := tsum_factorial_lt_top (hD0 T) _ _
  have hWa (T : ℝ≥0) : ∀ᵐ ω ∂P, W T ω < ∞ := by
    filter_upwards [ae_lt_top ((hWm T).pow_const _) (hW2 T).ne] with ω hω
    exact (ENNReal.rpow_lt_top_iff_of_pos two_pos).1 hω
  let G : Set Ω := {ω | ∀ N : ℕ, W N ω < ∞}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := ae_all_iff.2 fun N : ℕ ↦ hWa N
  have hGm (t : ℝ≥0) : MeasurableSet[𝓕 t] G := by
    have h := (h𝓕.measurableSet_of_null t Gᶜ (mem_ae_iff.1 hG)).compl
    rwa [compl_compl] at h
  have hlim (ω : Ω) (hω : ω ∈ G) : ∃ l : C(ℝ≥0, Fin d → ℝ), Tendsto (fun n ↦ X n ω) atTop (𝓝 l) := by
    have hsum : Summable fun k ↦ X (k + 1) ω - X k ω := by
      refine ContinuousMap.summable_of_locally_summable_norm fun K ↦ ?_
      obtain ⟨M, hM⟩ := K.isCompact.bddAbove
      obtain ⟨N, hN⟩ := exists_nat_ge M
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (ENNReal.summable_toReal (hω N).ne)
      refine (ContinuousMap.norm_le _ ENNReal.toReal_nonneg).2 fun x ↦ ?_
      rw [← toReal_enorm]
      exact ENNReal.toReal_mono (runningNorm_lt_top _ _).ne
        (le_iSup₂ (f := fun u (_ : u ≤ (N : ℝ≥0)) ↦ ‖(X (k + 1) ω - X k ω) u‖ₑ) x.1 ((hM x.2).trans hN))
    refine ⟨X 0 ω + ∑' k, (X (k + 1) ω - X k ω), ?_⟩
    have h1 := (tendsto_const_nhds (x := X 0 ω)).add hsum.hasSum.tendsto_sum_nat
    refine h1.congr fun n ↦ ?_
    rw [Finset.sum_range_sub (fun n ↦ X n ω)]
    abel
  let L : Ω → C(ℝ≥0, Fin d → ℝ) := fun ω ↦ if h : ω ∈ G then (hlim ω h).choose else X 0 ω
  have hL {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) : Tendsto (fun n ↦ X n ω t) atTop (𝓝 (L ω t)) := by
    have h1 : Tendsto (fun n ↦ X n ω) atTop (𝓝 (L ω)) := by
      simp only [L, hω, dite_true]
      exact (hlim ω hω).choose_spec
    exact ((continuous_eval_const t).tendsto _).comp h1
  have hLa : Adapted 𝓕 fun t ω ↦ L ω t := by
    intro t
    have hm (n : ℕ) : Measurable[𝓕 t] fun ω ↦ if ω ∈ G then X n ω t else X 0 ω t :=
      Measurable.ite (hGm t) (hXa n t) (hXa 0 t)
    refine @measurable_of_tendsto_metrizable _ _ (𝓕 t) _ _ _ _ _ _ hm (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · simpa only [hω, ite_true] using hL hω t
    · simp only [hω, ite_false, L, dite_false]
      exact tendsto_const_nhds
  have hLm : Measurable L := measurable_of_adapted_eval hLa
  have hL0 : ∀ᵐ ω ∂P, L ω 0 = ξ ω := by
    filter_upwards [hG, ae_all_iff.2 hinit] with ω hω h
    refine tendsto_nhds_unique (hL hω 0) ?_
    simp only [h]
    exact tendsto_const_nhds
  have htail {ω : Ω} (hω : ω ∈ G) (n : ℕ) (T : ℝ≥0) :
      (L ω - X n ω).runningNorm T ≤ ∑' k, (X (k + n + 1) ω - X (k + n) ω).runningNorm T := by
    refine iSup₂_le fun s hs ↦ ?_
    have h1 : Tendsto (fun k ↦ ‖X (k + n) ω s - X n ω s‖ₑ) atTop (𝓝 ‖(L ω - X n ω) s‖ₑ) :=
      ((((tendsto_add_atTop_iff_nat n).2 (hL hω s))).sub tendsto_const_nhds).enorm
    refine le_of_tendsto' h1 fun k ↦ ?_
    have h2 : X (k + n) ω s - X n ω s = ∑ j ∈ Finset.range k, (X (j + n + 1) ω - X (j + n) ω) s := by
      have h3 := Finset.sum_range_sub (fun j ↦ X (j + n) ω s) k
      simp only [zero_add] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_right_comm]
      rfl
    rw [h2]
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans (ENNReal.sum_le_tsum _))
    exact le_iSup₂ (f := fun u (_ : u ≤ T) ↦ ‖(X (j + n + 1) ω - X (j + n) ω) u‖ₑ) s hs
  have hconv (T : ℝ≥0) : Tendsto (fun n ↦ ∫⁻ ω, (L ω - X n ω).runningNorm T ^ (2 : ℝ) ∂P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ∫⁻ ω, (L ω - X n ω).runningNorm T ^ (2 : ℝ) ∂P) atTop (𝓝 (∫⁻ _, 0 ∂P)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun ω ↦ W T ω ^ (2 : ℝ))
        (fun n ↦ (measurable_runningNorm_sub hLm (hXm n) T).pow_const _) (fun n ↦ ?_) (hW2 T).ne ?_
      · filter_upwards [hG] with ω hω
        refine ENNReal.rpow_le_rpow ((htail hω n T).trans ?_) zero_le_two
        exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n) fun k ↦ (X (k + 1) ω - X k ω).runningNorm T
      · filter_upwards [hG, hWa T] with ω hω hWω
        have h2 := ENNReal.tendsto_sum_nat_add (fun k ↦ (X (k + 1) ω - X k ω).runningNorm T) hWω.ne
        have h3 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le) fun n ↦ htail hω n T
        have h4 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp h3
        rwa [ENNReal.zero_rpow_of_pos two_pos] at h4
    simpa using h1
  -- the limit is its own image
  have hS' : IsSDEImage σ b 𝓕 P B L (S ⟨L, hLa⟩) := hS ⟨L, hLa⟩
  have hS'a := hSa ⟨L, hLa⟩
  have hfix : ∀ᵐ ω ∂P, S ⟨L, hLa⟩ ω = L ω := by
    refine ae_eq_path_of_forall_eval fun t ↦ ?_
    refine ae_eq_of_tendsto_lintegral (v := fun n ω ↦ X (n + 1) ω t) (p := 2) ((hS'a t).mono (𝓕.le t) le_rfl)
      (fun n ↦ (hXa (n + 1) t).mono (𝓕.le t) le_rfl) ?_ two_pos ?_
    · filter_upwards [hG] with ω hω using (tendsto_add_atTop_iff_nat 1).2 (hL hω t)
    · have h1 : Tendsto (fun n ↦ (c t : ℝ≥0∞) * ((∫⁻ ω, (L ω - X n ω).runningNorm t ^ (2 : ℝ) ∂P) * t)) atTop (𝓝 0) := by
        have h2 := ENNReal.Tendsto.const_mul (a := (c t : ℝ≥0∞)) (ENNReal.Tendsto.mul_const (b := (t : ℝ≥0∞)) (hconv t)
          (Or.inr ENNReal.coe_ne_top)) (Or.inr ENNReal.coe_ne_top)
        simpa using h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun n ↦ ?_
      calc ∫⁻ ω, ‖S ⟨L, hLa⟩ ω t - X (n + 1) ω t‖ₑ ^ (2 : ℝ) ∂P
          ≤ ∫⁻ ω, (S ⟨L, hLa⟩ ω - X (n + 1) ω).runningNorm t ^ (2 : ℝ) ∂P := lintegral_mono fun ω ↦
            ENNReal.rpow_le_rpow (le_iSup₂ (f := fun u (_ : u ≤ t) ↦ ‖(S ⟨L, hLa⟩ ω - X (n + 1) ω) u‖ₑ) t le_rfl) zero_le_two
        _ ≤ c t * ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, (L ω - X n ω).runningNorm s ^ (2 : ℝ) ∂P ∂lebesgueNNReal :=
            hest hLa (hXa n) hS' (hXs n) (by filter_upwards [hL0, hinit n] with ω h1 h2; rw [h1, h2]) t
        _ ≤ c t * ∫⁻ _ in Set.Ioc 0 t, (∫⁻ ω, (L ω - X n ω).runningNorm t ^ (2 : ℝ) ∂P) ∂lebesgueNNReal := by
            refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ lintegral_mono fun ω ↦ ?_)
            exact ENNReal.rpow_le_rpow (runningNorm_mono _ hs.2) zero_le_two
        _ = c t * ((∫⁻ ω, (L ω - X n ω).runningNorm t ^ (2 : ℝ) ∂P) * t) := by
            rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ENNReal.coe_zero, tsub_zero]
  obtain ⟨hI, J, hJ, hJL⟩ := (isSDEImage_iff hσ hb h𝓕 hB hLa).1 hS'
  refine ⟨L, (isSDESolution_iff hσ hb).2 ⟨inferInstance, h𝓕, hB, hLa, hI, J, hJ, ?_⟩, hL0⟩
  filter_upwards [hJL, hfix] with ω h1 h2
  rwa [h2] at h1

end Picard

/-! ### The stochastic flow -/

section Flow

/-- Localized form of [kallenberg2021], formula (10) in the proof of Theorem 32.3: on a set `A` of
`𝓕 0`, two solutions `X` and `Y` of the equation `(σ, b)` satisfy
`E [(X - Y)*_t^p ; A] ≤ 2 E [|X_0 - Y_0|^p ; A] e^{c_t t}`. -/
theorem setLIntegral_runningNorm_solution_sub_le {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients σ b) (hLip : IsLipschitzCoefficients σ b) {p : ℝ} (hp : 2 ≤ p) :
    ∃ c : ℝ≥0 → ℝ≥0, Monotone c ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
        (X Y : Ω → C(ℝ≥0, Fin d → ℝ)), IsProbabilityMeasure P → IsSDESolution σ b 𝓕 P B X → IsSDESolution σ b 𝓕 P B Y →
          ∀ A : Set Ω, MeasurableSet[𝓕 0] A → ∀ t : ℝ≥0, ∫⁻ ω in A, (X ω - Y ω).runningNorm t ^ p ∂P ≤
            2 * (∫⁻ ω in A, ‖X ω 0 - Y ω 0‖ₑ ^ p ∂P) * ENNReal.ofReal (Real.exp (c t * t)) := by
  classical
  obtain ⟨c, hc, h⟩ := lintegral_runningSup_solution_sub_le.{u} hσ hb hbdd hLip hp
  refine ⟨c, hc, fun Ω m P 𝓕 B X Y hP hX hY A hA t ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hAm : MeasurableSet A := 𝓕.le 0 _ hA
  have h1 := h Ω m P 𝓕 B _ Y hP (isSDESolution_piecewise hσ hb hX hY hA) hY t
  rw [← lintegral_indicator hAm, ← lintegral_indicator hAm]
  convert h1 using 1
  · refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ A
    · simp [hω]
    · simp [hω, runningNorm, hp0]
  · congr 2
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ A
    · simp [hω]
    · simp [hω, hp0]

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {d r : ℕ} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
  {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- Continuous fields on the time intervals `[0, N]` which agree on a dense set of the points `x`
with given paths come from one jointly continuous map. -/
private lemma exists_glued_flow {E : Type*} [TopologicalSpace E] [T2Space E]
    {y : (N : ℕ) → E → C(Set.Icc (0 : ℝ≥0) N, E)} (hy : ∀ N, Continuous (y N)) {D : Set E} (hD : Dense D) {x : E → C(ℝ≥0, E)}
    (hyx : ∀ (N : ℕ), ∀ z ∈ D, ∀ t : Set.Icc (0 : ℝ≥0) N, y N z t = x z t) :
    ∃ φ : C(ℝ≥0 × E, E), ∀ (N : ℕ) (z : E) (t : Set.Icc (0 : ℝ≥0) N), φ (t, z) = y N z t := by
  have hcons (N M : ℕ) (z : E) (t : ℝ≥0) (h1 : t ∈ Set.Icc (0 : ℝ≥0) N) (h2 : t ∈ Set.Icc (0 : ℝ≥0) M) :
      y N z ⟨t, h1⟩ = y M z ⟨t, h2⟩ := by
    have h3 : (fun z ↦ y N z ⟨t, h1⟩) = fun z ↦ y M z ⟨t, h2⟩ :=
      Continuous.ext_on hD ((continuous_eval_const _).comp (hy N)) ((continuous_eval_const _).comp (hy M)) fun z hz ↦ by
        simp only [hyx N z hz, hyx M z hz]
    exact congrFun h3 z
  let f : ℝ≥0 × E → E := fun q ↦ y ⌈q.1⌉₊ q.2 ⟨q.1, zero_le, Nat.le_ceil _⟩
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
    let M : ℕ := ⌈q₀.1⌉₊ + 1
    let g : ℝ≥0 × E → E := fun q ↦ y M q.2 (Set.projIcc (0 : ℝ≥0) M zero_le q.1)
    have hg : Continuous g := ((hy M).comp continuous_snd).eval (continuous_projIcc.comp continuous_fst)
    refine hg.continuousAt.congr ?_
    have hlt : q₀.1 < (M : ℝ≥0) := (Nat.le_ceil _).trans_lt (by simp [M])
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds (show q₀ ∈ Prod.fst ⁻¹' Set.Iio (M : ℝ≥0) from hlt)] with q hq
    have hq' : q.1 ∈ Set.Icc (0 : ℝ≥0) M := ⟨zero_le, le_of_lt hq⟩
    simp only [g, f, Set.projIcc_of_mem _ hq']
    exact hcons _ _ _ _ _ _
  exact ⟨⟨f, hf⟩, fun N z t ↦ hcons _ _ _ _ _ _⟩

/-- Step for [kallenberg2021], Theorem 32.3, the flow for the nonrandom starting points: there is a
jointly continuous process `Φ = (X^x_t)` such that `X^x` is a solution of the equation `(σ, b)`
started at `x`, for every point `x`. -/
theorem exists_flow_const [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t) (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients σ b) (hLip : IsLipschitzCoefficients σ b) :
    ∃ Φ : Ω → C(ℝ≥0 × (Fin d → ℝ), Fin d → ℝ), ∀ x : Fin d → ℝ,
      IsSDESolution σ b 𝓕 P B (fun ω ↦ flowPath (Φ ω) x) ∧ ∀ᵐ ω ∂P, Φ ω (0, x) = x := by
  classical
  choose X hX hX0 using fun x : Fin d → ℝ ↦ exists_isSDESolution_initial h𝓕 hB hσ hb hbdd hLip (ξ := fun _ ↦ x) measurable_const
  have hXm (x : Fin d → ℝ) : Measurable (X x) := measurable_of_adapted_eval (hX x).adapted
  have hp : (2 : ℝ) ≤ (d : ℝ) + 2 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hp0 : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  obtain ⟨c, -, hc⟩ := lintegral_runningSup_solution_sub_le.{u} hσ hb hbdd hLip hp
  let R : (N : ℕ) → (Fin d → ℝ) → Ω → C(Set.Icc (0 : ℝ≥0) N, Fin d → ℝ) := fun N x ω ↦ (X x ω).restrict (Set.Icc (0 : ℝ≥0) N)
  have hRm (N : ℕ) (x : Fin d → ℝ) : Measurable (R N x) := (ContinuousMap.continuous_restrict _).measurable.comp (hXm x)
  have hver (N : ℕ) : ∃ Y : (Fin d → ℝ) → Ω → C(Set.Icc (0 : ℝ≥0) N, Fin d → ℝ), (∀ x, Y x =ᵐ[P] R N x) ∧
      ∀ ω, Continuous fun x ↦ Y x ω := by
    obtain ⟨Y, -, hYR, hYh⟩ := Kallenberg.exists_version_locally_holder (P := P) (hRm N) (fun s t ↦ (hRm N s).dist (hRm N t))
      (a := (d : ℝ) + 2) (b := 2) hp0 two_pos (2 * (Real.exp (c N * N)).toNNReal) (fun x y ↦ by
        calc ∫⁻ ω, edist (R N x ω) (R N y ω) ^ ((d : ℝ) + 2) ∂P
            ≤ ∫⁻ ω, (X x ω - X y ω).runningNorm N ^ ((d : ℝ) + 2) ∂P := by
              refine lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ?_ hp0.le
              rw [edist_dist]
              refine ENNReal.ofReal_le_of_le_toReal ((ContinuousMap.dist_le ENNReal.toReal_nonneg).2 fun t ↦ ?_)
              rw [dist_eq_norm, ← toReal_enorm]
              exact ENNReal.toReal_mono (runningNorm_lt_top _ _).ne
                (le_iSup₂ (f := fun u (_ : u ≤ (N : ℝ≥0)) ↦ ‖(X x ω - X y ω) u‖ₑ) t.1 t.2.2)
          _ ≤ 2 * (∫⁻ ω, ‖X x ω 0 - X y ω 0‖ₑ ^ ((d : ℝ) + 2) ∂P) * ENNReal.ofReal (Real.exp (c N * N)) :=
              hc Ω m P 𝓕 B (X x) (X y) inferInstance (hX x) (hX y) N
          _ = (2 * (Real.exp (c N * N)).toNNReal : ℝ≥0) * edist x y ^ ((d : ℝ) + 2) := by
              have h1 : ∫⁻ ω, ‖X x ω 0 - X y ω 0‖ₑ ^ ((d : ℝ) + 2) ∂P = edist x y ^ ((d : ℝ) + 2) := by
                rw [lintegral_congr_ae (g := fun _ ↦ edist x y ^ ((d : ℝ) + 2))
                  (by filter_upwards [hX0 x, hX0 y] with ω h1 h2; rw [h1, h2, edist_eq_enorm_sub])]
                simp
              rw [h1, ENNReal.coe_mul, ENNReal.ofReal]
              push_cast
              ring)
    refine ⟨Y, hYR, fun ω ↦ continuous_iff_continuousAt.2 fun x ↦ ?_⟩
    have hq : (((1 / ((d : ℝ≥0) + 2) : ℝ≥0)) : ℝ) < 2 / ((d : ℝ) + 2) := by
      push_cast
      exact div_lt_div_of_pos_right one_lt_two hp0
    obtain ⟨K, hK⟩ := hYh ω (1 / ((d : ℝ≥0) + 2)) (by positivity) hq (Metric.ball x 1) Metric.isBounded_ball
    exact (hK.continuousOn (by positivity)).continuousAt (Metric.ball_mem_nhds x one_pos)
  choose Y hYR hYc using hver
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Fin d → ℝ)
  have _ : Countable D := hDc.to_subtype
  have hgood : ∀ᵐ ω ∂P, ∀ (N : ℕ) (z : D), Y N z ω = R N z ω := ae_all_iff.2 fun N ↦ ae_all_iff.2 fun z ↦ hYR N z
  have hglue (ω : Ω) (hω : ∀ (N : ℕ) (z : D), Y N z ω = R N z ω) :
      ∃ φ : C(ℝ≥0 × (Fin d → ℝ), Fin d → ℝ), ∀ (N : ℕ) (z : Fin d → ℝ) (t : Set.Icc (0 : ℝ≥0) N), φ (t, z) = Y N z ω t :=
    exists_glued_flow (y := fun N z ↦ Y N z ω) (fun N ↦ hYc N ω) hDd (x := fun z ↦ X z ω) fun N z hz t ↦
      DFunLike.congr_fun (hω N ⟨z, hz⟩) t
  let Φ : Ω → C(ℝ≥0 × (Fin d → ℝ), Fin d → ℝ) := fun ω ↦
    if h : ∀ (N : ℕ) (z : D), Y N z ω = R N z ω then (hglue ω h).choose else ⟨Prod.snd, continuous_snd⟩
  have hΦ (x : Fin d → ℝ) : ∀ᵐ ω ∂P, flowPath (Φ ω) x = X x ω := by
    filter_upwards [hgood, ae_all_iff.2 fun N ↦ hYR N x] with ω h1 h2
    refine ContinuousMap.ext fun t ↦ ?_
    have h3 := (hglue ω h1).choose_spec ⌈t⌉₊ x ⟨t, zero_le, Nat.le_ceil _⟩
    change Φ ω (t, x) = _
    simp only [Φ, h1, implies_true, dite_true]
    rw [h3, h2]
    rfl
  refine ⟨Φ, fun x ↦ ⟨isSDESolution_congr hσ hb (hX x) (hΦ x), ?_⟩⟩
  filter_upwards [hΦ x, hX0 x] with ω h1 h2
  exact (DFunLike.congr_fun h1 0).trans h2

/-- Step for [kallenberg2021], Theorem 32.3, the random starting points: if the jointly continuous
process `Φ` gives solutions of the equation `(σ, b)` for all nonrandom starting points, then every
solution `Y` started at an `𝓕 0`-measurable variable `ξ` is almost surely equal to `Φ(·, ξ)`. -/
theorem ae_eq_flowPath_of_isSDESolution (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients σ b) (hLip : IsLipschitzCoefficients σ b) {Φ : Ω → C(ℝ≥0 × (Fin d → ℝ), Fin d → ℝ)}
    (hΦ : ∀ x : Fin d → ℝ, IsSDESolution σ b 𝓕 P B (fun ω ↦ flowPath (Φ ω) x) ∧ ∀ᵐ ω ∂P, Φ ω (0, x) = x) {ξ : Ω → Fin d → ℝ}
    (hξ : Measurable[𝓕 0] ξ) {Y : Ω → C(ℝ≥0, Fin d → ℝ)} (hY : IsSDESolution σ b 𝓕 P B Y) (hY0 : ∀ᵐ ω ∂P, Y ω 0 = ξ ω) :
    ∀ᵐ ω ∂P, Y ω = flowPath (Φ ω) (ξ ω) := by
  obtain ⟨c, -, hc⟩ := setLIntegral_runningNorm_solution_sub_le.{u} hσ hb hbdd hLip (p := 2) le_rfl
  let κ : ℕ → Ω → Fin d → ℤ := fun n ω i ↦ ⌊((n : ℝ) + 1) * ξ ω i⌋
  let q : ℕ → (Fin d → ℤ) → Fin d → ℝ := fun n k i ↦ (k i : ℝ) / ((n : ℝ) + 1)
  have hκ (n : ℕ) : Measurable[𝓕 0] (κ n) := by
    refine (@measurable_pi_iff Ω (Fin d) (fun _ ↦ ℤ) (𝓕 0) _ (κ n)).2 fun i ↦ ?_
    exact Int.measurable_floor.comp (((measurable_pi_apply i).comp hξ).const_mul _)
  have hqm (n : ℕ) : Measurable (q n) := measurable_of_countable _
  have hnear (n : ℕ) (ω : Ω) : ‖ξ ω - q n (κ n ω)‖ ≤ 1 / ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have h1 : (ξ ω - q n (κ n ω)) i = Int.fract (((n : ℝ) + 1) * ξ ω i) / ((n : ℝ) + 1) := by
      simp only [Pi.sub_apply, q, κ, Int.fract]
      field_simp
    rw [h1, Real.norm_of_nonneg (div_nonneg (Int.fract_nonneg _) hn.le)]
    exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le hn.le
  refine ae_eq_path_of_forall_eval fun t ↦ ?_
  have hΦm : Measurable (Function.uncurry fun (x : Fin d → ℝ) (ω : Ω) ↦ Φ ω (t, x)) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω ↦ (Φ ω).continuous.comp (by fun_prop)) fun x ↦
      ((hΦ x).1.adapted t).mono (𝓕.le t) le_rfl
  refine ae_eq_of_tendsto_lintegral (g := fun ω ↦ flowPath (Φ ω) (ξ ω) t) (v := fun n ω ↦ Φ ω (t, q n (κ n ω))) (p := 2)
    ((hY.adapted t).mono (𝓕.le t) le_rfl)
    (fun n ↦ hΦm.comp (((hqm n).comp ((hκ n).mono (𝓕.le 0) le_rfl)).prodMk measurable_id)) ?_ two_pos ?_
  · refine ae_of_all _ fun ω ↦ ?_
    have h1 : Tendsto (fun n ↦ q n (κ n ω)) atTop (𝓝 (ξ ω)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [norm_sub_rev]
      exact hnear n ω
    exact ((Φ ω).continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds h1)
  · let e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c t * t))
    let K : ℕ → ℝ≥0∞ := fun n ↦ 2 * ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ (2 : ℝ) * e
    have hK : Tendsto K atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ (2 : ℝ)) atTop (𝓝 0) := by
        have h2 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp
          (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        rwa [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos two_pos] at h2
      have h3 := ENNReal.Tendsto.mul_const (b := e) (ENNReal.Tendsto.const_mul (a := 2) h1 (Or.inr ENNReal.ofNat_ne_top))
        (Or.inr ENNReal.ofReal_ne_top)
      simpa only [mul_zero, zero_mul] using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK (fun _ ↦ zero_le) fun n ↦ ?_
    let A : (Fin d → ℤ) → Set Ω := fun k ↦ κ n ⁻¹' {k}
    have hA (k : Fin d → ℤ) : MeasurableSet[𝓕 0] (A k) := hκ n (measurableSet_singleton k)
    have hAd : Pairwise (Function.onFun Disjoint A) := fun k l hkl ↦
      Disjoint.preimage _ (Set.disjoint_singleton.2 hkl)
    have hAu : ⋃ k, A k = Set.univ := Set.eq_univ_of_forall fun ω ↦ Set.mem_iUnion.2 ⟨κ n ω, rfl⟩
    have hsplit (f : Ω → ℝ≥0∞) : ∫⁻ ω, f ω ∂P = ∑' k, ∫⁻ ω in A k, f ω ∂P := by
      rw [← lintegral_iUnion (fun k ↦ 𝓕.le 0 _ (hA k)) hAd, hAu, Measure.restrict_univ]
    change ∫⁻ ω, ‖Y ω t - Φ ω (t, q n (κ n ω))‖ₑ ^ (2 : ℝ) ∂P ≤ K n
    calc ∫⁻ ω, ‖Y ω t - Φ ω (t, q n (κ n ω))‖ₑ ^ (2 : ℝ) ∂P
        = ∑' k, ∫⁻ ω in A k, ‖Y ω t - Φ ω (t, q n (κ n ω))‖ₑ ^ (2 : ℝ) ∂P := hsplit _
      _ ≤ ∑' k, ∫⁻ _ in A k, K n ∂P := by
          refine ENNReal.tsum_le_tsum fun k ↦ ?_
          calc ∫⁻ ω in A k, ‖Y ω t - Φ ω (t, q n (κ n ω))‖ₑ ^ (2 : ℝ) ∂P
              ≤ ∫⁻ ω in A k, (Y ω - flowPath (Φ ω) (q n k)).runningNorm t ^ (2 : ℝ) ∂P := by
                refine setLIntegral_mono' (𝓕.le 0 _ (hA k)) fun ω hω ↦ ?_
                have hω' : κ n ω = k := hω
                rw [hω']
                exact ENNReal.rpow_le_rpow (le_iSup₂ (f := fun u (_ : u ≤ t) ↦ ‖(Y ω - flowPath (Φ ω) (q n k)) u‖ₑ) t le_rfl)
                  zero_le_two
            _ ≤ 2 * (∫⁻ ω in A k, ‖Y ω 0 - flowPath (Φ ω) (q n k) 0‖ₑ ^ (2 : ℝ) ∂P) * e :=
                hc Ω m P 𝓕 B Y _ inferInstance hY (hΦ (q n k)).1 (A k) (hA k) t
            _ ≤ 2 * (∫⁻ _ in A k, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ^ (2 : ℝ) ∂P) * e := by
                refine mul_le_mul' (mul_le_mul' le_rfl (lintegral_mono_ae ?_)) le_rfl
                filter_upwards [ae_restrict_of_ae hY0, ae_restrict_of_ae (hΦ (q n k)).2, ae_restrict_mem (𝓕.le 0 _ (hA k))]
                  with ω h1 h2 h3
                have hω' : κ n ω = k := h3
                refine ENNReal.rpow_le_rpow ?_ zero_le_two
                change ‖Y ω 0 - Φ ω (0, q n k)‖ₑ ≤ _
                rw [h1, h2, ← hω', ← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hnear n ω)
            _ = ∫⁻ _ in A k, K n ∂P := by
                rw [setLIntegral_const, setLIntegral_const]
                ring
      _ = K n := by
          rw [← hsplit, lintegral_const, measure_univ, mul_one]

/-- [kallenberg2021], Theorem 32.3 (Itô): let `σ` and `b` be bounded and progressive, with the
Lipschitz condition (8), and `B` a Brownian motion for a complete filtration `𝓕`. There is a jointly
continuous process `Φ = (X^x_t)`, the stochastic flow, such that for every `𝓕 0`-measurable `ξ` the
process `X^ξ` is the almost surely unique solution of the equation `(σ, b)` started at `ξ`, for the
right-continuous filtration `𝓕⁺`. It is adapted to `𝓕` itself. -/
theorem exists_stochastic_flow {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : 𝓕.IsCompleteFor P) {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t)
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (hbdd : IsBoundedCoefficients σ b)
    (hLip : IsLipschitzCoefficients σ b) :
    ∃ Φ : Ω → C(ℝ≥0 × (Fin d → ℝ), Fin d → ℝ), ∀ ξ : Ω → Fin d → ℝ, Measurable[𝓕 0] ξ →
      IsSDESolution σ b 𝓕.rightCont P B (fun ω ↦ flowPath (Φ ω) (ξ ω)) ∧ Adapted 𝓕 (fun t ω ↦ Φ ω (t, ξ ω)) ∧
        (∀ᵐ ω ∂P, Φ ω (0, ξ ω) = ξ ω) ∧
          ∀ Y, IsSDESolution σ b 𝓕.rightCont P B Y → (∀ᵐ ω ∂P, Y ω 0 = ξ ω) → ∀ᵐ ω ∂P, Y ω = flowPath (Φ ω) (ξ ω) := by
  have hC : 𝓕.rightCont.IsCompleteFor P :=
    ⟨h𝓕.isComplete, fun t A hA ↦ 𝓕.le_rightCont t A (h𝓕.measurableSet_of_null t A hA)⟩
  have hB' : IsFiltrationBrownianVec 𝓕.rightCont P fun t ω ↦ B ω t :=
    ⟨hB.isBrownianVec, Kallenberg.Internal.LevyProcesses.hasIndepFutureIncrements_rightCont
      (ae_of_all _ fun ω ↦ (B ω).continuous.isRightContinuous) hB.hasIndepFutureIncrements⟩
  obtain ⟨Φ, hΦ⟩ := exists_flow_const hC hB' hσ hb hbdd hLip
  refine ⟨Φ, fun ξ hξ ↦ ?_⟩
  have hξ' : Measurable[𝓕.rightCont 0] ξ := hξ.mono (𝓕.le_rightCont 0) le_rfl
  have huniq (Y : Ω → C(ℝ≥0, Fin d → ℝ)) (hY : IsSDESolution σ b 𝓕.rightCont P B Y) (hY0 : ∀ᵐ ω ∂P, Y ω 0 = ξ ω) :
      ∀ᵐ ω ∂P, Y ω = flowPath (Φ ω) (ξ ω) := ae_eq_flowPath_of_isSDESolution hσ hb hbdd hLip hΦ hξ' hY hY0
  obtain ⟨X, hX, hX0⟩ := exists_isSDESolution_initial hC hB' hσ hb hbdd hLip hξ'
  have hXΦ := huniq X hX hX0
  have hsol : IsSDESolution σ b 𝓕.rightCont P B (fun ω ↦ flowPath (Φ ω) (ξ ω)) :=
    isSDESolution_congr hσ hb hX (hXΦ.mono fun ω h ↦ h.symm)
  have h0 : ∀ᵐ ω ∂P, Φ ω (0, ξ ω) = ξ ω := by
    filter_upwards [hXΦ, hX0] with ω h1 h2
    exact (DFunLike.congr_fun h1 0).symm.trans h2
  refine ⟨hsol, fun t ↦ ?_, h0, huniq⟩
  rcases eq_or_ne t 0 with rfl | ht
  · exact measurable_of_ae_eq_of_isCompleteFor h𝓕 hξ h0
  · obtain ⟨s, -, hs, hst⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 ht)
    have hm (n : ℕ) : Measurable[𝓕 t] fun ω ↦ Φ ω (s n, ξ ω) := by
      refine (hsol.adapted (s n)).mono ?_ le_rfl
      rw [Filtration.rightCont_eq]
      exact iInf₂_le t (hs n).2
    refine @measurable_of_tendsto_metrizable _ _ (𝓕 t) _ _ _ _ _ _ hm (tendsto_pi_nhds.2 fun ω ↦ ?_)
    exact ((Φ ω).continuous.tendsto _).comp (hst.prodMk_nhds tendsto_const_nhds)

end Flow

end Kallenberg.Internal.StochasticEquations
