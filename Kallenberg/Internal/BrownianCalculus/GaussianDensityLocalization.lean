/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.CenteredGaussianIndicators
public import Kallenberg.Internal.BrownianCalculus.Predictable
public import Kallenberg.Internal.BrownianCalculus.MartingaleMaps
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.ConditionalLawChecks
public import Kallenberg.Internal.BrownianCalculus.IsonormalTerminalValues
public import Kallenberg.Internal.BrownianCalculus.TerminalIntegralsCompensators
public import Kallenberg.Compensator.Discounted
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.Complex.OperatorNorm

/-! # Gaussian density localization

Absolutely continuous changes of measure, Gaussian linear combinations, and bounded-density
localization for conditional characteristic functions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.BrownianCalculus

section MeasureChange

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A measure equivalent to a complete measure makes the same filtration complete. -/
lemma isCompleteFor_of_absolutelyContinuous (h𝓕 : 𝓕.IsCompleteFor P)
    (hPQ : P ≪ Q) (_hQP : Q ≪ P) : 𝓕.IsCompleteFor Q := by
  refine ⟨?_, ?_⟩
  · exact Measure.isComplete_iff.mpr fun s hs => h𝓕.isComplete.out' s (hPQ hs)
  · intro t A hA
    exact h𝓕.measurableSet_of_null t A (hPQ hA)

/-- A discounted compensator remains one under a measure absolutely continuous with respect to the
original measure. -/
lemma isDiscountedCompensator_of_absolutelyContinuous {S : Type*} [MeasurableSpace S]
    [Bornology S] (hQP : Q ≪ P) {τ : Ω → WithTop ℝ≥0} {η ζ : Ω → Measure (ℝ≥0 × S)}
    (hζ : IsDiscountedCompensator 𝓕 P τ η ζ) :
    IsDiscountedCompensator 𝓕 Q τ η ζ where
  isMarkedRandomMeasure := hζ.isMarkedRandomMeasure
  isPredictableMeasure := hζ.isPredictableMeasure
  measure_univ_le_one := hQP.ae_le hζ.measure_univ_le_one
  measure_gt_eq_zero := hQP.ae_le hζ.measure_gt_eq_zero
  ae_eq := hQP.ae_le hζ.ae_eq

/-- Orthogonality of times is preserved under a measure absolutely continuous with respect to the
original measure. -/
lemma isOrthogonalTimes_of_absolutelyContinuous (hQP : Q ≪ P)
    {J : Type*} {τ : J → Ω → WithTop ℝ≥0} {η : J → Ω → Measure ℝ≥0}
    (horth : IsOrthogonalTimes P τ η) : IsOrthogonalTimes Q τ η :=
  ⟨fun _ _ hij => hQP.ae_le (horth.ae_ne hij), fun _ _ hij => hQP.ae_le (horth.ae_disjoint_atoms hij)⟩

/-- If `Q = P.withDensity f` with `f = ENNReal.ofReal g` and `g ≥ c > 0` almost surely, then
`P ≪ Q`. -/
lemma absolutelyContinuous_of_withDensity_ge [IsProbabilityMeasure P]
    {g : Ω → ℝ} {c : ℝ} (hm : Measurable g) (hc : 0 < c)
    (hg : ∀ᵐ ω ∂P, c ≤ g ω) :
    P ≪ P.withDensity (fun ω ↦ ENNReal.ofReal (g ω)) := by
  intro s hQs
  have hQs' : ∫⁻ a in s, ENNReal.ofReal (g a) ∂P = 0 := by
    rw [← withDensity_apply' (fun a => ENNReal.ofReal (g a)) s]
    exact hQs
  have hle : ∫⁻ a in s, ENNReal.ofReal c ∂P ≤ ∫⁻ a in s, ENNReal.ofReal (g a) ∂P := by
    refine setLIntegral_mono_ae ?_ ?_
    · exact (ENNReal.measurable_ofReal.comp hm).aemeasurable
    · filter_upwards [hg] with a ha _
      exact ENNReal.ofReal_le_ofReal ha
  have hzero : ∫⁻ a in s, ENNReal.ofReal c ∂P = 0 :=
    le_antisymm (hle.trans_eq hQs') bot_le
  have hprod : ENNReal.ofReal c * P s = 0 := by
    simpa [setLIntegral_const] using hzero
  have hc_ne : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc
  exact (mul_eq_zero.mp hprod).resolve_left hc_ne

/-- A real continuous linear form of a complex local martingale is a local martingale. -/
lemma isLocalMartingale_complexCLM [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℂ} (hZ : IsLocalMartingale 𝓕 P Z) (θ : ℂ →L[ℝ] ℝ) :
    IsLocalMartingale 𝓕 P fun t ω ↦ θ (Z t ω) :=
  isLocalMartingale_comp_continuousLinearMap hZ θ

end MeasureChange

section LinearCombination

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {Q : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
  {U : T → Fin d → ℝ≥0 → Ω → ℝ} {ρ : T → T → Ω → ℝ}
  {X : T → Ω → ℝ}

/-- A finite linear combination of the chosen stochastic integrals. -/
noncomputable def linCombProc (Jst : T → Fin d → ℝ≥0 → Ω → ℝ)
    (K : Finset T) (c : T → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun u ω => ∑ t ∈ K, c t * (∑ i : Fin d, Jst t i u ω)

/-- The terminal value of a finite linear combination of the chosen stochastic integrals. -/
noncomputable def linCombTerminal (X : T → Ω → ℝ) (K : Finset T) (c : T → ℝ) : Ω → ℝ :=
  fun ω => ∑ t ∈ K, c t * X t ω

/-- The double covariation sum of a finite linear combination. -/
noncomputable def linCombCov (U : T → Fin d → ℝ≥0 → Ω → ℝ)
    (Q : Fin d → Fin d → ℝ≥0 → Ω → ℝ) (K : Finset T) (c : T → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun u ω => ∑ s ∈ K, ∑ t ∈ K, c s * c t *
    (∑ i : Fin d, ∑ j : Fin d, finiteVariationIntegral (fun r ω => U s i r ω * U t j r ω) (Q i j) u ω)

/-- The limit of the double covariation sum of a finite linear combination. -/
noncomputable def linCombCovLimit (ρ : T → T → Ω → ℝ) (K : Finset T) (c : T → ℝ) : Ω → ℝ :=
  fun ω => ∑ s ∈ K, ∑ t ∈ K, c s * c t * ρ s t ω

/-- Properties of a finite linear combination of the chosen stochastic integrals: continuity,
local martingale, terminal value, covariation, and its limit. -/
theorem linearCombination_properties
    {Jst : T → Fin d → ℝ≥0 → Ω → ℝ}
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j))
    (hJ : ∀ t i, IsStochasticIntegral 𝓕 P (fun r ω ↦ M r ω i) (U t i) (Jst t i))
    (hJlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ ∑ i : Fin d, Jst t i u ω) atTop (𝓝 (X t ω)))
    (hρ0 : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hρ : ∀ s t, ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i : Fin d, ∑ j : Fin d,
        finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω)
      atTop (𝓝 (ρ s t ω)))
    (K : Finset T) (c : T → ℝ) :
    IsContinuousLocalMartingale 𝓕 P (linCombProc Jst K c) ∧
      (∀ᵐ ω ∂P, linCombProc Jst K c 0 ω = 0) ∧
      (∀ᵐ ω ∂P, Tendsto (fun u ↦ linCombProc Jst K c u ω) atTop (𝓝 (linCombTerminal X K c ω))) ∧
      IsCovariation 𝓕 P (linCombProc Jst K c) (linCombProc Jst K c) (linCombCov U Q K c) ∧
      Measurable[𝓕 0] (linCombCovLimit ρ K c) ∧
      (∀ᵐ ω ∂P, Tendsto (fun u ↦ linCombCov U Q K c u ω) atTop (𝓝 (linCombCovLimit ρ K c ω))) ∧
      (∀ᵐ ω ∂P, ∀ u, linCombCov U Q K c u ω ≤ linCombCovLimit ρ K c ω) ∧
      (∀ᵐ ω ∂P, 0 ≤ linCombCovLimit ρ K c ω) := by
  classical
  let Msum : T → ℝ≥0 → Ω → ℝ := fun t u ω ↦ ∑ i : Fin d, Jst t i u ω
  let W_ij : T → T → Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun s t i j u ω ↦
    finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω
  have hJlm : ∀ t i, IsContinuousLocalMartingale 𝓕 P (Jst t i) :=
    fun t i ↦ (hJ t i).isContinuousLocalMartingale
  have hMsum_lm : ∀ t, IsContinuousLocalMartingale 𝓕 P (Msum t) := by
    intro t
    obtain ⟨hzero_lm, -, hzero_cov⟩ := Kallenberg.Internal.StochasticCalculus.isCovariation_const
      (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω => (0 : ℝ)) measurable_const
    have hCzero : ∀ i, IsCovariation 𝓕 P (Jst t i) (fun _ : ℝ≥0 => fun _ : Ω => (0 : ℝ))
        (fun _ _ => (0 : ℝ)) :=
      fun i => isCovariation_comm.1 (hzero_cov (Jst t i) (hJlm t i))
    have hsum := (isCovariation_finsetSum_left (P := P) (𝓕 := 𝓕) h𝓕
      (fun i => hJlm t i) hzero_lm hCzero Finset.univ (fun _ => (1 : ℝ))).1
    refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 hsum ?_
    filter_upwards with ω u
    simp [Msum]
  have hCov_ij : ∀ s t i j, IsCovariation 𝓕 P (Jst s i) (Jst t j) (W_ij s t i j) :=
    fun s t i j => Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕
      (hJ s i) (hJ t j) (hQ i j)
  have hCov_left : ∀ s t j, IsCovariation 𝓕 P (Msum s) (Jst t j)
      (fun u ω => ∑ i : Fin d, W_ij s t i j u ω) := by
    intro s t j
    have hsum := (isCovariation_finsetSum_left (P := P) (𝓕 := 𝓕) h𝓕
      (fun i => hJlm s i) (hJlm t j) (fun i => hCov_ij s t i j) Finset.univ
      (fun _ => (1 : ℝ))).2
    simpa [Msum, W_ij, one_mul] using hsum
  have hCov_st : ∀ s t, IsCovariation 𝓕 P (Msum s) (Msum t)
      (fun u ω => ∑ i : Fin d, ∑ j : Fin d, W_ij s t i j u ω) := by
    intro s t
    have hsum := (isCovariation_finsetSum_left (P := P) (𝓕 := 𝓕) h𝓕
      (fun j => hJlm t j) (hMsum_lm s)
      (fun j => isCovariation_comm.1 (hCov_left s t j)) Finset.univ (fun _ => (1 : ℝ))).2
    have hsum' : IsCovariation 𝓕 P (Msum t) (Msum s)
        (fun u ω => ∑ j : Fin d, ∑ i : Fin d, W_ij s t i j u ω) := by
      simpa [Msum, one_mul] using hsum
    have hcomm := isCovariation_comm.1 hsum'
    refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hcomm
      (Indistinguishable.refl P _)
      (Indistinguishable.refl P _)
      (.of_forall fun ω u => ?_)
    exact Finset.sum_comm
  have hCov_NN : IsCovariation 𝓕 P (linCombProc Jst K c) (linCombProc Jst K c)
      (linCombCov U Q K c) := by
    have h := Kallenberg.Internal.BrownianCalculus.isCovariation_finsetSum_self (P := P) (𝓕 := 𝓕) h𝓕
      hMsum_lm (C := fun s t u ω => ∑ i : Fin d, ∑ j : Fin d, W_ij s t i j u ω) hCov_st K c
    exact h
  have hN_lm : IsContinuousLocalMartingale 𝓕 P (linCombProc Jst K c) := by
    obtain ⟨hzero_lm, -, hzero_cov⟩ := Kallenberg.Internal.StochasticCalculus.isCovariation_const
      (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω => (0 : ℝ)) measurable_const
    have hCzero : ∀ t, IsCovariation 𝓕 P (Msum t) (fun _ : ℝ≥0 => fun _ : Ω => (0 : ℝ))
        (fun _ _ => (0 : ℝ)) :=
      fun t => isCovariation_comm.1 (hzero_cov (Msum t) (hMsum_lm t))
    have hsum := (isCovariation_finsetSum_left (P := P) (𝓕 := 𝓕) h𝓕 hMsum_lm hzero_lm
      hCzero K c).1
    exact hsum
  have hN0 : ∀ᵐ ω ∂P, linCombProc Jst K c 0 ω = 0 := by
    have hall : ∀ᵐ ω ∂P, ∀ t ∈ K, ∀ i : Fin d, Jst t i 0 ω = 0 :=
      (Finset.eventually_all K).2 fun t _ => by
        filter_upwards [(Finset.eventually_all Finset.univ).2 fun i _ => (hJ t i).zero] with ω hω i
        exact hω i (Finset.mem_univ i)
    filter_upwards [hall] with ω hω
    simp only [linCombProc]
    refine Finset.sum_eq_zero fun t ht => ?_
    have hsum0 : (∑ i : Fin d, Jst t i 0 ω) = 0 := Finset.sum_eq_zero fun i _ => hω t ht i
    rw [hsum0, mul_zero]
  have hNlim : ∀ᵐ ω ∂P, Tendsto (fun u ↦ linCombProc Jst K c u ω) atTop
      (𝓝 (linCombTerminal X K c ω)) := by
    have hall : ∀ᵐ ω ∂P, ∀ t ∈ K, Tendsto (fun u ↦ ∑ i : Fin d, Jst t i u ω) atTop (𝓝 (X t ω)) :=
      (Finset.eventually_all K).2 fun t _ => hJlim t
    filter_upwards [hall] with ω hω
    unfold linCombProc linCombTerminal
    exact tendsto_finsetSum K fun t ht => (hω t ht).const_mul (c t)
  have hqmeas : Measurable[𝓕 0] (linCombCovLimit ρ K c) := by
    unfold linCombCovLimit
    refine Finset.measurable_fun_sum K fun s _ => Finset.measurable_fun_sum K fun t _ => ?_
    exact (hρ0 s t).const_mul (c s * c t)
  have hWlim : ∀ᵐ ω ∂P, Tendsto (fun u ↦ linCombCov U Q K c u ω) atTop
      (𝓝 (linCombCovLimit ρ K c ω)) := by
    have hall : ∀ᵐ ω ∂P, ∀ s ∈ K, ∀ t ∈ K, Tendsto
        (fun u ↦ ∑ i : Fin d, ∑ j : Fin d,
          finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω)
        atTop (𝓝 (ρ s t ω)) :=
      (Finset.eventually_all K).2 fun s _ => (Finset.eventually_all K).2 fun t _ => hρ s t
    filter_upwards [hall] with ω hω
    unfold linCombCov linCombCovLimit
    exact tendsto_finsetSum K fun s hs => tendsto_finsetSum K fun t ht =>
      (hω s hs t ht).const_mul (c s * c t)
  have hWle : ∀ᵐ ω ∂P, ∀ u, linCombCov U Q K c u ω ≤ linCombCovLimit ρ K c ω :=
    ae_forall_le_of_tendsto_covariation h𝓕 hN_lm hCov_NN hWlim
  have hqnonneg : ∀ᵐ ω ∂P, 0 ≤ linCombCovLimit ρ K c ω := by
    have hWzero : ∀ᵐ ω ∂P, linCombCov U Q K c 0 ω = 0 := hCov_NN.zero
    filter_upwards [hWle, hWzero] with ω hle h0
    have := hle 0
    linarith
  exact ⟨hN_lm, hN0, hNlim, hCov_NN, hqmeas, hWlim, hWle, hqnonneg⟩

/-- A continuous linear form of norm at most one applied to the complex exponential is bounded by
`exp (Q/2)`. -/
lemma abs_complexExponential_clm_le
    (θ : ℂ →L[ℝ] ℝ) (hθn : ‖θ‖ ≤ 1) (M Q : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    |θ (complexExponential M Q t ω)| ≤ Real.exp (Q t ω / 2) := by
  have h1 : |θ (complexExponential M Q t ω)| ≤ ‖complexExponential M Q t ω‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖θ (complexExponential M Q t ω)‖ ≤ ‖θ‖ * ‖complexExponential M Q t ω‖ := θ.le_opNorm _
      _ ≤ 1 * ‖complexExponential M Q t ω‖ := by gcongr
      _ = ‖complexExponential M Q t ω‖ := one_mul _
  have h2 : ‖complexExponential M Q t ω‖ = Real.exp (Q t ω / 2) := by
    rw [complexExponential, Complex.norm_exp]
    congr 1
    simp [Complex.add_re, Complex.mul_re]
  rw [h2] at h1
  exact h1

/-- A continuous linear form of norm at most one applied to `exp (i x + q / 2)` is bounded by
`exp (q / 2)`. -/
lemma abs_exp_terminal_clm_le (θ : ℂ →L[ℝ] ℝ) (hθn : ‖θ‖ ≤ 1) (x q : ℝ) :
    |θ (Complex.exp (Complex.I * (x : ℂ) + (q : ℂ) / 2))| ≤ Real.exp (q / 2) := by
  have h1 : |θ (Complex.exp (Complex.I * (x : ℂ) + (q : ℂ) / 2))| ≤
      ‖Complex.exp (Complex.I * (x : ℂ) + (q : ℂ) / 2)‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖θ (Complex.exp (Complex.I * (x : ℂ) + (q : ℂ) / 2))‖
        ≤ ‖θ‖ * ‖Complex.exp (Complex.I * (x : ℂ) + (q : ℂ) / 2)‖ := θ.le_opNorm _
      _ ≤ 1 * ‖Complex.exp (Complex.I * (x : ℂ) + (q : ℂ) / 2)‖ := by gcongr
      _ = ‖Complex.exp (Complex.I * (x : ℂ) + (q : ℂ) / 2)‖ := one_mul _
  have h2 : ‖Complex.exp (Complex.I * (x : ℂ) + (q : ℂ) / 2)‖ = Real.exp (q / 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.add_re, Complex.mul_re]
  rw [h2] at h1
  exact h1

set_option linter.unusedSectionVars false in
/-- The terminal integral of a stochastic integral family is measurable when it is an almost sure
limit. -/
lemma measurable_terminal_of_isStochasticIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {ι : Type*} [Fintype ι] {M U : ι → ℝ≥0 → Ω → ℝ} {Jst : ι → ℝ≥0 → Ω → ℝ} {x : Ω → ℝ}
    (hJ : ∀ i, IsStochasticIntegral 𝓕 P (M i) (U i) (Jst i))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun u ↦ ∑ i, Jst i u ω) atTop (𝓝 (x ω))) :
    Measurable x := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω ↦ ∑ i, Jst i (n : ℝ≥0) ω) P := by
    intro n
    have hsm : StronglyMeasurable[𝓕 (n : ℝ≥0)] (fun ω ↦ ∑ i, Jst i (n : ℝ≥0) ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ => (hJ i).isContinuousLocalMartingale.stronglyAdapted _
    exact (hsm.mono (𝓕.le _)).aestronglyMeasurable
  have hlimn : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ∑ i, Jst i (n : ℝ≥0) ω) atTop (𝓝 (x ω)) :=
    hlim.mono fun ω hω => hω.comp tendsto_natCast_atTop_atTop
  have hAE := aestronglyMeasurable_of_tendsto_ae atTop hmeas hlimn
  have : P.IsComplete := h𝓕.isComplete
  exact aemeasurable_iff_measurable.mp hAE.aemeasurable

/-- The truncation event `{q ≤ L}`. -/
noncomputable def truncationEvent (q : Ω → ℝ) (L : ℝ≥0) : Set Ω := {ω | q ω ≤ (L : ℝ)}

/-- The constant `exp (L / 2) + 1`. -/
noncomputable def truncCL (L : ℝ≥0) : ℝ := Real.exp ((L : ℝ) / 2) + 1

/-- The normalizing constant `C_L + θ 1 * P(G)`. -/
noncomputable def truncC0 (P : Measure Ω) (q : Ω → ℝ) (θ : ℂ →L[ℝ] ℝ) (L : ℝ≥0) : ℝ :=
  truncCL L + θ (1 : ℂ) * P.real (truncationEvent q L)

/-- Construction of a bounded positive density from a truncated complex exponential: if `N` is a
continuous local martingale with terminal value `Ninf`, covariance process `W` with limit `q ≥ 0`,
and `θ` is a real continuous linear form of norm at most one with `θ 1 ∈ {0, 1}`, then the truncated
martingale `D` defines a probability measure `Q` equivalent to `P`, with density `Dinf`. -/
theorem exists_truncated_density
    {N W : ℝ≥0 → Ω → ℝ} {q Ninf : Ω → ℝ}
    (hN_lm : IsContinuousLocalMartingale 𝓕 P N)
    (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hNlim : ∀ᵐ ω ∂P, Tendsto (fun u ↦ N u ω) atTop (𝓝 (Ninf ω)))
    (hWcov : IsCovariation 𝓕 P N N W) (hWle : ∀ᵐ ω ∂P, ∀ u, W u ω ≤ q ω)
    (hqlim : ∀ᵐ ω ∂P, Tendsto (fun u ↦ W u ω) atTop (𝓝 (q ω)))
    (hqmeas : Measurable[𝓕 0] q) (hqnonneg : ∀ᵐ ω ∂P, 0 ≤ q ω)
    (hNinf_meas : Measurable Ninf)
    (θ : ℂ →L[ℝ] ℝ) (hθn : ‖θ‖ ≤ 1) (hθa : θ (1 : ℂ) = 0 ∨ θ (1 : ℂ) = 1)
    (h𝓕 : 𝓕.IsCompleteFor P) (L : ℝ≥0) :
    ∃ (D : ℝ≥0 → Ω → ℝ) (Dinf : Ω → ℝ) (Q : Measure Ω),
      Martingale D 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t, 1 / (Real.exp ((L : ℝ) / 2) + 2) ≤ D t ω ∧ D t ω ≤ 2) ∧
      (∀ᵐ ω ∂P, Continuous fun t ↦ D t ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ D t ω) atTop (𝓝 (Dinf ω))) ∧
      (∫ ω, Dinf ω ∂P = 1) ∧ Measurable Dinf ∧
      (∀ᵐ ω ∂P, 1 / (Real.exp ((L : ℝ) / 2) + 2) ≤ Dinf ω ∧ Dinf ω ≤ 2) ∧
      (Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Dinf ω))) ∧
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧ 𝓕.IsCompleteFor Q ∧
      (∀ ω, Dinf ω = (truncCL L +
        (truncationEvent q L).indicator (fun _ : Ω ↦ (1 : ℝ)) ω *
          θ (Complex.exp (Complex.I * (Ninf ω : ℂ) + (q ω : ℂ) / 2))) / truncC0 P q θ L) := by
  classical
  let G : Set Ω := {ω | q ω ≤ (L : ℝ)}
  have hG0 : MeasurableSet[𝓕 0] G := hqmeas (measurableSet_Iic)
  have hG : MeasurableSet G := (𝓕.le 0) G hG0
  let C_L : ℝ := Real.exp ((L : ℝ) / 2) + 1
  let a : ℝ := θ (1 : ℂ)
  have ha0 : 0 ≤ a := by rcases hθa with h | h <;> simp [a, h]
  have ha1 : a ≤ 1 := by rcases hθa with h | h <;> simp [a, h]
  let c0 : ℝ := C_L + a * P.real G
  have hCLpos : 0 < C_L := by simp [C_L]; positivity
  have hCG : 0 ≤ P.real G ∧ P.real G ≤ 1 := by exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hc0_ge : C_L ≤ c0 := by
    have : 0 ≤ a * P.real G := mul_nonneg ha0 hCG.1
    simp [c0]; linarith
  have hc0_le : c0 ≤ C_L + 1 := by
    have : a * P.real G ≤ 1 := by nlinarith [ha0, ha1, hCG.1, hCG.2]
    simp [c0]; linarith
  have hc0_pos : 0 < c0 := lt_of_lt_of_le hCLpos hc0_ge
  let E : ℝ≥0 → Ω → ℂ := complexExponential N W
  have hE_lm : IsContinuousLocalMartingale 𝓕 P E :=
    (isContinuousLocalMartingale_complexExponential h𝓕 hN_lm hN0 hWcov).1
  let θE : ℝ≥0 → Ω → ℝ := fun t ω => θ (E t ω)
  have hθE_lm : IsLocalMartingale 𝓕 P θE :=
    isLocalMartingale_complexCLM hE_lm.toIsLocalMartingale θ
  have hθE_cont : ∀ᵐ ω ∂P, Continuous fun t => θE t ω :=
    hE_lm.continuous.mono fun ω h => θ.continuous.comp h
  let D : ℝ≥0 → Ω → ℝ := fun t ω => (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * θE t ω) / c0
  let Einf : Ω → ℂ := fun ω => Complex.exp (Complex.I * (Ninf ω : ℂ) + (q ω : ℂ) / 2)
  let Dinf : Ω → ℝ := fun ω =>
    (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * θ (Einf ω)) / c0
  have hGind0 : Measurable[𝓕 0] (G.indicator (fun _ : Ω => (1 : ℝ))) :=
    measurable_const.indicator hG0
  have hterm_lm : IsLocalMartingale 𝓕 P fun t ω =>
      G.indicator (fun _ : Ω => (1 : ℝ)) ω * θE t ω :=
    IsLocalMartingale.mul_initial hθE_lm hGind0
  have hconst_lm : IsLocalMartingale 𝓕 P fun (_ : ℝ≥0) (ω : Ω) => C_L :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω => C_L) measurable_const).1.toIsLocalMartingale
  have hconst_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t : ℝ≥0 => (C_L : ℝ) :=
    Filter.Eventually.of_forall fun _ => continuous_const.isRightContinuous
  have hterm_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t : ℝ≥0 =>
      G.indicator (fun _ : Ω => (1 : ℝ)) ω * θE t ω :=
    hθE_cont.mono fun ω h => (continuous_const.mul h).isRightContinuous
  have hsum_lm : IsLocalMartingale 𝓕 P fun t ω =>
      C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * θE t ω :=
    IsLocalMartingale.add h𝓕 hconst_lm hterm_lm hconst_rc hterm_rc
  have hDloc : IsLocalMartingale 𝓕 P D := by
    have h := IsLocalMartingale.const_mul hsum_lm c0⁻¹
    refine Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.congr_indistinguishable h𝓕 h ?_
    refine Filter.Eventually.of_forall fun ω t => ?_
    simp [D, div_eq_inv_mul]
  have hgood : ∀ᵐ ω ∂P, (∀ t, W t ω ≤ q ω) ∧ 0 ≤ q ω := by
    filter_upwards [hWle, hqnonneg] with ω h1 h2
    exact ⟨h1, h2⟩
  have hθE_bound : ∀ᵐ ω ∂P, ∀ t, ω ∈ G → |θE t ω| ≤ Real.exp ((L : ℝ) / 2) := by
    filter_upwards [hgood] with ω hgoodω
    intro t ht
    refine (abs_complexExponential_clm_le θ hθn N W t ω).trans ?_
    have hWle_t : W t ω ≤ (L : ℝ) := le_trans (hgoodω.1 t) ht
    exact Real.exp_le_exp.mpr (by linarith)
  have hnum_bound : ∀ᵐ ω ∂P, ∀ t,
      (1 : ℝ) ≤ C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * θE t ω ∧
        C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * θE t ω ≤ 2 * C_L := by
    filter_upwards [hθE_bound] with ω hb
    intro t
    constructor
    · by_cases hω : ω ∈ G
      · rw [Set.indicator_of_mem hω, one_mul]
        have h1 := hb t hω
        have h2 : -Real.exp ((L : ℝ) / 2) ≤ θE t ω := (abs_le.mp h1).1
        simp [C_L]; linarith
      · rw [Set.indicator_of_notMem hω, zero_mul, add_zero]
        simp [C_L]; positivity
    · by_cases hω : ω ∈ G
      · rw [Set.indicator_of_mem hω, one_mul]
        have h1 := hb t hω
        have h2 : θE t ω ≤ Real.exp ((L : ℝ) / 2) := (abs_le.mp h1).2
        simp [C_L]; linarith
      · rw [Set.indicator_of_notMem hω, zero_mul, add_zero]
        have hCLnonneg : 0 ≤ C_L := le_of_lt hCLpos
        linarith
  have hnum_density_bound : ∀ᵐ ω ∂P,
      (1 : ℝ) ≤ C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * θ (Einf ω) ∧
        C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * θ (Einf ω) ≤ 2 * C_L := by
    filter_upwards [hgood] with ω hgoodω
    constructor
    · by_cases hω : ω ∈ G
      · rw [Set.indicator_of_mem hω, one_mul]
        have hqL : q ω ≤ (L : ℝ) := hω
        have hθbound : |θ (Einf ω)| ≤ Real.exp ((L : ℝ) / 2) := by
          refine (abs_exp_terminal_clm_le θ hθn (Ninf ω) (q ω)).trans ?_
          exact Real.exp_le_exp.mpr (by linarith [hgoodω.2, hqL])
        have h2 : -Real.exp ((L : ℝ) / 2) ≤ θ (Einf ω) := (abs_le.mp hθbound).1
        simp [C_L]; linarith
      · rw [Set.indicator_of_notMem hω, zero_mul, add_zero]
        simp [C_L]; positivity
    · by_cases hω : ω ∈ G
      · rw [Set.indicator_of_mem hω, one_mul]
        have hqL : q ω ≤ (L : ℝ) := hω
        have hθbound : |θ (Einf ω)| ≤ Real.exp ((L : ℝ) / 2) := by
          refine (abs_exp_terminal_clm_le θ hθn (Ninf ω) (q ω)).trans ?_
          exact Real.exp_le_exp.mpr (by linarith [hgoodω.2, hqL])
        have h2 : θ (Einf ω) ≤ Real.exp ((L : ℝ) / 2) := (abs_le.mp hθbound).2
        simp [C_L]; linarith
      · rw [Set.indicator_of_notMem hω, zero_mul, add_zero]
        have hCLnonneg : 0 ≤ C_L := le_of_lt hCLpos
        linarith
  have hD_bound : ∀ᵐ ω ∂P, ∀ t,
      1 / (Real.exp ((L : ℝ) / 2) + 2) ≤ D t ω ∧ D t ω ≤ 2 := by
    filter_upwards [hnum_bound] with ω hb
    intro t
    have hnum := hb t
    have hC1 : Real.exp ((L : ℝ) / 2) + 2 = C_L + 1 := by simp [C_L]; ring
    rw [hC1]
    constructor
    · have h1 : 1 / (C_L + 1) ≤ 1 / c0 := by
        refine one_div_le_one_div_of_le hc0_pos hc0_le
      have h2 : 1 / c0 ≤ (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * θE t ω) / c0 :=
        div_le_div_of_nonneg_right hnum.1 (le_of_lt hc0_pos)
      exact h1.trans h2
    · have h2 : (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * θE t ω) / c0 ≤
          (2 * C_L) / c0 := div_le_div_of_nonneg_right hnum.2 (le_of_lt hc0_pos)
      have h3 : (2 * C_L) / c0 ≤ 2 := by
        rw [div_le_iff₀ hc0_pos]
        linarith
      exact h2.trans h3
  have hDbdd : ∀ᵐ ω ∂P, ∀ t, |D t ω| ≤ 2 := by
    filter_upwards [hD_bound] with ω hb t
    rw [abs_of_nonneg (le_trans (by positivity) (hb t).1)]
    exact (hb t).2
  have hD_mart : Martingale D 𝓕 P :=
    Kallenberg.Internal.StochasticCalculus.martingale_of_isLocalMartingale_of_bounded hDloc hDbdd
  have hDcont : ∀ᵐ ω ∂P, Continuous fun t => D t ω :=
    hθE_cont.mono fun ω h => by
      simp only [D]
      exact (continuous_const.add (continuous_const.mul h)).div_const c0
  have hElim : ∀ᵐ ω ∂P, Tendsto (fun t => E t ω) atTop (𝓝 (Einf ω)) := by
    filter_upwards [hNlim, hqlim] with ω hNω hWω
    have harg : Tendsto (fun t => Complex.I * (N t ω : ℂ) + (W t ω : ℂ) / 2) atTop
        (𝓝 (Complex.I * (Ninf ω : ℂ) + (q ω : ℂ) / 2)) := by
      refine Tendsto.add ?_ ?_
      · exact tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp hNω)
      · exact ((Complex.continuous_ofReal.tendsto _).comp hWω).div_const 2
    have h := (Complex.continuous_exp.tendsto _).comp harg
    simpa [E, Einf, complexExponential, Function.comp_def] using h
  have hDlim : ∀ᵐ ω ∂P, Tendsto (fun t => D t ω) atTop (𝓝 (Dinf ω)) := by
    filter_upwards [hElim] with ω hω
    have hθElim : Tendsto (fun t => θE t ω) atTop (𝓝 (θ (Einf ω))) :=
      (θ.continuous.tendsto _).comp hω
    have hnumlim : Tendsto (fun t => C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * θE t ω)
        atTop (𝓝 (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * θ (Einf ω))) :=
      tendsto_const_nhds.add (hθElim.const_mul _)
    simpa [D, Dinf] using hnumlim.div_const c0
  have hE0 : ∀ᵐ ω ∂P, E 0 ω = 1 := by
    filter_upwards [hN0, hWcov.zero] with ω h0 hW0
    simp [E, complexExponential, h0, hW0]
  have hGint : ∫ ω, G.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P = P.real G := by
    rw [integral_indicator hG, setIntegral_one_eq_measureReal]
  have hGind_int : Integrable (fun ω => G.indicator (fun _ : Ω => (1 : ℝ)) ω) P := by
    refine Integrable.of_bound ((measurable_const.indicator hG).aestronglyMeasurable) 1 ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases hω : ω ∈ G <;> simp [Set.indicator, hω]
  have hD0int : ∫ ω, D 0 ω ∂P = 1 := by
    have hD0fun : D 0 =ᵐ[P] fun ω => (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * a) / c0 := by
      filter_upwards [hE0] with ω h0
      simp [D, θE, h0, a]
    rw [integral_congr_ae hD0fun]
    have hnum_int : Integrable (fun ω => C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * a) P := by
      refine (integrable_const C_L).add ?_
      simpa [mul_comm] using hGind_int.const_mul a
    have hfun : (fun ω => (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * a) / c0) =
        fun ω => c0⁻¹ * (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * a) := by
      funext ω; rw [div_eq_inv_mul]
    have hnum_eval : ∫ ω, (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * a) ∂P =
        C_L + a * P.real G := by
      rw [integral_add (integrable_const C_L) (by simpa [mul_comm] using hGind_int.const_mul a)]
      rw [integral_const, integral_mul_const, hGint, probReal_univ]
      simp [mul_comm]
    calc ∫ ω, (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * a) / c0 ∂P
        = ∫ ω, c0⁻¹ * (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * a) ∂P := by rw [hfun]
      _ = c0⁻¹ * ∫ ω, (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * a) ∂P := by
            rw [integral_const_mul]
      _ = c0⁻¹ * (C_L + a * P.real G) := by rw [hnum_eval]
      _ = 1 := by
            rw [show C_L + a * P.real G = c0 from rfl, inv_mul_cancel₀ (ne_of_gt hc0_pos)]
  have hDint_t (t : ℝ≥0) : ∫ ω, D t ω ∂P = 1 := by
    have hce := hD_mart.2 0 t (bot_le : (0 : ℝ≥0) ≤ t)
    calc ∫ ω, D t ω ∂P = ∫ ω, (P[D t | 𝓕 0]) ω ∂P :=
          (integral_condExp (μ := P) (m := 𝓕 0) (m₀ := m) (𝓕.le 0)).symm
      _ = ∫ ω, D 0 ω ∂P := integral_congr_ae hce
      _ = 1 := hD0int
  have hDinf_meas : Measurable Dinf := by
    have hqamb : Measurable q := hqmeas.mono (𝓕.le 0) le_rfl
    have hEinf_meas : Measurable Einf := by
      refine Complex.continuous_exp.measurable.comp ?_
      refine Measurable.add ?_ ?_
      · exact measurable_const.mul ((Complex.continuous_ofReal.measurable).comp hNinf_meas)
      · exact ((Complex.continuous_ofReal.measurable).comp hqamb).div_const 2
    have hθ_meas : Measurable fun ω => θ (Einf ω) :=
      θ.continuous.measurable.comp hEinf_meas
    simp only [Dinf]
    exact ((measurable_const.add ((measurable_const.indicator hG).mul hθ_meas)).div_const c0)
  have hDinf_bound : ∀ᵐ ω ∂P,
      1 / (Real.exp ((L : ℝ) / 2) + 2) ≤ Dinf ω ∧ Dinf ω ≤ 2 := by
    filter_upwards [hnum_density_bound] with ω hb
    have hC1 : Real.exp ((L : ℝ) / 2) + 2 = C_L + 1 := by simp [C_L]; ring
    rw [hC1]
    constructor
    · have h1 : 1 / (C_L + 1) ≤ 1 / c0 := one_div_le_one_div_of_le hc0_pos hc0_le
      have h2 : 1 / c0 ≤ (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * θ (Einf ω)) / c0 :=
        div_le_div_of_nonneg_right hb.1 (le_of_lt hc0_pos)
      exact h1.trans h2
    · have h2 : (C_L + G.indicator (fun _ : Ω => (1 : ℝ)) ω * θ (Einf ω)) / c0 ≤
          (2 * C_L) / c0 := div_le_div_of_nonneg_right hb.2 (le_of_lt hc0_pos)
      have h3 : (2 * C_L) / c0 ≤ 2 := by
        rw [div_le_iff₀ hc0_pos]
        linarith
      exact h2.trans h3
  have hDinf_int : Integrable Dinf P := by
    refine Integrable.of_bound hDinf_meas.aestronglyMeasurable 2 ?_
    filter_upwards [hDinf_bound] with ω hb
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) hb.1)]
    exact hb.2
  have hDinf_nonneg : ∀ᵐ ω ∂P, 0 ≤ Dinf ω := by
    filter_upwards [hDinf_bound] with ω hb
    exact le_trans (by positivity) hb.1
  have hDinf_ge : ∀ᵐ ω ∂P, 1 / (Real.exp ((L : ℝ) / 2) + 2) ≤ Dinf ω := by
    filter_upwards [hDinf_bound] with ω hb
    exact hb.1
  have hDinf_h := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n : ℕ => D (n : ℝ≥0)) (f := Dinf) (bound := fun _ : Ω => (2 : ℝ))
    (fun n => ((hD_mart.stronglyAdapted (n : ℝ≥0)).mono (𝓕.le _)).aestronglyMeasurable)
    (integrable_const 2)
    (fun n => by
      filter_upwards [hDbdd] with ω hω
      simpa [Real.norm_eq_abs] using hω (n : ℝ≥0))
    (by
      filter_upwards [hDlim] with ω hω
      exact hω.comp tendsto_natCast_atTop_atTop)
  have hDint : ∫ ω, Dinf ω ∂P = 1 := by
    have hconst : Tendsto (fun n : ℕ => ∫ ω, D (n : ℝ≥0) ω ∂P) atTop (𝓝 (1 : ℝ)) := by
      have : (fun n : ℕ => ∫ ω, D (n : ℝ≥0) ω ∂P) = fun _ => (1 : ℝ) := by
        funext n; exact hDint_t (n : ℝ≥0)
      rw [this]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hDinf_h hconst
  let Q : Measure Ω := P.withDensity (fun ω => ENNReal.ofReal (Dinf ω))
  have hQabs : Q ≪ P := withDensity_absolutelyContinuous P _
  have hPQ : P ≪ Q :=
    absolutelyContinuous_of_withDensity_ge hDinf_meas (by positivity) hDinf_ge
  have hQprob : IsProbabilityMeasure Q := by
    constructor
    change (P.withDensity (fun ω => ENNReal.ofReal (Dinf ω))) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlin : ∫⁻ ω, ENNReal.ofReal (Dinf ω) ∂P = ENNReal.ofReal (∫ ω, Dinf ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hDinf_int hDinf_nonneg).symm
    rw [hlin, hDint]
    simp
  have h𝓕Q : 𝓕.IsCompleteFor Q := isCompleteFor_of_absolutelyContinuous h𝓕 hPQ hQabs
  have hDinf_formula : ∀ ω, Dinf ω = (truncCL L +
      (truncationEvent q L).indicator (fun _ : Ω ↦ (1 : ℝ)) ω *
        θ (Complex.exp (Complex.I * (Ninf ω : ℂ) + (q ω : ℂ) / 2))) / truncC0 P q θ L := by
    intro ω
    simp only [Dinf, Einf, C_L, c0, a, G, truncCL, truncC0, truncationEvent]
  exact ⟨D, Dinf, Q, hD_mart, hD_bound, hDcont, hDlim, hDint, hDinf_meas, hDinf_bound,
    rfl, hQprob, hQabs, hPQ, h𝓕Q, hDinf_formula⟩

end LinearCombination

section Localization

variable {Ω T J : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {K S : J → Type*} [∀ j, MeasurableSpace (K j)] [∀ j, Bornology (K j)]
  [∀ j, LocalizedSpace (K j)] [∀ j, MeasurableSpace (S j)]
  {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {Q : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
  {U : T → Fin d → ℝ≥0 → Ω → ℝ} {ρ : T → T → Ω → ℝ}
  {X : T → Ω → ℝ} {Jst : T → Fin d → ℝ≥0 → Ω → ℝ}
  {τ : J → Ω → WithTop ℝ≥0} {χ : ∀ j, Ω → K j}
  {η ζ : ∀ j, Ω → Measure (ℝ≥0 × K j)}
  {Y : ∀ j, ℝ≥0 → Ω → K j → S j} {μ : ∀ j, Ω → Measure (S j)}

set_option linter.unusedSectionVars false in
/-- At each fixed `ω`, the centered indicator of a transformed mark is bounded by `1`. -/
lemma abs_valueIndicator_sub_real_le_one
    (j : J) (ω : Ω) (hμprob : IsProbabilityMeasure (μ j ω))
    (B : ∀ i, Set (S i)) :
    |valueIndicator Y τ χ B j ω - (μ j ω).real (B j)| ≤ 1 := by
  classical
  have hm : 0 ≤ (μ j ω).real (B j) ∧ (μ j ω).real (B j) ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hval : valueIndicator Y τ χ B j ω = (if valueAtPair (Y j) (τ j) (χ j) ω ∈ B j then (1 : ℝ) else 0) := by
    simp only [valueIndicator, Set.indicator]
  rw [hval, abs_le]
  by_cases h : valueAtPair (Y j) (τ j) (χ j) ω ∈ B j <;> simp [h] <;>
    linarith [hm.1, hm.2]

/-- [kallenberg2021], proof of Proposition 19.15: localization of the mixed characteristic function
against products of centered indicators, by a change of measure with a bounded positive density. -/
theorem integral_indicator_theta_exp_terminal_prod_eq_zero
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j))
    (hJ : ∀ t i, IsStochasticIntegral 𝓕 P (fun r ω ↦ M r ω i) (U t i) (Jst t i))
    (hJlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ ∑ i : Fin d, Jst t i u ω) atTop (𝓝 (X t ω)))
    (hρ0 : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hρ : ∀ s t, ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i : Fin d, ∑ j : Fin d,
        finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω)
      atTop (𝓝 (ρ s t ω)))
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (Kf : Finset T) (c : T → ℝ)
    (θ : ℂ →L[ℝ] ℝ) (hθn : ‖θ‖ ≤ 1) (hθa : θ (1 : ℂ) = 0 ∨ θ (1 : ℂ) = 1)
    (L : ℝ≥0)
    (I : Finset J) (hI : I.Nonempty) (B : ∀ j, Set (S j)) (hB : ∀ j, MeasurableSet (B j))
    {Z : Ω → ℝ} (hZ : Measurable[𝓕 0] Z) {C : ℝ} (hC0 : 0 ≤ C) (hZC : ∀ᵐ ω ∂P, |Z ω| ≤ C) :
    ∫ ω, (truncationEvent (linCombCovLimit ρ Kf c) L).indicator (fun _ : Ω => (1 : ℝ)) ω *
      θ (Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ) +
        (linCombCovLimit ρ Kf c ω : ℂ) / 2)) * Z ω *
      (∏ j ∈ I, (valueIndicator Y τ χ B j ω - (μ j ω).real (B j))) ∂P = 0 := by
  classical
  -- the linear combination and its properties
  obtain ⟨hN_lm, hN0, hNlim, hWcov, hqmeas, hWlim, hWle, hqnonneg⟩ :=
    linearCombination_properties (Jst := Jst) h𝓕 hQ hJ hJlim hρ0 hρ Kf c
  -- measurability of the terminal value
  have hXmeas : ∀ t, Measurable (X t) := fun t =>
    measurable_terminal_of_isStochasticIntegral (𝓕 := 𝓕) (P := P) h𝓕
      (ι := Fin d) (M := fun i r ω ↦ M r ω i) (U := fun i ↦ U t i)
      (Jst := Jst t) (x := X t) (hJ t) (hJlim t)
  have hNinf_meas : Measurable (linCombTerminal X Kf c) := by
    unfold linCombTerminal
    exact Finset.measurable_fun_sum Kf fun t _ =>
      (hXmeas t).const_mul (c t)
  -- truncated density
  obtain ⟨D, Dinf, Qm, hDmart, hDbdd, hDcont, hDlim, hDint, hDinf_meas, hDinf_bdd, hQeq,
    hQprob, hQabs, hPQ, h𝓕Q, hDinf_formula⟩ :=
    exists_truncated_density (𝓕 := 𝓕) (P := P) (N := linCombProc Jst Kf c)
      (W := linCombCov U Q Kf c) (q := linCombCovLimit ρ Kf c)
      (Ninf := linCombTerminal X Kf c) hN_lm hN0 hNlim hWcov hWle hWlim hqmeas hqnonneg
      hNinf_meas θ hθn hθa h𝓕 L
  let cpos : ℝ := 1 / (Real.exp ((L : ℝ) / 2) + 2)
  have hcpos : 0 < cpos := by simp [cpos]; positivity
  have hDlower : ∀ᵐ ω ∂P, ∀ t, cpos ≤ D t ω := by
    filter_upwards [hDbdd] with ω hω t
    exact (hω t).1
  have hDupper : ∀ᵐ ω ∂P, ∀ t, D t ω ≤ (2 : ℝ) := by
    filter_upwards [hDbdd] with ω hω t
    exact (hω t).2
  -- the compensator remains a compensator under Q
  have hηQ : ∀ j, IsCompensatorMeasure 𝓕 Qm (singlePointMeasure (τ j) (χ j)) (η j) := by
    intro j
    refine isCompensatorMeasure_withDensity_of_continuous (h𝓕 := h𝓕) (D := D) hDmart
      hcpos hDlower hDupper hDcont hDlim hDint hQeq ?_ (hη j)
    exact Kallenberg.Internal.Discounted.isLocallyIntegrableMeasure_singlePointMeasure
  have hζQ : ∀ j, IsDiscountedCompensator 𝓕 Qm (τ j) (η j) (ζ j) := fun j =>
    isDiscountedCompensator_of_absolutelyContinuous hQabs (hζ j)
  have hfinQ : ∀ j, ∀ᵐ ω ∂Qm, τ j ω < ⊤ := fun j => hQabs.ae_le (hfin j)
  have horthQ : IsOrthogonalTimes Qm τ fun j ω ↦ (η j ω).fst :=
    isOrthogonalTimes_of_absolutelyContinuous hQabs horth
  have hμ1Q : ∀ j, ∀ᵐ ω ∂Qm, IsProbabilityMeasure (μ j ω) := fun j => hQabs.ae_le (hμ1 j)
  have hleQ : ∀ j, ∀ᵐ ω ∂Qm, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω :=
    fun j => hQabs.ae_le (hle j)
  have hZCQ : ∀ᵐ ω ∂Qm, |Z ω| ≤ C := hQabs.ae_le hZC
  -- the product formula under P and under Q
  let v : ∀ j, Ω → ℝ := fun j ω => valueIndicator Y τ χ B j ω - (μ j ω).real (B j)
  have hPprod := integrable_integral_mul_prod_centered_eq_zero (h𝓕 := h𝓕) (hη := hη)
    (hζ := hζ) (hfin := hfin) (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1)
    (hle := hle) (T := I) (hT := hI) (B := B) (hB := hB) (Z := Z) (hZ := hZ)
    (hC0 := hC0) (hZC := hZC)
  have : IsProbabilityMeasure Qm := hQprob
  have hQprod := integrable_integral_mul_prod_centered_eq_zero (h𝓕 := h𝓕Q) (hη := hηQ)
    (hζ := hζQ) (hfin := hfinQ) (horth := horthQ) (hY := hY) (hμ := hμ) (hμ1 := hμ1Q)
    (hle := hleQ) (T := I) (hT := hI) (B := B) (hB := hB) (Z := Z) (hZ := hZ)
    (hC0 := hC0) (hZC := hZCQ)
  -- rewrite the Q integral as a P integral with density Dinf
  have hDinf_nonneg : ∀ᵐ ω ∂P, 0 ≤ Dinf ω := by
    filter_upwards [hDinf_bdd] with ω hω
    exact le_trans (by positivity) hω.1
  have hdens_meas : Measurable (fun ω => ENNReal.ofReal (Dinf ω)) :=
    ENNReal.measurable_ofReal.comp hDinf_meas
  have hdens_lt : ∀ᵐ ω ∂P, ENNReal.ofReal (Dinf ω) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have htoReal : ∀ᵐ ω ∂P, (ENNReal.ofReal (Dinf ω)).toReal = Dinf ω := by
    filter_upwards [hDinf_nonneg] with ω hω
    exact ENNReal.toReal_ofReal hω
  have hQint : ∫ ω, Z ω * (∏ j ∈ I, v j ω) ∂Qm =
      ∫ ω, Dinf ω * (Z ω * ∏ j ∈ I, v j ω) ∂P := by
    rw [hQeq, integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
    exact integral_congr_ae (htoReal.mono fun ω hω => by simp [hω, smul_eq_mul])
  have hQ0 : ∫ ω, Dinf ω * (Z ω * ∏ j ∈ I, v j ω) ∂P = 0 :=
    hQint.symm.trans hQprod.2
  -- identify Dinf and cancel the constant term
  let CL : ℝ := truncCL L
  let G : Set Ω := truncationEvent (linCombCovLimit ρ Kf c) L
  let c0 : ℝ := truncC0 P (linCombCovLimit ρ Kf c) θ L
  have hCLpos : 0 < CL := by simp [CL, truncCL]; positivity
  have hGmeas0 : MeasurableSet[𝓕 0] G := hqmeas (measurableSet_Iic)
  have hCG : 0 ≤ P.real G ∧ P.real G ≤ 1 := by exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have ha0 : 0 ≤ θ (1 : ℂ) := by rcases hθa with h | h <;> simp [h]
  have ha1 : θ (1 : ℂ) ≤ 1 := by rcases hθa with h | h <;> simp [h]
  have hc0_pos : 0 < c0 := by
    have h1 : 0 ≤ θ (1 : ℂ) * P.real G := mul_nonneg ha0 hCG.1
    have h2 : 0 < truncCL L := by simp [truncCL]; positivity
    simp only [c0, truncC0]
    linarith
  let Pv : Ω → ℝ := fun ω => Z ω * ∏ j ∈ I, v j ω
  let Gv : Ω → ℝ := fun ω => G.indicator (fun _ : Ω => (1 : ℝ)) ω *
    θ (Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ) +
      (linCombCovLimit ρ Kf c ω : ℂ) / 2)) * Pv ω
  have hPv_int : Integrable Pv P := by simpa [Pv, v] using hPprod.1
  have hGv_int : Integrable Gv P := by
    have hqamb : Measurable (linCombCovLimit ρ Kf c) := hqmeas.mono (𝓕.le 0) le_rfl
    have hEinf_meas : Measurable (fun ω => Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ) +
        (linCombCovLimit ρ Kf c ω : ℂ) / 2)) := by
      refine Complex.continuous_exp.measurable.comp ?_
      refine Measurable.add ?_ ?_
      · exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp hNinf_meas)
      · exact ((Complex.continuous_ofReal.measurable.comp hqamb).div_const 2)
    have hθEinf_meas : Measurable (fun ω => θ (Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ) +
        (linCombCovLimit ρ Kf c ω : ℂ) / 2))) :=
      θ.continuous.measurable.comp hEinf_meas
    have hv_meas : ∀ j, Measurable (v j) := by
      intro j
      have hvj : valueIndicator Y τ χ B j = fun ω => (B j).indicator (fun _ : S j => (1 : ℝ))
          (valueAtPair (Y j) (τ j) (χ j) ω) := rfl
      have h1 : Measurable (valueIndicator Y τ χ B j) := by
        rw [hvj]
        exact measurable_valueIndicator h𝓕 j (hη j) (hfin j) (hY j) (hB j)
      have h2 : Measurable (fun ω => (μ j ω).real (B j)) :=
        (measurable_measureReal_zero (S₀ := S j) (hμ j) (hB j)).mono (𝓕.le 0) le_rfl
      exact h1.sub h2
    have hPv_meas : Measurable Pv := by
      refine hZ.mono (𝓕.le 0) le_rfl |>.mul ?_
      exact Finset.measurable_fun_prod _ fun j _ => hv_meas j
    have hGmeas : MeasurableSet G := (𝓕.le 0) G hGmeas0
    have hGv_meas : Measurable Gv := by
      refine ((measurable_const.indicator hGmeas).mul hθEinf_meas).mul hPv_meas
    have hvb : ∀ᵐ ω ∂P, ∀ j ∈ I, |v j ω| ≤ 1 :=
      (Finset.eventually_all I).2 fun j _ => by
        filter_upwards [hμ1 j] with ω hp
        exact abs_valueIndicator_sub_real_le_one (Y := Y) (τ := τ) (χ := χ) (μ := μ)
          (B := B) j ω hp
    have hbound : ∀ᵐ ω ∂P, |Gv ω| ≤ C * Real.exp ((L : ℝ) / 2) := by
      filter_upwards [hZC, hvb, hqnonneg] with ω hZCω hvbω hqnn
      by_cases hω : ω ∈ G
      · have hqL : linCombCovLimit ρ Kf c ω ≤ (L : ℝ) := hω
        have hprod_le : |∏ j ∈ I, v j ω| ≤ 1 := by
          calc |∏ j ∈ I, v j ω| = ∏ j ∈ I, |v j ω| := Finset.abs_prod _ _
            _ ≤ 1 := Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => hvbω j ‹_›)
        have hθb : |θ (Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ) +
            (linCombCovLimit ρ Kf c ω : ℂ) / 2))| ≤ Real.exp ((L : ℝ) / 2) := by
          refine (abs_exp_terminal_clm_le θ hθn (linCombTerminal X Kf c ω)
            (linCombCovLimit ρ Kf c ω)).trans ?_
          exact Real.exp_le_exp.mpr (by linarith)
        have hPvabs : |Pv ω| ≤ C := by
          calc |Pv ω| = |Z ω| * |∏ j ∈ I, v j ω| := by simp [Pv, abs_mul]
            _ ≤ C * 1 := mul_le_mul hZCω hprod_le (abs_nonneg _) hC0
            _ = C := by ring
        calc |Gv ω| = |G.indicator (fun _ : Ω => (1 : ℝ)) ω| *
              |θ (Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ) +
                (linCombCovLimit ρ Kf c ω : ℂ) / 2))| * |Pv ω| := by
                simp [Gv, abs_mul]
          _ = 1 * |θ (Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ) +
                (linCombCovLimit ρ Kf c ω : ℂ) / 2))| * |Pv ω| := by
                simp [Set.indicator, hω]
          _ ≤ 1 * Real.exp ((L : ℝ) / 2) * C := by
                gcongr
          _ = C * Real.exp ((L : ℝ) / 2) := by ring
      · have hzero : G.indicator (fun _ : Ω => (1 : ℝ)) ω = 0 := by
          simpa using Set.indicator_of_notMem hω (fun _ : Ω => (1 : ℝ))
        simp only [Gv, hzero, zero_mul, abs_zero]
        positivity
    exact Integrable.of_bound hGv_meas.aestronglyMeasurable (C * Real.exp ((L : ℝ) / 2)) hbound
  -- rewrite Dinf * Pv as c0⁻¹ * (CL * Pv + Gv)
  have hDinfPv : ∀ ω, Dinf ω * Pv ω = c0⁻¹ * (CL * Pv ω + Gv ω) := by
    intro ω
    rw [hDinf_formula ω]
    unfold Gv CL G c0
    simp only [truncCL, truncC0, truncationEvent]
    ring
  have hsum_int : Integrable (fun ω => CL * Pv ω + Gv ω) P :=
    (hPv_int.const_mul CL).add hGv_int
  have hDint_eq : ∫ ω, Dinf ω * Pv ω ∂P = c0⁻¹ * ∫ ω, (CL * Pv ω + Gv ω) ∂P := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hDinfPv), integral_const_mul]
  have hzero_sum : ∫ ω, (CL * Pv ω + Gv ω) ∂P = 0 := by
    have hmul : c0⁻¹ * ∫ ω, (CL * Pv ω + Gv ω) ∂P = 0 := by
      rw [← hDint_eq, hQ0]
    exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero (ne_of_gt hc0_pos))
  have hGv_zero : ∫ ω, Gv ω ∂P = 0 := by
    have hcalc := integral_add (hPv_int.const_mul CL) hGv_int
    have hCL0 : ∫ ω, CL * Pv ω ∂P = 0 := by
      rw [integral_const_mul]
      have hPv0 : ∫ ω, Pv ω ∂P = 0 := by simpa [Pv, v] using hPprod.2
      rw [hPv0, mul_zero]
    linarith
  simpa [Gv, Pv, v, G, mul_assoc, mul_left_comm, mul_comm] using hGv_zero

end Localization

end Kallenberg.Internal.BrownianCalculus
