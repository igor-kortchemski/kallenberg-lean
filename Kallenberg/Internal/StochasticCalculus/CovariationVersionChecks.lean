/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationConstruction
public import Kallenberg.Internal.StochasticCalculus.StepProcessChecks
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales
public import Kallenberg.Internal.Compensator.DefinitionChecks

/-! # Auxiliary results

Checks of the chosen covariation, of the class L(M), and uniqueness of the canonical decomposition.

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.CovariationChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Path measures and finite-variation integrals -/

section Paths

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Indistinguishable processes have almost surely the same path measures, the same variation
measures, and the same finite-variation integral for every integrand. -/
theorem pathMeasure_congr_of_indistinguishable {X Y : ℝ≥0 → Ω → ℝ} (hXY : Indistinguishable P X Y) :
    (∀ᵐ ω ∂P, pathMeasure (fun t ↦ X t ω) = pathMeasure (fun t ↦ Y t ω)) ∧
      (∀ᵐ ω ∂P, pathVariationMeasure (fun t ↦ X t ω) = pathVariationMeasure (fun t ↦ Y t ω)) ∧
      ∀ V : ℝ≥0 → Ω → ℝ, ∀ᵐ ω ∂P, ∀ t,
        finiteVariationIntegral V X t ω = finiteVariationIntegral V Y t ω := by
  have hpath : ∀ᵐ ω ∂P, (fun t ↦ X t ω) = fun t ↦ Y t ω := by
    filter_upwards [hXY] with ω hω
    exact funext hω
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hpath] with ω hω
    rw [hω]
  · filter_upwards [hpath] with ω hω
    simp only [pathVariationMeasure]
    rw [show pathVariation (fun t ↦ X t ω) = pathVariation (fun t ↦ Y t ω) from by rw [hω]]
  · intro V
    filter_upwards [hpath] with ω hω t
    simp only [finiteVariationIntegral]
    rw [hω]

end Paths

/-! ### The chosen quadratic variation -/

section Covariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Check of `covariation`: for continuous local martingales the chosen version is a covariation,
and every covariation is indistinguishable from it. -/
theorem isCovariation_covariation (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) :
    IsCovariation 𝓕 P M N (covariation 𝓕 P M N) ∧
      ∀ V, IsCovariation 𝓕 P M N V → Indistinguishable P V (covariation 𝓕 P M N) := by
  have h := exists_isCovariation h𝓕 hM hN
  have hchosen : IsCovariation 𝓕 P M N (covariation 𝓕 P M N) := by
    simpa [covariation, dite_eq_left h] using h.choose_spec.1
  refine ⟨hchosen, fun V hV ↦ ?_⟩
  exact isCovariation_unique h𝓕 hM hN hV hchosen

/-- For a continuous local martingale, the chosen quadratic variation `[M] = [M, M]` has almost
surely nondecreasing paths. -/
theorem ae_monotone_covariation (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ covariation 𝓕 P M M t ω := by
  have hchosen : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) := by
    exact (isCovariation_covariation h𝓕 hM hM).1
  exact (isCovariation_self_monotone h𝓕 hM).1 _ hchosen

/-- Changing the path measure of the integrator when the two paths are equal does not change
`increasingIntegral`. -/
private lemma increasingIntegral_congr_value {W : ℝ≥0 → Ω → ℝ≥0∞} {A B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : ∀ t, A t ω = B t ω) (t : ℝ≥0) :
    increasingIntegral W A t ω = increasingIntegral W B t ω := by
  simp only [increasingIntegral]
  rw [show (fun s ↦ A s ω) = fun s ↦ B s ω from funext h]

/-- A progressive process that is almost surely bounded on every finite interval `[0, t]` belongs to
`L(M)`. -/
theorem isMartingaleIntegrand_of_bounded (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsStronglyProgressive 𝓕 V)
    (hb : ∀ᵐ ω ∂P, ∀ t, ∃ C : ℝ, ∀ s ≤ t, |V s ω| ≤ C) :
    IsMartingaleIntegrand 𝓕 P M V := by
  refine ⟨hV, ?_⟩
  filter_upwards [ae_monotone_covariation h𝓕 hM, hb] with ω hmono hbω
  intro t
  obtain ⟨C, hC⟩ := hbω t
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  let K : ℝ≥0∞ := (ENNReal.ofReal C') ^ 2
  have hK : K < ∞ := ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  let A : ℝ≥0 → ℝ := fun s ↦ covariation 𝓕 P M M s ω
  have hAmono : Monotone A := hmono
  have hAcont : Continuous A := (covariation_regular M M ω).1
  have hmeasure : pathMeasure A (Set.Ioc 0 t) < ∞ := by
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hAmono hAcont.isRightContinuous).1 0 t]
    exact ENNReal.ofReal_lt_top
  have hbound : ∀ s ∈ Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ≤ K := by
    intro s hs
    have hsle : s ≤ t := hs.2
    have hVs : |V s ω| ≤ C' := (hC s hsle).trans (le_max_left C 0)
    calc ‖V s ω‖ₑ ^ 2 = (ENNReal.ofReal |V s ω|) ^ 2 := by rw [Real.enorm_eq_ofReal_abs]
      _ ≤ (ENNReal.ofReal C') ^ 2 :=
        pow_le_pow_left₀ (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal |V s ω| from zero_le) (ENNReal.ofReal_le_ofReal hVs) 2
  calc increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (covariation 𝓕 P M M) t ω
      = ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂pathMeasure A := rfl
    _ ≤ ∫⁻ s in Set.Ioc 0 t, K ∂pathMeasure A :=
        setLIntegral_mono measurable_const hbound
    _ = K * pathMeasure A (Set.Ioc 0 t) := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top hK hmeasure

/-- For indistinguishable continuous local martingales, the notion of integrand in `L(M)` is
unchanged. -/
theorem IsMartingaleIntegrand.congr_integrator (h𝓕 : 𝓕.IsCompleteFor P) {M M' V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hMM' : Indistinguishable P M M')
    (h : IsMartingaleIntegrand 𝓕 P M V) : IsMartingaleIntegrand 𝓕 P M' V := by
  have hM' : IsContinuousLocalMartingale 𝓕 P M' := IsContinuousLocalMartingale.congr h𝓕 hM hMM'
  have hchosen : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hchosen' : IsCovariation 𝓕 P M' M' (covariation 𝓕 P M' M') :=
    (isCovariation_covariation h𝓕 hM' hM').1
  have hcongr : IsCovariation 𝓕 P M' M' (covariation 𝓕 P M M) :=
    IsCovariation.congr h𝓕 hchosen hMM' hMM' (.of_forall fun _ _ ↦ rfl)
  have hcov : Indistinguishable P (covariation 𝓕 P M M) (covariation 𝓕 P M' M') :=
    isCovariation_unique h𝓕 hM' hM' hcongr hchosen'
  refine ⟨h.isStronglyProgressive, ?_⟩
  filter_upwards [h.lt_top, hcov] with ω hlt hω t
  rw [← increasingIntegral_congr_value (A := covariation 𝓕 P M M) (B := covariation 𝓕 P M' M') hω t]
  exact hlt t

end Covariation

/-! ### Canonical decompositions of continuous semi-martingales -/

section Decomposition

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A continuous semi-martingale has almost surely continuous paths. -/
theorem IsContinuousSemimartingaleDecomposition.continuous {X M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
  filter_upwards [h.isContinuousLocalMartingale.continuous, h.continuous_variation,
    h.indistinguishable] with ω hM hA hX
  have hf : (fun t ↦ X t ω) = fun t ↦ M t ω + A t ω := funext hX
  rw [hf]
  exact hM.add hA

/-- For a complete filtration, the canonical decomposition relation is preserved under changing each
process to an indistinguishable version. -/
theorem IsContinuousSemimartingaleDecomposition.congr (h𝓕 : 𝓕.IsCompleteFor P)
    {X M A X' M' A' : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hX : Indistinguishable P X X') (hM : Indistinguishable P M M') (hA : Indistinguishable P A A') :
    IsContinuousSemimartingaleDecomposition 𝓕 P X' M' A' where
  adapted := (stronglyAdapted_of_indistinguishable h𝓕 h.adapted.stronglyAdapted hX).adapted
  isContinuousLocalMartingale := IsContinuousLocalMartingale.congr h𝓕 h.isContinuousLocalMartingale hM
  adapted_variation :=
    (stronglyAdapted_of_indistinguishable h𝓕 h.adapted_variation.stronglyAdapted hA).adapted
  continuous_variation := by
    filter_upwards [h.continuous_variation, hA] with ω hc hω
    rw [show (fun t ↦ A' t ω) = fun t ↦ A t ω from funext fun t ↦ (hω t).symm]
    exact hc
  zero_variation := by
    filter_upwards [h.zero_variation, hA] with ω h0 hω
    rw [← hω 0, h0]
  hasLocallyFiniteVariation := by
    filter_upwards [h.hasLocallyFiniteVariation, hA] with ω hv hω
    rw [show (fun t ↦ A' t ω) = fun t ↦ A t ω from funext fun t ↦ (hω t).symm]
    exact hv
  indistinguishable := by
    filter_upwards [h.indistinguishable, hX, hM, hA] with ω hXA hXω hMω hAω t
    calc X' t ω = X t ω := (hXω t).symm
      _ = M t ω + A t ω := hXA t
      _ = M' t ω + A' t ω := by rw [hMω t, hAω t]

/-- The sum of two canonical decompositions is a canonical decomposition. -/
theorem IsContinuousSemimartingaleDecomposition.add [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X M A X' M' A' : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (h' : IsContinuousSemimartingaleDecomposition 𝓕 P X' M' A') :
    IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X t ω + X' t ω)
      (fun t ω ↦ M t ω + M' t ω) (fun t ω ↦ A t ω + A' t ω) where
  adapted := h.adapted.add h'.adapted
  isContinuousLocalMartingale :=
    IsContinuousLocalMartingale.add h𝓕 h.isContinuousLocalMartingale h'.isContinuousLocalMartingale
  adapted_variation := h.adapted_variation.add h'.adapted_variation
  continuous_variation := by
    filter_upwards [h.continuous_variation, h'.continuous_variation] with ω h1 h2
    exact h1.add h2
  zero_variation := by
    filter_upwards [h.zero_variation, h'.zero_variation] with ω h1 h2
    simp [h1, h2]
  hasLocallyFiniteVariation :=
    hasLocallyFiniteVariation_add h.hasLocallyFiniteVariation h'.hasLocallyFiniteVariation
  indistinguishable := by
    filter_upwards [h.indistinguishable, h'.indistinguishable] with ω h1 h2 t
    rw [h1 t, h2 t]
    ring

/-- A constant multiple of a canonical decomposition is a canonical decomposition. -/
theorem IsContinuousSemimartingaleDecomposition.const_mul (c : ℝ) {X M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) :
    IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * M t ω)
      (fun t ω ↦ c * A t ω) where
  adapted := fun t ↦ (h.adapted t).const_mul c
  isContinuousLocalMartingale :=
    IsContinuousLocalMartingale.const_mul h.isContinuousLocalMartingale c
  adapted_variation := fun t ↦ (h.adapted_variation t).const_mul c
  continuous_variation := by
    filter_upwards [h.continuous_variation] with ω hc
    exact continuous_const.mul hc
  zero_variation := by
    filter_upwards [h.zero_variation] with ω h0
    simp [h0]
  hasLocallyFiniteVariation := hasLocallyFiniteVariation_const_mul h.hasLocallyFiniteVariation c
  indistinguishable := by
    filter_upwards [h.indistinguishable] with ω h1 t
    rw [h1 t]
    ring

end Decomposition

/-! ### Checks of the chosen covariation, of `L(M)` and of uniqueness -/

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Check of `IsMartingaleIntegrand`: the class `L(M)` does not depend on the version of `[M]`, and
it contains all step processes. -/
theorem isMartingaleIntegrand_iff_and_stepProcess (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hQ : IsCovariation 𝓕 P M M Q) :
    (∀ V : ℝ≥0 → Ω → ℝ, IsMartingaleIntegrand 𝓕 P M V ↔ IsStronglyProgressive 𝓕 V ∧
      ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞) ∧
      ∀ V : StepProcess 𝓕, IsMartingaleIntegrand 𝓕 P M V.toProcess := by
  have hchosen : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hQind : Indistinguishable P Q (covariation 𝓕 P M M) :=
    isCovariation_unique h𝓕 hM hM hQ hchosen
  refine ⟨fun V ↦ ?_, fun V ↦ ?_⟩
  · have heq : ∀ᵐ ω ∂P, ∀ t,
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω =
          increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (covariation 𝓕 P M M) t ω := by
      filter_upwards [hQind] with ω hω t
      exact increasingIntegral_congr_value hω t
    constructor
    · intro h
      refine ⟨h.isStronglyProgressive, ?_⟩
      filter_upwards [h.lt_top, heq] with ω hlt hω t
      rw [hω t]
      exact hlt t
    · rintro ⟨hprog, hlt⟩
      exact ⟨hprog, by
        filter_upwards [hlt, heq] with ω hω hω' t
        rw [← hω' t]
        exact hω t⟩
  · refine isMartingaleIntegrand_of_bounded h𝓕 hM ?_ ?_
    · exact (stepProcess_isStronglyPredictable_and_zero V).1.isStronglyProgressive
    · refine .of_forall fun ω t ↦ ⟨∑ k, |V.coeff k ω|, fun s _ ↦ ?_⟩
      simp only [StepProcess.toProcess]
      calc |∑ k, ({x | V.time k.castSucc x < (s : WithTop ℝ≥0) ∧
              (s : WithTop ℝ≥0) ≤ V.time k.succ x}.indicator (V.coeff k)) ω|
          ≤ ∑ k, |({x | V.time k.castSucc x < (s : WithTop ℝ≥0) ∧
              (s : WithTop ℝ≥0) ≤ V.time k.succ x}.indicator (V.coeff k)) ω| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, |V.coeff k ω| := Finset.sum_le_sum fun k _ ↦ by
            by_cases h : V.time k.castSucc ω < (s : WithTop ℝ≥0) ∧
                (s : WithTop ℝ≥0) ≤ V.time k.succ ω
            · rw [Set.indicator_of_mem (show ω ∈ {x | V.time k.castSucc x < (s : WithTop ℝ≥0) ∧
                (s : WithTop ℝ≥0) ≤ V.time k.succ x} from h)]
            · rw [Set.indicator_of_notMem (show ω ∉ {x | V.time k.castSucc x < (s : WithTop ℝ≥0) ∧
                (s : WithTop ℝ≥0) ≤ V.time k.succ x} from h), abs_zero]
              exact abs_nonneg _

/-- [kallenberg2021], before Corollary 18.13: the canonical decomposition of a continuous
semi-martingale is almost surely unique. -/
theorem isContinuousSemimartingaleDecomposition_unique (h𝓕 : 𝓕.IsCompleteFor P) {X M A M' A' : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (h' : IsContinuousSemimartingaleDecomposition 𝓕 P X M' A') :
    Indistinguishable P M M' ∧ Indistinguishable P A A' := by
  have hdiff : Indistinguishable P (fun t ω ↦ M t ω - M' t ω) (fun t ω ↦ A' t ω - A t ω) := by
    filter_upwards [h.indistinguishable, h'.indistinguishable] with ω hω hω' t
    have h1 := hω t
    have h2 := hω' t
    linarith
  have hDvar : HasLocallyFiniteVariation P (fun t ω ↦ M t ω - M' t ω) := by
    filter_upwards [hdiff, hasLocallyFiniteVariation_sub h'.hasLocallyFiniteVariation
      h.hasLocallyFiniteVariation] with ω hω hv
    rw [show (fun t ↦ M t ω - M' t ω) = fun t ↦ A' t ω - A t ω from funext hω]
    exact hv
  have hDmart : IsLocalMartingale 𝓕 P (fun t ω ↦ M t ω - M' t ω) :=
    IsLocalMartingale.sub h𝓕 h.isContinuousLocalMartingale.toIsLocalMartingale
      h'.isContinuousLocalMartingale.toIsLocalMartingale
      (h.isContinuousLocalMartingale.continuous.mono fun ω hω ↦ hω.isRightContinuous)
      (h'.isContinuousLocalMartingale.continuous.mono fun ω hω ↦ hω.isRightContinuous)
  have hDcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω - M' t ω := by
    filter_upwards [h.isContinuousLocalMartingale.continuous,
      h'.isContinuousLocalMartingale.continuous] with ω h1 h2
    exact h1.sub h2
  have hD0 : ∀ᵐ ω ∂P, M 0 ω - M' 0 ω = 0 := by
    filter_upwards [hdiff, h.zero_variation, h'.zero_variation] with ω hω hA hA'
    rw [hω 0, hA', hA, sub_self]
  have hzero := ae_eq_zero_of_isLocalMartingale_of_finiteVariation h𝓕 hDmart hDcont hD0 hDvar
  have hMM' : Indistinguishable P M M' := by
    filter_upwards [hzero] with ω hω t
    exact sub_eq_zero.1 (hω t)
  refine ⟨hMM', ?_⟩
  filter_upwards [h.indistinguishable, h'.indistinguishable, hMM'] with ω hω hω' hMMω t
  have h1 := hω t
  have h2 := hω' t
  have h3 := hMMω t
  linarith

end Checks

end Kallenberg.Internal.StochasticCalculus
