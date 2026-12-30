/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.StochasticEquations.Definitions
import Kallenberg.OneDimensionalDiffusions.Definitions
import Kallenberg.Internal.Feller.SmoothCompactSupport
import Kallenberg.Internal.PotentialTheory.SpaceTimeRegularity
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
import Kallenberg.Internal.StochasticEquations.SolutionSecondOrderOperator
import Kallenberg.StochasticCalculus.DefinitionsIntegral
import Kallenberg.Internal.OneDimensionalDiffusions.ForwardClock
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Internal.OneDimensionalDiffusions.LawCriterion
-- `import all` for the private `constantWeakSolutionLaw`
import all Kallenberg.Internal.OneDimensionalDiffusions.LawCriterion

/-! # Auxiliary results: A stationary cutoff with two weak solution laws

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.CauchyUniqueness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory.IsolatedZero

private noncomputable def sigma : ℝ → ℝ :=
  (Set.Ioo (-1 : ℝ) 1 \ {0}).indicator fun _ ↦ (1 : ℝ)

private lemma measurable_sigma : Measurable sigma := by
  unfold sigma
  exact measurable_const.indicator (measurableSet_Ioo.diff (measurableSet_singleton 0))

private lemma abs_sigma_le_one (x : ℝ) : |sigma x| ≤ 1 := by
  unfold sigma
  by_cases hx : x ∈ (Set.Ioo (-1 : ℝ) 1 \ {0})
  · rw [Set.indicator_of_mem hx]
    norm_num
  · rw [Set.indicator_of_notMem hx]
    norm_num

private lemma sigma_zero : sigma 0 = 0 := by
  unfold sigma
  rw [Set.indicator_of_notMem]
  simp

private lemma sigma_eq_zero_of_notMem_Ioo {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) : sigma x = 0 := by
  unfold sigma
  rw [Set.indicator_of_notMem]
  exact fun h => hx h.1

private lemma sigma_eq_one_of_mem {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hx0 : x ≠ 0) : sigma x = 1 := by
  unfold sigma
  have hxS : x ∈ Set.Ioo (-1 : ℝ) 1 \ {0} := by
    refine ⟨hx, ?_⟩
    simpa using hx0
  rw [Set.indicator_of_mem hxS]

private lemma reciprocalSquareMeasure_Ioo_lt_top :
    reciprocalSquareMeasure sigma (Set.Ioo (-1 : ℝ) 1) < ∞ := by
  unfold reciprocalSquareMeasure
  rw [withDensity_apply _ measurableSet_Ioo]
  have hae : (fun y : ℝ ↦ (‖sigma y‖ₑ ^ 2)⁻¹)
      =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) (0 : ℝ))] with y hyU hy0
    rw [sigma_eq_one_of_mem hyU hy0]
    norm_num
  rw [lintegral_congr_ae hae, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private lemma not_mem_singularitySet_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    x ∉ (reciprocalSquareMeasure sigma).singularitySet := by
  intro hxS
  have hU : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have hinf : reciprocalSquareMeasure sigma (Set.Ioo (-1 : ℝ) 1) = ∞ := hxS _ hU
  exact reciprocalSquareMeasure_Ioo_lt_top.ne hinf

private lemma zero_not_mem_singularitySet :
    (0 : ℝ) ∉ (reciprocalSquareMeasure sigma).singularitySet :=
  not_mem_singularitySet_of_mem_Ioo ⟨by norm_num, by norm_num⟩

private lemma singularitySet_subset_sigma_zero :
    (reciprocalSquareMeasure sigma).singularitySet ⊆ {x | sigma x = 0} := by
  intro x hx
  by_cases hxU : x ∈ Set.Ioo (-1 : ℝ) 1
  · exact absurd hx (not_mem_singularitySet_of_mem_Ioo hxU)
  · exact sigma_eq_zero_of_notMem_Ioo hxU

private lemma partialDeriv_const (i : Fin 1) (a : ℝ) :
    partialDeriv i (fun _ : Fin 1 → ℝ ↦ a) = 0 := by
  funext x
  rw [partialDeriv, fderiv_const_apply]
  rfl

private lemma secondOrderOperator_const_one (A : Matrix (Fin 1) (Fin 1) ℝ) (x : Fin 1 → ℝ) :
    secondOrderOperator A 0 (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) x = 0 := by
  have h2 : ∀ i, partialDeriv i (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) x = 0 := by
    intro i
    exact congrFun (partialDeriv_const i 1) x
  have h1 : ∀ i j, partialDeriv i (partialDeriv j (fun _ : Fin 1 → ℝ ↦ (1 : ℝ))) x = 0 := by
    intro i j
    have hdj : partialDeriv j (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) = fun _ : Fin 1 → ℝ ↦ (0 : ℝ) :=
      partialDeriv_const j 1
    have h := congrArg (fun f => partialDeriv i f x) hdj
    simpa [partialDeriv_const i 0] using h
  simp [secondOrderOperator, h1, h2]

private lemma secondOrderOperator_sigma_eq_zero {f : (Fin 1 → ℝ) → ℝ}
    (hf : ∀ x : Fin 1 → ℝ, ‖x‖ < (2 : ℝ) → f =ᶠ[𝓝 x] 1) (x : Fin 1 → ℝ) :
    secondOrderOperator (Matrix.of fun _ _ ↦ sigma (x 0) ^ 2) 0 f x = 0 := by
  by_cases hxU : x 0 ∈ Set.Ioo (-1 : ℝ) 1
  · have hnorm_le : ‖x‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
      intro i
      have hi : i = 0 := Subsingleton.elim i 0
      rw [hi, Real.norm_eq_abs]
      exact (abs_lt.mpr hxU).le
    have hnorm_lt : ‖x‖ < (2 : ℝ) := by linarith
    have hnear : f =ᶠ[𝓝 x] (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) := hf x hnorm_lt
    rw [Kallenberg.Internal.StochasticEquations.secondOrderOperator_congr hnear]
    exact secondOrderOperator_const_one _ x
  · have hσ : sigma (x 0) = 0 := sigma_eq_zero_of_notMem_Ioo hxU
    simp [secondOrderOperator, hσ]

/-- Existence of a smooth nonzero cutoff giving a stationary bounded Cauchy solution to
an equation whose weak solution is not unique in law. -/
theorem exists_isCauchySolutionOn_and_not_uniquenessInLaw :
    ∃ σ : ℝ → ℝ, Measurable σ ∧ (∀ x, |σ x| ≤ 1) ∧ ∃ f ∈ smoothCompactSupport (Fin 1 → ℝ), f ≠ 0 ∧ ∃ u : ℝ → (Fin 1 → ℝ) → ℝ,
      (∃ C, ∀ t ∈ Set.Ici 0, ∀ x, |u t x| ≤ C) ∧
        IsCauchySolutionOn (fun g x ↦ secondOrderOperator (Matrix.of fun _ _ ↦ σ (x 0) ^ 2) 0 g x) 0 f u (Set.Ici 0) ∧
          ¬ UniquenessInLaw (scalarDiffusion σ) (scalarDrift 0) (Measure.dirac 0) := by
  obtain ⟨χ, hχnonneg, hχle, hχone⟩ :=
    Kallenberg.Internal.Feller.exists_smoothCompactSupport_ball_cutoff (E := Fin 1 → ℝ) 2
  let f : C₀(Fin 1 → ℝ, ℝ) := χ.1
  let u : ℝ → (Fin 1 → ℝ) → ℝ := fun _ x ↦ (f : (Fin 1 → ℝ) → ℝ) x
  have hf_mem : f ∈ smoothCompactSupport (Fin 1 → ℝ) := χ.2
  have hf2 : ContDiff ℝ 2 (f : (Fin 1 → ℝ) → ℝ) :=
    Kallenberg.Internal.StochasticEquations.contDiff_two_of_mem_smoothCompactSupport hf_mem
  have hf0 : (f : (Fin 1 → ℝ) → ℝ) 0 = 1 := by
    have h := (hχone 0 (by simp)).self_of_nhds
    simpa [f] using h
  have hf_ne : f ≠ 0 := by
    intro h
    rw [h] at hf0
    simp at hf0
  have hu_bounded : ∃ C, ∀ t ∈ Set.Ici (0 : ℝ), ∀ x, |u t x| ≤ C := by
    refine ⟨1, fun t _ x => ?_⟩
    have hx0 : (0 : ℝ) ≤ (f : (Fin 1 → ℝ) → ℝ) x := by
      simpa [f] using hχnonneg x
    have hx1 : (f : (Fin 1 → ℝ) → ℝ) x ≤ 1 := by
      simpa [f] using hχle x
    change |(f : (Fin 1 → ℝ) → ℝ) x| ≤ 1
    rw [abs_of_nonneg hx0]
    exact hx1
  have hu_c12 : ContDiffOneTwoOn u (Set.Ici (0 : ℝ)) := by
    have hcomp : ContDiff ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) ↦ (f : (Fin 1 → ℝ) → ℝ) p.2) :=
      hf2.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Fin 1 → ℝ) (n := 2))
    have hu2 : ContDiff ℝ 2 (Function.uncurry u) := by
      change ContDiff ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) ↦ (f : (Fin 1 → ℝ) → ℝ) p.2)
      exact hcomp
    exact Kallenberg.Internal.PotentialTheory.contDiffOneTwoOn_of_contDiff hu2 (uniqueDiffOn_Ici 0)
  have hoperator_zero : ∀ (t : ℝ) (x : Fin 1 → ℝ),
      secondOrderOperator (Matrix.of fun _ _ ↦ sigma (x 0) ^ 2) 0 (u t) x = 0 := by
    intro t x
    refine secondOrderOperator_sigma_eq_zero (f := u t) (fun y hy => ?_) x
    have hnear := hχone y hy
    simpa [u, f] using hnear
  have hu_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ x,
      HasDerivWithinAt (fun s ↦ u s x)
        (secondOrderOperator (Matrix.of fun _ _ ↦ sigma (x 0) ^ 2) 0 (u t) x - (0 : (Fin 1 → ℝ) → ℝ) x * u t x)
        (Set.Ici 0) t := by
    intro t _ x
    have h0 : HasDerivAt (fun s : ℝ ↦ u s x) 0 t := by
      simpa [u] using hasDerivAt_const t (u t x)
    have hz := hoperator_zero t x
    simpa [hz] using h0.hasDerivWithinAt
  have hcauchy : IsCauchySolutionOn
      (fun g x ↦ secondOrderOperator (Matrix.of fun _ _ ↦ sigma (x 0) ^ 2) 0 g x) 0 f u (Set.Ici 0) := by
    refine ⟨hu_c12, hu_deriv, fun x => ?_⟩
    rfl
  have hnotuniq : ¬ UniquenessInLaw (scalarDiffusion sigma) (scalarDrift 0)
      (Measure.dirac (0 : Fin 1 → ℝ)) := by
    intro huniq
    obtain ⟨W, hW⟩ := Kallenberg.Internal.LocalTime.exists_isRealBrownianFamily
    obtain ⟨Q1, hQ1weak, hQ1μ, hQ1zero⟩ :=
      Kallenberg.Internal.OneDimensionalDiffusions.ForwardClock.build measurable_sigma
        singularitySet_subset_sigma_zero hW (Measure.dirac (fun _ : Fin 1 ↦ (0 : ℝ)))
    have hQ1const : Q1 {z : C(ℝ≥0, Fin 1 → ℝ) | ∀ t : ℝ≥0, z t 0 = 0} = 0 :=
      hQ1zero 0 rfl zero_not_mem_singularitySet
    obtain ⟨Q2, hQ2weak, hQ2μ, hQ2const⟩ :=
      Kallenberg.Internal.OneDimensionalDiffusions.LawCriterion.constantWeakSolutionLaw (x := 0) measurable_sigma sigma_zero
    have heq : Q1 = Q2 := huniq Q1 Q2 hQ1weak hQ2weak hQ1μ hQ2μ
    rw [heq, hQ2const] at hQ1const
    exact one_ne_zero hQ1const
  refine ⟨sigma, measurable_sigma, abs_sigma_le_one, f, hf_mem, hf_ne, u, hu_bounded, hcauchy, ?_⟩
  exact hnotuniq

end Kallenberg.Internal.PotentialTheory.IsolatedZero

namespace Kallenberg.Internal.PotentialTheory

/-- A counterexample for the reading of [kallenberg2021], Theorem 34.2, in which existence for one
fixed initial datum suffices for uniqueness in law. There are a Borel function `σ` on `ℝ` with
`|σ| ≤ 1` and a smooth compactly supported function `f ≠ 0` for which the Cauchy problem
`∂u/∂t = ½ σ² u''`, `u(0, ·) = f` has a bounded solution of class `C^{1,2}` on `[0, ∞) × ℝ`, while
`dX = σ(X) dB` with `X_0 = 0` has no uniqueness in law. -/
theorem exists_isCauchySolutionOn_and_not_uniquenessInLaw :
    ∃ σ : ℝ → ℝ, Measurable σ ∧ (∀ x, |σ x| ≤ 1) ∧ ∃ f ∈ smoothCompactSupport (Fin 1 → ℝ), f ≠ 0 ∧ ∃ u : ℝ → (Fin 1 → ℝ) → ℝ,
      (∃ C, ∀ t ∈ Set.Ici 0, ∀ x, |u t x| ≤ C) ∧
        IsCauchySolutionOn (fun g x ↦ secondOrderOperator (Matrix.of fun _ _ ↦ σ (x 0) ^ 2) 0 g x) 0 f u (Set.Ici 0) ∧
          ¬ UniquenessInLaw (scalarDiffusion σ) (scalarDrift 0) (Measure.dirac 0) :=
  IsolatedZero.exists_isCauchySolutionOn_and_not_uniquenessInLaw

end Kallenberg.Internal.PotentialTheory
