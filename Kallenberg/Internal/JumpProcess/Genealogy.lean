/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.GenealogyAncestors
public import Kallenberg.Internal.JumpProcess.GenealogyPaths
public import Kallenberg.Internal.JumpProcess.GenealogyGeneratingFunctions
public import Kallenberg.Internal.JumpProcess.GenealogyPopulation

/-! # Auxiliary results ([kallenberg2021], 13.16 (iii))

Proofs of the statements of `Kallenberg.JumpProcess.BinarySplitting` on the genealogical tree, from
the generating function of the population (`integral_pow_treePop`). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}

/-- The generating function of the number of individuals alive at time `t`, for the law of the tree.
-/
theorem integral_pow_ncard_aliveAt (t : ℝ≥0) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw = 1 - (1 - x) / (1 + t * (1 - x)) :=
  integral_pow_treePop (ae_finite_born.mono fun _ h ↦ aliveAt_finite h) t hx

/-- [kallenberg2021], before Theorem 13.16: the population of the genealogical tree is the critical,
unit rate binary splitting process started from `1`. -/
theorem population_isBirthDeath (h : IsCriticalSplitting L D P) {μ : ℝ≥0 → Kernel ℕ ℕ}
    (hμ : HasRateKernel μ (splittingRate 1 1)) :
    (∀ᵐ ω ∂P, ∀ t, (aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t).Finite) ∧
      (∀ᵐ ω ∂P, population L D 0 ω = 1) ∧
      (∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ population L D t ω) ∧
      ∃ hm : ∀ t, Measurable (population L D t),
        HasTransitionKernels (population L D) (Filtration.induced _ hm) (fun s t ↦ μ (t - s)) P :=
  population_isBirthDeath_of_treePgf h hμ integral_pow_ncard_aliveAt

/-- [kallenberg2021], Theorem 13.16 (iii), with the initial value made explicit: in the genealogical
construction, let `Z_s^t` be the number of individuals alive at time `s ≤ t` with a descendant alive
at time `t`. For fixed `t`, almost surely `Z_0^t` is the indicator of survival, `{X_t > 0}`, and
`Z_t^t = X_t`; the paths `s ↦ Z_s^t` are non-decreasing and right-continuous on `[0, t]`. On
`[0, t]` the process is a Yule process with rate function `r ↦ (1 + t - r)⁻¹` per individual. This
means that it is Markov, for its induced filtration, with the transition kernels of the unit rate
Yule process taken at the time `∫_s^{s'} (1 + t - r)⁻¹ dr`. -/
theorem ancestorCount_isYule (h : IsCriticalSplitting L D P) {η : ℝ≥0 → Kernel ℕ ℕ}
    (hη : HasRateKernel η (splittingRate 1 0)) (t : ℝ≥0) :
    (∀ᵐ ω ∂P, (ancestorCount L D t 0 ω = if 0 < population L D t ω then 1 else 0) ∧
      ancestorCount L D t t ω = population L D t ω ∧
      (∀ s s', s ≤ s' → s' ≤ t → ancestorCount L D t s ω ≤ ancestorCount L D t s' ω) ∧
      ∀ s < t, ∀ᶠ s' in 𝓝[>] s, ancestorCount L D t s' ω = ancestorCount L D t s ω) ∧
    ∃ hm : ∀ s : Set.Iic t, Measurable (ancestorCount L D t s),
      HasTransitionKernels (fun s : Set.Iic t ↦ ancestorCount L D t s) (Filtration.induced _ hm)
        (fun s s' ↦ η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal) P :=
  ancestorCount_isYule_of_treePgf h hη t integral_pow_ncard_aliveAt

/-- [kallenberg2021], Theorem 13.16 (iii), given survival: conditionally on `{X_t > 0}`, the
ancestral process `Z_s^t`, `s ∈ [0, t]`, is a Yule process with rate function `r ↦ (1 + t - r)⁻¹`,
in the sense of `ancestorCount_isYule`, and it starts from `1`. -/
theorem ancestorCount_isYule_cond (h : IsCriticalSplitting L D P) {η : ℝ≥0 → Kernel ℕ ℕ}
    (hη : HasRateKernel η (splittingRate 1 0)) (t : ℝ≥0) :
    (∀ᵐ ω ∂P[|{ω | 0 < population L D t ω}], ancestorCount L D t 0 ω = 1) ∧
    ∃ hm : ∀ s : Set.Iic t, Measurable (ancestorCount L D t s),
      HasTransitionKernels (fun s : Set.Iic t ↦ ancestorCount L D t s) (Filtration.induced _ hm)
        (fun s s' ↦ η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal)
        P[|{ω | 0 < population L D t ω}] :=
  ancestorCount_isYule_cond_of_treePgf h hη t integral_pow_ncard_aliveAt

end Kallenberg.Internal.JumpProcess
