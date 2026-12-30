/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.BrownianKernels
public import Kallenberg.Internal.MalliavinCalculus.PastProjection
public import Kallenberg.Internal.MalliavinCalculus.ProgressiveGradient
public import Kallenberg.Internal.MalliavinCalculus.RawGradient
public import Kallenberg.Internal.MalliavinCalculus.TensorSections
public import Kallenberg.MalliavinCalculus.ProcessGraphs

/-! # Derivatives of adapted processes

[kallenberg2021], 21.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg

open MeasureTheory

variable {Ω : Type u} {H : Type v} {T : Type w} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], Corollary 21.13: let `X` be an adapted process whose `L²`-valued version is
Malliavin differentiable in the Hilbert-valued sense. Then almost every `X_s` is differentiable, and
the derivatives `D_t X_s = W t s` have one jointly measurable square-integrable version that is
progressive in `s`, jointly with the parameter `t`, and vanishes for all `s ≤ t` and every sample
point. -/
theorem exists_memMalliavinSobolevProcess_isParamProgressive_of_adapted {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) (hB : IsBrownianReal B P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {X : ℝ≥0 → Ω → ℝ} {Y : Ω → Lp ℝ 2 lebesgueNNReal}
    (hX : IsLpProcessVersion ζ P X Y) (hY : ∃ Z, HasMalliavinDerivativeHilbertValued ζ P 2 Y Z) (hXa : Adapted 𝓕 X) :
    ∃ W : ℝ≥0 → ℝ≥0 → Ω → ℝ, MemMalliavinSobolevProcess ζ P X Y W ∧ IsParamProgressive 𝓕 W ∧
      ∀ t s : ℝ≥0, s ≤ t → ∀ ω : Ω, W t s ω = 0 := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_memMalliavinSobolevProcess_isParamProgressive_of_adapted hζ hζm hB hBζ h𝓕 hX hY hXa

/-- [kallenberg2021], Corollary 21.13, for the filtration that the Brownian motion generates,
without completion: the process `X` is adapted to it, and the version of the derivative is
progressive for it. -/
theorem exists_memMalliavinSobolevProcess_isParamProgressive_of_adapted_induced {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) (hB : IsBrownianReal B P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (hBm : ∀ t, Measurable (B t)) (h𝓕 : 𝓕 = Filtration.induced B hBm) {X : ℝ≥0 → Ω → ℝ} {Y : Ω → Lp ℝ 2 lebesgueNNReal}
    (hX : IsLpProcessVersion ζ P X Y) (hY : ∃ Z, HasMalliavinDerivativeHilbertValued ζ P 2 Y Z) (hXa : Adapted 𝓕 X) :
    ∃ W : ℝ≥0 → ℝ≥0 → Ω → ℝ, MemMalliavinSobolevProcess ζ P X Y W ∧ IsParamProgressive 𝓕 W ∧
      ∀ t s : ℝ≥0, s ≤ t → ∀ ω : Ω, W t s ω = 0 := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_memMalliavinSobolevProcess_isParamProgressive_of_adapted_induced hζ hζm hB hBζ hBm h𝓕 hX hY hXa

end Kallenberg
