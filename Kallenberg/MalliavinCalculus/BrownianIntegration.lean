/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.ClarkBound
public import Kallenberg.Internal.MalliavinCalculus.ClarkOcone
public import Kallenberg.Internal.MalliavinCalculus.HarmonicEnergy
public import Kallenberg.Internal.MalliavinCalculus.ItoEstimate
public import Kallenberg.Internal.MalliavinCalculus.RawTerminal
public import Kallenberg.Internal.MalliavinCalculus.RestrictedBound
public import Kallenberg.Internal.MalliavinCalculus.StepDensity
public import Kallenberg.Internal.MalliavinCalculus.StoppedClark
public import Kallenberg.Internal.MalliavinCalculus.TerminalDuality
public import Kallenberg.MalliavinCalculus.ProcessGraphs

/-! # Divergence, stochastic integrals and the Clark–Ocone formula

[kallenberg2021], 21.28, 21.30. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg

open MeasureTheory

variable {Ω : Type u} {H : Type v} {T : Type w} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], Theorem 21.28: a progressive process that is square integrable for `λ ⊗ P` has
an `L²(ℝ≥0)`-valued version in the domain of the divergence, and its divergence agrees almost surely
with the terminal Itô integral. -/
theorem exists_hasDivergence_isTerminalIntegral {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B X : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) (hB : IsBrownianReal B P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    (hX : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod P)) (hXprog : IsStronglyProgressive 𝓕 X) :
    ∃ (Y : Ω → Lp ℝ 2 lebesgueNNReal) (γ : Ω → ℝ), IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y γ ∧
      IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ X) γ := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_hasDivergence_isTerminalIntegral hζ hζm hB hBζ h𝓕 hX hXprog

/-- [kallenberg2021], Theorem 21.28, for the filtration that the Brownian motion generates, without
completion. The Itô integral is the one of the library, for the completed filtration and the
completed measure. It is also the limit in `L²` of the elementary integrals of step processes of the
original filtration that approximate `X`. -/
theorem exists_hasDivergence_isTerminalIntegral_of_induced {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B X : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) (hB : IsBrownianReal B P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (hBm : ∀ t, Measurable (B t)) (h𝓕 : 𝓕 = Filtration.induced B hBm)
    (hX : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod P)) (hXprog : IsStronglyProgressive 𝓕 X) :
    ∃ (Y : Ω → Lp ℝ 2 lebesgueNNReal) (γ : Ω → ℝ), IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y γ ∧
      IsTerminalIntegral (𝓕.completed P) P.completion (fun _ : Unit ↦ B) (fun _ ↦ X) γ ∧
      ∃ S : ℕ → StepProcess 𝓕, (∀ n, (S n).IsElementary) ∧
        Tendsto (fun n ↦ eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm ((S n).integral B (n : ℝ≥0) - γ) 2 P) atTop (𝓝 0) := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_hasDivergence_isTerminalIntegral_of_induced hζ hζm hB hBζ hBm h𝓕 hX hXprog

/-- [kallenberg2021], Theorem 21.30 (i), Clark--Ocone representation on `[0,1]`: there is a
progressive process that is, for almost every deterministic time up to one, a version of the
conditional expectation of the derivative given the past, and that vanishes almost everywhere after
time one, whose stochastic integral at time one represents the centered variable. The variable is
measurable for the completed Brownian σ-field at time one. -/
theorem exists_isStochasticIntegral_condExp_of_hasMalliavinDerivativeProcess {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) (hB : IsBrownianReal B P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {ξ : Ω → ℝ} {U : ℝ≥0 → Ω → ℝ}
    (hξ1 : AEStronglyMeasurable[𝓕 1] ξ P) (hξ : HasMalliavinDerivativeProcess ζ P ξ U) :
    ∃ V J : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 V ∧
      MemLp (Function.uncurry V) 2 (lebesgueNNReal.prod P) ∧
      IsStochasticIntegral 𝓕 P B V J ∧
      ξ =ᵐ[P] (fun ω ↦ (∫ ω', ξ ω' ∂P) + J 1 ω) ∧
      (∀ᵐ t ∂(lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0))), V t =ᵐ[P] P[U t | 𝓕 t]) ∧
      ∀ᵐ p ∂((lebesgueNNReal.restrict (Set.Ioi (1 : ℝ≥0))).prod P), V p.1 p.2 = 0 := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_isStochasticIntegral_condExp_of_hasMalliavinDerivativeProcess hζ hζm hB hBζ h𝓕 hξ1 hξ

/-- [kallenberg2021], Theorem 21.30 (ii): for every real `p ≥ 2` there is a finite constant,
depending on `p` alone and valid for all probability spaces and all variables, such that the `p`-th
moment is at most the constant times the sum of the `p`-th power of the absolute value of the mean
and of the time integral of the `p`-th moments of the derivative. The variable is measurable for the
completed Brownian σ-field at time one. The moments are extended nonnegative reals, so they may be
infinite. -/
theorem exists_lintegral_enorm_rpow_le_of_hasMalliavinDerivativeProcess
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω)
        [IsProbabilityMeasure P] (ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ)
        (B : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 m)
        (ξ : Ω → ℝ) (U : ℝ≥0 → Ω → ℝ),
        IsIsonormal ζ P → (∀ h, Measurable (ζ h)) → IsBrownianReal B P →
        (∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t)
          2 measurableSet_Ioc
          (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ))) →
        IsCompleteInducedFiltration 𝓕 P B → AEStronglyMeasurable[𝓕 1] ξ P →
        HasMalliavinDerivativeProcess ζ P ξ U →
          (∫⁻ ω, ‖ξ ω‖ₑ ^ p ∂P) ≤ C * (‖∫ ω, ξ ω ∂P‖ₑ ^ p +
            ∫⁻ t in Set.Iic (1 : ℝ≥0), ∫⁻ ω, ‖U t ω‖ₑ ^ p ∂P ∂lebesgueNNReal) := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_lintegral_enorm_rpow_le_of_hasMalliavinDerivativeProcess p hp

/-- Lebesgue measure on the unit interval, as a measure on the half-line. -/
local notation "ν₁" => (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))

/-- [kallenberg2021], Theorem 21.30 (i), for a Brownian motion given on `[0,1]` only, extended by
its value at time one, and for the filtration that it generates, without completion. The first part
says that such a process comes from an isonormal process on `L²([0,1])`; the second is the
representation, for every such isonormal process and every differentiable variable. -/
theorem exists_isIsonormal_and_isStochasticIntegral_condExp_of_stoppedBrownian
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hG : IsGaussianProcess B P)
    (h0 : ∀ t, ∫ ω, B t ω ∂P = 0)
    (hc : ∀ s t, cov[B s, B t; P] = ((min (min s t) 1 : ℝ≥0) : ℝ))
    (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    let 𝓕 := Filtration.induced B hBm
    let R := fun ζ : Lp ℝ 2 ν₁ → Ω → ℝ ↦ IsIsonormal ζ P ∧ (∀ h, Measurable (ζ h)) ∧
      ∀ t, ∃ ht : ν₁ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ))
    (∃ ζ, R ζ) ∧ ∀ ζ, R ζ → ∀ ξ U, HasMalliavinDerivativeProcess ζ P ξ U →
      ∃ V J : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 V ∧ Adapted 𝓕 J ∧
        MemLp (Function.uncurry V) 2 (lebesgueNNReal.prod P) ∧
        IsStochasticIntegral (𝓕.completed P) P.completion B V J ∧
        ξ =ᵐ[P] (fun ω ↦ (∫ x, ξ x ∂P) + J 1 ω) ∧
        (∀ᵐ t ∂ν₁, V t =ᵐ[P] P[U t | 𝓕 t]) ∧ ∀ t, 1 < t → V t = 0 := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_isIsonormal_and_isStochasticIntegral_condExp_of_stoppedBrownian hBm hG h0 hc hcont

/-- [kallenberg2021], Theorem 21.30 (ii), for an isonormal process on `L²([0,1])`: the same bound,
with one constant for each `p`. No filtration is needed. -/
theorem exists_lintegral_enorm_rpow_le_of_hasMalliavinDerivativeProcess_restrict_Iic
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
        [IsProbabilityMeasure P] (ζ : Lp ℝ 2 ν₁ → Ω → ℝ)
        (ξ : Ω → ℝ) (U : ℝ≥0 → Ω → ℝ),
        IsIsonormal ζ P → (∀ h, Measurable (ζ h)) →
        HasMalliavinDerivativeProcess ζ P ξ U →
          (∫⁻ ω, ‖ξ ω‖ₑ ^ p ∂P) ≤ C * (‖∫ ω, ξ ω ∂P‖ₑ ^ p +
            ∫⁻ t, ∫⁻ ω, ‖U t ω‖ₑ ^ p ∂P ∂ν₁) := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_lintegral_enorm_rpow_le_of_hasMalliavinDerivativeProcess_restrict_Iic p hp

end Kallenberg
