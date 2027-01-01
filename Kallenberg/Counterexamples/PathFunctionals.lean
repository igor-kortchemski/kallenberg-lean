/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Counterexamples.DefinitionsConditional
public import Kallenberg.Internal.Counterexamples.PathFunctional
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.MalliavinCalculus.MalliavinGraphs
public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.PotentialTheory.Definitions

/-! # Counterexamples on bridges, densities, path functionals, rate functions and diffusions

[kallenberg2021], 19.9, 19.10, 21.31, 22.12, 24.14, 33.9 and 34.1.

* Each statement gives the example, the hypotheses that it satisfies, and the conclusion that fails
  for the reading described before it. The comments name the results that hold.
* The bridge processes have the time `ℝ≥0`, and are `0` from the time `1` on, as in
  `ProbabilityTheory.IsFiltrationBrownianBridge`. The integrands are given on `ℝ≥0`, and the process
  `Y` of 19.9 has the index set `[0, 1]`.
* Integrals with respect to semi-martingales are relations, and are unique up to
  indistinguishability: one version of each integral is enough. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### 19.9 and 19.10: bridges with a nonzero start -/

/-- A counterexample for [kallenberg2021], Theorem 19.9 (ii), when the bridge may start at `a ≠ 0`,
which the conditional definition allows: let `X_t = a (1 - t) + β_t`, for an `𝓕`-Brownian bridge `β`
started at `0`, and `V^t = 1_{(0, t]}`. All the integrals exist, and `Y_t = β_t - a t`, so that
`Y_1 = -a`. For bridges started at `0`, and integrals defined as limits in probability at the time
`1`, the result holds, see `Kallenberg.exists_isBrownianBridgeReal_isImproperIntegral`. -/
theorem exists_isConditionalBrownianBridge_isSemimartingaleIntegral_not_isBrownianBridgeReal {a : ℝ} (ha : a ≠ 0) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (β X : ℝ≥0 → Ω → ℝ) (V : I → ℝ≥0 → Ω → ℝ) (Y : I → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsFiltrationBrownianBridge 𝓕 P β ∧
      (∀ (t : ℝ≥0) ω, X t ω = a * (1 - min (t : ℝ) 1) + β t ω) ∧ IsConditionalBrownianBridge 𝓕 P X ∧
      (∀ (t : I) (r : ℝ≥0) ω, V t r ω = (Set.Ioc 0 (unitInterval.toNNReal t)).indicator 1 r) ∧ (∀ t, IsStronglyPredictable 𝓕 (V t)) ∧
      (∀ t, ∀ᵐ ω ∂P, ∫⁻ r in Set.Ioc 0 1, ‖V t r ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) ∧
      (∀ t : I, ∀ᵐ ω ∂P, ∫ r in Set.Ioc 0 1, V t r ω ∂lebesgueNNReal = t) ∧
      (∀ s t : I, ∀ᵐ ω ∂P, ∫ r in Set.Ioc 0 1, V s r ω * V t r ω ∂lebesgueNNReal = min (s : ℝ) t) ∧
      (∀ (t : I) ω, Y t ω = β (unitInterval.toNNReal t) ω - a * t) ∧
      (∀ t, ∃ J : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X (V t) J ∧ Y t =ᵐ[P] J 1) ∧
      (∀ᵐ ω ∂P, Y 1 ω = -a) ∧ ¬ ∃ Z : I → Ω → ℝ, IsBrownianBridgeReal Z P ∧ ∀ t, Z t =ᵐ[P] Y t := by
  exact Internal.Counterexamples.PathFunctional.exists_isConditionalBrownianBridge_isSemimartingaleIntegral_not_isBrownianBridgeReal ha

/-- A counterexample for [kallenberg2021], Lemma 19.10 (i), when the bridge may start at `a ≠ 0`,
which the conditional definition allows: for `X_t = a (1 - t) + β_t` and `V = 1` both integrals
exist; the left side is `X_1 - X_0 = -a`, and the right side is `0`, since `V̄ = 1` on `[0, 1)`. For
bridges started at `0` the identity holds when the left side exists, see
`Kallenberg.ae_eq_of_isSemimartingaleIntegral_of_isFiltrationBrownianBridge`. -/
theorem exists_isConditionalBrownianBridge_isSemimartingaleIntegral_not_ae_eq {a : ℝ} (ha : a ≠ 0) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (β X B A V Y J : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsFiltrationBrownianBridge 𝓕 P β ∧
      (∀ (t : ℝ≥0) ω, X t ω = a * (1 - min (t : ℝ) 1) + β t ω) ∧ IsConditionalBrownianBridge 𝓕 P X ∧
      IsContinuousSemimartingaleDecomposition 𝓕 P X B A ∧ (∀ t ω, V t ω = 1) ∧ IsStronglyPredictable 𝓕 V ∧
      (∀ᵐ ω ∂P, P⁻[fun ω ↦ ∫⁻ s in Set.Ioc 0 1, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal | 𝓕 0] ω < ∞) ∧
      AEStronglyMeasurable[𝓕 0] (fun ω ↦ ∫ s in Set.Ioc 0 1, V s ω ∂lebesgueNNReal) P ∧
      IsSemimartingaleIntegral 𝓕 P X V Y ∧ IsSemimartingaleIntegral 𝓕 P B (fun s ω ↦ V s ω - tailAverage (fun r ↦ V r ω) s) J ∧
      (∀ᵐ ω ∂P, Y 1 ω = -a) ∧ (∀ᵐ ω ∂P, J 1 ω = 0) ∧ ¬ Y 1 =ᵐ[P] J 1 := by
  exact Internal.Counterexamples.PathFunctional.exists_isConditionalBrownianBridge_isSemimartingaleIntegral_not_ae_eq ha

/-! ### 21.31: densities of smooth functionals -/

/-- A counterexample for [kallenberg2021], Theorem 21.31, when only the gradient itself has a
divergence: the law need not have a continuous real-valued density, bounded or not. Let `ξ` be the
cube of a standard normal variable: no density of its law is essentially bounded near `0`, and no
real-valued density is continuous at `0`. The law is absolutely continuous, and the whole result
holds if the normalized gradient has a divergence, see
`Kallenberg.continuous_bounded_density_of_hasDivergence_normalized_gradient`. -/
theorem exists_hasDivergence_gradient_not_exists_density_bounded_near_zero :
    let ζ : ℝ → ℝ → ℝ := fun h x ↦ h * x
    let ξ : ℝ → ℝ := fun x ↦ x ^ 3
    let U : ℝ → ℝ := fun x ↦ 3 * x ^ 2
    let P : Measure ℝ := gaussianReal 0 1
    ∃ γ : ℝ → ℝ,
      IsIsonormal ζ P ∧ (∀ h, Measurable (ζ h)) ∧ Measurable ξ ∧
      HasMalliavinDerivative ζ P 2 ξ U ∧ HasDivergence ζ P U γ ∧
      (∀ᵐ x ∂P, 0 < ‖U x‖) ∧
      (∀ g : ℝ → ℝ≥0∞, P.map ξ = volume.withDensity g → ∀ ε : ℝ, 0 < ε → ∀ C : ℝ≥0, ¬ ∀ᵐ x ∂(volume : Measure ℝ), |x| < ε → g x ≤ C) ∧
      ¬ ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ P.map ξ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  exact Internal.Counterexamples.PathFunctional.exists_hasDivergence_gradient_not_exists_density_bounded_near_zero

/-! ### 22.12: the last time with the opposite sign -/

/-- [kallenberg2021], Lemma 22.12, third functional: the condition does not imply continuity if only
strict local extremes count. For the path `x_t = (t - 1/2) ∨ 0` the only strict local extreme on
`(0, 1]` is at `1`, with the value `1/2`; the functional is `1/2` at `x`, and `0` at the paths
`x_t + ε t`, `ε > 0`. With local extremes in the wide sense the result holds, see
`Kallenberg.continuousAt_lastOppositeTime`. -/
theorem exists_forall_strict_localExtr_ne_zero_not_continuousAt_sSup :
    ∃ x : CadlagMap I ℝ, (∀ t : I, x t = max ((t : ℝ) - 1 / 2) 0) ∧ Continuous x ∧
      (∀ t : I, 0 < t → ((∀ᶠ s in 𝓝[≠] t, x s < x t) ∨ ∀ᶠ s in 𝓝[≠] t, x t < x s) → x t ≠ 0) ∧
      (∀ t : I, 0 < t → ((∀ᶠ s in 𝓝[≠] t, Function.leftLim x s < Function.leftLim x t) ∨
        ∀ᶠ s in 𝓝[≠] t, Function.leftLim x t < Function.leftLim x s) → Function.leftLim x t ≠ 0) ∧
      ¬ @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _
        (fun y : CadlagMap I ℝ ↦ sSup ((↑) '' {t : I | y t * y 1 ≤ 0} : Set ℝ)) x := by
  exact Internal.Counterexamples.PathFunctional.exists_forall_strict_localExtr_ne_zero_not_continuousAt_sSup

/-! ### 24.14: the rate of perturbed dynamical systems -/

/-- [kallenberg2021], Theorem 24.14: a rate that is infinite when the derivative is not in `L²(ℝ₊)`
need not be good, nor even lower semicontinuous. In the plane let `b(z) = (1 ∧ (1 - z₂)⁺, 0)`. The
path `x n` goes along the first axis to `(n, 0)`, then in unit time to `(n, 1)`, where it stays; its
rate is at most `1`, and `x n` tends to the path `y_t = (t, 0)`, whose rate is `∞`. The rate
`pathAction b`, without the condition on the derivative, is good, see
`Kallenberg.hasLargeDeviationPrinciple_perturbed_dynamical_system`. -/
theorem exists_lipschitzWith_not_isGoodRateFunction_with_deriv_mem_l2 :
    ∃ (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (J : C(ℝ≥0, EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞)
      (x : ℕ → C(ℝ≥0, EuclideanSpace ℝ (Fin 2))) (y : C(ℝ≥0, EuclideanSpace ℝ (Fin 2))),
      (∀ z, b z = !₂[min 1 (max 0 (1 - z 1)), 0]) ∧ (∀ z, ‖b z‖ ≤ 1) ∧ LipschitzWith 1 b ∧
      (∀ z : C(ℝ≥0, EuclideanSpace ℝ (Fin 2)), J z =
        ⨅ (f : ℝ≥0 → EuclideanSpace ℝ (Fin 2)) (_ : IsCameronMartinDensity f z) (_ : ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞),
          (∫⁻ s, ‖f s - b (z s)‖ₑ ^ 2 ∂lebesgueNNReal) / 2) ∧
      (∀ (n : ℕ) (t : ℝ≥0), x n t = !₂[min (t : ℝ) n, min 1 (max 0 ((t : ℝ) - n))]) ∧ (∀ t : ℝ≥0, y t = !₂[(t : ℝ), 0]) ∧
      Tendsto x atTop (𝓝 y) ∧ (∀ n, J (x n) ≤ 1) ∧ J y = ∞ ∧ ¬ LowerSemicontinuous J ∧ ¬ IsGoodRateFunction J := by
  exact Internal.Counterexamples.PathFunctional.exists_lipschitzWith_not_isGoodRateFunction_with_deriv_mem_l2

/-! ### 33.9: time-changed Brownian motions that are not regular -/

/-- A counterexample for [kallenberg2021], Theorem 33.9 (ii), when an endpoint that belongs to `I`
is not accessible: let `I = [0, ∞)`, and let `ν` be Lebesgue measure on `I` plus the masses `2^k` at
`2^{-k}`, `k ≥ 0`, and the mass `∞` at `0`. The Brownian motions with the time change based on `ν`
form a diffusion in `I`, with speed measure `ν`, but started from `x > 0` it never reaches `0`, and
so it is not regular. The result holds under conditions at the endpoints, see
`Kallenberg.existsUnique_isRegularDiffusion_of_measure`. -/
theorem exists_isDiffusion_isSpeedMeasure_not_isRegularDiffusion :
    ∃ (ν : Measure ℝ) (P : Kernel EReal (ContinuousPath EReal)),
      ν = volume.restrict (Set.Ici 0) + Measure.sum (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ k • Measure.dirac (((2 : ℝ) ^ k)⁻¹)) +
        (∞ : ℝ≥0∞) • Measure.dirac 0 ∧
      IsDiffusion (Set.Ici 0) P ∧ IsSpeedMeasure (Set.Ici 0) P ν ∧
      (∀ x : ℝ, 0 < x → P (x : EReal) {ω | firstHitTime (0 : EReal) ω.1 < ⊤} = 0) ∧
      ¬ ∃ Q : Kernel EReal (ContinuousPath EReal), IsRegularDiffusion (Set.Ici 0) Q ∧ IsTimeChangeMeasure (Set.Ici 0) Q ν := by
  exact Internal.Counterexamples.PathFunctional.exists_isDiffusion_isSpeedMeasure_not_isRegularDiffusion

/-! ### 34.1: the Cauchy problem and differentiability in space -/

/-- A counterexample for [kallenberg2021], Theorem 34.1 (ii), when `A` is read as a differential
operator on the functions of class `C^{1,2}`: for the constant process in `ℝ^d`, `d ≥ 1`, and
`v = 0`, the function of (i) is `u(t, ·) = f`. The function `f(x) = (1 - |x|)⁺` is in the domain of
the generator, which is `0` on `C₀`, but it is not differentiable at `0`. The result holds for the
generator itself, see `Kallenberg.hasDerivWithinAt_feynmanKacTransition`. -/
theorem exists_feynmanKacTransition_not_differentiableAt_not_isCauchySolutionOn {d : ℕ} [NeZero d]
    [MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] [BorelSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] :
    ∃ (T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ))
      (Q : Kernel (OnePoint (EuclideanSpace ℝ (Fin d))) (FellerPath (EuclideanSpace ℝ (Fin d))))
      (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain) (f : (semigroupGenerator T).domain)
      (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ t g, T t g = g) ∧ IsFellerFamily T Q ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂Q x, ∀ t, ω.1 t = (x : OnePoint (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ (g : smoothCompactSupport (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
        semigroupGenerator T ⟨g, hD g.2⟩ x = ellipticOperator (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) g.1 x) ∧
      (∀ x, (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) x = max 0 (1 - ‖x‖)) ∧
      (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
        u t x = feynmanKacTransition Q (fun t (ω : FellerPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
          (fun y ↦ y.elim 0 fun _ ↦ 0) t (fun y ↦ y.elim 0 (f : C₀(EuclideanSpace ℝ (Fin d), ℝ))) x) ∧
      (∀ t x, u t x = (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) x) ∧ (∀ t, ¬ DifferentiableAt ℝ (u t) 0) ∧
      ∀ A : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
        ¬ IsCauchySolutionOn A (fun _ ↦ 0) (fun x ↦ (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) x) u (Set.Ici 0) := by
  exact Internal.Counterexamples.PathFunctional.exists_feynmanKacTransition_not_differentiableAt_not_isCauchySolutionOn

end Kallenberg
