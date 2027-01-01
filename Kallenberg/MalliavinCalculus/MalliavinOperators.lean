/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.AdjointTests
public import Kallenberg.Internal.MalliavinCalculus.BoundedPairing
public import Kallenberg.Internal.MalliavinCalculus.Closability
public import Kallenberg.Internal.MalliavinCalculus.ClosedChain
public import Kallenberg.Internal.MalliavinCalculus.ComplementFactor
public import Kallenberg.Internal.MalliavinCalculus.Consistency
public import Kallenberg.Internal.MalliavinCalculus.ConvexTails
public import Kallenberg.Internal.MalliavinCalculus.CubicNormal
public import Kallenberg.Internal.MalliavinCalculus.CylinderComposition
public import Kallenberg.Internal.MalliavinCalculus.CylinderDensity
public import Kallenberg.Internal.MalliavinCalculus.DirectionalStein
public import Kallenberg.Internal.MalliavinCalculus.ExponentTransfer
public import Kallenberg.Internal.MalliavinCalculus.GaussianRotation
public import Kallenberg.Internal.MalliavinCalculus.GaussianStein
public import Kallenberg.Internal.MalliavinCalculus.GradientDensity
public import Kallenberg.Internal.MalliavinCalculus.LeastDerivative
public import Kallenberg.Internal.MalliavinCalculus.MehlerGradient
public import Kallenberg.Internal.MalliavinCalculus.MidpointGap
public import Kallenberg.Internal.MalliavinCalculus.Mollification
public import Kallenberg.Internal.MalliavinCalculus.ProductStein
public import Kallenberg.Internal.MalliavinCalculus.ScalarFactor
public import Kallenberg.Internal.MalliavinCalculus.SmoothCore
public import Kallenberg.Internal.MalliavinCalculus.SmoothDivergence
public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
public import Kallenberg.Internal.MalliavinCalculus.SplitLine
public import Kallenberg.Internal.MalliavinCalculus.WeakClosure

/-! # The Malliavin derivative, the divergence and densities

[kallenberg2021], 21.1 to 21.31. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace MeasureTheory

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Check of `complementaryGaussianMeasurableSpace`: complementary coordinates are coordinates of
the full process. -/
theorem complementaryGaussianMeasurableSpace_le {T : Type w} [MeasurableSpace T]
    {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {A : Set T} :
    complementaryGaussianMeasurableSpace μ ζ A ≤ processMeasurableSpace ζ := by
  exact Kallenberg.Internal.MalliavinCalculus.complementaryGaussianMeasurableSpace_le

end
end MeasureTheory

namespace Kallenberg

open MeasureTheory

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], Theorem 21.1: the closure of the smooth-cylinder graph in `L^p` satisfies the
four requirements (closed and linear, single-valued almost surely, derivatives of the coordinates,
chain rule), and it is the least relation satisfying them. The chain rule is for differentiable
functions with bounded first partial derivatives. -/
theorem hasMalliavinDerivative_satisfiesMalliavinAxioms_and_least {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    SatisfiesMalliavinAxioms ζ P p (HasMalliavinDerivative ζ P p) ∧
      ∀ R, SatisfiesMalliavinAxioms ζ P p R →
        ∀ ξ U, HasMalliavinDerivative ζ P p ξ U → R ξ U := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivative_satisfiesMalliavinAxioms_and_least hζ hζm hp hp_top

/-- The smooth-cylinder graph is contained in its closure: a smooth cylinder variable is
differentiable in every `L^p`, with the derivative given by any of its representations. -/
theorem hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {p : ℝ≥0∞} (hp_top : p ≠ ∞) {ξ : Ω → ℝ} {U : Ω → H}
    (h : IsSmoothCylinderDerivative ζ ξ U) : HasMalliavinDerivative ζ P p ξ U := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ hp_top h

/-- [kallenberg2021], Theorem 21.1, uniqueness: a closed linear relation which contains the smooth
cylinders with their derivatives, and in which they are dense for the graph norm, is the closure of
the smooth graph. -/
theorem eq_hasMalliavinDerivative_of_smooth_dense {ζ : H → Ω → ℝ} {P : Measure Ω} {p : ℝ≥0∞}
    (R : (Ω → ℝ) → (Ω → H) → Prop) (hR : IsClosedLinearMalliavinRelation ζ P p R)
    (hsmooth : ∀ ξ U, IsSmoothCylinderDerivative ζ ξ U → R ξ U)
    (hcore : ∀ ξ U, R ξ U → ∀ ε : ℝ≥0∞, 0 < ε → ∃ η V, IsSmoothCylinderDerivative ζ η V ∧
      eLpNorm (fun ω ↦ η ω - ξ ω) p P < ε ∧ eLpNorm (fun ω ↦ V ω - U ω) p P < ε) :
    R = HasMalliavinDerivative ζ P p := by
  exact Kallenberg.Internal.MalliavinCalculus.eq_hasMalliavinDerivative_of_smooth_dense R hR hsmooth hcore

/-- A counterexample to uniqueness in [kallenberg2021], Theorem 21.1, without the condition that the
smooth cylinders are dense for the graph norm: on the standard normal isonormal process on `ℝ`, a
second relation satisfies the same four requirements as the closure of the smooth graph. It is
differentiation on each of the two open half-lines, and it gives the indicator of the positive
half-line the derivative zero, which the closure of the smooth graph does not. -/
theorem exists_satisfiesMalliavinAxioms_not_le_hasMalliavinDerivative :
    let ζ : ℝ → ℝ → ℝ := fun h x ↦ h * x
    let ξ : ℝ → ℝ := (Set.Ioi 0).indicator 1
    IsIsonormal ζ (gaussianReal 0 1) ∧ (∀ h, Measurable (ζ h)) ∧
      ¬ HasMalliavinDerivative ζ (gaussianReal 0 1) 2 ξ (0 : ℝ → ℝ) ∧
      ∃ R : (ℝ → ℝ) → (ℝ → ℝ) → Prop,
        SatisfiesMalliavinAxioms ζ (gaussianReal 0 1) 2 R ∧ R ξ (0 : ℝ → ℝ) := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_satisfiesMalliavinAxioms_not_le_hasMalliavinDerivative

/-- [kallenberg2021], Lemma 21.2: two smooth-cylinder derivative calculations for almost surely
equal random variables agree almost surely. -/
theorem isSmoothCylinderDerivative_ae_eq {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ η : Ω → ℝ} {U V : Ω → H}
    (hU : IsSmoothCylinderDerivative ζ ξ U) (hV : IsSmoothCylinderDerivative ζ η V) (hξη : ξ =ᵐ[P] η) :
    U =ᵐ[P] V := by
  exact Kallenberg.Internal.MalliavinCalculus.isSmoothCylinderDerivative_ae_eq hζ hU hV hξη

/-- [kallenberg2021], Lemma 21.3 (i): Gaussian integration by parts for a smooth cylinder variable.
-/
theorem integral_inner_smoothCylinderDerivative {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hU : IsSmoothCylinderDerivative ζ ξ U) (h : H) :
    ∫ ω, inner ℝ (U ω) h ∂P = ∫ ω, ξ ω * ζ h ω ∂P := by
  exact Kallenberg.Internal.MalliavinCalculus.integral_inner_smoothCylinderDerivative hζ hU h

/-- [kallenberg2021], Lemma 21.3 (ii): the product form of Gaussian integration by parts. -/
theorem integral_mul_smoothCylinderDerivative {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ η : Ω → ℝ} {U V : Ω → H}
    (hU : IsSmoothCylinderDerivative ζ ξ U) (hV : IsSmoothCylinderDerivative ζ η V) (h : H) :
    ∫ ω, ξ ω * η ω * ζ h ω ∂P =
      (∫ ω, ξ ω * inner ℝ (V ω) h ∂P) + ∫ ω, η ω * inner ℝ (U ω) h ∂P := by
  exact Kallenberg.Internal.MalliavinCalculus.integral_mul_smoothCylinderDerivative hζ hU hV h

/-- [kallenberg2021], Lemma 21.4: the smooth-cylinder graph is closable in `L^p`, so its graph
closure is functional; the resulting derivative relation is closed and linear. -/
theorem hasMalliavinDerivative_ae_eq {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    (∀ ξ U V, HasMalliavinDerivative ζ P p ξ U → HasMalliavinDerivative ζ P p ξ V → U =ᵐ[P] V) ∧
      IsClosedLinearMalliavinRelation ζ P p (HasMalliavinDerivative ζ P p) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivative_ae_eq hζ hζm hp hp_top

/-- [kallenberg2021], Lemma 21.5 (also Theorem 21.1 (ii)): the chain rule on the closed derivative
graph. The dimension may be zero, and boundedness is imposed only on the first partial derivatives
of `f`. -/
theorem hasMalliavinDerivative_chain_rule {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {n : ℕ} {ξ : Fin n → Ω → ℝ} {U : Fin n → Ω → H} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hfb : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C)
    (hξ : ∀ i, HasMalliavinDerivative ζ P p (ξ i) (U i)) :
    HasMalliavinDerivative ζ P p (fun ω ↦ f (fun i ↦ ξ i ω))
      (fun ω ↦ ∑ i, partialDeriv i f (fun j ↦ ξ j ω) • U i ω) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivative_chain_rule hζ hζm hp hp_top hf hfb hξ

/-- The derivatives for different exponents agree: the `L^p` graph is the part of the `L^r` graph
whose two components are in `L^p`, for `1 ≤ r ≤ p < ∞`. -/
theorem hasMalliavinDerivative_iff_of_le {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {r p : ℝ≥0∞} (hr : 1 ≤ r) (hrp : r ≤ p) (hp_top : p ≠ ∞)
    {ξ : Ω → ℝ} {U : Ω → H} :
    HasMalliavinDerivative ζ P p ξ U ↔
      HasMalliavinDerivative ζ P r ξ U ∧ MemGaussianLp ζ ξ p P ∧ MemGaussianLp ζ U p P := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivative_iff_of_le hζ hζm hr hrp hp_top

/-- [kallenberg2021], Lemma 21.6: weak closure of the derivative. Each approximant is in the domain
of the `L²` derivative, and the sequence of real variables converges strongly in `L^p`; nothing is
assumed on the `L^p` norms of the derivatives. The boundedness condition uses `ℝ≥0∞`, so it is
meaningful for every `p`. The weak limit in (i) is an `L^p` derivative of `ξ`. -/
theorem hasMalliavinDerivative_weak_closure {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {ξ : ℕ → Ω → ℝ} {U : ℕ → Ω → H} {ξ₀ : Ω → ℝ}
    (hξ₂ : ∀ n, HasMalliavinDerivative ζ P 2 (ξ n) (U n))
    (hξp : ∀ n, MemGaussianLp ζ (ξ n) p P) (hξ₀p : MemGaussianLp ζ ξ₀ p P)
    (hlim : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξ n ω - ξ₀ ω) p P) atTop (𝓝 0)) :
    (∃ U₀, HasMalliavinDerivative ζ P p ξ₀ U₀ ∧ TendstoWeaklyInGaussianLp ζ P p U U₀) ↔
      (⨆ n, eLpNorm (U n) p P) < ∞ := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivative_weak_closure hζ hζm hp hp_top hξ₂ hξp hξ₀p hlim

/-- [kallenberg2021], Lemma 21.14: the divergence domain is characterized by boundedness of the
derivative pairing. The first condition includes both existence and almost-everywhere uniqueness in
`L²(ζ)`. -/
theorem hasDivergence_iff_bounded_pairing {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {Y : Ω → H}
    (hY : MemGaussianLp ζ Y 2 P) :
    (∃ γ, HasDivergence ζ P Y γ ∧ ∀ γ', HasDivergence ζ P Y γ' → γ' =ᵐ[P] γ) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ ξ U, HasMalliavinDerivative ζ P 2 ξ U →
        |∫ ω, inner ℝ (U ω) (Y ω) ∂P| ^ 2 ≤ c * ∫ ω, |ξ ω| ^ 2 ∂P := by
  exact Kallenberg.Internal.MalliavinCalculus.hasDivergence_iff_bounded_pairing hζ hζm hY

/-- [kallenberg2021], Lemma 21.17: every smooth `H`-valued random element belongs to the divergence
domain. The formula holds for every cylinder representation and every choice of smooth derivatives
of its scalar factors. -/
theorem hasDivergence_smoothHilbertValued {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {Y : Ω → H}
    (hY : IsSmoothHilbertValued ζ Y) :
    ∃ γ, HasDivergence ζ P Y γ ∧
      ∀ (n : ℕ) (ξ : Fin n → Ω → ℝ) (h : Fin n → H) (U : Fin n → Ω → H),
        Y = (fun ω ↦ ∑ i, ξ i ω • h i) → (∀ i, IsSmoothCylinderDerivative ζ (ξ i) (U i)) →
        γ =ᵐ[P] fun ω ↦ ∑ i, (ξ i ω * ζ (h i) ω - inner ℝ (U i ω) (h i)) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasDivergence_smoothHilbertValued hζ hζm hY

/-- [kallenberg2021], Lemma 21.18: a scalar factor may be pulled out of divergence when both the
product input and the proposed output are in `L²`. -/
theorem hasDivergence_smul {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {ξ γ : Ω → ℝ} {U Y : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hY : HasDivergence ζ P Y γ)
    (hprod : MemGaussianLp ζ (fun ω ↦ ξ ω • Y ω) 2 P)
    (hout : MemGaussianLp ζ (fun ω ↦ ξ ω * γ ω - inner ℝ (U ω) (Y ω)) 2 P) :
    HasDivergence ζ P (fun ω ↦ ξ ω • Y ω)
      (fun ω ↦ ξ ω * γ ω - inner ℝ (U ω) (Y ω)) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasDivergence_smul hζ hζm hξ hY hprod hout

/-- [kallenberg2021], Corollary 21.19, for sets of finite measure: divergence factors through an
indicator when the scalar variable is measurable for the complementary Gaussian coordinates.
Finiteness of `μ A`, implicit in the notation, is required for the indicator to be an element of
`L²(μ)`. -/
theorem hasDivergence_indicator_mul_of_complementary_measurable {T : Type w} [MeasurableSpace T]
    {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ξ : Ω → ℝ} (hξ : MemGaussianLp ζ ξ 2 P) {A : Set T} (hA : MeasurableSet A) (hμA : μ A ≠ ∞)
    (hξA : AEStronglyMeasurable[complementaryGaussianMeasurableSpace μ ζ A] ξ P) :
    let oneA : Lp ℝ 2 μ := indicatorConstLp 2 hA hμA (1 : ℝ)
    HasDivergence ζ P (fun ω ↦ ξ ω • oneA) (fun ω ↦ ξ ω * ζ oneA ω) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasDivergence_indicator_mul_of_complementary_measurable hζ hζm hξ hA hμA hξA

/-- [kallenberg2021], Theorem 21.31: if `Dξ` is almost surely nonzero and its normalization by
`‖Dξ‖⁻²` belongs to the divergence domain, then the law of `ξ` has the displayed density, which is
continuous, nonnegative and bounded. The measurable representative `ξ` is used for `Measure.map`;
this is a version choice, since the derivative graph only needs a.e. measurability. -/
theorem continuous_bounded_density_of_hasDivergence_normalized_gradient {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {ξ γ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hξm : Measurable ξ)
    (hU : ∀ᵐ ω ∂P, 0 < ‖U ω‖)
    (hγ : HasDivergence ζ P (fun ω ↦ (‖U ω‖ ^ 2)⁻¹ • U ω) γ) :
    let g : ℝ → ℝ := fun x ↦ ∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P
    Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧
      P.map ξ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  exact Kallenberg.Internal.MalliavinCalculus.continuous_bounded_density_of_hasDivergence_normalized_gradient hζ hζm hξ hξm hU hγ

/-- A counterexample for [kallenberg2021], Theorem 21.31, without a condition on the normalized
gradient: the cube of a standard normal variable satisfies the other hypotheses, and its derivative
has a divergence, but it has no bounded continuous density. Its normalized gradient is not in the
domain of the divergence. -/
theorem exists_hasDivergence_gradient_not_exists_bounded_continuous_density :
    let ζ : ℝ → ℝ → ℝ := fun h x ↦ h * x
    let ξ : ℝ → ℝ := fun x ↦ x ^ 3
    let U : ℝ → ℝ := fun x ↦ 3 * x ^ 2
    let P : Measure ℝ := gaussianReal 0 1
    ∃ γ : ℝ → ℝ,
      IsIsonormal ζ P ∧ (∀ h, Measurable (ζ h)) ∧ Measurable ξ ∧
      HasMalliavinDerivative ζ P 2 ξ U ∧ HasDivergence ζ P U γ ∧
      (∀ᵐ x ∂P, 0 < ‖U x‖) ∧
      (¬ ∃ η, HasDivergence ζ P (fun x ↦ (‖U x‖ ^ 2)⁻¹ • U x) η) ∧
      ¬ ∃ g : ℝ → ℝ, Continuous g ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧
        P.map ξ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_hasDivergence_gradient_not_exists_bounded_continuous_density

end Kallenberg
