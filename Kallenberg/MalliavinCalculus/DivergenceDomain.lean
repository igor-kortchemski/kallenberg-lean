/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.DivergenceClosure
public import Kallenberg.Internal.MalliavinCalculus.LocalDivergence
public import Kallenberg.Internal.MalliavinCalculus.NullDomain
public import Kallenberg.Internal.MalliavinCalculus.NullLevels
public import Kallenberg.Internal.MalliavinCalculus.RankCovariance
public import Kallenberg.Internal.MalliavinCalculus.RankExtension
public import Kallenberg.Internal.MalliavinCalculus.StrictDomain
public import Kallenberg.Internal.MalliavinCalculus.TracePairing
public import Kallenberg.MalliavinCalculus.ProcessGraphs

/-! # The domain of the divergence, covariance and locality

[kallenberg2021], 21.16, 21.21, 21.22. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg

open MeasureTheory

variable {Ω : Type u} {H : Type v} {T : Type w} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], Corollary 21.16, inclusion: joint `L²` integrability of the two-time
derivative puts a process in the divergence domain. -/
theorem hasDivergence_of_memMalliavinSobolevProcess [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    {W : T → T → Ω → ℝ} (hX : MemMalliavinSobolevProcess ζ P X Y W) :
    ∃ γ : Ω → ℝ, HasDivergence ζ P Y γ := by
  exact Kallenberg.Internal.MalliavinCalculus.hasDivergence_of_memMalliavinSobolevProcess hζ hζm hX

/-- [kallenberg2021], Corollary 21.16, strictness of the inclusion: two disjoint sets of positive
finite measure provide independent nondegenerate Gaussian directions. They yield a divergence-domain
element outside the jointly square-integrable Sobolev domain. Strictness is not asserted in
dimension zero or one. -/
theorem exists_hasDivergence_not_memMalliavinSobolevProcess_of_disjoint
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {A B : Set T}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (hA0 : 0 < μ A) (hB0 : 0 < μ B) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) :
    ∃ (X : T → Ω → ℝ) (Y : Ω → Lp ℝ 2 μ) (γ : Ω → ℝ),
      IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y γ ∧
        ¬ ∃ W : T → T → Ω → ℝ, MemMalliavinSobolevProcess ζ P X Y W := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_hasDivergence_not_memMalliavinSobolevProcess_of_disjoint hζ hζm hA hB hAB hA0 hB0 hAfin hBfin

/-- Around [kallenberg2021], Corollary 21.16: when `μ = 0`, the Hilbert space is zero-dimensional
and every process version in the divergence domain belongs to the process Sobolev domain. -/
theorem not_exists_divergence_not_memMalliavinSobolevProcess_of_measure_eq_zero
    [MeasurableSpace T] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hμ : μ = 0) :
    ¬ ∃ (X : T → Ω → ℝ) (Y : Ω → Lp ℝ 2 μ) (γ : Ω → ℝ),
      IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y γ ∧
        ¬ ∃ W : T → T → Ω → ℝ, MemMalliavinSobolevProcess ζ P X Y W := by
  exact Kallenberg.Internal.MalliavinCalculus.not_exists_divergence_not_memMalliavinSobolevProcess_of_measure_eq_zero hμ

/-- The strictness of the inclusion in [kallenberg2021], Corollary 21.16, fails without a
nondegeneracy hypothesis: here is a probability space with an isonormal process, on the
zero-dimensional space `L²(0)`, for which every process version in the divergence domain belongs to
the process Sobolev domain. -/
theorem exists_isIsonormal_not_exists_hasDivergence_not_memMalliavinSobolevProcess :
    let μ : Measure Unit := 0
    let P : Measure Unit := Measure.dirac ()
    let ζ : Lp ℝ 2 μ → Unit → ℝ := 0
    IsProbabilityMeasure P ∧ SigmaFinite μ ∧ SeparableSpace (Lp ℝ 2 μ) ∧ IsIsonormal ζ P ∧ (∀ h, Measurable (ζ h)) ∧
      ¬ ∃ (X : Unit → Unit → ℝ) (Y : Unit → Lp ℝ 2 μ) (γ : Unit → ℝ),
        IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y γ ∧
          ¬ ∃ W : Unit → Unit → Unit → ℝ, MemMalliavinSobolevProcess ζ P X Y W := by
  exact Kallenberg.Internal.MalliavinCalculus.exists_isIsonormal_not_exists_hasDivergence_not_memMalliavinSobolevProcess

/-- [kallenberg2021], Corollary 21.21: covariance of two divergences on the jointly
square-integrable Sobolev domain. The last term is the integral of `D_s X_t · D_t Y_s` over
`(s, t, ω)`. -/
theorem integral_divergence_mul_divergence [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {X Z : T → Ω → ℝ} {Y Y' : Ω → Lp ℝ 2 μ} {W W' : T → T → Ω → ℝ} {γ γ' : Ω → ℝ}
    (hX : MemMalliavinSobolevProcess ζ P X Y W) (hZ : MemMalliavinSobolevProcess ζ P Z Y' W')
    (hδX : HasDivergence ζ P Y γ) (hδZ : HasDivergence ζ P Y' γ') :
    ∫ ω, γ ω * γ' ω ∂P = (∫ ω, inner ℝ (Y ω) (Y' ω) ∂P) +
      ∫ ω, ∫ p : T × T, W p.1 p.2 ω * W' p.2 p.1 ω ∂(μ.prod μ) ∂P := by
  exact Kallenberg.Internal.MalliavinCalculus.integral_divergence_mul_divergence hζ hζm hX hZ hδX hδZ

/-- [kallenberg2021], Theorem 21.22 (i): divergence is local on the jointly square-integrable
Sobolev domain. If `X` vanishes on an event `A`, every divergence of its `L²`-valued version
vanishes almost surely on `A`. -/
theorem hasDivergence_eq_zero_on [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    {W : T → T → Ω → ℝ} {γ : Ω → ℝ} (hX : MemMalliavinSobolevProcess ζ P X Y W)
    (hδX : HasDivergence ζ P Y γ) {A : Set Ω} (hA : MeasurableSet A)
    (hX0 : ∀ᵐ p ∂(μ.prod (P.restrict A)), X p.1 p.2 = 0) :
    ∀ᵐ ω ∂(P.restrict A), γ ω = 0 := by
  exact Kallenberg.Internal.MalliavinCalculus.hasDivergence_eq_zero_on hζ hζm hX hδX hA hX0

/-- [kallenberg2021], Theorem 21.22 (ii): the `L¹` Malliavin derivative is local. In `H`-valued
form, its product-almost-everywhere conclusion is an almost-sure equality on the localization event.
-/
theorem hasMalliavinDerivative_eq_zero_on {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ξ : Ω → ℝ} {U : Ω → H} (hξ : HasMalliavinDerivative ζ P 1 ξ U)
    {A : Set Ω} (hA : MeasurableSet A) (hξ0 : ∀ᵐ ω ∂(P.restrict A), ξ ω = 0) :
    ∀ᵐ ω ∂(P.restrict A), U ω = 0 := by
  exact Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivative_eq_zero_on hζ hζm hξ hA hξ0

end Kallenberg
