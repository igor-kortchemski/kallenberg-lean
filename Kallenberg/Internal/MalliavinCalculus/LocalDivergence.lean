/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.AdjointTests
public import Kallenberg.Internal.MalliavinCalculus.DivergenceClosure
public import Kallenberg.Internal.MalliavinCalculus.NullLevels
import all Kallenberg.Internal.MalliavinCalculus.ExponentTransfer -- for the private helper `hasMalliavinDerivative_mono`
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Auxiliary results: Preserve vanishing under finite-rank approximation

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.DivergenceDomain`.

The divergence of a finite-cell generator whose scalar variable vanishes on an event vanishes there,
by locality of the scalar derivative. Vanishing on the event is a closed linear condition in `L²`,
so it passes to the closed span. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}

/-- An `L²` Malliavin derivative vanishes almost surely on every event on which the variable
vanishes. -/
theorem LocalDivergence.derivative_eq_zero_on {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {ξ : Ω → ℝ} {U : Ω → H} (hξ : HasMalliavinDerivative ζ P 2 ξ U)
    {A : Set Ω} (hA : MeasurableSet A) (hξ0 : ∀ᵐ ω ∂(P.restrict A), ξ ω = 0) :
    ∀ᵐ ω ∂(P.restrict A), U ω = 0 := by
  have h12 : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  exact hasMalliavinDerivative_eq_zero_on hζ hζm (hasMalliavinDerivative_mono (r := 1) h12 hξ) hA hξ0

variable [MeasurableSpace T] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- The divergence of a finite-cell generator whose scalar variable vanishes on `A` vanishes almost
surely on `A`. -/
theorem LocalDivergence.generator_eq_zero_on [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {A : Set Ω} (hA : MeasurableSet A) {z : GraphSampling.E μ P × Lp ℝ 2 P}
    (hz : z ∈ DivergenceClosure.generators ζ P A) : ∀ᵐ ω ∂(P.restrict A), z.2 ω = 0 := by
  obtain ⟨C, hC, hCμ, f, u, U, hf, -, hfA, -, -, h3⟩ := hz
  filter_upwards [ae_restrict_of_ae h3, hfA, LocalDivergence.derivative_eq_zero_on hζ hζm hf hA hfA]
    with ω e e0 eU
  rw [e, e0, eU, Pi.zero_apply, zero_mul, inner_zero_left, sub_zero]

/-- On the closed span `K` attached to `A`, the divergence vanishes almost surely on `A`. -/
theorem LocalDivergence.snd_eq_zero_on [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {A : Set Ω} (hA : MeasurableSet A) {z : GraphSampling.E μ P × Lp ℝ 2 P}
    (hz : z ∈ DivergenceClosure.K ζ P A) : ∀ᵐ ω ∂(P.restrict A), z.2 ω = 0 := by
  -- the restriction to `A` of the third component, as a continuous linear map
  let R : (GraphSampling.E μ P × Lp ℝ 2 P) →L[ℝ] Lp ℝ 2 (P.restrict A) :=
    (LpToLpRestrictCLM Ω ℝ ℝ P 2 A).comp (ContinuousLinearMap.snd ℝ _ _)
  have hR (y : GraphSampling.E μ P × Lp ℝ 2 P) : R y =ᵐ[P.restrict A] y.2 :=
    LpToLpRestrictCLM_coeFn ℝ A y.2
  have hle : DivergenceClosure.K ζ P A ≤ R.ker := by
    refine DivergenceClosure.K_le R.isClosed_ker fun y hy ↦ ?_
    change R y = 0
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact (hR y).trans (LocalDivergence.generator_eq_zero_on hζ hζm hA hy)
  have h0 : R z = 0 := hle hz
  exact (hR z).symm.trans ((Lp.eq_zero_iff_ae_eq_zero).1 h0)

/-- [kallenberg2021], Theorem 21.22 (i): divergence is local on the jointly square-integrable
Sobolev domain. If `X` vanishes on an event `A`, every divergence of its `L²`-valued version
vanishes almost surely on `A`. -/
theorem hasDivergence_eq_zero_on {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    {W : T → T → Ω → ℝ} {γ : Ω → ℝ} (hX : MemMalliavinSobolevProcess ζ P X Y W)
    (hδX : HasDivergence ζ P Y γ) {A : Set Ω} (hA : MeasurableSet A)
    (hX0 : ∀ᵐ p ∂(μ.prod (P.restrict A)), X p.1 p.2 = 0) :
    ∀ᵐ ω ∂(P.restrict A), γ ω = 0 := by
  obtain ⟨γ', hγ', hK⟩ := DivergenceClosure.lift hζ hζm hX hA hX0
  filter_upwards [ae_restrict_of_ae (AdjointTests.unique hζ hζm hδX hγ'),
    ae_restrict_of_ae hγ'.2.1.1.coeFn_toLp, LocalDivergence.snd_eq_zero_on hζ hζm hA hK] with ω e1 e2 e3
  rw [e1, ← e2]
  exact e3

end

end Kallenberg.Internal.MalliavinCalculus
