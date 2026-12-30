/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.PoissonProductIntegrability
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.PoissonProductTailBound
public import Kallenberg.Internal.PointProcesses.PoissonProductDecoupling

/-! # Double Poisson integrals, moments and tail bounds

[kallenberg2021], 15.21 to 15.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### Theorem 15.21: double Poisson integrals -/

section DoubleIntegrals

variable {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω}

/-- Check of `truncMarginalFst` and `truncMarginalSnd`: for the indicator function of `A × B`, they
are `f₁(s) = 1_A(s) ν(B)` and `f₂(t) = 1_B(t) μ(A)`. -/
theorem truncMarginal_indicator_prod (μ : Measure S) (ν : Measure T) {A : Set S} {B : Set T} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    truncMarginalFst ν ((A ×ˢ B).indicator fun _ ↦ 1) = A.indicator (fun _ ↦ ν B) ∧
      truncMarginalSnd μ ((A ×ˢ B).indicator fun _ ↦ 1) = B.indicator (fun _ ↦ μ A) := by
  exact Kallenberg.Internal.PointProcesses.truncMarginal_indicator_prod μ ν hA hB

/-- [kallenberg2021], Theorem 15.21, first assertion: for independent Poisson processes `ξ`, `η`
with the same intensity and a measurable, non-diagonal `f ≥ 0` on `S²`, the integral `ξ η f` is
almost surely finite iff `ξ² f` is. Here `f` may take the value `∞`. -/
theorem ae_lintegral_prod_lt_top_iff_prod_self {ξ η : Ω → Measure S} {μ : Measure S} (hξ : IsPoissonProcess ξ μ P)
    (hη : IsPoissonProcess η μ P) (hind : IndepFun ξ η P) {f : S × S → ℝ≥0∞} (hf : Measurable f)
    (hdiag : ∀ x, f (x, x) = 0) :
    (∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (η ω) < ∞) ↔ ∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (ξ ω) < ∞ := by
  exact Kallenberg.Internal.PointProcesses.ae_lintegral_prod_lt_top_iff_prod_self hξ hη hind hf hdiag

/-- [kallenberg2021], Theorem 15.21: for independent Poisson processes `ξ`, `η` with the same
intensity `μ` and a measurable, non-diagonal `f : S² → [0, ∞)`, the integral `ξ η f` is almost
surely finite iff `ξ² f` is, and iff the three conditions hold, with `f₁(s) = ∫ (f(s, t) ∧ 1) μ(dt)`
and `f₂(t) = ∫ (f(s, t) ∧ 1) μ(ds)`:

* (i) `f₁(x) ∨ f₂(x) < ∞` for `μ`-almost every `x`;
* (ii) `μ {x | f₁(x) ∨ f₂(x) > 1} < ∞`;
* (iii) the integral of `f ∧ 1` with respect to `μ²`, over the pairs `(s, t)` with
  `f₁(s) ∨ f₂(t) ≤ 1`, is finite. -/
theorem ae_lintegral_prod_lt_top_iff {ξ η : Ω → Measure S} {μ : Measure S} (hξ : IsPoissonProcess ξ μ P)
    (hη : IsPoissonProcess η μ P) (hind : IndepFun ξ η P) {f : S × S → ℝ≥0} (hf : Measurable f)
    (hdiag : ∀ x, f (x, x) = 0) :
    let f₁ : S → ℝ≥0∞ := truncMarginalFst μ fun z ↦ (f z : ℝ≥0∞)
    let f₂ : S → ℝ≥0∞ := truncMarginalSnd μ fun z ↦ (f z : ℝ≥0∞)
    ((∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (η ω) < ∞) ↔ ∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (ξ ω) < ∞) ∧
      ((∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (η ω) < ∞) ↔
        (∀ᵐ x ∂μ, max (f₁ x) (f₂ x) < ∞) ∧ μ {x | 1 < max (f₁ x) (f₂ x)} < ∞ ∧
          ∫⁻ z in {z : S × S | max (f₁ z.1) (f₂ z.2) ≤ 1}, min (f z : ℝ≥0∞) 1 ∂μ.prod μ < ∞) := by
  exact Kallenberg.Internal.PointProcesses.ae_lintegral_prod_lt_top_iff hξ hη hind hf hdiag

/-- [kallenberg2021], Theorem 15.21 and the remark after it: the criterion for `ξ η f` when `ξ` and
`η` have different intensities `μ` and `ν`, here even on different spaces. The function
`f : S × T → [0, ∞)` is any measurable function; for `S = T` it need not be non-diagonal. The
conditions on `f₁` are with respect to `μ`, and those on `f₂` with respect to `ν`. -/
theorem ae_lintegral_prod_lt_top_iff_of_intensities {ξ : Ω → Measure S} {η : Ω → Measure T} {μ : Measure S} {ν : Measure T}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P) (hind : IndepFun ξ η P) {f : S × T → ℝ≥0}
    (hf : Measurable f) :
    let f₁ : S → ℝ≥0∞ := truncMarginalFst ν fun z ↦ (f z : ℝ≥0∞)
    let f₂ : T → ℝ≥0∞ := truncMarginalSnd μ fun z ↦ (f z : ℝ≥0∞)
    (∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (η ω) < ∞) ↔
      ((∀ᵐ s ∂μ, f₁ s < ∞) ∧ ∀ᵐ t ∂ν, f₂ t < ∞) ∧ (μ {s | 1 < f₁ s} < ∞ ∧ ν {t | 1 < f₂ t} < ∞) ∧
        ∫⁻ z in {z : S × T | max (f₁ z.1) (f₂ z.2) ≤ 1}, min (f z : ℝ≥0∞) 1 ∂μ.prod ν < ∞ := by
  exact Kallenberg.Internal.PointProcesses.ae_lintegral_prod_lt_top_iff_of_intensities hξ hη hind hf

/-- Check of 15.21: the value `∞` must be excluded in the criterion. On two points, with
`μ = δ₀ + δ₁` and `f = ∞` at `(0, 1)` only, the function `f` is non-diagonal and the three
conditions hold, but `ξ η f = ∞` with positive probability. -/
theorem not_ae_lintegral_prod_lt_top_of_eq_top {ξ η : Ω → Measure Bool} {μ : Measure Bool}
    (hμ : μ = Measure.dirac false + Measure.dirac true) (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η μ P)
    (hind : IndepFun ξ η P) {f : Bool × Bool → ℝ≥0∞} (hf : f = fun z ↦ if z = (false, true) then ∞ else 0) :
    (∀ x, f (x, x) = 0) ∧ (∀ x, max (truncMarginalFst μ f x) (truncMarginalSnd μ f x) ≤ 1) ∧
      ∫⁻ z, min (f z) 1 ∂μ.prod μ = 1 ∧ ¬ ∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (η ω) < ∞ := by
  exact Kallenberg.Internal.PointProcesses.not_ae_lintegral_prod_lt_top_of_eq_top hμ hξ hη hind hf

/-! ### Lemma 15.22: Poisson moments -/

/-- [kallenberg2021], Lemma 15.22 (i): `E ψ(ξ f) = ψ (μ (ψ ∘ f))` with `ψ x = 1 - e^{-x}`, for a
Poisson process `ξ` with intensity `μ` and a measurable `f : S → [0, ∞]`. -/
theorem lintegral_oneSubExpNeg_poisson {ξ : Ω → Measure S} {μ : Measure S} (hξ : IsPoissonProcess ξ μ P) {f : S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂ξ ω) ∂P =
      ENNReal.oneSubExpNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ) := by
  exact Kallenberg.Internal.PointProcesses.lintegral_oneSubExpNeg_poisson hξ hf

/-- [kallenberg2021], Lemma 15.22 (ii): `P {ξ B > 0} = ψ (μ B)` for every measurable set `B`, also
when `μ B = ∞`. -/
theorem measure_poisson_pos {ξ : Ω → Measure S} {μ : Measure S} (hξ : IsPoissonProcess ξ μ P) {B : Set S}
    (hB : MeasurableSet B) : P {ω | 0 < ξ ω B} = ENNReal.oneSubExpNeg (μ B) := by
  exact Kallenberg.Internal.PointProcesses.measure_poisson_pos hξ hB

/-- [kallenberg2021], Lemma 15.22 (iii), first identity: `E (ξ f)² = μ f² + (μ f)²` in `[0, ∞]`, for
a measurable `f : S → [0, ∞]`. -/
theorem lintegral_sq_poisson {ξ : Ω → Measure S} {μ : Measure S} (hξ : IsPoissonProcess ξ μ P) {f : S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ s, f s ∂ξ ω) ^ 2 ∂P = ∫⁻ s, f s ^ 2 ∂μ + (∫⁻ s, f s ∂μ) ^ 2 := by
  exact Kallenberg.Internal.PointProcesses.lintegral_sq_poisson hξ hf

variable {ξ : Ω → Measure S} {η : Ω → Measure T} {μ : Measure S} {ν : Measure T}

/-- [kallenberg2021], Lemma 15.22 (iii), second identity: `E ξ η f = μ² f` in `[0, ∞]`, for
**independent** Poisson processes `ξ`, `η`, as in Theorem 15.21. The intensities `μ` and `ν` may
differ; the identity of the book is the case `S = T`, `μ = ν`. -/
theorem lintegral_lintegral_prod_poisson (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P)
    (hind : IndepFun ξ η P) {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ z, f z ∂(ξ ω).prod (η ω) ∂P = ∫⁻ z, f z ∂μ.prod ν := by
  exact Kallenberg.Internal.PointProcesses.lintegral_lintegral_prod_poisson hξ hη hind hf

/-- [kallenberg2021], Lemma 15.22 (iv): `E (ξ η f)² = μ² f² + μ (μ₁ f)² + μ (μ₂ f)² + (μ² f)²` in
`[0, ∞]`, for **independent** Poisson processes `ξ`, `η`. Here `μ₁` integrates the first coordinate
and `μ₂` the second. The intensities `μ` and `ν` may differ; the identity of the book is the case
`S = T`, `μ = ν`. -/
theorem lintegral_sq_lintegral_prod_poisson (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P)
    (hind : IndepFun ξ η P) {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ^ 2 ∂P =
      ∫⁻ z, f z ^ 2 ∂μ.prod ν + ∫⁻ t, (∫⁻ s, f (s, t) ∂μ) ^ 2 ∂ν + ∫⁻ s, (∫⁻ t, f (s, t) ∂ν) ^ 2 ∂μ +
        (∫⁻ z, f z ∂μ.prod ν) ^ 2 := by
  exact Kallenberg.Internal.PointProcesses.lintegral_sq_lintegral_prod_poisson hξ hη hind hf

/-- Check of 15.22 (iii): the independence of `ξ` and `η` cannot be dropped in the second identity.
For `μ = δ_s` and `f = 1`, the right side is `1`, but `E ξ² f = 2`. -/
theorem lintegral_lintegral_prod_self_dirac {s : S} (hξ : IsPoissonProcess ξ (Measure.dirac s) P) :
    ∫⁻ _, 1 ∂(Measure.dirac s).prod (Measure.dirac s) = 1 ∧ ∫⁻ ω, ∫⁻ _, 1 ∂(ξ ω).prod (ξ ω) ∂P = 2 := by
  exact Kallenberg.Internal.PointProcesses.lintegral_lintegral_prod_self_dirac hξ

/-! ### Lemma 15.23: tail estimate -/

/-- [kallenberg2021], Lemma 15.23, with the constant `1/8`: for independent Poisson processes `ξ`,
`η` and a measurable `f : S × T → [0, 1]` with `μ² f < ∞`, we have
`P {ξ η f > μ² f / 2} ≥ ψ (μ² f / (1 + f₁* ∨ f₂*)) / 8`. Here `f₁*` and `f₂*` are the essential
suprema of `f₁(s) = ∫ f(s, t) ν(dt)` and `f₂(t) = ∫ f(s, t) μ(ds)`; if one of them is infinite, the
right side is `0`. The statement of the book is the case `S = T`, `μ = ν`. -/
theorem oneSubExpNeg_div_le_measure_lintegral_prod_gt (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P)
    (hind : IndepFun ξ η P) {f : S × T → ℝ≥0∞} (hf : Measurable f) (hf_le : ∀ z, f z ≤ 1)
    (hfin : ∫⁻ z, f z ∂μ.prod ν < ∞) :
    ENNReal.oneSubExpNeg ((∫⁻ z, f z ∂μ.prod ν) /
        (1 + max (essSup (fun s ↦ ∫⁻ t, f (s, t) ∂ν) μ) (essSup (fun t ↦ ∫⁻ s, f (s, t) ∂μ) ν))) / 8 ≤
      P {ω | (∫⁻ z, f z ∂μ.prod ν) / 2 < ∫⁻ z, f z ∂(ξ ω).prod (η ω)} := by
  exact Kallenberg.Internal.PointProcesses.oneSubExpNeg_div_le_measure_lintegral_prod_gt hξ hη hind hf hf_le hfin

end DoubleIntegrals

/-! ### Lemma 15.24: decoupling -/

section Decoupling

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {ξ η : Ω → Measure S} {μ : Measure S}

/-- [kallenberg2021], Lemma 15.24, upper bound, with the constant `4`: for independent Poisson
processes `ξ`, `η` with the same intensity and a measurable, non-diagonal `f : S² → [0, ∞]`, we have
`E ψ(ξ² f) ≤ 4 E ψ(ξ η f)`. Atoms of the intensity are allowed. -/
theorem lintegral_oneSubExpNeg_prod_self_le (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η μ P)
    (hind : IndepFun ξ η P) {f : S × S → ℝ≥0∞} (hf : Measurable f) (hdiag : ∀ x, f (x, x) = 0) :
    ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (ξ ω)) ∂P ≤
      4 * ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ∂P := by
  exact Kallenberg.Internal.PointProcesses.lintegral_oneSubExpNeg_prod_self_le hξ hη hind hf hdiag

/-- [kallenberg2021], Lemma 15.24, lower bound, with the constant `4`: for independent Poisson
processes `ξ`, `η` with the same intensity and a measurable `f : S² → [0, ∞]`, we have
`E ψ(ξ η f) ≤ 4 E ψ(ξ² f)`. For this bound `f` need not be non-diagonal. -/
theorem lintegral_oneSubExpNeg_prod_le (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η μ P)
    (hind : IndepFun ξ η P) {f : S × S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ∂P ≤
      4 * ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (ξ ω)) ∂P := by
  exact Kallenberg.Internal.PointProcesses.lintegral_oneSubExpNeg_prod_le hξ hη hind hf

/-- Check of 15.24: the upper bound needs a non-diagonal `f`. For `μ = c δ_s` and `f = 1`, the left
side is at least `ψ(1) ψ(c)` and `E ψ(ξ η f)` is at most `ψ(c)²`, so that no constant works for all
`c > 0`. -/
theorem lintegral_oneSubExpNeg_prod_dirac {c : ℝ≥0} {s : S} (hξ : IsPoissonProcess ξ (c • Measure.dirac s) P)
    (hη : IsPoissonProcess η (c • Measure.dirac s) P) (hind : IndepFun ξ η P) :
    ENNReal.oneSubExpNeg 1 * ENNReal.oneSubExpNeg c ≤
        ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ _, 1 ∂(ξ ω).prod (ξ ω)) ∂P ∧
      ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ _, 1 ∂(ξ ω).prod (η ω)) ∂P ≤ ENNReal.oneSubExpNeg c ^ 2 := by
  exact Kallenberg.Internal.PointProcesses.lintegral_oneSubExpNeg_prod_dirac hξ hη hind

end Decoupling

end Kallenberg

