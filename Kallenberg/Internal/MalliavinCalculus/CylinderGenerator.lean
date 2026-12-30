/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GeneratorDuality
public import Kallenberg.Internal.MalliavinCalculus.CylinderCutoff
public import Kallenberg.Internal.MalliavinCalculus.HilbertCompletion
public import Kallenberg.Internal.MalliavinCalculus.NumberOperator
public import Kallenberg.Internal.MalliavinCalculus.RankExtension
public import Kallenberg.Internal.MalliavinCalculus.SmoothDivergence
import Kallenberg.Internal.StochasticCalculus.DerivativeExitChecks

/-! # Auxiliary results: Elliptic formula with integrable Hessian

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GeneratorCalculus`.

The gradient of a `C²` cylinder variable is a finite sum of scalar variables times fixed vectors.
Each scalar variable is in the domain of the derivative as soon as the second partial derivatives
are square integrable along the Gaussian vector, which gives the divergence of the gradient. The
case of a general inner product space follows by passing to its completion. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The divergence of the gradient of a `C²` cylinder variable with bounded first partial
derivatives, when the second partial derivatives are square integrable along the Gaussian vector.
The vectors may be linearly dependent, and the dimension may be zero. -/
theorem CylinderGenerator.divergence [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {n : ℕ} (h : Fin n → H) {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hf₁ : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C)
    (hf₂ : ∀ i j, MemLp (fun ω ↦ partialDeriv i (partialDeriv j f) (fun l ↦ ζ (h l) ω)) 2 P) :
    HasDivergence ζ P (fun ω ↦ ∑ j, partialDeriv j f (fun l ↦ ζ (h l) ω) • h j)
      (fun ω ↦ ∑ j, partialDeriv j f (fun l ↦ ζ (h l) ω) * ζ (h j) ω -
        ∑ i, ∑ j, partialDeriv i (partialDeriv j f) (fun l ↦ ζ (h l) ω) * inner ℝ (h i) (h j)) := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hf₁
  have hvec : Measurable fun ω ↦ fun l ↦ ζ (h l) ω := Measurable.of_eval fun l ↦ hζm (h l)
  have hg (j : Fin n) : ContDiff ℝ 1 (partialDeriv j f) :=
    Kallenberg.Internal.StochasticCalculus.contDiff_partialDeriv j hf (by norm_num)
  have hdiv := SmoothDivergence.finsetSum Finset.univ fun j _ ↦
    RankExtension.single hζ hζm (CylinderCutoff.graph hζ one_le_two (by norm_num) h (partialDeriv j f) (hg j)
      (MemLp.of_bound ((hg j).continuous.measurable.comp hvec).aestronglyMeasurable C (.of_forall fun ω ↦ hC j _))
      fun i ↦ hf₂ i j) (h j)
  convert hdiv using 2 with ω
  simp only [sum_inner, real_inner_smul_left, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

/-- For the generator formula of [kallenberg2021], Theorem 21.26, let `ξ = f (ζ h_1, …, ζ h_n)`,
where `f` is `C²` with bounded first partial derivatives. Write `z = (ζ h_1, …, ζ h_n)` and suppose
each `∂ᵢ∂ⱼ f(z)` is square integrable, for instance bounded. Then `ξ` is in the domain of `L`, with
`L ξ = ∑_{i,j} ∂ᵢ∂ⱼ f(z) ⟨h_i, h_j⟩ - ∑_i ∂ᵢ f(z) ζ h_i`. Being `C¹` with bounded first partial
derivatives is insufficient by itself for membership in the domain. -/
theorem hasOrnsteinUhlenbeckGenerator_cylinder {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ} (h : Fin n → H)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hf₁ : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C)
    (hf₂ : ∀ i j, MemLp (fun ω ↦ partialDeriv i (partialDeriv j f) (fun l ↦ ζ (h l) ω)) 2 P) :
    HasOrnsteinUhlenbeckGenerator hζ (fun ω ↦ f (fun l ↦ ζ (h l) ω))
      (fun ω ↦ ∑ i, ∑ j, partialDeriv i (partialDeriv j f) (fun l ↦ ζ (h l) ω) * inner ℝ (h i) (h j) -
        ∑ i, partialDeriv i f (fun l ↦ ζ (h l) ω) * ζ (h i) ω) := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, hz, hZm, hZ, hL, -⟩ := HilbertCompletion.extend hζ
  let k : Fin n → UniformSpace.Completion H := fun i ↦ (h i : UniformSpace.Completion H)
  have hk : ∀ᵐ ω ∂P, ∀ l, Z (k l) ω = ζ (h l) ω := ae_all_iff.2 fun l ↦ hZ (h l)
  have hf₂' (i j : Fin n) : MemLp (fun ω ↦ partialDeriv i (partialDeriv j f) (fun l ↦ Z (k l) ω)) 2 P := by
    refine (hf₂ i j).ae_eq ?_
    filter_upwards [hk] with ω hω
    simp only [hω]
  have hD : HasMalliavinDerivative Z P 2 (fun ω ↦ f (fun l ↦ Z (k l) ω))
      (fun ω ↦ ∑ i, partialDeriv i f (fun l ↦ Z (k l) ω) • k i) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hz (by norm_num)
      ⟨n, k, f, hf.of_le (by norm_num), hf₁, rfl, rfl⟩
  have hgen : HasOrnsteinUhlenbeckGenerator hz (fun ω ↦ f (fun l ↦ Z (k l) ω))
      (fun ω ↦ ∑ i, ∑ j, partialDeriv i (partialDeriv j f) (fun l ↦ Z (k l) ω) * inner ℝ (k i) (k j) -
        ∑ i, partialDeriv i f (fun l ↦ Z (k l) ω) * Z (k i) ω) := by
    refine (hasOrnsteinUhlenbeckGenerator_iff_hasDivergence_neg hz).2 ⟨_, hD, ?_⟩
    simpa only [neg_sub] using CylinderGenerator.divergence hz hZm k hf hf₁ hf₂'
  obtain ⟨x, y, hx, hy, hxy⟩ := hgen
  refine (hL _ _).2 ⟨x, y, hx.trans ?_, hy.trans ?_, hxy⟩
  · filter_upwards [hk] with ω hω
    simp only [hω]
  · filter_upwards [hk] with ω hω
    simp only [hω, k, UniformSpace.Completion.inner_coe]

end Kallenberg.Internal.MalliavinCalculus
