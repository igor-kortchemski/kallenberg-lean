/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GeneratorDuality
public import Kallenberg.MalliavinCalculus.MalliavinOperators
public import Kallenberg.Internal.MalliavinCalculus.ExponentTransfer
import all Kallenberg.Internal.MalliavinCalculus.ExponentTransfer -- private comparison of the graphs for two exponents
public import Kallenberg.Internal.MalliavinCalculus.HilbertCompletion
public import Kallenberg.Internal.MalliavinCalculus.NumberOperator
public import Kallenberg.Internal.MalliavinCalculus.SmoothDivergence
public import Kallenberg.Internal.MalliavinCalculus.SupportTest
public import Kallenberg.Internal.StochasticCalculus.DerivativeExitChecks
public import Kallenberg.Internal.WienerChaos.WickMean
import all Kallenberg.Internal.WienerChaos.WickMean -- private Hölder triple with exponents four, four and two

/-! # Auxiliary results: Product rule on gradients with fourth moments

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GeneratorCalculus`.

The second order chain rule for the Ornstein--Uhlenbeck generator follows from the first order chain
rule in `L⁴` for the function and for its first partial derivatives, and from the product rule for
the divergence. The case of an incomplete space is reduced to its completion. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace UniformSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The product rule for the divergence of `ξ • Y`, when `ξ` is bounded with a derivative in `L⁴`,
and `Y` is in `L⁴`. -/
theorem GeneratorProduct.divergence_smul [IsProbabilityMeasure P] [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {ξ γ : Ω → ℝ} {U Y : Ω → H} (hξ : HasMalliavinDerivative ζ P 4 ξ U) {C : ℝ}
    (hC : ∀ ω, ‖ξ ω‖ ≤ C) (hY : MemLp Y 4 P) (hd : HasDivergence ζ P Y γ) :
    HasDivergence ζ P (fun ω ↦ ξ ω • Y ω) (fun ω ↦ ξ ω * γ ω - inner ℝ (U ω) (Y ω)) := by
  have hpqr : ENNReal.HolderTriple 4 4 2 := Kallenberg.Internal.WienerChaos.WickMean.holderTriple_four_four_two
  have hinner : MemLp (fun ω ↦ inner ℝ (U ω) (Y ω)) 2 P := by
    refine (hξ.2.1.1.norm.mul hY.norm).of_le_mul (c := 1) (hξ.2.1.1.aestronglyMeasurable.inner hY.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    simpa using norm_inner_le_norm (𝕜 := ℝ) (U ω) (Y ω)
  have hmul : MemLp (fun ω ↦ ξ ω * γ ω) 2 P := by
    refine hd.2.1.1.of_le_mul (c := C) (hξ.1.1.aestronglyMeasurable.mul hd.2.1.1.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _)
  exact hasDivergence_smul hζ hζm (hasMalliavinDerivative_mono (by norm_num) hξ) hd
    ⟨hξ.1.1.smul hY,hξ.1.2.smul hd.1.2⟩ ⟨hmul.sub hinner, (hξ.1.2.mul hd.2.1.2).sub (hξ.2.1.2.inner hd.1.2)⟩

/-- The second order chain rule for the generator, for a process with measurable coordinates on a
complete space. -/
private theorem GeneratorProduct.comp_complete [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {n : ℕ} {ξ η : Fin n → Ω → ℝ} {U : Fin n → Ω → H}
    (hξ : ∀ i, HasMalliavinDerivative ζ P 4 (ξ i) (U i)) (hη : ∀ i, HasOrnsteinUhlenbeckGenerator hζ (ξ i) (η i))
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hf₁ : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C)
    (hf₂ : ∃ C : ℝ, ∀ i j x, ‖partialDeriv i (partialDeriv j f) x‖ ≤ C) :
    HasOrnsteinUhlenbeckGenerator hζ (fun ω ↦ f (fun l ↦ ξ l ω))
      (fun ω ↦ ∑ i, ∑ j, partialDeriv i (partialDeriv j f) (fun l ↦ ξ l ω) * inner ℝ (U i ω) (U j ω) +
        ∑ i, partialDeriv i f (fun l ↦ ξ l ω) * η i ω) := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C₁, hC₁⟩ := hf₁
  obtain ⟨C₂, hC₂⟩ := hf₂
  have hU (i : Fin n) : HasDivergence ζ P (U i) (fun ω ↦ -η i ω) := by
    obtain ⟨V, hV, hd⟩ := (hasOrnsteinUhlenbeckGenerator_iff_hasDivergence_neg hζ).1 (hη i)
    exact hd.congr (SupportTest.unique hζ hζm hV (hasMalliavinDerivative_mono (by norm_num) (hξ i)) (ae_eq_refl _))
      (ae_eq_refl _)
  have hF := hasMalliavinDerivative_chain_rule hζ hζm (p := 4) (by norm_num) (by norm_num) (hf.of_le (by norm_num))
    ⟨C₁, hC₁⟩ hξ
  have hg (j : Fin n) := hasMalliavinDerivative_chain_rule hζ hζm (p := 4) (by norm_num) (by norm_num)
    (Kallenberg.Internal.StochasticCalculus.contDiff_partialDeriv (m := 1) j hf (by norm_num)) ⟨C₂, fun i ↦ hC₂ i j⟩ hξ
  have hsum := SmoothDivergence.finsetSum Finset.univ fun j _ ↦
    GeneratorProduct.divergence_smul hζ hζm (hg j) (fun ω ↦ hC₁ j _) (hξ j).2.1.1 (hU j)
  refine (hasOrnsteinUhlenbeckGenerator_iff_hasDivergence_neg hζ).2
    ⟨_, hasMalliavinDerivative_mono (by norm_num) hF, hsum.congr (ae_eq_refl _) (.of_forall fun ω ↦ ?_)⟩
  simp only [sum_inner, real_inner_smul_left, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  ring

/-- The second order chain rule for the Ornstein--Uhlenbeck generator, for variables `ξ_i` in its
domain with a Malliavin derivative in `L⁴`. The space need not be complete, and the dimension may be
zero. -/
theorem GeneratorProduct.comp {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ}
    {ξ η : Fin n → Ω → ℝ} {U : Fin n → Ω → H} (hξ : ∀ i, HasMalliavinDerivative ζ P 4 (ξ i) (U i))
    (hη : ∀ i, HasOrnsteinUhlenbeckGenerator hζ (ξ i) (η i)) {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hf₁ : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C) (hf₂ : ∃ C : ℝ, ∀ i j x, ‖partialDeriv i (partialDeriv j f) x‖ ≤ C) :
    HasOrnsteinUhlenbeckGenerator hζ (fun ω ↦ f (fun l ↦ ξ l ω))
      (fun ω ↦ ∑ i, ∑ j, partialDeriv i (partialDeriv j f) (fun l ↦ ξ l ω) * inner ℝ (U i ω) (U j ω) +
        ∑ i, partialDeriv i f (fun l ↦ ξ l ω) * η i ω) := by
  obtain ⟨Z, hz, hZm, -, hgen, hder⟩ := HilbertCompletion.extend hζ
  have h := GeneratorProduct.comp_complete hz hZm (fun i ↦ hder 4 _ _ (hξ i)) (fun i ↦ (hgen _ _).1 (hη i)) hf hf₁ hf₂
  simp only [Completion.inner_coe] at h
  exact (hgen _ _).2 h

/-- Generalization of [kallenberg2021], Corollary 21.27: the second order chain rule for variables
`ξ_i` in the domain of `L` with a Malliavin derivative in `L⁴`. No second derivative is needed. The
dimension may be zero. -/
theorem hasOrnsteinUhlenbeckGenerator_comp_of_hasMalliavinDerivative {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ}
    {ξ η : Fin n → Ω → ℝ} {U : Fin n → Ω → H} (hξ : ∀ i, HasMalliavinDerivative ζ P 4 (ξ i) (U i))
    (hη : ∀ i, HasOrnsteinUhlenbeckGenerator hζ (ξ i) (η i)) {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hf₁ : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C) (hf₂ : ∃ C : ℝ, ∀ i j x, ‖partialDeriv i (partialDeriv j f) x‖ ≤ C) :
    HasOrnsteinUhlenbeckGenerator hζ (fun ω ↦ f (fun l ↦ ξ l ω))
      (fun ω ↦ ∑ i, ∑ j, partialDeriv i (partialDeriv j f) (fun l ↦ ξ l ω) * inner ℝ (U i ω) (U j ω) +
        ∑ i, partialDeriv i f (fun l ↦ ξ l ω) * η i ω) :=
  GeneratorProduct.comp hζ hξ hη hf hf₁ hf₂

end Kallenberg.Internal.MalliavinCalculus
