/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.AdjointTests
public import Kallenberg.Internal.MalliavinCalculus.ProductStein
import Kallenberg.Internal.MalliavinCalculus.TensorSections
import all Kallenberg.Internal.MalliavinCalculus.TensorSections -- private finite-sum measurability helper
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results: Divergence of all smooth sums

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The divergence of a smooth cylinder variable times a fixed vector, for any smooth derivative of
the variable. -/
theorem SmoothDivergence.single {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {ξ : Ω → ℝ} {U : Ω → H}
    (hU : IsSmoothCylinderDerivative ζ ξ U) (h : H) :
    HasDivergence ζ P (fun ω ↦ ξ ω • h) (fun ω ↦ ξ ω * ζ h ω - inner ℝ (U ω) h) := by
  let holderTripleFourFourTwo : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := {
    inv_add_inv_eq_inv := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (by norm_num) (by norm_num)]
      exact ENNReal.mul_inv_cancel_left (by norm_num) (by norm_num) }
  have hD2 : HasMalliavinDerivative ζ P 2 ξ U :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (by norm_num) hU
  have hξ4 : MemLp ξ 4 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
      hζ (p := 4) (by norm_num) hU).1.1
  have hζ4 : MemGaussianLp ζ (ζ h) 4 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
      hζ (p := 4) (by norm_num) (isSmoothCylinderDerivative_coordinate ζ h)).1
  have hUh2 : MemLp (fun ω ↦ inner ℝ (U ω) h) 2 P := hD2.2.1.1.inner_const h
  have hY : MemGaussianLp ζ (fun ω ↦ ξ ω • h) 2 P :=
    ⟨(ContinuousLinearMap.toSpanSingleton ℝ h).comp_memLp' hD2.1.1, hD2.1.2.smul_const h⟩
  have hγ : MemGaussianLp ζ (fun ω ↦ ξ ω * ζ h ω - inner ℝ (U ω) h) 2 P :=
    ⟨(hξ4.fun_mul hζ4.1).sub hUh2,
      (hD2.1.2.mul hζ4.2).sub (hD2.2.1.2.inner aestronglyMeasurable_const)⟩
  refine AdjointTests.ofSmooth hζ hζm hY hγ fun η V hV ↦ ?_
  have hη2 : MemLp η 2 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
      hζ (p := 2) (by norm_num) hV).1.1
  have hi : Integrable (fun ω ↦ ξ ω * η ω * ζ h ω) P := ProductStein.triple hζ hU hV h
  have hi' : Integrable (fun ω ↦ η ω * inner ℝ (U ω) h) P := hη2.integrable_mul hUh2
  calc
    ∫ ω, inner ℝ (V ω) (ξ ω • h) ∂P = ∫ ω, ξ ω * inner ℝ (V ω) h ∂P := by
      simp only [real_inner_smul_right]
    _ = (∫ ω, ξ ω * η ω * ζ h ω ∂P) - ∫ ω, η ω * inner ℝ (U ω) h ∂P := by
      rw [integral_mul_smoothCylinderDerivative hζ hU hV h, add_sub_cancel_right]
    _ = ∫ ω, (ξ ω * η ω * ζ h ω - η ω * inner ℝ (U ω) h) ∂P := (integral_sub hi hi').symm
    _ = ∫ ω, η ω * (ξ ω * ζ h ω - inner ℝ (U ω) h) ∂P := by
      congr 1 with ω
      ring

/-- Divergences add over finite families, including the empty one. -/
theorem SmoothDivergence.finsetSum {ι : Type*} (s : Finset ι) {ζ : H → Ω → ℝ} {P : Measure Ω}
    {Y : ι → Ω → H} {γ : ι → Ω → ℝ} (hY : ∀ i ∈ s, HasDivergence ζ P (Y i) (γ i)) :
    HasDivergence ζ P (fun ω ↦ ∑ i ∈ s, Y i ω) (fun ω ↦ ∑ i ∈ s, γ i ω) := by
  classical
  refine ⟨⟨memLp_finsetSum s fun i hi ↦ (hY i hi).1.1,
      aestronglyMeasurable_finset_sum' (m := processMeasurableSpace ζ) (μ := P)
        (s := s) (f := Y) fun i hi ↦ (hY i hi).1.2⟩,
    ⟨memLp_finsetSum s fun i hi ↦ (hY i hi).2.1.1,
      aestronglyMeasurable_finset_sum' (m := processMeasurableSpace ζ) (μ := P)
        (s := s) (f := γ) fun i hi ↦ (hY i hi).2.1.2⟩, fun η V hV ↦ ?_⟩
  have hl (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ inner ℝ (V ω) (Y i ω)) P := by
    have hV2 : MemLp V 2 P := hV.2.1.1
    have hY2 : MemLp (Y i) 2 P := (hY i hi).1.1
    refine (L2.integrable_inner (𝕜 := ℝ) (hV2.toLp V) (hY2.toLp (Y i))).congr ?_
    filter_upwards [hV2.coeFn_toLp, hY2.coeFn_toLp] with ω hVω hYω
    rw [hVω, hYω]
  have hr (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ η ω * γ i ω) P :=
    hV.1.1.integrable_mul (hY i hi).2.1.1
  simp only [inner_sum, Finset.mul_sum]
  rw [integral_finsetSum s hl, integral_finsetSum s hr]
  exact Finset.sum_congr rfl fun i hi ↦ (hY i hi).2.2 η V hV

/-- The divergence formula for a given representation of a smooth Hilbert-valued element, with any
smooth derivatives of its scalar factors. -/
theorem SmoothDivergence.sum {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {n : ℕ} {ξ : Fin n → Ω → ℝ}
    {U : Fin n → Ω → H} (h : Fin n → H) (hU : ∀ i, IsSmoothCylinderDerivative ζ (ξ i) (U i)) :
    HasDivergence ζ P (fun ω ↦ ∑ i, ξ i ω • h i)
      (fun ω ↦ ∑ i, (ξ i ω * ζ (h i) ω - inner ℝ (U i ω) (h i))) :=
  SmoothDivergence.finsetSum Finset.univ fun i _ ↦ SmoothDivergence.single hζ hζm (hU i) (h i)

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
  obtain ⟨n, ξ, h, hξ, hYξ⟩ := hY
  have hder (i : Fin n) : ∃ U, IsSmoothCylinderDerivative ζ (ξ i) U := by
    obtain ⟨k, a, f, hf, hb, hrepr⟩ := hξ i
    exact ⟨_, k, a, f, hf, hb, hrepr, rfl⟩
  choose U hU using hder
  have hγ := SmoothDivergence.sum hζ hζm h hU
  rw [← hYξ] at hγ
  refine ⟨_, hγ, fun n' ξ' h' U' hY' hU' ↦ ?_⟩
  have hγ' := SmoothDivergence.sum hζ hζm h' hU'
  rw [← hY'] at hγ'
  exact AdjointTests.unique hζ hζm hγ hγ'

end
end Kallenberg.Internal.MalliavinCalculus
