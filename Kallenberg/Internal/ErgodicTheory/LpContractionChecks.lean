/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsContractions

/-! # Auxiliary results

Two checks: composition with a measure preserving map, and an operator on two points.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.L1LinftyContractions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {θ : S → S}

/-- Composition with a measure-preserving map is a positive contraction on `L^p`, for every `p` in
`[1, ∞]`. -/
theorem isPositiveLpContraction_compMeasurePreserving {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hθ : MeasurePreserving θ μ μ) :
    IsPositiveLpContraction (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ θ hθ).toContinuousLinearMap where
  nonneg f hf := by
    rw [← Lp.coeFn_nonneg] at hf ⊢
    filter_upwards [Lp.coeFn_compMeasurePreserving (E := ℝ) (p := p) f hθ,
      hθ.quasiMeasurePreserving.ae hf] with s hs hfs
    exact hfs.trans_eq hs.symm
  norm_le f :=
    (Lp.norm_compMeasurePreserving (E := ℝ) (p := p) f hθ).le

/-- [kallenberg2021], before Lemma 26.1: composition with a map preserving `μ` is a positive
`L¹`-`L^∞`-contraction on all the spaces `L^p`, `1 ≤ p ≤ ∞`. -/
theorem isPositiveL1LinftyContraction_compMeasurePreserving (hθ : MeasurePreserving θ μ μ) :
    IsPositiveL1LinftyContraction fun p [Fact (1 ≤ p)] ↦
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ θ hθ).toContinuousLinearMap := by
  refine ⟨fun p _ ↦ isPositiveLpContraction_compMeasurePreserving (p := p) hθ, ?_⟩
  intro p q _ _ f g hfg
  filter_upwards [Lp.coeFn_compMeasurePreserving (E := ℝ) (p := p) f hθ,
    Lp.coeFn_compMeasurePreserving (E := ℝ) (p := q) g hθ,
    hθ.quasiMeasurePreserving.ae_eq_comp (δ := ℝ) hfg] with s hsf hsg hfgθ
  exact hsf.trans (hfgθ.trans hsg.symm)

section TwoPoints

private def boolCollapseFun (f : Bool → ℝ) : Bool → ℝ :=
  fun b => if b then 0 else f false + f true

private def boolCollapseFunₗ : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) where
  toFun := boolCollapseFun
  map_add' f g := by
    funext b
    cases b
    · simp [boolCollapseFun, Pi.add_apply]
      ring
    · simp [boolCollapseFun]
  map_smul' c f := by
    funext b
    cases b
    · simp [boolCollapseFun, Pi.smul_apply, smul_eq_mul, mul_add]
    · simp [boolCollapseFun]

private noncomputable def boolCollapseLinearMap :
    Lp ℝ 1 (Measure.count : Measure Bool) →ₗ[ℝ] Lp ℝ 1 (Measure.count : Measure Bool) where
  toFun f :=
    (MemLp.of_discrete (f := boolCollapseFun (f : Bool → ℝ)) (p := 1)
      (μ := (Measure.count : Measure Bool))).toLp (boolCollapseFun (f : Bool → ℝ))
  map_add' f g := by
    let μ : Measure Bool := Measure.count
    have hfg : ((f + g : Lp ℝ 1 μ) : Bool → ℝ) = (f : Bool → ℝ) + (g : Bool → ℝ) := by
      funext b
      exact Measure.ae_count_iff.1 (Lp.coeFn_add f g) b
    have hfun : boolCollapseFun ((f + g : Lp ℝ 1 μ) : Bool → ℝ) =
        boolCollapseFun (f : Bool → ℝ) + boolCollapseFun (g : Bool → ℝ) := by
      rw [hfg]
      exact boolCollapseFunₗ.map_add (f : Bool → ℝ) (g : Bool → ℝ)
    calc
      (MemLp.of_discrete (f := boolCollapseFun ((f + g : Lp ℝ 1 μ) : Bool → ℝ)) (p := 1)
          (μ := μ)).toLp (boolCollapseFun ((f + g : Lp ℝ 1 μ) : Bool → ℝ))
          = (MemLp.of_discrete
              (f := boolCollapseFun (f : Bool → ℝ) + boolCollapseFun (g : Bool → ℝ)) (p := 1)
              (μ := μ)).toLp (boolCollapseFun (f : Bool → ℝ) + boolCollapseFun (g : Bool → ℝ)) := by
              exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq hfun)
      _ = (MemLp.of_discrete (f := boolCollapseFun (f : Bool → ℝ)) (p := 1) (μ := μ)).toLp
            (boolCollapseFun (f : Bool → ℝ)) +
          (MemLp.of_discrete (f := boolCollapseFun (g : Bool → ℝ)) (p := 1) (μ := μ)).toLp
            (boolCollapseFun (g : Bool → ℝ)) := by
              exact MemLp.toLp_add _ _
  map_smul' c f := by
    let μ : Measure Bool := Measure.count
    have hcf : ((c • f : Lp ℝ 1 μ) : Bool → ℝ) = c • (f : Bool → ℝ) := by
      funext b
      exact Measure.ae_count_iff.1 (Lp.coeFn_smul c f) b
    have hfun : boolCollapseFun ((c • f : Lp ℝ 1 μ) : Bool → ℝ) =
        c • boolCollapseFun (f : Bool → ℝ) := by
      rw [hcf]
      exact boolCollapseFunₗ.map_smul c (f : Bool → ℝ)
    calc
      (MemLp.of_discrete (f := boolCollapseFun ((c • f : Lp ℝ 1 μ) : Bool → ℝ)) (p := 1)
          (μ := μ)).toLp (boolCollapseFun ((c • f : Lp ℝ 1 μ) : Bool → ℝ))
          = (MemLp.of_discrete (f := c • boolCollapseFun (f : Bool → ℝ)) (p := 1)
              (μ := μ)).toLp (c • boolCollapseFun (f : Bool → ℝ)) := by
              exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq hfun)
      _ = c • (MemLp.of_discrete (f := boolCollapseFun (f : Bool → ℝ)) (p := 1)
              (μ := μ)).toLp (boolCollapseFun (f : Bool → ℝ)) := by
              exact MemLp.toLp_const_smul c _

private lemma coeFn_boolCollapseLinearMap (f : Lp ℝ 1 (Measure.count : Measure Bool)) :
    ∀ b : Bool, (boolCollapseLinearMap f : Bool → ℝ) b =
      boolCollapseFun (f : Bool → ℝ) b := fun b =>
  Measure.ae_count_iff.1
    (MemLp.coeFn_toLp (MemLp.of_discrete (f := boolCollapseFun (f : Bool → ℝ)) (p := 1)
      (μ := (Measure.count : Measure Bool)))) b

private lemma norm_boolCollapseLinearMap_le (f : Lp ℝ 1 (Measure.count : Measure Bool)) :
    ‖boolCollapseLinearMap f‖ ≤ ‖f‖ := by
  have hT : ‖boolCollapseLinearMap f‖ = |(f : Bool → ℝ) false + (f : Bool → ℝ) true| := by
    rw [L1.norm_eq_integral_norm, integral_count]
    simp [coeFn_boolCollapseLinearMap, boolCollapseFun, Real.norm_eq_abs]
  have hf : ‖f‖ = |(f : Bool → ℝ) false| + |(f : Bool → ℝ) true| := by
    rw [L1.norm_eq_integral_norm, integral_count]
    simp [Real.norm_eq_abs]
    rw [add_comm]
  rw [hT, hf]
  exact abs_add_le _ _

private noncomputable def boolCollapseL :
    Lp ℝ 1 (Measure.count : Measure Bool) →L[ℝ] Lp ℝ 1 (Measure.count : Measure Bool) :=
  boolCollapseLinearMap.mkContinuous 1 fun f => by
    rw [one_mul]
    exact norm_boolCollapseLinearMap_le f

private lemma isPositiveLpContraction_boolCollapseL :
    IsPositiveLpContraction boolCollapseL where
  nonneg f hf := by
    rw [← Lp.coeFn_nonneg] at hf ⊢
    have hfe : ∀ b : Bool, 0 ≤ (f : Bool → ℝ) b := Measure.ae_count_iff.1 hf
    change ∀ᵐ x ∂(Measure.count : Measure Bool), 0 ≤ (boolCollapseL f : Bool → ℝ) x
    rw [Measure.ae_count_iff]
    intro b
    change 0 ≤ (boolCollapseLinearMap f : Bool → ℝ) b
    rw [coeFn_boolCollapseLinearMap]
    cases b
    · simp only [boolCollapseFun, Bool.false_eq_true, ↓reduceIte]
      exact add_nonneg (hfe false) (hfe true)
    · simp [boolCollapseFun]
  norm_le f := norm_boolCollapseLinearMap_le f

private lemma not_isPositiveL1LinftyContractionOnL1_boolCollapseL :
    ¬ IsPositiveL1LinftyContractionOnL1 boolCollapseL := by
  let μ : Measure Bool := Measure.count
  let f₁ : Lp ℝ 1 μ := Lp.const 1 μ (1 : ℝ)
  have hf₁ : ∀ b : Bool, (f₁ : Bool → ℝ) b = 1 := fun b =>
    Measure.ae_count_iff.1 (Lp.coeFn_const (p := 1) (μ := μ) (c := (1 : ℝ))) b
  have hTval : (boolCollapseL f₁ : Bool → ℝ) false = 2 := by
    change (boolCollapseLinearMap f₁ : Bool → ℝ) false = 2
    rw [coeFn_boolCollapseLinearMap]
    simp [boolCollapseFun, hf₁]
    norm_num
  have hlower : (2 : ℝ≥0∞) ≤ eLpNorm (boolCollapseL f₁) ∞ μ := by
    have hae := Measure.ae_count_iff.1
      (ae_le_eLpNormEssSup (f := (boolCollapseL f₁ : Bool → ℝ)) (μ := μ)) false
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable (boolCollapseL f₁))] at hae
    rw [hTval] at hae
    have h2 : ‖(2 : ℝ)‖ₑ = (2 : ℝ≥0∞) := by
      simpa using (Real.enorm_natCast 2)
    rw [h2] at hae
    simpa [μ] using hae
  have hupper : eLpNorm f₁ ∞ μ ≤ 1 := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f₁)]
    have hbd : ∀ᵐ b ∂μ, ‖(f₁ : Bool → ℝ) b‖ ≤ 1 := by
      filter_upwards [Lp.coeFn_const (p := 1) (μ := μ) (c := (1 : ℝ))] with b hb
      rw [hb]
      simp
    simpa using eLpNormEssSup_le_of_ae_bound hbd
  intro h
  have hle := h.eLpNorm_top_le f₁
  have hcontra : (2 : ℝ≥0∞) ≤ 1 := hlower.trans (hle.trans hupper)
  norm_num at hcontra

/-- Check of `IsPositiveL1LinftyContractionOnL1`: it is stronger than being a positive
`L¹`-contraction. On two points of mass `1`, the operator that moves all the mass to one of them is
a positive `L¹`-contraction, and it sends the function `1` to a function with maximum `2`. -/
theorem exists_isPositiveLpContraction_not_isPositiveL1LinftyContractionOnL1 :
    ∃ T : Lp ℝ 1 (Measure.count : Measure Bool) →L[ℝ] Lp ℝ 1 (Measure.count : Measure Bool),
      IsPositiveLpContraction T ∧ ¬ IsPositiveL1LinftyContractionOnL1 T :=
  ⟨boolCollapseL, isPositiveLpContraction_boolCollapseL,
    not_isPositiveL1LinftyContractionOnL1_boolCollapseL⟩

end TwoPoints

end Kallenberg.Internal.ErgodicTheory
