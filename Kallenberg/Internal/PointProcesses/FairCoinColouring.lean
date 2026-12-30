/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.FinitePoissonModel
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Fair-coin colourings of pairs, averaging bounds for the `oneSubExpNeg` kernel, and product
integrals of independent Poisson processes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] FiniteModel.isProbabilityMeasure_finP

/-- The product of two infinite products of probability measures is the infinite product of the
products. -/
lemma infinitePi_pair {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : Measure S) (q : Measure T) [IsProbabilityMeasure ν] [IsProbabilityMeasure q] :
    ((Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ => q)).map
      (fun z : (ℕ → S) × (ℕ → T) => fun i : ℕ => (z.1 i, z.2 i)) =
        Measure.infinitePi fun _ : ℕ => ν.prod q := by
  apply Measure.eq_infinitePi
  intro s t ht
  let U : Set (↥s → S × T) := Set.univ.pi fun i => t i
  have hU : MeasurableSet U := .univ_pi fun i => ht i
  have hcyl : (s : Set ℕ).pi t = cylinder s U := by
    ext z
    simp [U, cylinder]
  rw [← Measure.infinitePi_pi (fun _ : ℕ => ν.prod q) (fun i _ => ht i),
    hcyl, Measure.infinitePi_cylinder (μ := fun _ : ℕ => ν.prod q) hU]
  let e := MeasurableEquiv.arrowProdEquivProdArrow S T ↥s
  let r : ((ℕ → S) × (ℕ → T)) → ((↥s → S) × (↥s → T)) :=
    Prod.map s.restrict s.restrict
  have hpre : (fun z : (ℕ → S) × (ℕ → T) => fun i : ℕ => (z.1 i, z.2 i)) ⁻¹'
      cylinder s U = r ⁻¹' (e.symm ⁻¹' U) := by
    rfl
  simp only [cylinder] at hpre ⊢
  rw [Measure.map_apply (by fun_prop) ((Finset.measurable_restrict s) hU),
    hpre, ← Measure.map_apply (by fun_prop : Measurable r) (e.symm.measurable hU)]
  have hr : (((Measure.infinitePi fun _ : ℕ => ν).prod
      (Measure.infinitePi fun _ : ℕ => q)).map r) =
      (Measure.pi fun _ : ↥s => ν).prod (Measure.pi fun _ : ↥s => q) := by
    rw [show r = Prod.map s.restrict s.restrict from rfl,
      ← Measure.map_prod_map _ _ (Finset.measurable_restrict _) (Finset.measurable_restrict _),
      Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  rw [hr]
  have hp : MeasurePreserving e.symm
      ((Measure.pi fun _ : ↥s => ν).prod (Measure.pi fun _ : ↥s => q))
      (Measure.pi fun _ : ↥s => ν.prod q) :=
    MeasurePreserving.symm e
      (measurePreserving_arrowProdEquivProdArrow S T ↥s (fun _ => ν) (fun _ => q))
  rw [← hp.map_eq, Measure.map_apply e.symm.measurable hU]

/-- The integral of the constant function `1` on a product measure equals the product of the total
masses. -/
lemma lintegral_one_prod {S : Type*} [MeasurableSpace S] (ρ σ : Measure S) [SFinite σ] :
    ∫⁻ _ : S × S, (1 : ℝ≥0∞) ∂ρ.prod σ = ρ Set.univ * σ Set.univ := by
  rw [lintegral_one, show (Set.univ : Set (S × S)) = Set.univ ×ˢ Set.univ by simp,
    Measure.prod_prod]

/-- The uniform probability measure on `Bool`. -/
noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private local instance fairCoin_isProbability : IsProbabilityMeasure fairCoin := by
  constructor
  simpa [fairCoin] using ENNReal.inv_two_add_inv_two

private lemma fairCoin_pair (a : ℝ≥0∞) :
    ∫⁻ p : Bool × Bool, (if p.1 = true ∧ p.2 = false then a else 0) ∂fairCoin.prod fairCoin = a / 4 := by
  have hset : MeasurableSet ({true} ×ˢ {false} : Set (Bool × Bool)) :=
    (measurableSet_singleton true).prod (measurableSet_singleton false)
  have hfun : (fun p : Bool × Bool => if p.1 = true ∧ p.2 = false then a else 0) =
      ({true} ×ˢ {false}).indicator (fun _ => a) := by
    funext p
    by_cases hp : p.1 = true ∧ p.2 = false
    · rw [Set.indicator_of_mem (show p ∈ ({true} ×ˢ {false} : Set (Bool × Bool)) from hp)]
      simp [hp]
    · rw [Set.indicator_of_notMem (show p ∉ ({true} ×ˢ {false} : Set (Bool × Bool)) from hp)]
      simp [hp]
  rw [hfun, lintegral_indicator hset, lintegral_const, Measure.restrict_apply_univ,
    Measure.prod_prod]
  simp [fairCoin]
  congr 1
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (by simp) (by simp)]

private lemma fairCoin_pair_integral (i j : ℕ) (hij : i ≠ j) (a : ℝ≥0∞) :
    ∫⁻ b : ℕ → Bool, (if b i = true ∧ b j = false then a else 0) ∂
      (Measure.infinitePi fun _ : ℕ => fairCoin) = a / 4 := by
  let g : Bool × Bool → ℝ≥0∞ := fun p => if p.1 = true ∧ p.2 = false then a else 0
  have hg : Measurable g := by
    apply Measurable.ite
    · exact ((measurableSet_singleton true).preimage measurable_fst).inter
        ((measurableSet_singleton false).preimage measurable_snd)
    · exact measurable_const
    · exact measurable_const
  calc
    (∫⁻ b : ℕ → Bool, (if b i = true ∧ b j = false then a else 0) ∂
        (Measure.infinitePi fun _ : ℕ => fairCoin)) =
        ∫⁻ p, g p ∂((Measure.infinitePi fun _ : ℕ => fairCoin).map fun b => (b i, b j)) := by
      rw [lintegral_map hg (by fun_prop)]
    _ = ∫⁻ p, g p ∂fairCoin.prod fairCoin := by
      rw [Measure.infinitePi_map_eval_prod hij]
    _ = a / 4 := fairCoin_pair a

private lemma lintegral_colour_average {S : Type*} (N : ℕ) (x : ℕ → S)
    (f : S × S → ℝ≥0∞) (hdiag : ∀ s, f (s, s) = 0) :
    (∫⁻ b : ℕ → Bool, (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      if b i = true ∧ b j = false then f (x i, x j) else 0) ∂
        (Measure.infinitePi fun _ : ℕ => fairCoin)) =
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f (x i, x j)) / 4 := by
  have hmeas (a : ℝ≥0∞) (i j : ℕ) : Measurable (fun b : ℕ → Bool =>
      if b i = true ∧ b j = false then a else 0) := by
    apply Measurable.ite
    · exact ((measurableSet_singleton true).preimage (measurable_pi_apply i)).inter
        ((measurableSet_singleton false).preimage (measurable_pi_apply j))
    · exact measurable_const
    · exact measurable_const
  calc
    _ = ∑ i ∈ Finset.range N, ∫⁻ b : ℕ → Bool, (∑ j ∈ Finset.range N,
        if b i = true ∧ b j = false then f (x i, x j) else 0) ∂
          (Measure.infinitePi fun _ : ℕ => fairCoin) := by
      rw [lintegral_finsetSum _ fun i _ => by fun_prop]
    _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∫⁻ b : ℕ → Bool,
        (if b i = true ∧ b j = false then f (x i, x j) else 0) ∂
          (Measure.infinitePi fun _ : ℕ => fairCoin) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_finsetSum _ fun j _ => by fun_prop]
    _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f (x i, x j) / 4 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hij : i = j
      · subst j
        simp [hdiag]
      · exact fairCoin_pair_integral i j hij _
    _ = _ := by simp only [ENNReal.sum_div]

private lemma oneSubExpNeg_chord_real {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x) :
    (y / x) * (1 - Real.exp (-x)) ≤ 1 - Real.exp (-y) := by
  have ht0 : 0 ≤ y / x := div_nonneg hy hx.le
  have ht1 : y / x ≤ 1 := (div_le_one hx).mpr hyx
  have hcomb : (y / x) • (-x) + (1 - y / x) • (0 : ℝ) = -y := by
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have h : Real.exp (-y) ≤ y / x * Real.exp (-x) + (1 - y / x) := by
    convert convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (0 : ℝ)) ht0
      (by linarith : 0 ≤ 1 - y / x) (by ring) using 1 <;>
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one]
    congr 1
    simpa only [smul_eq_mul, mul_zero, add_zero] using hcomb.symm
  linarith

private lemma oneSubExpNeg_chord {x y : ℝ≥0∞} (hx : x ≠ ∞) (hyx : y ≤ x) :
    (y / x) * ENNReal.oneSubExpNeg x ≤ ENNReal.oneSubExpNeg y := by
  by_cases hx0 : x = 0
  · have hy0 : y = 0 := le_antisymm (hx0 ▸ hyx) bot_le
    simp [hx0, hy0, ENNReal.oneSubExpNeg]
  have hy : y ≠ ∞ := ne_top_of_le_ne_top hx hyx
  have hxpos : 0 < x.toReal := ENNReal.toReal_pos hx0 hx
  have hy0 : 0 ≤ y.toReal := ENNReal.toReal_nonneg
  have hyreal : y.toReal ≤ x.toReal := ENNReal.toReal_mono hx hyx
  have hreal := oneSubExpNeg_chord_real hxpos hy0 hyreal
  have hspecx : ENNReal.oneSubExpNeg x = ENNReal.ofReal (1 - Real.exp (-x.toReal)) := by
    rw [← ENNReal.coe_toNNReal hx]
    exact oneSubExpNeg_spec.1 _
  have hspecy : ENNReal.oneSubExpNeg y = ENNReal.ofReal (1 - Real.exp (-y.toReal)) := by
    rw [← ENNReal.coe_toNNReal hy]
    exact oneSubExpNeg_spec.1 _
  calc
    (y / x) * ENNReal.oneSubExpNeg x =
        ENNReal.ofReal (y.toReal / x.toReal) * ENNReal.ofReal (1 - Real.exp (-x.toReal)) := by
      rw [ENNReal.ofReal_div_of_pos hxpos, ENNReal.ofReal_toReal hx,
        ENNReal.ofReal_toReal hy, hspecx]
    _ = ENNReal.ofReal ((y.toReal / x.toReal) * (1 - Real.exp (-x.toReal))) := by
      rw [ENNReal.ofReal_mul (div_nonneg hy0 hxpos.le)]
    _ ≤ ENNReal.ofReal (1 - Real.exp (-y.toReal)) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.oneSubExpNeg y := hspecy.symm

/-- A `oneSubExpNeg` mass bound in terms of the colour-split integral over independent fair coins.
-/
lemma oneSubExpNeg_le_colour_lintegral {S : Type*} (N : ℕ) (x : ℕ → S)
    (f : S × S → ℝ≥0∞) (hdiag : ∀ s, f (s, s) = 0)
    (hfin : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f (x i, x j)) ≠ ∞) :
    ENNReal.oneSubExpNeg (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f (x i, x j)) ≤
      4 * ∫⁻ b : ℕ → Bool, ENNReal.oneSubExpNeg (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        if b i = true ∧ b j = false then f (x i, x j) else 0) ∂
          (Measure.infinitePi fun _ : ℕ => fairCoin) := by
  let X : ℝ≥0∞ := ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f (x i, x j)
  let C : (ℕ → Bool) → ℝ≥0∞ := fun b => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    if b i = true ∧ b j = false then f (x i, x j) else 0
  have hC_le (b : ℕ → Bool) : C b ≤ X := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : b i = true ∧ b j = false <;> simp [h]
  have hterm (a : ℝ≥0∞) (i j : ℕ) : Measurable (fun b : ℕ → Bool =>
      if b i = true ∧ b j = false then a else 0) := by
    apply Measurable.ite
    · exact ((measurableSet_singleton true).preimage (measurable_pi_apply i)).inter
        ((measurableSet_singleton false).preimage (measurable_pi_apply j))
    · exact measurable_const
    · exact measurable_const
  have hC_meas : Measurable C := by
    dsimp [C]
    apply Finset.measurable_sum
    intro i hi
    apply Finset.measurable_sum
    intro j hj
    exact hterm _ i j
  have havg : ∫⁻ b, C b ∂(Measure.infinitePi fun _ : ℕ => fairCoin) = X / 4 :=
    lintegral_colour_average N x f hdiag
  change ENNReal.oneSubExpNeg X ≤ 4 * ∫⁻ b, ENNReal.oneSubExpNeg (C b) ∂
    (Measure.infinitePi fun _ : ℕ => fairCoin)
  by_cases hX0 : X = 0
  · have hC0 : C = fun _ => 0 := by
      funext b
      exact le_antisymm (hX0 ▸ hC_le b) bot_le
    simp [hX0, hC0, ENNReal.oneSubExpNeg]
  have hpoint (b : ℕ → Bool) : (C b / X) * ENNReal.oneSubExpNeg X ≤
      ENNReal.oneSubExpNeg (C b) := oneSubExpNeg_chord hfin (hC_le b)
  have hint : ENNReal.oneSubExpNeg X / 4 ≤
      ∫⁻ b, ENNReal.oneSubExpNeg (C b) ∂(Measure.infinitePi fun _ : ℕ => fairCoin) := by
    calc
      ENNReal.oneSubExpNeg X / 4 = (ENNReal.oneSubExpNeg X / X) * (X / 4) :=
        (ENNReal.div_mul_div_cancel hX0 hfin).symm
      _ = (ENNReal.oneSubExpNeg X / X) * ∫⁻ b, C b ∂
          (Measure.infinitePi fun _ : ℕ => fairCoin) := by rw [havg]
      _ = ∫⁻ b, (C b / X) * ENNReal.oneSubExpNeg X ∂
          (Measure.infinitePi fun _ : ℕ => fairCoin) := by
        rw [show (fun b => (C b / X) * ENNReal.oneSubExpNeg X) =
          (fun b => (ENNReal.oneSubExpNeg X / X) * C b) by
          funext b
          simp only [div_eq_mul_inv]
          ring]
        rw [lintegral_const_mul _ hC_meas]
      _ ≤ _ := lintegral_mono hpoint
  calc
    ENNReal.oneSubExpNeg X = 4 * (ENNReal.oneSubExpNeg X / 4) := by
      rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
    _ ≤ _ := mul_le_mul_right hint 4

/-- An averaging inequality bounding `oneSubExpNeg X` by four times the average of `oneSubExpNeg C`
when `X / 4 ≤ ∫ C`. -/
lemma oneSubExpNeg_le_of_average {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (X : ℝ≥0∞) (C : Ω → ℝ≥0∞) (hfin : X ≠ ∞) (hC_le : ∀ ω, C ω ≤ X)
    (hC_meas : Measurable C) (havg : X / 4 ≤ ∫⁻ ω, C ω ∂Q) :
    ENNReal.oneSubExpNeg X ≤ 4 * ∫⁻ ω, ENNReal.oneSubExpNeg (C ω) ∂Q := by
  by_cases hX0 : X = 0
  · have hC0 : C = fun _ => 0 := by
      funext ω
      exact le_antisymm (hX0 ▸ hC_le ω) bot_le
    simp [hX0, hC0, ENNReal.oneSubExpNeg]
  have hpoint (ω : Ω) : (C ω / X) * ENNReal.oneSubExpNeg X ≤
      ENNReal.oneSubExpNeg (C ω) := oneSubExpNeg_chord hfin (hC_le ω)
  have hint : ENNReal.oneSubExpNeg X / 4 ≤ ∫⁻ ω, ENNReal.oneSubExpNeg (C ω) ∂Q := by
    calc
      ENNReal.oneSubExpNeg X / 4 = (ENNReal.oneSubExpNeg X / X) * (X / 4) :=
        (ENNReal.div_mul_div_cancel hX0 hfin).symm
      _ ≤ (ENNReal.oneSubExpNeg X / X) * ∫⁻ ω, C ω ∂Q := mul_le_mul_right havg _
      _ = ∫⁻ ω, (C ω / X) * ENNReal.oneSubExpNeg X ∂Q := by
        rw [show (fun ω => (C ω / X) * ENNReal.oneSubExpNeg X) =
          (fun ω => (ENNReal.oneSubExpNeg X / X) * C ω) by
          funext ω
          simp only [div_eq_mul_inv]
          ring]
        rw [lintegral_const_mul _ hC_meas]
      _ ≤ _ := lintegral_mono hpoint
  calc
    ENNReal.oneSubExpNeg X = 4 * (ENNReal.oneSubExpNeg X / 4) := by
      rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
    _ ≤ _ := mul_le_mul_right hint 4

private lemma fairCoin_pair_same (a : ℝ≥0∞) :
    ∫⁻ p : Bool × Bool, (if p.1 = true ∧ p.2 = true then a else 0) ∂fairCoin.prod fairCoin = a / 4 := by
  have hset : MeasurableSet ({true} ×ˢ {true} : Set (Bool × Bool)) :=
    (measurableSet_singleton true).prod (measurableSet_singleton true)
  have hfun : (fun p : Bool × Bool => if p.1 = true ∧ p.2 = true then a else 0) =
      ({true} ×ˢ {true}).indicator (fun _ => a) := by
    funext p
    by_cases hp : p.1 = true ∧ p.2 = true
    · rw [Set.indicator_of_mem (show p ∈ ({true} ×ˢ {true} : Set (Bool × Bool)) from hp)]
      simp [hp]
    · rw [Set.indicator_of_notMem (show p ∉ ({true} ×ˢ {true} : Set (Bool × Bool)) from hp)]
      simp [hp]
  rw [hfun, lintegral_indicator hset, lintegral_const, Measure.restrict_apply_univ,
    Measure.prod_prod]
  simp [fairCoin]
  congr 1
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (by simp) (by simp)]

private lemma fairCoin_single (a : ℝ≥0∞) :
    ∫⁻ b : Bool, (if b = true then a else 0) ∂fairCoin = a / 2 := by
  have hset : MeasurableSet ({true} : Set Bool) := measurableSet_singleton true
  have hfun : (fun b : Bool => if b = true then a else 0) = ({true} : Set Bool).indicator (fun _ => a) := by
    funext b
    by_cases hb : b = true
    · rw [Set.indicator_of_mem (show b ∈ ({true} : Set Bool) from hb)]
      simp [hb]
    · rw [Set.indicator_of_notMem (show b ∉ ({true} : Set Bool) from hb)]
      simp [hb]
  rw [hfun, lintegral_indicator hset, lintegral_const, Measure.restrict_apply_univ]
  simp [fairCoin, div_eq_mul_inv]

private lemma fairCoin_pair_same_integral (i j : ℕ) (hij : i ≠ j) (a : ℝ≥0∞) :
    ∫⁻ b : ℕ → Bool, (if b i = true ∧ b j = true then a else 0) ∂
      (Measure.infinitePi fun _ : ℕ => fairCoin) = a / 4 := by
  let g : Bool × Bool → ℝ≥0∞ := fun p => if p.1 = true ∧ p.2 = true then a else 0
  have hg : Measurable g := by
    apply Measurable.ite
    · exact ((measurableSet_singleton true).preimage measurable_fst).inter
        ((measurableSet_singleton true).preimage measurable_snd)
    · exact measurable_const
    · exact measurable_const
  calc
    (∫⁻ b : ℕ → Bool, (if b i = true ∧ b j = true then a else 0) ∂
        (Measure.infinitePi fun _ : ℕ => fairCoin)) =
        ∫⁻ p, g p ∂((Measure.infinitePi fun _ : ℕ => fairCoin).map fun b => (b i, b j)) := by
      rw [lintegral_map hg (by fun_prop)]
    _ = ∫⁻ p, g p ∂fairCoin.prod fairCoin := by
      rw [Measure.infinitePi_map_eval_prod hij]
    _ = a / 4 := fairCoin_pair_same a

private lemma fairCoin_single_integral (i : ℕ) (a : ℝ≥0∞) :
    ∫⁻ b : ℕ → Bool, (if b i = true then a else 0) ∂
      (Measure.infinitePi fun _ : ℕ => fairCoin) = a / 2 := by
  let g : Bool → ℝ≥0∞ := fun b => if b = true then a else 0
  have hg : Measurable g := by
    apply Measurable.ite
    · exact (measurableSet_singleton true).preimage measurable_id
    · exact measurable_const
    · exact measurable_const
  calc
    (∫⁻ b : ℕ → Bool, (if b i = true then a else 0) ∂
        (Measure.infinitePi fun _ : ℕ => fairCoin)) =
        ∫⁻ x, g x ∂((Measure.infinitePi fun _ : ℕ => fairCoin).map fun b => b i) := by
      rw [lintegral_map hg (by fun_prop)]
    _ = ∫⁻ x, g x ∂fairCoin := by rw [Measure.infinitePi_map_eval]
    _ = a / 2 := fairCoin_single a

/-- The average of `f` over pairs is at most the integral over fair-coin colourings of the kept-pair
sum. -/
lemma lintegral_kept_average {S : Type*} (N : ℕ) (x : ℕ → S)
    (f : S × S → ℝ≥0∞) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f (x i, x j)) / 4 ≤
      ∫⁻ b : ℕ → Bool, (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        if b i = true ∧ b j = true then f (x i, x j) else 0) ∂
          (Measure.infinitePi fun _ : ℕ => fairCoin) := by
  have hmeas (a : ℝ≥0∞) (i j : ℕ) : Measurable (fun b : ℕ → Bool =>
      if b i = true ∧ b j = true then a else 0) := by
    apply Measurable.ite
    · exact ((measurableSet_singleton true).preimage (measurable_pi_apply i)).inter
        ((measurableSet_singleton true).preimage (measurable_pi_apply j))
    · exact measurable_const
    · exact measurable_const
  have hterm (i j : ℕ) : f (x i, x j) / 4 ≤
      ∫⁻ b : ℕ → Bool, (if b i = true ∧ b j = true then f (x i, x j) else 0) ∂
        (Measure.infinitePi fun _ : ℕ => fairCoin) := by
    by_cases hij : i = j
    · subst j
      rw [show (fun b : ℕ → Bool => if b i = true ∧ b i = true then f (x i, x i) else 0) =
        (fun b => if b i = true then f (x i, x i) else 0) by funext b; simp]
      rw [fairCoin_single_integral]
      exact ENNReal.div_le_div_left (by norm_num) _
    · rw [fairCoin_pair_same_integral i j hij]
  calc
    _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f (x i, x j) / 4 := by
      simp only [ENNReal.sum_div]
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∫⁻ b : ℕ → Bool,
        (if b i = true ∧ b j = true then f (x i, x j) else 0) ∂
          (Measure.infinitePi fun _ : ℕ => fairCoin) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by
      rw [lintegral_finsetSum _ fun i _ => by fun_prop]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_finsetSum _ fun j _ => by fun_prop]

private noncomputable def finiteOnSpanning {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SigmaFinite μ] : Set (Measure S) := {ρ | ∀ n, ρ (spanningSets μ n) < ∞}

private lemma measurableSet_finiteOnSpanning {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SigmaFinite μ] : MeasurableSet (finiteOnSpanning μ) := by
  simp only [finiteOnSpanning, Set.ofPred_forall]
  exact MeasurableSet.iInter fun n =>
    (Measure.measurable_coe (measurableSet_spanningSets μ n)) measurableSet_Iio

private noncomputable def finiteSpanningKernel {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SigmaFinite μ] : Kernel (Measure S) S := by
  classical
  exact Kernel.piecewise (measurableSet_finiteOnSpanning μ) ⟨id, measurable_id⟩ 0

private lemma finiteSpanningKernel_isSFinite {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SigmaFinite μ] : IsSFiniteKernel (finiteSpanningKernel μ) := by
  classical
  apply ProbabilityTheory.isSFiniteKernel_of_isFinite_on_disjoint_cover (finiteSpanningKernel μ)
    (disjointed (spanningSets μ)) (MeasurableSet.disjointed (measurableSet_spanningSets μ))
    (disjoint_disjointed _)
  · rw [iUnion_disjointed, iUnion_spanningSets]
  · intro n ρ
    by_cases hρ : ρ ∈ finiteOnSpanning μ
    · simpa [finiteSpanningKernel, Kernel.piecewise_apply', hρ] using
        (measure_mono (disjointed_subset (spanningSets μ) n)).trans_lt (hρ n)
    · simp [finiteSpanningKernel, Kernel.piecewise_apply', hρ]

private lemma ae_mem_finiteOnSpanning {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S} [SigmaFinite μ]
    (hξ : IsPoissonProcess ξ μ P) : ∀ᵐ ω ∂P, ξ ω ∈ finiteOnSpanning μ := by
  let _ := isProbabilityMeasure_of_isPoissonProcess hξ
  have h : ∀ n, ∀ᵐ ω ∂P, ∃ k : ℕ, ξ ω (spanningSets μ n) = (k : ℝ≥0∞) := by
    intro n
    exact Kallenberg.Internal.JumpProcess.ae_exists_eq_natCast
      (hξ.hasLaw_apply (spanningSets μ n) (measurableSet_spanningSets μ n)
        (measure_spanningSets_lt_top μ n).ne)
  filter_upwards [ae_all_iff.2 h] with ω hω
  intro n
  obtain ⟨k, hk⟩ := hω n
  rw [hk]
  exact ENNReal.natCast_lt_top k

private noncomputable def measurableProdIntegral {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (μ : Measure S) (ν : Measure T) [SigmaFinite μ] [SigmaFinite ν]
    (f : S × T → ℝ≥0∞) (p : Measure S × Measure T) : ℝ≥0∞ := by
  classical
  exact ∫⁻ z, f z ∂(finiteSpanningKernel μ p.1).prod (finiteSpanningKernel ν p.2)

private lemma measurable_measurableProdIntegral {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (μ : Measure S) (ν : Measure T) [SigmaFinite μ] [SigmaFinite ν]
    {f : S × T → ℝ≥0∞} (hf : Measurable f) : Measurable (measurableProdIntegral μ ν f) := by
  classical
  change Measurable (fun p : Measure S × Measure T =>
    ∫⁻ z, f z ∂(finiteSpanningKernel μ p.1).prod (finiteSpanningKernel ν p.2))
  let _ := finiteSpanningKernel_isSFinite μ
  let _ := finiteSpanningKernel_isSFinite ν
  let κfst : Kernel (Measure S × Measure T) S :=
    Kernel.comap (finiteSpanningKernel μ) Prod.fst measurable_fst
  let κsnd : Kernel (Measure S × Measure T) T :=
    Kernel.comap (finiteSpanningKernel ν) Prod.snd measurable_snd
  simpa only [measurableProdIntegral, Function.comp_apply, Kernel.prod_apply, κfst, κsnd,
    Kernel.comap_apply] using
    (Measurable.lintegral_kernel_prod_right' (κ := κfst ×ₖ κsnd) (hf.comp measurable_snd))

private lemma ae_measurableProdIntegral {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω} {ξ : Ω → Measure S}
    {η : Ω → Measure T} {μ : Measure S} {ν : Measure T} [SigmaFinite μ] [SigmaFinite ν]
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P) (f : S × T → ℝ≥0∞) :
    (fun ω => ∫⁻ z, f z ∂(ξ ω).prod (η ω)) =ᵐ[P]
      fun ω => measurableProdIntegral μ ν f (ξ ω, η ω) := by
  classical
  filter_upwards [ae_mem_finiteOnSpanning hξ, ae_mem_finiteOnSpanning hη] with ω hωξ hωη
  simp [measurableProdIntegral, finiteSpanningKernel, Kernel.piecewise_apply, hωξ, hωη]

/-- The `oneSubExpNeg` product integral of two Poisson processes depends only on the joint law of
the pair. -/
lemma lintegral_oneSubExpNeg_prod_eq_of_identDistrib
    {Ω Ω' S T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
    [MeasurableSpace T] {P : Measure Ω} {P' : Measure Ω'} {ξ : Ω → Measure S}
    {η : Ω → Measure T} {ξ' : Ω' → Measure S} {η' : Ω' → Measure T}
    {μ : Measure S} {ν : Measure T} (hξ : IsPoissonProcess ξ μ P)
    (hη : IsPoissonProcess η ν P)
    (hpair : IdentDistrib (fun ω => (ξ ω, η ω)) (fun ω' => (ξ' ω', η' ω')) P P')
    {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ∂P) =
      ∫⁻ ω', ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ' ω').prod (η' ω')) ∂P' := by
  let _ := hξ.sigmaFinite
  let _ := hη.sigmaFinite
  have hfst : IdentDistrib (fun ω => ξ ω) (fun ω' => ξ' ω') P P' := by
    simpa only [Function.comp_def] using hpair.comp measurable_fst
  have hsnd : IdentDistrib (fun ω => η ω) (fun ω' => η' ω') P P' := by
    simpa only [Function.comp_def] using hpair.comp measurable_snd
  have hgoodξ' : ∀ᵐ ω' ∂P', ξ' ω' ∈ finiteOnSpanning μ :=
    hfst.ae_snd (measurableSet_finiteOnSpanning μ) (ae_mem_finiteOnSpanning hξ)
  have hgoodη' : ∀ᵐ ω' ∂P', η' ω' ∈ finiteOnSpanning ν :=
    hsnd.ae_snd (measurableSet_finiteOnSpanning ν) (ae_mem_finiteOnSpanning hη)
  have hae' : (fun ω' => ∫⁻ z, f z ∂(ξ' ω').prod (η' ω')) =ᵐ[P']
      fun ω' => measurableProdIntegral μ ν f (ξ' ω', η' ω') := by
    classical
    filter_upwards [hgoodξ', hgoodη'] with ω' hωξ hωη
    simp [measurableProdIntegral, finiteSpanningKernel, Kernel.piecewise_apply, hωξ, hωη]
  have hgood := (hpair.comp (measurable_measurableProdIntegral μ ν hf)).comp
    oneSubExpNeg_mono.measurable
  have heq := hgood.lintegral_eq
  calc
    (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ∂P) =
        ∫⁻ ω, ENNReal.oneSubExpNeg (measurableProdIntegral μ ν f (ξ ω, η ω)) ∂P :=
      lintegral_congr_ae ((ae_measurableProdIntegral hξ hη f).mono fun _ h =>
        congrArg ENNReal.oneSubExpNeg h)
    _ = ∫⁻ ω', ENNReal.oneSubExpNeg (measurableProdIntegral μ ν f (ξ' ω', η' ω')) ∂P' := by
      simpa only [Function.comp_def] using heq
    _ = _ := (lintegral_congr_ae (hae'.mono fun _ h =>
      congrArg ENNReal.oneSubExpNeg h)).symm

end Kallenberg.Internal.PointProcesses
