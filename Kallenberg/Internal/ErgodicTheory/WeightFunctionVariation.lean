/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! # Auxiliary results: Weight functions and total variation of densities

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeightFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Total variation of densities -/

/-- For two finite nonnegative densities on a measure space, the total variation distance of the
measures with densities `f` and `g` equals the integral of `|f - g|`. -/
theorem etvDist_withDensity_coe {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfi : ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≠ ∞) (hgi : ∫⁻ x, (g x : ℝ≥0∞) ∂μ ≠ ∞) :
    etvDist (μ.withDensity fun x ↦ (f x : ℝ≥0∞)) (μ.withDensity fun x ↦ (g x : ℝ≥0∞)) =
      ∫⁻ x, ‖(f x : ℝ) - (g x : ℝ)‖ₑ ∂μ := by
  let νf : Measure X := μ.withDensity fun x ↦ (f x : ℝ≥0∞)
  let νg : Measure X := μ.withDensity fun x ↦ (g x : ℝ≥0∞)
  let D : Set X := {x | g x ≤ f x}
  have hD : MeasurableSet D := measurableSet_le hg hf
  have : IsFiniteMeasure νf := isFiniteMeasure_withDensity hfi
  have : IsFiniteMeasure νg := isFiniteMeasure_withDensity hgi
  have hle_D : νg.restrict D ≤ νf.restrict D := by
    rw [show νg.restrict D = (μ.restrict D).withDensity (fun x ↦ (g x : ℝ≥0∞)) from
        restrict_withDensity hD _,
      show νf.restrict D = (μ.restrict D).withDensity (fun x ↦ (f x : ℝ≥0∞)) from
        restrict_withDensity hD _]
    refine withDensity_mono (ae_restrict_of_forall_mem hD fun x hx => ?_)
    exact ENNReal.coe_le_coe.mpr hx
  have hle_Dc : νf.restrict Dᶜ ≤ νg.restrict Dᶜ := by
    rw [show νf.restrict Dᶜ = (μ.restrict Dᶜ).withDensity (fun x ↦ (f x : ℝ≥0∞)) from
        restrict_withDensity hD.compl _,
      show νg.restrict Dᶜ = (μ.restrict Dᶜ).withDensity (fun x ↦ (g x : ℝ≥0∞)) from
        restrict_withDensity hD.compl _]
    refine withDensity_mono (ae_restrict_of_forall_mem hD.compl fun x hx => ?_)
    exact ENNReal.coe_le_coe.mpr (le_of_not_ge hx)
  have hD_etv : etvDist (νf.restrict D) (νg.restrict D) = νf D - νg D := by
    rw [etvDist_of_ge hle_D, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  have hDc_etv : etvDist (νf.restrict Dᶜ) (νg.restrict Dᶜ) = νg Dᶜ - νf Dᶜ := by
    rw [etvDist_of_le hle_Dc, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  have hiff_D : ∀ x ∈ D, ‖(f x : ℝ) - (g x : ℝ)‖ₑ = (f x : ℝ≥0∞) - (g x : ℝ≥0∞) := by
    intro x hx
    have hx' : g x ≤ f x := hx
    rw [show (f x : ℝ) - (g x : ℝ) = ((f x - g x : ℝ≥0) : ℝ) by rw [NNReal.coe_sub hx']]
    rw [Real.enorm_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.coe_sub]
  have hiff_Dc : ∀ x ∈ Dᶜ, ‖(f x : ℝ) - (g x : ℝ)‖ₑ = (g x : ℝ≥0∞) - (f x : ℝ≥0∞) := by
    intro x hx
    have hx' : f x ≤ g x := le_of_not_ge hx
    rw [enorm_sub_rev, show (g x : ℝ) - (f x : ℝ) = ((g x - f x : ℝ≥0) : ℝ) by rw [NNReal.coe_sub hx']]
    rw [Real.enorm_of_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.coe_sub]
  have h1 : νf D - νg D = ∫⁻ x in D, ‖(f x : ℝ) - (g x : ℝ)‖ₑ ∂μ := by
    rw [withDensity_apply _ hD, withDensity_apply _ hD]
    have hgD_fin : ∫⁻ x, (g x : ℝ≥0∞) ∂(μ.restrict D) ≠ ∞ :=
      ne_top_of_le_ne_top hgi (lintegral_mono' Measure.restrict_le_self le_rfl)
    have hgfD : (fun x => (g x : ℝ≥0∞)) ≤ᵐ[μ.restrict D] (fun x => (f x : ℝ≥0∞)) :=
      ae_restrict_of_forall_mem hD fun x hx => ENNReal.coe_le_coe.mpr hx
    rw [← lintegral_sub hg.coe_nnreal_ennreal hgD_fin hgfD]
    refine (lintegral_congr_ae (ae_restrict_of_forall_mem hD fun x hx => ?_)).symm
    exact hiff_D x hx
  have h2 : νg Dᶜ - νf Dᶜ = ∫⁻ x in Dᶜ, ‖(f x : ℝ) - (g x : ℝ)‖ₑ ∂μ := by
    rw [withDensity_apply _ hD.compl, withDensity_apply _ hD.compl]
    have hfDc_fin : ∫⁻ x, (f x : ℝ≥0∞) ∂(μ.restrict Dᶜ) ≠ ∞ :=
      ne_top_of_le_ne_top hfi (lintegral_mono' Measure.restrict_le_self le_rfl)
    have hfgDc : (fun x => (f x : ℝ≥0∞)) ≤ᵐ[μ.restrict Dᶜ] (fun x => (g x : ℝ≥0∞)) :=
      ae_restrict_of_forall_mem hD.compl fun x hx => ENNReal.coe_le_coe.mpr (le_of_not_ge hx)
    rw [← lintegral_sub hf.coe_nnreal_ennreal hfDc_fin hfgDc]
    refine (lintegral_congr_ae (ae_restrict_of_forall_mem hD.compl fun x hx => ?_)).symm
    exact hiff_Dc x hx
  calc
    etvDist νf νg = etvDist (νf.restrict D) (νg.restrict D) +
        etvDist (νf.restrict Dᶜ) (νg.restrict Dᶜ) := (etvDist_restrict_add_compl hD).symm
    _ = (νf D - νg D) + (νg Dᶜ - νf Dᶜ) := by rw [hD_etv, hDc_etv]
    _ = (∫⁻ x in D, ‖(f x : ℝ) - (g x : ℝ)‖ₑ ∂μ) +
        (∫⁻ x in Dᶜ, ‖(f x : ℝ) - (g x : ℝ)‖ₑ ∂μ) := by rw [h1, h2]
    _ = ∫⁻ x, ‖(f x : ℝ) - (g x : ℝ)‖ₑ ∂μ := by
      rw [lintegral_add_compl (fun x => ‖(f x : ℝ) - (g x : ℝ)‖ₑ) hD]

/-- For two finite nonnegative extended-real densities on a measure space, the total variation
distance of the measures with densities `f` and `g` equals the integral of `|f - g|`. -/
theorem etvDist_withDensity_eq_lintegral_enorm_sub {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfi : ∫⁻ x, f x ∂μ ≠ ∞) (hgi : ∫⁻ x, g x ∂μ ≠ ∞) :
    etvDist (μ.withDensity f) (μ.withDensity g) =
      ∫⁻ x, ‖(f x).toReal - (g x).toReal‖ₑ ∂μ := by
  let f' : X → ℝ≥0 := fun x => (f x).toNNReal
  let g' : X → ℝ≥0 := fun x => (g x).toNNReal
  have hf' : Measurable f' := hf.ennreal_toNNReal
  have hg' : Measurable g' := hg.ennreal_toNNReal
  have hfeq : f =ᵐ[μ] fun x => (f' x : ℝ≥0∞) := by
    filter_upwards [ae_lt_top hf hfi] with x hx
    exact (ENNReal.coe_toNNReal hx.ne).symm
  have hgeq : g =ᵐ[μ] fun x => (g' x : ℝ≥0∞) := by
    filter_upwards [ae_lt_top hg hgi] with x hx
    exact (ENNReal.coe_toNNReal hx.ne).symm
  have hfi' : ∫⁻ x, (f' x : ℝ≥0∞) ∂μ ≠ ∞ := by
    rwa [← lintegral_congr_ae hfeq]
  have hgi' : ∫⁻ x, (g' x : ℝ≥0∞) ∂μ ≠ ∞ := by
    rwa [← lintegral_congr_ae hgeq]
  rw [withDensity_congr_ae hfeq, withDensity_congr_ae hgeq,
    etvDist_withDensity_coe μ hf' hg' hfi' hgi']
  rfl

/-! ### Translating densities and checking weight functions -/

/-- Translating the underlying measure of a measure with density `f` pushes the density to
`y ↦ f (y - s)`. -/
theorem withDensity_map_add_right {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub E] (μ : Measure E) [μ.IsAddRightInvariant] {f : E → ℝ≥0∞} (hf : Measurable f) (s : E) :
    (μ.withDensity f).map (fun y => y + s) = μ.withDensity (fun y => f (y - s)) := by
  ext t ht
  rw [Measure.map_apply (measurable_add_const s) ht,
    withDensity_apply _ (measurable_add_const s ht), withDensity_apply _ ht]
  have hf' : Measurable (fun y => f (y - s)) := hf.comp (measurable_sub_const s)
  have hcomp : (fun x => f ((x + s) - s)) = f := by
    funext x
    rw [add_sub_cancel_right]
  calc
    ∫⁻ x in (fun y => y + s) ⁻¹' t, f x ∂μ
        = ∫⁻ x in (fun y => y + s) ⁻¹' t, f ((x + s) - s) ∂μ := by rw [hcomp]
    _ = ∫⁻ y in t, f (y - s) ∂μ :=
      (measurePreserving_add_right μ s).setLIntegral_comp_preimage ht hf'

/-- The convolution of a measure with density `f` and a Dirac mass at `s` has density
`y ↦ f (y - s)`. -/
theorem conv_dirac_withDensity {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub E] (μ : Measure E) [μ.IsAddRightInvariant] [SFinite μ] {f : E → ℝ≥0∞} (hf : Measurable f) (s : E) :
    μ.withDensity f ∗ Measure.dirac s = μ.withDensity (fun y => f (y - s)) := by
  rw [Measure.conv_dirac, withDensity_map_add_right μ hf s]

variable {d : ℕ}

/-- Check of `IsWeightFunction`: the density of the uniform law on a set of finite positive volume.
-/
theorem isWeightFunction_indicator {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hB₀ : volume B ≠ 0) (hB₁ : volume B ≠ ∞) :
    IsWeightFunction (B.indicator fun _ ↦ (volume B).toNNReal⁻¹) := by
  refine ⟨measurable_const.indicator hB, ?_⟩
  have hnt : (volume B).toNNReal ≠ 0 := ENNReal.toNNReal_ne_zero.mpr ⟨hB₀, hB₁⟩
  have hcast : (fun x => ((B.indicator fun _ => (volume B).toNNReal⁻¹) x : ℝ≥0∞)) =
      B.indicator (fun _ => (((volume B).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ B <;> simp [Set.indicator, hx]
  rw [hcast, lintegral_indicator_const hB]
  have hc : (((volume B).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) = (volume B)⁻¹ := by
    rw [ENNReal.coe_inv hnt, ENNReal.coe_toNNReal hB₁]
  rw [hc, ENNReal.inv_mul_cancel hB₀ hB₁]

/-- [kallenberg2021], before Theorem 30.11: the weight functions `f_n` are asymptotically invariant,
which means that the measures `f_n · λ^d` are, iff `∫ |f_n(x + s) - f_n(x)| dx → 0` for every `s`.
-/
theorem isAsymptoticallyInvariant_withDensity_iff_tendsto_lintegral_enorm_sub {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : ∀ n, IsWeightFunction (f n)) :
    Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (f n x : ℝ≥0∞)) atTop ↔
      ∀ s, Tendsto (fun n ↦ ∫⁻ x, ‖(f n (x + s) : ℝ) - f n x‖ₑ) atTop (𝓝 0) := by
  set μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    volume.withDensity fun x ↦ (f n x : ℝ≥0∞) with hμdef
  have hμuniv : ∀ n, μ n Set.univ = 1 := by
    intro n
    rw [hμdef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hf n).lintegral_eq_one
  have hetv : ∀ n s, etvDist (μ n) (μ n ∗ Measure.dirac s) =
      ∫⁻ x, ‖(f n (x + s) : ℝ) - (f n x : ℝ)‖ₑ ∂volume := by
    intro n s
    have hint : ∫⁻ x, (f n x : ℝ≥0∞) ∂volume = 1 := (hf n).lintegral_eq_one
    have hconv : μ n ∗ Measure.dirac s =
        volume.withDensity fun y ↦ (f n (y - s) : ℝ≥0∞) := by
      rw [hμdef]
      exact conv_dirac_withDensity volume (hf n).measurable.coe_nnreal_ennreal s
    rw [hconv, hμdef]
    have hg_meas : Measurable (fun y ↦ f n (y - s)) :=
      (hf n).measurable.comp (measurable_sub_const s)
    have hg_fin : ∫⁻ y, (f n (y - s) : ℝ≥0∞) ∂volume ≠ ∞ := by
      rw [lintegral_sub_right_eq_self (fun x => (f n x : ℝ≥0∞)) s, hint]
      simp
    rw [etvDist_withDensity_coe volume (hf n).measurable hg_meas
      (by rw [hint]; simp) hg_fin]
    have hshift : ∀ y, ‖(f n y : ℝ) - (f n (y - s) : ℝ)‖ₑ =
        ‖(f n ((y - s) + s) : ℝ) - (f n (y - s) : ℝ)‖ₑ := by
      intro y
      rw [sub_add_cancel]
    rw [lintegral_congr hshift]
    exact lintegral_sub_right_eq_self (fun x => ‖(f n (x + s) : ℝ) - (f n x : ℝ)‖ₑ) s
  constructor
  · intro h s
    have hlim := h.2 s
    have heq : (fun n => etvDist (μ n) (μ n ∗ Measure.dirac s)) =
        fun n => ∫⁻ x, ‖(f n (x + s) : ℝ) - (f n x : ℝ)‖ₑ ∂volume :=
      funext fun n => hetv n s
    rwa [heq] at hlim
  · intro h
    refine ⟨?_, fun s => ?_⟩
    · exact ⟨1, by simp, fun n => by rw [hμuniv n]⟩
    · have hlim := h s
      have heq : (fun n => etvDist (μ n) (μ n ∗ Measure.dirac s)) =
          fun n => ∫⁻ x, ‖(f n (x + s) : ℝ) - (f n x : ℝ)‖ₑ ∂volume :=
        funext fun n => hetv n s
      rwa [heq]

/-! ### Reflection and translation of weight functions -/

/-- Reflecting and translating a weight function around a fixed point gives a weight function. -/
theorem isWeightFunction_comp_sub_const {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : IsWeightFunction f)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsWeightFunction (fun y => f (x - y)) := by
  refine ⟨hf.measurable.comp (measurable_const.sub measurable_id), ?_⟩
  change ∫⁻ y, (fun z => (f z : ℝ≥0∞)) (x - y) = 1
  rw [lintegral_sub_left_eq_self (fun z => (f z : ℝ≥0∞)) x]
  exact hf.lintegral_eq_one

/-- If weight functions have asymptotically invariant densities, then so do their reflections and
translates `y ↦ f_n (x - y)` around any fixed point `x`. -/
theorem isAsymptoticallyInvariant_withDensity_comp_sub_const {d : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hf : ∀ n, IsWeightFunction (f n))
    (hinv : Measure.IsAsymptoticallyInvariant
      (fun n => volume.withDensity fun z => (f n z : ℝ≥0∞)) atTop)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measure.IsAsymptoticallyInvariant
      (fun n => volume.withDensity fun y => (f n (x - y) : ℝ≥0∞)) atTop := by
  have hf' : ∀ n, IsWeightFunction (fun y => f n (x - y)) :=
    fun n => isWeightFunction_comp_sub_const (hf n) x
  rw [isAsymptoticallyInvariant_withDensity_iff_tendsto_lintegral_enorm_sub hf']
  rw [isAsymptoticallyInvariant_withDensity_iff_tendsto_lintegral_enorm_sub hf] at hinv
  intro s
  have hlim := hinv s
  refine hlim.congr (fun n => ?_)
  let K : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z => ‖(f n (z - s) : ℝ) - f n z‖ₑ
  have h1 : (fun y => ‖(((fun y => f n (x - y)) (y + s) : ℝ) - (fun y => f n (x - y)) y)‖ₑ) =
      fun y => K (x - y) := by
    funext y
    simp only [K]
    congr 2
    abel_nf
  rw [h1, lintegral_sub_left_eq_self K x]
  have hKshift : ∫⁻ z, K z = ∫⁻ z, K (z + s) := (lintegral_add_right_eq_self K s).symm
  rw [hKshift]
  refine lintegral_congr fun w => ?_
  simp only [K]
  rw [add_sub_cancel_right, enorm_sub_rev]

/-! ### Convolution with uniform densities -/

/-- Convolving with the restriction of Lebesgue measure to a measurable set `C` gives the measure
with density `x ↦ ν {y | x - y ∈ C}`. -/
theorem conv_restrict_eq_withDensity {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    ν ∗ (volume.restrict C) =
      volume.withDensity (fun x => ν {y | x - y ∈ C}) := by
  ext s hs
  rw [withDensity_apply _ hs]
  have h := Kallenberg.Internal.Measure.conv_restrict_neg_apply (μ := ν) (lam := volume)
    (C := Neg.neg ⁻¹' C) (measurable_neg hC) hs
  rw [show Neg.neg ⁻¹' (Neg.neg ⁻¹' C) = C by ext x; simp] at h
  rw [h]
  refine lintegral_congr fun w => ?_
  congr 1
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa using hb
  · intro hy
    refine ⟨y - w, ?_, ?_⟩
    · simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hy
    · abel_nf

/-- For a probability measure `ν` and a measurable set `C`, the function
`x ↦ ν {y | x - y ∈ C}` is measurable. -/
theorem measurable_conv_restrict_apply {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    Measurable fun x => ν {y | x - y ∈ C} := by
  have hsub : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 - p.2 := by
    have h : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 - p.2) =
        fun p => p.1 + (-p.2) := by
      funext p
      abel_nf
    rw [h]
    exact measurable_fst.add measurable_snd.neg
  exact measurable_measure_prodMk_left (ν := ν) (hsub hC)

/-- A measurable set of volume `1` has a probability restriction of Lebesgue measure. -/
theorem isProbabilityMeasure_restrict_of_volume_eq_one {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hCvol : volume C = 1) : IsProbabilityMeasure (volume.restrict C) :=
  ⟨by rw [Measure.restrict_apply_univ, hCvol]⟩

/-- For a measurable set `C` of volume `1` and a probability measure `ν`, the density
`x ↦ ν {y | x - y ∈ C}` has integral `1`. -/
theorem lintegral_conv_restrict_apply_eq_one {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) (hCvol : volume C = 1) (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    ∫⁻ x, ν {y | x - y ∈ C} ∂volume = 1 := by
  have : IsProbabilityMeasure (volume.restrict C) := isProbabilityMeasure_restrict_of_volume_eq_one hCvol
  calc
    ∫⁻ x, ν {y | x - y ∈ C} ∂volume
        = (volume.withDensity (fun x => ν {y | x - y ∈ C})) Set.univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ = (ν ∗ (volume.restrict C)) Set.univ := by rw [conv_restrict_eq_withDensity hC ν]
    _ = 1 := measure_univ

end Kallenberg.Internal.ErgodicTheory
