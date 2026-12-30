/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.ConvexSetAlmostSureAverages
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
public import Kallenberg.Internal.ErgodicTheory.WeightFunctionVariation
public import Kallenberg.Internal.ErgodicTheory.WeightAverageL1Convergence

/-! # Auxiliary results

Smoothing by asymptotically invariant laws, local convergence in total variation.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InvariantSmoothing`.

The distance in total variation of two random measures need not be a measurable function. It is
bounded by measurable variables of small mean. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Bounds for the total variation distance -/

section TotalVariation

variable {X : Type*} [MeasurableSpace X]

/-- Two finite measures `α` and `β` become equal after the addition of finite measures `σ'` and `σ`
whose total masses add up to the distance in total variation of `α` and `β`. -/
theorem exists_add_eq_add_and_etvDist_eq (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    ∃ σ σ' : Measure X, IsFiniteMeasure σ ∧ IsFiniteMeasure σ' ∧ α + σ' = β + σ ∧ σ Set.univ + σ' Set.univ = etvDist α β := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition α β
  have hsm := hs.measurableSet
  refine ⟨α.restrict sᶜ - β.restrict sᶜ, β.restrict s - α.restrict s, inferInstance, inferInstance, ?_, ?_⟩
  · have h1 := Measure.sub_add_cancel_of_le hs.le_on
    have h2 := Measure.sub_add_cancel_of_le hs.ge_on_compl
    calc α + (β.restrict s - α.restrict s)
        = (α.restrict s + α.restrict sᶜ) + (β.restrict s - α.restrict s) := by rw [Measure.restrict_add_restrict_compl hsm]
      _ = ((β.restrict s - α.restrict s) + α.restrict s) + α.restrict sᶜ := by rw [add_comm, ← add_assoc]
      _ = β.restrict s + ((α.restrict sᶜ - β.restrict sᶜ) + β.restrict sᶜ) := by rw [h1, h2]
      _ = (β.restrict s + β.restrict sᶜ) + (α.restrict sᶜ - β.restrict sᶜ) := by rw [add_assoc, add_comm (β.restrict sᶜ)]
      _ = β + (α.restrict sᶜ - β.restrict sᶜ) := by rw [Measure.restrict_add_restrict_compl hsm]
  · rw [hs.etvDist_eq, Measure.sub_apply .univ hs.ge_on_compl, Measure.sub_apply .univ hs.le_on]
    simp only [Measure.restrict_apply_univ]
    exact add_comm _ _

/-- If two finite measures `α` and `β` become equal after the addition of `σ'` and `σ`, then their
distance in total variation is at most the sum of the masses of `σ` and `σ'`. -/
theorem etvDist_le_of_add_eq_add {α β σ σ' : Measure X} [IsFiniteMeasure α] [IsFiniteMeasure β] (h : α + σ' = β + σ) :
    etvDist α β ≤ σ Set.univ + σ' Set.univ := by
  have h1 : etvDist α (α + σ') = σ' Set.univ := by
    rw [etvDist_of_le (Measure.le_add_right le_rfl), Measure.add_apply, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  have h2 : etvDist (β + σ) β = σ Set.univ := by
    rw [etvDist_of_ge (Measure.le_add_right le_rfl), Measure.add_apply, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  calc etvDist α β ≤ etvDist α (α + σ') + etvDist (α + σ') β := etvDist_triangle _ _ _
    _ = σ Set.univ + σ' Set.univ := by rw [h1, h, h2, add_comm]

/-- The distance in total variation of two finite measures with densities `f` and `g` with values in
`[0, ∞]` is at most the integral of `|f - g|`, written with truncated subtractions. -/
theorem etvDist_withDensity_le_lintegral_tsub_add_tsub (μ : Measure X) {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (μ.withDensity f)] [IsFiniteMeasure (μ.withDensity g)] :
    etvDist (μ.withDensity f) (μ.withDensity g) ≤ ∫⁻ x, (f x - g x) + (g x - f x) ∂μ := by
  have h : μ.withDensity f + μ.withDensity (fun x ↦ g x - f x) = μ.withDensity g + μ.withDensity (fun x ↦ f x - g x) := by
    rw [← withDensity_add_left hf, ← withDensity_add_left hg]
    congr 1
    funext x
    simp only [Pi.add_apply]
    rw [add_tsub_eq_max, add_tsub_eq_max, max_comm]
  refine (etvDist_le_of_add_eq_add h).trans (le_of_eq ?_)
  rw [withDensity_apply _ .univ, withDensity_apply _ .univ, Measure.restrict_univ]
  exact (lintegral_add_left (hf.sub hg) _).symm

end TotalVariation

/-! ### Convolutions -/

section Convolution

variable {d : ℕ}

/-- The convolution of an s-finite measure `μ` on `ℝ^d` with the measure of density `f` has the
density `x ↦ ∫ f(x - y) μ(dy)`. -/
theorem conv_withDensity_eq_withDensity_lintegral (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    μ ∗ (volume.withDensity f) = volume.withDensity fun x ↦ ∫⁻ y, f (x - y) ∂μ := by
  have hφ : Measurable fun x ↦ ∫⁻ y, f (x - y) ∂μ := (hf.comp measurable_sub).lintegral_prod_right'
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [Measure.lintegral_conv hg, lintegral_withDensity_eq_lintegral_mul _ hφ hg]
  have hin : ∀ x, ∫⁻ y, g (x + y) ∂(volume.withDensity f) = ∫⁻ z, f (z - x) * g z := by
    intro x
    refine (lintegral_withDensity_eq_lintegral_mul volume hf (hg.comp (measurable_const_add x))).trans ?_
    refine (lintegral_sub_right_eq_self (f * (g ∘ fun y ↦ x + y)) x).symm.trans (lintegral_congr fun z ↦ ?_)
    simp
  simp only [hin, Pi.mul_apply]
  have hmeas : Measurable (Function.uncurry fun x z : EuclideanSpace ℝ (Fin d) ↦ f (z - x) * g z) :=
    (hf.comp (measurable_snd.sub measurable_fst)).mul (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  exact lintegral_mul_const _ (hf.comp (measurable_const.sub measurable_id))

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- For a stationary random measure `ξ` and a finite measure `σ`, the mean of `(ξ ∗ σ) B` is
`λ^d(B)` times the mass of `σ` and the intensity of `ξ`. -/
theorem lintegral_conv_apply_eq_mul (hξ : IsStationaryRandomMeasure ξ P) (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ]
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    ∫⁻ ω, (ξ ω ∗ σ) B ∂P = volume B * σ Set.univ * ∫⁻ ω, ξ ω (Kallenberg.euclideanCube 1) ∂P := by
  have hg : Measurable (B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) := measurable_one.indicator hB
  have hG : Measurable fun x ↦ ∫⁻ y, B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x + y) ∂σ :=
    (hg.comp measurable_add).lintegral_prod_right'
  have hvol : ∫⁻ x, ∫⁻ y, B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x + y) ∂σ = volume B * σ Set.univ := by
    have hunc : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
        B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x + y)) := hg.comp measurable_add
    rw [lintegral_lintegral_swap hunc.aemeasurable]
    have hin : ∀ y, ∫⁻ x, B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x + y) = volume B := fun y ↦ by
      rw [lintegral_add_right_eq_self (B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) y, lintegral_indicator_one hB]
    simp only [hin, lintegral_const]
  have h := setLIntegral_lintegral_eq_lintegral_mul hξ (H := Set.univ) MeasurableSet.univ hG
  rw [hvol] at h
  simp only [Measure.restrict_univ] at h
  rw [← h]
  refine lintegral_congr fun ω ↦ ?_
  rw [← lintegral_indicator_one hB, Measure.lintegral_conv hg]

/-- For a law `ρ`, the convolutions `ν_n ∗ ρ` of asymptotically invariant laws `ν_n` on `ℝ^d` are
asymptotically invariant. -/
theorem isAsymptoticallyInvariant_conv_right {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (ν n)]
    (hν : Measure.IsAsymptoticallyInvariant ν atTop) (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] :
    Measure.IsAsymptoticallyInvariant (fun n ↦ ν n ∗ ρ) atTop := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun n ↦ by simp⟩, fun s ↦ ?_⟩
  have hbd : ∀ n, etvDist (ν n ∗ ρ) ((ν n ∗ ρ) ∗ Measure.dirac s) ≤ 4 * etvDist (ν n) (ν n ∗ Measure.dirac s) := by
    intro n
    have h1 : (ν n ∗ ρ) ∗ Measure.dirac s = ρ ∗ (ν n ∗ Measure.dirac s) := by
      rw [Measure.conv_comm (ν n) ρ, Measure.conv_assoc]
    rw [h1, Measure.conv_comm (ν n) ρ]
    refine (Kallenberg.Internal.Measure.etvDist_conv_conv_le ρ (ν n) (ν n ∗ Measure.dirac s)).trans (le_of_eq ?_)
    rw [measure_univ, one_mul, ← mul_assoc]
    norm_num
  have hlim := ENNReal.Tendsto.const_mul (a := 4) (hν.2 s) (Or.inr (by norm_num))
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n ↦ zero_le) hbd

end Convolution

/-! ### Random measures of finite intensity -/

section FiniteIntensity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (ν n)]

/-- Step for [kallenberg2021], Theorem 30.12 (ii), for a finite intensity: the distance on `B`
between `η ∗ ν_n` and `η ∗ (ν_n ∗ ρ)` is almost surely at most a random variable whose mean tends to
`0`. -/
theorem exists_etvDist_conv_conv_le_of_lintegral_lt_top {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hη : IsStationaryRandomMeasure η P) (hsf : ∀ ω, SFinite (η ω)) (hc : ∫⁻ ω, η ω (Kallenberg.euclideanCube 1) ∂P < ∞)
    (hν : Measure.IsAsymptoticallyInvariant ν atTop) (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hBv : volume B ≠ ∞) :
    ∃ A : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (A n)) ∧
      (∀ n, ∀ᵐ ω ∂P, etvDist ((η ω ∗ ν n).restrict B) ((η ω ∗ (ν n ∗ ρ)).restrict B) ≤ A n ω) ∧
      Tendsto (fun n ↦ ∫⁻ ω, A n ω ∂P) atTop (𝓝 0) := by
  choose σ σ' hσ hσ' hadd hmass using fun n ↦ exists_add_eq_add_and_etvDist_eq (ν n) (ν n ∗ ρ)
  have hmeas : ∀ (τ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure τ], Measurable fun ω ↦ (η ω ∗ τ) B := fun τ _ ↦
    (Measure.measurable_coe hB).comp ((measurable_conv_right τ).comp hη.measurable)
  have hfin : ∀ (τ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure τ], ∀ᵐ ω ∂P, (η ω ∗ τ) B < ∞ := fun τ _ ↦ by
    refine ae_lt_top (hmeas τ) ?_
    rw [lintegral_conv_apply_eq_mul hη τ hB]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hBv (measure_ne_top _ _)) hc.ne
  refine ⟨fun n ω ↦ (η ω ∗ σ n) B + (η ω ∗ σ' n) B, fun n ↦ (hmeas (σ n)).add (hmeas (σ' n)), fun n ↦ ?_, ?_⟩
  · filter_upwards [hfin (ν n), hfin (ν n ∗ ρ)] with ω h1 h2
    have := hsf ω
    have : IsFiniteMeasure ((η ω ∗ ν n).restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have : IsFiniteMeasure ((η ω ∗ (ν n ∗ ρ)).restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have h : (η ω ∗ ν n).restrict B + (η ω ∗ σ' n).restrict B = (η ω ∗ (ν n ∗ ρ)).restrict B + (η ω ∗ σ n).restrict B := by
      rw [← Measure.restrict_add, ← Measure.restrict_add, ← Measure.conv_add, ← Measure.conv_add, hadd n]
    simpa only [Measure.restrict_apply_univ] using etvDist_le_of_add_eq_add h
  · have hmean : ∀ n, ∫⁻ ω, (η ω ∗ σ n) B + (η ω ∗ σ' n) B ∂P =
        (volume B * ∫⁻ ω, η ω (Kallenberg.euclideanCube 1) ∂P) * etvDist (ν n) (ν n ∗ ρ) := by
      intro n
      rw [lintegral_add_left (hmeas (σ n)), lintegral_conv_apply_eq_mul hη (σ n) hB, lintegral_conv_apply_eq_mul hη (σ' n) hB, ← hmass n]
      ring
    simp only [hmean]
    have hlim := ENNReal.Tendsto.const_mul (a := volume B * ∫⁻ ω, η ω (Kallenberg.euclideanCube 1) ∂P)
      (Measure.IsAsymptoticallyInvariant.tendsto_etvDist_conv ν hν ρ) (Or.inr (ENNReal.mul_ne_top hBv hc.ne))
    rwa [mul_zero] at hlim

/-- Step for [kallenberg2021], Theorem 30.12 (ii), for a finite intensity: for the uniform law `ρ`
on the unit cube, the distance on `B` between `η ∗ (ν_n ∗ ρ)` and the multiple of Lebesgue measure
by the sample intensity is almost surely at most a random variable whose mean tends to `0`. -/
theorem exists_etvDist_conv_restrict_cube_le_of_lintegral_lt_top {η : Ω → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))}
    (hηm : Measurable η) (hη : IsStationaryRandomMeasure (fun ω ↦ (η ω : Measure (EuclideanSpace ℝ (Fin d)))) P)
    (hc : ∫⁻ ω, (η ω : Measure (EuclideanSpace ℝ (Fin d))) (Kallenberg.euclideanCube 1) ∂P < ∞)
    (hν : Measure.IsAsymptoticallyInvariant ν atTop) {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hBv : volume B ≠ ∞) :
    ∃ D : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (D n)) ∧
      (∀ n, ∀ᵐ ω ∂P, etvDist (((η ω : Measure (EuclideanSpace ℝ (Fin d))) ∗ (ν n ∗ volume.restrict (Kallenberg.euclideanCube 1))).restrict B)
        ((sampleIntensity (fun ω ↦ (η ω : Measure (EuclideanSpace ℝ (Fin d)))) P ω • volume).restrict B) ≤ D n ω) ∧
      Tendsto (fun n ↦ ∫⁻ ω, D n ω ∂P) atTop (𝓝 0) := by
  set C : Set (EuclideanSpace ℝ (Fin d)) := Kallenberg.euclideanCube 1 with hCdef
  have hC : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hC1 : volume C = 1 := volume_euclideanCube_one d
  have hρ : IsProbabilityMeasure (volume.restrict C) := isProbabilityMeasure_restrict_of_volume_eq_one hC1
  set c : ℝ≥0∞ := ∫⁻ ω, (η ω : Measure (EuclideanSpace ℝ (Fin d))) C ∂P with hcdef
  set Z : Ω → ℝ≥0∞ := sampleIntensity (fun ω ↦ (η ω : Measure (EuclideanSpace ℝ (Fin d)))) P with hZdef
  have hle := comap_jointInvariants_translate_le hη.measurable
  have hZm : Measurable Z := (measurable_sampleIntensity _ P).mono hle le_rfl
  have hZc : ∫⁻ ω, Z ω ∂P = c := lintegral_condLExp hle P _
  -- the density of `ν_n ∗ ρ`
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun n x ↦ (ν n {y | x - y ∈ C}).toNNReal
  have hFcoe : ∀ n x, (F n x : ℝ≥0∞) = ν n {y | x - y ∈ C} := fun n x ↦ ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hFw : ∀ n, IsWeightFunction (F n) := fun n ↦
    ⟨(measurable_conv_restrict_apply hC (ν n)).ennreal_toNNReal, by
      simp only [hFcoe]
      exact lintegral_conv_restrict_apply_eq_one hC hC1 (ν n)⟩
  have hFd : ∀ n, ν n ∗ volume.restrict C = volume.withDensity fun x ↦ (F n x : ℝ≥0∞) := fun n ↦ by
    simp only [hFcoe]
    exact conv_restrict_eq_withDensity hC (ν n)
  have hFi : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (F n x : ℝ≥0∞)) atTop := by
    have h := isAsymptoticallyInvariant_conv_right hν (volume.restrict C)
    simpa only [hFd] using h
  -- the density of `η ∗ (ν_n ∗ ρ)`
  let φ : ℕ → Ω → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n ω x ↦ ∫⁻ y, (F n (x - y) : ℝ≥0∞) ∂(η ω : Measure (EuclideanSpace ℝ (Fin d)))
  have hφm : ∀ n, Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ φ n p.1 p.2 := fun n ↦
    measurable_lintegral_boundedlyFinite (α := Ω × EuclideanSpace ℝ (Fin d)) (η := fun p ↦ η p.1) (hηm.comp measurable_fst)
      (f := fun q ↦ (F n (q.1.2 - q.2) : ℝ≥0∞))
      ((hFw n).measurable.coe_nnreal_ennreal.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
  have hφd : ∀ n ω, (η ω : Measure (EuclideanSpace ℝ (Fin d))) ∗ (ν n ∗ volume.restrict C) = volume.withDensity (φ n ω) := by
    intro n ω
    have : SigmaFinite (η ω : Measure (EuclideanSpace ℝ (Fin d))) := Measure.sigmaFinite_of_isBoundedlyFinite _
    rw [hFd n]
    exact conv_withDensity_eq_withDensity_lintegral _ (hFw n).measurable.coe_nnreal_ennreal
  have hφc : ∀ n x, ∫⁻ ω, φ n ω x ∂P = c := by
    intro n x
    have hw := isWeightFunction_comp_sub_const (hFw n) x
    have h := setLIntegral_lintegral_eq_lintegral_mul hη (H := Set.univ) MeasurableSet.univ hw.measurable.coe_nnreal_ennreal
    rw [hw.lintegral_eq_one, one_mul] at h
    simpa only [Measure.restrict_univ] using h
  let G : ℕ → Ω → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n ω x ↦ (φ n ω x - Z ω) + (Z ω - φ n ω x)
  have hGm : ∀ n, Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ G n p.1 p.2 := fun n ↦
    ((hφm n).sub (hZm.comp measurable_fst)).add ((hZm.comp measurable_fst).sub (hφm n))
  refine ⟨fun n ω ↦ ∫⁻ x in B, G n ω x, fun n ↦ (hGm n).lintegral_prod_right', fun n ↦ ?_, ?_⟩
  · have hmc : Measurable fun ω ↦ ((η ω : Measure (EuclideanSpace ℝ (Fin d))) ∗ (ν n ∗ volume.restrict C)) B :=
      (Measure.measurable_coe hB).comp ((measurable_conv_right _).comp hη.measurable)
    have hf1 : ∀ᵐ ω ∂P, ((η ω : Measure (EuclideanSpace ℝ (Fin d))) ∗ (ν n ∗ volume.restrict C)) B < ∞ := by
      refine ae_lt_top hmc ?_
      rw [lintegral_conv_apply_eq_mul hη _ hB]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hBv (measure_ne_top _ _)) hc.ne
    have hf2 : ∀ᵐ ω ∂P, Z ω < ∞ := ae_lt_top hZm (by rw [hZc]; exact hc.ne)
    filter_upwards [hf1, hf2] with ω h1 h2
    have e1 : ((η ω : Measure (EuclideanSpace ℝ (Fin d))) ∗ (ν n ∗ volume.restrict C)).restrict B =
        (volume.restrict B).withDensity (φ n ω) := by
      rw [hφd n ω, restrict_withDensity hB]
    have e2 : (Z ω • (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict B = (volume.restrict B).withDensity fun _ ↦ Z ω := by
      rw [withDensity_const, Measure.restrict_smul]
    have i1 : IsFiniteMeasure ((volume.restrict B).withDensity (φ n ω)) := by
      rw [← e1]
      exact ⟨by rwa [Measure.restrict_apply_univ]⟩
    have i2 : IsFiniteMeasure ((volume.restrict B).withDensity fun _ : EuclideanSpace ℝ (Fin d) ↦ Z ω) := by
      rw [← e2]
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top h2 hBv.lt_top
    rw [e1, e2]
    exact etvDist_withDensity_le_lintegral_tsub_add_tsub _ ((hφm n).comp measurable_prodMk_left) measurable_const
  · have hswap : ∀ n, ∫⁻ ω, (∫⁻ x in B, G n ω x) ∂P = ∫⁻ x in B, (∫⁻ ω, G n ω x ∂P) := fun n ↦
      lintegral_lintegral_swap (hGm n).aemeasurable
    simp only [hswap]
    have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hBv.lt_top⟩
    refine Kallenberg.Internal.Measure.tendsto_lintegral_zero_of_le_const (C := c + c) (ENNReal.add_ne_top.2 ⟨hc.ne, hc.ne⟩)
      (fun n x ↦ ?_) fun x ↦ ?_
    · calc ∫⁻ ω, G n ω x ∂P ≤ ∫⁻ ω, φ n ω x + Z ω ∂P := lintegral_mono fun ω ↦ add_le_add tsub_le_self tsub_le_self
        _ = c + c := by rw [lintegral_add_right _ hZm, hφc n x, hZc]
    · exact tendsto_lintegral_add_tsub_add_tsub_sampleIntensity_of_lintegral_lt_top hη (fun n ↦ isWeightFunction_comp_sub_const (hFw n) x)
        (isAsymptoticallyInvariant_withDensity_comp_sub_const hFw hFi x) hc

/-- Step for [kallenberg2021], Theorem 30.12 (ii), for a finite intensity: the distance on `B`
between `η ∗ ν_n` and the multiple of Lebesgue measure by the sample intensity is almost surely at
most a random variable whose mean tends to `0`. -/
theorem exists_etvDist_conv_sampleIntensity_le_of_lintegral_lt_top {η : Ω → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))}
    (hηm : Measurable η) (hη : IsStationaryRandomMeasure (fun ω ↦ (η ω : Measure (EuclideanSpace ℝ (Fin d)))) P)
    (hc : ∫⁻ ω, (η ω : Measure (EuclideanSpace ℝ (Fin d))) (Kallenberg.euclideanCube 1) ∂P < ∞)
    (hν : Measure.IsAsymptoticallyInvariant ν atTop) {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hBv : volume B ≠ ∞) :
    ∃ M : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (M n)) ∧
      (∀ n, ∀ᵐ ω ∂P, etvDist (((η ω : Measure (EuclideanSpace ℝ (Fin d))) ∗ ν n).restrict B)
        ((sampleIntensity (fun ω ↦ (η ω : Measure (EuclideanSpace ℝ (Fin d)))) P ω • volume).restrict B) ≤ M n ω) ∧
      Tendsto (fun n ↦ ∫⁻ ω, M n ω ∂P) atTop (𝓝 0) := by
  have hρ : IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Kallenberg.euclideanCube 1)) :=
    isProbabilityMeasure_restrict_of_volume_eq_one (volume_euclideanCube_one d)
  have hsf : ∀ ω, SFinite (η ω : Measure (EuclideanSpace ℝ (Fin d))) := fun ω ↦ by
    have : SigmaFinite (η ω : Measure (EuclideanSpace ℝ (Fin d))) := Measure.sigmaFinite_of_isBoundedlyFinite _
    infer_instance
  obtain ⟨A, hAm, hAle, hAlim⟩ :=
    exists_etvDist_conv_conv_le_of_lintegral_lt_top hη hsf hc hν (volume.restrict (Kallenberg.euclideanCube 1)) hB hBv
  obtain ⟨D, hDm, hDle, hDlim⟩ := exists_etvDist_conv_restrict_cube_le_of_lintegral_lt_top hηm hη hc hν hB hBv
  refine ⟨fun n ω ↦ A n ω + D n ω, fun n ↦ (hAm n).add (hDm n), fun n ↦ ?_, ?_⟩
  · filter_upwards [hAle n, hDle n] with ω h1 h2
    exact (etvDist_triangle _ _ _).trans (add_le_add h1 h2)
  · have h := hAlim.add hDlim
    rw [add_zero] at h
    refine h.congr fun n ↦ ?_
    rw [lintegral_add_left (hAm n)]

end FiniteIntensity

/-! ### Truncation at a level of the sample intensity -/

section Truncation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- A stationary random measure `ξ` coincides, on the event where its sample intensity is at most
`r`, with a stationary random measure `η` with values in the measures that are finite on bounded
sets, of intensity at most `r`, and whose sample intensity is the one of `ξ` on this event. -/
theorem exists_isStationaryRandomMeasure_eq_of_sampleIntensity_le (hξ : IsStationaryRandomMeasure ξ P) (r : ℝ≥0) :
    ∃ η : Ω → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)), Measurable η ∧
      IsStationaryRandomMeasure (fun ω ↦ (η ω : Measure (EuclideanSpace ℝ (Fin d)))) P ∧
      ∫⁻ ω, (η ω : Measure (EuclideanSpace ℝ (Fin d))) (Kallenberg.euclideanCube 1) ∂P ≤ r ∧
      ∀ᵐ ω ∂P, sampleIntensity ξ P ω ≤ r → (η ω : Measure (EuclideanSpace ℝ (Fin d))) = ξ ω ∧
        sampleIntensity (fun ω ↦ (η ω : Measure (EuclideanSpace ℝ (Fin d)))) P ω = sampleIntensity ξ P ω := by
  classical
  set g := intensityFunctional ξ P with hgdef
  have hgJ := measurable_intensityFunctional ξ P
  have hgm : Measurable g := hgJ.mono (jointInvariants_le _) le_rfl
  let T : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun μ ↦ if g (μ : Measure (EuclideanSpace ℝ (Fin d))) ≤ r then μ else ⟨0, inferInstance⟩
  have hval : Measurable fun μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦ (μ : Measure (EuclideanSpace ℝ (Fin d))) :=
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
  have hTm : Measurable T := Measurable.ite ((hgm.comp hval) measurableSet_Iic) measurable_id measurable_const
  have hTpos : ∀ μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)), g (μ : Measure (EuclideanSpace ℝ (Fin d))) ≤ r → T μ = μ :=
    fun μ h ↦ ite_eq_left h
  have hTneg : ∀ μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)), ¬ g (μ : Measure (EuclideanSpace ℝ (Fin d))) ≤ r →
      (T μ : Measure (EuclideanSpace ℝ (Fin d))) = 0 := fun μ h ↦ by
    have h' : T μ = ⟨0, inferInstance⟩ := ite_eq_right h
    rw [h']
    rfl
  have hT_le : ∀ μ, (T μ : Measure (EuclideanSpace ℝ (Fin d))) ≤ (μ : Measure (EuclideanSpace ℝ (Fin d))) := fun μ ↦ by
    by_cases h : g (μ : Measure (EuclideanSpace ℝ (Fin d))) ≤ r
    · rw [hTpos μ h]
    · rw [hTneg μ h]
      exact Measure.zero_le _
  have hT_eq : ∀ (s : EuclideanSpace ℝ (Fin d)) (μ : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))),
      (T (boundedlyFiniteTranslate s μ) : Measure (EuclideanSpace ℝ (Fin d))) =
        (T μ : Measure (EuclideanSpace ℝ (Fin d))).translate (-s) := fun s μ ↦ by
    have hinv : g (boundedlyFiniteTranslate s μ : Measure (EuclideanSpace ℝ (Fin d))) = g (μ : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [coe_boundedlyFiniteTranslate]
      exact intensityFunctional_translate ξ P _ _
    by_cases h : g (μ : Measure (EuclideanSpace ℝ (Fin d))) ≤ r
    · rw [hTpos μ h, hTpos _ (hinv.trans_le h), coe_boundedlyFiniteTranslate]
    · rw [hTneg μ h, hTneg _ (by rwa [hinv]), Measure.translate, Measure.map_zero]
  let η : Ω → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) := fun ω ↦ T (ξ ω).boundedlyFiniteVersion
  have hηm : Measurable η := hTm.comp (measurable_boundedlyFiniteVersion_comp hξ.measurable)
  have hηst : IsStationaryRandomMeasure (fun ω ↦ (η ω : Measure (EuclideanSpace ℝ (Fin d)))) P :=
    isStationaryRandomMeasure_comp_boundedlyFiniteVersion hξ (hval.comp hTm) hT_le hT_eq
  have hηsi := sampleIntensity_comp_boundedlyFiniteVersion_ae_eq_condLExp hξ (hval.comp hTm) hT_le hT_eq
  -- the invariant event
  have hle := comap_jointInvariants_translate_le hξ.measurable
  let H : Set Ω := {ω | g (ξ ω) ≤ r}
  have hH : MeasurableSet[(MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap ξ] H :=
    ⟨{μ | g μ ≤ r}, hgJ measurableSet_Iic, rfl⟩
  have hHm : MeasurableSet H := hle _ hH
  have hver := coe_boundedlyFiniteVersion_ae_eq hξ
  have hZ := sampleIntensity_ae_eq_intensityFunctional (P := P) hξ.measurable
  have hηval : ∀ᵐ ω ∂P, (η ω : Measure (EuclideanSpace ℝ (Fin d))) (Kallenberg.euclideanCube 1) =
      H.indicator (fun ω ↦ ξ ω (Kallenberg.euclideanCube 1)) ω := by
    filter_upwards [hver] with ω hω
    by_cases h : ω ∈ H
    · have h' : g ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) ≤ r := by rw [hω]; exact h
      rw [Set.indicator_of_mem h]
      change (T (ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) _ = _
      rw [hTpos _ h', hω]
    · have h' : ¬ g ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) ≤ r := by rw [hω]; exact h
      rw [Set.indicator_of_notMem h]
      change (T (ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) _ = _
      rw [hTneg _ h', Measure.coe_zero, Pi.zero_apply]
  -- the sample intensity of the truncated measure
  have hpull : H.indicator (sampleIntensity ξ P) =ᵐ[P]
      sampleIntensity (fun ω ↦ (η ω : Measure (EuclideanSpace ℝ (Fin d)))) P := by
    refine Filter.EventuallyEq.trans ?_ hηsi.symm
    refine ae_eq_condLExp hle P _ ((measurable_sampleIntensity ξ P).indicator hH) fun s hs ↦ ?_
    have h1 : ∫⁻ ω in s, (η ω : Measure (EuclideanSpace ℝ (Fin d))) (Kallenberg.euclideanCube 1) ∂P =
        ∫⁻ ω in s, H.indicator (fun ω ↦ ξ ω (Kallenberg.euclideanCube 1)) ω ∂P := lintegral_congr_ae (ae_restrict_of_ae hηval)
    refine Eq.trans ?_ h1.symm
    rw [lintegral_indicator hHm, lintegral_indicator hHm, Measure.restrict_restrict hHm]
    exact setLIntegral_sampleIntensity hξ.measurable (MeasurableSet.inter hH hs)
  refine ⟨η, hηm, hηst, ?_, ?_⟩
  · calc ∫⁻ ω, (η ω : Measure (EuclideanSpace ℝ (Fin d))) (Kallenberg.euclideanCube 1) ∂P
        = ∫⁻ ω, H.indicator (fun ω ↦ ξ ω (Kallenberg.euclideanCube 1)) ω ∂P := lintegral_congr_ae hηval
      _ = ∫⁻ ω in H, sampleIntensity ξ P ω ∂P := by rw [lintegral_indicator hHm, setLIntegral_sampleIntensity hξ.measurable hH]
      _ = ∫⁻ ω in H, g (ξ ω) ∂P := lintegral_congr_ae (ae_restrict_of_ae hZ)
      _ ≤ ∫⁻ _ in H, (r : ℝ≥0∞) ∂P := setLIntegral_mono measurable_const fun ω hω ↦ hω
      _ = r * P H := setLIntegral_const _ _
      _ ≤ r := mul_le_of_le_one_right' prob_le_one
  · filter_upwards [hver, hZ, hpull] with ω h1 h2 h3 h4
    have hωH : ω ∈ H := by
      change intensityFunctional ξ P (ξ ω) ≤ r
      rw [← h2]
      exact h4
    refine ⟨?_, ?_⟩
    · have h' : g ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) ≤ r := by rw [h1]; exact hωH
      change (T (ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) = _
      rw [hTpos _ h', h1]
    · rw [← h3, Set.indicator_of_mem hωH]

end Truncation

/-! ### The target -/

section Smoothing

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (ν n)]

/-- If a random variable with values in `[0, ∞]` is almost surely finite, then the probability that
it exceeds `r` tends to `0` as `r → ∞`. -/
private lemma tendsto_measure_natCast_lt {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) (hfin : ∀ᵐ ω ∂P, Z ω < ∞) :
    Tendsto (fun r : ℕ ↦ P {ω | (r : ℝ≥0∞) < Z ω}) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := P) (s := fun r : ℕ ↦ {ω | (r : ℝ≥0∞) < Z ω})
    (fun r ↦ (hZ measurableSet_Ioi).nullMeasurableSet)
    (fun a b hab ω hω ↦ show (a : ℝ≥0∞) < Z ω from lt_of_le_of_lt (Nat.cast_le.2 hab) hω) ⟨0, measure_ne_top _ _⟩
  have h0 : P (⋂ r : ℕ, {ω | (r : ℝ≥0∞) < Z ω}) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hfin)
    intro hlt
    obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt hlt.ne
    exact lt_asymm hr (Set.mem_iInter.1 hω r)
  rw [h0] at h
  exact h

/-- [kallenberg2021], Theorem 30.12 (ii): let `ξ` be a stationary random measure on `ℝ^d` whose
sample intensity `ξ̄` is almost surely finite, and let the probability measures `ν_n` be
asymptotically invariant. Then `‖ξ ∗ ν_n - ξ̄ λ^d‖_B → 0` in probability for every bounded Borel set
`B`. -/
theorem tendstoInMeasureLocalTotalVariation_conv_sampleIntensity_smul_volume (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (hν : Measure.IsAsymptoticallyInvariant ν atTop) :
    TendstoInMeasureLocalTotalVariation (fun n ω ↦ ξ ω ∗ ν n) atTop (fun ω ↦ sampleIntensity ξ P ω • volume) P := by
  intro B hB hBb ε hε
  have hZm : Measurable (sampleIntensity ξ P) :=
    (measurable_sampleIntensity ξ P).mono (comap_jointInvariants_translate_le hξ.measurable) le_rfl
  -- a finite level below `ε`
  set ε' : ℝ≥0∞ := min ε 1 with hε'
  have hε0 : ε' ≠ 0 := (lt_min hε one_pos).ne'
  have hεt : ε' ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨r, hr⟩ := (ENNReal.tendsto_nhds_zero.1 (tendsto_measure_natCast_lt hZm hfin) (δ / 2) hδ2).exists
  obtain ⟨η, hηm, hηst, hηc, hηeq⟩ := exists_isStationaryRandomMeasure_eq_of_sampleIntensity_le hξ (r : ℝ≥0)
  obtain ⟨M, hMm, hMle, hMlim⟩ := exists_etvDist_conv_sampleIntensity_le_of_lintegral_lt_top hηm hηst
    (hηc.trans_lt ENNReal.coe_lt_top) hν hB hBb.measure_lt_top.ne
  have hlim : Tendsto (fun n ↦ (∫⁻ ω, M n ω ∂P) / ε') atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.div_const hMlim (Or.inr hε0)
    rwa [ENNReal.zero_div] at h
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hlim (δ / 2) hδ2] with n hn
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | ε ≤ etvDist ((ξ ω ∗ ν n).restrict B) ((sampleIntensity ξ P ω • volume).restrict B)} →
      ω ∈ {ω | (r : ℝ≥0∞) < sampleIntensity ξ P ω} ∪ {ω | ε' ≤ M n ω} := by
    filter_upwards [hηeq, hMle n] with ω h1 h2 h3
    rcases lt_or_ge (r : ℝ≥0∞) (sampleIntensity ξ P ω) with h | h
    · exact Or.inl h
    · obtain ⟨e1, e2⟩ := h1 (by simpa using h)
      rw [e1, e2] at h2
      exact Or.inr ((min_le_left _ _).trans (le_trans h3 h2))
  calc P {ω | ε ≤ etvDist ((ξ ω ∗ ν n).restrict B) ((sampleIntensity ξ P ω • volume).restrict B)}
      ≤ P ({ω | (r : ℝ≥0∞) < sampleIntensity ξ P ω} ∪ {ω | ε' ≤ M n ω}) := measure_mono_ae hsub
    _ ≤ P {ω | (r : ℝ≥0∞) < sampleIntensity ξ P ω} + P {ω | ε' ≤ M n ω} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hr ((meas_ge_le_lintegral_div (hMm n).aemeasurable hε0 hεt).trans hn)
    _ = δ := ENNReal.add_halves δ

end Smoothing

end Kallenberg.Internal.ErgodicTheory
