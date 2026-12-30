/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.DissectionPartitions
public import Kallenberg.Internal.PalmMeasures.DissectionDifferentiation
public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
public import Kallenberg.Internal.PalmMeasures.StationaryPointMasses
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto

/-! # Auxiliary results: Total variation approximation in small cells

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.LocalPalmApproximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### Total variation estimate for normalized dominated measures -/

/-- If `N ≤ N'` are finite measures, with `N univ ≠ 0`, then
`etvDist (p⁻¹ • N) (r⁻¹ • N') ≤ 2 (1 - p / r)`, where `p = N univ` and `r = N' univ`. -/
theorem etvDist_inv_smul_le_two_mul_one_sub_div {α : Type*} [MeasurableSpace α]
    {N N' : Measure α} (hNN' : N ≤ N') [IsFiniteMeasure N'] (hp0 : N Set.univ ≠ 0) :
    etvDist ((N Set.univ)⁻¹ • N) ((N' Set.univ)⁻¹ • N') ≤
      2 * (1 - N Set.univ / N' Set.univ) := by
  set p := N Set.univ
  set r := N' Set.univ
  have hpr : p ≤ r := hNN' Set.univ
  have hp_top : p ≠ ∞ := ((lt_of_le_of_lt hpr (measure_lt_top N' Set.univ)).ne)
  have hr0 : r ≠ 0 := by
    intro hr
    apply hp0
    exact le_antisymm (hr ▸ hpr) zero_le
  have hr_top : r ≠ ∞ := (measure_lt_top N' Set.univ).ne
  have hNfin : IsFiniteMeasure N := isFiniteMeasure_of_le N' hNN'
  have hpsmul : IsFiniteMeasure (p⁻¹ • N) := Measure.smul_finite N (ENNReal.inv_ne_top.2 hp0)
  have hrsmul : IsFiniteMeasure (r⁻¹ • N) := Measure.smul_finite N (ENNReal.inv_ne_top.2 hr0)
  have hrsmul' : IsFiniteMeasure (r⁻¹ • N') := Measure.smul_finite N' (ENNReal.inv_ne_top.2 hr0)
  have hle1 : etvDist (p⁻¹ • N) (r⁻¹ • N) = 1 - p / r := by
    have hle : r⁻¹ • N ≤ p⁻¹ • N := by
      refine Measure.le_iff.mpr fun s _ => ?_
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_left (ENNReal.inv_le_inv' hpr) (N s)
    rw [etvDist_of_ge hle]
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [ENNReal.inv_mul_cancel hp0 hp_top, ENNReal.div_eq_inv_mul]
  have hle2 : etvDist (r⁻¹ • N) (r⁻¹ • N') = 1 - p / r := by
    have hle : r⁻¹ • N ≤ r⁻¹ • N' := by
      refine Measure.le_iff.mpr fun s _ => ?_
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_right (hNN' s) _
    rw [etvDist_of_le hle]
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [ENNReal.inv_mul_cancel hr0 hr_top, ENNReal.div_eq_inv_mul]
  calc etvDist (p⁻¹ • N) (r⁻¹ • N')
      ≤ etvDist (p⁻¹ • N) (r⁻¹ • N) + etvDist (r⁻¹ • N) (r⁻¹ • N') :=
        etvDist_triangle _ _ _
    _ = (1 - p / r) + (1 - p / r) := by rw [hle1, hle2]
    _ = 2 * (1 - p / r) := (two_mul _).symm

/-! ### Pointwise identities for point measures of mass one -/

/-- For a point measure `μ` with `μ B = 1`, integrating a function of `δ_x` over `x ∈ B`
gives the same value as applying it to `μ|B`. -/
private theorem setLIntegral_indicator_dirac_eq_indicator_restrict
    {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    {μ : Measure S} (hμ : μ.IsPointMeasure) {B : Set S} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) (hμB : μ B = 1) (A : Set (Measure S)) :
    ∫⁻ y in B, (A.indicator (1 : Measure S → ℝ≥0∞)) (Measure.dirac y) ∂μ =
      (A.indicator (1 : Measure S → ℝ≥0∞)) (μ.restrict B) := by
  obtain ⟨x, hx⟩ := exists_restrict_eq_dirac_of_isPointMeasure hμ hB hBb hμB
  calc ∫⁻ y in B, (A.indicator (1 : Measure S → ℝ≥0∞)) (Measure.dirac y) ∂μ
      = ∫⁻ y, (A.indicator (1 : Measure S → ℝ≥0∞)) (Measure.dirac y) ∂(μ.restrict B) := rfl
    _ = ∫⁻ y, (A.indicator (1 : Measure S → ℝ≥0∞)) (Measure.dirac y) ∂(Measure.dirac x) := by rw [hx]
    _ = (A.indicator (1 : Measure S → ℝ≥0∞)) (Measure.dirac x) := lintegral_dirac x _
    _ = (A.indicator (1 : Measure S → ℝ≥0∞)) (μ.restrict B) := by rw [hx]

/-! ### The averaged Palm kernel measure and the intensity -/

/-- The unnormalized intensity-averaged Palm kernel measure on `B`:
its value on a measurable `A` of `Measure S` is
`∫⁻ ω, ξ ω B * 1_A(ξ|B) ∂P`. -/
private theorem bind_restrict_kernel_map_apply
    {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {η : Ω → BoundedlyFiniteMeasure S}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hη_ae : ∀ᵐ ω ∂P, (η ω : Measure S) = ξ ω)
    {κ : Kernel S (BoundedlyFiniteMeasure S)} (hκ : IsPalmKernel κ (P.bind ξ) ξ η P)
    {B : Set S} (hB : MeasurableSet B) {A : Set (Measure S)} (hA : MeasurableSet A) :
    ((P.bind ξ).restrict B).bind
        (fun x ↦ (κ x).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict B) A
      = ∫⁻ ω, ξ ω B * (A.indicator (1 : Measure S → ℝ≥0∞)) ((ξ ω).restrict B) ∂P := by
  have hval_meas : Measurable (fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict B) :=
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB).comp
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
  have hF_meas : Measurable (fun x : S ↦
      (κ x).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict B) :=
    (Measure.measurable_map _ hval_meas).comp κ.measurable
  let C : Set (S × BoundedlyFiniteMeasure S) :=
    {z | z.1 ∈ B ∧ (z.2 : Measure S).restrict B ∈ A}
  have hC_meas : MeasurableSet C :=
    (hB.preimage measurable_fst).inter (hA.preimage (hval_meas.comp measurable_snd))
  rw [Measure.bind_apply hA hF_meas.aemeasurable]
  have hmap : ∀ x : S,
      ((κ x).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict B) A =
        (κ x) ((fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict B) ⁻¹' A) :=
    fun x => Measure.map_apply hval_meas hA
  simp_rw [hmap]
  have hcomp : ∫⁻ x, (κ x) ((fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict B) ⁻¹' A)
        ∂((P.bind ξ).restrict B)
      = ∫⁻ x, (κ x) (Prod.mk x ⁻¹' C) ∂(P.bind ξ) := by
    rw [← lintegral_indicator hB
      (fun x : S ↦ (κ x) ((fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict B) ⁻¹' A))]
    congr 1
    funext x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      congr 1
      ext μ
      simp [C, hx]
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' C = ∅ := by
        ext μ
        simp [C, hx]
      rw [hempty, measure_empty]
  rw [hcomp]
  have hcamp : ∫⁻ x, (κ x) (Prod.mk x ⁻¹' C) ∂(P.bind ξ) = campbellMeasure ξ η P C := by
    have hSig : SigmaFinite (P.bind ξ) := hκ.sigmaFinite
    have hsf : SFinite (P.bind ξ) := inferInstance
    have hkf : IsSFiniteKernel κ := hκ.isSFiniteKernel
    rw [hκ.campbellMeasure_eq, Measure.compProd_apply hC_meas]
  rw [hcamp]
  have hf_meas : Measurable (C.indicator (1 : S × BoundedlyFiniteMeasure S → ℝ≥0∞)) :=
    measurable_const.indicator hC_meas
  rw [show campbellMeasure ξ η P C =
      ∫⁻ z, C.indicator (1 : S × BoundedlyFiniteMeasure S → ℝ≥0∞) z ∂(campbellMeasure ξ η P) from
        (lintegral_indicator_one hC_meas).symm]
  rw [lintegral_campbellMeasure hξ hη hf_meas]
  refine lintegral_congr_ae ?_
  filter_upwards [hη_ae] with ω hω
  have hfun : (fun x : S => C.indicator (1 : S × BoundedlyFiniteMeasure S → ℝ≥0∞) (x, η ω)) =
      B.indicator (fun _ => (A.indicator (1 : Measure S → ℝ≥0∞)) ((ξ ω).restrict B)) := by
    funext x
    by_cases hx : x ∈ B
    · by_cases hA' : (ξ ω).restrict B ∈ A
      · have hmem : (x, η ω) ∈ C := by simp [C, hx, hω, hA']
        simp [Set.indicator, hmem, hA', hx]
      · have hmem : (x, η ω) ∉ C := by simp [C, hx, hω, hA']
        simp [Set.indicator, hmem, hA', hx]
    · have hmem : (x, η ω) ∉ C := by simp [C, hx]
      simp [Set.indicator, hmem, hx]
  rw [hfun, lintegral_indicator hB, setLIntegral_const, mul_comm]

/-- The mass of the unnormalized intensity-averaged Palm kernel measure on `B` is `E ξ B`. -/
private theorem bind_restrict_kernel_map_univ
    {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {η : Ω → BoundedlyFiniteMeasure S}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hη_ae : ∀ᵐ ω ∂P, (η ω : Measure S) = ξ ω)
    {κ : Kernel S (BoundedlyFiniteMeasure S)} (hκ : IsPalmKernel κ (P.bind ξ) ξ η P)
    {B : Set S} (hB : MeasurableSet B) :
    ((P.bind ξ).restrict B).bind
        (fun x ↦ (κ x).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict B) Set.univ
      = (P.bind ξ) B := by
  rw [bind_restrict_kernel_map_apply hξ hη hη_ae hκ hB MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← Measure.bind_apply hB hξ.measurable.aemeasurable]

/-- The law of `ξ|B` given `ξ B = 1`, without normalization, is dominated by the unnormalized
intensity-averaged Palm kernel measure on `B`. -/
private theorem map_restrict_le_bind_restrict_kernel_map
    {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {η : Ω → BoundedlyFiniteMeasure S}
    (hξ : IsPointProcess ξ P) (hη : Measurable η) (hη_ae : ∀ᵐ ω ∂P, (η ω : Measure S) = ξ ω)
    {κ : Kernel S (BoundedlyFiniteMeasure S)} (hκ : IsPalmKernel κ (P.bind ξ) ξ η P)
    {B : Set S} (hB : MeasurableSet B) :
    (P.restrict {ω | ξ ω B = 1}).map (fun ω ↦ (ξ ω).restrict B) ≤
      ((P.bind ξ).restrict B).bind
        (fun x ↦ (κ x).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict B) := by
  refine Measure.le_iff.mpr fun A hA => ?_
  have hRN_meas : Measurable (fun ω ↦ (ξ ω).restrict B) :=
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB).comp hξ.measurable
  have hS0_meas : MeasurableSet {ω | ξ ω B = 1} :=
    ((Measure.measurable_coe hB).comp hξ.measurable) (measurableSet_singleton 1)
  have hT_meas : MeasurableSet ((fun ω ↦ (ξ ω).restrict B) ⁻¹' A) := hRN_meas hA
  rw [Measure.map_apply hRN_meas hA, Measure.restrict_apply hT_meas]
  rw [bind_restrict_kernel_map_apply hξ.toIsRandomMeasure hη hη_ae hκ hB hA]
  have hLHS : P ((fun ω ↦ (ξ ω).restrict B) ⁻¹' A ∩ {ω | ξ ω B = 1}) =
      ∫⁻ ω, ((fun ω ↦ (ξ ω).restrict B) ⁻¹' A ∩ {ω | ξ ω B = 1}).indicator
        (1 : Ω → ℝ≥0∞) ω ∂P := (lintegral_indicator_one (hT_meas.inter hS0_meas)).symm
  rw [hLHS]
  refine lintegral_mono fun ω => ?_
  by_cases hA' : (ξ ω).restrict B ∈ A <;> by_cases h1 : ξ ω B = 1 <;>
    simp [Set.indicator, hA', h1]

/-- The law of `ξ|B` given `ξ B = 1`, without normalization, is dominated by the image under
`δ` of the restriction of `E ξ` to `B`. -/
private theorem map_restrict_le_map_dirac_restrict
    {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    {ξ : Ω → Measure S} (hξ : IsPointProcess ξ P)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    (P.restrict {ω | ξ ω B = 1}).map (fun ω ↦ (ξ ω).restrict B) ≤
      ((P.bind ξ).restrict B).map Measure.dirac := by
  refine Measure.le_iff.mpr fun A hA => ?_
  have hRN_meas : Measurable (fun ω ↦ (ξ ω).restrict B) :=
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB).comp hξ.measurable
  have hS0_meas : MeasurableSet {ω | ξ ω B = 1} :=
    ((Measure.measurable_coe hB).comp hξ.measurable) (measurableSet_singleton 1)
  have hT_meas : MeasurableSet ((fun ω ↦ (ξ ω).restrict B) ⁻¹' A) := hRN_meas hA
  have hD_meas : MeasurableSet (Measure.dirac ⁻¹' A) := Measure.measurable_dirac hA
  rw [Measure.map_apply hRN_meas hA, Measure.restrict_apply hT_meas]
  rw [Measure.map_apply Measure.measurable_dirac hA, Measure.restrict_apply hD_meas]
  have hLHS : P ((fun ω ↦ (ξ ω).restrict B) ⁻¹' A ∩ {ω | ξ ω B = 1}) =
      ∫⁻ ω, ((fun ω ↦ (ξ ω).restrict B) ⁻¹' A ∩ {ω | ξ ω B = 1}).indicator
        (1 : Ω → ℝ≥0∞) ω ∂P := (lintegral_indicator_one (hT_meas.inter hS0_meas)).symm
  have hRHS : (P.bind ξ) (Measure.dirac ⁻¹' A ∩ B) =
      ∫⁻ ω, ξ ω (Measure.dirac ⁻¹' A ∩ B) ∂P :=
    Measure.bind_apply (hD_meas.inter hB) hξ.measurable.aemeasurable
  rw [hLHS, hRHS]
  refine lintegral_mono_ae ?_
  filter_upwards [hξ.ae_isPointMeasure] with ω hpt
  by_cases h1 : ξ ω B = 1
  · have hEqRHS : ξ ω (Measure.dirac ⁻¹' A ∩ B) =
        (A.indicator (1 : Measure S → ℝ≥0∞)) ((ξ ω).restrict B) := by
      rw [← lintegral_indicator_one (hD_meas.inter hB)]
      have hfun : (fun y : S =>
          (Measure.dirac ⁻¹' A ∩ B).indicator (1 : S → ℝ≥0∞) y) =
          B.indicator (fun y => (A.indicator (1 : Measure S → ℝ≥0∞)) (Measure.dirac y)) := by
        funext y
        by_cases hy : y ∈ B <;> by_cases hAy : Measure.dirac y ∈ A <;> simp [hy, hAy]
      rw [hfun, lintegral_indicator hB]
      exact setLIntegral_indicator_dirac_eq_indicator_restrict hpt hB hBb h1 A
    rw [hEqRHS]
    by_cases hA' : (ξ ω).restrict B ∈ A
    · have hmem : ω ∈ (fun ω ↦ (ξ ω).restrict B) ⁻¹' A ∩ {ω | ξ ω B = 1} := by
        simp [hA', h1]
      simp [hmem, hA']
    · have hmem : ω ∉ (fun ω ↦ (ξ ω).restrict B) ⁻¹' A ∩ {ω | ξ ω B = 1} := by
        simp [hA', h1]
      simp [hmem, hA']
  · have hmem : ω ∉ (fun ω ↦ (ξ ω).restrict B) ⁻¹' A ∩ {ω | ξ ω B = 1} := by
      simp [h1]
    simp [hmem]

/-! ### Total variation approximation in small cells -/

section LocalPalmApproximation

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] {ξ : Ω → Measure S} {I : ℕ → ℕ → Set S}

set_option linter.unusedSectionVars false in -- the main statement has the probability instance
/-- [kallenberg2021], Theorem 31.9 (ii): along cells of a dissection system of finite intensity
containing `s`, the conditional laws of the restricted point process given that the cell is
nonempty and given that it contains exactly one point are close in total variation, and both are
close to the intensity-averaged Palm kernel law and to the normalized intensity law of a single
point. -/
theorem ae_tendsto_etvDist_cond_restrict (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hI : IsDissectionSystem I) (hcell : ∀ᵐ s ∂(P.bind ξ), ∃ n j, s ∈ I n j ∧ P.bind ξ (I n j) ≠ ∞)
    {κ : Kernel S (BoundedlyFiniteMeasure S)} (hκ : IsPalmKernel κ (P.bind ξ) ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) :
    ∀ᵐ s ∂(P.bind ξ), ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) →
      Tendsto (fun n ↦ etvDist (P[|{ω | 0 < ξ ω (I n (j n))}].map fun ω ↦ (ξ ω).restrict (I n (j n)))
          (P[|{ω | ξ ω (I n (j n)) = 1}].map fun ω ↦ (ξ ω).restrict (I n (j n)))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ etvDist (P[|{ω | ξ ω (I n (j n)) = 1}].map fun ω ↦ (ξ ω).restrict (I n (j n)))
          ((P.bind ξ)[|I n (j n)].bind fun x ↦
            (κ x).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict (I n (j n)))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ etvDist (P[|{ω | ξ ω (I n (j n)) = 1}].map fun ω ↦ (ξ ω).restrict (I n (j n)))
          ((P.bind ξ)[|I n (j n)].map Measure.dirac)) atTop (𝓝 0) := by
  let : LocalizedSpace S := localizedSpace_of_isDissectionSystem hI
  let η : Ω → BoundedlyFiniteMeasure S := fun ω ↦ (ξ ω).boundedlyFiniteVersion
  have hη : Measurable η :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  have hη_ae : ∀ᵐ ω ∂P, (η ω : Measure S) = ξ ω := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
  have hκ' : IsPalmKernel κ (P.bind ξ) ξ η P := hκ
  filter_upwards [ae_tendsto_measure_apply_div_intensity hξ hsimple hI hcell,
    ae_eventually_dissectionSystem_ne_zero_and_ne_top hI hcell] with s hconv hevent j hj
  obtain ⟨hconv_qp, hconv_pm⟩ := hconv j hj
  have hevent_m := hevent j hj
  let p : ℕ → ℝ≥0∞ := fun n ↦ P {ω | ξ ω (I n (j n)) = 1}
  let q : ℕ → ℝ≥0∞ := fun n ↦ P {ω | 0 < ξ ω (I n (j n))}
  let m : ℕ → ℝ≥0∞ := fun n ↦ (P.bind ξ) (I n (j n))
  have hconv_qp' : Tendsto (fun n ↦ q n / p n) atTop (𝓝 1) := hconv_qp
  have hconv_pm' : Tendsto (fun n ↦ p n / m n) atTop (𝓝 1) := hconv_pm
  have hpos_div : ∀ᶠ n in atTop, 0 < p n / m n :=
    hconv_pm'.eventually (isOpen_Ioi.mem_nhds (by simp : (1 : ℝ≥0∞) ∈ Set.Ioi 0))
  have hgood : ∀ᶠ n in atTop, 0 < p n ∧ p n ≤ q n ∧ q n ≤ m n ∧ m n < ∞ := by
    filter_upwards [hpos_div, hevent_m] with n hpn hmn
    have hp0 : p n ≠ 0 := (ENNReal.div_pos_iff.mp hpn).1
    have hm_top : m n ≠ ∞ := hmn.2
    have hm0 : m n ≠ 0 := hmn.1
    have hp_pos : 0 < p n := pos_iff_ne_zero.mpr hp0
    have hm_lt_top : m n < ∞ := lt_top_iff_ne_top.mpr hm_top
    have hp_le_q : p n ≤ q n := by
      refine measure_mono fun ω hω => ?_
      have hω' : ξ ω (I n (j n)) = 1 := hω
      change 0 < ξ ω (I n (j n))
      rw [hω']
      exact zero_lt_one
    have hq_le_m : q n ≤ m n := by
      have hB : MeasurableSet (I n (j n)) := hI.measurableSet n (j n)
      have hA_meas : MeasurableSet {ω | 0 < ξ ω (I n (j n))} :=
        ((Measure.measurable_coe hB).comp hξ.measurable) measurableSet_Ioi
      have hq_eq : q n = ∫⁻ ω, ({ω | 0 < ξ ω (I n (j n))}.indicator (1 : Ω → ℝ≥0∞)) ω ∂P :=
        (lintegral_indicator_one hA_meas).symm
      have hm_eq : m n = ∫⁻ ω, ξ ω (I n (j n)) ∂P :=
        Measure.bind_apply hB hξ.measurable.aemeasurable
      rw [hq_eq, hm_eq]
      refine lintegral_mono_ae ?_
      filter_upwards [hξ.ae_isPointMeasure] with ω hpt
      by_cases h : 0 < ξ ω (I n (j n))
      · rw [Set.indicator_of_mem (show ω ∈ {ω | 0 < ξ ω (I n (j n))} from h), Pi.one_apply]
        obtain ⟨k, hk⟩ := hpt (I n (j n)) hB (hI.isBounded n (j n))
        rw [hk] at h ⊢
        have hkpos : 0 < k := by exact_mod_cast h
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hkpos.ne'
        exact_mod_cast hk1
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | 0 < ξ ω (I n (j n))} from h)]
        exact zero_le
    exact ⟨hp_pos, hp_le_q, hq_le_m, hm_lt_top⟩
  have hcond_pq : ∀ᶠ n in atTop, p n / q n = (q n / p n)⁻¹ := by
    filter_upwards [hgood] with n hn
    have hp_top : p n ≠ ∞ := ne_of_lt (lt_of_le_of_lt (hn.2.1.trans hn.2.2.1) hn.2.2.2)
    have hp0 : p n ≠ 0 := ne_of_gt hn.1
    exact (ENNReal.inv_div (Or.inl hp_top) (Or.inl hp0)).symm
  have hconv_pq : Tendsto (fun n ↦ p n / q n) atTop (𝓝 1) := by
    have hcont : Continuous (fun x : ℝ≥0∞ => x⁻¹) := continuous_inv
    have hinv : Tendsto (fun n ↦ (q n / p n)⁻¹) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (hcont.tendsto (1 : ℝ≥0∞)).comp hconv_qp'
    exact hinv.congr' (hcond_pq.mono fun n hn => hn.symm)
  have hsub_pq : Tendsto (fun n ↦ 1 - p n / q n) atTop (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ≥0∞ => 1 - x) :=
      ENNReal.continuous_sub_left ENNReal.one_ne_top
    simpa [Function.comp_def] using (hcont.tendsto (1 : ℝ≥0∞)).comp hconv_pq
  have hsub_pm : Tendsto (fun n ↦ 1 - p n / m n) atTop (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ≥0∞ => 1 - x) :=
      ENNReal.continuous_sub_left ENNReal.one_ne_top
    simpa [Function.comp_def] using (hcont.tendsto (1 : ℝ≥0∞)).comp hconv_pm'
  have htwo_pq : Tendsto (fun n ↦ 2 * (1 - p n / q n)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hsub_pq (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    simpa using h
  have htwo_pm : Tendsto (fun n ↦ 2 * (1 - p n / m n)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hsub_pm (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    simpa using h
  have hbound1 : ∀ᶠ n in atTop,
      etvDist (P[|{ω | 0 < ξ ω (I n (j n))}].map fun ω ↦ (ξ ω).restrict (I n (j n)))
        (P[|{ω | ξ ω (I n (j n)) = 1}].map fun ω ↦ (ξ ω).restrict (I n (j n))) ≤
        2 * (1 - p n / q n) := by
    filter_upwards [hgood] with n hn
    let B : Set S := I n (j n)
    let RN : Ω → Measure S := fun ω ↦ (ξ ω).restrict B
    let Np : Measure (Measure S) := (P.restrict {ω | ξ ω B = 1}).map RN
    let Nq : Measure (Measure S) := (P.restrict {ω | 0 < ξ ω B}).map RN
    have hB : MeasurableSet B := hI.measurableSet n (j n)
    have hRN_meas : Measurable RN :=
      (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB).comp hξ.measurable
    have hNp_univ : Np Set.univ = p n := by
      rw [Measure.map_apply hRN_meas MeasurableSet.univ]
      simp [RN, p, B]
    have hNq_univ : Nq Set.univ = q n := by
      rw [Measure.map_apply hRN_meas MeasurableSet.univ]
      simp [RN, q, B]
    have hNp_le_Nq : Np ≤ Nq := by
      refine Measure.map_mono (Measure.restrict_mono_set P ?_) hRN_meas
      intro ω hω
      have hω' : ξ ω B = 1 := hω
      change 0 < ξ ω B
      rw [hω']
      exact zero_lt_one
    have hNq_fin : IsFiniteMeasure Nq := by
      rw [isFiniteMeasure_iff, hNq_univ]
      exact lt_of_le_of_lt hn.2.2.1 hn.2.2.2
    have hp0 : Np Set.univ ≠ 0 := by
      rw [hNp_univ]
      exact hn.1.ne'
    have hle := etvDist_inv_smul_le_two_mul_one_sub_div (N := Np) (N' := Nq) hNp_le_Nq hp0
    have hcond_q : P[|{ω | 0 < ξ ω B}].map RN = (q n)⁻¹ • Nq := by
      change ((P {ω | 0 < ξ ω B})⁻¹ • P.restrict {ω | 0 < ξ ω B}).map RN = _
      exact Measure.map_smul _ hRN_meas.aemeasurable
    have hcond_p : P[|{ω | ξ ω B = 1}].map RN = (p n)⁻¹ • Np := by
      change ((P {ω | ξ ω B = 1})⁻¹ • P.restrict {ω | ξ ω B = 1}).map RN = _
      exact Measure.map_smul _ hRN_meas.aemeasurable
    rw [etvDist_comm, hcond_q, hcond_p]
    rwa [hNp_univ, hNq_univ] at hle
  have hbound2 : ∀ᶠ n in atTop,
      etvDist (P[|{ω | ξ ω (I n (j n)) = 1}].map fun ω ↦ (ξ ω).restrict (I n (j n)))
        ((P.bind ξ)[|I n (j n)].bind fun x ↦
          (κ x).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict (I n (j n))) ≤
        2 * (1 - p n / m n) := by
    filter_upwards [hgood] with n hn
    let B : Set S := I n (j n)
    let RN : Ω → Measure S := fun ω ↦ (ξ ω).restrict B
    let F : S → Measure (Measure S) :=
      fun x ↦ (κ x).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict B
    let Np : Measure (Measure S) := (P.restrict {ω | ξ ω B = 1}).map RN
    let M : Measure (Measure S) := ((P.bind ξ).restrict B).bind F
    have hB : MeasurableSet B := hI.measurableSet n (j n)
    have hRN_meas : Measurable RN :=
      (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB).comp hξ.measurable
    have hF_meas : Measurable F := by
      refine (Measure.measurable_map _ ?_).comp κ.measurable
      exact (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB).comp
        BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
    have hNp_univ : Np Set.univ = p n := by
      rw [Measure.map_apply hRN_meas MeasurableSet.univ]
      simp [RN, p, B]
    have hM_univ : M Set.univ = m n :=
      bind_restrict_kernel_map_univ hξ.toIsRandomMeasure hη hη_ae hκ' hB
    have hNp_le_M : Np ≤ M :=
      map_restrict_le_bind_restrict_kernel_map hξ hη hη_ae hκ' hB
    have hM_fin : IsFiniteMeasure M := by
      rw [isFiniteMeasure_iff, hM_univ]
      exact hn.2.2.2
    have hp0 : Np Set.univ ≠ 0 := by
      rw [hNp_univ]
      exact hn.1.ne'
    have hle := etvDist_inv_smul_le_two_mul_one_sub_div (N := Np) (N' := M) hNp_le_M hp0
    have hcond_p : P[|{ω | ξ ω B = 1}].map RN = (p n)⁻¹ • Np := by
      change ((P {ω | ξ ω B = 1})⁻¹ • P.restrict {ω | ξ ω B = 1}).map RN = _
      exact Measure.map_smul _ hRN_meas.aemeasurable
    have hcond_m : (P.bind ξ)[|B].bind F = (m n)⁻¹ • M := by
      change (((P.bind ξ) B)⁻¹ • (P.bind ξ).restrict B).bind F = _
      exact Measure.bind_smul _ _ hF_meas.aemeasurable
    rw [hcond_p, hcond_m]
    rwa [hNp_univ, hM_univ] at hle
  have hbound3 : ∀ᶠ n in atTop,
      etvDist (P[|{ω | ξ ω (I n (j n)) = 1}].map fun ω ↦ (ξ ω).restrict (I n (j n)))
        ((P.bind ξ)[|I n (j n)].map Measure.dirac) ≤
        2 * (1 - p n / m n) := by
    filter_upwards [hgood] with n hn
    let B : Set S := I n (j n)
    let RN : Ω → Measure S := fun ω ↦ (ξ ω).restrict B
    let Np : Measure (Measure S) := (P.restrict {ω | ξ ω B = 1}).map RN
    let L : Measure (Measure S) := ((P.bind ξ).restrict B).map Measure.dirac
    have hB : MeasurableSet B := hI.measurableSet n (j n)
    have hBb : Bornology.IsBounded B := hI.isBounded n (j n)
    have hRN_meas : Measurable RN :=
      (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB).comp hξ.measurable
    have hNp_univ : Np Set.univ = p n := by
      rw [Measure.map_apply hRN_meas MeasurableSet.univ]
      simp [RN, p, B]
    have hL_univ : L Set.univ = m n := by
      rw [Measure.map_apply Measure.measurable_dirac MeasurableSet.univ]
      simp [B, m]
    have hNp_le_L : Np ≤ L :=
      map_restrict_le_map_dirac_restrict hξ hB hBb
    have hL_fin : IsFiniteMeasure L := by
      rw [isFiniteMeasure_iff, hL_univ]
      exact hn.2.2.2
    have hp0 : Np Set.univ ≠ 0 := by
      rw [hNp_univ]
      exact hn.1.ne'
    have hle := etvDist_inv_smul_le_two_mul_one_sub_div (N := Np) (N' := L) hNp_le_L hp0
    have hcond_p : P[|{ω | ξ ω B = 1}].map RN = (p n)⁻¹ • Np := by
      change ((P {ω | ξ ω B = 1})⁻¹ • P.restrict {ω | ξ ω B = 1}).map RN = _
      exact Measure.map_smul _ hRN_meas.aemeasurable
    have hcond_d : (P.bind ξ)[|B].map Measure.dirac = (m n)⁻¹ • L := by
      change (((P.bind ξ) B)⁻¹ • (P.bind ξ).restrict B).map Measure.dirac = _
      exact Measure.map_smul _ Measure.measurable_dirac.aemeasurable
    rw [hcond_p, hcond_d]
    rwa [hNp_univ, hL_univ] at hle
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo_pq
      (Eventually.of_forall fun _ => zero_le) hbound1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo_pm
      (Eventually.of_forall fun _ => zero_le) hbound2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo_pm
      (Eventually.of_forall fun _ => zero_le) hbound3

end LocalPalmApproximation

end Kallenberg.Internal.PalmMeasures
