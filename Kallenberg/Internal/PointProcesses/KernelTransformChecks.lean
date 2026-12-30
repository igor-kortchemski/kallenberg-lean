/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.TransformKernelConstruction
public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness
public import Kallenberg.Internal.PointProcesses.MarkingFiltrationChecks
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Kallenberg.Internal.PointProcesses.TransformKernelLaplace
public import Kallenberg.Internal.PointProcesses.ThinningProcesses

/-! # Auxiliary results: the definitions of transforms and thinnings

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Classical
open scoped ENNReal NNReal Topology unitInterval symmDiff

namespace Kallenberg.Internal.PointProcesses

/-! ### The characterization by conditional Laplace transforms -/

/-- If the conditional Laplace transforms of a random measure `ζ`, given a point process `ξ`, are
those of a `ν`-transform of `ξ`, then almost surely the integrals `∫ ν (s, B_n) ξ (ds)` are finite,
for the localizing sequence `(B_n)`. -/
lemma ae_lintegral_kernel_seq_lt_top_of_condExp {Ω S T : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace T] [Bornology S] [Bornology T] [LocalizedSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Kernel S T} [IsMarkovKernel ν]
    {ζ : Ω → Measure T} {ξ : Ω → Measure S}
    (hξ : IsPointProcess ξ P) (hζ : IsRandomMeasure ζ P)
    (hcond : ∀ f : T → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
      P[fun ω ↦ ENNReal.expNeg (∫⁻ t, (f t : ℝ≥0∞) ∂ζ ω) | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
        fun ω ↦ ENNReal.expNeg (∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂ξ ω)) :
    ∀ n : ℕ, ∀ᵐ μ ∂(P.map ξ), ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞ := by
  classical
  intro n
  let B : Set T := LocalizedSpace.seq T n
  have hB : MeasurableSet B := LocalizedSpace.measurableSet_seq n
  have hBb : Bornology.IsBounded B := LocalizedSpace.isBounded_seq n
  let f : T → ℝ≥0 := B.indicator (fun _ => (1 : ℝ≥0))
  have hf_meas : Measurable f := measurable_const.indicator hB
  have hf_supp : Bornology.IsBounded (Function.support f) := by
    have hsub : Function.support f ⊆ B := by
      intro t ht
      by_contra hnot
      exact ht (by simp [f, hnot])
    exact hBb.subset hsub
  have hcond_f := hcond f hf_meas hf_supp
  -- rewrite F_f as expNeg of ζ ω B
  let F : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ t, (f t : ℝ≥0∞) ∂ζ ω)
  let G : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂ξ ω)
  have hF_eq : ∀ ω, F ω = ENNReal.expNeg (ζ ω B) := by
    intro ω
    have hcoe : ∀ t, (f t : ℝ≥0∞) = B.indicator (fun _ => (1 : ℝ≥0∞)) t := by
      intro t; by_cases ht : t ∈ B <;> simp [f, ht]
    change ENNReal.expNeg (∫⁻ t, (f t : ℝ≥0∞) ∂ζ ω) = ENNReal.expNeg (ζ ω B)
    congr 1
    simp_rw [hcoe]
    rw [lintegral_indicator_const hB]
    simp
  have hF_meas : Measurable F := by
    have hlin : Measurable fun ω => ∫⁻ t, (f t : ℝ≥0∞) ∂ζ ω :=
      (Measure.measurable_lintegral hf_meas.coe_nnreal_ennreal).comp hζ.measurable
    exact measurable_expNeg.comp hlin
  have hF_int : Integrable F P :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
        exact expNeg_le_one _)
  have hF_pos : ∀ᵐ ω ∂P, 0 < F ω := by
    filter_upwards [hζ.ae_isBoundedlyFinite] with ω hω
    rw [hF_eq ω]
    exact (expNeg_pos_iff _).2 ((Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded hBb).ne)
  have hpos_cond : ∀ᵐ ω ∂P, 0 < P[F | MeasurableSpace.comap ξ inferInstance] ω :=
    condExp_pos_of_ae_pos hξ.measurable.comap_le hF_int hF_pos
  have hG_pos : ∀ᵐ ω ∂P, 0 < G ω := by
    filter_upwards [hpos_cond, hcond_f] with ω hω hEq
    change 0 < ENNReal.expNeg (∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂ξ ω)
    rw [← hEq]
    exact hω
  have hG_fin : ∀ᵐ ω ∂P, ∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂ξ ω < ∞ := by
    filter_upwards [hG_pos] with ω hω
    exact lt_top_iff_ne_top.mpr ((expNeg_pos_iff _).1 hω)
  -- lower bound of negLog by a multiple of ν s B
  let α : ℝ := 1 - Real.exp (-1)
  have hα_pos : 0 < α := by
    have hlt : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num)
    dsimp [α]; linarith
  have hα_le_one : α ≤ 1 := by
    dsimp [α]
    linarith [Real.exp_pos (-1)]
  have hy_eq : ∀ s : S, (∫ t, ENNReal.expNeg (f t) ∂ν s) =
      1 - α * (ν s B).toReal := by
    intro s
    have hpt : ∀ t, ENNReal.expNeg (f t) =
        (1 : ℝ) - α * (if t ∈ B then (1 : ℝ) else 0) := by
      intro t
      by_cases ht : t ∈ B
      · have hft : f t = 1 := by simp [f, ht]
        rw [hft, ENNReal.expNeg_coe]
        simp [ht, α]
      · have hft : f t = 0 := by simp [f, ht]
        rw [hft, ENNReal.expNeg_coe]
        simp [ht]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    have hInt1 : Integrable (fun _ : T => (1 : ℝ)) (ν s) := integrable_const 1
    have hInd_meas : Measurable (B.indicator (fun _ : T => (1 : ℝ))) :=
      measurable_const.indicator hB
    have hInt2 : Integrable (fun t : T => α * (if t ∈ B then (1 : ℝ) else 0)) (ν s) := by
      have h : (fun t : T => α * (if t ∈ B then (1 : ℝ) else 0)) =
          fun t => α * B.indicator (fun _ => (1 : ℝ)) t := rfl
      rw [h]
      exact (integrable_const (1 : ℝ)).indicator hB |>.const_mul α
    rw [integral_sub hInt1 hInt2]
    have h1 : ∫ _t : T, (1 : ℝ) ∂(ν s) = 1 := by simp
    have h2 : ∫ t : T, α * (if t ∈ B then (1 : ℝ) else 0) ∂(ν s) =
        α * (ν s B).toReal := by
      have h : (fun t : T => α * (if t ∈ B then (1 : ℝ) else 0)) =
          fun t => α * B.indicator (fun _ => (1 : ℝ)) t := rfl
      rw [h, integral_const_mul, integral_indicator_const (1 : ℝ) hB]
      simp [Measure.real]
    rw [h1, h2]
  have hbound : ∀ s : S, ENNReal.ofReal α * ν s B ≤
      ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) := by
    intro s
    let p := (ν s B).toReal
    have hBle1 : ν s B ≤ 1 := by
      calc
        ν s B ≤ (ν s) Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := by simp
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : p ≤ 1 := by
      have h : p ≤ (1 : ℝ) := by
        have := ENNReal.toReal_mono (by simp) hBle1
        simpa using this
      exact h
    have hB_eq : ν s B = ENNReal.ofReal p := (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) hBle1)).symm
    have hy_pos : 0 < 1 - α * p := by
      have hαp : α * p ≤ α := by nlinarith [hα_pos, hp1]
      have hα_eq : α = 1 - Real.exp (-1) := rfl
      have : 0 < Real.exp (-1) := Real.exp_pos _
      nlinarith
    rw [hy_eq s, ENNReal.negLog, ite_eq_right (by linarith : ¬ 1 - α * p ≤ 0)]
    rw [hB_eq, ← ENNReal.ofReal_mul hα_pos.le, ENNReal.ofReal_le_ofReal_iff]
    · rw [ENNReal.toReal_ofReal hp0]
      have hlog := Real.log_le_sub_one_of_pos hy_pos
      have hαp0 : 0 ≤ α * p := mul_nonneg hα_pos.le hp0
      linarith
    · rw [ENNReal.toReal_ofReal hp0]
      have hlog := Real.log_le_sub_one_of_pos hy_pos
      have hlog' : Real.log (1 - α * p) ≤ -(α * p) := by linarith
      have hαp0 : 0 ≤ α * p := mul_nonneg hα_pos.le hp0
      linarith only [hlog', hαp0]
  have hξ_fin : ∀ᵐ ω ∂P, ∫⁻ s, ν s B ∂ξ ω < ∞ := by
    have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
    have hαtop : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
    have hαinv_ne_top : (ENNReal.ofReal α)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hα0
    filter_upwards [hG_fin] with ω hω
    have hle : ∫⁻ s, ν s B ∂ξ ω ≤
        (ENNReal.ofReal α)⁻¹ * ∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂ξ ω := by
      calc
        ∫⁻ s, ν s B ∂ξ ω
            ≤ ∫⁻ s, (ENNReal.ofReal α)⁻¹ * ENNReal.negLog
                (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂ξ ω := by
              refine lintegral_mono fun s => ?_
              have h := hbound s
              have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ≥0∞) ≤ (ENNReal.ofReal α)⁻¹)
              have hcancel : (ENNReal.ofReal α)⁻¹ * (ENNReal.ofReal α * ν s B) = ν s B := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hα0 hαtop]
                simp
              rwa [hcancel] at hmul
        _ = (ENNReal.ofReal α)⁻¹ * ∫⁻ s, ENNReal.negLog
              (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂ξ ω :=
            lintegral_const_mul _ (measurable_negLog.comp (measurable_integral_expNeg_kernel hf_meas.coe_nnreal_ennreal))
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hαinv_ne_top) hω)
  -- push to P.map ξ
  have hφ_meas : Measurable fun μ : Measure S => ∫⁻ s, ν s B ∂μ :=
    Measure.measurable_lintegral (Kernel.measurable_coe ν hB)
  have hae : ∀ᵐ μ ∂(P.map ξ), ∫⁻ s, ν s B ∂μ < ∞ := by
    rw [ae_iff]
    have hset : {μ : Measure S | ¬ (∫⁻ s, ν s B ∂μ < ∞)} =
        {μ : Measure S | ∫⁻ s, ν s B ∂μ = ∞} := by
      ext μ; simp [not_lt]
    have hconst : Measurable fun _ : Measure S => (∞ : ℝ≥0∞) := measurable_const
    have hmeas_set : MeasurableSet {μ : Measure S | ∫⁻ s, ν s B ∂μ = ∞} :=
      measurableSet_eq_fun hφ_meas hconst
    rw [hset, Measure.map_apply hξ.measurable hmeas_set]
    have hpre : ξ ⁻¹' {μ : Measure S | ∫⁻ s, ν s B ∂μ = ∞} =
        {ω : Ω | ¬ (∫⁻ s, ν s B ∂ξ ω < ∞)} := by
      ext ω; simp [not_lt]
    rw [hpre]
    exact ae_iff.mp hξ_fin
  exact hae

/-- If the sums `∑ ν (s_i, B_n)` are finite for the localizing sequence `(B_n)`, then
`transformLaw s ν` is carried by the measures that are finite on bounded sets. -/
lemma ae_isBoundedlyFinite_transformLaw {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [Bornology T] [LocalizedSpace T] {ν : Kernel S T} [IsMarkovKernel ν]
    {ι : Type} [Countable ι] {s : ι → S}
    (hfin : ∀ n, ∑' i, ν (s i) (LocalizedSpace.seq T n) < ∞) :
    ∀ᵐ η ∂(transformLaw s ν), η.IsBoundedlyFinite := by
  classical
  let π : Measure (ι → T) := Measure.infinitePi fun i => ν (s i)
  let Φ : (ι → T) → Measure T := fun t => Measure.sum fun i => Measure.dirac (t i)
  have hΦ : Measurable Φ := measurable_sum_dirac
  have hΦ_prob : IsProbabilityMeasure π := inferInstance
  have hstep : ∀ n : ℕ, ∀ᵐ η ∂(transformLaw s ν), η (LocalizedSpace.seq T n) < ∞ := by
    intro n
    let B : Set T := LocalizedSpace.seq T n
    have hB : MeasurableSet B := LocalizedSpace.measurableSet_seq n
    have hmeas_eval : Measurable fun η : Measure T => η B := Measure.measurable_coe hB
    have hmeas_t : Measurable fun t : ι → T => (Φ t) B := hmeas_eval.comp hΦ
    have hlin : ∫⁻ t, (Φ t) B ∂π = ∑' i, ν (s i) B := by
      have hEq : (fun t : ι → T => (Φ t) B) =
          fun t => ∑' i, (Measure.dirac (t i)) B := by
        funext t
        change (Measure.sum fun i => Measure.dirac (t i)) B = _
        rw [Measure.sum_apply _ hB]
      rw [hEq]
      have hdirac : Measurable fun x : T => (Measure.dirac x) B := by
        have hEq' : (fun x : T => (Measure.dirac x) B) =
            B.indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext x
          rw [Measure.dirac_apply' _ hB]
          rfl
        rw [hEq']
        exact measurable_const.indicator hB
      have hterm_meas : ∀ i : ι, Measurable fun t : ι → T => (Measure.dirac (t i)) B :=
        fun i => hdirac.comp (measurable_pi_apply i)
      rw [lintegral_tsum fun i => (hterm_meas i).aemeasurable]
      refine tsum_congr fun i => ?_
      calc
        ∫⁻ t : ι → T, (Measure.dirac (t i)) B ∂π
            = ∫⁻ x : T, (Measure.dirac x) B ∂(π.map fun t => t i) := by
                rw [← lintegral_map hdirac (measurable_pi_apply i)]
        _ = ∫⁻ x : T, (Measure.dirac x) B ∂(ν (s i)) := by
                rw [Measure.infinitePi_map_eval]
        _ = (ν (s i)) B := by
                simp_rw [Measure.dirac_apply' _ hB]
                change ∫⁻ x : T, B.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(ν (s i)) = (ν (s i)) B
                rw [lintegral_indicator_const hB (1 : ℝ≥0∞), one_mul]
    have hπ_ae : ∀ᵐ t ∂π, (Φ t) B < ∞ := ae_lt_top hmeas_t (by rw [hlin]; exact (hfin n).ne)
    have hcompl_meas : MeasurableSet {η : Measure T | ¬ η B < ∞} := by
      have hconst : Measurable fun _ : Measure T => (∞ : ℝ≥0∞) := measurable_const
      have hEq : {η : Measure T | ¬ η B < ∞} = {η : Measure T | η B = ∞} := by
        ext η; simp [not_lt]
      rw [hEq]
      exact measurableSet_eq_fun hmeas_eval hconst
    have hae_map : ∀ᵐ η ∂(π.map Φ), η B < ∞ := by
      rw [ae_iff]
      have hEq : {η : Measure T | ¬ η B < ∞} = {η | η B = ∞} := by ext η; simp [not_lt]
      rw [Measure.map_apply hΦ hcompl_meas]
      have hpre : Φ ⁻¹' {η : Measure T | ¬ η B < ∞} = {t : ι → T | ¬ (Φ t) B < ∞} := rfl
      rw [hpre]
      exact ae_iff.mp hπ_ae
    simpa [transformLaw, π, Φ] using hae_map
  have hall : ∀ᵐ η ∂(transformLaw s ν), ∀ n : ℕ, η (LocalizedSpace.seq T n) < ∞ :=
    ae_all_iff.2 hstep
  filter_upwards [hall] with η hη
  exact (Measure.isBoundedlyFinite_iff_seq).2 hη

private lemma transformKernel_ae_isBoundedlyFinite {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [Bornology T] [LocalizedSpace T]
    {ν : Kernel S T} [IsMarkovKernel ν] {μ : Measure S} (hbf : μ.IsBoundedlyFinite)
    (hpt : μ.IsPointMeasure)
    (hfin : ∀ n, ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞) :
    ∀ᵐ η ∂(transformKernel ν μ), η.IsBoundedlyFinite := by
  classical
  obtain ⟨ι, hι, s, hs⟩ := exists_sum_dirac_of_isPointMeasure hbf hpt
  have _ : Countable ι := hι
  have hTK : IsTransformKernel ν (transformKernel ν) := (isTransformKernel_transformKernel ν).1
  have htk : transformKernel ν μ = transformLaw s ν := by
    have hbf_sum : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite := by
      rw [hs]; exact hbf
    rw [← hs]
    exact hTK.apply_sum_dirac ι s hbf_sum
  have hfin' : ∀ n, ∑' i, ν (s i) (LocalizedSpace.seq T n) < ∞ := by
    intro n
    have hB : MeasurableSet (LocalizedSpace.seq T n) := LocalizedSpace.measurableSet_seq n
    have h := hfin n
    rw [← hs, lintegral_sum_measure] at h
    have hdirac : ∀ i, ∫⁻ x, ν x (LocalizedSpace.seq T n) ∂Measure.dirac (s i) =
        ν (s i) (LocalizedSpace.seq T n) := fun i =>
      lintegral_dirac' (s i) (Kernel.measurable_coe ν hB)
    simpa [hdirac] using h
  rw [htk]
  exact ae_isBoundedlyFinite_transformLaw hfin'

/-! ### Auxiliary facts for the conditional Laplace transform characterization -/

private lemma ae_map_cond_of_ae_map {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} (hξm : Measurable ξ)
    {A : Set (Measure S)} (hA : MeasurableSet A)
    {p : Measure S → Prop} (hp : MeasurableSet {μ | p μ})
    (h : ∀ᵐ μ ∂(P.map ξ), p μ) :
    ∀ᵐ μ ∂((ProbabilityTheory.cond P (ξ ⁻¹' A)).map ξ), p μ := by
  have hp_neg : MeasurableSet {μ | ¬ p μ} := by simpa [Set.compl_ofPred] using hp.compl
  rw [ae_iff] at h ⊢
  rw [Measure.map_apply hξm hp_neg] at h
  rw [Measure.map_apply hξm hp_neg]
  dsimp [ProbabilityTheory.cond]
  rw [Measure.restrict_apply' (hξm hA)]
  exact mul_eq_zero.mpr (Or.inr (measure_mono_null Set.inter_subset_left h))

private lemma integral_comp_measure {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [SFinite μ]
    {κ : Kernel α β} [IsSFiniteKernel κ] {f : β → E} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ z, f z ∂(κ ∘ₘ μ) = ∫ a, ∫ b, f b ∂(κ a) ∂μ := by
  have h_int_pair : Integrable (fun p : α × β => f p.2) (μ ⊗ₘ κ) :=
    (Measure.integrable_compProd_snd_iff hf.aestronglyMeasurable).2 hf
  have hsm : AEStronglyMeasurable f ((μ ⊗ₘ κ).map Prod.snd) := by
    have h_eq : (μ ⊗ₘ κ).map Prod.snd = κ ∘ₘ μ := by
      rw [← Measure.snd, Measure.snd_compProd]
    rw [h_eq]
    exact hf.aestronglyMeasurable
  rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable hsm]
  have h := Measure.integral_compProd h_int_pair
  simpa [Function.comp_def] using h

private lemma transformKernel_ae_isPointMeasure {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {ν : Kernel S T} [IsMarkovKernel ν] {μ : Measure S} (hbf : μ.IsBoundedlyFinite)
    (hpt : μ.IsPointMeasure)
    (hfin : ∀ n, ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞) :
    ∀ᵐ η ∂(transformKernel ν μ), η.IsPointMeasure := by
  classical
  obtain ⟨ι, hι, s, hs⟩ := exists_sum_dirac_of_isPointMeasure hbf hpt
  have _ : Countable ι := hι
  let π : Measure (ι → T) := Measure.infinitePi fun i => ν (s i)
  let Φ : (ι → T) → Measure T := fun t => Measure.sum fun i => Measure.dirac (t i)
  have hΦ : Measurable Φ := measurable_sum_dirac
  have hTK : IsTransformKernel ν (transformKernel ν) := (isTransformKernel_transformKernel ν).1
  have htk : transformKernel ν μ = transformLaw s ν := by
    have hbf_sum : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite := by
      rw [hs]; exact hbf
    rw [← hs]
    exact hTK.apply_sum_dirac ι s hbf_sum
  have hfin' : ∀ n, ∑' i, ν (s i) (LocalizedSpace.seq T n) < ∞ := by
    intro n
    have hB : MeasurableSet (LocalizedSpace.seq T n) := LocalizedSpace.measurableSet_seq n
    have h := hfin n
    rw [← hs, lintegral_sum_measure] at h
    have hdirac : ∀ i, ∫⁻ x, ν x (LocalizedSpace.seq T n) ∂Measure.dirac (s i) =
        ν (s i) (LocalizedSpace.seq T n) := fun i =>
      lintegral_dirac' (s i) (Kernel.measurable_coe ν hB)
    simpa [hdirac] using h
  have hbf_law : ∀ᵐ η ∂(transformLaw s ν), η.IsBoundedlyFinite :=
    ae_isBoundedlyFinite_transformLaw hfin'
  have hbf_map : ∀ᵐ η ∂(π.map Φ), η.IsBoundedlyFinite := by
    simpa [transformLaw, π, Φ] using hbf_law
  have hae_t : ∀ᵐ t ∂π, (Φ t).IsBoundedlyFinite :=
    (ae_map_iff hΦ.aemeasurable BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite).1 hbf_map
  have hae_point : ∀ᵐ t ∂π, (Φ t).IsPointMeasure := by
    filter_upwards [hae_t] with t ht
    exact isPointMeasure_sum_dirac _ ht
  have hmap_point : ∀ᵐ η ∂(π.map Φ), η.IsPointMeasure :=
    (ae_map_iff hΦ.aemeasurable measurableSet_isPointMeasure).2 hae_point
  rw [htk]
  simpa [transformLaw, π, Φ] using hmap_point

private lemma integral_expNeg_cond_map_eq_bind {Ω S T : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace T] [Bornology S] [Bornology T]
    [StandardBorelSpace S] [LocalizedSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Kernel S T} [IsMarkovKernel ν]
    {ζ : Ω → Measure T} {ξ : Ω → Measure S}
    (hξ : IsPointProcess ξ P) (hζ : IsRandomMeasure ζ P)
    {f : T → ℝ≥0} (hf : Measurable f)
    (hcond_f : P[fun ω ↦ ENNReal.expNeg (∫⁻ t, (f t : ℝ≥0∞) ∂ζ ω) | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
        fun ω ↦ ENNReal.expNeg (∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂ξ ω))
    (haeV : ∀ᵐ μ ∂(P.map ξ), μ.IsBoundedlyFinite ∧ μ.IsPointMeasure)
    {A : Set (Measure S)} (hA : MeasurableSet A) (hPA : P (ξ ⁻¹' A) ≠ 0) :
    ∫ ω, ENNReal.expNeg (∫⁻ t, (f t : ℝ≥0∞) ∂ζ ω) ∂(ProbabilityTheory.cond P (ξ ⁻¹' A)) =
      ∫ η : Measure T, ENNReal.expNeg (∫⁻ t, (f t : ℝ≥0∞) ∂η)
        ∂(((ProbabilityTheory.cond P (ξ ⁻¹' A)).map ξ).bind (transformKernel ν)) := by
  classical
  set Sset : Set Ω := ξ ⁻¹' A with hSset
  have hSm : MeasurableSet Sset := hξ.measurable hA
  let P_A : Measure Ω := ProbabilityTheory.cond P Sset
  let Q_A : Measure (Measure T) := (P_A.map ξ).bind (transformKernel ν)
  have hPS0 : P Sset ≠ 0 := hPA
  have hPStop : P Sset ≠ ∞ := measure_ne_top P Sset
  have : IsProbabilityMeasure P_A := cond_isProbabilityMeasure hPS0
  have hmarkovI : IsMarkovKernel (transformKernel ν) :=
    (isTransformKernel_transformKernel ν).1.isMarkovKernel
  have : IsProbabilityMeasure Q_A := by
    dsimp [Q_A]
    infer_instance
  let F : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ t, (f t : ℝ≥0∞) ∂ζ ω)
  let G : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂ξ ω)
  let gT : Measure T → ℝ := fun η => ENNReal.expNeg (∫⁻ t, (f t : ℝ≥0∞) ∂η)
  let y : S → ℝ := fun s => ∫ t, ENNReal.expNeg (f t) ∂(ν s)
  let H : Measure S → ℝ := fun μ => ENNReal.expNeg (∫⁻ s, ENNReal.negLog (y s) ∂μ)
  have hy_meas : Measurable y := measurable_integral_expNeg_kernel hf.coe_nnreal_ennreal
  have hneg_y_meas : Measurable fun s : S => ENNReal.negLog (y s) := measurable_negLog.comp hy_meas
  have hH_meas : Measurable H := measurable_expNeg.comp (Measure.measurable_lintegral hneg_y_meas)
  have hgT_meas : Measurable gT :=
    measurable_expNeg.comp (Measure.measurable_lintegral hf.coe_nnreal_ennreal)
  have hF_meas : Measurable F :=
    measurable_expNeg.comp ((Measure.measurable_lintegral hf.coe_nnreal_ennreal).comp hζ.measurable)
  have hG_meas : Measurable G := by
    simpa [G, H, y, Function.comp_def] using hH_meas.comp hξ.measurable
  have hF_int : Integrable F P :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
        exact expNeg_le_one _)
  have hG_int : Integrable G P :=
    Integrable.of_bound hG_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
        exact expNeg_le_one _)
  have hScomap : MeasurableSet[MeasurableSpace.comap ξ inferInstance] Sset := ⟨A, hA, rfl⟩
  have hm_le : MeasurableSpace.comap ξ inferInstance ≤ m := hξ.measurable.comap_le
  have hcondFG : P[F | MeasurableSpace.comap ξ inferInstance] =ᵐ[P] G := by
    simpa [F, G] using hcond_f
  have hsetInt_FG : ∫ ω in Sset, F ω ∂P = ∫ ω in Sset, G ω ∂P := by
    have h1 : ∫ ω in Sset, (P[F | MeasurableSpace.comap ξ inferInstance]) ω ∂P =
        ∫ ω in Sset, F ω ∂P :=
      setIntegral_condExp hm_le hF_int hScomap
    have h2 : ∫ ω in Sset, (P[F | MeasurableSpace.comap ξ inferInstance]) ω ∂P =
        ∫ ω in Sset, G ω ∂P :=
      setIntegral_congr_ae hSm (hcondFG.mono fun ω hω _ => hω)
    exact h1.symm.trans h2
  have hIntPA_FG : ∫ ω, F ω ∂P_A = ∫ ω, G ω ∂P_A := by
    have hPA_smul : P_A = (P Sset)⁻¹ • P.restrict Sset := rfl
    rw [hPA_smul, integral_smul_measure, integral_smul_measure]
    have h1 : ∫ ω, F ω ∂P.restrict Sset = ∫ ω, G ω ∂P.restrict Sset := hsetInt_FG
    rw [h1]
  have hgT_int_Q : Integrable gT Q_A :=
    Integrable.of_bound hgT_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun η => by
        rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
        exact expNeg_le_one _)
  have haeV_A : ∀ᵐ μ ∂(P_A.map ξ), μ.IsBoundedlyFinite ∧ μ.IsPointMeasure :=
    ae_map_cond_of_ae_map hξ.measurable hA
      (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.inter measurableSet_isPointMeasure) haeV
  have hIntQ : ∫ η, gT η ∂Q_A = ∫ ω, G ω ∂P_A := by
    have hQcomp : Q_A = (transformKernel ν) ∘ₘ (P_A.map ξ) := rfl
    rw [hQcomp, integral_comp_measure hgT_int_Q]
    have hpoint : ∀ᵐ μ ∂(P_A.map ξ), (∫ η, gT η ∂transformKernel ν μ) = H μ := by
      filter_upwards [haeV_A] with μ hμ
      exact transformKernel_integral_expNeg hf hμ.1 hμ.2
    rw [integral_congr_ae hpoint]
    have hmap : ∫ μ, H μ ∂(P_A.map ξ) = ∫ ω, H (ξ ω) ∂P_A :=
      integral_map hξ.measurable.aemeasurable hH_meas.aestronglyMeasurable
    simpa [G, H, y] using hmap
  have hmain : ∫ ω, F ω ∂P_A = ∫ η, gT η ∂Q_A := hIntPA_FG.trans hIntQ.symm
  simpa [P_A, Q_A, F, gT] using hmain

/-- Check of `IsKernelTransform`: for processes that are finite on bounded sets, it is characterized
by the conditional Laplace transforms of 15.2 (iii). -/
theorem isKernelTransform_iff_condExp_expNeg {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [StandardBorelSpace T]
    [Bornology T] [LocalizedSpace T] {ν : Kernel S T} [IsMarkovKernel ν]
    {ζ : Ω → Measure T} {ξ : Ω → Measure S}
    (hξ : IsPointProcess ξ P) (hζ : IsRandomMeasure ζ P) :
    IsKernelTransform ζ ξ ν P ↔ ∀ f : T → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
      P[fun ω ↦ ENNReal.expNeg (∫⁻ t, f t ∂ζ ω) | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
        fun ω ↦ ENNReal.expNeg (∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂ξ ω) := by
  classical
  constructor
  · intro hk f hf _
    exact condExp_expNeg_eq_of_isKernelTransform hk hf
  · intro hcond
    have hmarkov : IsMarkovKernel (transformKernel ν) :=
      (isTransformKernel_transformKernel ν).1.isMarkovKernel
    have hfin : ∀ n : ℕ, ∀ᵐ μ ∂(P.map ξ),
        ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞ :=
      ae_lintegral_kernel_seq_lt_top_of_condExp hξ hζ hcond
    have hfin_all : ∀ᵐ μ ∂(P.map ξ), ∀ n : ℕ,
        ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞ :=
      ae_all_iff.2 hfin
    have haeV : ∀ᵐ μ ∂(P.map ξ), μ.IsBoundedlyFinite ∧ μ.IsPointMeasure := by
      rw [ae_iff]
      have hV : MeasurableSet {μ : Measure S | μ.IsBoundedlyFinite ∧ μ.IsPointMeasure} :=
        BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.inter measurableSet_isPointMeasure
      have hcomp : {μ : Measure S | ¬ (μ.IsBoundedlyFinite ∧ μ.IsPointMeasure)} =
          {μ : Measure S | μ.IsBoundedlyFinite ∧ μ.IsPointMeasure}ᶜ := rfl
      rw [hcomp, Measure.map_apply hξ.measurable hV.compl]
      exact ae_iff.mp (hξ.ae_isBoundedlyFinite.and hξ.ae_isPointMeasure)
    have hfin_set : MeasurableSet {μ : Measure S | ∀ n : ℕ,
        ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞} := by
      have hEq : {μ : Measure S | ∀ n : ℕ, ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞} =
          ⋂ n : ℕ, {μ : Measure S | ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞} := by
        ext μ; simp
      rw [hEq]
      refine MeasurableSet.iInter fun n => ?_
      have hφ : Measurable fun μ : Measure S =>
          ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ :=
        Measure.measurable_lintegral (Kernel.measurable_coe ν (LocalizedSpace.measurableSet_seq n))
      exact measurableSet_lt hφ (measurable_const : Measurable fun _ : Measure S => (∞ : ℝ≥0∞))
    have hpt_κ : ∀ᵐ μ ∂(P.map ξ), ∀ᵐ η ∂transformKernel ν μ, η.IsPointMeasure := by
      filter_upwards [haeV, hfin_all] with μ hμ hfinμ
      exact transformKernel_ae_isPointMeasure hμ.1 hμ.2 hfinμ
    have hrect_core : ∀ (A : Set (Measure S)) (hA : MeasurableSet A) (B : Set (Measure T)) (hB : MeasurableSet B),
        P (ξ ⁻¹' A ∩ ζ ⁻¹' B) = ∫⁻ ω in ξ ⁻¹' A, transformKernel ν (ξ ω) B ∂P := by
      intro A hA B hB
      by_cases hPA : P (ξ ⁻¹' A) = 0
      · have hLHS0 : P (ξ ⁻¹' A ∩ ζ ⁻¹' B) = 0 :=
          measure_mono_null Set.inter_subset_left hPA
        have hRHS0 : ∫⁻ ω in ξ ⁻¹' A, transformKernel ν (ξ ω) B ∂P = 0 := by
          have hle : ∫⁻ ω in ξ ⁻¹' A, transformKernel ν (ξ ω) B ∂P ≤
              ∫⁻ ω in ξ ⁻¹' A, (1 : ℝ≥0∞) ∂P := by
            refine lintegral_mono fun ω => ?_
            calc transformKernel ν (ξ ω) B
                ≤ transformKernel ν (ξ ω) Set.univ := measure_mono (Set.subset_univ _)
              _ = 1 := by simp
          have h1 : ∫⁻ ω in ξ ⁻¹' A, (1 : ℝ≥0∞) ∂P = P (ξ ⁻¹' A) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
            simp
          rw [h1, hPA] at hle
          exact le_antisymm hle zero_le
        rw [hLHS0, hRHS0]
      · set Sset : Set Ω := ξ ⁻¹' A with hSset
        have hSm : MeasurableSet Sset := hξ.measurable hA
        have hPS0 : P Sset ≠ 0 := hPA
        have hPStop : P Sset ≠ ∞ := measure_ne_top P Sset
        let P_A : Measure Ω := ProbabilityTheory.cond P Sset
        let Q_A : Measure (Measure T) := (P_A.map ξ).bind (transformKernel ν)
        have : IsProbabilityMeasure P_A := cond_isProbabilityMeasure hPS0
        have : IsProbabilityMeasure Q_A := by
          dsimp [Q_A]
          infer_instance
        have hζ_A : IsRandomMeasure ζ P_A :=
          ⟨hζ.measurable, ae_cond_of_ae hζ.ae_isBoundedlyFinite⟩
        have haeV_A : ∀ᵐ μ ∂(P_A.map ξ), μ.IsBoundedlyFinite ∧ μ.IsPointMeasure :=
          ae_map_cond_of_ae_map hξ.measurable hA
            (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.inter measurableSet_isPointMeasure) haeV
        have hfin_A : ∀ᵐ μ ∂(P_A.map ξ), ∀ n : ℕ,
            ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞ :=
          ae_map_cond_of_ae_map hξ.measurable hA hfin_set hfin_all
        have hbdd_A : ∀ᵐ η ∂Q_A, η.IsBoundedlyFinite := by
          dsimp [Q_A]
          refine Measure.ae_comp_of_ae_ae BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite ?_
          filter_upwards [haeV_A, hfin_A] with μ hμ hfinμ
          exact transformKernel_ae_isBoundedlyFinite hμ.1 hμ.2 hfinμ
        have h_id_A : IsRandomMeasure (fun η : Measure T => η) Q_A :=
          ⟨measurable_id, by simpa using hbdd_A⟩
        let C : Set (Set T) := {B : Set T | MeasurableSet B ∧ Bornology.IsBounded B}
        have hC : IsDissectingSemiring C := by
          simpa [C] using (isDissectingRing_isBounded_and_supClosure (S := T)).1.isDissectingSemiring
        have h_eq_simple : ∀ f : T → ℝ≥0, IsSimpleOver C f → (∀ s, f s ≤ 1) →
            ∫ ω, ENNReal.expNeg (∫⁻ t, (f t : ℝ≥0∞) ∂ζ ω) ∂P_A =
              ∫ η : Measure T, ENNReal.expNeg (∫⁻ t, (f t : ℝ≥0∞) ∂η) ∂Q_A := by
          intro f hf_simple _
          obtain ⟨hf_meas, -, hf_supp⟩ := (isSimpleOver_spec hC).1 f hf_simple
          have h := integral_expNeg_cond_map_eq_bind hξ hζ hf_meas
            (hcond f hf_meas hf_supp) haeV hA hPA
          simpa [P_A, Q_A, Sset] using h
        have hident : IdentDistrib ζ (fun η : Measure T => η) P_A Q_A :=
          identDistrib_of_integral_expNeg_eq_simple_le_one hζ_A h_id_A hC h_eq_simple
        have hlawA : P_A.map ζ = Q_A := by
          simpa using hident.map_eq
        have hLHS : P (Sset ∩ ζ ⁻¹' B) = P Sset * Q_A B := by
          have hQ1 : Q_A B = P_A (ζ ⁻¹' B) := by
            rw [← hlawA, Measure.map_apply hζ.measurable hB]
          have hPA_apply : P_A (ζ ⁻¹' B) = (P Sset)⁻¹ * P (Sset ∩ ζ ⁻¹' B) := by
            simpa [P_A] using cond_apply hSm P (ζ ⁻¹' B)
          rw [hQ1, hPA_apply, ← mul_assoc, ENNReal.mul_inv_cancel hPS0 hPStop, one_mul]
        have hRHS : ∫⁻ ω in Sset, transformKernel ν (ξ ω) B ∂P = P Sset * Q_A B := by
          have hQ2 : Q_A B = ∫⁻ ω, transformKernel ν (ξ ω) B ∂P_A := by
            dsimp [Q_A]
            rw [Measure.bind_apply hB (Kernel.measurable (transformKernel ν)).aemeasurable]
            exact lintegral_map (Kernel.measurable_coe (transformKernel ν) hB) hξ.measurable
          rw [hQ2]
          have hPA_smul : P_A = (P Sset)⁻¹ • P.restrict Sset := rfl
          rw [hPA_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel hPS0 hPStop, one_mul]
        have hEq := hLHS.trans hRHS.symm
        simpa [Sset] using hEq
    have hrect_eq : ∀ (A : Set (Measure S)) (hA : MeasurableSet A) (B : Set (Measure T)) (hB : MeasurableSet B),
        (P.map (fun ω : Ω => (ξ ω, ζ ω))) (A ×ˢ B) =
          ((P.map ξ) ⊗ₘ transformKernel ν) (A ×ˢ B) := by
      intro A hA B hB
      have hpair_meas : Measurable (fun ω : Ω => (ξ ω, ζ ω)) :=
        hξ.measurable.prodMk hζ.measurable
      rw [Measure.map_apply hpair_meas (hA.prod hB), Measure.compProd_apply_prod hA hB,
        setLIntegral_map hA (Kernel.measurable_coe (transformKernel ν) hB) hξ.measurable]
      have hpre : (fun ω : Ω => (ξ ω, ζ ω)) ⁻¹' (A ×ˢ B) = ξ ⁻¹' A ∩ ζ ⁻¹' B := by
        ext ω; simp
      rw [hpre]
      exact hrect_core A hA B hB
    have hjoint : P.map (fun ω : Ω => (ξ ω, ζ ω)) =
        (P.map ξ) ⊗ₘ transformKernel ν := by
      refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
      · rintro _ ⟨A, hA, B, hB, rfl⟩
        exact hrect_eq A hA B hB
      · simp
    have hmapζ_eq : P.map ζ = (transformKernel ν) ∘ₘ (P.map ξ) := by
      have hpair_meas : Measurable (fun ω : Ω => (ξ ω, ζ ω)) :=
        hξ.measurable.prodMk hζ.measurable
      calc
        P.map ζ = (P.map (fun ω : Ω => (ξ ω, ζ ω))).map Prod.snd := by
          rw [Measure.map_map measurable_snd hpair_meas]
          rfl
        _ = (((P.map ξ) ⊗ₘ transformKernel ν)).map Prod.snd := by rw [hjoint]
        _ = (transformKernel ν) ∘ₘ (P.map ξ) := by
          simpa [Measure.snd] using Measure.snd_compProd (P.map ξ) (transformKernel ν)
    have haeζ_pt : ∀ᵐ ω ∂P, (ζ ω).IsPointMeasure := by
      have hmapζ_pt : ∀ᵐ η ∂(P.map ζ), η.IsPointMeasure := by
        rw [hmapζ_eq]
        exact Measure.ae_comp_of_ae_ae measurableSet_isPointMeasure hpt_κ
      exact ae_of_ae_map hζ.measurable.aemeasurable hmapζ_pt
    refine
      { isMarkovKernel := ‹IsMarkovKernel ν›
        source := hξ
        target :=
          { measurable := hζ.measurable
            ae_isBoundedlyFinite := hζ.ae_isBoundedlyFinite
            ae_isPointMeasure := haeζ_pt }
        hasCondDistrib := by
          show HasLaw (fun ω : Ω => (ξ ω, ζ ω)) ((P.map ξ) ⊗ₘ transformKernel ν) P
          exact ⟨(hξ.measurable.prodMk hζ.measurable).aemeasurable, hjoint⟩ }

end Kallenberg.Internal.PointProcesses
