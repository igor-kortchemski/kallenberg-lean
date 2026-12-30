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

/-! Laplace transforms of transform kernels, the conditional-expectation identity they imply, and
domination criteria for boundedly finite measures. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Classical
open scoped ENNReal NNReal Topology unitInterval symmDiff

namespace Kallenberg.Internal.PointProcesses

/-! ### Laplace transforms of the transform kernels -/

/-- The Laplace functional of the transform kernel `ν` applied to a boundedly finite point measure
`μ` at `f` is `expNeg (∫ negLog (∫ expNeg f dν) dμ)`. -/
lemma transformKernel_integral_expNeg {S T : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
    {ν : Kernel S T} [IsMarkovKernel ν] {f : T → ℝ≥0} (hf : Measurable f)
    {μ : Measure S} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure) :
    ∫ η, ENNReal.expNeg (∫⁻ t, (f t : ℝ≥0∞) ∂η) ∂(transformKernel ν μ)
      = ENNReal.expNeg (∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂μ) := by
  classical
  obtain ⟨ι, hι, s, hs⟩ := exists_sum_dirac_of_isPointMeasure hbf hpt
  have _ : Countable ι := hι
  let y : S → ℝ := fun s => ∫ t, ENNReal.expNeg (f t) ∂(ν s)
  have hbf_sum : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite := by
    rw [hs]; exact hbf
  have hTK : IsTransformKernel ν (transformKernel ν) := (isTransformKernel_transformKernel ν).1
  have htk : transformKernel ν μ = transformLaw s ν := by
    rw [← hs]
    exact hTK.apply_sum_dirac ι s hbf_sum
  have hf' : Measurable fun t : T => (f t : ℝ≥0∞) := hf.coe_nnreal_ennreal
  have hf_real : Measurable fun t : T => (f t : ℝ) := hf.coe_nnreal_real
  have hneg_meas : Measurable fun t : T => ENNReal.expNeg (f t) :=
    measurable_expNeg.comp hf'
  let Φ : (ι → T) → Measure T := fun t => Measure.sum fun i => Measure.dirac (t i)
  have hΦ : Measurable Φ := measurable_sum_dirac
  have hF_meas : Measurable fun η : Measure T =>
      ENNReal.expNeg (∫⁻ x, (f x : ℝ≥0∞) ∂η) :=
    measurable_expNeg.comp (Measure.measurable_lintegral hf')
  have hpush : ∫ η, ENNReal.expNeg (∫⁻ x, (f x : ℝ≥0∞) ∂η) ∂(transformLaw s ν) =
      ∫ t : ι → T, ENNReal.expNeg (∫⁻ x, (f x : ℝ≥0∞) ∂(Φ t))
        ∂(Measure.infinitePi fun i => ν (s i)) := by
    rw [transformLaw]
    exact integral_map hΦ.aemeasurable hF_meas.aestronglyMeasurable
  have hexp_point : ∀ t : ι → T,
      ENNReal.expNeg (∫⁻ x, (f x : ℝ≥0∞) ∂(Φ t)) =
        ∏' i, Real.exp (-(f (t i) : ℝ)) := by
    intro t
    have hlin : ∫⁻ x, (f x : ℝ≥0∞) ∂(Φ t) = ∑' i, (f (t i) : ℝ≥0∞) := by
      change ∫⁻ x, (f x : ℝ≥0∞) ∂(Measure.sum fun i => Measure.dirac (t i)) = _
      rw [lintegral_sum_measure]
      exact tsum_congr fun i => lintegral_dirac' (t i) hf'
    rw [hlin, expNeg_tsum_eq_tprod]
    refine tprod_congr fun i => ?_
    exact ENNReal.expNeg_coe (f (t i))
  have hy_meas : Measurable y := measurable_integral_expNeg_kernel hf'
  have hneg_y_meas : Measurable fun s : S => ENNReal.negLog (y s) :=
    measurable_negLog.comp hy_meas
  have hy_mem : ∀ s : S, y s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s
    constructor
    · exact integral_nonneg fun t => expNeg_nonneg _
    · have hint : Integrable (fun t : T => ENNReal.expNeg (f t)) (ν s) :=
        Integrable.of_bound hneg_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
            exact expNeg_le_one _)
      calc
        y s ≤ ∫ _t : T, (1 : ℝ) ∂(ν s) :=
          integral_mono hint (integrable_const 1) (fun t => expNeg_le_one _)
        _ = 1 := by simp
  rw [htk, hpush]
  simp_rw [hexp_point]
  let g : ∀ i : ι, T → ℝ := fun i x => Real.exp (-(f x : ℝ))
  have hg : ∀ i, Measurable (g i) := fun i =>
    Real.continuous_exp.measurable.comp (measurable_neg.comp hf_real)
  have hg0 : ∀ i x, 0 ≤ g i x := fun i x => (Real.exp_pos _).le
  have hg1 : ∀ i x, g i x ≤ 1 := fun i x =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _))
  have hint := integral_tprod_infinitePi (fun i => ν (s i)) hg hg0 hg1
  rw [hint]
  rw [← hs, lintegral_sum_measure, expNeg_tsum_eq_tprod]
  have hneg_dirac : ∀ i, ∫⁻ s, ENNReal.negLog (y s) ∂(Measure.dirac (s i)) =
      ENNReal.negLog (y (s i)) := fun i => lintegral_dirac' (s i) hneg_y_meas
  refine tprod_congr fun i => ?_
  have hdirac : ∫⁻ a : S, ENNReal.negLog (∫ t : T, ENNReal.expNeg (f t) ∂ν a)
      ∂Measure.dirac (s i) = ENNReal.negLog (y (s i)) := by
    change ∫⁻ a : S, ENNReal.negLog (y a) ∂Measure.dirac (s i) = _
    exact hneg_dirac i
  rw [hdirac]
  have hgy : (fun x => g i x) = fun x => ENNReal.expNeg (f x) := by
    funext x
    exact (ENNReal.expNeg_coe (f x)).symm
  rw [hgy]
  exact ((negLog_expNeg_and_expNeg_negLog).2 (y (s i)) (hy_mem (s i))).symm

/-- The conditional Laplace transform of a kernel transform `ζ` of `ξ`, given `ξ`, for a finite
measurable `f` with any support. -/
lemma condExp_expNeg_eq_of_isKernelTransform {Ω S T : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace T] [Bornology S] [Bornology T] [StandardBorelSpace S]
    [LocalizedSpace S] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Kernel S T} [IsMarkovKernel ν]
    {ζ : Ω → Measure T} {ξ : Ω → Measure S} (hk : IsKernelTransform ζ ξ ν P)
    {f : T → ℝ≥0} (hf : Measurable f) :
    P[fun ω => ENNReal.expNeg (∫⁻ t, (f t : ℝ≥0∞) ∂ζ ω) | MeasurableSpace.comap ξ inferInstance]
      =ᵐ[P] fun ω => ENNReal.expNeg (∫⁻ s, ENNReal.negLog (∫ t, ENNReal.expNeg (f t) ∂ν s) ∂ξ ω) := by
  classical
  let y : S → ℝ := fun s => ∫ t, ENNReal.expNeg (f t) ∂(ν s)
  let H : Measure S → ℝ := fun μ => ENNReal.expNeg (∫⁻ s, ENNReal.negLog (y s) ∂μ)
  let G : Ω → ℝ := fun ω => H (ξ ω)
  let gT : Measure T → ℝ := fun η => ENNReal.expNeg (∫⁻ t, (f t : ℝ≥0∞) ∂η)
  let F : Ω → ℝ := fun ω => gT (ζ ω)
  have hmarkov : IsMarkovKernel (transformKernel ν) :=
    (isTransformKernel_transformKernel ν).1.isMarkovKernel
  have hy_meas : Measurable y := measurable_integral_expNeg_kernel hf.coe_nnreal_ennreal
  have hneg_y_meas : Measurable fun s : S => ENNReal.negLog (y s) :=
    measurable_negLog.comp hy_meas
  have hH_meas : Measurable H :=
    measurable_expNeg.comp (Measure.measurable_lintegral hneg_y_meas)
  have hgT_meas : Measurable gT :=
    measurable_expNeg.comp (Measure.measurable_lintegral hf.coe_nnreal_ennreal)
  have hF_meas : Measurable F := hgT_meas.comp hk.target.measurable
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => expNeg_nonneg _
  have hF1 : ∀ ω, F ω ≤ 1 := fun ω => expNeg_le_one _
  have hF_int : Integrable F P :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF0 ω)]
        exact hF1 ω)
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => expNeg_nonneg _
  have hG1 : ∀ ω, G ω ≤ 1 := fun ω => expNeg_le_one _
  have hG_meas : Measurable G := hH_meas.comp hk.source.measurable
  have hG_meas_comap : Measurable[MeasurableSpace.comap ξ inferInstance] G := by
    intro s hs
    exact ⟨H ⁻¹' s, hH_meas hs, rfl⟩
  have hG_int_on : ∀ s : Set Ω, MeasurableSet[MeasurableSpace.comap ξ inferInstance] s →
      P s < ∞ → IntegrableOn G s P := by
    intro s _ _
    exact (Integrable.of_bound hG_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 ω)]
        exact hG1 ω)).integrableOn
  have hsetInt : ∀ B : Set (Measure S), MeasurableSet B →
      ∫ ω in ξ ⁻¹' B, G ω ∂P = ∫ ω in ξ ⁻¹' B, F ω ∂P := by
    intro B hB
    have hLHS : ∫ ω in ξ ⁻¹' B, G ω ∂P = ∫ μ in B, H μ ∂(P.map ξ) := by
      have hmap := setIntegral_map (μ := P) (g := ξ) (f := H) (s := B) hB
        hH_meas.aestronglyMeasurable hk.source.measurable.aemeasurable
      exact hmap.symm
    have hRHS : ∫ ω in ξ ⁻¹' B, F ω ∂P =
        ∫ μ in B, ∫ η, gT η ∂(transformKernel ν μ) ∂(P.map ξ) := by
      let pair : Ω → Measure S × Measure T := fun ω => (ξ ω, ζ ω)
      let gpair : Measure S × Measure T → ℝ := fun p => gT p.2
      have hpair_meas : Measurable pair :=
        hk.source.measurable.prodMk hk.target.measurable
      have hgpair_meas : Measurable gpair := hgT_meas.comp measurable_snd
      have hmap := setIntegral_map (μ := P) (g := pair) (f := gpair)
        (s := B ×ˢ Set.univ) (hB.prod MeasurableSet.univ)
        hgpair_meas.aestronglyMeasurable hpair_meas.aemeasurable
      have hgpair_int : Integrable gpair ((P.map ξ) ⊗ₘ transformKernel ν) :=
        Integrable.of_bound (μ := (P.map ξ) ⊗ₘ transformKernel ν)
          hgpair_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
            exact expNeg_le_one _)
      have hQ_int : IntegrableOn gpair (B ×ˢ Set.univ)
          ((P.map ξ) ⊗ₘ transformKernel ν) := hgpair_int.integrableOn
      have hcomp := Measure.setIntegral_compProd (μ := P.map ξ) (κ := transformKernel ν)
        (s := B) (t := Set.univ) hB MeasurableSet.univ hQ_int
      calc
        ∫ ω in ξ ⁻¹' B, F ω ∂P
            = ∫ p in B ×ˢ Set.univ, gpair p ∂(P.map pair) := by
                rw [hmap]
                have hpre : pair ⁻¹' (B ×ˢ Set.univ) = ξ ⁻¹' B := by
                  ext ω
                  simp [pair]
                rw [hpre]
        _ = ∫ p in B ×ˢ Set.univ, gpair p
              ∂((P.map ξ) ⊗ₘ transformKernel ν) := by rw [hk.hasCondDistrib.map_eq]
        _ = ∫ μ in B, ∫ η, gT η ∂(transformKernel ν μ) ∂(P.map ξ) := by
              simpa [gpair] using hcomp
    have haeV : ∀ᵐ μ ∂(P.map ξ), μ.IsBoundedlyFinite ∧ μ.IsPointMeasure := by
      rw [ae_iff]
      have hV : MeasurableSet {μ : Measure S | μ.IsBoundedlyFinite ∧ μ.IsPointMeasure} :=
        BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.inter measurableSet_isPointMeasure
      have hcomp : {μ : Measure S | ¬ (μ.IsBoundedlyFinite ∧ μ.IsPointMeasure)} =
          {μ : Measure S | μ.IsBoundedlyFinite ∧ μ.IsPointMeasure}ᶜ := rfl
      rw [hcomp, Measure.map_apply hk.source.measurable hV.compl]
      exact ae_iff.mp (hk.source.ae_isBoundedlyFinite.and hk.source.ae_isPointMeasure)
    have hpoint : ∀ᵐ μ ∂(P.map ξ),
        ∫ η, gT η ∂(transformKernel ν μ) = H μ := by
      filter_upwards [haeV] with μ hμ
      exact transformKernel_integral_expNeg hf hμ.1 hμ.2
    have hEqInt : ∫ μ in B, (∫ η, gT η ∂(transformKernel ν μ)) ∂(P.map ξ)
        = ∫ μ in B, H μ ∂(P.map ξ) :=
      setIntegral_congr_ae hB (hpoint.mono fun μ hμ _ => hμ)
    exact hLHS.trans (hRHS.trans hEqInt).symm
  have hm : MeasurableSpace.comap ξ inferInstance ≤ m := hk.source.measurable.comap_le
  have h := ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (m := MeasurableSpace.comap ξ inferInstance)
    hm hF_int hG_int_on (fun s hs _ => by
      rw [MeasurableSpace.measurableSet_comap] at hs
      obtain ⟨B, hB, rfl⟩ := hs
      exact hsetInt B hB) (hG_meas_comap.aestronglyMeasurable)
  exact h.symm
private lemma measure_le_of_le_on_setAlgebra {S : Type*} [MeasurableSpace S]
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : Set (Set S)} (hR : IsSetAlgebra R)
    (hgen : ‹MeasurableSpace S› = MeasurableSpace.generateFrom R)
    (hle : ∀ B ∈ R, ν B ≤ μ B) : ν ≤ μ := by
  classical
  have hdense : Measure.MeasureDense (μ + ν) R :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ := μ + ν) hR hgen
  rw [Measure.le_iff]
  intro s hs
  have hlam_fin : (μ + ν) s ≠ ∞ := measure_ne_top _ _
  have hbound : ∀ ε : ℝ, 0 < ε → ν s ≤ μ s + ENNReal.ofReal (2 * ε) := by
    intro ε hε
    obtain ⟨t, htR, hsymm⟩ := hdense.approx s hs hlam_fin ε hε
    have hνt : ν t ≤ μ t := hle t htR
    have h1 : ν s ≤ ν t + (μ + ν) (s ∆ t) := by
      have hsub : s ⊆ t ∪ (s ∆ t) := by
        intro x hx
        by_cases hxt : x ∈ t
        · exact Or.inl hxt
        · exact Or.inr (Or.inl ⟨hx, hxt⟩)
      calc
        ν s ≤ ν (t ∪ (s ∆ t)) := measure_mono hsub
        _ ≤ ν t + ν (s ∆ t) := measure_union_le _ _
        _ ≤ ν t + (μ + ν) (s ∆ t) := by
          exact add_le_add_right (le_add_left (le_rfl : ν (s ∆ t) ≤ ν (s ∆ t))) (ν t)
    have h2 : μ t ≤ μ s + (μ + ν) (s ∆ t) := by
      have hsub : t ⊆ s ∪ (s ∆ t) := by
        intro x hx
        by_cases hxs : x ∈ s
        · exact Or.inl hxs
        · exact Or.inr (Or.inr ⟨hx, hxs⟩)
      calc
        μ t ≤ μ (s ∪ (s ∆ t)) := measure_mono hsub
        _ ≤ μ s + μ (s ∆ t) := measure_union_le _ _
        _ ≤ μ s + (μ + ν) (s ∆ t) := by
          exact add_le_add_right (le_self_add (a := μ (s ∆ t)) (b := ν (s ∆ t))) (μ s)
    have h3 : (μ + ν) (s ∆ t) + (μ + ν) (s ∆ t) ≤ ENNReal.ofReal (2 * ε) := by
      have hlt : (μ + ν) (s ∆ t) ≤ ENNReal.ofReal ε := le_of_lt hsymm
      calc
        (μ + ν) (s ∆ t) + (μ + ν) (s ∆ t) ≤ ENNReal.ofReal ε + ENNReal.ofReal ε :=
          add_le_add hlt hlt
        _ = ENNReal.ofReal (2 * ε) := by
          rw [← ENNReal.ofReal_add hε.le hε.le]
          ring_nf
    calc
      ν s ≤ ν t + (μ + ν) (s ∆ t) := h1
      _ ≤ μ t + (μ + ν) (s ∆ t) := add_le_add_left hνt _
      _ ≤ (μ s + (μ + ν) (s ∆ t)) + (μ + ν) (s ∆ t) := add_le_add_left h2 _
      _ = μ s + ((μ + ν) (s ∆ t) + (μ + ν) (s ∆ t)) := by rw [add_assoc]
      _ ≤ μ s + ENNReal.ofReal (2 * ε) := add_le_add_right h3 (μ s)
  have htend : Tendsto (fun n : ℕ => μ s + ENNReal.ofReal (2 / (n + 1 : ℝ))) atTop (𝓝 (μ s)) := by
    have hreal : Tendsto (fun n : ℕ => (2 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [div_eq_mul_inv] using h
    have hof : Tendsto (fun n : ℕ => ENNReal.ofReal (2 / (n + 1 : ℝ))) atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.tendsto_ofReal hreal
    simpa using (tendsto_const_nhds (x := μ s)).add hof
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n => by
    have hε : 0 < (2 : ℝ) / (2 * (n + 1 : ℝ)) := by positivity
    have h := hbound ((2 : ℝ) / (2 * (n + 1 : ℝ))) hε
    have heq : 2 * ((2 : ℝ) / (2 * (n + 1 : ℝ))) = 2 / (n + 1 : ℝ) := by
      field_simp
    rwa [heq] at h)

/-- A countably generated measurable space is generated by a countable set algebra. -/
lemma exists_countable_setAlgebra {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] :
    ∃ R : Set (Set S), R.Countable ∧ IsSetAlgebra R ∧
      ‹MeasurableSpace S› = MeasurableSpace.generateFrom R := by
  refine ⟨generateSetAlgebra (MeasurableSpace.countableGeneratingSet S), ?_,
    isSetAlgebra_generateSetAlgebra, ?_⟩
  · exact countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  · rw [generateFrom_generateSetAlgebra_eq]
    exact (MeasurableSpace.generateFrom_countableGeneratingSet).symm

/-- The set of pairs of boundedly finite measures with `ν (B ∩ seq n) ≤ μ (B ∩ seq n)`
for every `B` in a countable generating set algebra is measurable. -/
lemma measurableSet_order_ring {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {R : Set (Set S)} (hRcount : R.Countable)
    (hRgen : ‹MeasurableSpace S› = MeasurableSpace.generateFrom R) :
    MeasurableSet {p : Measure S × Measure S | p.1.IsBoundedlyFinite ∧
      ∀ B ∈ R, ∀ n : ℕ, p.2 (B ∩ LocalizedSpace.seq S n) ≤ p.1 (B ∩ LocalizedSpace.seq S n)} := by
  have hRmeas : ∀ B ∈ R, MeasurableSet B := fun B hB => hRgen ▸ MeasurableSpace.measurableSet_generateFrom hB
  refine (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.preimage measurable_fst).inter ?_
  have hEq : {p : Measure S × Measure S | ∀ B ∈ R, ∀ n : ℕ,
      p.2 (B ∩ LocalizedSpace.seq S n) ≤ p.1 (B ∩ LocalizedSpace.seq S n)} =
      ⋂ (B : R), ⋂ n : ℕ, {p : Measure S × Measure S |
        p.2 ((B : Set S) ∩ LocalizedSpace.seq S n) ≤ p.1 ((B : Set S) ∩ LocalizedSpace.seq S n)} := by
    ext p
    simp
  change MeasurableSet {p : Measure S × Measure S | ∀ B ∈ R, ∀ n : ℕ,
      p.2 (B ∩ LocalizedSpace.seq S n) ≤ p.1 (B ∩ LocalizedSpace.seq S n)}
  rw [hEq]
  have _ : Countable R := hRcount.to_subtype
  refine MeasurableSet.iInter fun B : R => MeasurableSet.iInter fun n : ℕ => ?_
  have hBm : MeasurableSet ((B : Set S) ∩ LocalizedSpace.seq S n) :=
    (hRmeas B B.2).inter (LocalizedSpace.measurableSet_seq n)
  exact measurableSet_le ((Measure.measurable_coe hBm).comp measurable_snd)
    ((Measure.measurable_coe hBm).comp measurable_fst)

/-- A boundedly finite measure `ν` is dominated by `μ` when the inequality holds on a countable
generating set algebra along the localizing sequence. -/
lemma le_of_ring_le_of_isBoundedlyFinite {S : Type*} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] {R : Set (Set S)} (hRalg : IsSetAlgebra R)
    (hRgen : ‹MeasurableSpace S› = MeasurableSpace.generateFrom R)
    {μ ν : Measure S} (hμ : μ.IsBoundedlyFinite)
    (hle : ∀ B ∈ R, ∀ n : ℕ, ν (B ∩ LocalizedSpace.seq S n) ≤ μ (B ∩ LocalizedSpace.seq S n)) :
    ν ≤ μ := by
  rw [Measure.le_iff]
  intro A hA
  have hmono : ∀ n, ν (A ∩ LocalizedSpace.seq S n) ≤ μ (A ∩ LocalizedSpace.seq S n) := by
    intro n
    have hμfin : IsFiniteMeasure (μ.restrict (LocalizedSpace.seq S n)) := by
      constructor
      rw [Measure.restrict_apply_univ]
      exact Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq n)
    have hνfin : IsFiniteMeasure (ν.restrict (LocalizedSpace.seq S n)) := by
      constructor
      rw [Measure.restrict_apply_univ]
      have hU : Set.univ ∈ R := hRalg.univ_mem
      have hleU := hle Set.univ hU n
      simp only [Set.univ_inter] at hleU
      exact lt_of_le_of_lt hleU
        (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq n))
    have hres : ν.restrict (LocalizedSpace.seq S n) ≤ μ.restrict (LocalizedSpace.seq S n) := by
      refine measure_le_of_le_on_setAlgebra hRalg hRgen ?_
      intro B hB
      have hBm : MeasurableSet B := hRgen ▸ MeasurableSpace.measurableSet_generateFrom hB
      rw [Measure.restrict_apply hBm, Measure.restrict_apply hBm]
      exact hle B hB n
    have h := (Measure.le_iff.mp hres) (A ∩ LocalizedSpace.seq S n)
      (hA.inter (LocalizedSpace.measurableSet_seq n))
    rw [Measure.restrict_apply (hA.inter (LocalizedSpace.measurableSet_seq n)),
      Measure.restrict_apply (hA.inter (LocalizedSpace.measurableSet_seq n))] at h
    simpa [Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using h
  have hAseq : (⋃ n, A ∩ LocalizedSpace.seq S n) = A := by
    rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
  have hmonoseq : Monotone fun n => A ∩ LocalizedSpace.seq S n :=
    fun m n hmn => Set.inter_subset_inter (subset_rfl) (LocalizedSpace.monotone_seq hmn)
  have hνA : ν A = ⨆ n, ν (A ∩ LocalizedSpace.seq S n) := by
    conv_lhs => rw [← hAseq]
    exact hmonoseq.measure_iUnion
  have hμA : μ A = ⨆ n, μ (A ∩ LocalizedSpace.seq S n) := by
    conv_lhs => rw [← hAseq]
    exact hmonoseq.measure_iUnion
  calc
    ν A = ⨆ n, ν (A ∩ LocalizedSpace.seq S n) := hνA
    _ ≤ ⨆ n, μ (A ∩ LocalizedSpace.seq S n) :=
      iSup_le fun n => (hmono n).trans (le_iSup (fun k => μ (A ∩ LocalizedSpace.seq S k)) n)
    _ = μ A := hμA.symm

end Kallenberg.Internal.PointProcesses
