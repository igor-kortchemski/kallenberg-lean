/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.SamplingUnitCube
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
public import Kallenberg.Internal.ErgodicTheory.WeightFunctionVariation
public import Kallenberg.Internal.ErgodicTheory.ProcessFlowMeanErgodic
public import Kallenberg.Internal.ErgodicTheory.ExtendedValueConvergenceChecks
public import Kallenberg.Invariance.Asymptotic
public import Kallenberg.Internal.Measure.AsymptoticInvariance

/-! # Auxiliary results: Averages with weight functions, convergence in L¹

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SampleAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- The `L^1` seminorm of the difference of the real parts of two almost surely finite extended
nonnegative variables is the integral of their symmetric truncated difference. -/
private lemma eLpNorm_toReal_sub_toReal_eq_lintegral_sub {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {a b : Ω → ℝ≥0∞} (ha : ∀ᵐ ω ∂P, a ω < ∞) (hb : ∀ᵐ ω ∂P, b ω < ∞)
    (ha' : AEMeasurable a P) (hb' : AEMeasurable b P) :
    eLpNorm (fun ω => (a ω).toReal - (b ω).toReal) 1 P =
      ∫⁻ ω, ((a ω - b ω) + (b ω - a ω)) ∂P := by
  have hmeas : AEStronglyMeasurable (fun ω => (a ω).toReal - (b ω).toReal) P :=
    ((ENNReal.measurable_toReal.comp_aemeasurable ha').sub
      (ENNReal.measurable_toReal.comp_aemeasurable hb')).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm hmeas]
  refine lintegral_congr_ae ?_
  filter_upwards [ha, hb] with ω haω hbω
  rw [Real.enorm_eq_ofReal_abs]
  exact (add_tsub_add_tsub_eq_ofReal_abs_toReal_sub haω.ne hbω.ne).symm

/-- [kallenberg2021], Theorem 30.11 (ii): under stationarity of `ξ` and asymptotic invariance of
the weight functions `f_n`, `ξ f_n` converges to the sample intensity in `L¹` iff the mean mass
of the unit cube is finite. -/
theorem tendstoInLpENNReal_one_lintegral_sampleIntensity_iff_lintegral_lt_top
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hξ : IsStationaryRandomMeasure ξ P) (hf : ∀ n, IsWeightFunction (f n))
    (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (f n x : ℝ≥0∞)) atTop) :
    TendstoInLpENNReal (fun n ω ↦ ∫⁻ x, f n x ∂ξ ω) atTop (sampleIntensity ξ P) 1 P ↔
      ∫⁻ ω, ξ ω (euclideanCube 1) ∂P < ∞ := by
  classical
  let C : Set (EuclideanSpace ℝ (Fin d)) := Kallenberg.euclideanCube 1
  let μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ volume.withDensity fun x ↦ (f n x : ℝ≥0∞)
  let X : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∫⁻ x, (f n x : ℝ≥0∞) ∂ξ ω
  let Z : Ω → ℝ≥0∞ := sampleIntensity ξ P
  let c : ℝ≥0∞ := ∫⁻ ω, ξ ω C ∂P
  have hCmeas : MeasurableSet C := by
    dsimp only [C]
    exact Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hCvol : volume C = 1 := by
    dsimp only [C]
    exact volume_euclideanCube_one d
  have hμprob : ∀ n, IsProbabilityMeasure (μ n) := by
    intro n
    refine ⟨? _⟩
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hf n).lintegral_eq_one
  have hμprobI : ∀ n, IsProbabilityMeasure (μ n) := hμprob
  have hX_meas (n : ℕ) : Measurable (X n) := by
    dsimp only [X]
    exact (Measure.measurable_lintegral ((hf n).measurable.coe_nnreal_ennreal)).comp hξ.measurable
  have hX_lintegral (n : ℕ) : ∫⁻ ω, X n ω ∂P = c := by
    dsimp only [X, c, C]
    calc ∫⁻ ω, ∫⁻ x, (f n x : ℝ≥0∞) ∂ξ ω ∂P
        = ∫⁻ ω in (Set.univ : Set Ω), ∫⁻ x, (f n x : ℝ≥0∞) ∂ξ ω ∂P := by
            rw [setLIntegral_univ]
      _ = (∫⁻ x, (f n x : ℝ≥0∞)) *
            ∫⁻ ω in (Set.univ : Set Ω), ξ ω (Kallenberg.euclideanCube 1) ∂P :=
            setLIntegral_lintegral_eq_lintegral_mul hξ MeasurableSet.univ
              ((hf n).measurable.coe_nnreal_ennreal)
      _ = ∫⁻ ω, ξ ω (Kallenberg.euclideanCube 1) ∂P := by
            rw [(hf n).lintegral_eq_one, one_mul, setLIntegral_univ]
  have hZ_meas : Measurable Z := by
    dsimp only [Z]
    exact (measurable_sampleIntensity ξ P).mono
      (comap_jointInvariants_translate_le hξ.measurable) le_rfl
  have hZ_lintegral : ∫⁻ ω, Z ω ∂P = c := by
    dsimp only [Z, c, C]
    have h := setLIntegral_sampleIntensity (hξ := hξ.measurable) (P := P)
      (H := (Set.univ : Set Ω)) MeasurableSet.univ
    simpa using h
  constructor
  · intro h
    change c < ∞
    have hX0_mem : MemLp (X 0) 1 P := h.memLp 0
    have hX0_lt : ∫⁻ ω, X 0 ω ∂P < ∞ := by
      have h1 : eLpNorm (X 0) 1 P < ∞ := hX0_mem.eLpNorm_lt_top
      rw [eLpNorm_one_eq_lintegral_enorm hX0_mem.aestronglyMeasurable] at h1
      simpa using h1
    rw [← hX_lintegral 0]
    exact hX0_lt
  · intro hc
    -- Finiteness and `L¹` membership of the sample intensity and of the weighted averages.
    have hZ_fin : ∀ᵐ ω ∂P, Z ω < ∞ :=
      ae_lt_top hZ_meas (by rw [hZ_lintegral]; exact hc.ne)
    have hZ_memLp : MemLp (fun ω => (Z ω).toReal) 1 P :=
      mem_L1_toReal_of_lintegral_ne_top hZ_meas.aemeasurable
        (by rw [hZ_lintegral]; exact hc.ne)
    have hX_fin (n : ℕ) : ∀ᵐ ω ∂P, X n ω < ∞ :=
      ae_lt_top (hX_meas n) (by rw [hX_lintegral n]; exact hc.ne)
    have hX_memLp (n : ℕ) : MemLp (fun ω => (X n ω).toReal) 1 P :=
      mem_L1_toReal_of_lintegral_ne_top (hX_meas n).aemeasurable
        (by rw [hX_lintegral n]; exact hc.ne)

    -- The versions of `ξ` in the space of boundedly finite measures and the associated flow.
    let ξ' : Ω → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
      fun ω => (ξ ω).boundedlyFiniteVersion
    let g : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun ν => ((ν : Measure (EuclideanSpace ℝ (Fin d))) C).toReal
    have hξ'_meas : Measurable ξ' := by
      dsimp only [ξ']
      exact measurable_boundedlyFiniteVersion_comp hξ.measurable
    have hprobξ' : IsProbabilityMeasure (P.map ξ') :=
      (Measure.isProbabilityMeasure_map_iff hξ'_meas.aemeasurable).2 inferInstance
    have hF_meas : Measurable (fun ν : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) =>
        (ν : Measure (EuclideanSpace ℝ (Fin d))) C) :=
      (Measure.measurable_coe hCmeas).comp BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
    have hF_lintegral_ne_top :
        ∫⁻ ν, (ν : Measure (EuclideanSpace ℝ (Fin d))) C ∂(P.map ξ') ≠ ∞ := by
      rw [lintegral_map hF_meas hξ'_meas]
      have h_ae : (fun ω => ((ξ' ω : Measure (EuclideanSpace ℝ (Fin d))) C)) =ᵐ[P]
          fun ω => ξ ω C := by
        filter_upwards [coe_boundedlyFiniteVersion_ae_eq hξ] with ω hω
        change ((ξ ω).boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))) C = ξ ω C
        rw [hω]
      rw [lintegral_congr_ae h_ae]
      exact hc.ne
    have hg_memLp : MemLp g 1 (P.map ξ') := by
      refine mem_L1_toReal_of_lintegral_ne_top hF_meas.aemeasurable hF_lintegral_ne_top

    -- Mean ergodic theorem for the flow of translations on the boundedly finite measures.
    have hMET := tendsto_eLpNorm_integral_flow_sub_condExp_jointInvariants
      (μ := μ) (P := P) (d := d) (ξ := ξ') (hξ := hξ'_meas)
      (T := boundedlyFiniteTranslate (d := d))
      (hT := isMeasurableFlow_boundedlyFiniteTranslate)
      (hTξ := measurePreserving_boundedlyFiniteTranslate hξ)
      (p := 1) (hp := le_rfl) (hp' := ENNReal.one_ne_top) (f := g) (hf := hg_memLp)
      (hμ := hinv)
    have hcond := condExp_toReal_boundedlyFiniteVersion_ae_eq_toReal_sampleIntensity hξ hc
    have hMET' : Tendsto (fun n ↦
        eLpNorm (fun ω ↦ (∫ s, g (boundedlyFiniteTranslate s (ξ' ω)) ∂μ n) - (Z ω).toReal) 1 P)
        atTop (𝓝 0) := by
      refine hMET.congr fun n ↦ eLpNorm_congr_ae ?_
      filter_upwards [hcond] with ω hω
      dsimp only [Z]
      rw [hω]

    -- The convolution densities `h n x = μ n {y | x - y ∈ C}`, their integrals against `ξ`,
    -- and their identification with the real Bochner integral of the flow.
    let h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n x => (μ n) {y | x - y ∈ C}
    let Y : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ x, h n x ∂ξ ω
    have hh_meas (n : ℕ) : Measurable (h n) := by
      dsimp only [h]
      exact measurable_conv_restrict_apply hCmeas (μ n)
    have hh_lintegral (n : ℕ) : ∫⁻ x, h n x ∂volume = 1 := by
      dsimp only [h]
      exact lintegral_conv_restrict_apply_eq_one hCmeas hCvol (μ n)
    have hY_meas (n : ℕ) : Measurable (Y n) := by
      dsimp only [Y]
      exact (Measure.measurable_lintegral (hh_meas n)).comp hξ.measurable
    have hY_lintegral (n : ℕ) : ∫⁻ ω, Y n ω ∂P = c := by
      dsimp only [Y, c, C]
      calc ∫⁻ ω, ∫⁻ x, (μ n) {y | x - y ∈ Kallenberg.euclideanCube 1} ∂ξ ω ∂P
          = ∫⁻ ω in (Set.univ : Set Ω),
              ∫⁻ x, (μ n) {y | x - y ∈ Kallenberg.euclideanCube 1} ∂ξ ω ∂P := by
              rw [setLIntegral_univ]
        _ = (∫⁻ x, (μ n) {y | x - y ∈ Kallenberg.euclideanCube 1}) *
              ∫⁻ ω in (Set.univ : Set Ω), ξ ω (Kallenberg.euclideanCube 1) ∂P :=
              setLIntegral_lintegral_eq_lintegral_mul hξ MeasurableSet.univ (hh_meas n)
        _ = ∫⁻ ω, ξ ω (Kallenberg.euclideanCube 1) ∂P := by
              have h1 : ∫⁻ x, (μ n) {y | x - y ∈ Kallenberg.euclideanCube 1} = 1 := by
                simpa [C, h] using hh_lintegral n
              rw [h1, one_mul, setLIntegral_univ]
    have hY_fin (n : ℕ) : ∀ᵐ ω ∂P, Y n ω < ∞ :=
      ae_lt_top (hY_meas n) (by rw [hY_lintegral n]; exact hc.ne)

    -- The volume integral `F_ω s` of the indicator of `{x | x - s ∈ C}` against `ξ' ω`.
    have hC_bounded : Bornology.IsBounded C := isBounded_euclideanCube_one d
    have htrans_bounded (s : EuclideanSpace ℝ (Fin d)) :
        Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) | x - s ∈ C} := by
      refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
        (r := (d : ℝ) + 1 + ‖s‖)).subset ?_
      intro x hx
      have hnorm : ‖x - s‖ < (d : ℝ) + 1 := norm_lt_of_mem_euclideanCube_one hx
      have htri : ‖x‖ ≤ ‖x - s‖ + ‖s‖ := by
        calc ‖x‖ = ‖(x - s) + s‖ := by abel_nf
          _ ≤ ‖x - s‖ + ‖s‖ := norm_add_le _ _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact htri.trans (by linarith)
    have hA_ae (n : ℕ) :
        (fun ω ↦ ∫ s, g (boundedlyFiniteTranslate s (ξ' ω)) ∂μ n) =ᵐ[P]
          fun ω ↦ (Y n ω).toReal := by
      have hstep (ω : Ω) :
          ∫ s, g (boundedlyFiniteTranslate s (ξ' ω)) ∂μ n =
            (∫⁻ x, h n x ∂(ξ' ω)).toReal := by
        let K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
          fun p => (C.indicator (fun _ => (1 : ℝ≥0∞))) (p.2 - p.1)
        have hK_meas : Measurable K :=
          (measurable_one.indicator hCmeas).comp (measurable_snd.sub measurable_fst)
        let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
          fun s => ∫⁻ x, (C.indicator (fun _ => (1 : ℝ≥0∞))) (x - s) ∂(ξ' ω)
        have hsig : SigmaFinite (ξ' ω : Measure (EuclideanSpace ℝ (Fin d))) :=
          Measure.sigmaFinite_of_isBoundedlyFinite (ξ' ω : Measure (EuclideanSpace ℝ (Fin d)))
        have hsf : SFinite (ξ' ω : Measure (EuclideanSpace ℝ (Fin d))) := inferInstance
        have hF_meas : Measurable F := by
          dsimp only [F]
          exact hK_meas.lintegral_prod_right'
        have hF_eq_measure (s : EuclideanSpace ℝ (Fin d)) :
            F s = (ξ' ω : Measure (EuclideanSpace ℝ (Fin d))) {x | x - s ∈ C} := by
          have hpre : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x - s ∈ C} :=
            (measurable_id.sub measurable_const) hCmeas
          rw [← lintegral_indicator_one hpre]
          refine lintegral_congr fun x => ?_
          by_cases hx : x - s ∈ C <;> simp [hx]
        have hF_fin (s : EuclideanSpace ℝ (Fin d)) : F s < ∞ := by
          rw [hF_eq_measure s]
          exact Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (htrans_bounded s)
        have h1 : ∫ s, g (boundedlyFiniteTranslate s (ξ' ω)) ∂μ n =
            ∫ s, (F s).toReal ∂μ n := by
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          dsimp only [g]
          rw [boundedlyFiniteTranslate_apply s (ξ' ω) hCmeas, ← hF_eq_measure s]
        have h2 : ∫ s, (F s).toReal ∂μ n = (∫⁻ s, F s ∂μ n).toReal :=
          integral_toReal hF_meas.aemeasurable (Eventually.of_forall hF_fin)
        have hK_ae : AEMeasurable (Function.uncurry fun s x : EuclideanSpace ℝ (Fin d) =>
            (C.indicator (fun _ => (1 : ℝ≥0∞))) (x - s))
            ((μ n).prod (ξ' ω : Measure (EuclideanSpace ℝ (Fin d)))) :=
          hK_meas.aemeasurable
        have h3 : ∫⁻ s, F s ∂μ n = ∫⁻ x, h n x ∂(ξ' ω) := by
          dsimp only [F, h]
          rw [lintegral_lintegral_swap hK_ae]
          refine lintegral_congr fun x => ?_
          have hpre : MeasurableSet {s : EuclideanSpace ℝ (Fin d) | x - s ∈ C} :=
            (measurable_const.sub measurable_id) hCmeas
          rw [← lintegral_indicator_one hpre]
          refine lintegral_congr fun s => ?_
          by_cases hs : x - s ∈ C <;> simp [hs]
        rw [h1, h2, h3]
      filter_upwards [coe_boundedlyFiniteVersion_ae_eq hξ] with ω hω
      rw [hstep ω]
      have hω' : ((ξ' ω : Measure (EuclideanSpace ℝ (Fin d)))) = ξ ω := by
        dsimp only [ξ']
        exact hω
      rw [hω']
    have hlimY : Tendsto (fun n ↦
        eLpNorm (fun ω ↦ (Y n ω).toReal - (Z ω).toReal) 1 P) atTop (𝓝 0) := by
      refine hMET'.congr fun n ↦ eLpNorm_congr_ae ?_
      filter_upwards [hA_ae n] with ω hω
      rw [hω]

    -- The convolution comparison `|ξ f_n - ξ h_n| ≤ c · etvDist (μ n) (μ n ∗ λ|_C)`.
    have hXY_bound (n : ℕ) :
        eLpNorm (fun ω ↦ (X n ω).toReal - (Y n ω).toReal) 1 P ≤
          c * etvDist (μ n) (μ n ∗ volume.restrict C) := by
      let u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => (f n x : ℝ≥0∞)
      let v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := h n
      let gfun : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => (u x - v x) + (v x - u x)
      have hu_meas : Measurable u := (hf n).measurable.coe_nnreal_ennreal
      have hv_meas : Measurable v := hh_meas n
      have hg_meas : Measurable gfun := (hu_meas.sub hv_meas).add (hv_meas.sub hu_meas)
      have hpoint_le (ω : Ω) :
          (X n ω - Y n ω) + (Y n ω - X n ω) ≤ ∫⁻ x, gfun x ∂ξ ω := by
        have h1 : X n ω - Y n ω ≤ ∫⁻ x, (u x - v x) ∂ξ ω := by
          dsimp only [X, Y, u, v]
          exact lintegral_sub_le' (h n) (fun x => (f n x : ℝ≥0∞)) (hh_meas n).aemeasurable
        have h2 : Y n ω - X n ω ≤ ∫⁻ x, (v x - u x) ∂ξ ω := by
          dsimp only [X, Y, u, v]
          exact lintegral_sub_le' (fun x => (f n x : ℝ≥0∞)) (h n)
            ((hf n).measurable.coe_nnreal_ennreal).aemeasurable
        calc (X n ω - Y n ω) + (Y n ω - X n ω)
            ≤ (∫⁻ x, (u x - v x) ∂ξ ω) + (∫⁻ x, (v x - u x) ∂ξ ω) := add_le_add h1 h2
          _ = ∫⁻ x, gfun x ∂ξ ω := by
              dsimp only [gfun]
              exact (lintegral_add_left (hu_meas.sub hv_meas) (fun x => v x - u x)).symm
      have hE_le : ∫⁻ ω, ((X n ω - Y n ω) + (Y n ω - X n ω)) ∂P ≤
          ∫⁻ ω, ∫⁻ x, gfun x ∂ξ ω ∂P :=
        lintegral_mono_ae (Eventually.of_forall hpoint_le)
      have hE_le' : ∫⁻ ω, ((X n ω - Y n ω) + (Y n ω - X n ω)) ∂P ≤
          (∫⁻ x, gfun x) * c := by
        calc ∫⁻ ω, ((X n ω - Y n ω) + (Y n ω - X n ω)) ∂P
            ≤ ∫⁻ ω, ∫⁻ x, gfun x ∂ξ ω ∂P := hE_le
          _ = ∫⁻ ω in (Set.univ : Set Ω), ∫⁻ x, gfun x ∂ξ ω ∂P := by
                rw [setLIntegral_univ]
          _ = (∫⁻ x, gfun x) * ∫⁻ ω in (Set.univ : Set Ω), ξ ω C ∂P :=
                setLIntegral_lintegral_eq_lintegral_mul hξ MeasurableSet.univ hg_meas
          _ = (∫⁻ x, gfun x) * c := by
                rw [setLIntegral_univ]
      have hv_fin_ae : ∀ᵐ x ∂volume, v x < ∞ :=
        ae_lt_top hv_meas (by rw [hh_lintegral n]; simp)
      have hg_eq_enorm : gfun =ᵐ[volume]
          fun x => ‖(u x).toReal - (v x).toReal‖ₑ := by
        filter_upwards [hv_fin_ae] with x hx
        dsimp only [gfun]
        rw [Real.enorm_eq_ofReal_abs]
        exact add_tsub_add_tsub_eq_ofReal_abs_toReal_sub ENNReal.coe_ne_top hx.ne
      have h_int_g : ∫⁻ x, gfun x = ∫⁻ x, ‖(u x).toReal - (v x).toReal‖ₑ :=
        lintegral_congr_ae hg_eq_enorm
      have hu_fin : ∫⁻ x, u x ∂volume ≠ ∞ := by
        have h1 : ∫⁻ x, u x ∂volume = 1 := by
          simpa [u] using (hf n).lintegral_eq_one
        rw [h1]; simp
      have hv_fin : ∫⁻ x, v x ∂volume ≠ ∞ := by
        have h1 : ∫⁻ x, v x ∂volume = 1 := by
          simpa [v] using hh_lintegral n
        rw [h1]; simp
      have hetv_eq : etvDist (μ n) (μ n ∗ volume.restrict C) = ∫⁻ x, gfun x := by
        have hconv : μ n ∗ volume.restrict C = volume.withDensity (h n) :=
          conv_restrict_eq_withDensity hCmeas (μ n)
        rw [hconv]
        change etvDist (volume.withDensity u) (volume.withDensity v) = ∫⁻ x, gfun x
        rw [etvDist_withDensity_eq_lintegral_enorm_sub volume hu_meas hv_meas hu_fin hv_fin,
          ← h_int_g]
      have h_lp_eq : eLpNorm (fun ω ↦ (X n ω).toReal - (Y n ω).toReal) 1 P =
          ∫⁻ ω, ((X n ω - Y n ω) + (Y n ω - X n ω)) ∂P :=
        eLpNorm_toReal_sub_toReal_eq_lintegral_sub (hX_fin n) (hY_fin n)
          (hX_meas n).aemeasurable (hY_meas n).aemeasurable
      calc eLpNorm (fun ω ↦ (X n ω).toReal - (Y n ω).toReal) 1 P
          = ∫⁻ ω, ((X n ω - Y n ω) + (Y n ω - X n ω)) ∂P := h_lp_eq
        _ ≤ (∫⁻ x, gfun x) * c := hE_le'
        _ = c * etvDist (μ n) (μ n ∗ volume.restrict C) := by
              rw [hetv_eq, mul_comm]
    have hXY_lim : Tendsto (fun n ↦
        eLpNorm (fun ω ↦ (X n ω).toReal - (Y n ω).toReal) 1 P) atTop (𝓝 0) := by
      have hνprob : IsProbabilityMeasure (volume.restrict C) :=
        isProbabilityMeasure_restrict_of_volume_eq_one hCvol
      have hetv_lim : Tendsto (fun n ↦ etvDist (μ n) (μ n ∗ volume.restrict C)) atTop (𝓝 0) :=
        Measure.IsAsymptoticallyInvariant.tendsto_etvDist_conv μ hinv (volume.restrict C)
      have hc_etv_lim : Tendsto (fun n ↦ c * etvDist (μ n) (μ n ∗ volume.restrict C))
          atTop (𝓝 0) := by
        have h := ENNReal.Tendsto.const_mul hetv_lim (Or.inr hc.ne)
        simpa using h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc_etv_lim
        (Eventually.of_forall fun n => bot_le) (Eventually.of_forall fun n => hXY_bound n)

    -- Add the two `L¹` estimates.
    have hsum_lim : Tendsto (fun n ↦
        eLpNorm (fun ω ↦ (X n ω).toReal - (Y n ω).toReal) 1 P +
          eLpNorm (fun ω ↦ (Y n ω).toReal - (Z ω).toReal) 1 P) atTop (𝓝 0) := by
      have h := hXY_lim.add hlimY
      simpa using h
    have hlimZ : Tendsto (fun n ↦
        eLpNorm (fun ω ↦ (X n ω).toReal - (Z ω).toReal) 1 P) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
        (Eventually.of_forall fun n => bot_le) (Eventually.of_forall fun n => ?_)
      calc eLpNorm (fun ω ↦ (X n ω).toReal - (Z ω).toReal) 1 P
          = eLpNorm (fun ω ↦ ((X n ω).toReal - (Y n ω).toReal) +
              ((Y n ω).toReal - (Z ω).toReal)) 1 P := by
                refine eLpNorm_congr_ae (Eventually.of_forall fun ω => ?_)
                ring
        _ ≤ eLpNorm (fun ω ↦ (X n ω).toReal - (Y n ω).toReal) 1 P +
              eLpNorm (fun ω ↦ (Y n ω).toReal - (Z ω).toReal) 1 P :=
              eLpNorm_add_le (μ := P) (p := 1)
                (f := fun ω ↦ (X n ω).toReal - (Y n ω).toReal)
                (g := fun ω ↦ (Y n ω).toReal - (Z ω).toReal) le_rfl
    exact (tendstoInLpENNReal_iff_toReal (P := P) (X := X) (Z := Z) (l := atTop) (p := 1)
      one_ne_zero).2 ⟨hX_fin, hZ_fin, hX_memLp, hZ_memLp, hlimZ⟩

/-- Consequence of [kallenberg2021], Theorem 30.11 (ii), for a finite mean: if `ξ` is stationary,
the weight functions `f_n` are asymptotically invariant, and the mean mass of the unit cube is
finite, then the integral of the symmetric distance between `ξ f_n` and the sample intensity tends
to `0`. -/
theorem tendsto_lintegral_add_tsub_add_tsub_sampleIntensity_of_lintegral_lt_top
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hξ : IsStationaryRandomMeasure ξ P) (hf : ∀ n, IsWeightFunction (f n))
    (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (f n x : ℝ≥0∞)) atTop)
    (hc : ∫⁻ ω, ξ ω (euclideanCube 1) ∂P < ∞) :
    Tendsto (fun n ↦ ∫⁻ ω, ((∫⁻ x, f n x ∂ξ ω) - sampleIntensity ξ P ω) +
      (sampleIntensity ξ P ω - ∫⁻ x, f n x ∂ξ ω) ∂P) atTop (𝓝 0) := by
  have hLp := (tendstoInLpENNReal_one_lintegral_sampleIntensity_iff_lintegral_lt_top hξ hf hinv).mpr hc
  refine hLp.tendsto.congr fun n => ?_
  have hX_aemeas : AEMeasurable (fun ω => ∫⁻ x, f n x ∂ξ ω) P :=
    ((Measure.measurable_lintegral ((hf n).measurable.coe_nnreal_ennreal)).comp
      hξ.measurable).aemeasurable
  have hZ_aemeas : AEMeasurable (sampleIntensity ξ P) P :=
    ((measurable_sampleIntensity ξ P).mono
      (comap_jointInvariants_translate_le hξ.measurable) le_rfl).aemeasurable
  have hmeas : AEStronglyMeasurable
      (fun ω : Ω => ((∫⁻ x, f n x ∂ξ ω) - sampleIntensity ξ P ω) +
        (sampleIntensity ξ P ω - ∫⁻ x, f n x ∂ξ ω)) P :=
    ((hX_aemeas.sub hZ_aemeas).add (hZ_aemeas.sub hX_aemeas)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm hmeas]
  exact lintegral_congr fun ω => enorm_eq_self _

end Kallenberg.Internal.ErgodicTheory
