/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.VagueTestFunctionChecks
public import Kallenberg.Internal.VagueConvergence.VagueTightness
public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
public import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria

/-! # Auxiliary results: existence of the limit on a locally compact space

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.RandomMeasureConvergence`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.VagueConvergence

universe u u₂ u₄

/-- In a metric space, every bounded set is contained in the set where a vague test function is at
least `1`. -/
private lemma exists_isVagueTestFunction_one_le_of_isBounded {S : Type*} [MetricSpace S] {B : Set S}
    (hB : Bornology.IsBounded B) :
    ∃ f : S → ℝ≥0, IsVagueTestFunction f ∧ ∀ s ∈ B, (1 : ℝ≥0) ≤ f s := by
  by_cases hne : B.Nonempty
  · let f : S → ℝ≥0 := fun s ↦ Real.toNNReal (1 - Metric.infDist s B)
    have hcont : Continuous f :=
      continuous_real_toNNReal.comp (continuous_const.sub (Metric.continuous_infDist_pt B))
    have hbdd : ∃ C : ℝ≥0, ∀ s, f s ≤ C := by
      refine ⟨1, fun s ↦ ?_⟩
      exact Real.toNNReal_le_one.mpr (by linarith [Metric.infDist_nonneg (x := s) (s := B)])
    have hsupp : Bornology.IsBounded (Function.support f) := by
      obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨r, hr⟩ := hB.subset_ball x₀
      refine (Metric.isBounded_ball (x := x₀) (r := r + 1)).subset ?_
      intro s hs
      rw [Function.mem_support] at hs
      have hpos : 0 < 1 - Metric.infDist s B := by
        by_contra hle
        exact hs (Real.toNNReal_eq_zero.mpr (not_lt.mp hle))
      have hlt : Metric.infDist s B < 1 := by linarith
      obtain ⟨b, hbB, hsbd⟩ := (Metric.infDist_lt_iff ⟨x₀, hx₀⟩).mp hlt
      have hbx : dist b x₀ < r := Metric.mem_ball.mp (hr hbB)
      have hsx : dist s x₀ < r + 1 := by
        have htri : dist s x₀ ≤ dist s b + dist b x₀ := dist_triangle s b x₀
        linarith
      exact Metric.mem_ball.mpr hsx
    refine ⟨f, ⟨hcont, hbdd, hsupp⟩, fun s hs ↦ ?_⟩
    rw [show f s = 1 by simp [f, Metric.infDist_zero_of_mem hs]]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ ↦ 0, isVagueTestFunction_zero, fun s hs ↦ ?_⟩
    rw [hne] at hs
    exact (Set.notMem_empty s hs).elim

/-- If a sequence of nonnegative extended random variables converges in distribution to a finite
nonnegative random variable, then for every `ε > 0` there is `t > 0` such that the limsup of
`E (1 - e^{-t X_n})` is at most `ε`. -/
private lemma exists_pos_oneSubExpNeg_limsup_lt_of_tendstoInDistribution
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, Ω n → ℝ≥0∞} {a : Ω' → ℝ≥0}
    (hX : ∀ n, Measurable (X n)) (ha : Measurable a)
    (h : TendstoInDistribution X atTop (fun ω ↦ (a ω : ℝ≥0∞)) P P') :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧
      limsup (fun n ↦ ∫⁻ ω, ENNReal.oneSubExpNeg (ENNReal.ofReal t * X n ω) ∂P n) atTop < ENNReal.ofReal ε := by
  intro ε hε
  have h_n_tendsto : ∀ t : ℝ,
      Tendsto (fun n ↦ ∫⁻ ω, ENNReal.oneSubExpNeg (ENNReal.ofReal t * X n ω) ∂P n) atTop
        (𝓝 (ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * (a ω : ℝ≥0∞)) ∂P'))) := by
    intro t
    let cont : C(ℝ≥0∞, ℝ) :=
      ⟨fun x ↦ ENNReal.expNeg (ENNReal.ofReal t * x),
        Kallenberg.Internal.PointProcesses.continuous_expNeg.comp (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top)⟩
    have hbdd : ∀ x y : ℝ≥0∞, dist (cont x) (cont y) ≤ 1 := by
      intro x y
      change |ENNReal.expNeg (ENNReal.ofReal t * x) - ENNReal.expNeg (ENNReal.ofReal t * y)| ≤ 1
      rw [abs_le]
      constructor <;>
        linarith [Kallenberg.Internal.PointProcesses.expNeg_nonneg (ENNReal.ofReal t * x),
          Kallenberg.Internal.PointProcesses.expNeg_le_one (ENNReal.ofReal t * x),
          Kallenberg.Internal.PointProcesses.expNeg_nonneg (ENNReal.ofReal t * y),
          Kallenberg.Internal.PointProcesses.expNeg_le_one (ENNReal.ofReal t * y)]
    let F : ℝ≥0∞ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound cont 1 hbdd
    have hF_apply : ∀ x : ℝ≥0∞, F x = ENNReal.expNeg (ENNReal.ofReal t * x) := fun _ ↦ rfl
    have h_tid := (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto (𝕜 := ℝ)
      h.forall_aemeasurable h.aemeasurable_limit).mp h
    have h_int : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * X n ω) ∂P n) atTop
        (𝓝 (∫ ω, ENNReal.expNeg (ENNReal.ofReal t * (a ω : ℝ≥0∞)) ∂P')) := by
      have hF := h_tid F
      simpa only [hF_apply] using hF
    have h_int_eq : ∀ n : ℕ, ∫⁻ ω, ENNReal.oneSubExpNeg (ENNReal.ofReal t * X n ω) ∂P n =
        ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * X n ω) ∂P n) := by
      intro n
      have hmeas : Measurable (fun ω ↦ ENNReal.expNeg (ENNReal.ofReal t * X n ω)) :=
        Kallenberg.Internal.PointProcesses.continuous_expNeg.measurable.comp (measurable_const.mul (hX n))
      have hF_nonneg : ∀ᵐ ω ∂P n, 0 ≤ ENNReal.expNeg (ENNReal.ofReal t * X n ω) :=
        Filter.Eventually.of_forall fun ω ↦ Kallenberg.Internal.PointProcesses.expNeg_nonneg _
      have hF_le_one : ∀ᵐ ω ∂P n, ENNReal.expNeg (ENNReal.ofReal t * X n ω) ≤ 1 :=
        Filter.Eventually.of_forall fun ω ↦ Kallenberg.Internal.PointProcesses.expNeg_le_one _
      have hF_integrable : Integrable (fun ω ↦ ENNReal.expNeg (ENNReal.ofReal t * X n ω)) (P n) := by
        refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
        filter_upwards [hF_nonneg, hF_le_one] with ω h0 h1
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have h_sub_integrable : Integrable (fun ω ↦ 1 - ENNReal.expNeg (ENNReal.ofReal t * X n ω)) (P n) := by
        refine Integrable.of_bound (measurable_const.sub hmeas).aestronglyMeasurable 1 ?_
        filter_upwards [hF_nonneg, hF_le_one] with ω h0 h1
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have h_nonneg : ∀ᵐ ω ∂P n, (0 : ℝ) ≤ 1 - ENNReal.expNeg (ENNReal.ofReal t * X n ω) := by
        filter_upwards [hF_le_one] with ω h1
        linarith
      have h_one_int : ∫ ω, (1 : ℝ) ∂P n = 1 := by
        rw [integral_const, probReal_univ]
        simp
      have h_int_real : ∫ ω, (1 - ENNReal.expNeg (ENNReal.ofReal t * X n ω)) ∂P n =
          1 - ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * X n ω) ∂P n := by
        rw [integral_sub (integrable_const 1) hF_integrable, h_one_int]
      calc ∫⁻ ω, ENNReal.oneSubExpNeg (ENNReal.ofReal t * X n ω) ∂P n
          = ∫⁻ ω, ENNReal.ofReal (1 - ENNReal.expNeg (ENNReal.ofReal t * X n ω)) ∂P n := by
              refine lintegral_congr fun ω ↦ ?_
              exact Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal _
        _ = ENNReal.ofReal (∫ ω, (1 - ENNReal.expNeg (ENNReal.ofReal t * X n ω)) ∂P n) :=
              (MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_sub_integrable h_nonneg).symm
        _ = ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * X n ω) ∂P n) := by
              rw [h_int_real]
    have h_sub : Tendsto (fun n ↦ 1 - ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * X n ω) ∂P n) atTop
        (𝓝 (1 - ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * (a ω : ℝ≥0∞)) ∂P')) :=
      tendsto_const_nhds.sub h_int
    have h_ofReal : Tendsto (fun n ↦ ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * X n ω) ∂P n))
        atTop (𝓝 (ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * (a ω : ℝ≥0∞)) ∂P'))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp h_sub
    have h_fun_eq : (fun n ↦ ∫⁻ ω, ENNReal.oneSubExpNeg (ENNReal.ofReal t * X n ω) ∂P n) =
        fun n ↦ ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * X n ω) ∂P n) := by
      funext n
      exact h_int_eq n
    rw [h_fun_eq]
    exact h_ofReal
  have h_t_limit : Tendsto (fun t : ℝ ↦
      ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * (a ω : ℝ≥0∞)) ∂P')) (𝓝 0) (𝓝 0) := by
    have h_int_t' : Tendsto (fun t : ℝ ↦
        ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * (a ω : ℝ≥0∞)) ∂P') (𝓝 0) (𝓝 (∫ _ : Ω', (1 : ℝ) ∂P')) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := P') (l := 𝓝 0)
        (F := fun t ω ↦ ENNReal.expNeg (ENNReal.ofReal t * (a ω : ℝ≥0∞)))
        (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · refine Eventually.of_forall fun t ↦ ?_
        have hmeas : Measurable (fun ω : Ω' ↦ ENNReal.expNeg (ENNReal.ofReal t * (a ω : ℝ≥0∞))) :=
          Kallenberg.Internal.PointProcesses.continuous_expNeg.measurable.comp
            (measurable_const.mul (Measurable.coe_nnreal_ennreal ha))
        exact hmeas.aestronglyMeasurable
      · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun ω ↦ ?_
        rw [Real.norm_eq_abs, abs_le]
        constructor <;>
          linarith [Kallenberg.Internal.PointProcesses.expNeg_nonneg (ENNReal.ofReal t * (a ω : ℝ≥0∞)),
            Kallenberg.Internal.PointProcesses.expNeg_le_one (ENNReal.ofReal t * (a ω : ℝ≥0∞))]
      · refine Eventually.of_forall fun ω ↦ ?_
        let r : ℝ≥0 := a ω
        have h_eq : ∀ t : ℝ, ENNReal.ofReal t * (a ω : ℝ≥0∞) = ENNReal.ofReal (t * (r : ℝ)) := by
          intro t
          rcases le_total 0 t with ht | ht
          · rw [← ENNReal.ofReal_coe_nnreal (p := r), ← ENNReal.ofReal_mul (p := t) (q := (r : ℝ)) ht]
          · rw [ENNReal.ofReal_of_nonpos ht, zero_mul, ENNReal.ofReal_of_nonpos]
            exact mul_nonpos_of_nonpos_of_nonneg ht (NNReal.coe_nonneg r)
        have h1 : Tendsto (fun t : ℝ ↦ t * (r : ℝ)) (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_id.mul_const (r : ℝ) : Tendsto (fun t : ℝ ↦ t * (r : ℝ)) (𝓝 0) (𝓝 (0 * (r : ℝ))))
        have h2 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (t * (r : ℝ))) (𝓝 0) (𝓝 0) := by
          simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
        have h3 : Tendsto (fun t : ℝ ↦ ENNReal.expNeg (ENNReal.ofReal (t * (r : ℝ)))) (𝓝 0) (𝓝 1) := by
          have hc := (Kallenberg.Internal.PointProcesses.continuous_expNeg.tendsto 0).comp h2
          simpa [Function.comp_def, Kallenberg.Internal.PointProcesses.expNeg_zero] using hc
        have h4 : (fun t : ℝ ↦ ENNReal.expNeg (ENNReal.ofReal t * (a ω : ℝ≥0∞))) =
            fun t : ℝ ↦ ENNReal.expNeg (ENNReal.ofReal (t * (r : ℝ))) := by
          funext t
          rw [h_eq t]
        rw [h4]
        exact h3
    have h_int_t : Tendsto (fun t : ℝ ↦
        ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * (a ω : ℝ≥0∞)) ∂P') (𝓝 0) (𝓝 1) := by
      simpa [integral_const, probReal_univ] using h_int_t'
    have h_sub_t : Tendsto (fun t : ℝ ↦
        1 - ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * (a ω : ℝ≥0∞)) ∂P') (𝓝 0) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub h_int_t
    have h_comp := (ENNReal.continuous_ofReal.tendsto _).comp h_sub_t
    simpa [Function.comp_def] using h_comp
  have h_ev : ∀ᶠ t : ℝ in 𝓝 0,
      ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (ENNReal.ofReal t * (a ω : ℝ≥0∞)) ∂P') < ENNReal.ofReal ε :=
    (tendsto_order.mp h_t_limit).2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  rw [Metric.eventually_nhds_iff_ball] at h_ev
  obtain ⟨δ, hδ, hδprop⟩ := h_ev
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  rw [Filter.Tendsto.limsup_eq (h_n_tendsto (δ / 2))]
  apply hδprop (δ / 2)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  linarith

/-- Tightness of a family of random measures on a metric space when all its integrals against

vague test functions converge in distribution to finite random variables. -/
private lemma isVaguelyTight_of_tendstoInDistribution_lintegral
    {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : ∀ n, Ω n → Measure S} (hξ : ∀ n, IsRandomMeasure (ξ n) (P n))
    {Ωα : {f : S → ℝ≥0 // IsVagueTestFunction f} → Type*} {mα : ∀ f, MeasurableSpace (Ωα f)}
    {Pα : ∀ f, Measure (Ωα f)} [∀ f, IsProbabilityMeasure (Pα f)] {α : ∀ f, Ωα f → ℝ≥0}
    (hα : ∀ f, Measurable (α f))
    (h : ∀ f, TendstoInDistribution (fun n ω ↦ ∫⁻ s, f.1 s ∂ξ n ω) atTop (fun ω ↦ (α f ω : ℝ≥0∞)) P (Pα f)) :
    IsVaguelyTight ξ P := by
  rw [isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hξ]
  constructor
  · intro B hB hbB
    obtain ⟨f, hf, hfB⟩ := exists_isVagueTestFunction_one_le_of_isBounded hbB
    let X : ∀ n, Ω n → ℝ≥0∞ := fun n ω ↦ ∫⁻ s, f s ∂ξ n ω
    have hXmeas : ∀ n, Measurable (X n) := fun n ↦
      (Measure.measurable_lintegral hf.continuous.measurable.coe_nnreal_ennreal).comp (hξ n).measurable
    have hXfin : ∀ n, ∀ᵐ ω ∂P n, X n ω ≠ ∞ := by
      intro n
      filter_upwards [(hξ n).ae_isBoundedlyFinite] with ω hω
      exact ne_of_lt (lintegral_lt_top_of_isVagueTestFunction hf hω)
    have hscalar := exists_pos_oneSubExpNeg_limsup_lt_of_tendstoInDistribution hXmeas (hα ⟨f, hf⟩) (h ⟨f, hf⟩)
    have hR := exists_forall_measure_gt_le_of_limsup_oneSubExpNeg hXmeas hXfin hscalar
    have hle : ∀ (n : ℕ) (ω : Ω n), ξ n ω B ≤ X n ω := by
      intro n ω
      have hind : (fun s ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) s) ≤ fun s ↦ (f s : ℝ≥0∞) := by
        intro s
        change B.indicator (fun _ ↦ (1 : ℝ≥0∞)) s ≤ (f s : ℝ≥0∞)
        by_cases hs : s ∈ B
        · rw [Set.indicator_of_mem hs]
          exact_mod_cast hfB s hs
        · rw [Set.indicator_of_notMem hs]
          exact zero_le
      calc ξ n ω B = ∫⁻ s, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) s ∂ξ n ω := by
            rw [lintegral_indicator_const hB]
            simp
        _ ≤ ∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω := lintegral_mono hind
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    rcases eq_or_ne δ ∞ with rfl | hδtop
    · exact Filter.Eventually.of_forall fun r ↦ le_top
    · have hδreal : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
      let ε : ℝ := δ.toReal / 2
      have hε : 0 < ε := half_pos hδreal
      obtain ⟨R, hRtop, hRle⟩ := hR ε hε
      let r₀ : ℝ≥0 := R.toNNReal
      have hRcoe : (r₀ : ℝ≥0∞) = R := ENNReal.coe_toNNReal hRtop
      have hεlt : ENNReal.ofReal ε < δ := by
        rw [← ENNReal.ofReal_toReal hδtop]
        exact (ENNReal.ofReal_lt_ofReal_iff hδreal).2 (by dsimp [ε]; linarith)
      refine Filter.eventually_atTop.2 ⟨r₀, fun r hr ↦ ?_⟩
      have hsup : (⨆ n, P n {ω | (r : ℝ≥0∞) < ξ n ω B}) ≤ ENNReal.ofReal ε := by
        refine iSup_le fun n ↦ ?_
        have hsub : {ω | (r : ℝ≥0∞) < ξ n ω B} ⊆ {ω | R < X n ω} := by
          intro ω hω
          have hRr : R ≤ (r : ℝ≥0∞) := by
            rw [← hRcoe]
            exact_mod_cast hr
          exact lt_of_le_of_lt hRr (lt_of_lt_of_le hω (hle n ω))
        exact (measure_mono hsub).trans (hRle n)
      exact hsup.trans hεlt.le
  · intro B hB hbB
    have hK : IsCompact (closure B) := (hb B).mp hbB
    refine le_antisymm ?_ zero_le
    refine iInf₂_le_of_le (closure B) hK ?_
    simp [Set.sdiff_eq_empty.mpr subset_closure]

/-- Existence of the vague limit on a complete separable metric space whose bounded sets are the
relatively compact ones. -/
private theorem exists_tendstoInLawVague_of_tendstoInDistribution_lintegral_metric
    {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    {Ω : ℕ → Type u₂} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {ξ : ∀ n, Ω n → Measure S} (hξ : ∀ n, IsRandomMeasure (ξ n) (P n))
    {Ωα : {f : S → ℝ≥0 // IsVagueTestFunction f} → Type u₄}
    {mα : ∀ f, MeasurableSpace (Ωα f)}
    {Pα : ∀ f, Measure (Ωα f)} [∀ f, IsProbabilityMeasure (Pα f)]
    {α : ∀ f, Ωα f → ℝ≥0}
    (hα : ∀ f, Measurable (α f))
    (h : ∀ f, TendstoInDistribution (fun n ω ↦ ∫⁻ s, f.1 s ∂ξ n ω) atTop
      (fun ω ↦ (α f ω : ℝ≥0∞)) P (Pα f)) :
    ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ : Ω₀ → Measure S),
      IsProbabilityMeasure P₀ ∧ IsRandomMeasure ζ P₀ ∧ TendstoInLawVague ξ atTop ζ P P₀ ∧
        ∀ f, IdentDistrib (fun ω ↦ ∫⁻ s, f.1 s ∂ζ ω) (fun ω ↦ (α f ω : ℝ≥0∞)) P₀ (Pα f) := by
  have htight : IsVaguelyTight ξ P :=
    isVaguelyTight_of_tendstoInDistribution_lintegral hb hξ hα h
  let M := BoundedlyFiniteMeasure S
  have hMet : TopologicalSpace.MetrizableSpace M := metrizableSpace_boundedlyFiniteMeasure
  have hSec : SecondCountableTopology M := secondCountableTopology_boundedlyFiniteMeasure
  have hBor : BorelSpace M := borelSpace_boundedlyFiniteMeasure
  have hT2 : T2Space M := t2Space_boundedlyFiniteMeasure
  have hPseudoMet : TopologicalSpace.PseudoMetrizableSpace M := inferInstance
  have hSep : TopologicalSpace.SeparableSpace M := inferInstance
  have hOpen : OpensMeasurableSpace M := inferInstance
  let Xver : ∀ n, Ω n → M := fun n ω ↦ (ξ n ω).boundedlyFiniteVersion
  have hver_meas : ∀ n, AEMeasurable (Xver n) (P n) := fun n ↦
    (measurable_boundedlyFiniteVersion.comp (hξ n).measurable).aemeasurable
  obtain ⟨Q, φ, hφ, hconvQ⟩ :=
    exists_tendsto_subseq_law_of_isTightMeasureSet (E := M) (X := Xver) htight
  let P₀ : Measure M := (Q : Measure M)
  have hP₀prob : IsProbabilityMeasure P₀ := Q.2
  let ζ : M → Measure S := fun μ ↦ (μ : Measure S)
  have hζ : IsRandomMeasure ζ P₀ := by
    refine ⟨?_, ?_⟩
    · exact BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
    · exact Filter.Eventually.of_forall fun μ ↦ μ.2
  have hζver : ∀ μ : M, (ζ μ).boundedlyFiniteVersion = μ := by
    intro μ
    exact Subtype.ext (coe_boundedlyFiniteVersion_of_isBoundedlyFinite μ.2)
  have hIdent : ∀ f : {f : S → ℝ≥0 // IsVagueTestFunction f},
      IdentDistrib (fun ω : M ↦ ∫⁻ s, f.1 s ∂ζ ω) (fun ω : Ωα f ↦ (α f ω : ℝ≥0∞)) P₀ (Pα f) := by
    intro f
    let g : M → ℝ≥0∞ := fun μ ↦ ∫⁻ s, f.1 s ∂(μ : Measure S)
    have hg_cont : Continuous g := continuous_lintegral_of_isVagueTestFunction f.2
    have h_law_id : TendstoInLaw (fun k ω ↦ Xver (φ k) ω) atTop (fun μ : M ↦ μ)
        (fun k ↦ P (φ k)) P₀ := by
      intro F
      have hF := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto (Ω := M) ℝ).mp hconvQ F
      have h_int_eq : ∀ k, ∫ μ, F μ ∂((P (φ k)).map (Xver (φ k))) =
          ∫ ω, F (Xver (φ k) ω) ∂P (φ k) := by
        intro k
        exact integral_map (hver_meas (φ k)) F.continuous.measurable.aestronglyMeasurable
      have hPlain : Tendsto (fun k ↦ ∫ μ, F μ ∂((P (φ k)).map (Xver (φ k)))) atTop
          (𝓝 (∫ μ, F μ ∂P₀)) := by
        simpa only [P₀, ProbabilityMeasure.coe_mk] using hF
      have hFunEq : (fun k ↦ ∫ μ, F μ ∂((P (φ k)).map (Xver (φ k)))) =
          fun k ↦ ∫ ω, F (Xver (φ k) ω) ∂P (φ k) := by
        funext k
        exact h_int_eq k
      rw [hFunEq] at hPlain
      simpa using hPlain
    have h_law_g : TendstoInLaw (fun k ω ↦ g (Xver (φ k) ω)) atTop (fun μ : M ↦ g μ)
        (fun k ↦ P (φ k)) P₀ := by
      simpa only [g, Function.comp_def, id_eq] using tendstoInLaw_comp hg_cont h_law_id
    have h_ae : ∀ k, (fun ω ↦ g (Xver (φ k) ω)) =ᵐ[P (φ k)]
        (fun ω ↦ ∫⁻ s, f.1 s ∂ξ (φ k) ω) := by
      intro k
      filter_upwards [ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure (hξ (φ k))] with ω hω
      simp only [g, Xver]
      rw [hω]
    have h_seq_law : TendstoInLaw (fun k ω ↦ ∫⁻ s, f.1 s ∂ξ (φ k) ω) atTop (fun μ : M ↦ g μ)
        (fun k ↦ P (φ k)) P₀ := by
      refine (tendstoInLaw_congr_ae (P := fun k ↦ P (φ k)) (P' := P₀) (l := atTop)
        (X := fun k ω ↦ g (Xver (φ k) ω))
        (Y := fun k ω ↦ ∫⁻ s, f.1 s ∂ξ (φ k) ω)
        (Z := fun μ : M ↦ g μ) (W := fun μ : M ↦ g μ) h_ae
        (Filter.Eventually.of_forall fun _ ↦ rfl)).mp h_law_g
    have h_sub_law : TendstoInLaw (fun k ω ↦ ∫⁻ s, f.1 s ∂ξ (φ k) ω) atTop
        (fun ω : Ωα f ↦ (α f ω : ℝ≥0∞)) (fun k ↦ P (φ k)) (Pα f) := by
      have hf_dist := h f
      have hf_law : TendstoInLaw (fun n ω ↦ ∫⁻ s, f.1 s ∂ξ n ω) atTop
          (fun ω : Ωα f ↦ (α f ω : ℝ≥0∞)) P (Pα f) :=
        (tendstoInLaw_iff_tendstoInDistribution hf_dist.forall_aemeasurable hf_dist.aemeasurable_limit).mpr hf_dist
      intro F
      exact (hf_law F).comp hφ.tendsto_atTop
    have hZ_meas : AEMeasurable (fun μ : M ↦ ∫⁻ s, f.1 s ∂(μ : Measure S)) P₀ :=
      hg_cont.measurable.aemeasurable
    have hW_meas : AEMeasurable (fun ω : Ωα f ↦ (α f ω : ℝ≥0∞)) (Pα f) :=
      (Measurable.coe_nnreal_ennreal (hα f)).aemeasurable
    have hmap_eq := tendstoInLaw_unique (E := ℝ≥0∞) hZ_meas hW_meas h_seq_law h_sub_law
    exact ⟨hZ_meas, hW_meas, hmap_eq⟩
  have hVague : TendstoInLawVague ξ atTop ζ P P₀ := by
    refine tendstoInLawVague_of_laplace_of_tight (c := 1) hξ hζ (by norm_num) htight ?_
    intro f hf hf1
    let cont : C(ℝ≥0∞, ℝ) := ⟨ENNReal.expNeg, Kallenberg.Internal.PointProcesses.continuous_expNeg⟩
    have hbdd : ∀ x y : ℝ≥0∞, dist (cont x) (cont y) ≤ 1 := by
      intro x y
      change |ENNReal.expNeg x - ENNReal.expNeg y| ≤ 1
      rw [abs_le]
      constructor <;>
        linarith [Kallenberg.Internal.PointProcesses.expNeg_nonneg x, Kallenberg.Internal.PointProcesses.expNeg_le_one x,
          Kallenberg.Internal.PointProcesses.expNeg_nonneg y, Kallenberg.Internal.PointProcesses.expNeg_le_one y]
    let G : ℝ≥0∞ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound cont 1 hbdd
    have hG_apply : ∀ x : ℝ≥0∞, G x = ENNReal.expNeg x := fun _ ↦ rfl
    have hf_dist := h ⟨f, hf⟩
    have h_int : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω) ∂P n) atTop
        (𝓝 (∫ ω, ENNReal.expNeg (α ⟨f, hf⟩ ω : ℝ≥0∞) ∂Pα ⟨f, hf⟩)) := by
      have hF := ((MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto (𝕜 := ℝ)
        hf_dist.forall_aemeasurable hf_dist.aemeasurable_limit).mp hf_dist) G
      simpa only [hG_apply] using hF
    have h_ident_eq : ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P₀ =
        ∫ ω, ENNReal.expNeg (α ⟨f, hf⟩ ω : ℝ≥0∞) ∂Pα ⟨f, hf⟩ := by
      have hcomp := (hIdent ⟨f, hf⟩).comp Kallenberg.Internal.PointProcesses.continuous_expNeg.measurable
      exact hcomp.integral_eq
    simpa only [h_ident_eq] using h_int
  exact ⟨M, inferInstance, P₀, ζ, hP₀prob, hζ, hVague, hIdent⟩

/-- [kallenberg2021], Corollary 23.19: on a locally compact, second countable Hausdorff space, let
`ξ_n f → α_f` in distribution for every continuous `f ≥ 0` with compact support, where the `α_f` are
finite random variables, each on its own probability space. Then there is a random measure `ζ` with
`ξ_n → ζ` in distribution for the vague topology, and `ζ f` has the law of `α_f` for every such `f`.
The bounded sets are the relatively compact ones, so that the functions of `Ĉ_S` are those with
compact support. -/
theorem exists_tendstoInLawVague_of_tendstoInDistribution_lintegral
    {Ω : ℕ → Type u₂} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [Bornology S]
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    {ξ : ∀ n, Ω n → Measure S} (hξ : ∀ n, IsRandomMeasure (ξ n) (P n))
    {Ωα : {f : S → ℝ≥0 // IsVagueTestFunction f} → Type u₄}
    {mα : ∀ f, MeasurableSpace (Ωα f)}
    {Pα : ∀ f, Measure (Ωα f)} [∀ f, IsProbabilityMeasure (Pα f)]
    {α : ∀ f, Ωα f → ℝ≥0}
    (hα : ∀ f, Measurable (α f))
    (h : ∀ f, TendstoInDistribution (fun n ω ↦ ∫⁻ s, f.1 s ∂ξ n ω) atTop
      (fun ω ↦ (α f ω : ℝ≥0∞)) P (Pα f)) :
    ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ : Ω₀ → Measure S),
      IsProbabilityMeasure P₀ ∧ IsRandomMeasure ζ P₀ ∧ TendstoInLawVague ξ atTop ζ P P₀ ∧
        ∀ f, IdentDistrib (fun ω ↦ ∫⁻ s, f.1 s ∂ζ ω) (fun ω ↦ (α f ω : ℝ≥0∞)) P₀ (Pα f) := by
  have hSecOld : SecondCountableTopology S := inferInstance
  have hBorOld : BorelSpace S := inferInstance
  obtain ⟨mS, htop, hborn, hcomp⟩ := exists_metricSpace_of_locallyCompact S hb
  cases htop
  cases hborn
  let instMetric : MetricSpace S := mS
  exact exists_tendstoInLawVague_of_tendstoInDistribution_lintegral_metric hb hξ hα h

end Kallenberg.Internal.VagueConvergence
