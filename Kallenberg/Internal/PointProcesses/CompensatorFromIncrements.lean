/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.StrongMarkov
public import Kallenberg.JumpProcess.Poisson
public import Kallenberg.Internal.Discounted.OrthogonalTimes
public import Kallenberg.Internal.PointProcesses.GoodVersionAndMassProcess
public import Kallenberg.Internal.PointProcesses.LocalIntegrableExpLeftLim
public import Kallenberg.Internal.PointProcesses.StationaryPoissonCriteria
public import Mathlib.Probability.ConditionalExpectation

/-! # CompensatorFromIncrements

For a Poisson process, the mass process has independent increments and its compensator is
deterministic; conversely, a time random measure with a deterministic compensator is a Poisson
process. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- The increment of the mass process over `(s, t]`. -/
lemma massProcess_sub_eq {Ω : Type*} {m : MeasurableSpace Ω} {ξ : Ω → Measure ℝ≥0}
    (hξ : IsTimeRandomMeasure ξ) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    massProcess ξ t ω - massProcess ξ s ω = (ξ ω (Set.Ioc s t)).toReal := by
  have hfin_s : ξ ω (Set.Ioc (0 : ℝ≥0) s) ≠ ⊤ := (massProcess_Ioc_lt_top hξ ω s).ne
  have hfin_st : ξ ω (Set.Ioc s t) ≠ ⊤ :=
    (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded (Metric.isBounded_Ioc s t) |>.ne
  have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) s) (Set.Ioc s t) :=
    Set.disjoint_left.2 fun x hx hx' => not_lt_of_ge hx.2 hx'.1
  rw [massProcess, massProcess, ← Set.Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ s from zero_le) hst,
    measure_union hdisj measurableSet_Ioc, ENNReal.toReal_add hfin_s hfin_st]
  ring

/-- For a time random measure, the filtration it generates is the filtration induced by its mass
process. -/
private lemma ofTimeMeasure_eq_induced_massProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) :
    Filtration.ofTimeMeasure ξ hξ.measurable =
      Filtration.induced (massProcess ξ)
        (fun _ => ENNReal.measurable_toReal.comp
          ((Measure.measurable_coe measurableSet_Ioc).comp hξ.measurable)) := by
  refine Filtration.ext ?_
  funext t
  simp only [Filtration.ofTimeMeasure, Filtration.induced]
  refine iSup_congr fun s => iSup_congr fun _ => le_antisymm ?_ ?_
  · have hfun : (fun ω => ξ ω (Set.Ioc 0 s)) =
        ENNReal.ofReal ∘ massProcess ξ s := by
      funext ω
      simp only [Function.comp_apply, massProcess]
      exact (ENNReal.ofReal_toReal (massProcess_Ioc_lt_top hξ ω s).ne).symm
    rw [hfun, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ENNReal.measurable_ofReal.comap_le
  · have hfun : massProcess ξ s =
        ENNReal.toReal ∘ (fun ω => ξ ω (Set.Ioc 0 s)) := rfl
    rw [hfun, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ENNReal.measurable_toReal.comap_le

/-- The mass process of a stationary Poisson process has independent increments. -/
private lemma hasIndepIncrements_massProcess_of_isPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω}
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η) {c : ℝ≥0}
    (hpois : IsPoissonProcess η (c • lebesgueNNReal) P) :
    HasIndepIncrements (massProcess η) P := by
  intro n t ht
  have h1 := (Kallenberg.Internal.JumpProcess.iIndepFun_Ioc_of_isPoissonProcess hpois ht).comp
    (fun _ => ENNReal.toReal) (fun _ => ENNReal.measurable_toReal)
  refine h1.congr fun i => ae_of_all _ fun ω => ?_
  exact (massProcess_sub_eq hη (ht i.castSucc_le_succ) ω).symm

/-- The mass process of a boundedly finite measure is right-continuous. -/
lemma rightContinuous_Ioc_toReal_of_isBoundedlyFinite {μ : Measure ℝ≥0}
    (hμ : μ.IsBoundedlyFinite) :
    IsRightContinuous fun t : ℝ≥0 => (μ (Set.Ioc 0 t)).toReal := by
  intro t₀
  have hmono : Monotone fun t : ℝ≥0 => (μ (Set.Ioc 0 t)).toReal := by
    intro s t hst
    exact ENNReal.toReal_mono
      (hμ.measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 t)).ne
      (measure_mono (Set.Ioc_subset_Ioc_right hst))
  obtain ⟨u, hu_anti, hu_gt, hu_tend⟩ := exists_seq_strictAnti_tendsto (α := ℝ≥0) t₀
  have hanti : Antitone fun n : ℕ => Set.Ioc (0 : ℝ≥0) (u n) :=
    fun m n hmn => Set.Ioc_subset_Ioc_right (hu_anti.antitone hmn)
  have hInter : (⋂ n : ℕ, Set.Ioc (0 : ℝ≥0) (u n)) = Set.Ioc 0 t₀ := by
    ext x
    constructor
    · intro hx
      have hx0 : x ∈ Set.Ioc (0 : ℝ≥0) (u 0) := Set.mem_iInter.mp hx 0
      refine ⟨hx0.1, ?_⟩
      by_contra hxt
      have hlt : t₀ < x := lt_of_not_ge hxt
      have hev : ∀ᶠ n in atTop, u n < x :=
        hu_tend.eventually (isOpen_Iio.mem_nhds hlt)
      obtain ⟨n, hn⟩ := eventually_atTop.mp hev
      exact not_lt_of_ge (Set.mem_iInter.mp hx n).2 (hn n le_rfl)
    · intro hx
      rw [Set.mem_iInter]
      intro n
      exact ⟨hx.1, hx.2.trans (hu_gt n).le⟩
  have hfin0 : μ (Set.Ioc (0 : ℝ≥0) (u 0)) ≠ ⊤ :=
    (hμ.measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 (u 0))).ne
  have htend_enn : Tendsto (fun n : ℕ => μ (Set.Ioc (0 : ℝ≥0) (u n))) atTop
      (𝓝 (μ (Set.Ioc (0 : ℝ≥0) t₀))) := by
    have h := tendsto_measure_iInter_atTop (μ := μ)
      (s := fun n : ℕ => Set.Ioc (0 : ℝ≥0) (u n))
      (fun _ => measurableSet_Ioc.nullMeasurableSet) hanti ⟨0, hfin0⟩
    simpa [Function.comp_def, hInter] using h
  have htend_real : Tendsto (fun n : ℕ => (μ (Set.Ioc (0 : ℝ≥0) (u n))).toReal) atTop
      (𝓝 ((μ (Set.Ioc (0 : ℝ≥0) t₀)).toReal)) :=
    (ENNReal.tendsto_toReal
      (hμ.measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 t₀)).ne).comp htend_enn
  change Tendsto (fun t : ℝ≥0 => (μ (Set.Ioc 0 t)).toReal) (𝓝[>] t₀)
    (𝓝 ((μ (Set.Ioc 0 t₀)).toReal))
  rw [tendsto_order]
  constructor
  · intro y hy
    rw [eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun s hs => ?_
    have hle : (μ (Set.Ioc (0 : ℝ≥0) t₀)).toReal ≤ (μ (Set.Ioc (0 : ℝ≥0) s)).toReal := hmono hs.le
    exact lt_of_lt_of_le hy hle
  · intro y hy
    have hev : ∀ᶠ n in atTop, (μ (Set.Ioc (0 : ℝ≥0) (u n))).toReal < y :=
      htend_real.eventually (isOpen_Iio.mem_nhds hy)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hIio : Set.Iio (u N) ∈ 𝓝 (t₀ : ℝ≥0) := isOpen_Iio.mem_nhds (hu_gt N)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hIio] with s hs hst
    have hle : (μ (Set.Ioc (0 : ℝ≥0) s)).toReal ≤ (μ (Set.Ioc (0 : ℝ≥0) (u N))).toReal := hmono hs.le
    exact lt_of_le_of_lt hle (hN N le_rfl)

/-- The mass process of a stationary Poisson process is integrable at each fixed time. -/
private lemma integrable_massProcess_of_isPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω}
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η) {c : ℝ≥0}
    (hpois : IsPoissonProcess η (c • lebesgueNNReal) P) (t : ℝ≥0) :
    Integrable (massProcess η t) P := by
  let Z : Ω → ℝ≥0∞ := fun ω => η ω (Set.Ioc 0 t)
  have hZmeas : Measurable Z :=
    (Measure.measurable_coe measurableSet_Ioc).comp hη.measurable
  have hXmeas : Measurable (massProcess η t) := ENNReal.measurable_toReal.comp hZmeas
  refine ⟨hXmeas.aestronglyMeasurable, ?_⟩
  change HasFiniteIntegral (fun ω => (Z ω).toReal) P
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => ENNReal.toReal_nonneg)]
  have hofZ : (fun ω => ENNReal.ofReal (Z ω).toReal) = Z := by
    funext ω
    have hlt := (hη.isBoundedlyFinite ω).measure_lt_top_of_isBounded
      (Metric.isBounded_Ioc (0 : ℝ≥0) t)
    exact ENNReal.ofReal_toReal hlt.ne
  rw [hofZ]
  have hZlaw := Kallenberg.Internal.JumpProcess.hasLaw_Ioc_of_isPoissonProcess (c := c) hpois 0 t
  have hlin : ∫⁻ ω, Z ω ∂P = ((c * (t - 0) : ℝ≥0) : ℝ≥0∞) := by
    have hcomp := hZlaw.lintegral_comp aemeasurable_id
    simpa using hcomp.trans (lintegral_map_poissonMeasure (c * (t - 0)))
  rw [hlin]
  exact ENNReal.coe_lt_top

/-- The expectation of an increment of the mass process of a stationary Poisson process. -/
private lemma integral_massProcess_sub_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω}
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η) {c : ℝ≥0}
    (hpois : IsPoissonProcess η (c • lebesgueNNReal) P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (massProcess η t ω - massProcess η s ω) ∂P =
      (c : ℝ) * ((t : ℝ) - (s : ℝ)) := by
  let Z : Ω → ℝ≥0∞ := fun ω => η ω (Set.Ioc s t)
  let Y : Ω → ℝ := fun ω => (Z ω).toReal
  have hZmeas : Measurable Z :=
    (Measure.measurable_coe measurableSet_Ioc).comp hη.measurable
  have hYmeas : Measurable Y := ENNReal.measurable_toReal.comp hZmeas
  have hZlt : ∀ ω, Z ω < ⊤ := fun ω =>
    (hη.isBoundedlyFinite ω).measure_lt_top_of_isBounded (Metric.isBounded_Ioc s t)
  have hfun : (fun ω => massProcess η t ω - massProcess η s ω) = Y := by
    funext ω
    exact massProcess_sub_eq hη hst ω
  have hofZ : (fun ω => ENNReal.ofReal (Y ω)) = Z := by
    funext ω
    exact ENNReal.ofReal_toReal (hZlt ω).ne
  let r : ℝ≥0 := c * (t - s)
  have hZlaw := Kallenberg.Internal.JumpProcess.hasLaw_Ioc_of_isPoissonProcess (c := c) hpois s t
  have hlin : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P = (r : ℝ≥0∞) := by
    rw [hofZ]
    have hcomp := hZlaw.lintegral_comp aemeasurable_id
    simpa [r] using hcomp.trans (lintegral_map_poissonMeasure r)
  have hYint : ∫ ω, Y ω ∂P = (r : ℝ) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => ENNReal.toReal_nonneg)
      hYmeas.aestronglyMeasurable, hlin]
    simp
  rw [hfun, hYint]
  dsimp only [r]
  rw [NNReal.coe_mul, NNReal.coe_sub hst]

/-- The mass process of a stationary Poisson process has future increments independent of its
induced filtration. -/
private lemma hasIndepFutureIncrements_massProcess_of_isPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η) {c : ℝ≥0}
    (hpois : IsPoissonProcess η (c • lebesgueNNReal) P) :
    HasIndepFutureIncrements (massProcess η) (Filtration.ofTimeMeasure η hη.measurable) P := by
  have hmass : ∀ t, Measurable (massProcess η t) := fun t =>
    ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe measurableSet_Ioc).comp hη.measurable)
  have hX0 : ∀ᵐ ω ∂P, massProcess η 0 ω = 0 := ae_of_all _ fun ω => by
    simp [massProcess]
  have hFI := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_of_hasIndepIncrements
    (X := massProcess η) hmass hX0 (hasIndepIncrements_massProcess_of_isPoissonProcess hη hpois)
  rwa [← ofTimeMeasure_eq_induced_massProcess hη] at hFI

/-- The conditional expectation of an increment of the mass process of a stationary Poisson process,
given the past, is its mean. -/
private lemma condExp_massProcess_sub_of_isPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η) {c : ℝ≥0}
    (hpois : IsPoissonProcess η (c • lebesgueNNReal) P) {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω => massProcess η t ω - massProcess η s ω | (Filtration.ofTimeMeasure η hη.measurable) s]
      =ᵐ[P] fun _ => (c : ℝ) * ((t : ℝ) - (s : ℝ)) := by
  let 𝓕 := Filtration.ofTimeMeasure η hη.measurable
  let Y : Ω → ℝ := fun ω => massProcess η t ω - massProcess η s ω
  have hXm : ∀ r : ℝ≥0, Measurable (massProcess η r) := fun r =>
    ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe measurableSet_Ioc).comp hη.measurable)
  have hYm : Measurable Y := (hXm t).sub (hXm s)
  have hYind : Indep (MeasurableSpace.comap Y inferInstance) (𝓕 s) P :=
    (Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.1
      (hasIndepFutureIncrements_massProcess_of_isPoissonProcess hη hpois)).2 s t hst
  have hYsm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] Y :=
    (comap_measurable Y).stronglyMeasurable
  have hcond := condExp_indep_eq (μ := P) (m₁ := MeasurableSpace.comap Y inferInstance)
    (m₂ := 𝓕 s) (f := Y) hYm.comap_le (𝓕.le s) hYsm hYind
  refine hcond.trans ?_
  filter_upwards with ω
  exact integral_massProcess_sub_eq hη hpois hst

/-- The compensated mass process of a stationary Poisson process is a martingale for the raw
filtration it generates. -/
private lemma martingale_massProcess_sub_of_isPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η) {c : ℝ≥0}
    (hpois : IsPoissonProcess η (c • lebesgueNNReal) P) :
    Martingale (fun t ω => massProcess η t ω - (c : ℝ) * (t : ℝ))
      (Filtration.ofTimeMeasure η hη.measurable) P := by
  classical
  let 𝓕 := Filtration.ofTimeMeasure η hη.measurable
  let X : ℝ≥0 → Ω → ℝ := massProcess η
  let A : ℝ≥0 → Ω → ℝ := fun t _ => (c : ℝ) * (t : ℝ)
  have hFI := hasIndepFutureIncrements_massProcess_of_isPoissonProcess hη hpois
  have hXadapt : StronglyAdapted 𝓕 X := hFI.adapted.stronglyAdapted
  have hAadapt : StronglyAdapted 𝓕 A := fun _ => stronglyMeasurable_const
  have hsubadapt : StronglyAdapted 𝓕 (fun t ω => X t ω - A t ω) :=
    fun t => (hXadapt t).sub (hAadapt t)
  refine ⟨hsubadapt, fun s t hst => ?_⟩
  let M : ℝ≥0 → Ω → ℝ := fun t ω => X t ω - A t ω
  have hXs_int : Integrable (X s) P := integrable_massProcess_of_isPoissonProcess hη hpois s
  have hXt_int : Integrable (X t) P := integrable_massProcess_of_isPoissonProcess hη hpois t
  have hMs_int : Integrable (M s) P := hXs_int.sub (integrable_const _)
  have hMt_int : Integrable (M t) P := hXt_int.sub (integrable_const _)
  have hYint : Integrable (fun ω => X t ω - X s ω) P := hXt_int.sub hXs_int
  have hAB_int : Integrable (fun ω => A t ω - A s ω) P :=
    (integrable_const _).sub (integrable_const _)
  have hYcond := condExp_massProcess_sub_of_isPoissonProcess hη hpois hst
  have hMsg : StronglyMeasurable[𝓕 s] (M s) := hsubadapt s
  refine (ae_eq_condExp_of_forall_setIntegral_eq (E := ℝ) (μ := P) (m := 𝓕 s) (m₀ := m)
    (𝓕.le s) hMt_int (fun B _ _ => hMs_int.integrableOn) ?_
    hMsg.aestronglyMeasurable).symm
  intro B hB hBfin
  have hB_amb : MeasurableSet B := (𝓕.le s) B hB
  have hYset : ∫ x in B, (X t x - X s x) ∂P =
      P.real B * ((c : ℝ) * ((t : ℝ) - (s : ℝ))) := by
    have h1 := setIntegral_condExp (E := ℝ) (μ := P) (m := 𝓕 s) (m₀ := m)
      (𝓕.le s) hYint hB
    rw [← h1]
    have h2 : ∫ x in B, (P[fun ω => X t ω - X s ω | 𝓕 s]) x ∂P =
        ∫ x in B, ((c : ℝ) * ((t : ℝ) - (s : ℝ))) ∂P := by
      refine setIntegral_congr_ae hB_amb ?_
      filter_upwards [hYcond] with x hx _
      exact hx
    rw [h2, integral_const]
    simp [measureReal_def]
  have hAset : ∫ x in B, (A t x - A s x) ∂P =
      P.real B * ((c : ℝ) * ((t : ℝ) - (s : ℝ))) := by
    have hconst : (fun x : Ω => A t x - A s x) =
        fun _ => (c : ℝ) * ((t : ℝ) - (s : ℝ)) := by
      funext x
      dsimp only [A]
      ring
    rw [hconst, integral_const]
    simp [measureReal_def]
  have hMsB : IntegrableOn (M s) B P := hMs_int.integrableOn
  have hYB : IntegrableOn (fun x => X t x - X s x) B P := hYint.integrableOn
  have hAB : IntegrableOn (fun x => A t x - A s x) B P := hAB_int.integrableOn
  let f : Ω → ℝ := fun x => M s x + (X t x - X s x)
  let g : Ω → ℝ := fun x => A t x - A s x
  have hfB : IntegrableOn f B P := hMsB.add hYB
  have hgB : IntegrableOn g B P := hAB
  have hdecomp : (fun x => M t x) = fun x => f x - g x := by
    funext x
    simp only [f, g, M, X, A]
    ring
  have hf_int : ∫ x in B, f x ∂P =
      ∫ x in B, M s x ∂P + ∫ x in B, (X t x - X s x) ∂P :=
    integral_add hMsB hYB
  have hMt_set : ∫ x in B, M t x ∂P = ∫ x in B, M s x ∂P := by
    rw [hdecomp, integral_sub hfB hgB, hf_int, hYset, hAset]
    ring
  exact hMt_set.symm

/-- The compensated mass process of a stationary Poisson process is a martingale for the augmented
induced filtration. -/
private lemma martingale_augmentation_massProcess_sub_of_isPoissonProcess {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η) {c : ℝ≥0}
    (hpois : IsPoissonProcess η (c • lebesgueNNReal) P) :
    Martingale (Ω := NullMeasurableSpace Ω P)
      (fun t ω => massProcess η t ω - (c : ℝ) * (t : ℝ))
      ((Filtration.ofTimeMeasure η hη.measurable).augmentation P) P.completion := by
  have : IsProbabilityMeasure P.completion :=
    ⟨by change P Set.univ = 1; simp⟩
  let 𝓕 := Filtration.ofTimeMeasure η hη.measurable
  let M : ℝ≥0 → Ω → ℝ := fun t ω => massProcess η t ω - (c : ℝ) * (t : ℝ)
  have hM : Martingale M 𝓕 P := by
    simpa [M] using martingale_massProcess_sub_of_isPoissonProcess hη hpois
  have hAcont : Continuous fun t : ℝ≥0 => (c : ℝ) * (t : ℝ) :=
    continuous_const.mul NNReal.continuous_coe
  have hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => M t ω :=
    ae_of_all _ fun ω => by
      intro t
      have hmass_rc : ContinuousWithinAt (fun s : ℝ≥0 => massProcess η s ω) (Set.Ioi t) t :=
        rightContinuous_Ioc_toReal_of_isBoundedlyFinite (hη.isBoundedlyFinite ω) t
      exact hmass_rc.sub hAcont.continuousWithinAt
  have hsub1 := Kallenberg.Internal.Martingale.submartingale_augmentation hM.submartingale hMrc
  have hsub2 := Kallenberg.Internal.Martingale.submartingale_augmentation hM.neg.submartingale
    (hMrc.mono fun ω hω => hω.neg)
  exact martingale_iff.2 ⟨hsub2.neg.congr hsub1.1
    (fun t => .of_forall fun ω => neg_neg (M t ω)), hsub1⟩

/-- Strong measurability transfers across almost sure equality for a complete filtration. -/
private lemma stronglyMeasurable_of_ae_eq_of_complete {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P)
    {t : ℝ≥0} {f g : Ω → ℝ} (hf : StronglyMeasurable[𝓕 t] f) (hfg : f =ᵐ[P] g) :
    StronglyMeasurable[𝓕 t] g := by
  refine Measurable.stronglyMeasurable fun B hB => ?_
  have h1 : MeasurableSet[𝓕 t] {ω | f ω ≠ g ω} :=
    h𝓕.measurableSet_of_null t _ (ae_iff.1 hfg)
  have h2 : MeasurableSet[𝓕 t] (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) :=
    h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right (ae_iff.1 hfg))
  have h3 : g ⁻¹' B = (f ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases hω : f ω = g ω
    · simp [hω]
    · simp [hω]
  rw [h3]
  exact ((hf.measurable hB).diff h1).union h2

/-- Replacing the first argument of a compensator by an almost surely equal process preserves the
compensator property. -/
lemma isCompensator_of_ae_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P)
    {X X' Y : ℝ≥0 → Ω → ℝ} (hcomp : IsCompensator 𝓕 P X' Y)
    (hXeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = X' t ω)
    (hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => X t ω) :
    IsCompensator 𝓕 P X Y := by
  let N : ℝ≥0 → Ω → ℝ := fun t ω => X t ω - Y t ω
  let N' : ℝ≥0 → Ω → ℝ := fun t ω => X' t ω - Y t ω
  have hN' : IsLocalMartingale 𝓕 P N' := hcomp.isLocalMartingale
  have hN_strong : StronglyAdapted 𝓕 N := by
    intro t
    have hNae : N t =ᵐ[P] N' t := by
      filter_upwards [hXeq] with ω hω
      simp [N, N', hω t]
    exact stronglyMeasurable_of_ae_eq_of_complete h𝓕 (hN'.stronglyAdapted t) hNae.symm
  obtain ⟨τ, hτloc, hτmart⟩ := hN'.exists_localizing
  have hloc : ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
      ∀ n, Martingale (fun t ω => stoppedProcess N (τ n) t ω - N 0 ω) 𝓕 P := by
    refine ⟨τ, hτloc, fun n => ?_⟩
    let M : ℝ≥0 → Ω → ℝ := fun t ω => stoppedProcess N (τ n) t ω - N 0 ω
    let M' : ℝ≥0 → Ω → ℝ := fun t ω => stoppedProcess N' (τ n) t ω - N' 0 ω
    have hM' : Martingale M' 𝓕 P := hτmart n
    have hstop_ae (t : ℝ≥0) :
        stoppedProcess N (τ n) t =ᵐ[P] stoppedProcess N' (τ n) t := by
      filter_upwards [hXeq] with ω hω
      simp [stoppedProcess, N, N', hω]
    have hMae (t : ℝ≥0) : M t =ᵐ[P] M' t := by
      filter_upwards [hXeq, hstop_ae t] with ω hX hst
      have h0 : N 0 ω = N' 0 ω := by
        simp [N, N', hX 0]
      change stoppedProcess N (τ n) t ω - N 0 ω =
        stoppedProcess N' (τ n) t ω - N' 0 ω
      rw [hst, h0]
    have hMstrong : StronglyAdapted 𝓕 M := by
      intro t
      have hstopN : StronglyMeasurable[𝓕 t] (stoppedProcess N (τ n) t) := by
        have hN'0 : StronglyMeasurable[𝓕 t] (N' 0) :=
          (hN'.stronglyAdapted 0).mono (𝓕.mono zero_le)
        have hstopN' : StronglyMeasurable[𝓕 t] (stoppedProcess N' (τ n) t) := by
          have hfun : stoppedProcess N' (τ n) t = fun ω => M' t ω + N' 0 ω := by
            funext ω
            dsimp [M']
            ring
          rw [hfun]
          exact (hM'.stronglyAdapted t).add hN'0
        exact stronglyMeasurable_of_ae_eq_of_complete h𝓕 hstopN' (hstop_ae t).symm
      have hN0 : StronglyMeasurable[𝓕 t] (N 0) :=
        (hN_strong 0).mono (𝓕.mono zero_le)
      have hfun : M t = fun ω => stoppedProcess N (τ n) t ω - N 0 ω := rfl
      rw [hfun]
      exact hstopN.sub hN0
    exact hM'.congr hMstrong (fun t => (hMae t).symm)
  exact ⟨hcomp.isIncreasingProcess, hcomp.hasLocallyIntegrableLimit, hcomp.isPredictable,
    ⟨hN_strong, hloc⟩, hXrc⟩

/-- The raw process `t ↦ ξ (0, t]` is adapted to the filtration it generates. -/
private lemma ofTimeMeasure_adapted {Ω : Type*} {m : MeasurableSpace Ω}
    {ξ : Ω → Measure ℝ≥0} (hξm : Measurable ξ) :
    Adapted (Filtration.ofTimeMeasure ξ hξm) (fun t ω => ξ ω (Set.Ioc 0 t)) := by
  intro t
  have hle : MeasurableSpace.comap (fun ω => ξ ω (Set.Ioc 0 t)) inferInstance ≤
      Filtration.ofTimeMeasure ξ hξm t := by
    change MeasurableSpace.comap (fun ω => ξ ω (Set.Ioc 0 t)) inferInstance ≤
      ⨆ s ≤ t, MeasurableSpace.comap (fun ω => ξ ω (Set.Ioc 0 s)) inferInstance
    exact le_iSup₂ (f := fun s (_ : s ≤ t) =>
      MeasurableSpace.comap (fun ω => ξ ω (Set.Ioc 0 s)) inferInstance) t le_rfl
  exact Measurable.of_comap_le hle

/-- If two random measures agree almost surely, the augmentation of the filtration generated by
the first is contained in that generated by the second. -/
private lemma augmentation_ofTimeMeasure_le_of_ae_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ η : Ω → Measure ℝ≥0} (hξm : Measurable ξ) (hηm : Measurable η)
    (hηξ : ∀ᵐ ω ∂P, η ω = ξ ω) :
    (Filtration.ofTimeMeasure ξ hξm).augmentation P ≤
      (Filtration.ofTimeMeasure η hηm).augmentation P := by
  let 𝓕ξ := (Filtration.ofTimeMeasure ξ hξm).augmentation P
  let 𝓕η := (Filtration.ofTimeMeasure η hηm).augmentation P
  have hηcomplete : 𝓕η.IsCompleteFor P.completion := (augmentation_isLeast _ P).1.2.1
  have hηright : 𝓕η.IsRightContinuous := (augmentation_isLeast _ P).1.1
  have hrawη : ∀ t A, MeasurableSet[(Filtration.ofTimeMeasure η hηm) t] A → MeasurableSet[𝓕η t] A :=
    fun t A hA => (augmentation_isLeast _ P).1.2.2 t A hA
  refine (augmentation_isLeast _ P).2 𝓕η hηright hηcomplete ?_
  intro t A hA
  have hle_raw : Filtration.ofTimeMeasure ξ hξm t ≤ 𝓕η t := by
    rw [show Filtration.ofTimeMeasure ξ hξm t =
        ⨆ s ≤ t, MeasurableSpace.comap (fun ω => ξ ω (Set.Ioc 0 s))
          (inferInstance : MeasurableSpace ℝ≥0∞) from rfl]
    refine iSup₂_le fun s hs => ?_
    have hmeasξ : Measurable[𝓕η t] (fun ω => ξ ω (Set.Ioc 0 s)) := by
      intro C hC
      let Sξ : Set Ω := (fun ω => ξ ω (Set.Ioc 0 s)) ⁻¹' C
      let Sη : Set Ω := (fun ω => η ω (Set.Ioc 0 s)) ⁻¹' C
      let N : Set Ω := {ω | η ω ≠ ξ ω}
      change MeasurableSet[𝓕η t] Sξ
      have hSη_meas : MeasurableSet[𝓕η t] Sη := by
        have hraw : MeasurableSet[(Filtration.ofTimeMeasure η hηm) s] Sη :=
          (ofTimeMeasure_adapted hηm) s hC
        exact (𝓕η.mono hs) Sη (hrawη s Sη hraw)
      have hNnull : P.completion N = 0 := by
        change P N = 0
        exact ae_iff.1 hηξ
      have hNmeas : MeasurableSet[𝓕η t] N :=
        hηcomplete.measurableSet_of_null t N hNnull
      have hdiff_meas : MeasurableSet[𝓕η t] (Sη \ N) := hSη_meas.diff hNmeas
      have hint_meas : MeasurableSet[𝓕η t] (Sξ ∩ N) :=
        hηcomplete.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right hNnull)
      have hset : Sξ = (Sη \ N) ∪ (Sξ ∩ N) := by
        ext ω
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, N, Sη, Sξ]
        by_cases h : η ω = ξ ω <;> simp [h]
      rw [hset]
      exact hdiff_meas.union hint_meas
    exact hmeasξ.comap_le
  exact hle_raw A hA

/-- Two random measures that agree almost surely generate the same augmented filtration. -/
private lemma augmentation_ofTimeMeasure_eq_of_ae_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ η : Ω → Measure ℝ≥0} (hξm : Measurable ξ) (hηm : Measurable η)
    (hηξ : ∀ᵐ ω ∂P, η ω = ξ ω) :
    (Filtration.ofTimeMeasure ξ hξm).augmentation P =
      (Filtration.ofTimeMeasure η hηm).augmentation P := by
  refine le_antisymm (augmentation_ofTimeMeasure_le_of_ae_eq hξm hηm hηξ) ?_
  exact augmentation_ofTimeMeasure_le_of_ae_eq hηm hξm (hηξ.mono fun ω hω => hω.symm)

/-- A stationary Poisson process, replaced by its pointwise good version, has the linear
compensator for its augmented induced filtration. -/
private lemma isCompensator_massProcess_of_isPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η) (c : ℝ≥0)
    (hpois : IsPoissonProcess η (c • lebesgueNNReal) P) :
    IsCompensator (Ω := NullMeasurableSpace Ω P)
      ((Filtration.ofTimeMeasure η hη.measurable).augmentation P) P.completion
      (massProcess η) (fun t _ => (c : ℝ) * (t : ℝ)) := by
  have : IsProbabilityMeasure P.completion :=
    ⟨by change P Set.univ = 1; simp⟩
  let 𝓕 := (Filtration.ofTimeMeasure η hη.measurable).augmentation P
  have hmart := martingale_augmentation_massProcess_sub_of_isPoissonProcess hη hpois
  have hX_adapted : Adapted 𝓕 (massProcess η) :=
    massProcess_adapted_of_ae_eq hη.measurable (ae_of_all _ fun _ => rfl)
  have hInc : IsIncreasingProcess 𝓕 (massProcess η) := by
    refine ⟨hX_adapted, ?_, ?_, ?_⟩
    · intro ω
      simp [massProcess]
    · intro ω s t hst
      exact ENNReal.toReal_mono (massProcess_Ioc_lt_top hη ω t).ne
        (measure_mono (Set.Ioc_subset_Ioc_right hst))
    · intro ω
      exact rightContinuous_Ioc_toReal_of_isBoundedlyFinite (hη.isBoundedlyFinite ω)
  have hAinc : IsIncreasingProcess 𝓕 (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)) :=
    isIncreasingProcess_const_mul_time 𝓕 c
  have hAloc : HasLocallyIntegrableLimit 𝓕 P.completion (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)) :=
    hasLocallyIntegrableLimit_const_mul_time 𝓕 P.completion c
  have hApred : IsStronglyPredictable 𝓕 (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)) :=
    isStronglyPredictable_const_mul_time 𝓕 c
  have hMloc : IsLocalMartingale 𝓕 P.completion
      (fun t ω => massProcess η t ω - (c : ℝ) * (t : ℝ)) :=
    (Kallenberg.Internal.Compensator.isLocalMartingale_examples (Ω := NullMeasurableSpace Ω P)
      (𝓕 := 𝓕) (P := P.completion)).1 _ hmart
  have hrc : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      IsRightContinuous fun t => massProcess η t ω :=
    ae_of_all _ fun ω =>
      rightContinuous_Ioc_toReal_of_isBoundedlyFinite (hη.isBoundedlyFinite ω)
  exact ⟨hAinc, hAloc, hApred, hMloc, hrc⟩

/-- Criterion (2) implies criterion (7): the compensator of a stationary Poisson process is linear,
for its augmented induced filtration. -/
lemma isCompensator_of_isPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure ℝ≥0} (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    (h : ∃ c : ℝ≥0, IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    ∃ c : ℝ≥0, IsCompensator (Ω := NullMeasurableSpace Ω P)
      ((Filtration.ofTimeMeasure ξ hξ.measurable).augmentation P) P.completion
      (massProcess ξ) fun t _ ↦ (c : ℝ) * (t : ℝ) := by
  rcases h with ⟨c, hc⟩
  have h0 : ∀ s : ℝ≥0, P.bind ξ {s} = 0 := fun s =>
    bind_singleton_eq_zero_of_isStationaryOnHalfLine hξ.toIsRandomMeasure hst s
  let η : Ω → Measure ℝ≥0 := goodVersion ξ
  have hηmeas : Measurable η := goodVersion_measurable hξ.measurable
  have hη : IsTimeRandomMeasure η := goodVersion_isTimeRandomMeasure hξ.measurable
  have h0ae : ∀ᵐ ω ∂P, ξ ω {0} = 0 := ae_measure_singleton_zero_of_bind hξ.measurable 0 (h0 0)
  have hηξ : ∀ᵐ ω ∂P, η ω = ξ ω := goodVersion_eq_ae hξ hs h0ae
  have hdist : IdentDistrib η ξ P P :=
    IdentDistrib.of_ae_eq hηmeas.aemeasurable hηξ
  have hpois_η : IsPoissonProcess η (c • lebesgueNNReal) P :=
    Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib hηmeas hdist hc
  have hcomp_η := isCompensator_massProcess_of_isPoissonProcess hη c hpois_η
  have hfiltr : (Filtration.ofTimeMeasure η hη.measurable).augmentation P =
      (Filtration.ofTimeMeasure ξ hξ.measurable).augmentation P :=
    (augmentation_ofTimeMeasure_eq_of_ae_eq hξ.measurable hηmeas hηξ).symm
  rw [hfiltr] at hcomp_η
  have hcomplete : ((Filtration.ofTimeMeasure ξ hξ.measurable).augmentation P).IsCompleteFor
      P.completion :=
    (augmentation_isLeast _ P).1.2.1
  have hηξ_comp : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, η ω = ξ ω := hηξ
  have hXeq : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      ∀ t : ℝ≥0, massProcess ξ t ω = massProcess η t ω := by
    filter_upwards [hηξ_comp] with ω hω t
    simp [massProcess, hω]
  have hbf_ξ : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, (ξ ω).IsBoundedlyFinite :=
    hξ.ae_isBoundedlyFinite
  have hXrc : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      IsRightContinuous fun t => massProcess ξ t ω :=
    hbf_ξ.mono fun ω hω => rightContinuous_Ioc_toReal_of_isBoundedlyFinite hω
  refine ⟨c, ?_⟩
  exact isCompensator_of_ae_eq hcomplete hcomp_η hXeq hXrc

end Kallenberg.Internal.PointProcesses
