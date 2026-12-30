/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Poisson
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # GoodVersionAndMassProcess

A good version of a time random measure, and the mass process of a good time random measure together
with the regularity of its left limits. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- The zero measure on `ℝ≥0` is simple. -/
private lemma isSimplePointMeasure_zero : (0 : Measure ℝ≥0).IsSimplePointMeasure := by
  constructor
  · intro B _ _
    exact ⟨0, by simp⟩
  · intro s
    exact Or.inl (by simp)

/-- The zero measure on `ℝ≥0` is finite on bounded sets. -/
private lemma isBoundedlyFinite_zero : (0 : Measure ℝ≥0).IsBoundedlyFinite :=
  ⟨fun B _ => by simp⟩

/-- The measurable set of simple point measures on `ℝ≥0` with no mass at `0`, finite on bounded
sets. -/
def IsBoundedlyFiniteSimplePointMeasureWithoutAtomAtZero (μ : Measure ℝ≥0) : Prop :=
  μ.IsBoundedlyFinite ∧ μ.IsSimplePointMeasure ∧ μ {0} = 0

private lemma measurableSet_goodMeasure :
    MeasurableSet {μ : Measure ℝ≥0 | IsBoundedlyFiniteSimplePointMeasureWithoutAtomAtZero μ} := by
  have hbf : MeasurableSet {μ : Measure ℝ≥0 | μ.IsBoundedlyFinite} :=
    MeasureTheory.BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
  have hsimple_sub :
      MeasurableSet {μ : MeasureTheory.BoundedlyFiniteMeasure ℝ≥0 |
        (μ : Measure ℝ≥0).IsSimplePointMeasure} :=
    Kallenberg.measurableSet_diffuse_point_simplePoint.2.2
  have hsimple_img : MeasurableSet
      (((↑) : MeasureTheory.BoundedlyFiniteMeasure ℝ≥0 → Measure ℝ≥0) ''
        {μ : MeasureTheory.BoundedlyFiniteMeasure ℝ≥0 |
          (μ : Measure ℝ≥0).IsSimplePointMeasure}) :=
    MeasureTheory.BoundedlyFiniteMeasure.measurableEmbedding_val.measurableSet_image.mpr hsimple_sub
  have hsimple : MeasurableSet {μ : Measure ℝ≥0 | μ.IsBoundedlyFinite ∧ μ.IsSimplePointMeasure} := by
    convert hsimple_img using 1
    ext μ
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨μ, h1⟩, h2, rfl⟩
    · rintro ⟨ν, hν, rfl⟩
      exact ⟨ν.2, hν⟩
  have hzero : MeasurableSet {μ : Measure ℝ≥0 | μ {0} = 0} := by
    have h := (Measure.measurable_coe (measurableSet_singleton (0 : ℝ≥0)))
      (measurableSet_singleton (0 : ℝ≥0∞))
    convert h using 1
    ext μ
    simp
  have h := hsimple.inter hzero
  convert h using 1
  ext μ
  simp [IsBoundedlyFiniteSimplePointMeasureWithoutAtomAtZero, and_assoc]

open Classical in
/-- A version of a random measure that is a simple point measure without mass at `0` everywhere. -/
noncomputable def goodVersion {Ω : Type*} (ξ : Ω → Measure ℝ≥0) (ω : Ω) : Measure ℝ≥0 :=
  if IsBoundedlyFiniteSimplePointMeasureWithoutAtomAtZero (ξ ω) then ξ ω else 0

/-- The good version of a measurable random measure is measurable. -/
lemma goodVersion_measurable {Ω : Type*} {m : MeasurableSpace Ω} {ξ : Ω → Measure ℝ≥0}
    (hξ : Measurable ξ) : Measurable (goodVersion ξ) := by
  classical
  refine Measurable.ite ?_ hξ measurable_const
  exact measurableSet_goodMeasure.preimage hξ

/-- The good version of a random measure is a simple point measure. -/
lemma goodVersion_isSimplePointMeasure {Ω : Type*} (ξ : Ω → Measure ℝ≥0) (ω : Ω) :
    (goodVersion ξ ω).IsSimplePointMeasure := by
  classical
  unfold goodVersion
  split_ifs with h
  · exact h.2.1
  · exact isSimplePointMeasure_zero

private lemma goodVersion_isBoundedlyFinite {Ω : Type*} (ξ : Ω → Measure ℝ≥0) (ω : Ω) :
    (goodVersion ξ ω).IsBoundedlyFinite := by
  classical
  unfold goodVersion
  split_ifs with h
  · exact h.1
  · exact isBoundedlyFinite_zero

/-- The good version of a random measure has no mass at `0`. -/
lemma goodVersion_zero_at_zero {Ω : Type*} (ξ : Ω → Measure ℝ≥0) (ω : Ω) :
    goodVersion ξ ω {0} = 0 := by
  classical
  unfold goodVersion
  split_ifs with h
  · exact h.2.2
  · simp

/-- The good version of an adapted time random measure is a time random measure. -/
lemma goodVersion_isTimeRandomMeasure {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Measure ℝ≥0} (hξ : Measurable ξ) :
    IsTimeRandomMeasure (goodVersion ξ) where
  measurable := goodVersion_measurable hξ
  measure_zero := goodVersion_zero_at_zero ξ
  isBoundedlyFinite := goodVersion_isBoundedlyFinite ξ

/-- If the expected mass at `s` is zero, the random measure has no mass at `s` almost surely. -/
lemma ae_measure_singleton_zero_of_bind {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → Measure ℝ≥0} (hξ : Measurable ξ) (s : ℝ≥0)
    (h : P.bind ξ {s} = 0) :
    ∀ᵐ ω ∂P, ξ ω {s} = 0 := by
  rw [Measure.bind_apply (measurableSet_singleton s) hξ.aemeasurable] at h
  exact (lintegral_eq_zero_iff ((Measure.measurable_coe (measurableSet_singleton s)).comp hξ)).1 h

/-- The good version agrees almost surely with the original time random measure. -/
lemma goodVersion_eq_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : Ω → Measure ℝ≥0} (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (h0 : ∀ᵐ ω ∂P, ξ ω {0} = 0) :
    ∀ᵐ ω ∂P, goodVersion ξ ω = ξ ω := by
  filter_upwards [hξ.ae_isBoundedlyFinite, hs, h0] with ω hbf hsimp h0ω
  classical
  simp [goodVersion, IsBoundedlyFiniteSimplePointMeasureWithoutAtomAtZero, hbf, hsimp, h0ω]

/-! ### The mass process of a good time random measure -/

/-- A monotone right-continuous real path is càdlàg. -/
lemma isCadlag_of_monotone_isRightContinuous {x : ℝ≥0 → ℝ}
    (hmono : Monotone x) (hrc : IsRightContinuous x) : IsCadlag x :=
  ⟨hrc, fun t => ⟨sSup (x '' Set.Iio t), hmono.tendsto_nhdsLT t⟩⟩

/-- The mass process of a time random measure has finite mass on bounded intervals. -/
lemma massProcess_Ioc_lt_top {Ω : Type*} {m : MeasurableSpace Ω}
    {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (ω : Ω) (t : ℝ≥0) :
    ξ ω (Set.Ioc 0 t) < ⊤ :=
  (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 t)

private lemma massProcess_Ioo_ne_top {Ω : Type*} {m : MeasurableSpace Ω}
    {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) (ω : Ω) (t : ℝ≥0) :
    ξ ω (Set.Ioo 0 t) ≠ ⊤ := by
  have hsub : Set.Ioo (0 : ℝ≥0) t ⊆ Set.Ioc 0 t := fun _ hx => ⟨hx.1, hx.2.le⟩
  exact ne_top_of_le_ne_top (massProcess_Ioc_lt_top hξ ω t).ne (measure_mono hsub)

/-- The left limit of the path of `massProcess ξ` at a positive time is the mass of `(0, t)`. -/
lemma leftLim_massProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    Function.leftLim (fun s ↦ massProcess ξ s ω) t = (ξ ω (Set.Ioo 0 t)).toReal := by
  obtain ⟨u, hu_strict, hu_mem, hu_tend⟩ :=
    exists_seq_strictMono_tendsto' (y := (0 : ℝ≥0)) (x := t) ht
  have hmono_u : Monotone (fun n => Set.Ioc (0 : ℝ≥0) (u n)) :=
    fun m n hmn => Set.Ioc_subset_Ioc_right (hu_strict.monotone hmn)
  have hUnion : (⋃ n, Set.Ioc (0 : ℝ≥0) (u n)) = Set.Ioo 0 t := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨n, hx0, hxu⟩
      exact ⟨hx0, hxu.trans_lt (hu_mem n).2⟩
    · rintro ⟨hx0, hxt⟩
      have hev : ∀ᶠ n in atTop, x < u n := by
        have hmem : Set.Ioi x ∈ 𝓝 t := isOpen_Ioi.mem_nhds hxt
        exact hu_tend.eventually hmem
      obtain ⟨n, hn⟩ := eventually_atTop.mp hev
      exact ⟨n, hx0, (hn n le_rfl).le⟩
  have htend_enn : Tendsto (fun n => ξ ω (Set.Ioc (0 : ℝ≥0) (u n))) atTop
      (𝓝 (ξ ω (Set.Ioo 0 t))) := by
    have h := tendsto_measure_iUnion_atTop (μ := ξ ω)
      (s := fun n => Set.Ioc (0 : ℝ≥0) (u n)) hmono_u
    simpa [Function.comp_def, hUnion] using h
  have htend_real : Tendsto (fun n => (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal) atTop
      (𝓝 ((ξ ω (Set.Ioo 0 t)).toReal)) :=
    (ENNReal.tendsto_toReal (massProcess_Ioo_ne_top hξ ω t)).comp htend_enn
  have htend : Tendsto (fun s : ℝ≥0 ↦ massProcess ξ s ω) (𝓝[<] t)
      (𝓝 ((ξ ω (Set.Ioo 0 t)).toReal)) := by
    rw [tendsto_order]
    constructor
    · intro y hy
      have hev : ∀ᶠ n in atTop, y < (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal :=
        htend_real.eventually (isOpen_Ioi.mem_nhds hy)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      have hmem : Set.Ioo (u N) t ∈ 𝓝[<] t := Ioo_mem_nhdsLT (hu_mem N).2
      filter_upwards [hmem] with s hs
      have hle : (ξ ω (Set.Ioc (0 : ℝ≥0) (u N))).toReal ≤ massProcess ξ s ω :=
        ENNReal.toReal_mono (massProcess_Ioc_lt_top hξ ω s).ne
          (measure_mono (Set.Ioc_subset_Ioc_right hs.1.le))
      exact lt_of_lt_of_le (hN N le_rfl) hle
    · intro y hy
      have hev : ∀ᶠ n in atTop, (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal < y :=
        htend_real.eventually (isOpen_Iio.mem_nhds hy)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      rw [eventually_nhdsWithin_iff]
      refine Eventually.of_forall fun s hs => ?_
      have hst : s < t := Set.mem_Iio.mp hs
      have hevu : ∀ᶠ n in atTop, s < u n :=
        hu_tend.eventually (isOpen_Ioi.mem_nhds hst)
      obtain ⟨M, hM⟩ := eventually_atTop.mp hevu
      let n := max N M
      have hsn : s < u n := hM n (le_max_right N M)
      have hNn : N ≤ n := le_max_left N M
      have hle : massProcess ξ s ω ≤ (ξ ω (Set.Ioc (0 : ℝ≥0) (u n))).toReal :=
        ENNReal.toReal_mono (massProcess_Ioc_lt_top hξ ω (u n)).ne
          (measure_mono (Set.Ioc_subset_Ioc_right hsn.le))
      exact lt_of_le_of_lt hle (hN n hNn)
  exact leftLim_eq_of_tendsto (h := nhdsLT_neBot_of_exists_lt (a := t) ⟨0, ht⟩) htend

/-- The mass process of a time random measure without mass at `0` is adapted to the augmentation
of the filtration it generates. -/
lemma massProcess_adapted_of_ae_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ η : Ω → Measure ℝ≥0}
    (hξm : Measurable ξ)
    (hηξ : ∀ᵐ ω ∂P, η ω = ξ ω) :
    Adapted ((Filtration.ofTimeMeasure ξ hξm).augmentation P) (massProcess η) := by
  let 𝓕₀ := Filtration.ofTimeMeasure ξ hξm
  let 𝓕 := 𝓕₀.augmentation P
  have hcomp : 𝓕.IsCompleteFor P.completion := (augmentation_isLeast 𝓕₀ P).1.2.1
  have hraw : Adapted 𝓕₀ (fun t ω ↦ ξ ω (Set.Ioc 0 t)) := by
    intro t
    have hle : MeasurableSpace.comap (fun ω ↦ ξ ω (Set.Ioc 0 t)) inferInstance ≤ 𝓕₀ t := by
      change MeasurableSpace.comap (fun ω ↦ ξ ω (Set.Ioc 0 t)) inferInstance ≤
        ⨆ s ≤ t, MeasurableSpace.comap (fun ω ↦ ξ ω (Set.Ioc 0 s)) inferInstance
      exact le_iSup₂ (f := fun s (_ : s ≤ t) =>
        MeasurableSpace.comap (fun ω ↦ ξ ω (Set.Ioc 0 s)) inferInstance) t le_rfl
    exact Measurable.of_comap_le hle
  have haug (t : ℝ≥0) : 𝓕₀ t ≤ 𝓕 t := (augmentation_isLeast 𝓕₀ P).1.2.2 t
  have hraw_real : ∀ t, StronglyMeasurable[𝓕 t] (massProcess ξ t) := by
    intro t
    have hmeas0 : Measurable[𝓕₀ t] (fun ω => (ξ ω (Set.Ioc 0 t)).toReal) :=
      ENNReal.measurable_toReal.comp (hraw t)
    have hmeas_t : Measurable[𝓕 t] (fun ω => (ξ ω (Set.Ioc 0 t)).toReal) :=
      hmeas0.mono (haug t) le_rfl
    exact hmeas_t.stronglyMeasurable
  intro t
  have hae : massProcess ξ t =ᵐ[P.completion] massProcess η t := by
    filter_upwards [hηξ] with ω hω
    change (ξ ω (Set.Ioc 0 t)).toReal = (η ω (Set.Ioc 0 t)).toReal
    rw [hω]
  exact (Kallenberg.Internal.StochasticCalculus.stronglyMeasurable_of_ae_eq hcomp (hraw_real t) hae).measurable

/-! ### Increasing processes and their local integrability -/

end Kallenberg.Internal.PointProcesses
