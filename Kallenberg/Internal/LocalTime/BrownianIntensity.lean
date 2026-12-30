/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.LocalTime.LevelRegularity
public import Kallenberg.LocalTime.OccupationDensity
public import Kallenberg.LocalTime.TanakaFormula
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Internal.LocalTime.ContinuousOccupationDensity
public import Kallenberg.Internal.LocalTime.BrownianVisits
public import Kallenberg.Internal.LocalTime.BrownianSupport
public import Kallenberg.Internal.LocalTime.ClockComparison
public import Kallenberg.Internal.LocalTime.ClockSupport
public import Kallenberg.Internal.LocalTime.ClockUniqueness
public import Kallenberg.Internal.LocalTime.MarkMeasure
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.PointProcesses.PoissonIntegralChecks
public import Kallenberg.PointProcesses.DoublePoissonIntegrals
public import Kallenberg.Internal.PointProcesses.ExpNeg

/-! # Auxiliary results: Recover normalized intensity on path space

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.BrownianMarks`.

The local time at `0` of a Brownian motion is a functional of its path, the canonical occupation
density `occDensity 0`. So the event that an excursion in a Borel set `A` starts at a level below
`b` is an event of the path space, up to a null set (`BrownianIntensity.markEvent`). Its probability
depends only on the law of Brownian motion, and it is `1 - exp (- b ν A)` for every normalized
excursion law `ν`. This determines `ν`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-! ### The continuous version of a path -/

section ContinuousVersion

open scoped Classical in
/-- The continuous version of a random path: the path itself if it is continuous and starts at `0`,
and the path `0` otherwise. -/
noncomputable def BrownianIntensity.continuousVersion {Ω : Type*} (X : Ω → CadlagPath ℝ) (ω : Ω) : ContinuousPath ℝ :=
  if h : Continuous (X ω).1 ∧ (X ω).1 0 = 0 then ⟨(X ω).1, h.1⟩ else ⟨fun _ ↦ 0, continuous_const⟩

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → CadlagPath ℝ}

/-- The continuous version of a measurable random path is measurable. -/
theorem BrownianIntensity.measurable_continuousVersion (hX : Measurable X) : Measurable (BrownianIntensity.continuousVersion X) := by
  classical
  refine measurable_continuousPath_of_eval fun t ↦ ?_
  have h : (fun ω ↦ (BrownianIntensity.continuousVersion X ω).1 t) =
      fun ω ↦ if X ω ∈ {u : CadlagPath ℝ | Continuous u.1 ∧ u.1 0 = 0} then (X ω).1 t else 0 := by
    funext ω
    by_cases hω : Continuous (X ω).1 ∧ (X ω).1 0 = 0
    · simp [BrownianIntensity.continuousVersion, hω]
    · simp only [BrownianIntensity.continuousVersion, dite_eq_right hω, Set.mem_ofPred_eq, ite_eq_right hω]
  rw [h]
  exact Measurable.ite (hX measurableSet_continuous_zero)
    ((measurable_pi_apply t).comp (measurable_subtype_coe.comp hX)) measurable_const

/-- The continuous version of a Brownian motion is almost surely the Brownian motion, at all times
together. -/
theorem BrownianIntensity.ae_toCadlag_continuousVersion (hX : IsBrownianReal (fun t ω ↦ (X ω).1 t) P) :
    ∀ᵐ ω ∂P, BrownianIntensity.toCadlag (BrownianIntensity.continuousVersion X ω) = X ω := by
  filter_upwards [hX.cont, hX.eval_zero_ae_eq_zero] with ω h1 h2
  have hω : Continuous (X ω).1 ∧ (X ω).1 0 = 0 := ⟨h1, h2⟩
  rw [BrownianIntensity.continuousVersion, dite_eq_left hω]
  rfl

/-- All Brownian motions with values in the space of continuous paths have the same law. -/
theorem BrownianIntensity.map_eq_of_isBrownianReal {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {Z : Ω → ContinuousPath ℝ} {Z' : Ω' → ContinuousPath ℝ} (hZ : Measurable Z) (hZ' : Measurable Z')
    (hB : IsBrownianReal (fun t ω ↦ (Z ω).1 t) P) (hB' : IsBrownianReal (fun t ω ↦ (Z' ω).1 t) P') : P'.map Z' = P.map Z := by
  refine map_continuousPath_val_injective ?_
  simp only [Measure.map_map measurable_subtype_coe hZ, Measure.map_map measurable_subtype_coe hZ']
  exact map_path_eq_of_isBrownianReal (fun t ↦ (measurable_continuousPath_eval t).comp hZ) hB
    (fun t ↦ (measurable_continuousPath_eval t).comp hZ') hB'

/-- A Brownian motion with values in the space of continuous paths has the law of the continuous
version of any Brownian motion. -/
theorem BrownianIntensity.map_eq_map_continuousVersion {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (hXm : Measurable X) (hX : IsBrownianReal (fun t ω ↦ (X ω).1 t) P) {Z : Ω' → ContinuousPath ℝ}
    (hZ : Measurable Z) (hB : IsBrownianReal (fun t ω ↦ (Z ω).1 t) P') :
    P'.map Z = P.map (BrownianIntensity.continuousVersion X) := by
  refine map_continuousPath_val_injective ?_
  simp only [Measure.map_map measurable_subtype_coe hZ,
    Measure.map_map measurable_subtype_coe (BrownianIntensity.measurable_continuousVersion hXm)]
  have h : P.map (Subtype.val ∘ BrownianIntensity.continuousVersion X) = P.map fun ω t ↦ (X ω).1 t :=
    Measure.map_congr ((BrownianIntensity.ae_toCadlag_continuousVersion hX).mono fun ω hω ↦ congrArg Subtype.val hω)
  rw [h]
  exact map_path_eq_of_isBrownianReal (fun t ↦ (measurable_pi_apply t).comp (measurable_subtype_coe.comp hXm)) hX
    (fun t ↦ (measurable_continuousPath_eval t).comp hZ) hB

/-- The continuous versions of two Brownian motions have the same law. -/
theorem BrownianIntensity.map_continuousVersion_eq {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {X' : Ω' → CadlagPath ℝ} (hXm : Measurable X) (hX : IsBrownianReal (fun t ω ↦ (X ω).1 t) P)
    (hXm' : Measurable X') (hX' : IsBrownianReal (fun t ω ↦ (X' ω).1 t) P') :
    P'.map (BrownianIntensity.continuousVersion X') = P.map (BrownianIntensity.continuousVersion X) := by
  refine map_continuousPath_val_injective ?_
  simp only [Measure.map_map measurable_subtype_coe (BrownianIntensity.measurable_continuousVersion hXm'),
    Measure.map_map measurable_subtype_coe (BrownianIntensity.measurable_continuousVersion hXm)]
  have h : P.map (Subtype.val ∘ BrownianIntensity.continuousVersion X) = P.map fun ω t ↦ (X ω).1 t :=
    Measure.map_congr ((BrownianIntensity.ae_toCadlag_continuousVersion hX).mono fun ω hω ↦ congrArg Subtype.val hω)
  have h' : P'.map (Subtype.val ∘ BrownianIntensity.continuousVersion X') = P'.map fun ω t ↦ (X' ω).1 t :=
    Measure.map_congr ((BrownianIntensity.ae_toCadlag_continuousVersion hX').mono fun ω hω ↦ congrArg Subtype.val hω)
  rw [h, h']
  exact map_path_eq_of_isBrownianReal (fun t ↦ (measurable_pi_apply t).comp (measurable_subtype_coe.comp hXm)) hX
    (fun t ↦ (measurable_pi_apply t).comp (measurable_subtype_coe.comp hXm')) hX'

end ContinuousVersion

/-! ### The local time as a functional of the path -/

section Field

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : Ω → CadlagPath ℝ}

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A random path that is a Brownian motion for a filtration is measurable. -/
theorem BrownianIntensity.measurable_path (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t) : Measurable X :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun t ↦ (hX.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl)

/-- The field of the local times of a Brownian motion is almost surely, at all levels and times
together, the canonical occupation density of the continuous version of the path. -/
theorem BrownianIntensity.ae_field_eq_occDensity (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t)
    {Λ : ℝ → ℝ≥0 → Ω → ℝ} (hΛ : IsSemimartingaleLocalTimeField 𝓕 P (fun t ω ↦ (X ω).1 t) Λ) :
    ∀ᵐ ω ∂P, IsOccGood (BrownianIntensity.continuousVersion X ω) ∧
      ∀ y t, Λ y t ω = occDensity y t (BrownianIntensity.continuousVersion X ω) := by
  have hcov := Kallenberg.isCovariation_brownian hX.isBrownianReal hX.hasIndepFutureIncrements
  have hdec := Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hcov.1
  have hQ : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (X ω).1 t) (fun t ω ↦ (X ω).1 t) (fun t _ ↦ (t : ℝ)) :=
    ⟨_, _, _, _, hdec, hdec, hcov.2⟩
  filter_upwards [Kallenberg.ae_continuous_uncurry_of_isSemimartingaleLocalTimeField h𝓕 hcov.1 hΛ,
    Kallenberg.ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓕 hΛ,
    Kallenberg.ae_clockOccupationMeasure_eq_withDensity_of_isSemimartingaleLocalTimeField h𝓕 hΛ hQ,
    BrownianIntensity.ae_toCadlag_continuousVersion hX.isBrownianReal] with ω h1 h2 h3 h4
  have hnonneg (y : ℝ) (t : ℝ≥0) : 0 ≤ Λ y t ω := (h2.1 y).1 ▸ (h2.1 y).2.1 (zero_le : 0 ≤ t)
  have hocc (t : ℝ≥0) : occ (BrownianIntensity.continuousVersion X ω) t = volume.withDensity fun y ↦ ENNReal.ofReal (Λ y t ω) := by
    have h5 : (BrownianIntensity.continuousVersion X ω).1 = (X ω).1 := congrArg Subtype.val h4
    have h6 : Set.Iic t =ᵐ[lebesgueNNReal] Set.Ioc 0 t := by
      have h7 : ∀ᵐ s ∂lebesgueNNReal, s ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
      filter_upwards [h7] with s hs
      exact propext ⟨fun h ↦ ⟨pos_iff_ne_zero.2 hs, h⟩, fun h ↦ h.2⟩
    rw [← (h3 t).2, occ, clockOccupationMeasure, Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal, h5,
      Measure.restrict_congr_set h6]
  exact ⟨⟨fun y t ↦ Λ y t ω, h1, hnonneg, hocc⟩, fun y t ↦ (occDensity_eq_of_isOccGood h1 hnonneg hocc y t).symm⟩

/-- The local time at `0` of a Brownian motion is almost surely, at all times together, the
canonical occupation density at `0` of the continuous version of the path. This version is almost
surely the path, and it has a continuous occupation density. -/
theorem BrownianIntensity.ae_localTime_eq_occDensity (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t)
    {L : ℝ≥0 → Ω → ℝ} (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) 0 L) :
    ∀ᵐ ω ∂P, BrownianIntensity.toCadlag (BrownianIntensity.continuousVersion X ω) = X ω ∧
      IsOccGood (BrownianIntensity.continuousVersion X ω) ∧ ∀ t, L t ω = occDensity 0 t (BrownianIntensity.continuousVersion X ω) := by
  have hcov := Kallenberg.isCovariation_brownian hX.isBrownianReal hX.hasIndepFutureIncrements
  have hsm : IsContinuousSemimartingale 𝓕 P fun t ω ↦ (X ω).1 t :=
    ⟨_, _, Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hcov.1⟩
  obtain ⟨Λ, hΛ⟩ := Kallenberg.exists_isSemimartingaleLocalTimeField h𝓕 hsm
  filter_upwards [BrownianIntensity.ae_toCadlag_continuousVersion hX.isBrownianReal, BrownianIntensity.ae_field_eq_occDensity h𝓕 hX hΛ,
    (Kallenberg.exists_isSemimartingaleLocalTime_and_unique h𝓕 hsm 0).2.1 L (Λ 0) hL (hΛ.isSemimartingaleLocalTime 0)] with ω h1 h2 h3
  exact ⟨h1, h2.1, fun t ↦ (h3 t).trans (h2.2 0 t)⟩

end Field

/-! ### The event of an excursion at a low level -/

section MarkEvent

/-- The set of the continuous paths with an excursion from `0` in the set `A` that is completed at a
rational time where the canonical occupation density at `0` is still less than `b`. -/
def BrownianIntensity.markEvent (b : ℝ≥0) (A : Set (CadlagPath ℝ)) : Set (ContinuousPath ℝ) :=
  {z | ∃ q : ℚ≥0, occDensity 0 (q : ℝ≥0) z < b ∧ (BrownianIntensity.toCadlag z).excursionCount 0 ((q : ℝ≥0) : ℝ≥0∞) A ≠ 0}

/-- For a Borel set `A` of paths, the event `markEvent b A` is measurable up to a null set, for
every probability measure. -/
theorem BrownianIntensity.nullMeasurableSet_markEvent (μ : Measure (ContinuousPath ℝ)) [IsProbabilityMeasure μ] (b : ℝ≥0)
    {A : Set (CadlagPath ℝ)} (hA : MeasurableSet A) : NullMeasurableSet (BrownianIntensity.markEvent b A) μ := by
  have hprob : IsProbabilityMeasure (μ.map BrownianIntensity.toCadlag) :=
    (Measure.isProbabilityMeasure_map_iff BrownianIntensity.measurable_toCadlag.aemeasurable).2 inferInstance
  have h : BrownianIntensity.markEvent b A = ⋃ q : ℚ≥0, {z | occDensity 0 (q : ℝ≥0) z < b} ∩
      (fun z ↦ (BrownianIntensity.toCadlag z).excursionCount 0 ((q : ℝ≥0) : ℝ≥0∞) A) ⁻¹' {0}ᶜ := by
    ext z
    simp [BrownianIntensity.markEvent]
  rw [h]
  refine NullMeasurableSet.iUnion fun q ↦ NullMeasurableSet.inter ?_ ?_
  · have h1 : Measurable fun z : ContinuousPath ℝ ↦ occDensity 0 (q : ℝ≥0) z :=
      (adapted_occDensity 0 (q : ℝ≥0)).mono ((Filtration.pathRightCont (S := ℝ) Continuous).le _) le_rfl
    exact (measurableSet_lt h1 measurable_const).nullMeasurableSet
  · exact ((ClockComparison.count_ae (a := 0) (μ.map BrownianIntensity.toCadlag) (q : ℝ≥0) hA).comp_measurable
      BrownianIntensity.measurable_toCadlag).nullMeasurable (MeasurableSet.singleton 0).compl

/-- For a clock that is continuous, nondecreasing, unbounded and supported by the closure of the
zeros of the path, a path is in `markEvent b A` iff one of its excursions in `A` is at a level below
`b`. -/
theorem BrownianIntensity.mem_markEvent_iff {z : ContinuousPath ℝ} (hm : Monotone fun t ↦ occDensity 0 t z)
    (hc : Continuous fun t ↦ occDensity 0 t z)
    (hs : (pathMeasure fun t ↦ occDensity 0 t z).support = closure ((BrownianIntensity.toCadlag z).timesAt 0))
    (ht : ⨆ t : ℝ≥0, ENNReal.ofReal (occDensity 0 t z) = ∞) (b : ℝ≥0) (A : Set (CadlagPath ℝ)) :
    z ∈ BrownianIntensity.markEvent b A ↔ ∃ s ∈ gapStarts ((BrownianIntensity.toCadlag z).timesAt 0),
      (occDensity 0 s z).toNNReal < b ∧ (BrownianIntensity.toCadlag z).excursionFrom 0 s ∈ A := by
  constructor
  · rintro ⟨q, hq, hcount⟩
    obtain ⟨s, hsg, hsq, hsA⟩ := Set.nonempty_iff_ne_empty.2 (Set.encard_ne_zero.1 hcount |>.ne_empty)
    refine ⟨s, hsg, ?_, hsA⟩
    have h1 : s ≤ (q : ℝ≥0) := ENNReal.coe_le_coe.1 (hsg.2.le.trans hsq)
    exact (Real.toNNReal_lt_iff_lt_coe (occDensity_nonneg 0 s z)).2 ((hm h1).trans_lt hq)
  · rintro ⟨s, hsg, hsb, hsA⟩
    have hflat {r : ℝ≥0} (h1 : s < r) (h2 : (r : ℝ≥0∞) < gapEnd ((BrownianIntensity.toCadlag z).timesAt 0) s) :
        occDensity 0 r z = occDensity 0 s z := ClockSupport.flat_of_mem_gap hm hc hs hsg h1 h2
    have hfin : gapEnd ((BrownianIntensity.toCadlag z).timesAt 0) s ≠ ∞ := by
      intro htop
      have hle : ⨆ t : ℝ≥0, ENNReal.ofReal (occDensity 0 t z) ≤ ENNReal.ofReal (occDensity 0 s z) := by
        refine iSup_le fun t ↦ ENNReal.ofReal_le_ofReal ?_
        rcases le_or_gt t s with h | h
        · exact hm h
        · exact (hflat h (htop ▸ ENNReal.coe_lt_top)).le
      rw [ht] at hle
      exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)
    obtain ⟨e, he⟩ : ∃ e : ℝ≥0, (e : ℝ≥0∞) = gapEnd ((BrownianIntensity.toCadlag z).timesAt 0) s := ⟨_, ENNReal.coe_toNNReal hfin⟩
    have hse : s < e := ENNReal.coe_lt_coe.1 (he ▸ hsg.2)
    have hend : occDensity 0 e z = occDensity 0 s z := by
      have hcl : IsClosed {t : ℝ≥0 | occDensity 0 t z = occDensity 0 s z} := isClosed_eq hc continuous_const
      have hsub : Set.Ioo s e ⊆ {t : ℝ≥0 | occDensity 0 t z = occDensity 0 s z} := fun t h ↦
        hflat h.1 (he ▸ ENNReal.coe_lt_coe.2 h.2)
      have h1 := hcl.closure_subset_iff.2 hsub
      rw [closure_Ioo hse.ne] at h1
      exact h1 (Set.right_mem_Icc.2 hse.le)
    have heb : occDensity 0 e z < b := hend ▸ (Real.toNNReal_lt_iff_lt_coe (occDensity_nonneg 0 s z)).1 hsb
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (((hc.tendsto e).eventually_lt_const heb).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi e)))
    obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ≥0, e < q ∧ (q : ℝ≥0) < u := by
      obtain ⟨r, hr, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn e u).1 hu
      lift r to ℚ≥0 using hr
      have h3 : Real.toNNReal ((r : ℚ) : ℝ) = r := by
        refine NNReal.eq ?_
        rw [Real.coe_toNNReal _ (by positivity)]
        push_cast
        rfl
      exact ⟨r, h3 ▸ h1, h3 ▸ h2⟩
    refine ⟨q, hsub ⟨hq1, hq2⟩, Set.encard_ne_zero.2 ⟨s, hsg, ?_, hsA⟩⟩
    rw [← he]
    exact ENNReal.coe_le_coe.2 hq1.le

end MarkEvent

/-! ### Void probabilities and uniqueness -/

section Void

/-- The function `x ↦ e^{-x}` from `[0, ∞]` to `[0, ∞]` is injective. -/
private lemma expNegENN_injective : Function.Injective Kallenberg.Internal.PointProcesses.expNegENN := by
  intro x y h
  exact EReal.coe_ennreal_injective (neg_injective (EReal.exp_strictMono.injective h))

/-- The probability that a Poisson process on levels and marks has no point with a level below `b`
and a mark in `A`. -/
private lemma measure_eq_zero_of_isPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → Measure (ℝ≥0 × CadlagPath ℝ)}
    {ν : Measure (CadlagPath ℝ)} [SigmaFinite ν] (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod ν) P) (b : ℝ≥0) {A : Set (CadlagPath ℝ)}
    (hA : MeasurableSet A) : P {ω | ξ ω (Set.Iio b ×ˢ A) = 0} = Kallenberg.Internal.PointProcesses.expNegENN (b * ν A) := by
  have hprob : IsProbabilityMeasure P := Kallenberg.isProbabilityMeasure_of_isPoissonProcess hξ
  have hB : MeasurableSet (Set.Iio b ×ˢ A) := measurableSet_Iio.prod hA
  have hpos : MeasurableSet {ω | 0 < ξ ω (Set.Iio b ×ˢ A)} :=
    measurableSet_lt measurable_const ((Measure.measurable_coe hB).comp hξ.measurable)
  have hset : {ω | ξ ω (Set.Iio b ×ˢ A) = 0} = {ω | 0 < ξ ω (Set.Iio b ×ˢ A)}ᶜ := by
    ext ω
    simp
  have hIio : Set.Iio b = Set.Ico 0 b := by
    ext s
    simp
  rw [hset, prob_compl_eq_one_sub hpos, Kallenberg.measure_poisson_pos hξ hB, Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_expNegENN,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (Kallenberg.Internal.PointProcesses.expNegENN_le_one _), Measure.prod_prod, hIio,
    Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico, ENNReal.coe_zero, tsub_zero]

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : Ω → CadlagPath ℝ} {L : ℝ≥0 → Ω → ℝ} {ν : Measure (CadlagPath ℝ)} {c : ℝ≥0}

/-- For a Brownian motion for which the local time of Tanaka's formula is an excursion local time,
the canonical occupation density at `0` of the continuous version is almost surely a nondecreasing,
continuous and unbounded clock, supported by the closure of the zeros. These are the hypotheses of
`BrownianIntensity.mem_markEvent_iff`. -/
theorem BrownianIntensity.ae_clock (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t)
    (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) 0 L) (hE : IsExcursionLocalTime 𝓕 P 0 X ν c L) :
    ∀ᵐ ω ∂P, (Monotone fun t ↦ occDensity 0 t (BrownianIntensity.continuousVersion X ω)) ∧
      (Continuous fun t ↦ occDensity 0 t (BrownianIntensity.continuousVersion X ω)) ∧
      (pathMeasure fun t ↦ occDensity 0 t (BrownianIntensity.continuousVersion X ω)).support =
        closure ((BrownianIntensity.toCadlag (BrownianIntensity.continuousVersion X ω)).timesAt 0) ∧
      ⨆ t : ℝ≥0, ENNReal.ofReal (occDensity 0 t (BrownianIntensity.continuousVersion X ω)) = ∞ := by
  filter_upwards [BrownianIntensity.ae_localTime_eq_occDensity h𝓕 hX hL, hE.ae_monotone, hE.ae_continuous, hE.ae_support_eq,
    terminal_top h𝓕 hX.isBrownianReal hX.hasIndepFutureIncrements hL] with ω ho hm hc hs ht
  obtain ⟨hx, -, hl⟩ := ho
  have hfun : (fun t ↦ L t ω) = fun t ↦ occDensity 0 t (BrownianIntensity.continuousVersion X ω) := funext hl
  rw [hfun] at hm hc hs
  rw [← hx] at hs
  exact ⟨hm, hc, hs, by simpa only [terminalValue, hl] using ht⟩

/-- Let `ν` be the excursion law of a Brownian motion `X` for which the excursion local time is that
of Tanaka's formula, and let `Z` be a random continuous path with the law of the continuous version
of `X`. The probability that `Z` has no excursion in `A` at a level below `b` is `exp (- b ν A)`. -/
theorem BrownianIntensity.void (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t)
    (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) 0 L) (hE : IsExcursionLocalTime 𝓕 P 0 X ν c L)
    {Ω₁ : Type v} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} {Z : Ω₁ → ContinuousPath ℝ} (hZ : Measurable Z)
    (hlaw : P₁.map Z = P.map (BrownianIntensity.continuousVersion X)) (b : ℝ≥0) {A : Set (CadlagPath ℝ)} (hA : MeasurableSet A) :
    P₁ {ω | Z ω ∉ BrownianIntensity.markEvent b A} = Kallenberg.Internal.PointProcesses.expNegENN (b * ν A) := by
  have hstd : StandardBorelSpace (CadlagPath ℝ) := (standardBorelSpace_continuousPath_and_cadlagPath (S := ℝ)).2
  have hY := BrownianIntensity.measurable_continuousVersion (BrownianIntensity.measurable_path hX)
  have hprob : IsProbabilityMeasure (P.map (BrownianIntensity.continuousVersion X)) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hD := (BrownianIntensity.nullMeasurableSet_markEvent (P.map (BrownianIntensity.continuousVersion X)) b hA).compl
  obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hE.exists_isExcursionPointProcess
  have hsf : SigmaFinite ν := hξ.sigmaFinite
  have hπ := hξ.measurePreserving
  have hlaw' : P'.map (BrownianIntensity.continuousVersion X ∘ π) = P.map (BrownianIntensity.continuousVersion X) := by
    rw [← Measure.map_map hY hπ.measurable, hπ.map_eq]
  have h1 : P₁ {ω | Z ω ∉ BrownianIntensity.markEvent b A} =
      (P.map (BrownianIntensity.continuousVersion X)) (BrownianIntensity.markEvent b A)ᶜ := by
    rw [← hlaw, Measure.map_apply₀ hZ.aemeasurable (hlaw ▸ hD)]
    rfl
  have h2 : P' {ω | BrownianIntensity.continuousVersion X (π ω) ∉ BrownianIntensity.markEvent b A} =
      (P.map (BrownianIntensity.continuousVersion X)) (BrownianIntensity.markEvent b A)ᶜ := by
    rw [← hlaw', Measure.map_apply₀ (hY.comp hπ.measurable).aemeasurable (hlaw' ▸ hD)]
    rfl
  rw [h1, ← h2, ← measure_eq_zero_of_isPoissonProcess hξ.isPoissonProcess b hA]
  refine measure_congr ?_
  have hq := hπ.quasiMeasurePreserving
  filter_upwards [hξ.ae_restrict_eq, hq.ae (BrownianIntensity.ae_localTime_eq_occDensity h𝓕 hX hL),
    hq.ae (BrownianIntensity.ae_clock h𝓕 hX hL hE),
    hq.ae (terminal_top h𝓕 hX.isBrownianReal hX.hasIndepFutureIncrements hL)] with ω hr ho hgood ht
  obtain ⟨hx, -, hl⟩ := ho
  obtain ⟨hm, hc, hs, hterm⟩ := hgood
  have hfun : (fun t ↦ L t (π ω)) = fun t ↦ occDensity 0 t (BrownianIntensity.continuousVersion X (π ω)) := funext hl
  have huniv : {s : ℝ≥0 | (s : ℝ≥0∞) ≤ terminalValue L (π ω)} ×ˢ (Set.univ : Set (CadlagPath ℝ)) = Set.univ := by
    ext p
    simp [ht]
  rw [huniv, Measure.restrict_univ] at hr
  rw [hfun, ← hx] at hr
  have hiff := BrownianIntensity.mem_markEvent_iff hm hc hs hterm b A
  refine propext ?_
  rw [hiff, hr, MarkMeasure.excursionPointMeasure_apply, ENat.toENNReal_eq_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem,
    not_exists]
  rfl

/-- The same void probabilities for every Brownian motion `Z` with values in the space of continuous
paths, on any probability space. -/
theorem BrownianIntensity.void_of_isBrownianReal (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t)
    (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) 0 L) (hE : IsExcursionLocalTime 𝓕 P 0 X ν c L)
    {Ω₁ : Type v} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {Z : Ω₁ → ContinuousPath ℝ} (hZ : Measurable Z)
    (hB : IsBrownianReal (fun t ω ↦ (Z ω).1 t) P₁) (b : ℝ≥0) {A : Set (CadlagPath ℝ)} (hA : MeasurableSet A) :
    P₁ {ω | Z ω ∉ BrownianIntensity.markEvent b A} = Kallenberg.Internal.PointProcesses.expNegENN (b * ν A) :=
  BrownianIntensity.void h𝓕 hX hL hE hZ
    (BrownianIntensity.map_eq_map_continuousVersion (BrownianIntensity.measurable_path hX) hX.isBrownianReal hZ hB) b hA

/-- Equal void probabilities `exp (- b x) = exp (- b' y)` give equal intensities `b x = b' y`, also
if the masses `x` and `y` are infinite. -/
theorem BrownianIntensity.mul_eq_mul_of_expNegENN_eq {b b' : ℝ≥0} {x y : ℝ≥0∞}
    (h : Kallenberg.Internal.PointProcesses.expNegENN (b * x) = Kallenberg.Internal.PointProcesses.expNegENN (b' * y)) : (b : ℝ≥0∞) * x = b' * y :=
  expNegENN_injective h

/-- Two excursion laws of Brownian motions, on any two probability spaces, for which the excursion
local times are those of Tanaka's formula, are equal. -/
theorem BrownianIntensity.same_intensity (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t)
    (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) 0 L) (hE : IsExcursionLocalTime 𝓕 P 0 X ν c L)
    {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓕' : Filtration ℝ≥0 m'} [𝓕'.IsRightContinuous]
    {X' : Ω' → CadlagPath ℝ} {L' : ℝ≥0 → Ω' → ℝ} {ν' : Measure (CadlagPath ℝ)} {c' : ℝ≥0} (h𝓕' : 𝓕'.IsCompleteFor P')
    (hX' : IsFiltrationBrownianReal 𝓕' P' fun t ω ↦ (X' ω).1 t) (hL' : IsSemimartingaleLocalTime 𝓕' P' (fun t ω ↦ (X' ω).1 t) 0 L')
    (hE' : IsExcursionLocalTime 𝓕' P' 0 X' ν' c' L') : ν' = ν := by
  refine Measure.ext fun A hA ↦ ?_
  have hY := BrownianIntensity.measurable_continuousVersion (BrownianIntensity.measurable_path hX)
  have h1 := BrownianIntensity.void h𝓕 hX hL hE hY rfl 1 hA
  have h2 := BrownianIntensity.void h𝓕' hX' hL' hE' hY (BrownianIntensity.map_continuousVersion_eq (BrownianIntensity.measurable_path hX')
    hX'.isBrownianReal (BrownianIntensity.measurable_path hX) hX.isBrownianReal) 1 hA
  have h3 := BrownianIntensity.mul_eq_mul_of_expNegENN_eq (h2.symm.trans h1)
  rwa [ENNReal.coe_one, one_mul, one_mul] at h3

end Void

/-! ### Existence and uniqueness of the normalized excursion law -/

/-- [kallenberg2021], before Theorem 29.15: there is exactly one normalized excursion law of
Brownian motion. -/
theorem existsUnique_isBrownianExcursionLaw : ∃! ν, IsBrownianExcursionLaw ν := by
  obtain ⟨Ω, m, P, 𝓕, X, L, hP, hrc, h𝓕, hX, hL⟩ := exists_model
  obtain ⟨h0, hreg, -⟩ := isRegenerativeAt_zero_of_isFiltrationBrownianReal h𝓕 hX
  have hpos := not_ae_terminalValue_eq_zero_of_isSemimartingaleLocalTime h𝓕 hX.isBrownianReal hX.hasIndepFutureIncrements hL
  obtain ⟨ν, ⟨c, hE⟩, -⟩ := existsUnique_isExcursionLocalTime_of_isSemimartingaleLocalTime h𝓕 hreg h0 hL hpos
  refine ⟨ν, ⟨Ω, m, P, 𝓕, X, L, c, hP, hrc, h𝓕, hX, hL, hE⟩, ?_⟩
  rintro ν' ⟨Ω', m', P', 𝓕', X', L', c', hP', hrc', h𝓕', hX', hL', hE'⟩
  exact BrownianIntensity.same_intensity h𝓕 hX hL hE h𝓕' hX' hL' hE'

end Kallenberg.Internal.LocalTime
