/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.LocalTime.TanakaFormula
public import Kallenberg.Internal.LocalTime.VisitTypes
public import Kallenberg.Internal.LocalTime.VisitRestart
public import Kallenberg.Internal.LocalTime.ClockRescaling
public import Kallenberg.Internal.LocalTime.ClockDrift
public import Kallenberg.Internal.LocalTime.NestedCounts
public import Kallenberg.Internal.LocalTime.GapObservations
public import Kallenberg.Internal.LocalTime.GapIntervals
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.LocalTime.MarkMeasure
public import Kallenberg.Internal.LocalTime.TanakaRestart
import all Kallenberg.Internal.LocalTime.TanakaRestart
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.BrownianCalculus.Predictable
public import Kallenberg.Internal.Martingale.OptionalTimes
public import Kallenberg.PointProcesses.PoissonIntegralChecks
public import Kallenberg.PointProcesses.DoublePoissonIntegrals
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.ErgodicTheory.ShiftInvariance
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! # Auxiliary results: Tanaka time as a positive multiple

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.TanakaClocks`.

Both the local time of Tanaka's formula and the excursion local time are clocks whose increments
after a visit are a functional of the shifted path (`ShiftClock`). For the excursion local time, the
functional is the limit of normalized numbers of completed excursions, which are additive under the
shifts at the visits; this requires an excursion law of infinite mass. Two such clocks are
proportional as soon as the second one is supported by the closure of the set of visits. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LocalTime

/-- The number of the excursions from `a` that are in a Borel set and are completed by the time `t`
is almost everywhere measurable, for every probability measure on the space of paths. -/
theorem ClockComparison.count_ae {a : ℝ} (μ : Measure (CadlagPath ℝ)) [IsProbabilityMeasure μ] (t : ℝ≥0) {A : Set (CadlagPath ℝ)}
    (hA : MeasurableSet A) : AEMeasurable (fun x : CadlagPath ℝ ↦ x.excursionCount a t A) μ :=
  GapObservations.aemeasurable_count (P := μ) (X := id) aemeasurable_id t hA

/-- If the normalized numbers of completed excursions tend to a nondecreasing path `l`, then after a
visit `s` the normalized numbers for the shifted path tend to the increments of `l`. -/
private lemma tendsto_count_shift {a : ℝ} {x : CadlagPath ℝ} {l : ℝ≥0 → ℝ} (hl0 : l 0 = 0) (hl : Monotone l) {A : ℕ → Set (CadlagPath ℝ)}
    {c : ℕ → ℝ≥0∞} (h : ∀ t : ℝ≥0, Tendsto (fun n ↦ (x.excursionCount a t (A n) : ℝ≥0∞) / c n) atTop (𝓝 (ENNReal.ofReal (l t))))
    {s : ℝ≥0} (hs : x.1 s = a) (t : ℝ≥0) :
    Tendsto (fun n ↦ ((x.shift s).excursionCount a t (A n) : ℝ≥0∞) / c n) atTop (𝓝 (ENNReal.ofReal (l (s + t) - l s))) := by
  rw [ENNReal.ofReal_sub _ (hl0 ▸ hl zero_le : 0 ≤ l s)]
  refine (ENNReal.Tendsto.sub (h (s + t)) (h s) (Or.inl ENNReal.ofReal_ne_top)).congr' ?_
  filter_upwards [(h s).eventually_lt_const ENNReal.ofReal_lt_top] with n hn
  rw [ENNReal.coe_add, (shift_gaps hs).2.2.2 t (A n), ENat.toENNReal_add, ENNReal.add_div, ENNReal.add_sub_cancel_left hn.ne]

section Comparison

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {a : ℝ} {X : Ω → CadlagPath ℝ} {R : Measure (ℝ≥0 → ℝ)} {L : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- If the set of visits is almost surely nowhere dense, the excursion law has infinite mass: there
is almost surely an excursion at a level below `1`. -/
private lemma measure_univ_eq_top (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hd : ∀ᵐ ω ∂P, IsNowhereDense ((X ω).timesAt a))
    {ν : Measure (CadlagPath ℝ)} {c : ℝ≥0} (hL : IsExcursionLocalTime 𝓕 P a X ν c L) : ν Set.univ = ∞ := by
  obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hL.exists_isExcursionPointProcess
  have hsf : SigmaFinite ν := hξ.sigmaFinite
  have hprob : IsProbabilityMeasure P' := Kallenberg.isProbabilityMeasure_of_isPoissonProcess hξ.isPoissonProcess
  have hstd : StandardBorelSpace (CadlagPath ℝ) := (standardBorelSpace_continuousPath_and_cadlagPath (S := ℝ)).2
  have hπ := hξ.measurePreserving.quasiMeasurePreserving
  have hpos : ∀ᵐ ω ∂P', 0 < ξ ω (Set.Iic 1 ×ˢ Set.univ) := by
    filter_upwards [hξ.ae_restrict_eq, hπ.ae h0, hπ.ae hd, hπ.ae hL.ae_zero, hπ.ae hL.ae_monotone, hπ.ae hL.ae_continuous]
      with ω hr h0 hd hz hm hc
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ≥0), L t (π ω) < 1 := (hc.tendsto 0).eventually_lt_const (by rw [hz]; exact one_pos)
    obtain ⟨ε, hε, hsub⟩ := (nhds_bot_basis (α := ℝ≥0)).mem_iff.1 hev
    obtain ⟨t, htε, ht⟩ : ∃ t ∈ Set.Iio ε, t ∉ closure ((X (π ω)).timesAt a) := by
      by_contra! hcon
      have h1 : Set.Iio ε ⊆ interior (closure ((X (π ω)).timesAt a)) := interior_maximal hcon isOpen_Iio
      rw [show interior (closure ((X (π ω)).timesAt a)) = ∅ from hd] at h1
      exact h1 (show (0 : ℝ≥0) ∈ Set.Iio ε from hε)
    have h2 : t ∈ (closure ((X (π ω)).timesAt a))ᶜ := ht
    rw [(compl_closure_eq_iUnion_gaps (subset_closure h0)).1] at h2
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h2
    obtain ⟨s, hs, hst, -⟩ := h2
    have hs1 : L s (π ω) < 1 := hsub (hst.trans htε)
    have hle := congrArg (fun μ : Measure (ℝ≥0 × CadlagPath ℝ) ↦ μ (Set.Iic 1 ×ˢ Set.univ)) hr
    refine lt_of_lt_of_le ?_ (Measure.restrict_le_self (s := {s : ℝ≥0 | (s : ℝ≥0∞) ≤ terminalValue L (π ω)} ×ˢ Set.univ) _)
    rw [hle, MarkMeasure.excursionPointMeasure_apply]
    refine pos_iff_ne_zero.2 fun he ↦ ?_
    rw [ENat.toENNReal_eq_zero, Set.encard_eq_zero] at he
    exact he.subset (⟨hs, Real.toNNReal_le_one.2 hs1.le, Set.mem_univ _⟩ :
      s ∈ {s ∈ gapStarts ((X (π ω)).timesAt a) | (L s (π ω)).toNNReal ∈ Set.Iic 1 ∧ (X (π ω)).excursionFrom a s ∈ Set.univ})
  have h1 := measure_poisson_pos hξ.isPoissonProcess (B := Set.Iic (1 : ℝ≥0) ×ˢ (Set.univ : Set (CadlagPath ℝ)))
    (measurableSet_Iic.prod MeasurableSet.univ)
  have hone : P' {ω | 0 < ξ ω (Set.Iic 1 ×ˢ Set.univ)} = 1 :=
    le_antisymm prob_le_one (measure_univ.symm.le.trans (measure_mono_ae (hpos.mono fun ω h _ ↦ h)))
  rw [hone] at h1
  have h2 := (Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_one_iff _).1 h1.symm
  rwa [Measure.prod_prod, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic, ENNReal.coe_one, one_mul] at h2

/-- An excursion local time with an excursion law of infinite mass is a clock whose increments after
the visits are a functional of the shifted path. -/
private lemma shiftClock_of_isExcursionLocalTime (hX : Measurable X) {ν : Measure (CadlagPath ℝ)} {c : ℝ≥0}
    (hL : IsExcursionLocalTime 𝓕 P a X ν c L) (hν : ν Set.univ = ∞) : ShiftClock 𝓕 P a X L := by
  have hsf : SigmaFinite ν := by
    obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hL.exists_isExcursionPointProcess
    exact hξ.sigmaFinite
  have hprob : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hlim : Tendsto (fun n ↦ ν (spanningSets ν n)) atTop (𝓝 ∞) := by
    have h := tendsto_measure_iUnion_atTop (μ := ν) (monotone_spanningSets ν)
    rwa [iUnion_spanningSets, hν] at h
  have hconv := ae_tendsto_excursionCount_div_of_monotone hX hL (fun n ↦ (measurableSet_spanningSets ν n).nullMeasurableSet)
    (fun n ↦ (measure_spanningSets_lt_top ν n).ne) hlim (monotone_spanningSets ν)
  refine ⟨hL.adapted, ?_, fun t x ↦ (limsup (fun n ↦ (x.excursionCount a t (spanningSets ν n) : ℝ≥0∞) / ν (spanningSets ν n)) atTop).toReal,
    fun t ↦ ?_, fun τ _ ↦ ?_⟩
  · filter_upwards [hL.ae_zero, hL.ae_monotone, hL.ae_continuous, hL.ae_support_eq] with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4.subset⟩
  · refine ENNReal.measurable_toReal.comp_aemeasurable (AEMeasurable.limsup fun n ↦ ?_)
    exact ((measurable_from_top (f := ENat.toENNReal)).comp_aemeasurable
      (ClockComparison.count_ae (P.map X) t (measurableSet_spanningSets ν n))).div_const _
  · filter_upwards [hL.ae_zero, hL.ae_monotone, hconv] with ω h1 h2 h3 s _ hs t
    have h4 (t : ℝ≥0) : Tendsto (fun n ↦ ((X ω).excursionCount a t (spanningSets ν n) : ℝ≥0∞) / ν (spanningSets ν n)) atTop
        (𝓝 (ENNReal.ofReal (L t ω))) := by
      refine (ENNReal.tendsto_nhds ENNReal.ofReal_ne_top).2 fun ε hε ↦ ?_
      filter_upwards [ENNReal.tendsto_nhds_zero.1 (h3 t) ε hε] with n hn
      obtain ⟨h5, h6⟩ := (ENNReal.edist_le_iff_le_add_right _ _ _).1
        ((le_iSup (fun r : Set.Iic t ↦ edist (((X ω).excursionCount a (r : ℝ≥0) (spanningSets ν n) : ℝ≥0∞) / ν (spanningSets ν n))
          (ENNReal.ofReal (L r ω))) ⟨t, Set.mem_Iic.2 le_rfl⟩).trans hn)
      exact ⟨tsub_le_iff_right.2 h6, h5⟩
    rw [(tendsto_count_shift h1 h2 h4 hs t).limsup_eq, ENNReal.toReal_ofReal (sub_nonneg.2 (h2 le_self_add))]

variable [𝓕.IsRightContinuous]

/-- The local time of Tanaka's formula is a clock whose increments after the visits are a functional
of the shifted path. -/
private lemma shiftClock_of_isSemimartingaleLocalTime (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) a L) : ShiftClock 𝓕 P a X L := by
  obtain ⟨Φ, hΦ, -, h2⟩ := TanakaRestart.exists_localTime_functional h𝓕 (measurable_path hX.adapted) hL
  have hLc := (Kallenberg.exists_isSemimartingaleLocalTime_and_unique h𝓕
    (isContinuousSemimartingale_of_isSemimartingaleLocalTime h𝓕 hL) a).2.2 L hL
  refine ⟨hLc.1, ?_, fun t x ↦ Φ x t, fun t ↦ ((measurable_pi_apply t).comp hΦ).aemeasurable, fun τ hτ ↦ ?_⟩
  · filter_upwards [Kallenberg.ae_monotone_continuous_pathMeasure_eq_zero_of_isSemimartingaleLocalTime h𝓕 hL, hLc.2] with ω h1 h2
    exact ⟨h2.2, h1.1, h1.2.1, Measure.support_subset_of_isClosed isClosed_closure
      (measure_mono_null (Set.compl_subset_compl.2 subset_closure) h1.2.2)⟩
  · let H : Set Ω := {ω | τ ω < ⊤} ∩ stoppedValue (fun t ω ↦ (X ω).1 t) τ ⁻¹' {a}
    have hval : Measurable[hτ.ambientSpace] (stoppedValue (fun t ω ↦ (X ω).1 t) τ) :=
      (measurable_stoppedValue (Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous
        (fun t ↦ (hX.adapted t).stronglyMeasurable) fun ω ↦ (X ω).2.isRightContinuous) hτ).mono
        (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hτ) le_rfl
    have hH : MeasurableSet[hτ.ambientSpace] H :=
      (Kallenberg.Internal.BrownianCalculus.measurableSet_lt_top_ambientSpace hτ).inter (hval (measurableSet_singleton a))
    have hf : ∀ ω ∈ H, τ ω ≠ ⊤ := fun ω hω ↦ LT.lt.ne hω.1
    have hv : ∀ ω ∈ H, (X ω).1 ((τ ω).untopD 0) = a := fun ω hω ↦ by
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hf ω hω)
      have h3 : (X ω).1 (τ ω).untopA = a := hω.2
      rw [← hr] at h3 ⊢
      exact h3
    have hv' : ∀ᵐ ω ∂P, ω ∈ H → τ ω ≠ ⊤ ∧ (X ω).1 ((τ ω).untopD 0) = a :=
      ae_of_all _ fun ω hω ↦ ⟨hf ω hω, hv ω hω⟩
    have hrs : TanakaRestart.IsRestartTime 𝓕 P X τ H := ⟨hτ, hH.1, hf, by
      rw [map_shift_restrict h𝓕 hX h0 hτ hH hv']
      exact Measure.smul_absolutelyContinuous⟩
    filter_upwards [(ae_restrict_iff' hH.1).1 (h2 τ H hrs)] with ω h s hs hsa t
    have hω : ω ∈ H := by
      refine ⟨?_, ?_⟩
      · change τ ω < ⊤
        rw [hs]
        exact WithTop.coe_lt_top s
      · change (X ω).1 (τ ω).untopA = a
        rw [hs]
        exact hsa
    have h3 := h hω t
    rw [hs, WithTop.untopD_coe] at h3
    exact h3.symm

/-- [kallenberg2021], Proposition 29.14 (ii), the form of its proof: if `L'` is any excursion local
time of `X` at `a`, with excursion law `ν'` and constant `c'`, then `L = r L'` for a constant `r`.
The constant is not `0`, and `L` is the excursion local time for `r⁻¹ ν'`. -/
theorem exists_pos_eq_mul_of_isSemimartingaleLocalTime (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) a L)
    (hpos : ¬ ∀ᵐ ω ∂P, terminalValue L ω = 0) {ν' : Measure (CadlagPath ℝ)} {c' : ℝ≥0} {L' : ℝ≥0 → Ω → ℝ}
    (hL' : IsExcursionLocalTime 𝓕 P a X ν' c' L') :
    ∃ r : ℝ≥0, 0 < r ∧ (∀ᵐ ω ∂P, ∀ t, L t ω = r * L' t ω) ∧ IsExcursionLocalTime 𝓕 P a X (r⁻¹ • ν') (r⁻¹ * c') L := by
  have hν := measure_univ_eq_top h0 ((ae_perfect_and_isNowhereDense_timesAt h𝓕 hX h0 hL hpos).mono fun ω h ↦ h.2) hL'
  have hA := shiftClock_of_isSemimartingaleLocalTime h𝓕 hX h0 hL
  obtain ⟨r, hr⟩ := exists_mul h𝓕 hX h0 (shiftClock_of_isExcursionLocalTime (measurable_path hX.adapted) hL' hν) hL'.ae_support_eq hA
  have hr0 : 0 < r := by
    refine pos_iff_ne_zero.2 fun hz ↦ hpos ?_
    filter_upwards [hr] with ω h
    simp [terminalValue, h, hz]
  exact ⟨r, hr0, hr, ClockRescaling.rescale hL' hr0 hA.1 hr⟩

end Comparison

end Kallenberg.Internal.LocalTime
