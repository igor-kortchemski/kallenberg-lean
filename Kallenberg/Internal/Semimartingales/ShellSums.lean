/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsTangential
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Compensator.RandomMeasures
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.BrownianCalculus.MarkedCompensators
-- `import all` for the private `measurable_setLIntegral_le_of_isAdaptedMeasure`
import all Kallenberg.Internal.BrownianCalculus.MarkedCompensators
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.JumpIntegrals
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.Semimartingales.QuasimartingaleDecomposition
-- `import all` for the private `hasLocallyIntegrableVariation_stoppedProcess`
import all Kallenberg.Internal.Semimartingales.QuasimartingaleDecomposition
public import Kallenberg.Internal.Semimartingales.Predictability
public import Kallenberg.Internal.Semimartingales.StoppedPaths
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # Auxiliary results: Signed compensation on bands of marks

For a bounded function `f` of the mark, with bounded support, the integral process of `f` with
respect to a random measure is compensated by the integral process of `f` with respect to the
compensator of the measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales.ShellSums

open Kallenberg.Internal.StochasticCalculus

/-! ### Random measures weighted by a function of the mark -/

section Weighted

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S]
  {ξ ν : Ω → Measure (ℝ≥0 × S)} {g : S → ℝ≥0∞} {c : ℝ≥0∞}

/-- A measurable function of the mark is predictable. -/
private lemma isPredictableOnMarks_mark (hg : Measurable g) : IsPredictableOnMarks 𝓕 fun _ (_ : Ω) z ↦ g z :=
  hg.comp (@measurable_snd _ _ 𝓕.predictable _)

/-- A bounded weight multiplies the masses by at most its bound. -/
private lemma weightedMeasure_le (hc : ∀ z, g z ≤ c) (ω : Ω) (A : Set (ℝ≥0 × S)) :
    weightedMeasure (fun _ _ z ↦ g z) ξ ω A ≤ c * ξ ω A := by
  have h : weightedMeasure (fun _ _ z ↦ g z) ξ ω ≤ (ξ ω).withDensity fun _ ↦ c :=
    withDensity_mono (.of_forall fun p ↦ hc p.2)
  refine (h A).trans_eq ?_
  rw [withDensity_const, Measure.smul_apply, smul_eq_mul]

variable [Bornology S]

/-- The masses of bounded sets up to a finite time are finite. -/
private lemma measure_Ioc_prod_lt_top (hξ : IsMarkedRandomMeasure ξ) {B : Set S} (hb : Bornology.IsBounded B) (t : ℝ≥0) (ω : Ω) :
    ξ ω (Set.Ioc 0 t ×ˢ B) < ∞ :=
  (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded ((Metric.isBounded_Ioc 0 t).prod hb)

variable [LocalizedSpace S]

omit [LocalizedSpace S] in
/-- A bounded weight, function of the mark, gives a random measure. -/
private lemma isMarkedRandomMeasure_weighted (hξ : IsMarkedRandomMeasure ξ) (hg : Measurable g) (hc : ∀ z, g z ≤ c) (hct : c ≠ ∞) :
    IsMarkedRandomMeasure (weightedMeasure (fun _ _ z ↦ g z) ξ) := by
  refine ⟨Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · have e (ω : Ω) : weightedMeasure (fun _ _ z ↦ g z) ξ ω B = ∫⁻ p, B.indicator (fun p ↦ g p.2) p ∂ξ ω := by
      rw [weightedMeasure, withDensity_apply _ hB, lintegral_indicator hB]
    simp only [e]
    exact (Measure.measurable_lintegral ((hg.comp measurable_snd).indicator hB)).comp hξ.measurable
  · refine le_antisymm ((weightedMeasure_le hc ω _).trans ?_) zero_le
    rw [hξ.measure_zero, mul_zero]
  · refine ⟨fun B hb => ?_⟩
    exact (weightedMeasure_le hc ω _).trans_lt
      (ENNReal.mul_lt_top hct.lt_top ((hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded hb))

/-- A bounded weight, function of the mark, keeps an adapted random measure adapted. -/
private lemma isAdaptedMeasure_weighted (hξ : IsMarkedRandomMeasure ξ) (had : IsAdaptedMeasure 𝓕 ξ) (hg : Measurable g) :
    IsAdaptedMeasure 𝓕 (weightedMeasure (fun _ _ z ↦ g z) ξ) := by
  classical
  intro B hB _ t
  have h := Kallenberg.Internal.BrownianCalculus.measurable_setLIntegral_le_of_isAdaptedMeasure hξ had
    (isPredictableOnMarks_mark (𝓕 := 𝓕) (hg.indicator hB)) t
  have e : markProcess (weightedMeasure (fun _ _ z ↦ g z) ξ) B t =
      fun ω ↦ (∫⁻ p in {p : ℝ≥0 × S | p.1 ≤ t}, B.indicator g p.2 ∂ξ ω).toReal := by
    funext ω
    rw [markProcess, weightedMeasure, withDensity_apply _ (measurableSet_Ioc.prod hB),
      ← lintegral_indicator (measurableSet_Ioc.prod hB),
      ← lintegral_indicator (show MeasurableSet {p : ℝ≥0 × S | p.1 ≤ t} from measurable_fst measurableSet_Iic)]
    congr 1
    refine lintegral_congr_ae ?_
    have h0 : ∀ᵐ p ∂ξ ω, p ∉ ({0} ×ˢ Set.univ : Set (ℝ≥0 × S)) := measure_eq_zero_iff_ae_notMem.1 (hξ.measure_zero ω)
    filter_upwards [h0] with p hp
    have hp0 : 0 < p.1 := pos_iff_ne_zero.2 fun h ↦ hp ⟨h, trivial⟩
    by_cases h1 : p.1 ≤ t <;> by_cases h2 : p.2 ∈ B <;> simp [Set.indicator_apply, h1, h2, hp0]
  rw [e]
  exact ENNReal.measurable_toReal.comp h

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Weighting by a bounded function of the mark commutes with the compensation of random measures.
-/
private lemma isCompensatorMeasure_weighted (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν) (hg : Measurable g)
    (hgc : ∀ z, g z ≤ c) (hct : c ≠ ∞) :
    IsCompensatorMeasure 𝓕 P (weightedMeasure (fun _ _ z ↦ g z) ξ) (weightedMeasure (fun _ _ z ↦ g z) ν) := by
  have hξ := hc.source
  have hν := hc.isMarkedRandomMeasure
  have hξg := isMarkedRandomMeasure_weighted hξ hg hgc hct
  have hνg := isMarkedRandomMeasure_weighted hν hg hgc hct
  refine (Kallenberg.isCompensatorMeasure_iff_lintegral_eq hf hξg
    (isAdaptedMeasure_weighted hξ (Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hc) hg) ?_ hνg
    (Kallenberg.isPredictableMeasure_weightedMeasure hν (Kallenberg.Internal.Discounted.isPredictableMeasure_of_isCompensatorMeasure hc)
      (isPredictableOnMarks_mark hg) fun ω t B _ hb ↦ measure_Ioc_prod_lt_top hνg hb t ω).2).2 ?_
  · intro B hB hb
    obtain ⟨τ, hτ, hint⟩ := Kallenberg.Internal.BrownianCalculus.isLocallyIntegrableMeasure_of_isCompensatorMeasure hf hc B hB hb
    refine ⟨τ, hτ, fun n ↦ ?_⟩
    have hle (ω : Ω) : terminalValue (stoppedProcess (markProcess (weightedMeasure (fun _ _ z ↦ g z) ξ) B) (τ n)) ω ≤
        c * terminalValue (stoppedProcess (markProcess ξ B) (τ n)) ω := by
      refine iSup_le fun t ↦ ?_
      refine le_trans ?_ (mul_le_mul_right (le_iSup (fun t ↦ ENNReal.ofReal (stoppedProcess (markProcess ξ B) (τ n) t ω)) t) c)
      simp only [stoppedProcess, markProcess]
      rw [ENNReal.ofReal_toReal (measure_Ioc_prod_lt_top hξ hb _ ω).ne]
      exact ENNReal.ofReal_toReal_le.trans (weightedMeasure_le hgc ω _)
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_const_mul' _ _ hct]
    exact ENNReal.mul_lt_top hct.lt_top (hint n)
  · intro V hV
    have e (ζ : Ω → Measure (ℝ≥0 × S)) (ω : Ω) : markedLIntegral V (weightedMeasure (fun _ _ z ↦ g z) ζ) ω =
        markedLIntegral (fun t ω z ↦ g z * V t ω z) ζ ω := by
      rw [markedLIntegral, weightedMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
        (show Measurable fun p : ℝ≥0 × S ↦ g p.2 from hg.comp measurable_snd)
        (.of_forall fun p ↦ (hgc p.2).trans_lt hct.lt_top)]
      rfl
    simp only [e]
    exact Kallenberg.Internal.BrownianCalculus.lintegral_markedLIntegral_eq_of_isCompensatorMeasure hf hc
      (Measurable.mul (isPredictableOnMarks_mark hg) hV)

end Weighted

/-! ### Paths of the integral processes -/

section Paths

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {μ : Ω → Measure (ℝ≥0 × S)}

/-- The mass process of a weighted measure, for a weight carried by `B`. -/
private lemma markProcess_weighted {g : S → ℝ≥0∞} {B : Set S} (hB : MeasurableSet B) (h : ∀ z ∉ B, g z = 0) (t : ℝ≥0) (ω : Ω) :
    markProcess (weightedMeasure (fun _ _ z ↦ g z) μ) B t ω = (∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, g p.2 ∂μ ω).toReal := by
  classical
  rw [markProcess, weightedMeasure, withDensity_apply _ (measurableSet_Ioc.prod hB), ← lintegral_indicator (measurableSet_Ioc.prod hB),
    ← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  congr 1
  refine lintegral_congr fun p ↦ ?_
  by_cases h2 : p.2 ∈ B
  · simp [Set.indicator_apply, h2]
  · simp [Set.indicator_apply, h2, h p.2 h2]

variable [Bornology S] {f : S → ℝ} {b : ℝ}

/-- A bounded function of the mark, with bounded support, is integrable up to a finite time. -/
private lemma integrableOn_mark (hμ : IsMarkedRandomMeasure μ) (hm : Measurable f) (hb : Bornology.IsBounded (Function.support f))
    (h : ∀ z, |f z| ≤ b) (t : ℝ≥0) (ω : Ω) : IntegrableOn (fun p : ℝ≥0 × S ↦ f p.2) (Set.Ioc 0 t ×ˢ Set.univ) (μ ω) := by
  have h1 : IntegrableOn (fun p : ℝ≥0 × S ↦ f p.2) (Set.Ioc 0 t ×ˢ Function.support f) (μ ω) :=
    Measure.integrableOn_of_bounded (M := b) (measure_Ioc_prod_lt_top hμ hb t ω).ne (hm.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun p ↦ h p.2)
  refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp ↦ ?_
  by_contra h0
  exact hp.2 ⟨hp.1.1, h0⟩

/-- The integral process is the difference of the mass processes of two weighted measures. -/
private lemma markedIntegral_eq_sub (hμ : IsMarkedRandomMeasure μ) (hm : Measurable f) (hb : Bornology.IsBounded (Function.support f))
    (h : ∀ z, |f z| ≤ b) : markedIntegral (fun _ _ z ↦ f z) μ = fun t ω ↦
      markProcess (weightedMeasure (fun _ _ z ↦ ENNReal.ofReal (f z)) μ) (Function.support f) t ω -
        markProcess (weightedMeasure (fun _ _ z ↦ ENNReal.ofReal (-f z)) μ) (Function.support f) t ω := by
  funext t ω
  have h0 (z : S) (hz : z ∉ Function.support f) : f z = 0 := Function.notMem_support.1 hz
  rw [markProcess_weighted (g := fun z ↦ ENNReal.ofReal (f z)) (measurableSet_support hm) fun z hz ↦ by simp [h0 z hz],
    markProcess_weighted (g := fun z ↦ ENNReal.ofReal (-f z)) (measurableSet_support hm) fun z hz ↦ by simp [h0 z hz]]
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrableOn_mark hμ hm hb h t ω)

/-- The jump of the integral process at the time `t` is the integral over the points at the time
`t`. -/
private lemma pathJump_markedIntegral (hμ : IsMarkedRandomMeasure μ) (hm : Measurable f) (hb : Bornology.IsBounded (Function.support f))
    (h : ∀ z, |f z| ≤ b) (ω : Ω) (t : ℝ≥0) :
    pathJump (fun s ↦ markedIntegral (fun _ _ z ↦ f z) μ s ω) t = ∫ z, f z ∂(μ ω).marksOver {t} := by
  have hset (s : ℝ≥0) : (Set.univ : Set (ℝ≥0 × S)) ∩ {p | p.1 ∈ Set.Ioc 0 s} = Set.Ioc 0 s ×ˢ Set.univ := by
    ext p
    simp
  have hmarks : ∫ z, f z ∂(μ ω).marksOver {t} = ∫ p in {t} ×ˢ Set.univ, f p.2 ∂μ ω := by
    rw [Measure.marksOver, Measure.snd, integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
  rw [hmarks]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [Kallenberg.Internal.LevyProcesses.pathJump_zero_eq, Measure.restrict_eq_zero.2 (hμ.measure_zero ω), integral_zero_measure]
  · have h1 := Kallenberg.Internal.LevyProcesses.pathJump_setIntegral_Ioc (ρ := μ ω) (f := fun p ↦ f p.2) MeasurableSet.univ
      (fun s ↦ by rw [hset]; exact integrableOn_mark hμ hm hb h s ω) (pos_iff_ne_zero.2 ht)
    have h2 : (Set.univ : Set (ℝ≥0 × S)) ∩ {p | p.1 = t} = {t} ×ˢ Set.univ := by
      ext p
      simp
    simp only [hset, h2] at h1
    exact h1

end Paths

/-! ### Stopping a signed compensator -/

section Stopping

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Stopping a process and its compensator at an optional time preserves the compensation. -/
private lemma isSignedCompensator_stoppedProcess (hf : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ} (h : IsSignedCompensator 𝓕 P X A)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) : IsSignedCompensator 𝓕 P (stoppedProcess X τ) (stoppedProcess A τ) := by
  refine ⟨h.isCadlag.mono fun ω hω ↦ isCadlag_stoppedProcess hω τ, ?_,
    h.isCadlag_compensator.mono fun ω hω ↦ isCadlag_stoppedProcess hω τ, h.zero.mono fun ω hω ↦ by rw [stoppedProcess_zero_time, hω],
    hasLocallyIntegrableVariation_stoppedProcess h.hasLocallyIntegrableVariation, ?_⟩
  · obtain ⟨V, hV, hAV⟩ := h.isPredictableProcess
    exact ⟨_, isStronglyPredictable_stoppedProcess hV hτ, indistinguishable_stoppedProcess hAV τ⟩
  · refine Kallenberg.Internal.StochasticCalculus.isLocalMartingale_stoppedProcess hf h.isLocalMartingale ?_ hτ
    filter_upwards [h.isCadlag, h.isCadlag_compensator] with ω h1 h2
    exact h1.isRightContinuous.fun_sub h2.isRightContinuous

end Stopping

/-! ### Compensation on a band of marks -/

section Band

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable {d : ℕ}

variable {ξ ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

/-- Signed compensation on a band of marks: let `ν` be a compensator of the random measure `ξ`, and
let `f` be a bounded measurable function of the mark, with bounded support. The process `L ξ` of the
integrals of `f` over `(0, t]` is adapted, of locally integrable variation, and its compensator is
`L ν`. The same holds for the processes stopped at an optional time. For both measures the jump of
the integral process at `t` is the integral of `f` over the marks at the time `t`. -/
theorem band (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν) {f : JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hm : Measurable f) (hb : Bornology.IsBounded (Function.support f)) {b : ℝ} (h : ∀ z, |f z| ≤ b) :
    let L := fun (μ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) ↦ markedIntegral (fun _ _ z ↦ f z) μ
    Adapted 𝓕 (L ξ) ∧ HasLocallyIntegrableVariation 𝓕 P (L ξ) ∧ IsSignedCompensator 𝓕 P (L ξ) (L ν) ∧
      (∀ τ, IsStoppingTime 𝓕 τ → Adapted 𝓕 (stoppedProcess (L ξ) τ) ∧ HasLocallyIntegrableVariation 𝓕 P (stoppedProcess (L ξ) τ) ∧
        IsSignedCompensator 𝓕 P (stoppedProcess (L ξ) τ) (stoppedProcess (L ν) τ)) ∧
      ∀ μ ∈ ({ξ, ν} : Set (Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))), ∀ ω t,
        pathJump (fun s ↦ L μ s ω) t = ∫ z, f z ∂(μ ω).marksOver {t} := by
  intro L
  have hBm : MeasurableSet (Function.support f) := measurableSet_support hm
  -- the two weighted compensations
  have key (g : JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ) (hg : Measurable g) (hgb : ∀ z, g z ≤ b) :
      IsIncreasingProcess 𝓕 (markProcess (weightedMeasure (fun _ _ z ↦ ENNReal.ofReal (g z)) ξ) (Function.support f)) ∧
        HasLocallyIntegrableLimit 𝓕 P (markProcess (weightedMeasure (fun _ _ z ↦ ENNReal.ofReal (g z)) ξ) (Function.support f)) ∧
        IsCompensator 𝓕 P (markProcess (weightedMeasure (fun _ _ z ↦ ENNReal.ofReal (g z)) ξ) (Function.support f))
          (markProcess (weightedMeasure (fun _ _ z ↦ ENNReal.ofReal (g z)) ν) (Function.support f)) := by
    have h1 := isCompensatorMeasure_weighted (g := fun z ↦ ENNReal.ofReal (g z)) hf hc hg.ennreal_ofReal
      (fun z ↦ ENNReal.ofReal_le_ofReal (hgb z)) ENNReal.ofReal_ne_top
    exact ⟨Kallenberg.isIncreasingProcess_markProcess h1.source (Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure h1) hBm hb,
      Kallenberg.Internal.BrownianCalculus.isLocallyIntegrableMeasure_of_isCompensatorMeasure hf h1 _ hBm hb, h1.isCompensator _ hBm hb⟩
  obtain ⟨hp, hpi, hpc⟩ := key f hm fun z ↦ (le_abs_self _).trans (h z)
  obtain ⟨hn, hni, hnc⟩ := key (fun z ↦ -f z) hm.neg fun z ↦ (neg_le_abs _).trans (h z)
  have hξL : L ξ = _ := markedIntegral_eq_sub hc.source hm hb h
  have hνL : L ν = _ := markedIntegral_eq_sub hc.isMarkedRandomMeasure hm hb h
  have hcad {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) (ω : Ω) : IsCadlag fun t ↦ A t ω :=
    Kallenberg.Internal.PointProcesses.isCadlag_of_monotone_isRightContinuous (hA.mono ω) (hA.isRightContinuous ω)
  have hA : Adapted 𝓕 (L ξ) := by
    rw [hξL]
    exact fun t ↦ (hp.adapted t).sub (hn.adapted t)
  have hV : HasLocallyIntegrableVariation 𝓕 P (L ξ) := by
    rw [hξL]
    exact hasLocallyIntegrableVariation_sub hf hp hpi hn hni
  have hC : IsSignedCompensator 𝓕 P (L ξ) (L ν) := by
    rw [hξL, hνL]
    refine ⟨.of_forall fun ω ↦ (hcad hp ω).fun_sub (hcad hn ω),
      ⟨_, Kallenberg.Internal.Compensator.isStronglyPredictable_sub hpc.isPredictable hnc.isPredictable, .of_forall fun _ _ ↦ rfl⟩,
      .of_forall fun ω ↦ (hcad hpc.isIncreasingProcess ω).fun_sub (hcad hnc.isIncreasingProcess ω), .of_forall fun ω ↦ ?_,
      hasLocallyIntegrableVariation_sub hf hpc.isIncreasingProcess hpc.hasLocallyIntegrableLimit hnc.isIncreasingProcess
        hnc.hasLocallyIntegrableLimit, ?_⟩
    · rw [hpc.isIncreasingProcess.zero, hnc.isIncreasingProcess.zero, sub_zero]
    · have h1 := IsLocalMartingale.sub hf hpc.isLocalMartingale hnc.isLocalMartingale
        (.of_forall fun ω ↦ (hp.isRightContinuous ω).fun_sub (hpc.isIncreasingProcess.isRightContinuous ω))
        (.of_forall fun ω ↦ (hn.isRightContinuous ω).fun_sub (hnc.isIncreasingProcess.isRightContinuous ω))
      convert h1 using 1
      funext t ω
      ring
  refine ⟨hA, hV, hC, fun τ hτ ↦ ⟨?_, hasLocallyIntegrableVariation_stoppedProcess hV, isSignedCompensator_stoppedProcess hf hC hτ⟩, ?_⟩
  · exact (stronglyAdapted_stoppedProcess_of_rc hf (fun t ↦ (hA t).stronglyMeasurable)
      (hC.isCadlag.mono fun ω hω ↦ hω.isRightContinuous) hτ).adapted
  · rintro μ (rfl | rfl) ω t
    · exact pathJump_markedIntegral hc.source hm hb h ω t
    · exact pathJump_markedIntegral hc.isMarkedRandomMeasure hm hb h ω t

end Band

end Kallenberg.Internal.Semimartingales.ShellSums
