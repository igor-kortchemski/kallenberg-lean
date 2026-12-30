/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Compensator.Definitions
public import Kallenberg.Internal.PotentialTheory.ExcessivePathContinuity
-- `import all` for the private `ae_eval_zero_mem_bind`, `map_restrict_shift_eq_bind`
import all Kallenberg.Internal.PotentialTheory.ExcessivePathContinuity
import Kallenberg.Internal.PotentialTheory.DomainValues
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.PotentialTheory.SuperharmonicFunctions
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Martingale.Basic

/-! # Auxiliary results: Local submartingale under arbitrary initial laws

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExcessiveFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.InitialSlices

variable {d : ℕ}

/-- The positive process `t ↦ f(X_t)` killed at the exit from `D`. -/
private noncomputable def killedValue (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (t : ℝ≥0)
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : ℝ :=
  if (t : WithTop ℝ≥0) < domainExitTime D ω then valueInDomain D f t ω else 0

/-- The killed value is nonnegative. -/
private lemma killedValue_nonneg {D : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (t : ℝ≥0)
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : 0 ≤ killedValue D f t ω := by
  unfold killedValue
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- The killed value is adapted to the right-continuous path filtration. -/
private lemma adapted_killedValue
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) :
    Adapted (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (killedValue D f) := by
  intro t
  have hval := (adapted_valueInDomain_and_eq hD hf.measurable).1 t
  have hle : MeasurableSet[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous t]
      {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        domainExitTime D ω ≤ (t : WithTop ℝ≥0)} :=
    isStoppingTime_domainExitTime hD t
  have hset : MeasurableSet[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous t]
      {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        (t : WithTop ℝ≥0) < domainExitTime D ω} := by
    convert hle.compl using 1
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => not_le.mpr h, fun h => not_le.mp h⟩
  exact Measurable.ite hset hval measurable_const

/-- As an `ℝ≥0∞`-valued function, the killed value is the indicator of `D` applied at the current
position. -/
private lemma ennreal_ofReal_killedValue_eq {D : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hfin : ∀ x ∈ D, f x ≠ ∞) (t : ℝ≥0)
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    ENNReal.ofReal (killedValue D f t ω) =
      if (t : WithTop ℝ≥0) < domainExitTime D ω then D.indicator f (ω.1 t) else 0 := by
  unfold killedValue valueInDomain
  by_cases ht : (t : WithTop ℝ≥0) < domainExitTime D ω
  · simp only [ite_eq_left ht]
    by_cases hmem : ω.1 t ∈ D
    · rw [Set.indicator_of_mem hmem]
      exact ENNReal.ofReal_toReal (hfin _ hmem)
    · rw [Set.indicator_of_notMem hmem]
      simp
  · simp only [ite_eq_right ht]
    simp

/-- Starting Brownian motion at a point `x` of `D`, the integral of the `ℝ≥0∞`-valued killed value
at time `u` equals the killed transition of `f` at `u`. -/
private lemma lintegral_killedValue_eq_killedTransition
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hfin : ∀ x ∈ D, f x ≠ ∞)
    {u : ℝ≥0} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∫⁻ ξ, ENNReal.ofReal (killedValue D f u ξ) ∂Q x =
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) u f x := by
  let T : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ξ | (u : WithTop ℝ≥0) < domainExitTime D ξ}
  have hT : MeasurableSet T :=
    (measurable_domainExitTime hD) measurableSet_Ioi
  have h1 : ∫⁻ ξ, ENNReal.ofReal (killedValue D f u ξ) ∂Q x =
      ∫⁻ ξ, T.indicator (fun ξ => D.indicator f (ξ.1 u)) ξ ∂Q x := by
    apply lintegral_congr
    intro ξ
    rw [ennreal_ofReal_killedValue_eq hfin u ξ]
    by_cases h : (u : WithTop ℝ≥0) < domainExitTime D ξ
    · rw [ite_eq_left h]
      have hmem : ξ ∈ T := h
      rw [Set.indicator_of_mem hmem]
    · rw [ite_eq_right h]
      have hmem : ξ ∉ T := h
      rw [Set.indicator_of_notMem hmem]
  calc
    ∫⁻ ξ, ENNReal.ofReal (killedValue D f u ξ) ∂Q x
        = ∫⁻ ξ, T.indicator (fun ξ => D.indicator f (ξ.1 u)) ξ ∂Q x := h1
    _ = ∫⁻ ξ in T, D.indicator f (ξ.1 u) ∂Q x := lintegral_indicator hT _
    _ = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) u (D.indicator f) x := rfl
    _ = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) u f x :=
      (killedTransitionENNReal_indicator_eq_of_mem hQ hD f hx u).symm

/-- The killed value has nonincreasing set integrals against the killed Brownian law, for sets in
the time-`s` filtration. -/
private lemma setLIntegral_killedValue_le
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    (hfin : ∀ x ∈ D, f x ≠ ∞)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : μ Dᶜ = 0)
    {s t : ℝ≥0} (hst : s ≤ t)
    {B : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hB : MeasurableSet[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous s] B) :
    ∫⁻ ω in B, ENNReal.ofReal (killedValue D f t ω) ∂(μ.bind Q) ≤
      ∫⁻ ω in B, ENNReal.ofReal (killedValue D f s ω) ∂(μ.bind Q) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath E)) :=
    Filtration.pathRightCont Continuous
  let P : Measure (ContinuousPath E) := μ.bind Q
  let _ : IsMarkovKernel Q := (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  let _ : IsProbabilityMeasure P := by
    constructor
    simp only [P]
    rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    simp only [measure_univ, lintegral_const, mul_one]
  let A : Set (ContinuousPath E) := {ω | ω.1 0 ∈ D}
  have hA0 : MeasurableSet[F 0] A :=
    (Kallenberg.Internal.LocalTime.adapted_pathRightCont (E := E) 0) hD.measurableSet
  have hAs : MeasurableSet[F s] A := (F.mono bot_le) A hA0
  have hζ : IsStoppingTime F (domainExitTime D) := isStoppingTime_domainExitTime hD
  have hsζ_meas : MeasurableSet[F s] {ω | (s : WithTop ℝ≥0) < domainExitTime D ω} := by
    have hle : MeasurableSet[F s] {ω | domainExitTime D ω ≤ (s : WithTop ℝ≥0)} := hζ s
    convert hle.compl using 1
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => not_le.mpr h, fun h => not_le.mp h⟩
  let B' : Set (ContinuousPath E) := B ∩ {ω | (s : WithTop ℝ≥0) < domainExitTime D ω}
  let C : Set (ContinuousPath E) := B' ∩ A
  have hB' : MeasurableSet[F s] B' := hB.inter hsζ_meas
  have hC : MeasurableSet[F s] C := hB'.inter hAs
  have hC_meas : MeasurableSet C := (F.le s) C hC
  have hB_meas : MeasurableSet B := (F.le s) B hB
  have hB'_meas : MeasurableSet B' := (F.le s) B' hB'
  have hA_ae : ∀ᵐ ω ∂P, ω ∈ A := ae_eval_zero_mem_bind hQ hD hμ
  have hB'C : B' =ᵐ[P] C := by
    filter_upwards [hA_ae] with ω hω
    simp [C, hω]
  have hzero_diff_t : ∀ ω ∈ B \ B', ENNReal.ofReal (killedValue D f t ω) = 0 := by
    intro ω hω
    have hnot : ¬ (s : WithTop ℝ≥0) < domainExitTime D ω := fun hsζ => hω.2 ⟨hω.1, hsζ⟩
    have hζt : domainExitTime D ω ≤ (t : WithTop ℝ≥0) :=
      (le_of_not_gt hnot).trans (WithTop.coe_le_coe.2 hst)
    have hnot_t : ¬ (t : WithTop ℝ≥0) < domainExitTime D ω := not_lt.mpr hζt
    unfold killedValue
    rw [ite_eq_right hnot_t]
    simp
  have hzero_diff_s : ∀ ω ∈ B \ B', ENNReal.ofReal (killedValue D f s ω) = 0 := by
    intro ω hω
    have hnot : ¬ (s : WithTop ℝ≥0) < domainExitTime D ω := fun hsζ => hω.2 ⟨hω.1, hsζ⟩
    unfold killedValue
    rw [ite_eq_right hnot]
    simp
  have hB_to_B'_t : ∫⁻ ω in B, ENNReal.ofReal (killedValue D f t ω) ∂P =
      ∫⁻ ω in B', ENNReal.ofReal (killedValue D f t ω) ∂P := by
    rw [← lintegral_indicator hB_meas, ← lintegral_indicator hB'_meas]
    apply lintegral_congr
    intro ω
    by_cases hωB : ω ∈ B
    · by_cases hωB' : ω ∈ B'
      · simp [Set.indicator, hωB, hωB']
      · have hzero := hzero_diff_t ω ⟨hωB, hωB'⟩
        simp [Set.indicator, hωB, hωB', hzero]
    · have hωB' : ω ∉ B' := fun h => hωB h.1
      simp [Set.indicator, hωB, hωB']
  have hB_to_B'_s : ∫⁻ ω in B, ENNReal.ofReal (killedValue D f s ω) ∂P =
      ∫⁻ ω in B', ENNReal.ofReal (killedValue D f s ω) ∂P := by
    rw [← lintegral_indicator hB_meas, ← lintegral_indicator hB'_meas]
    apply lintegral_congr
    intro ω
    by_cases hωB : ω ∈ B
    · by_cases hωB' : ω ∈ B'
      · simp [Set.indicator, hωB, hωB']
      · have hzero := hzero_diff_s ω ⟨hωB, hωB'⟩
        simp [Set.indicator, hωB, hωB', hzero]
    · have hωB' : ω ∉ B' := fun h => hωB h.1
      simp [Set.indicator, hωB, hωB']
  have hB'_to_C_t : ∫⁻ ω in B', ENNReal.ofReal (killedValue D f t ω) ∂P =
      ∫⁻ ω in C, ENNReal.ofReal (killedValue D f t ω) ∂P := setLIntegral_congr hB'C
  have hB'_to_C_s : ∫⁻ ω in B', ENNReal.ofReal (killedValue D f s ω) ∂P =
      ∫⁻ ω in C, ENNReal.ofReal (killedValue D f s ω) ∂P := setLIntegral_congr hB'C
  have hmem_s : ∀ ω ∈ C, ω.1 s ∈ D := by
    intro ω hω
    have hωA : ω.1 0 ∈ D := hω.2
    have hsζ : (s : WithTop ℝ≥0) < domainExitTime D ω := hω.1.2
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with hs0 | hs0
    · rwa [← hs0]
    · exact domainExitTime_mem_of_lt ω hs0 hsζ
  have hSs_eq : ∀ ω ∈ C, ENNReal.ofReal (killedValue D f s ω) = f (ω.1 s) := by
    intro ω hω
    have hsζ : (s : WithTop ℝ≥0) < domainExitTime D ω := hω.1.2
    have hval : killedValue D f s ω = (f (ω.1 s)).toReal := by
      unfold killedValue valueInDomain
      rw [ite_eq_left hsζ]
      exact congrArg ENNReal.toReal (Set.indicator_of_mem (hmem_s ω hω) f)
    rw [hval]
    exact ENNReal.ofReal_toReal (hfin (ω.1 s) (hmem_s ω hω))
  have hshift_val : ∀ ω ∈ C, killedValue D f t ω = killedValue D f (t - s) (ω.shift s) := by
    intro ω hω
    have hsζ : (s : WithTop ℝ≥0) < domainExitTime D ω := hω.1.2
    have hζeq : domainExitTime D ω =
        (s : WithTop ℝ≥0) + domainExitTime D (ω.shift s) :=
      (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift s ω hsζ
    have hus : (t - s) + s = t := tsub_add_cancel_of_le hst
    have hiff : (t : WithTop ℝ≥0) < domainExitTime D ω ↔
        ((t - s : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D (ω.shift s) := by
      calc
        (t : WithTop ℝ≥0) < domainExitTime D ω ↔
            ((t - s : ℝ≥0) : WithTop ℝ≥0) + (s : WithTop ℝ≥0) <
              (s : WithTop ℝ≥0) + domainExitTime D (ω.shift s) := by
              rw [← WithTop.coe_add, hus, hζeq]
        _ ↔ ((t - s : ℝ≥0) : WithTop ℝ≥0) + (s : WithTop ℝ≥0) <
              domainExitTime D (ω.shift s) + (s : WithTop ℝ≥0) := by
              rw [add_comm (s : WithTop ℝ≥0)]
        _ ↔ ((t - s : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D (ω.shift s) :=
              WithTop.add_lt_add_iff_right WithTop.coe_ne_top
    unfold killedValue
    by_cases ht : (t : WithTop ℝ≥0) < domainExitTime D ω
    · have hu : ((t - s : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D (ω.shift s) := hiff.mp ht
      rw [ite_eq_left ht, ite_eq_left hu]
      unfold valueInDomain
      have hval : (ω.shift s).1 (t - s) = ω.1 t := by
        change ω.1 ((t - s) + s) = ω.1 t
        rw [hus]
      rw [hval]
    · have hu : ¬ ((t - s : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D (ω.shift s) := fun h => ht (hiff.mpr h)
      rw [ite_eq_right ht, ite_eq_right hu]
  let ν : Measure E := (P.restrict C).map (fun ω : ContinuousPath E => ω.1 s)
  have hνD : ν Dᶜ = 0 := by
    have hev : Measurable (fun ω : ContinuousPath E => ω.1 s) :=
      Kallenberg.Internal.LocalTime.measurable_continuousPath_eval s
    rw [Measure.map_apply hev hD.measurableSet.compl,
      Measure.restrict_apply (hD.measurableSet.compl.preimage hev)]
    have hempty : (fun ω : ContinuousPath E => ω.1 s) ⁻¹' Dᶜ ∩ C = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hωnot, hωC⟩
      exact hωnot (hmem_s ω hωC)
    rw [hempty, measure_empty]
  have hS_meas : ∀ u : ℝ≥0, Measurable (killedValue D f u) :=
    fun u => (adapted_killedValue hD hf).measurable
  have hind_meas : Measurable (D.indicator f) :=
    measurable_indicator_of_measurable_domRestrict hD.measurableSet hf.measurable
  have hinner : ∀ᵐ x ∂ν, (∫⁻ ξ, ENNReal.ofReal (killedValue D f (t - s) ξ) ∂Q x) ≤
      D.indicator f x := by
    have hxD : ∀ᵐ x ∂ν, x ∈ D := by
      rw [ae_iff]
      have hset : {x : EuclideanSpace ℝ (Fin d) | ¬ x ∈ D} = Dᶜ := by
        ext x
        simp
      rw [hset]
      exact hνD
    filter_upwards [hxD] with x hx
    rw [lintegral_killedValue_eq_killedTransition hQ hD hfin hx]
    simpa [Set.indicator_of_mem hx] using hf.le (t - s) x hx
  have hshift_meas : Measurable (fun ω : ContinuousPath E => ω.shift s) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_shift measurable_const
  have heval_meas : Measurable (fun ω : ContinuousPath E => ω.1 s) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval s
  calc
    ∫⁻ ω in B, ENNReal.ofReal (killedValue D f t ω) ∂P
        = ∫⁻ ω in C, ENNReal.ofReal (killedValue D f t ω) ∂P := by
            rw [hB_to_B'_t, hB'_to_C_t]
    _ = ∫⁻ ω in C, ENNReal.ofReal (killedValue D f (t - s) (ω.shift s)) ∂P :=
          setLIntegral_congr_fun hC_meas (fun ω hω => by rw [hshift_val ω hω])
    _ = ∫⁻ ω, ENNReal.ofReal (killedValue D f (t - s) (ω.shift s)) ∂(P.restrict C) := rfl
    _ = ∫⁻ ξ, ENNReal.ofReal (killedValue D f (t - s) ξ)
          ∂((P.restrict C).map (fun ω : ContinuousPath E => ω.shift s)) := by
          exact (lintegral_map ((hS_meas (t - s)).ennreal_ofReal) hshift_meas).symm
    _ = ∫⁻ ξ, ENNReal.ofReal (killedValue D f (t - s) ξ) ∂(ν.bind Q) := by
          rw [map_restrict_shift_eq_bind hQ μ s hC]
    _ = ∫⁻ x, ∫⁻ ξ, ENNReal.ofReal (killedValue D f (t - s) ξ) ∂Q x ∂ν := by
          rw [Measure.lintegral_bind Q.aemeasurable
            ((hS_meas (t - s)).ennreal_ofReal).aemeasurable]
    _ ≤ ∫⁻ x, D.indicator f x ∂ν := lintegral_mono_ae hinner
    _ = ∫⁻ ω, D.indicator f (ω.1 s) ∂(P.restrict C) := by
          exact lintegral_map hind_meas heval_meas
    _ = ∫⁻ ω in C, D.indicator f (ω.1 s) ∂P := rfl
    _ = ∫⁻ ω in C, ENNReal.ofReal (killedValue D f s ω) ∂P := by
          apply setLIntegral_congr_fun hC_meas
          intro ω hω
          change D.indicator f (ω.1 s) = ENNReal.ofReal (killedValue D f s ω)
          rw [Set.indicator_of_mem (hmem_s ω hω), ← hSs_eq ω hω]
    _ = ∫⁻ ω in B, ENNReal.ofReal (killedValue D f s ω) ∂P := by
          rw [hB_to_B'_s, hB'_to_C_s]

/-- The stopping time equal to `⊤` where the initial killed value is at most `n` and to `0`
otherwise. -/
private noncomputable def sliceStop (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (n : ℕ)
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : WithTop ℝ≥0 :=
  if killedValue D f 0 ω ≤ (n : ℝ) then ⊤ else 0

/-- The difference between the initial and current killed values, localized to the event where
the initial killed value is at most `n`. -/
private noncomputable def sliceDiff (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (n : ℕ) (t : ℝ≥0)
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : ℝ :=
  if killedValue D f 0 ω ≤ (n : ℝ) then killedValue D f 0 ω - killedValue D f t ω else 0

/-- The stopped and centered negative killed value is the localized difference of the killed
values. -/
private lemma stoppedProcess_neg_killedValue_sub_eq
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (n : ℕ) (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    stoppedProcess (fun t ω => -killedValue D f t ω) (sliceStop D f n) t ω
        - (-killedValue D f 0 ω) = sliceDiff D f n t ω := by
  by_cases h : killedValue D f 0 ω ≤ (n : ℝ)
  · have hτ : sliceStop D f n ω = ⊤ := by
      unfold sliceStop
      rw [ite_eq_left h]
    have hstop : stoppedProcess (fun t ω => -killedValue D f t ω) (sliceStop D f n) t ω =
        -killedValue D f t ω := by
      change -killedValue D f (min ((t : WithTop ℝ≥0)) (sliceStop D f n ω)).untopA ω =
        -killedValue D f t ω
      rw [hτ, min_eq_left le_top]
      rfl
    rw [hstop]
    simp [sliceDiff, h]
    ring
  · have hτ : sliceStop D f n ω = 0 := by
      unfold sliceStop
      rw [ite_eq_right h]
    have hmin0 : min ((t : WithTop ℝ≥0)) (0 : WithTop ℝ≥0) = 0 := by
      rw [← WithTop.coe_zero, ← WithTop.coe_min]
      simp
    have hstop : stoppedProcess (fun t ω => -killedValue D f t ω) (sliceStop D f n) t ω =
        -killedValue D f 0 ω := by
      change -killedValue D f (min ((t : WithTop ℝ≥0)) (sliceStop D f n ω)).untopA ω =
        -killedValue D f 0 ω
      rw [hτ, hmin0]
      rfl
    rw [hstop]
    simp [sliceDiff, h]

/-- The localized difference of the killed values is the difference of the corresponding
indicator functions. -/
private lemma sliceDiff_eq_indicator_sub
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (n : ℕ) (t : ℝ≥0) :
    sliceDiff D f n t =
      ({ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          killedValue D f 0 ω ≤ (n : ℝ)}.indicator (killedValue D f 0)) -
        ({ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          killedValue D f 0 ω ≤ (n : ℝ)}.indicator (killedValue D f t)) := by
  funext ω
  simp only [Pi.sub_apply]
  let Bn : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | killedValue D f 0 ω ≤ (n : ℝ)}
  by_cases h : ω ∈ Bn
  · have hle : killedValue D f 0 ω ≤ (n : ℝ) := h
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    simp [sliceDiff, hle]
  · have hgt : ¬ killedValue D f 0 ω ≤ (n : ℝ) := h
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    simp [sliceDiff, hgt]

/-- The stopping times `sliceStop D f n` form a localizing sequence. -/
private lemma isLocalizingSequence_sliceStop
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    {P : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} :
    IsLocalizingSequence (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous)
      (sliceStop D f) P := by
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath (EuclideanSpace ℝ (Fin d)))) :=
    Filtration.pathRightCont Continuous
  have hS0 : Measurable[F 0] (killedValue D f 0) := (adapted_killedValue hD hf) 0
  have hBn0 (n : ℕ) : MeasurableSet[F 0] {ω | killedValue D f 0 ω ≤ (n : ℝ)} :=
    hS0 measurableSet_Iic
  refine { isStoppingTime := ?_, tendsto_top := ?_, mono := ?_ }
  · intro n a
    have hset : {ω | sliceStop D f n ω ≤ (a : WithTop ℝ≥0)} =
        {ω | killedValue D f 0 ω ≤ (n : ℝ)}ᶜ := by
      ext ω
      change (sliceStop D f n ω ≤ (a : WithTop ℝ≥0)) ↔ ¬ (killedValue D f 0 ω ≤ (n : ℝ))
      by_cases h : killedValue D f 0 ω ≤ (n : ℝ)
      · have hτ : sliceStop D f n ω = ⊤ := by
          unfold sliceStop
          rw [ite_eq_left h]
        rw [hτ]
        constructor
        · intro hle _
          exact (not_le_of_gt (WithTop.coe_lt_top a)) hle
        · intro hnotP
          exact (hnotP h).elim
      · have hτ : sliceStop D f n ω = 0 := by
          unfold sliceStop
          rw [ite_eq_right h]
        rw [hτ]
        exact ⟨fun _ => h, fun _ => bot_le⟩
    rw [hset]
    exact ((F.mono (bot_le : (0 : ℝ≥0) ≤ a)) _ (hBn0 n)).compl
  · apply ae_of_all
    intro ω
    obtain ⟨N, hN⟩ := exists_nat_ge (killedValue D f 0 ω)
    apply tendsto_atTop_of_eventually_const (i₀ := N)
    intro n hn
    have hle : killedValue D f 0 ω ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    simp [sliceStop, hle]
  · apply ae_of_all
    intro ω m n hmn
    by_cases hm : killedValue D f 0 ω ≤ (m : ℝ)
    · have hn : killedValue D f 0 ω ≤ (n : ℝ) := hm.trans (Nat.cast_le.mpr hmn)
      simp [sliceStop, hm, hn]
    · simp [sliceStop, hm]

/-- The indicator of the event `{killedValue D f 0 ≤ n}`, multiplied by the killed value at time
`t`, is integrable. -/
private lemma integrable_indicator_killedValue
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    (hfin : ∀ x ∈ D, f x ≠ ∞)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : μ Dᶜ = 0)
    (n : ℕ) (t : ℝ≥0) :
    Integrable ({ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      killedValue D f 0 ω ≤ (n : ℝ)}.indicator (killedValue D f t)) (μ.bind Q) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath E)) :=
    Filtration.pathRightCont Continuous
  let P : Measure (ContinuousPath E) := μ.bind Q
  let _ : IsMarkovKernel Q := (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  let _ : IsProbabilityMeasure P := by
    constructor
    simp only [P]
    rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    simp only [measure_univ, lintegral_const, mul_one]
  let Bn : Set (ContinuousPath E) := {ω | killedValue D f 0 ω ≤ (n : ℝ)}
  have hS_meas : ∀ u : ℝ≥0, Measurable (killedValue D f u) :=
    fun u => (adapted_killedValue hD hf).measurable
  have hBn0 : MeasurableSet[F 0] Bn := (adapted_killedValue hD hf) 0 measurableSet_Iic
  have hBn_meas : MeasurableSet Bn := (F.le 0) Bn hBn0
  have hint0 : Integrable (Bn.indicator (killedValue D f 0)) P := by
    refine Integrable.of_bound ?_ (n : ℝ) ?_
    · exact ((hS_meas 0).indicator hBn_meas).aestronglyMeasurable
    · apply Eventually.of_forall
      intro ω
      by_cases hω : ω ∈ Bn
      · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (killedValue_nonneg 0 ω)]
        exact hω
      · rw [Set.indicator_of_notMem hω, norm_zero]
        exact Nat.cast_nonneg n
  have hSt_int : Integrable (Bn.indicator (killedValue D f t)) P := by
    rw [integrable_indicator_iff hBn_meas]
    have hAE : AEStronglyMeasurable (killedValue D f t) (P.restrict Bn) :=
      (hS_meas t).aestronglyMeasurable.mono_measure Measure.restrict_le_self
    refine ⟨hAE, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (killedValue_nonneg t))]
    have hle := setLIntegral_killedValue_le hQ hD hf hfin hμ (s := 0) (t := t) (bot_le : (0 : ℝ≥0) ≤ t) hBn0
    have hRHS : ∫⁻ ω in Bn, ENNReal.ofReal (killedValue D f 0 ω) ∂P =
        ∫⁻ ω, ENNReal.ofReal (Bn.indicator (killedValue D f 0) ω) ∂P := by
      rw [← lintegral_indicator hBn_meas]
      apply lintegral_congr
      intro ω
      by_cases hω : ω ∈ Bn <;> simp [Set.indicator, hω]
    have hfin_rhs : ∫⁻ ω, ENNReal.ofReal (Bn.indicator (killedValue D f 0) ω) ∂P < ∞ :=
      hint0.lintegral_lt_top
    rw [hRHS] at hle
    exact lt_of_le_of_lt (by simpa [P, Bn] using hle) hfin_rhs
  simpa [P, Bn] using hSt_int

/-- The localized difference of the killed values is integrable. -/
private lemma integrable_sliceDiff
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    (hfin : ∀ x ∈ D, f x ≠ ∞)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : μ Dᶜ = 0)
    (n : ℕ) (t : ℝ≥0) :
    Integrable (sliceDiff D f n t) (μ.bind Q) := by
  let Bn : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | killedValue D f 0 ω ≤ (n : ℝ)}
  have h0 : Integrable (Bn.indicator (killedValue D f 0)) (μ.bind Q) := by
    simpa [Bn] using integrable_indicator_killedValue hQ hD hf hfin hμ n 0
  have ht : Integrable (Bn.indicator (killedValue D f t)) (μ.bind Q) := by
    simpa [Bn] using integrable_indicator_killedValue hQ hD hf hfin hμ n t
  have hEq : sliceDiff D f n t =
      Bn.indicator (killedValue D f 0) - Bn.indicator (killedValue D f t) := by
    funext ω
    simp only [Pi.sub_apply]
    by_cases hω : ω ∈ Bn
    · have hle : killedValue D f 0 ω ≤ (n : ℝ) := hω
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      simp [sliceDiff, hle]
    · have hgt : ¬ killedValue D f 0 ω ≤ (n : ℝ) := hω
      rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
      simp [sliceDiff, hgt]
  rw [hEq]
  exact h0.sub ht

/-- The localized differences of the killed values are strongly adapted. -/
private lemma stronglyAdapted_sliceDiff
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) (n : ℕ) :
    StronglyAdapted (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous)
      (sliceDiff D f n) := by
  intro t
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath (EuclideanSpace ℝ (Fin d)))) :=
    Filtration.pathRightCont Continuous
  have hS0_t : Measurable[F t] (killedValue D f 0) :=
    (adapted_killedValue hD hf).measurable_le (bot_le : (0 : ℝ≥0) ≤ t)
  have hSt_t : Measurable[F t] (killedValue D f t) := (adapted_killedValue hD hf) t
  have hBn_t : MeasurableSet[F t] {ω | killedValue D f 0 ω ≤ (n : ℝ)} :=
    hS0_t measurableSet_Iic
  have hmeas : Measurable[F t] (sliceDiff D f n t) :=
    Measurable.ite hBn_t (hS0_t.sub hSt_t) measurable_const
  exact hmeas.stronglyMeasurable

/-- The set integrals of the localized differences of the killed values are nondecreasing in
time. -/
private lemma setIntegral_sliceDiff_le
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    (hfin : ∀ x ∈ D, f x ≠ ∞)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : μ Dᶜ = 0)
    (n : ℕ) {i j : ℝ≥0} (hij : i ≤ j)
    {s : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hs : MeasurableSet[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous i] s) :
    ∫ ω in s, sliceDiff D f n i ω ∂(μ.bind Q) ≤
      ∫ ω in s, sliceDiff D f n j ω ∂(μ.bind Q) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath E)) :=
    Filtration.pathRightCont Continuous
  let P : Measure (ContinuousPath E) := μ.bind Q
  let _ : IsMarkovKernel Q := (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  let _ : IsProbabilityMeasure P := by
    constructor
    simp only [P]
    rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    simp only [measure_univ, lintegral_const, mul_one]
  let Bn : Set (ContinuousPath E) := {ω | killedValue D f 0 ω ≤ (n : ℝ)}
  have hS0 : Measurable[F 0] (killedValue D f 0) := (adapted_killedValue hD hf) 0
  have hBn0 : MeasurableSet[F 0] Bn := hS0 measurableSet_Iic
  have hBn_i : MeasurableSet[F i] Bn := (F.mono (bot_le : (0 : ℝ≥0) ≤ i)) Bn hBn0
  have hBn_meas : MeasurableSet Bn := (F.le 0) Bn hBn0
  have hs_meas : MeasurableSet s := (F.le i) s hs
  have hsi : MeasurableSet[F i] (s ∩ Bn) := hs.inter hBn_i
  have hint0 : Integrable (Bn.indicator (killedValue D f 0)) P := by
    simpa [P, Bn] using integrable_indicator_killedValue hQ hD hf hfin hμ n 0
  have hint_i : Integrable (Bn.indicator (killedValue D f i)) P := by
    simpa [P, Bn] using integrable_indicator_killedValue hQ hD hf hfin hμ n i
  have hint_j : Integrable (Bn.indicator (killedValue D f j)) P := by
    simpa [P, Bn] using integrable_indicator_killedValue hQ hD hf hfin hμ n j
  have hreal : ∫ ω in s ∩ Bn, killedValue D f j ω ∂P ≤
      ∫ ω in s ∩ Bn, killedValue D f i ω ∂P := by
    have hLinteq := setLIntegral_killedValue_le hQ hD hf hfin hμ hij hsi
    have hInt_i : IntegrableOn (killedValue D f i) (s ∩ Bn) P :=
      ((integrable_indicator_iff hBn_meas).1 hint_i).mono_set Set.inter_subset_right
    have hInt_j : IntegrableOn (killedValue D f j) (s ∩ Bn) P :=
      ((integrable_indicator_iff hBn_meas).1 hint_j).mono_set Set.inter_subset_right
    have hL_i : ENNReal.ofReal (∫ ω in s ∩ Bn, killedValue D f i ω ∂P) =
        ∫⁻ ω in s ∩ Bn, ENNReal.ofReal (killedValue D f i ω) ∂P :=
      ofReal_integral_eq_lintegral_ofReal (μ := P.restrict (s ∩ Bn)) hInt_i
        (Eventually.of_forall (killedValue_nonneg i))
    have hL_j : ENNReal.ofReal (∫ ω in s ∩ Bn, killedValue D f j ω ∂P) =
        ∫⁻ ω in s ∩ Bn, ENNReal.ofReal (killedValue D f j ω) ∂P :=
      ofReal_integral_eq_lintegral_ofReal (μ := P.restrict (s ∩ Bn)) hInt_j
        (Eventually.of_forall (killedValue_nonneg j))
    have hle : ENNReal.ofReal (∫ ω in s ∩ Bn, killedValue D f j ω ∂P) ≤
        ENNReal.ofReal (∫ ω in s ∩ Bn, killedValue D f i ω ∂P) := by
      rw [hL_j, hL_i]
      simpa [P, Bn] using hLinteq
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg_of_ae
      (Eventually.of_forall (killedValue_nonneg i)))).mp hle
  have hsub_i : ∫ ω in s, sliceDiff D f n i ω ∂P =
      (∫ ω in s ∩ Bn, killedValue D f 0 ω ∂P) -
        ∫ ω in s ∩ Bn, killedValue D f i ω ∂P := by
    have hEq : sliceDiff D f n i =
        Bn.indicator (killedValue D f 0) - Bn.indicator (killedValue D f i) := by
      simpa [Bn] using sliceDiff_eq_indicator_sub (D := D) (f := f) n i
    rw [hEq]
    simp only [Pi.sub_apply]
    rw [integral_sub hint0.integrableOn hint_i.integrableOn]
    rw [setIntegral_indicator hBn_meas, setIntegral_indicator hBn_meas]
  have hsub_j : ∫ ω in s, sliceDiff D f n j ω ∂P =
      (∫ ω in s ∩ Bn, killedValue D f 0 ω ∂P) -
        ∫ ω in s ∩ Bn, killedValue D f j ω ∂P := by
    have hEq : sliceDiff D f n j =
        Bn.indicator (killedValue D f 0) - Bn.indicator (killedValue D f j) := by
      simpa [Bn] using sliceDiff_eq_indicator_sub (D := D) (f := f) n j
    rw [hEq]
    simp only [Pi.sub_apply]
    rw [integral_sub hint0.integrableOn hint_j.integrableOn]
    rw [setIntegral_indicator hBn_meas, setIntegral_indicator hBn_meas]
  change ∫ ω in s, sliceDiff D f n i ω ∂P ≤ ∫ ω in s, sliceDiff D f n j ω ∂P
  rw [hsub_i, hsub_j]
  linarith [hreal]

/-- The value in the domain is almost surely continuous before the exit time. -/
private lemma ae_continuousOn_valueInDomain
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    (hfin : ∀ x ∈ D, f x ≠ ∞)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : μ Dᶜ = 0) :
    ∀ᵐ ω ∂(μ.bind Q), ContinuousOn (fun t : ℝ≥0 => valueInDomain D f t ω)
      {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
  have hcont_f := (ae_continuousOn_comp_of_isExcessiveOn hQ hD hf).2 μ hμ
  have hω0 := ae_eval_zero_mem_bind hQ hD hμ
  filter_upwards [hcont_f, hω0] with ω hcontω hω0mem
  have hmem_D : ∀ t ∈ {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω},
      ω.1 t ∈ D := by
    intro t ht
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | ht0
    · rwa [← ht0]
    · exact domainExitTime_mem_of_lt ω ht0 ht
  have hcont_toReal : ContinuousOn (fun t : ℝ≥0 => (f (ω.1 t)).toReal)
      {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
    intro t ht
    have hFcont : ContinuousWithinAt (fun s : ℝ≥0 => f (ω.1 s))
        {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime D ω} t := hcontω t ht
    have hfin_t : f (ω.1 t) ≠ ∞ := hfin (ω.1 t) (hmem_D t ht)
    exact (ENNReal.continuousAt_toReal hfin_t).comp_continuousWithinAt (f := fun s : ℝ≥0 => f (ω.1 s)) hFcont
  have heq : Set.EqOn (fun t : ℝ≥0 => valueInDomain D f t ω)
      (fun t : ℝ≥0 => (f (ω.1 t)).toReal)
      {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
    intro t ht
    exact (adapted_valueInDomain_and_eq hD hf.measurable).2 ω hω0mem t ht
  exact hcont_toReal.congr heq

/-- The negative killed process is almost surely right-continuous. -/
private lemma ae_isRightContinuous_neg_valueInDomain
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {P : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 => valueInDomain D f t ω)
      {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}) :
    ∀ᵐ ω ∂P, IsRightContinuous
      (fun t : ℝ≥0 => if (t : WithTop ℝ≥0) < domainExitTime D ω then
        -valueInDomain D f t ω else 0) := by
  filter_upwards [hcont] with ω hcontω
  intro a
  by_cases ha : (a : WithTop ℝ≥0) < domainExitTime D ω
  · have hneigh : {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} ∈ 𝓝 a := by
      by_cases htop : domainExitTime D ω = ⊤
      · have hset : {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} = Set.univ := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          rw [htop]
          exact WithTop.coe_lt_top t
        rw [hset]
        exact Filter.univ_mem
      · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp htop
        have hab : a < b := by
          have hlt : (a : WithTop ℝ≥0) < (b : WithTop ℝ≥0) := by simpa [hb] using ha
          exact WithTop.coe_lt_coe.mp hlt
        have hset : {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} = Set.Iio b := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_Iio]
          rw [← hb]
          exact WithTop.coe_lt_coe
        rw [hset]
        exact isOpen_Iio.mem_nhds hab
    have hcont_at : ContinuousAt (fun t : ℝ≥0 => valueInDomain D f t ω) a :=
      hcontω.continuousAt hneigh
    have hcont_neg_at : ContinuousAt (fun t : ℝ≥0 => -valueInDomain D f t ω) a :=
      hcont_at.neg
    have heq : (fun t : ℝ≥0 => if (t : WithTop ℝ≥0) < domainExitTime D ω then
          -valueInDomain D f t ω else 0) =ᶠ[𝓝 a]
        (fun t : ℝ≥0 => -valueInDomain D f t ω) := by
      filter_upwards [hneigh] with t ht
      rw [ite_eq_left ht]
    exact (hcont_neg_at.congr_of_eventuallyEq heq).continuousWithinAt
  · have hle : domainExitTime D ω ≤ (a : WithTop ℝ≥0) := le_of_not_gt ha
    have hconst : ∀ᶠ t : ℝ≥0 in 𝓝[Set.Ioi a] a,
        (if (t : WithTop ℝ≥0) < domainExitTime D ω then -valueInDomain D f t ω else 0) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hat : (a : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr ht
      have hnot : ¬ (t : WithTop ℝ≥0) < domainExitTime D ω :=
        not_lt.mpr (le_trans hle hat.le)
      rw [ite_eq_right hnot]
    have hzero : (if (a : WithTop ℝ≥0) < domainExitTime D ω then
        -valueInDomain D f a ω else 0) = 0 := by
      rw [ite_eq_right ha]
    change Tendsto (fun t : ℝ≥0 => if (t : WithTop ℝ≥0) < domainExitTime D ω then
      -valueInDomain D f t ω else 0) (𝓝[Set.Ioi a] a) (𝓝 ((fun t : ℝ≥0 =>
        if (t : WithTop ℝ≥0) < domainExitTime D ω then -valueInDomain D f t ω else 0) a))
    rw [show (fun t : ℝ≥0 => if (t : WithTop ℝ≥0) < domainExitTime D ω then
      -valueInDomain D f t ω else 0) a = 0 from hzero]
    exact tendsto_const_nhds.congr' (hconst.mono fun t ht => ht.symm)

/-- Step for [kallenberg2021], Theorem 34.29: for an excessive function `f` finite on an open set
`D` and an initial probability `μ` supported on `D`, the negative killed process `-f(X_t)`
is a local submartingale, continuous before the exit, and almost surely right-continuous. -/
theorem isLocalSubmartingale_neg_and_continuousOn_of_measure_compl_eq_zero
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    (hfin : ∀ x ∈ D, f x ≠ ∞)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμ : μ Dᶜ = 0) :
    IsLocalSubmartingale (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous)
        (μ.bind Q)
        (fun t ω => if (t : WithTop ℝ≥0) < domainExitTime D ω then
          -valueInDomain D f t ω else 0) ∧
      (∀ᵐ ω ∂μ.bind Q, ContinuousOn (fun t : ℝ≥0 => valueInDomain D f t ω)
        {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}) ∧
      ∀ᵐ ω ∂μ.bind Q, IsRightContinuous
        (fun t : ℝ≥0 => if (t : WithTop ℝ≥0) < domainExitTime D ω then
          -valueInDomain D f t ω else 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath E)) :=
    Filtration.pathRightCont Continuous
  let P : Measure (ContinuousPath E) := μ.bind Q
  let _ : IsMarkovKernel Q := (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  let _ : IsProbabilityMeasure P := by
    constructor
    simp only [P]
    rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    simp only [measure_univ, lintegral_const, mul_one]
  let X : ℝ≥0 → ContinuousPath E → ℝ := fun t ω => -killedValue D f t ω
  have hX_eq : (fun (t : ℝ≥0) (ω : ContinuousPath E) =>
      if (t : WithTop ℝ≥0) < domainExitTime D ω then -valueInDomain D f t ω else 0) = X := by
    funext t ω
    by_cases ht : (t : WithTop ℝ≥0) < domainExitTime D ω
    · have hkv : killedValue D f t ω = valueInDomain D f t ω := by
        unfold killedValue
        rw [ite_eq_left ht]
      change (if (t : WithTop ℝ≥0) < domainExitTime D ω then
        -valueInDomain D f t ω else 0) = -killedValue D f t ω
      rw [hkv, ite_eq_left ht]
    · have hkv : killedValue D f t ω = 0 := by
        unfold killedValue
        rw [ite_eq_right ht]
      change (if (t : WithTop ℝ≥0) < domainExitTime D ω then
        -valueInDomain D f t ω else 0) = -killedValue D f t ω
      rw [hkv, ite_eq_right ht]
      simp
  have hcont := ae_continuousOn_valueInDomain hQ hD hf hfin hμ
  have hrc := ae_isRightContinuous_neg_valueInDomain hcont
  refine ⟨?_, ?_, ?_⟩
  · rw [hX_eq]
    change IsLocalSubmartingale F P X
    refine ⟨?_, sliceStop D f, isLocalizingSequence_sliceStop hD hf (P := P), ?_⟩
    · intro t
      exact ((adapted_killedValue hD hf) t).neg
    · intro n
      have hEqFun : (fun t ω => stoppedProcess X (sliceStop D f n) t ω - X 0 ω) =
          sliceDiff D f n := by
        funext t ω
        simpa [X] using stoppedProcess_neg_killedValue_sub_eq (D := D) (f := f) n t ω
      rw [hEqFun]
      change Submartingale (sliceDiff D f n) F P
      exact submartingale_of_setIntegral_le
        (stronglyAdapted_sliceDiff hD hf n)
        (fun t => integrable_sliceDiff hQ hD hf hfin hμ n t)
        (fun i j hij s hs => setIntegral_sliceDiff_le hQ hD hf hfin hμ n hij hs)
  · exact hcont
  · exact hrc

end Kallenberg.Internal.PotentialTheory.InitialSlices
