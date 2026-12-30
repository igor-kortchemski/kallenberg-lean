/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium

import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.Exchangeability.SecondMomentTightness
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.BrownianTimeReversal
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Trim

/-! # Auxiliary results: Reversal of an interior segment

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.LastExitReversal`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.PotentialTheory

namespace SegmentFlip

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The Markov property at a fixed time for a nonnegative weight measurable at time `t` and a
nonnegative future test: `∫ w (J ∘ θ_t) dP_x = ∫ w (∫ J dP_{X_t}) dP_x`. -/
theorem mark (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0)
    {w J : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hw : Measurable[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous t] w)
    (hj : Measurable J) :
    (∫⁻ ω, w ω * J (ContinuousPath.shift t ω) ∂Q x) =
      ∫⁻ ω, w ω * ∫⁻ v, J v ∂Q (ω.1 t) ∂Q x := by
  have hT : Kallenberg.Internal.LocalTime.IsTranslationFamily Q :=
    Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  obtain ⟨hτ, hτeq⟩ := Kallenberg.Internal.Martingale.ambientSpace_const
    (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) t
  have hJm : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      J (ContinuousPath.shift t ω) :=
    hj.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_shift measurable_const)
  have hcond := hT.condLExp_shift x hτ hj
  have hcond' : ∀ᵐ ω ∂Q x,
      ((Q x)⁻[fun ω ↦ J (ContinuousPath.shift t ω) |
        Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous t]) ω =
        ∫⁻ v, J v ∂Q (ω.1 t) := by
    filter_upwards [hcond] with ω hω
    have hne : (fun _ : ContinuousPath (EuclideanSpace ℝ (Fin d)) => (t : WithTop ℝ≥0)) ω ≠ ⊤ :=
      WithTop.coe_ne_top
    have h := hω hne
    rw [hτeq] at h
    have hInd : ({ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          (fun _ : ContinuousPath (EuclideanSpace ℝ (Fin d)) => (t : WithTop ℝ≥0)) ω ≠ ⊤}.indicator
        (fun ω => J (ContinuousPath.shift (((fun _ : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
          (t : WithTop ℝ≥0)) ω).untopD 0) ω))) =
        fun ω => J (ContinuousPath.shift t ω) := by
      funext ω
      rw [Set.indicator_of_mem (show ω ∈ {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          (fun _ : ContinuousPath (EuclideanSpace ℝ (Fin d)) => (t : WithTop ℝ≥0)) ω ≠ ⊤} from
        WithTop.coe_ne_top)]
      rw [WithTop.untopD_coe]
    rw [hInd] at h
    rw [WithTop.untopD_coe] at h
    exact h
  have hle : Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous t ≤
      (inferInstance : MeasurableSpace (ContinuousPath (EuclideanSpace ℝ (Fin d)))) := by
    rw [← hτeq]
    exact fun _ h => h.1
  have hQx : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
  have hmul := Kallenberg.Internal.Exchangeability.lintegral_mul_condLExp
    (Ω := ContinuousPath (EuclideanSpace ℝ (Fin d)))
    (m := (inferInstance : MeasurableSpace (ContinuousPath (EuclideanSpace ℝ (Fin d)))))
    (𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous t)
    hle (Q x) hJm hw
  rw [hmul.symm]
  apply lintegral_congr_ae
  filter_upwards [hcond'] with ω hω
  rw [hω]

/-- Combine an outer integral restricted to `D` and a kernel expectation restricted to `S`
into a single integral on the space of paths under the bound measure, replacing the initial
state by the path's value at time `0`. -/
private lemma lintegral_restrict_mul_lintegral_bind (hT : Kallenberg.Internal.LocalTime.IsTranslationFamily Q)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g)
    {S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))} (hS : MeasurableSet S)
    {h : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x in D, g x * ∫⁻ ω in S, h ω ∂Q x ∂μ =
      ∫⁻ ω, D.indicator g (ω.1 0) * S.indicator h ω ∂(μ.bind Q) := by
  have hmeas0 : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) => ω.1 0 :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval 0
  have hg0 : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      D.indicator g (ω.1 0) :=
    (hg.indicator hDm).comp hmeas0
  have hSind : Measurable (S.indicator h) := hh.indicator hS
  have hprod : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      D.indicator g (ω.1 0) * S.indicator h ω := hg0.mul hSind
  calc
    ∫⁻ x in D, g x * ∫⁻ ω in S, h ω ∂Q x ∂μ
        = ∫⁻ x, D.indicator (fun x => g x * ∫⁻ ω in S, h ω ∂Q x) x ∂μ := by
            rw [← lintegral_indicator hDm]
    _ = ∫⁻ x, D.indicator g x * ∫⁻ ω, S.indicator h ω ∂Q x ∂μ := by
          apply lintegral_congr
          intro x
          by_cases hx : x ∈ D
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, lintegral_indicator hS h]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    _ = ∫⁻ x, ∫⁻ ω, D.indicator g x * S.indicator h ω ∂Q x ∂μ := by
          apply lintegral_congr
          intro x
          rw [← lintegral_const_mul (D.indicator g x) hSind]
    _ = ∫⁻ x, ∫⁻ ω, D.indicator g (ω.1 0) * S.indicator h ω ∂Q x ∂μ := by
          apply lintegral_congr
          intro x
          apply lintegral_congr_ae
          filter_upwards [hT.ae_eval_zero x] with ω hω
          rw [hω]
    _ = ∫⁻ ω, D.indicator g (ω.1 0) * S.indicator h ω ∂(μ.bind Q) :=
          (Measure.lintegral_bind Q.aemeasurable hprod.aemeasurable).symm

/-- Time reversal of an interior segment: under Lebesgue measure times the Brownian family, the
integral of a killed transition test over the paths that stay in `D` until time `T` is invariant
under the path reversal `t ↦ T - t`. -/
theorem flip (hQ : IsBrownianFamily Q) (hD : IsOpen D) {ι : Type} [Fintype ι]
    (u : ι → ℝ≥0) (T : ℝ≥0) (hu : ∀ i, u i ≤ T) (f : (ι → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ≥0)
    {a b : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ x in D, a x * ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < domainExitTime D ω},
        (f (fun i ↦ ω.1 (T - u i)) : ℝ≥0∞) * b (ω.1 T) ∂Q x) =
      ∫⁻ y in D, b y * ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < domainExitTime D ω},
        (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) * a (ω.1 T) ∂Q y := by
  have hT : Kallenberg.Internal.LocalTime.IsTranslationFamily Q :=
    Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hDm : MeasurableSet D := hD.measurableSet
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | (T : WithTop ℝ≥0) < domainExitTime D ω}
  let P₁ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun ω ↦ (f (fun i ↦ ω.1 (T - u i)) : ℝ≥0∞)
  let P₂ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun ω ↦ (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞)
  let staySet : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | ∀ s : ℝ≥0, s ≤ T → ω.1 s ∈ D}
  have hmeas_eval (r : ℝ≥0) :
      Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 r :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval r
  have hS : MeasurableSet S :=
    (measurable_domainExitTime hD) measurableSet_Ioi
  have hf_meas : Measurable (f : (ι → EuclideanSpace ℝ (Fin d)) → ℝ≥0) :=
    f.continuous.measurable
  have hmeas_ennreal : Measurable (ENNReal.ofNNReal : ℝ≥0 → ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable
  have hmeas_P₁ : Measurable P₁ :=
    hmeas_ennreal.comp (hf_meas.comp (measurable_pi_iff.2 fun i ↦ hmeas_eval (T - u i)))
  have hmeas_P₂ : Measurable P₂ :=
    hmeas_ennreal.comp (hf_meas.comp (measurable_pi_iff.2 fun i ↦ hmeas_eval (u i)))
  have hstay_eq : staySet = {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      ω.1 0 ∈ D ∧ (T : WithTop ℝ≥0) < domainExitTime D ω} := by
    ext ω
    constructor
    · intro h
      exact ⟨h 0 bot_le, (lt_domainExitTime_iff hD (h 0 bot_le) T).2 h⟩
    · rintro ⟨h0, hlt⟩
      exact (lt_domainExitTime_iff hD h0 T).1 hlt
  have hrev_stay : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      (∀ s : ℝ≥0, s ≤ T → (reversePath T ω).1 s ∈ D) ↔
        (∀ s : ℝ≥0, s ≤ T → ω.1 s ∈ D) := by
    intro ω
    constructor
    · intro h r hr
      have h' := h (T - r) tsub_le_self
      rw [reversePath_apply_of_le T ω tsub_le_self, tsub_tsub_cancel_of_le hr] at h'
      exact h'
    · intro h s hs
      rw [reversePath_apply_of_le T ω hs]
      exact h (T - s) tsub_le_self
  have hL := lintegral_restrict_mul_lintegral_bind hT
    (volume : Measure (EuclideanSpace ℝ (Fin d))) hDm (g := a) ha (S := S) hS
    (h := fun ω => P₁ ω * b (ω.1 T)) (hmeas_P₁.mul (hb.comp (hmeas_eval T)))
  have hR := lintegral_restrict_mul_lintegral_bind hT
    (volume : Measure (EuclideanSpace ℝ (Fin d))) hDm (g := b) hb (S := S) hS
    (h := fun ω => P₂ ω * a (ω.1 T)) (hmeas_P₂.mul (ha.comp (hmeas_eval T)))
  have hLind : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      D.indicator a (ω.1 0) * S.indicator (fun ω => P₁ ω * b (ω.1 T)) ω =
        staySet.indicator (fun ω => a (ω.1 0) * P₁ ω * b (ω.1 T)) ω := by
    intro ω
    change ({ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 0 ∈ D}.indicator
        (fun ω => a (ω.1 0)) ω) * S.indicator (fun ω => P₁ ω * b (ω.1 T)) ω = _
    rw [← Set.inter_indicator_mul (s := {ω | ω.1 0 ∈ D}) (t := S)
      (f := fun ω => a (ω.1 0)) (g := fun ω => P₁ ω * b (ω.1 T)) ω]
    have hset2 : ({ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 0 ∈ D} ∩ S) = staySet := by
      ext ν
      constructor
      · rintro ⟨h0, hSν⟩
        rw [hstay_eq]
        exact ⟨h0, hSν⟩
      · intro hν
        rw [hstay_eq] at hν
        exact ⟨hν.1, hν.2⟩
    rw [hset2]
    congr 1
    funext ν
    ring
  have hRind : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      D.indicator b (ω.1 0) * S.indicator (fun ω => P₂ ω * a (ω.1 T)) ω =
        staySet.indicator (fun ω => b (ω.1 0) * P₂ ω * a (ω.1 T)) ω := by
    intro ω
    change ({ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 0 ∈ D}.indicator
        (fun ω => b (ω.1 0)) ω) * S.indicator (fun ω => P₂ ω * a (ω.1 T)) ω = _
    rw [← Set.inter_indicator_mul (s := {ω | ω.1 0 ∈ D}) (t := S)
      (f := fun ω => b (ω.1 0)) (g := fun ω => P₂ ω * a (ω.1 T)) ω]
    have hset2 : ({ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 0 ∈ D} ∩ S) = staySet := by
      ext ν
      constructor
      · rintro ⟨h0, hSν⟩
        rw [hstay_eq]
        exact ⟨h0, hSν⟩
      · intro hν
        rw [hstay_eq] at hν
        exact ⟨hν.1, hν.2⟩
    rw [hset2]
    congr 1
    funext ν
    ring
  have hrev_point : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      staySet.indicator (fun ω => a (ω.1 0) * P₁ ω * b (ω.1 T)) (reversePath T ω) =
        staySet.indicator (fun ω => a (ω.1 T) * P₂ ω * b (ω.1 0)) ω := by
    intro ω
    by_cases hω : ω ∈ staySet
    · have hωrev : reversePath T ω ∈ staySet := (hrev_stay ω).2 hω
      rw [Set.indicator_of_mem hωrev, Set.indicator_of_mem hω]
      have h0 : (reversePath T ω).1 0 = ω.1 T := by
        rw [reversePath_apply_of_le T ω zero_le, tsub_zero]
      have hT0 : (reversePath T ω).1 T = ω.1 0 := by
        rw [reversePath_apply_of_le T ω le_rfl, tsub_self]
      have hP : P₁ (reversePath T ω) = P₂ ω := by
        dsimp only [P₁, P₂]
        congr 2
        funext i
        rw [reversePath_apply_of_le T ω tsub_le_self, tsub_tsub_cancel_of_le (hu i)]
      rw [h0, hT0, hP]
    · have hωrev : reversePath T ω ∉ staySet := fun h => hω ((hrev_stay ω).1 h)
      rw [Set.indicator_of_notMem hωrev, Set.indicator_of_notMem hω]
  have hΦmeas : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      D.indicator a (ω.1 0) * S.indicator (fun ω => P₁ ω * b (ω.1 T)) ω := by
    exact ((ha.indicator hDm).comp (hmeas_eval 0)).mul
      ((hmeas_P₁.mul (hb.comp (hmeas_eval T))).indicator hS)
  calc
    (∫⁻ x in D, a x * ∫⁻ ω in S, (f (fun i ↦ ω.1 (T - u i)) : ℝ≥0∞) * b (ω.1 T) ∂Q x)
        = ∫⁻ ω, D.indicator a (ω.1 0) * S.indicator (fun ω => P₁ ω * b (ω.1 T)) ω
            ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q) := hL
    _ = ∫⁻ ω, D.indicator a (ω.1 0) * S.indicator (fun ω => P₁ ω * b (ω.1 T)) ω
            ∂(((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q).map (reversePath T)) := by
          rw [map_bind_volume_reversePath_eq (Q := Q) hQ T]
    _ = ∫⁻ ω, D.indicator a ((reversePath T ω).1 0) *
            S.indicator (fun ω => P₁ ω * b (ω.1 T)) (reversePath T ω)
            ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q) :=
          lintegral_map hΦmeas (measurable_reversePath T)
    _ = ∫⁻ ω, staySet.indicator (fun ω => a (ω.1 T) * P₂ ω * b (ω.1 0)) ω
            ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q) := by
          apply lintegral_congr
          intro ω
          rw [hLind (reversePath T ω), hrev_point ω]
    _ = ∫⁻ ω, staySet.indicator (fun ω => b (ω.1 0) * P₂ ω * a (ω.1 T)) ω
            ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q) := by
          apply lintegral_congr
          intro ω
          by_cases hω : ω ∈ staySet
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
            ring
          · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    _ = ∫⁻ y in D, b y * ∫⁻ ω in S, (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) * a (ω.1 T) ∂Q y := by
          rw [hR]
          apply lintegral_congr
          intro ω
          exact (hRind ω).symm

end SegmentFlip

end Kallenberg.Internal.PotentialTheory
