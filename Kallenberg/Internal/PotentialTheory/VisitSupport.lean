/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.Internal.Semimartingales.RationalTimes

/-! # Auxiliary results: Local constancy away from support

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {ν : Measure (EuclideanSpace ℝ (Fin d))}
  {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}

/-- The Green potential on an open set `D` of a measure which vanishes on `D` is zero. -/
private lemma greenPotential_eq_zero_of_measure_eq_zero
    (D : Set (EuclideanSpace ℝ (Fin d))) (hD : IsOpen D) (hν : ν D = 0)
    (y : EuclideanSpace ℝ (Fin d)) :
    greenPotential Q D ν y = 0 := by
  have hgf : ∀ z, z ∉ D → greenFunction Q D y z = 0 := by
    intro z hz
    have hzero : ∀ t : ℝ≥0, killedDensity Q D t y z = 0 := fun t ↦
      killedDensity_of_notMem_right (Q := Q) (D := D) (t := t) y hz
    simp only [greenFunction, hzero, ENNReal.ofReal_zero, lintegral_zero]
  unfold greenPotential
  calc
    ∫⁻ z, greenFunction Q D y z ∂ν = ∫⁻ z, D.indicator (greenFunction Q D y) z ∂ν := by
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ D
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, hgf z hz]
    _ = ∫⁻ z in D, greenFunction Q D y z ∂ν := lintegral_indicator hD.measurableSet _
    _ = 0 := setLIntegral_measure_zero D _ hν

/-- [kallenberg2021], Proposition 34.32 (iii): almost surely, the support of the measure `dA` is
contained in the set of the times `t` with `X_t` in the support of `ν`, under `P_x` for every `x`.
-/
theorem ae_support_pathMeasure_subset_of_isInducedAdditiveFunctional (hQ : IsBrownianFamily Q)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} (hA : IsInducedAdditiveFunctional Q ν A) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂Q x, (pathMeasure fun t ↦ A t ω).support ⊆ {t | ω.1 t ∈ ν.support} := by
  classical
  let U : Set (EuclideanSpace ℝ (Fin d)) := ν.supportᶜ
  let V : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ U ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)
  have hU_open : IsOpen U := Measure.isOpen_compl_support
  have hV_open : ∀ n, IsOpen (V n) := fun n ↦ hU_open.inter Metric.isOpen_ball
  have hV_bounded : ∀ n, Bornology.IsBounded (V n) := fun n ↦
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := (n : ℝ) + 1)).subset
      Set.inter_subset_right
  have hV_null : ∀ n, ν (V n) = 0 := fun n ↦
    measure_mono_null Set.inter_subset_left Measure.measure_compl_support
  -- For `y ∈ V n`, the event `{u < ζ_{V n}, 0 < A_u}` has measure zero under `Q y`.
  have hB_zero : ∀ (n : ℕ) (u : ℝ≥0) {y : EuclideanSpace ℝ (Fin d)}, y ∈ V n →
      Q y {ω | (u : WithTop ℝ≥0) < domainExitTime (V n) ω ∧ 0 < A u ω} = 0 := by
    intro n u y hy
    let B : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
      {ω | (u : WithTop ℝ≥0) < domainExitTime (V n) ω ∧ 0 < A u ω}
    have hζ : Measurable (domainExitTime (V n)) := measurable_domainExitTime (hV_open n)
    have hAu : Measurable (A u) := hA.isContinuousPathAdditiveFunctional.adapted.measurable
    have hB_meas : MeasurableSet B :=
      (measurableSet_lt measurable_const hζ).inter (measurableSet_lt measurable_const hAu)
    have hT_zero : ∫⁻ ω, terminalValue (stoppedProcess A (domainExitTime (V n))) ω ∂Q y = 0 := by
      rw [hA.lintegral_eq (V n) (hV_open n) (hV_bounded n) y hy]
      exact greenPotential_eq_zero_of_measure_eq_zero (V n) (hV_open n) (hV_null n) y
    have hle : ∀ ω ∈ B,
        ENNReal.ofReal (A u ω) ≤ terminalValue (stoppedProcess A (domainExitTime (V n))) ω := by
      intro ω hω
      have hmin : min (u : WithTop ℝ≥0) (domainExitTime (V n) ω) = (u : WithTop ℝ≥0) :=
        min_eq_left hω.1.le
      have hval : stoppedProcess A (domainExitTime (V n)) u ω = A u ω := by
        simp only [stoppedProcess, hmin, WithTop.untopD_coe]
      change ENNReal.ofReal (A u ω) ≤
        ⨆ t : ℝ≥0, ENNReal.ofReal (stoppedProcess A (domainExitTime (V n)) t ω)
      rw [← hval]
      exact le_iSup (fun t : ℝ≥0 ↦ ENNReal.ofReal (stoppedProcess A (domainExitTime (V n)) t ω)) u
    have hint_zero : ∫⁻ ω in B, ENNReal.ofReal (A u ω) ∂Q y = 0 := by
      have h1 := setLIntegral_mono' (μ := Q y) hB_meas (fun ω hω ↦ hle ω hω)
      have h2 := setLIntegral_le_lintegral (μ := Q y) B
        (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
          terminalValue (stoppedProcess A (domainExitTime (V n))) ω)
      rw [hT_zero] at h2
      exact le_antisymm (h1.trans h2) zero_le
    have hf_meas : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ENNReal.ofReal (A u ω) :=
      hAu.ennreal_ofReal
    have hind_ae : B.indicator (fun ω ↦ ENNReal.ofReal (A u ω)) =ᵐ[Q y] 0 := by
      rw [← lintegral_eq_zero_iff (hf_meas.indicator hB_meas), lintegral_indicator hB_meas]
      exact hint_zero
    have hsub : B ⊆ {ω | B.indicator (fun ω ↦ ENNReal.ofReal (A u ω)) ω ≠ 0} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hω, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hω.2
    exact measure_mono_null hsub (ae_iff.mp hind_ae)
  -- For rational `q, u`, the event where `A_u` is positive on the shifted path while the segment
  -- stays in `V n` has measure zero under `Q x`.
  have hshift_zero : ∀ (n : ℕ) (q u : ℚ≥0),
      Q x {ω | ω.1 (q : ℝ≥0) ∈ V n ∧
        ((u : ℝ≥0) : WithTop ℝ≥0) < domainExitTime (V n) (ω.shift (q : ℝ≥0)) ∧
        0 < A (u : ℝ≥0) (ω.shift (q : ℝ≥0))} = 0 := by
    intro n q u
    let B : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
      {ω | ((u : ℝ≥0) : WithTop ℝ≥0) < domainExitTime (V n) ω ∧ 0 < A (u : ℝ≥0) ω}
    let F : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | ω.1 (q : ℝ≥0) ∈ V n}
    have hζ : Measurable (domainExitTime (V n)) := measurable_domainExitTime (hV_open n)
    have hAu : Measurable (A (u : ℝ≥0)) := hA.isContinuousPathAdditiveFunctional.adapted.measurable
    have hB_meas : MeasurableSet B :=
      (measurableSet_lt measurable_const hζ).inter (measurableSet_lt measurable_const hAu)
    have hF_meas : MeasurableSet[Filtration.pathRightCont Continuous (q : ℝ≥0)] F :=
      (Kallenberg.Internal.LocalTime.adapted_pathRightCont (E := EuclideanSpace ℝ (Fin d)) (q : ℝ≥0))
        (hV_open n).measurableSet
    have hF_amb : MeasurableSet F :=
      ((Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).le (q : ℝ≥0)) F hF_meas
    have hξ : Measurable ((B.indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞))) :=
      measurable_const.indicator hB_meas
    have hmarkov :=
      (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).setLIntegral_shift_const
        x (q : ℝ≥0) hF_meas hξ
    have hinner : ∀ ω ∈ F,
        ∫⁻ ω' : ContinuousPath (EuclideanSpace ℝ (Fin d)),
          B.indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) ω' ∂Q (ω.1 (q : ℝ≥0)) = 0 := by
      intro ω hω
      rw [lintegral_indicator_one hB_meas]
      exact hB_zero n (u : ℝ≥0) hω
    have hRHS : ∫⁻ ω in F,
        (∫⁻ ω' : ContinuousPath (EuclideanSpace ℝ (Fin d)),
          B.indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) ω' ∂Q (ω.1 (q : ℝ≥0))) ∂Q x = 0 := by
      rw [← lintegral_indicator hF_amb]
      have hzero : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
          F.indicator (fun ω ↦ ∫⁻ ω' : ContinuousPath (EuclideanSpace ℝ (Fin d)),
            B.indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) ω' ∂Q (ω.1 (q : ℝ≥0))) ω = 0 := by
        intro ω
        by_cases hω : ω ∈ F
        · rw [Set.indicator_of_mem hω, hinner ω hω]
        · rw [Set.indicator_of_notMem hω]
      rw [lintegral_congr hzero]
      simp
    have hLHS : ∫⁻ ω in F,
        B.indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (ω.shift (q : ℝ≥0)) ∂Q x = 0 := by
      rw [hmarkov]
      exact hRHS
    have hC_meas : MeasurableSet (F ∩ (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        ω.shift (q : ℝ≥0)) ⁻¹' B) := by
      refine hF_amb.inter ?_
      exact hB_meas.preimage (Kallenberg.Internal.LocalTime.measurable_continuousPath_shift
        (E := EuclideanSpace ℝ (Fin d)) measurable_const)
    have hC_zero : Q x (F ∩ (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
        ω.shift (q : ℝ≥0)) ⁻¹' B) = 0 := by
      rw [← lintegral_indicator_one hC_meas]
      have hEq : ∫⁻ ω, (F ∩ (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
          ω.shift (q : ℝ≥0)) ⁻¹' B).indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) ω ∂Q x
          = ∫⁻ ω in F, B.indicator (1 : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (ω.shift (q : ℝ≥0)) ∂Q x := by
        rw [← lintegral_indicator hF_amb]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hFω : ω ∈ F
        · by_cases hBω : ω.shift (q : ℝ≥0) ∈ B
          · rw [Set.indicator_of_mem (Set.mem_inter hFω hBω), Set.indicator_of_mem hFω,
              Set.indicator_of_mem hBω]
            rfl
          · have hnot : ω ∉ (F ∩ (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
                ω.shift (q : ℝ≥0)) ⁻¹' B) := fun h ↦ hBω h.2
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hFω, Set.indicator_of_notMem hBω]
        · have hnot : ω ∉ (F ∩ (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
              ω.shift (q : ℝ≥0)) ⁻¹' B) := fun h ↦ hFω h.1
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hFω]
      rw [hEq]
      exact hLHS
    have hset : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 (q : ℝ≥0) ∈ V n ∧
        ((u : ℝ≥0) : WithTop ℝ≥0) < domainExitTime (V n) (ω.shift (q : ℝ≥0)) ∧
        0 < A (u : ℝ≥0) (ω.shift (q : ℝ≥0))} =
        F ∩ (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.shift (q : ℝ≥0)) ⁻¹' B := by
      ext ω
      simp [F, B]
    rw [hset]
    exact hC_zero
  -- The countable intersection of the good events.
  have htriple : ∀ (n : ℕ) (q u : ℚ≥0), ∀ᵐ ω ∂Q x,
      (∀ s : ℝ≥0, s ≤ (u : ℝ≥0) → ω.1 ((q : ℝ≥0) + s) ∈ V n) →
        A ((q : ℝ≥0) + (u : ℝ≥0)) ω = A (q : ℝ≥0) ω := by
    intro n q u
    have hbad : ∀ᵐ ω ∂Q x, ¬ (ω.1 (q : ℝ≥0) ∈ V n ∧
        ((u : ℝ≥0) : WithTop ℝ≥0) < domainExitTime (V n) (ω.shift (q : ℝ≥0)) ∧
        0 < A (u : ℝ≥0) (ω.shift (q : ℝ≥0))) :=
      measure_eq_zero_iff_ae_notMem.mp (hshift_zero n q u)
    have hadd : ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0,
        A ((q : ℝ≥0) + t) ω = A (q : ℝ≥0) ω + A t (ω.shift (q : ℝ≥0)) := by
      filter_upwards [hA.isContinuousPathAdditiveFunctional.ae_add x (q : ℝ≥0)] with ω hω
      exact fun t ↦ hω t (WithTop.coe_lt_top (q : ℝ≥0))
    have hmono : ∀ᵐ ω ∂Q x, Monotone fun t ↦ A t ω :=
      hA.isContinuousPathAdditiveFunctional.ae_monotone x
    filter_upwards [hbad, hadd, hmono] with ω hbadω haddω hmonoo
    intro hseg
    have hstart : (ω.shift (q : ℝ≥0)).1 0 ∈ V n := by
      simpa [ContinuousPath.shift, shiftPath] using hseg 0 zero_le
    have hlt : ((u : ℝ≥0) : WithTop ℝ≥0) < domainExitTime (V n) (ω.shift (q : ℝ≥0)) := by
      refine (lt_domainExitTime_iff (hV_open n) hstart (u : ℝ≥0)).2 ?_
      intro s hs
      simpa [ContinuousPath.shift, shiftPath, add_comm] using hseg s hs
    have hω_q_mem : ω.1 (q : ℝ≥0) ∈ V n := by simpa using hseg 0 zero_le
    have hle0 : A (u : ℝ≥0) (ω.shift (q : ℝ≥0)) ≤ 0 := by
      by_contra hpos
      exact hbadω ⟨hω_q_mem, hlt, lt_of_not_ge hpos⟩
    have hqle : A (q : ℝ≥0) ω ≤ A ((q : ℝ≥0) + (u : ℝ≥0)) ω :=
      hmonoo (le_add_of_nonneg_right zero_le)
    have hsum : A ((q : ℝ≥0) + (u : ℝ≥0)) ω =
        A (q : ℝ≥0) ω + A (u : ℝ≥0) (ω.shift (q : ℝ≥0)) :=
      haddω (u : ℝ≥0)
    rw [hsum] at hqle ⊢
    linarith
  have hall : ∀ᵐ ω ∂Q x, ∀ (n : ℕ) (q u : ℚ≥0),
      (∀ s : ℝ≥0, s ≤ (u : ℝ≥0) → ω.1 ((q : ℝ≥0) + s) ∈ V n) →
        A ((q : ℝ≥0) + (u : ℝ≥0)) ω = A (q : ℝ≥0) ω := by
    rw [eventually_countable_forall]
    intro n
    rw [eventually_countable_forall]
    intro q
    rw [eventually_countable_forall]
    intro u
    exact htriple n q u
  have hA0 : ∀ᵐ ω ∂Q x, A 0 ω = 0 := hA.isContinuousPathAdditiveFunctional.ae_zero x
  have hAcont : ∀ᵐ ω ∂Q x, Continuous fun t ↦ A t ω :=
    hA.isContinuousPathAdditiveFunctional.ae_continuous x
  have hAmono : ∀ᵐ ω ∂Q x, Monotone fun t ↦ A t ω :=
    hA.isContinuousPathAdditiveFunctional.ae_monotone x
  filter_upwards [hA0, hAcont, hAmono, hall] with ω h0 hcont hmono hallω
  have hspec := Kallenberg.Internal.Compensator.pathMeasure_spec (x := fun t ↦ A t ω) hmono hcont.isRightContinuous
  intro t ht
  by_contra hmem
  have hnotmem : t ∉ (pathMeasure fun t ↦ A t ω).support := by
    rw [Measure.notMem_support_iff_exists]
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | hpos
    · -- Case `t = 0`.
      obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp (hU_open.preimage ω.2) 0 hmem
      let ε : ℝ≥0 := ⟨δ, hδpos.le⟩
      have hεpos : 0 < ε := by exact_mod_cast hδpos
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (0 : ℝ≥0) ε) (f := ω.1) ω.2.continuousOn
      obtain ⟨n, hn⟩ := exists_nat_gt C
      obtain ⟨u, hupos, hudlt⟩ := Kallenberg.Internal.Semimartingales.exists_nnrat_between hεpos
      have hAu_eq : A (u : ℝ≥0) ω = A 0 ω := by
        have h := hallω n 0 u (by
          intro s hs
          have hslt : s < ε := lt_of_le_of_lt hs hudlt
          have hsball : s ∈ Metric.ball (0 : ℝ≥0) δ := by
            rw [Metric.mem_ball, NNReal.dist_eq]
            have h1 : ((s : ℝ) - ((0 : ℝ≥0) : ℝ)) = (s : ℝ) := by simp
            rw [h1, abs_of_nonneg (NNReal.coe_nonneg s)]
            exact_mod_cast hslt
          have hsU : ω.1 s ∈ U := hδsub hsball
          have hsball0 : ω.1 s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) := by
            rw [Metric.mem_ball, dist_zero_right]
            have hnorm : ‖ω.1 s‖ ≤ C := hC s ⟨zero_le, hslt.le⟩
            have hClt : C < (n : ℝ) := hn
            linarith
          have hmemV : ω.1 s ∈ V n := ⟨hsU, hsball0⟩
          simpa using hmemV)
        simpa using h
      have hAu0 : A (u : ℝ≥0) ω = 0 := by rw [hAu_eq, h0]
      have hIoc : (pathMeasure fun t ↦ A t ω) (Set.Ioc 0 (u : ℝ≥0)) = 0 := by
        rw [hspec.1 0 (u : ℝ≥0), hAu0, h0, sub_self, ENNReal.ofReal_zero]
      have hsing : (pathMeasure fun t ↦ A t ω) {0} = 0 := by
        rw [hspec.2.1 0, Kallenberg.Internal.Compensator.pathJump_zero, ENNReal.ofReal_zero]
      have hsub : Set.Iio (u : ℝ≥0) ⊆ {0} ∪ Set.Ioc (0 : ℝ≥0) (u : ℝ≥0) := by
        intro s hs
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with h0s | hspos
        · exact Or.inl h0s.symm
        · exact Or.inr ⟨hspos, hs.le⟩
      have hIio : (pathMeasure fun t ↦ A t ω) (Set.Iio (u : ℝ≥0)) = 0 :=
        measure_mono_null hsub (measure_union_null hsing hIoc)
      exact ⟨Set.Iio (u : ℝ≥0), isOpen_Iio.mem_nhds hupos, hIio⟩
    · -- Case `0 < t`.
      obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp (hU_open.preimage ω.2) t hmem
      let ε : ℝ≥0 := ⟨δ, hδpos.le⟩
      have hεpos : 0 < ε := by exact_mod_cast hδpos
      have hεval : (ε : ℝ) = δ := rfl
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (0 : ℝ≥0) (t + ε)) (f := ω.1) ω.2.continuousOn
      obtain ⟨n, hn⟩ := exists_nat_gt C
      have hmax_lt : max (0 : ℝ≥0) (t - ε / 2) < t := by
        rw [max_lt_iff]
        refine ⟨hpos, ?_⟩
        have hhalf : 0 < ε / 2 := half_pos hεpos
        exact tsub_lt_self hpos hhalf
      obtain ⟨q, hqgt, hqlt⟩ := Kallenberg.Internal.Semimartingales.exists_nnrat_between hmax_lt
      have hq_gt : t - ε / 2 < (q : ℝ≥0) := lt_of_le_of_lt (le_max_right _ _) hqgt
      have hqpos : 0 < (q : ℝ≥0) := lt_of_le_of_lt (le_max_left _ _) hqgt
      have hq_lt : (q : ℝ≥0) < t := hqlt
      have hq_le_tε : (q : ℝ≥0) ≤ t + ε :=
        le_trans hq_lt.le (le_add_right le_rfl)
      have hdiff : t - (q : ℝ≥0) < t + ε - (q : ℝ≥0) := by
        rw [← NNReal.coe_lt_coe]
        have h1 : ((t - (q : ℝ≥0) : ℝ≥0) : ℝ) = (t : ℝ) - ((q : ℝ≥0) : ℝ) :=
          NNReal.coe_sub hq_lt.le
        have h2 : ((t + ε - (q : ℝ≥0) : ℝ≥0) : ℝ) = (t : ℝ) + (ε : ℝ) - ((q : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_sub hq_le_tε, NNReal.coe_add]
        rw [h1, h2]
        have hε' : (0 : ℝ) < (ε : ℝ) := hεpos
        linarith
      obtain ⟨u, hugt, hult⟩ := Kallenberg.Internal.Semimartingales.exists_nnrat_between hdiff
      have hq_plus_u_gt_t : t < (q : ℝ≥0) + (u : ℝ≥0) := by
        rw [← NNReal.coe_lt_coe, NNReal.coe_add]
        have h1 : ((t - (q : ℝ≥0) : ℝ≥0) : ℝ) = (t : ℝ) - ((q : ℝ≥0) : ℝ) :=
          NNReal.coe_sub hq_lt.le
        have h2 : ((t - (q : ℝ≥0) : ℝ≥0) : ℝ) < ((u : ℝ≥0) : ℝ) := by exact_mod_cast hugt
        linarith
      have hq_plus_u_lt : (q : ℝ≥0) + (u : ℝ≥0) < t + ε := by
        rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add]
        have h1 : ((t + ε - (q : ℝ≥0) : ℝ≥0) : ℝ) =
            (t : ℝ) + (ε : ℝ) - ((q : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_sub hq_le_tε, NNReal.coe_add]
        have h2 : ((u : ℝ≥0) : ℝ) < ((t + ε - (q : ℝ≥0) : ℝ≥0) : ℝ) := by exact_mod_cast hult
        linarith
      have hAu_eq : A ((q : ℝ≥0) + (u : ℝ≥0)) ω = A (q : ℝ≥0) ω := by
        refine hallω n q u ?_
        intro s hs
        have hqsu_lt : (q : ℝ≥0) + s < t + ε := by
          calc (q : ℝ≥0) + s ≤ (q : ℝ≥0) + (u : ℝ≥0) := add_le_add le_rfl hs
            _ < t + ε := hq_plus_u_lt
        have hqsu_gt : t - ε < (q : ℝ≥0) + s := by
          have h1 : t - ε ≤ t - ε / 2 := tsub_le_tsub_left (half_le_self hεpos.le) t
          have h2 : t - ε / 2 < (q : ℝ≥0) := hq_gt
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_add_right le_rfl))
        have hsball : (q : ℝ≥0) + s ∈ Metric.ball t δ := by
          rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
          have hcast : (((q : ℝ≥0) + s : ℝ≥0) : ℝ) = ((q : ℝ≥0) : ℝ) + (s : ℝ) := NNReal.coe_add _ _
          constructor
          · have hright : (t : ℝ) < (((q : ℝ≥0) + s : ℝ≥0) : ℝ) + δ := by
              rcases lt_or_ge ε t with hεlt | hεge
              · have hεt : ε ≤ t := hεlt.le
                have hsub : ((t - ε : ℝ≥0) : ℝ) = (t : ℝ) - (ε : ℝ) := NNReal.coe_sub hεt
                have hlt : ((t - ε : ℝ≥0) : ℝ) < (((q : ℝ≥0) + s : ℝ≥0) : ℝ) := by
                  exact_mod_cast hqsu_gt
                rw [hsub, hεval] at hlt
                linarith
              · have hlt' : (t : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hεge
                have hqpos_real : (0 : ℝ) < ((q : ℝ≥0) : ℝ) := by exact_mod_cast hqpos
                have hnonneg : (0 : ℝ) ≤ (s : ℝ) := NNReal.coe_nonneg s
                rw [hcast]
                linarith
            rw [hcast]
            linarith
          · have hlt' : (((q : ℝ≥0) + s : ℝ≥0) : ℝ) < ((t + ε : ℝ≥0) : ℝ) := by
              exact_mod_cast hqsu_lt
            rw [hcast, NNReal.coe_add, hεval] at hlt'
            linarith
        have hsU : ω.1 ((q : ℝ≥0) + s) ∈ U := hδsub hsball
        have hsball0 : ω.1 ((q : ℝ≥0) + s) ∈
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) := by
          rw [Metric.mem_ball, dist_zero_right]
          have hnorm : ‖ω.1 ((q : ℝ≥0) + s)‖ ≤ C :=
            hC ((q : ℝ≥0) + s) ⟨zero_le, hqsu_lt.le⟩
          have hClt : C < (n : ℝ) := hn
          linarith
        exact ⟨hsU, hsball0⟩
      have hIoc : (pathMeasure fun t ↦ A t ω)
          (Set.Ioc (q : ℝ≥0) ((q : ℝ≥0) + (u : ℝ≥0))) = 0 := by
        rw [hspec.1 (q : ℝ≥0) ((q : ℝ≥0) + (u : ℝ≥0)), hAu_eq, sub_self, ENNReal.ofReal_zero]
      have hIoo : (pathMeasure fun t ↦ A t ω)
          (Set.Ioo (q : ℝ≥0) ((q : ℝ≥0) + (u : ℝ≥0))) = 0 :=
        measure_mono_null Set.Ioo_subset_Ioc_self hIoc
      exact ⟨Set.Ioo (q : ℝ≥0) ((q : ℝ≥0) + (u : ℝ≥0)),
        isOpen_Ioo.mem_nhds ⟨hq_lt, hq_plus_u_gt_t⟩, hIoo⟩
  exact hnotmem ht

end Kallenberg.Internal.PotentialTheory
