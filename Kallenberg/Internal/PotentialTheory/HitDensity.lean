/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.PotentialTheory.DensitySplit
import Kallenberg.Internal.PotentialTheory.ResidualDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Auxiliary results: Pointwise decomposition at a hit

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Sweeping`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.HitDensity

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D B : Set (EuclideanSpace ℝ (Fin d))}

/-- The time step `t / (n + 2)`. -/
private noncomputable def hitScale (t : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  t / ((n + 2 : ℕ) : ℝ≥0)

/-- The time `t - t / (n + 2)` before the small step. -/
private noncomputable def hitTime (t : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  t - hitScale t n

/-- The event that the exit time from `D \ B` is at most `hitTime t n` and precedes the exit from
`D`. -/
private def hitEvent {d : ℕ} (D B : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) (n : ℕ) :
    Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
  {ω | domainExitTime (D \ B) ω ≤ (hitTime t n : WithTop ℝ≥0) ∧
    domainExitTime (D \ B) ω < domainExitTime D ω}

/-- The event that the exit time from `D \ B` is strictly before `t` and before the exit from `D`.
-/
private def hitInfEvent {d : ℕ} (D B : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) :
    Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
  {ω | domainExitTime (D \ B) ω < (t : WithTop ℝ≥0) ∧
    domainExitTime (D \ B) ω < domainExitTime D ω}

/-- The integrand of the density splitting at the exit time from `D \ B`. -/
private noncomputable def hitIntegrand {d : ℕ}
    (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D B : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d))
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ENNReal.ofReal (killedDensity Q D (t - (domainExitTime (D \ B) ω).untopD 0)
    (ω.1 ((domainExitTime (D \ B) ω).untopD 0)) y)

private lemma hitScale_pos {t : ℝ≥0} (ht : 0 < t) (n : ℕ) : 0 < hitScale t n := by
  dsimp only [hitScale]
  positivity

private lemma hitScale_le_self (t : ℝ≥0) (n : ℕ) : hitScale t n ≤ t := by
  dsimp only [hitScale]
  rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < ((n + 2 : ℕ) : ℝ≥0))]
  calc t = t * 1 := (mul_one t).symm
    _ ≤ t * ((n + 2 : ℕ) : ℝ≥0) := by
      gcongr
      exact_mod_cast (by omega : (1 : ℕ) ≤ n + 2)

private lemma hitScale_lt_self {t : ℝ≥0} (ht : 0 < t) (n : ℕ) : hitScale t n < t := by
  dsimp only [hitScale]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ≥0) < ((n + 2 : ℕ) : ℝ≥0))]
  calc t = t * 1 := (mul_one t).symm
    _ < t * ((n + 2 : ℕ) : ℝ≥0) := by
      gcongr
      exact_mod_cast (by omega : (1 : ℕ) < n + 2)

private lemma hitTime_pos {t : ℝ≥0} (ht : 0 < t) (n : ℕ) : 0 < hitTime t n := by
  dsimp only [hitTime]
  exact tsub_pos_of_lt (hitScale_lt_self ht n)

private lemma hitTime_add_scale (t : ℝ≥0) (n : ℕ) : hitTime t n + hitScale t n = t := by
  dsimp only [hitTime]
  exact tsub_add_cancel_of_le (hitScale_le_self t n)

private lemma hitTime_lt_self {t : ℝ≥0} (ht : 0 < t) (n : ℕ) : hitTime t n < t := by
  dsimp only [hitTime]
  exact tsub_lt_self ht (hitScale_pos ht n)

private lemma hitScale_tendsto (t : ℝ≥0) :
    Tendsto (fun n : ℕ => hitScale t n) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ≥0) / ((n + 2 : ℕ) : ℝ≥0)) atTop (𝓝 0) := by
    have h := h0.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    dsimp only [Function.comp_apply]
    have harg : ((n + 1 : ℕ) : ℝ≥0) + 1 = ((n + 2 : ℕ) : ℝ≥0) := by
      push_cast
      ring
    rw [harg]
  have h2 := h1.const_mul t
  simpa only [hitScale, mul_one_div, mul_zero] using h2

private lemma measurable_hitIntegrand (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hB : IsRegularClosedIn Q D B) (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
    Measurable (hitIntegrand Q D B t y) := by
  have hU : IsOpen (D \ B) :=
    (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB).2
  have hσ : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      (domainExitTime (D \ B) ω).untopD 0 :=
    (measurable_domainExitTime hU).untopD 0
  have hm : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      (t - (domainExitTime (D \ B) ω).untopD 0,
        ω.1 ((domainExitTime (D \ B) ω).untopD 0), y) :=
    (measurable_const.sub hσ).prodMk
      ((Internal.LocalTime.measurable_continuousPath_eval_time hσ).prodMk measurable_const)
  unfold hitIntegrand
  exact ((measurable_killedDensity hQ hD).comp hm).ennreal_ofReal

private lemma measurableSet_hitEvent (hD : IsOpen D) (hB : IsRegularClosedIn Q D B) (t : ℝ≥0) (n : ℕ) :
    MeasurableSet (hitEvent D B t n) := by
  have hU : IsOpen (D \ B) :=
    (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB).2
  have h1 : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      domainExitTime (D \ B) ω ≤ (hitTime t n : WithTop ℝ≥0)} :=
    measurable_domainExitTime hU measurableSet_Iic
  have h2 : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      domainExitTime (D \ B) ω < domainExitTime D ω} :=
    measurableSet_lt (measurable_domainExitTime hU) (measurable_domainExitTime hD)
  exact h1.inter h2

private lemma measurableSet_hitInfEvent (hD : IsOpen D) (hB : IsRegularClosedIn Q D B) (t : ℝ≥0) :
    MeasurableSet (hitInfEvent D B t) := by
  have hU : IsOpen (D \ B) :=
    (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB).2
  have h1 : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      domainExitTime (D \ B) ω < (t : WithTop ℝ≥0)} :=
    measurable_domainExitTime hU measurableSet_Iio
  have h2 : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      domainExitTime (D \ B) ω < domainExitTime D ω} :=
    measurableSet_lt (measurable_domainExitTime hU) (measurable_domainExitTime hD)
  exact h1.inter h2

private lemma hitEvent_mono (D B : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) {m n : ℕ} (hmn : m ≤ n) :
    hitEvent D B t m ⊆ hitEvent D B t n := by
  intro ω hω
  refine ⟨?_, hω.2⟩
  have hden : ((m + 2 : ℕ) : ℝ≥0) ≤ ((n + 2 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.add_le_add_right hmn 2
  have he : hitScale t n ≤ hitScale t m := by
    dsimp only [hitScale]
    exact div_le_div_of_nonneg_left (by positivity : (0 : ℝ≥0) ≤ t) (by positivity) hden
  have hr : hitTime t m ≤ hitTime t n := by
    dsimp only [hitTime]
    exact tsub_le_tsub_left he t
  exact hω.1.trans (WithTop.coe_le_coe.2 hr)

private lemma hitEvent_subset_hitInfEvent {t : ℝ≥0} (ht : 0 < t) (n : ℕ) :
    hitEvent D B t n ⊆ hitInfEvent D B t := by
  intro ω hω
  exact ⟨hω.1.trans_lt (WithTop.coe_lt_coe.2 (hitTime_lt_self ht n)), hω.2⟩

private lemma tendsto_indicator_hitEvent {t : ℝ≥0} (ht : 0 < t)
    (g : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n : ℕ => (hitEvent D B t n).indicator g ω) atTop
      (𝓝 ((hitInfEvent D B t).indicator g ω)) := by
  by_cases hω : ω ∈ hitInfEvent D B t
  · have hσ_lt : domainExitTime (D \ B) ω < (t : WithTop ℝ≥0) := hω.1
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hσ_lt)
    have ha_lt : a < t := by
      rw [← ha] at hσ_lt
      exact WithTop.coe_lt_coe.1 hσ_lt
    have hev_lt : ∀ᶠ n : ℕ in atTop, hitScale t n < t - a :=
      (hitScale_tendsto t).eventually (Iio_mem_nhds (tsub_pos_of_lt ha_lt))
    have hev : ∀ᶠ n : ℕ in atTop, hitScale t n ≤ t - a :=
      hev_lt.mono fun _ hn => hn.le
    have hmem : ∀ᶠ n : ℕ in atTop, ω ∈ hitEvent D B t n := by
      filter_upwards [hev] with n hn
      refine ⟨?_, hω.2⟩
      rw [← ha]
      have hsum : a + hitScale t n ≤ t := by
        calc a + hitScale t n ≤ a + (t - a) := add_le_add_right hn a
          _ = t := add_tsub_cancel_of_le ha_lt.le
      exact WithTop.coe_le_coe.2 (le_tsub_of_add_le_right hsum)
    have hconst : (fun n : ℕ => (hitEvent D B t n).indicator g ω) =ᶠ[atTop] fun _ => g ω :=
      hmem.mono fun _ hn => Set.indicator_of_mem hn g
    rw [Set.indicator_of_mem hω g]
    exact Tendsto.congr' hconst.symm tendsto_const_nhds
  · have hnot : ∀ n : ℕ, ω ∉ hitEvent D B t n :=
      fun n hn => hω (hitEvent_subset_hitInfEvent ht n hn)
    have h0 : (fun n : ℕ => (hitEvent D B t n).indicator g ω) = fun _ => 0 := by
      funext n
      exact Set.indicator_of_notMem (hnot n) g
    rw [Set.indicator_of_notMem hω g, h0]
    exact tendsto_const_nhds

/-- [kallenberg2021], Lemma 34.13, pointwise at a hit: the killed density of `D` at the time `t`
decomposes into the killed density of `D \ B` and the contribution after the first hit of `B`. -/
theorem density (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hB : IsRegularClosedIn Q D B)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (y : EuclideanSpace ℝ (Fin d)) {t : ℝ≥0} (ht : 0 < t) :
    let σ := domainExitTime (D \ B)
    ENNReal.ofReal (killedDensity Q D t x y) = ENNReal.ofReal (killedDensity Q (D \ B) t x y) +
      ∫⁻ ω in {ω | σ ω < ↑t ∧ σ ω < domainExitTime D ω},
        ENNReal.ofReal (killedDensity Q D (t - (σ ω).untopD 0) (ω.1 ((σ ω).untopD 0)) y) ∂Q x := by
  dsimp only
  have hU : IsOpen (D \ B) :=
    (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB).2
  by_cases hxB : x ∈ B
  · have hxnot : x ∉ D \ B := fun h => h.2 hxB
    have hdens0 : killedDensity Q (D \ B) t x y = 0 := killedDensity_of_notMem_left hxnot y
    let A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := hitInfEvent D B t
    let g : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := hitIntegrand Q D B t y
    have hAmeas : MeasurableSet A := measurableSet_hitInfEvent hD hB t
    have hQtrans : LocalTime.IsTranslationFamily Q := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
    have hprob : IsProbabilityMeasure (Q x) := hQtrans.isMarkovKernel.isProbabilityMeasure x
    have hinst := TraceHit.instant hQ hD hB hxB
    let E : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
      {ω | hittingPos (fun s (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 s) B ω = 0 ∧
        0 < domainExitTime D ω} ∩ {ω | ω.1 0 = x}
    have hEae : ∀ᵐ ω ∂Q x, ω ∈ E := by
      filter_upwards [hinst, hQtrans.ae_eval_zero x] with ω h1 h2
      exact ⟨h1, h2⟩
    have hEsubA : E ⊆ A := by
      rintro ω ⟨h1, h2⟩
      have hσ0 : domainExitTime (D \ B) ω = 0 := by
        rw [TraceHit.minExit D B ω, h1.1]
        exact min_eq_right bot_le
      exact ⟨hσ0.symm ▸ WithTop.coe_pos.2 ht, hσ0.symm ▸ h1.2⟩
    let c : ℝ≥0∞ := ENNReal.ofReal (killedDensity Q D t x y)
    have hcongr : (A.indicator g) =ᵐ[Q x] fun _ => c := by
      filter_upwards [hEae] with ω hω
      have hωA : ω ∈ A := hEsubA hω
      rw [Set.indicator_of_mem hωA]
      have hσ0 : domainExitTime (D \ B) ω = 0 := by
        rw [TraceHit.minExit D B ω, hω.1.1]
        exact min_eq_right bot_le
      dsimp only [g, hitIntegrand]
      rw [hσ0]
      change ENNReal.ofReal (killedDensity Q D (t - ((0 : ℝ≥0) : WithTop ℝ≥0).untopD 0)
        (ω.1 (((0 : ℝ≥0) : WithTop ℝ≥0).untopD 0)) y) = c
      rw [WithTop.untopD_coe, tsub_zero]
      rw [show (ω.1 (0 : ℝ≥0)) = x from hω.2]
    have hintegral : ∫⁻ ω in A, g ω ∂Q x = c := by
      calc
        ∫⁻ ω in A, g ω ∂Q x = ∫⁻ ω, A.indicator g ω ∂Q x := (lintegral_indicator hAmeas g).symm
        _ = ∫⁻ _, c ∂Q x := lintegral_congr_ae hcongr
        _ = c := by
          rw [lintegral_const, hprob.measure_univ, mul_one]
    change ENNReal.ofReal (killedDensity Q D t x y) = ENNReal.ofReal (killedDensity Q (D \ B) t x y) +
      ∫⁻ ω in A, g ω ∂Q x
    rw [hintegral, hdens0, ENNReal.ofReal_zero, zero_add]
  · let g : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := hitIntegrand Q D B t y
    have hg : Measurable g := measurable_hitIntegrand hQ hD hB t y
    have hAmeas (n : ℕ) : MeasurableSet (hitEvent D B t n) := measurableSet_hitEvent hD hB t n
    have hAinfmeas : MeasurableSet (hitInfEvent D B t) := measurableSet_hitInfEvent hD hB t
    have hsplit (n : ℕ) :
        ENNReal.ofReal (killedDensity Q D t x y) =
          (∫⁻ ω in hitEvent D B t n, g ω ∂Q x) +
          killedTransitionENNReal Q (fun s (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 s)
            (domainExitTime (D \ B)) (hitTime t n)
            (fun z ↦ ENNReal.ofReal (killedDensity Q D (hitScale t n) z y)) x := by
      have hs := DensitySplit.split hQ hD hB hx y (hitTime t n) (hitScale t n)
        (hitScale_pos ht n)
      rw [hitTime_add_scale t n] at hs
      simpa [hitEvent, g, hitIntegrand] using hs
    let T : ℕ → ℝ≥0∞ := fun n =>
      killedTransitionENNReal Q (fun s (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 s)
        (domainExitTime (D \ B)) (hitTime t n)
        (fun z ↦ ENNReal.ofReal (killedDensity Q D (hitScale t n) z y)) x
    have hTlim : Tendsto T atTop (𝓝 (ENNReal.ofReal (killedDensity Q (D \ B) t x y))) := by
      have hlim := ResidualDensity.limit hQ hD hB hx hxB y ht
      have he : Tendsto (fun n : ℕ => hitScale t n) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hitScale_tendsto t,
          Eventually.of_forall fun n => hitScale_pos ht n⟩
      have hcomp := hlim.comp he
      simpa [T, hitTime, Function.comp_def] using hcomp
    have hIlim : Tendsto (fun n : ℕ => ∫⁻ ω in hitEvent D B t n, g ω ∂Q x) atTop
        (𝓝 (∫⁻ ω in hitInfEvent D B t, g ω ∂Q x)) := by
      have hTend : Tendsto (fun n : ℕ => ∫⁻ ω, (hitEvent D B t n).indicator g ω ∂Q x) atTop
          (𝓝 (∫⁻ ω, (hitInfEvent D B t).indicator g ω ∂Q x)) :=
        lintegral_tendsto_of_tendsto_of_monotone
          (fun n => (hg.indicator (hAmeas n)).aemeasurable)
          (ae_of_all _ fun ω m n hmn => by
            dsimp only
            by_cases hm : ω ∈ hitEvent D B t m
            · have hn : ω ∈ hitEvent D B t n := hitEvent_mono D B t hmn hm
              rw [Set.indicator_of_mem hm g, Set.indicator_of_mem hn g]
            · rw [Set.indicator_of_notMem hm g]
              exact zero_le)
          (ae_of_all _ fun ω => tendsto_indicator_hitEvent ht g ω)
      have hEq1 : (fun n : ℕ => ∫⁻ ω, (hitEvent D B t n).indicator g ω ∂Q x) =
          fun n : ℕ => ∫⁻ ω in hitEvent D B t n, g ω ∂Q x := by
        funext n
        exact lintegral_indicator (hAmeas n) g
      have hEq2 : (∫⁻ ω, (hitInfEvent D B t).indicator g ω ∂Q x) =
          ∫⁻ ω in hitInfEvent D B t, g ω ∂Q x :=
        lintegral_indicator hAinfmeas g
      rwa [hEq2, hEq1] at hTend
    have hsumlim : Tendsto (fun n : ℕ => (∫⁻ ω in hitEvent D B t n, g ω ∂Q x) + T n) atTop
        (𝓝 ((∫⁻ ω in hitInfEvent D B t, g ω ∂Q x) +
          ENNReal.ofReal (killedDensity Q (D \ B) t x y))) :=
      hIlim.add hTlim
    have hconstlim : Tendsto (fun n : ℕ => (∫⁻ ω in hitEvent D B t n, g ω ∂Q x) + T n) atTop
        (𝓝 (ENNReal.ofReal (killedDensity Q D t x y))) :=
      Tendsto.congr' (Eventually.of_forall fun n => hsplit n)
        (tendsto_const_nhds (x := ENNReal.ofReal (killedDensity Q D t x y)))
    have hval := tendsto_nhds_unique hsumlim hconstlim
    change ENNReal.ofReal (killedDensity Q D t x y) = ENNReal.ofReal (killedDensity Q (D \ B) t x y) +
      ∫⁻ ω in hitInfEvent D B t, g ω ∂Q x
    rw [← hval, add_comm]

end Kallenberg.Internal.PotentialTheory.HitDensity
