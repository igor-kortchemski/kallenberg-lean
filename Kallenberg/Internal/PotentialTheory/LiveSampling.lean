/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.BoundedStops
public import Kallenberg.Internal.PotentialTheory.StoppedClock
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results: Dominated optional sampling and the potential bound

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.HarmonicMinorants`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.LiveSampling

/-- Dominated optional sampling for a continuous local martingale before a lifetime, at a stopping
time strictly before the lifetime, when values up to the stopping time are bounded by an integrable
random variable. -/
theorem sample {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] [F.IsRightContinuous] {ζ : Ω → WithTop ℝ≥0} {M : ℝ≥0 → Ω → ℝ}
    (hm : IsContinuousLocalMartingaleBefore F P ζ M) {c : ℝ} (h0 : ∀ᵐ ω ∂P, M 0 ω = c)
    {τ : Ω → WithTop ℝ≥0} (hs : IsStoppingTime F τ) (hl : ∀ᵐ ω ∂P, τ ω < ζ ω)
    {g : Ω → ℝ} (hg : Integrable g P)
    (hb : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → |M t ω| ≤ g ω) :
    Integrable (fun ω ↦ M ((τ ω).untopD 0) ω) P ∧
      (∫ ω, M ((τ ω).untopD 0) ω ∂P) = c := by
  classical
  obtain ⟨N, σ, hσ, hprops, hMN⟩ :=
    (Kallenberg.Internal.PotentialTheory.isContinuousLocalMartingaleBefore_iff_exists_bounded_martingale
      (ζ := ζ) (M := M)).1 hm
  let Y : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ stoppedProcess N (σ n) t ω - N 0 ω
  let Fn : ℕ → Ω → ℝ := fun n ω ↦ c + stoppedProcess (Y n) τ (n : ℝ≥0) ω
  have hζpos : ∀ᵐ ω ∂P, 0 < ζ ω := by
    filter_upwards [hl] with ω hω
    exact zero_le.trans_lt hω
  have hN0 : ∀ᵐ ω ∂P, N 0 ω = c := by
    filter_upwards [hMN, h0, hζpos] with ω hMNω h0ω hζω
    rw [← hMNω 0 hζω, h0ω]
  have hMart : ∀ n, Martingale (Y n) F P := fun n ↦ (hprops n).2.1
  have hrcY : ∀ n, ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y n t ω := by
    intro n
    filter_upwards [(hprops n).2.2.1] with ω hω
    exact (hω.sub continuous_const).isRightContinuous
  have hIntStop : ∀ n, Integrable (stoppedProcess (Y n) τ (n : ℝ≥0)) P := by
    intro n
    exact (Kallenberg.Internal.StochasticCalculus.integrable_and_stoppedProcess_ae_eq_condExp
      (hMart n) (hrcY n) hs (n : ℝ≥0)).1
  have hIntegralStop : ∀ n, (∫ ω, stoppedProcess (Y n) τ (n : ℝ≥0) ω ∂P) = 0 := by
    intro n
    obtain ⟨_, hcond⟩ :=
      Kallenberg.Internal.StochasticCalculus.integrable_and_stoppedProcess_ae_eq_condExp
        (hMart n) (hrcY n) hs (n : ℝ≥0)
    calc
      ∫ ω, stoppedProcess (Y n) τ (n : ℝ≥0) ω ∂P
          = ∫ ω, (P[Y n (n : ℝ≥0) | hs.ambientSpace]) ω ∂P := integral_congr_ae hcond
      _ = ∫ ω, Y n (n : ℝ≥0) ω ∂P := by
            refine integral_condExp (μ := P) (m := hs.ambientSpace) (f := Y n (n : ℝ≥0)) ?_
            exact fun A hA ↦ hA.1
      _ = 0 := by
            have hset := (hMart n).setIntegral_eq (i := 0) (j := (n : ℝ≥0))
              zero_le MeasurableSet.univ
            have hY0 : (∫ ω, Y n 0 ω ∂P) = 0 := by
              simp [Y, Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time]
            calc
              ∫ ω, Y n (n : ℝ≥0) ω ∂P = ∫ ω in Set.univ, Y n (n : ℝ≥0) ω ∂P := by simp
              _ = ∫ ω in Set.univ, Y n 0 ω ∂P := hset.symm
              _ = ∫ ω, Y n 0 ω ∂P := by simp
              _ = 0 := hY0
  have hFn_integrable : ∀ n, Integrable (Fn n) P := by
    intro n
    exact (integrable_const c).add (hIntStop n)
  have hFn_integral : ∀ n, (∫ ω, Fn n ω ∂P) = c := by
    intro n
    calc
      ∫ ω, Fn n ω ∂P
          = ∫ ω, (fun _ : Ω => c) ω + stoppedProcess (Y n) τ (n : ℝ≥0) ω ∂P := rfl
      _ = ∫ ω, (fun _ : Ω => c) ω ∂P + ∫ ω, stoppedProcess (Y n) τ (n : ℝ≥0) ω ∂P :=
            integral_add (integrable_const c) (hIntStop n)
      _ = c := by simp [hIntegralStop n]
  have hFn_meas : ∀ n, AEStronglyMeasurable (Fn n) P :=
    fun n ↦ (hFn_integrable n).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ ω ∂P, ‖Fn n ω‖ ≤ g ω := by
    intro n
    filter_upwards [hMN, hN0, hb, hl] with ω hMNω hN0ω hbω hlω
    let s : ℝ≥0 := (min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA
    let u : ℝ≥0 := (min ((s : ℝ≥0) : WithTop ℝ≥0) (σ n ω)).untopA
    have hs_coe : ((s : ℝ≥0) : WithTop ℝ≥0) = min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω) :=
      Kallenberg.Internal.StochasticCalculus.coe_untopA_min _ _
    have hu_coe : ((u : ℝ≥0) : WithTop ℝ≥0) = min ((s : ℝ≥0) : WithTop ℝ≥0) (σ n ω) :=
      Kallenberg.Internal.StochasticCalculus.coe_untopA_min _ _
    have hs_le : ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := hs_coe.le.trans (min_le_right _ _)
    have hu_le_s : ((u : ℝ≥0) : WithTop ℝ≥0) ≤ ((s : ℝ≥0) : WithTop ℝ≥0) :=
      hu_coe.le.trans (min_le_left _ _)
    have hu_le_tau : ((u : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := hu_le_s.trans hs_le
    have hu_lt : ((u : ℝ≥0) : WithTop ℝ≥0) < ζ ω :=
      lt_of_le_of_lt (hu_le_s.trans hs_le) hlω
    have hstopN : stoppedProcess N (σ n) s ω = N u ω := rfl
    have hFn : Fn n ω = M u ω := by
      change c + stoppedProcess (Y n) τ (n : ℝ≥0) ω = M u ω
      rw [show stoppedProcess (Y n) τ (n : ℝ≥0) ω = Y n s ω from rfl]
      change c + (stoppedProcess N (σ n) s ω - N 0 ω) = M u ω
      rw [hstopN, hMNω u hu_lt, hN0ω]
      ring
    rw [hFn]
    exact hbω u hu_le_tau
  have heq_event : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      Fn n ω = M ((τ ω).untopD 0) ω := by
    filter_upwards [hMN, hN0, hl, hσ.tendsto] with ω hMNω hN0ω hlω htend
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_of_lt_of_le hlω le_top))
    have hτ_eq : τ ω = (r : WithTop ℝ≥0) := hr.symm
    have hτ_untop : (τ ω).untopD 0 = r := by rw [hτ_eq, WithTop.untopD_coe]
    have hlr : (r : WithTop ℝ≥0) < ζ ω := by rwa [hτ_eq] at hlω
    have hnorm_n : ∀ᶠ n : ℕ in atTop, r ≤ (n : ℝ≥0) :=
      (tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually (eventually_ge_atTop r)
    have hσ_gt : ∀ᶠ n : ℕ in atTop, (r : WithTop ℝ≥0) < σ n ω :=
      (tendsto_order.1 htend).1 (r : WithTop ℝ≥0) hlr
    filter_upwards [hnorm_n, hσ_gt] with n hn hsn
    let s : ℝ≥0 := (min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA
    let u : ℝ≥0 := (min ((s : ℝ≥0) : WithTop ℝ≥0) (σ n ω)).untopA
    have hs_eq : s = r := by
      simp only [s, hτ_eq]
      rw [Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
      exact min_eq_right hn
    have hu_eq : u = r := by
      simp only [u, hs_eq]
      rw [min_eq_left hsn.le]
      rfl
    have hstopN : stoppedProcess N (σ n) s ω = N u ω := rfl
    have hFn : Fn n ω = M r ω := by
      change c + stoppedProcess (Y n) τ (n : ℝ≥0) ω = M r ω
      rw [show stoppedProcess (Y n) τ (n : ℝ≥0) ω = Y n s ω from rfl]
      change c + (stoppedProcess N (σ n) s ω - N 0 ω) = M r ω
      rw [hstopN, hu_eq, hMNω r hlr, hN0ω]
      ring
    rw [hFn, hτ_untop]
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Fn n ω) atTop
      (𝓝 (M ((τ ω).untopD 0) ω)) := by
    filter_upwards [heq_event] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun n hn ↦ hn.symm)
  have htarget_meas : AEStronglyMeasurable (fun ω ↦ M ((τ ω).untopD 0) ω) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hFn_meas hconv
  have htarget_bound : ∀ᵐ ω ∂P, ‖M ((τ ω).untopD 0) ω‖ ≤ g ω := by
    filter_upwards [heq_event, ae_all_iff.2 hbound] with ω hω hbnd
    obtain ⟨n, hn⟩ := hω.exists
    rw [← hn]
    exact hbnd n
  have htarget_int : Integrable (fun ω ↦ M ((τ ω).untopD 0) ω) P :=
    hg.mono' htarget_meas htarget_bound
  have hconv_int : Tendsto (fun n : ℕ => ∫ ω, Fn n ω ∂P) atTop
      (𝓝 (∫ ω, M ((τ ω).untopD 0) ω ∂P)) :=
    tendsto_integral_of_dominated_convergence g hFn_meas hg hbound hconv
  have hconst : Tendsto (fun n : ℕ => ∫ ω, Fn n ω ∂P) atTop (𝓝 c) := by
    have hfun : (fun n : ℕ => ∫ ω, Fn n ω ∂P) = fun _ => c := funext hFn_integral
    rw [hfun]
    exact tendsto_const_nhds
  exact ⟨htarget_int, tendsto_nhds_unique hconv_int hconst⟩

private lemma tendsto_ofReal_min_terminalValue {Ω : Type*} {A : ℝ≥0 → Ω → ℝ}
    {σ : ℕ → Ω → WithTop ℝ≥0} {ζ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hmono : Monotone fun t : ℝ≥0 => A t ω)
    (hcont : Continuous fun t : ℝ≥0 => A t ω)
    (hconst : ∀ s t : ℝ≥0, ζ ω ≤ (s : WithTop ℝ≥0) → s ≤ t → A t ω = A s ω)
    (hσmono : Monotone fun n : ℕ => σ n ω)
    (hσtend : Tendsto (fun n : ℕ => σ n ω) atTop (𝓝 (ζ ω))) :
    Tendsto (fun n : ℕ =>
        ENNReal.ofReal (A ((min ((n : ℝ≥0) : WithTop ℝ≥0) (σ n ω)).untopA) ω)) atTop
      (𝓝 (terminalValue A ω)) := by
  let tn : ℕ → ℝ≥0 := fun n => (min ((n : ℝ≥0) : WithTop ℝ≥0) (σ n ω)).untopA
  have htn_coe (n : ℕ) : ((tn n : ℝ≥0) : WithTop ℝ≥0) =
      min ((n : ℝ≥0) : WithTop ℝ≥0) (σ n ω) :=
    Kallenberg.Internal.StochasticCalculus.coe_untopA_min _ _
  have htn_mono : Monotone tn := by
    intro n m hnm
    apply WithTop.coe_le_coe.1
    rw [htn_coe n, htn_coe m]
    exact min_le_min (WithTop.coe_le_coe.2 (Nat.cast_le.2 hnm)) (hσmono hnm)
  have hb_mono : Monotone fun n : ℕ => ENNReal.ofReal (A (tn n) ω) :=
    fun _ _ hnm => ENNReal.ofReal_le_ofReal (hmono (htn_mono hnm))
  have hsup_le : (⨆ n : ℕ, ENNReal.ofReal (A (tn n) ω)) ≤ terminalValue A ω := by
    refine iSup_le fun n => ?_
    exact le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (A t ω)) (tn n)
  have hterm_le : terminalValue A ω ≤ ⨆ n : ℕ, ENNReal.ofReal (A (tn n) ω) := by
    refine iSup_le fun t => ?_
    have h_t_le (ht_lt : (t : WithTop ℝ≥0) < ζ ω) :
        ENNReal.ofReal (A t ω) ≤ ⨆ n : ℕ, ENNReal.ofReal (A (tn n) ω) := by
      have h_n : ∀ᶠ n : ℕ in atTop, (t : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := by
        have h_f_tend : Tendsto (fun n : ℕ => ((n : ℝ≥0) : WithTop ℝ≥0)) atTop (𝓝 ⊤) :=
          (WithTop.tendsto_coe_atTop (ι := ℝ≥0)).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
        exact ((tendsto_order.1 h_f_tend).1 (t : WithTop ℝ≥0) (WithTop.coe_lt_top t)).mono
          fun _ hn => hn.le
      have h_s : ∀ᶠ n : ℕ in atTop, (t : WithTop ℝ≥0) < σ n ω :=
        (tendsto_order.1 hσtend).1 (t : WithTop ℝ≥0) ht_lt
      have h_le_min : ∀ᶠ n : ℕ in atTop, (t : WithTop ℝ≥0) ≤
          min ((n : ℝ≥0) : WithTop ℝ≥0) (σ n ω) :=
        (h_n.and h_s).mono fun n hn => le_min hn.1 hn.2.le
      obtain ⟨n, hn⟩ := h_le_min.exists
      have htn_ge : t ≤ tn n := by
        apply WithTop.coe_le_coe.1
        rwa [htn_coe n]
      exact le_trans (ENNReal.ofReal_le_ofReal (hmono htn_ge))
        (le_iSup (fun n : ℕ => ENNReal.ofReal (A (tn n) ω)) n)
    by_cases htop : ζ ω = ⊤
    · apply h_t_le
      rw [htop]
      exact WithTop.coe_lt_top t
    · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp htop
      have hζeq : ζ ω = (c : WithTop ℝ≥0) := hc.symm
      by_cases htc : t < c
      · apply h_t_le
        rw [hζeq]
        exact WithTop.coe_lt_coe.2 htc
      · have hct : c ≤ t := le_of_not_gt htc
        have hAtc : A t ω = A c ω := hconst c t (by rw [hζeq]) hct
        have hσtend_c : Tendsto (fun n : ℕ => σ n ω) atTop (𝓝 (c : WithTop ℝ≥0)) := by
          simpa [hζeq] using hσtend
        have h_f_tend : Tendsto (fun n : ℕ => ((n : ℝ≥0) : WithTop ℝ≥0)) atTop (𝓝 ⊤) :=
          (WithTop.tendsto_coe_atTop (ι := ℝ≥0)).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
        have h_min_tend : Tendsto
            (fun n : ℕ => min ((n : ℝ≥0) : WithTop ℝ≥0) (σ n ω)) atTop
            (𝓝 (c : WithTop ℝ≥0)) := by
          have hmin : min (⊤ : WithTop ℝ≥0) (c : WithTop ℝ≥0) = (c : WithTop ℝ≥0) :=
            min_eq_right (le_top : (c : WithTop ℝ≥0) ≤ ⊤)
          have hbase := h_f_tend.min hσtend_c
          rw [hmin] at hbase
          exact hbase
        have h_tn_tend : Tendsto tn atTop (𝓝 c) := by
          have h_untop_coe : (c : WithTop ℝ≥0).untopA = c := by
            have h := Kallenberg.Internal.StochasticCalculus.coe_untopA_min c (⊤ : WithTop ℝ≥0)
            rw [min_top_right] at h
            exact WithTop.coe_injective h
          have h_untop : Tendsto
              (fun n : ℕ => (min ((n : ℝ≥0) : WithTop ℝ≥0) (σ n ω)).untopA) atTop
              (𝓝 ((c : WithTop ℝ≥0).untopA)) :=
            (WithTop.tendsto_untopA (a := (c : WithTop ℝ≥0)) WithTop.coe_ne_top).comp h_min_tend
          rw [h_untop_coe] at h_untop
          simpa [tn] using h_untop
        have hA_tend : Tendsto (fun n : ℕ => A (tn n) ω) atTop (𝓝 (A c ω)) :=
          (hcont.tendsto c).comp h_tn_tend
        have hof_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (A (tn n) ω)) atTop
            (𝓝 (ENNReal.ofReal (A c ω))) :=
          (ENNReal.continuous_ofReal.tendsto (A c ω)).comp hA_tend
        rw [hAtc]
        refine le_of_tendsto hof_tend (Eventually.of_forall fun n => ?_)
        exact le_iSup (fun n : ℕ => ENNReal.ofReal (A (tn n) ω)) n
  have hsup : (⨆ n : ℕ, ENNReal.ofReal (A (tn n) ω)) = terminalValue A ω :=
    le_antisymm hsup_le hterm_le
  rw [← hsup]
  exact tendsto_atTop_iSup hb_mono

/-- The potential of a continuous additive functional of killed Brownian motion is bounded by the
starting value of a continuous local martingale on the live interval that dominates the functional
and starts at that value. -/
theorem bound {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsKilledAdditiveFunctional Q D A) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    {M : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hm : IsContinuousLocalMartingaleBefore
      (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (Q x)
      (domainExitTime D) M) {c : ℝ} (h0 : ∀ᵐ ω ∂Q x, M 0 ω = c)
    (hb : ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω → A t ω ≤ M t ω) :
    additivePotential Q A 0 x ≤ ENNReal.ofReal c := by
  classical
  have hprob : IsProbabilityMeasure (Q x) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  have hrc : (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).IsRightContinuous := by
    unfold Filtration.pathRightCont
    infer_instance
  let hrcI : (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).IsRightContinuous := hrc
  obtain ⟨N, σ, hσ, hprops, hMN⟩ :=
    (Kallenberg.Internal.PotentialTheory.isContinuousLocalMartingaleBefore_iff_exists_bounded_martingale
      (ζ := domainExitTime D) (M := M)).1 hm
  have hpos : ∀ᵐ ω ∂Q x, 0 < domainExitTime D ω := by
    filter_upwards [(Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x]
      with ω hω0
    exact Kallenberg.Internal.PotentialTheory.domainExitTime_pos_of_mem hD (by rw [hω0]; exact hx)
  have hN0 : ∀ᵐ ω ∂Q x, N 0 ω = c := by
    filter_upwards [hMN, h0, hpos] with ω hMNω h0ω hposω
    rw [← hMNω 0 hposω, h0ω]
  let Y : ℕ → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun n t ω => stoppedProcess N (σ n) t ω - N 0 ω
  let Fn : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun n ω => c + Y n (n : ℝ≥0) ω
  have hMart : ∀ n, Martingale (Y n)
      (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (Q x) :=
    fun n => (hprops n).2.1
  have hFn_integrable : ∀ n, Integrable (Fn n) (Q x) := by
    intro n
    exact (integrable_const c).add ((hMart n).integrable (n : ℝ≥0))
  have hFn_integral : ∀ n, (∫ ω, Fn n ω ∂Q x) = c := by
    intro n
    have hYint : (∫ ω, Y n (n : ℝ≥0) ω ∂Q x) = 0 := by
      have hset := (hMart n).setIntegral_eq (i := 0) (j := (n : ℝ≥0))
        zero_le MeasurableSet.univ
      have hY0 : (∫ ω, Y n 0 ω ∂Q x) = 0 := by
        simp [Y, Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time]
      calc
        ∫ ω, Y n (n : ℝ≥0) ω ∂Q x = ∫ ω in Set.univ, Y n (n : ℝ≥0) ω ∂Q x := by simp
        _ = ∫ ω in Set.univ, Y n 0 ω ∂Q x := hset.symm
        _ = ∫ ω, Y n 0 ω ∂Q x := by simp
        _ = 0 := hY0
    calc
      ∫ ω, Fn n ω ∂Q x = ∫ ω, (fun _ => c) ω + Y n (n : ℝ≥0) ω ∂Q x := rfl
      _ = ∫ ω, (fun _ => c) ω ∂Q x + ∫ ω, Y n (n : ℝ≥0) ω ∂Q x :=
            integral_add (integrable_const c) ((hMart n).integrable (n : ℝ≥0))
      _ = c := by simp [hYint]
  have hgood : ∀ᵐ ω ∂Q x,
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω → M t ω = N t ω) ∧
      M 0 ω = c ∧ N 0 ω = c ∧ 0 < domainExitTime D ω ∧
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω → A t ω ≤ M t ω) ∧
      A 0 ω = 0 ∧
      (Monotone fun t : ℝ≥0 => A t ω) ∧
      (Continuous fun t : ℝ≥0 => A t ω) ∧
      (∀ s t : ℝ≥0, domainExitTime D ω ≤ (s : WithTop ℝ≥0) → s ≤ t → A t ω = A s ω) ∧
      (∀ n, σ n ω < domainExitTime D ω) ∧
      Monotone (fun n : ℕ => σ n ω) ∧
      Tendsto (fun n : ℕ => σ n ω) atTop (𝓝 (domainExitTime D ω)) := by
    filter_upwards [hMN, h0, hN0, hpos, hb, hA.ae_zero ⟨x, hx⟩,
      hA.ae_monotone ⟨x, hx⟩, hA.ae_continuous ⟨x, hx⟩, hA.ae_eq_of_lifetime_le ⟨x, hx⟩,
      hσ.lt, hσ.mono, hσ.tendsto] with ω hMNω h0ω hN0ω hposω hbω hA0ω hAmonoω hAcontω
        hAconstω hσltω hσmonoω hσtendω
    refine ⟨hMNω, h0ω, hN0ω, hposω, hbω, hA0ω, hAmonoω, hAcontω, hAconstω, ?_, hσmonoω, hσtendω⟩
    intro n
    exact hσltω hposω n
  have hderived : ∀ᵐ ω ∂Q x, ∀ n : ℕ,
      ENNReal.ofReal (A ((min ((n : ℝ≥0) : WithTop ℝ≥0) (σ n ω)).untopA) ω) ≤
          ENNReal.ofReal (Fn n ω) ∧
      0 ≤ Fn n ω := by
    filter_upwards [hgood] with ω hg
    rcases hg with ⟨hMNω, h0ω, hN0ω, hposω, hbω, hA0ω, hAmonoω, hAcontω, hAconstω,
      hσltω, hσmonoω, hσtendω⟩
    intro n
    let u : ℝ≥0 := (min ((n : ℝ≥0) : WithTop ℝ≥0) (σ n ω)).untopA
    have hu_coe : ((u : ℝ≥0) : WithTop ℝ≥0) =
        min ((n : ℝ≥0) : WithTop ℝ≥0) (σ n ω) :=
      Kallenberg.Internal.StochasticCalculus.coe_untopA_min _ _
    have hu_lt : ((u : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω := by
      rw [hu_coe]
      exact (min_le_right _ _).trans_lt (hσltω n)
    have hA_nonneg : 0 ≤ A u ω := by
      have hle : A 0 ω ≤ A u ω := hAmonoω (zero_le : (0 : ℝ≥0) ≤ u)
      rwa [hA0ω] at hle
    have hFn_eq : Fn n ω = M u ω := by
      have hNstop : stoppedProcess N (σ n) (n : ℝ≥0) ω = N u ω := rfl
      change c + (stoppedProcess N (σ n) (n : ℝ≥0) ω - N 0 ω) = M u ω
      rw [hNstop, ← hMNω u hu_lt, ← hN0ω]
      ring
    have hle : A u ω ≤ Fn n ω := by
      rw [hFn_eq]
      exact hbω u hu_lt
    exact ⟨ENNReal.ofReal_le_ofReal hle, hA_nonneg.trans hle⟩
  have hFn_nonneg : ∀ n, ∀ᵐ ω ∂Q x, 0 ≤ Fn n ω := by
    intro n
    filter_upwards [hderived] with ω hω
    exact (hω n).2
  have hA_tend : ∀ᵐ ω ∂Q x,
      Tendsto (fun n : ℕ =>
          ENNReal.ofReal (A ((min ((n : ℝ≥0) : WithTop ℝ≥0) (σ n ω)).untopA) ω)) atTop
        (𝓝 (terminalValue A ω)) := by
    filter_upwards [hgood] with ω hg
    rcases hg with ⟨hMNω, h0ω, hN0ω, hposω, hbω, hA0ω, hAmonoω, hAcontω, hAconstω,
      hσltω, hσmonoω, hσtendω⟩
    exact tendsto_ofReal_min_terminalValue hAmonoω hAcontω hAconstω hσmonoω hσtendω
  have h_mono_ae : ∀ᵐ ω ∂Q x,
      terminalValue A ω ≤ liminf (fun n : ℕ => ENNReal.ofReal (Fn n ω)) atTop := by
    filter_upwards [hA_tend, hderived] with ω htendω hderivedω
    have hliminf :
        liminf (fun n : ℕ =>
            ENNReal.ofReal (A ((min ((n : ℝ≥0) : WithTop ℝ≥0) (σ n ω)).untopA) ω)) atTop =
          terminalValue A ω :=
      htendω.liminf_eq
    rw [← hliminf]
    exact liminf_le_liminf (Eventually.of_forall fun n => (hderivedω n).1)
  have hmeas_f : ∀ n : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (Fn n ω)) (Q x) := by
    intro n
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hFn_integrable n).aemeasurable
  have hFn_lintegral : ∀ n : ℕ, (∫⁻ ω, ENNReal.ofReal (Fn n ω) ∂Q x) = ENNReal.ofReal c := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hFn_integrable n) (hFn_nonneg n),
      hFn_integral n]
  have hliminf_eq :
      liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (Fn n ω) ∂Q x) atTop = ENNReal.ofReal c := by
    have hfun : (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (Fn n ω) ∂Q x) =
        fun _ => ENNReal.ofReal c := funext hFn_lintegral
    rw [hfun]
    exact tendsto_const_nhds.liminf_eq
  have h_fatou := lintegral_liminf_le'
    (μ := Q x) (f := fun n ω => ENNReal.ofReal (Fn n ω)) (u := atTop) hmeas_f
  calc
    additivePotential Q A 0 x = ∫⁻ ω, terminalValue A ω ∂Q x :=
      Kallenberg.Internal.PotentialTheory.StoppedClock.total hQ hD hA hx
    _ ≤ ∫⁻ ω, liminf (fun n : ℕ => ENNReal.ofReal (Fn n ω)) atTop ∂Q x :=
        lintegral_mono_ae h_mono_ae
    _ ≤ liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (Fn n ω) ∂Q x) atTop := h_fatou
    _ = ENNReal.ofReal c := hliminf_eq

end Kallenberg.Internal.PotentialTheory.LiveSampling
