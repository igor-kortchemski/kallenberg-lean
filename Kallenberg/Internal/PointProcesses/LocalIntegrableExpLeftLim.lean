/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Poisson
public import Kallenberg.Internal.Discounted.OrthogonalTimes
public import Kallenberg.Internal.PointProcesses.GoodVersionAndMassProcess
public import Kallenberg.Internal.PointProcesses.StationaryPoissonCriteria
public import Kallenberg.Internal.PointProcesses.StationaryHalfLine
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # LocalIntegrableExpLeftLim

Local integrability of the mass process of a compensated time random measure and the identity for
the integral of the exponential of its left limit. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- The constant sequence `n ↦ n` is a localizing sequence. -/
private lemma isLocalizingSequence_const_nat {Ω : Type*} {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) :
    IsLocalizingSequence 𝓕 (fun (n : ℕ) (_ : Ω) => ((n : ℝ≥0) : WithTop ℝ≥0)) P where
  isStoppingTime n := isStoppingTime_const 𝓕 (n : ℝ≥0)
  mono := ae_of_all _ fun _ m n hmn => by
    show (m : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast hmn)
  tendsto_top := by
    have h : Tendsto (fun n : ℕ => ((n : ℝ≥0) : WithTop ℝ≥0)) atTop (𝓝 ⊤) := by
      rw [WithTop.tendsto_nhds_top_iff]
      intro a
      obtain ⟨N, hN⟩ := exists_nat_ge a
      have hN' : a < ((N + 1 : ℕ) : ℝ≥0) :=
        lt_of_le_of_lt hN (by exact_mod_cast Nat.lt_succ_self N)
      filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
      exact WithTop.coe_lt_coe.mpr (hN'.trans_le (by exact_mod_cast hn))
    exact ae_of_all _ fun _ => h

/-- A linear increasing process is locally integrable. -/
lemma hasLocallyIntegrableLimit_const_mul_time {Ω : Type*} {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ≥0) :
    HasLocallyIntegrableLimit 𝓕 P (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)) := by
  refine ⟨fun n _ => ((n : ℝ≥0) : WithTop ℝ≥0), isLocalizingSequence_const_nat 𝓕 P, fun n => ?_⟩
  have hbdd : ∀ ω, terminalValue (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) => (c : ℝ) * (t : ℝ))
      (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0))) ω ≤ ENNReal.ofReal ((c : ℝ) * (n : ℝ)) := by
    intro ω
    refine iSup_le fun t => ?_
    have hmin : min t (n : ℝ≥0) ≤ n := min_le_right _ _
    have hval : stoppedProcess (fun (t : ℝ≥0) (_ : Ω) => (c : ℝ) * (t : ℝ))
        (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) t ω = (c : ℝ) * ((min t (n : ℝ≥0) : ℝ≥0) : ℝ) := by
      simp only [stoppedProcess]
      have hne : min (t : WithTop ℝ≥0) ((n : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      have hminval : (min (t : WithTop ℝ≥0) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA = min t (n : ℝ≥0) := by
        have hcoe : ((min (t : WithTop ℝ≥0) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : WithTop ℝ≥0) =
            (min t (n : ℝ≥0) : WithTop ℝ≥0) := by
          rw [WithTop.untopA_eq_untop hne]
          simp
        exact WithTop.coe_inj.mp hcoe
      rw [hminval]
    rw [hval]
    have hminR : ((min t (n : ℝ≥0) : ℝ≥0) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hmin
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      hminR (NNReal.coe_nonneg c))
  calc ∫⁻ ω, terminalValue (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) => (c : ℝ) * (t : ℝ))
        (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0))) ω ∂P
      ≤ ∫⁻ _ : Ω, ENNReal.ofReal ((c : ℝ) * (n : ℝ)) ∂P := lintegral_mono hbdd
    _ = ENNReal.ofReal ((c : ℝ) * (n : ℝ)) * P Set.univ := lintegral_const _
    _ < ∞ := by
      rw [measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top

/-- If a `WithTop` number is bounded by a finite number, its `untopA` is bounded by it. -/
private lemma untopA_le_of_le_coe {τ : WithTop ℝ≥0} {t : ℝ≥0}
    (h : τ ≤ (t : WithTop ℝ≥0)) : τ.untopA ≤ t := by
  have hne : τ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top h
  have h' : ((τ.untopA : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
    simpa [WithTop.untopA_eq_untop hne, WithTop.coe_untop _ hne] using h
  exact WithTop.coe_le_coe.mp h'

/-- `untopA` of a finite `WithTop` number is the number itself. -/
private lemma untopA_coe (n : ℝ≥0) : (((n : ℝ≥0) : WithTop ℝ≥0).untopA) = n := by
  have hne : ((n : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ := WithTop.coe_ne_top
  rw [WithTop.untopA_eq_untop hne]
  apply WithTop.coe_inj.mp
  rw [WithTop.coe_untop _ hne]

/-- The stopped value at a constant deterministic time is the process at the clamped time. -/
private lemma stoppedProcess_const_apply {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (n t : ℝ≥0) (ω : Ω) :
    stoppedProcess X (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) t ω = X (min t n) ω := by
  simp only [stoppedProcess]
  have hne : min (t : WithTop ℝ≥0) ((n : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have hcoe : ((min (t : WithTop ℝ≥0) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : WithTop ℝ≥0) =
      (min t n : ℝ≥0) := by
    rw [WithTop.untopA_eq_untop hne]
    simp
  exact congrArg (fun x : ℝ≥0 => X x ω) (WithTop.coe_inj.mp hcoe)

/-- A linear increasing process stopped at a stopping time is integrable at every fixed time. -/
private lemma integrable_stoppedProcess_const_mul_time {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {c : ℝ≥0} {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) (t : ℝ≥0) :
    Integrable (stoppedProcess (fun (s : ℝ≥0) (_ : Ω) => (c : ℝ) * (s : ℝ)) ρ t) P := by
  have hρm : Measurable ρ := (IsStoppingTime.measurable hρ).mono
    (IsStoppingTime.measurableSpace_le hρ) le_rfl
  have hτm : Measurable (fun ω => (min (t : WithTop ℝ≥0) (ρ ω)).untopA) :=
    (measurable_const.min hρm).untopA
  have hfun : (fun ω => stoppedProcess (fun (s : ℝ≥0) (_ : Ω) => (c : ℝ) * (s : ℝ)) ρ t ω) =
      fun ω => (c : ℝ) * ((min (t : WithTop ℝ≥0) (ρ ω)).untopA : ℝ) := by
    funext ω
    simp [stoppedProcess]
  have hmeas_sp : Measurable
      (stoppedProcess (fun (s : ℝ≥0) (_ : Ω) => (c : ℝ) * (s : ℝ)) ρ t) := by
    rw [show (stoppedProcess (fun (s : ℝ≥0) (_ : Ω) => (c : ℝ) * (s : ℝ)) ρ t : Ω → ℝ) =
        fun ω => (c : ℝ) * ((min (t : WithTop ℝ≥0) (ρ ω)).untopA : ℝ) from hfun]
    exact measurable_const.mul (measurable_coe_nnreal_real.comp hτm)
  refine Integrable.of_bound hmeas_sp.aestronglyMeasurable ((c : ℝ) * (t : ℝ)) ?_
  filter_upwards [] with ω
  have hp := congrFun hfun ω
  have hle : (min (t : WithTop ℝ≥0) (ρ ω)).untopA ≤ t :=
    untopA_le_of_le_coe (min_le_left _ _)
  have hnonneg : 0 ≤ (c : ℝ) * ((min (t : WithTop ℝ≥0) (ρ ω)).untopA : ℝ) := by positivity
  rw [hp, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (NNReal.coe_nonneg c)

/-- The mass process of a time random measure equipped with a linear compensator is locally
integrable. -/
private lemma hasLocallyIntegrableLimit_massProcess_of_isCompensator {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {ξ : Ω → Measure ℝ≥0}
    (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsTimeRandomMeasure ξ) (hadapt : Adapted 𝓕 (massProcess ξ))
    (c : ℝ≥0) (hcomp : IsCompensator 𝓕 P (massProcess ξ) (fun t (_ : Ω) => (c : ℝ) * (t : ℝ))) :
    HasLocallyIntegrableLimit 𝓕 P (massProcess ξ) := by
  let X : ℝ≥0 → Ω → ℝ := massProcess ξ
  let Y : ℝ≥0 → Ω → ℝ := fun t (_ : Ω) => (c : ℝ) * (t : ℝ)
  have hXinc : IsIncreasingProcess 𝓕 X :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 ξ hξ hadapt).1
  have hXmono : ∀ ω, Monotone (X · ω) := hXinc.mono
  have hX0 : ∀ ω, X 0 ω = 0 := hXinc.zero
  have hY0 : ∀ ω, Y 0 ω = 0 := fun ω => by simp [Y]
  have hXnn : ∀ t ω, 0 ≤ X t ω := fun t ω => by simp [X, massProcess]
  have hXstrong : StronglyAdapted 𝓕 X := fun t => (hadapt t).stronglyMeasurable
  obtain ⟨ρ, hρloc, hmart⟩ := hcomp.isLocalMartingale.exists_localizing
  have hρmono := hρloc.mono
  have hρtend := hρloc.tendsto_top
  have hXk_adapted (k : ℕ) : StronglyAdapted 𝓕 (stoppedProcess X (ρ k)) :=
    Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc h𝓕 hXstrong
      (ae_of_all _ hXinc.isRightContinuous) (hρloc.isStoppingTime k)
  have hXn_fin (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (X (n : ℝ≥0) ω) ∂P < ∞ := by
    let g : ℕ → Ω → ℝ≥0∞ := fun k ω =>
      ENNReal.ofReal (stoppedProcess X (ρ k) (n : ℝ≥0) ω)
    have hg_meas : ∀ k, Measurable (g k) := fun k => by
      have hsm : StronglyMeasurable[𝓕 (n : ℝ≥0)] (stoppedProcess X (ρ k) (n : ℝ≥0)) :=
        hXk_adapted k (n : ℝ≥0)
      have hm : Measurable (stoppedProcess X (ρ k) (n : ℝ≥0)) :=
        hsm.measurable.mono (𝓕.le (n : ℝ≥0)) le_rfl
      exact ENNReal.measurable_ofReal.comp hm
    have hg_mono : ∀ᵐ ω ∂P, Monotone fun k => g k ω := by
      filter_upwards [hρmono] with ω hω k m hkm
      have hminle : min ((n : ℝ≥0) : WithTop ℝ≥0) (ρ k ω) ≤ min ((n : ℝ≥0) : WithTop ℝ≥0) (ρ m ω) :=
        min_le_min_left _ (hω hkm)
      have hne2 : min ((n : ℝ≥0) : WithTop ℝ≥0) (ρ m ω) ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      exact ENNReal.ofReal_le_ofReal (hXmono ω (WithTop.untopA_mono hne2 hminle))
    have hsup : ∀ᵐ ω ∂P, (⨆ k, g k ω) = ENNReal.ofReal (X (n : ℝ≥0) ω) := by
      filter_upwards [hρtend] with ω hω
      have hev : ∀ᶠ k in atTop, ((n : ℝ≥0) : WithTop ℝ≥0) < ρ k ω :=
        (WithTop.tendsto_nhds_top_iff (fun k => ρ k ω)).1 hω (n : ℝ≥0)
      obtain ⟨K, hK⟩ := eventually_atTop.mp hev
      apply le_antisymm
      · refine iSup_le fun k => ?_
        have hle : min ((n : ℝ≥0) : WithTop ℝ≥0) (ρ k ω) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := min_le_left _ _
        have hunt : (min ((n : ℝ≥0) : WithTop ℝ≥0) (ρ k ω)).untopA ≤ (n : ℝ≥0) :=
          untopA_le_of_le_coe hle
        exact ENNReal.ofReal_le_ofReal (hXmono ω hunt)
      · have hKle : (min ((n : ℝ≥0) : WithTop ℝ≥0) (ρ K ω)).untopA = (n : ℝ≥0) := by
          have hlt : ((n : ℝ≥0) : WithTop ℝ≥0) < ρ K ω := hK K le_rfl
          rw [min_eq_left hlt.le]
          exact untopA_coe (n : ℝ≥0)
        have hgK : g K ω = ENNReal.ofReal (X (n : ℝ≥0) ω) := by
          simp only [g, stoppedProcess]
          rw [hKle]
        rw [← hgK]
        exact le_iSup (fun k => g k ω) K
    have hg_bound (k : ℕ) : ∫⁻ ω, g k ω ∂P ≤ ENNReal.ofReal ((c : ℝ) * (n : ℝ)) := by
      have hZeq : (fun ω => stoppedProcess (fun t ω => X t ω - Y t ω) (ρ k) (n : ℝ≥0) ω -
            (X 0 ω - Y 0 ω)) =
          fun ω => stoppedProcess X (ρ k) (n : ℝ≥0) ω - stoppedProcess Y (ρ k) (n : ℝ≥0) ω := by
        funext ω
        simp [stoppedProcess, hX0, hY0]
      have hXk_int : Integrable (stoppedProcess X (ρ k) (n : ℝ≥0)) P := by
        have hZint0 : Integrable (fun ω => stoppedProcess (fun t ω => X t ω - Y t ω) (ρ k)
            (n : ℝ≥0) ω - (X 0 ω - Y 0 ω)) P := (hmart k).integrable (n : ℝ≥0)
        have hZint : Integrable (fun ω => stoppedProcess X (ρ k) (n : ℝ≥0) ω -
            stoppedProcess Y (ρ k) (n : ℝ≥0) ω) P := by
          rwa [← hZeq]
        have hYk_int := integrable_stoppedProcess_const_mul_time (P := P) (c := c)
          (hρloc.isStoppingTime k) (n : ℝ≥0)
        have hadd := hYk_int.add hZint
        have hEqfun2 : (stoppedProcess (fun (s : ℝ≥0) (_ : Ω) => (c : ℝ) * (s : ℝ))
              (ρ k) (n : ℝ≥0) + fun ω => stoppedProcess X (ρ k) (n : ℝ≥0) ω -
                stoppedProcess Y (ρ k) (n : ℝ≥0) ω) =
            stoppedProcess X (ρ k) (n : ℝ≥0) := by
          funext ω
          simp [Y]
        rwa [hEqfun2] at hadd
      have hYk_int := integrable_stoppedProcess_const_mul_time (P := P) (c := c)
        (hρloc.isStoppingTime k) (n : ℝ≥0)
      have hint_eq : ∫ ω, stoppedProcess X (ρ k) (n : ℝ≥0) ω ∂P =
          ∫ ω, stoppedProcess Y (ρ k) (n : ℝ≥0) ω ∂P := by
        have hcond := (hmart k).condExp_ae_eq (i := (0 : ℝ≥0)) (j := (n : ℝ≥0)) (by exact_mod_cast Nat.zero_le n : (0 : ℝ≥0) ≤ (n : ℝ≥0))
        have hzero : ∫ ω, (fun t ω => stoppedProcess (fun s ω => X s ω - Y s ω) (ρ k) t ω -
            (X 0 ω - Y 0 ω)) (n : ℝ≥0) ω ∂P = 0 := by
          calc ∫ ω, (fun t ω => stoppedProcess (fun s ω => X s ω - Y s ω) (ρ k) t ω -
                (X 0 ω - Y 0 ω)) (n : ℝ≥0) ω ∂P
              = ∫ ω, P[(fun t ω => stoppedProcess (fun s ω => X s ω - Y s ω) (ρ k) t ω -
                (X 0 ω - Y 0 ω)) (n : ℝ≥0) | 𝓕 0] ω ∂P :=
                (integral_condExp (𝓕.le 0)).symm
            _ = ∫ ω, (fun t ω => stoppedProcess (fun s ω => X s ω - Y s ω) (ρ k) t ω -
                (X 0 ω - Y 0 ω)) (0 : ℝ≥0) ω ∂P := integral_congr_ae hcond
            _ = 0 := by
                simp [stoppedProcess, hX0, hY0]
        rw [hZeq, integral_sub hXk_int hYk_int] at hzero
        linarith
      have hYk_le : ∀ ω, stoppedProcess Y (ρ k) (n : ℝ≥0) ω ≤ (c : ℝ) * (n : ℝ) := by
        intro ω
        have hle : (min ((n : ℝ≥0) : WithTop ℝ≥0) (ρ k ω)).untopA ≤ (n : ℝ≥0) :=
          untopA_le_of_le_coe (min_le_left _ _)
        simp only [Y, stoppedProcess]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (NNReal.coe_nonneg c)
      have hY_bound : ∫ ω, stoppedProcess Y (ρ k) (n : ℝ≥0) ω ∂P ≤ (c : ℝ) * (n : ℝ) := by
        calc ∫ ω, stoppedProcess Y (ρ k) (n : ℝ≥0) ω ∂P
            ≤ ∫ _ : Ω, (c : ℝ) * (n : ℝ) ∂P :=
              integral_mono hYk_int (integrable_const _) hYk_le
          _ = (c : ℝ) * (n : ℝ) := by simp
      have hXk_nonneg : ∀ ω, 0 ≤ stoppedProcess X (ρ k) (n : ℝ≥0) ω := fun ω => by
        simp [stoppedProcess, X, massProcess]
      calc ∫⁻ ω, g k ω ∂P
          = ENNReal.ofReal (∫ ω, stoppedProcess X (ρ k) (n : ℝ≥0) ω ∂P) := by
              simpa [g] using (ofReal_integral_eq_lintegral_ofReal hXk_int
                (Eventually.of_forall hXk_nonneg)).symm
        _ = ENNReal.ofReal (∫ ω, stoppedProcess Y (ρ k) (n : ℝ≥0) ω ∂P) := by rw [hint_eq]
        _ ≤ ENNReal.ofReal ((c : ℝ) * (n : ℝ)) := ENNReal.ofReal_le_ofReal hY_bound
    calc ∫⁻ ω, ENNReal.ofReal (X (n : ℝ≥0) ω) ∂P
        = ∫⁻ ω, ⨆ k, g k ω ∂P := (lintegral_congr_ae hsup).symm
      _ = ⨆ k, ∫⁻ ω, g k ω ∂P := lintegral_iSup' (fun k => (hg_meas k).aemeasurable) hg_mono
      _ ≤ ENNReal.ofReal ((c : ℝ) * (n : ℝ)) := iSup_le hg_bound
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ⟨fun n _ => ((n : ℝ≥0) : WithTop ℝ≥0), isLocalizingSequence_const_nat 𝓕 P, fun n => ?_⟩
  have hterm : terminalValue (stoppedProcess X (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0))) =
      fun ω => ENNReal.ofReal (X (n : ℝ≥0) ω) := by
    funext ω
    change (⨆ t : ℝ≥0, ENNReal.ofReal (stoppedProcess X (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) t ω)) =
      ENNReal.ofReal (X (n : ℝ≥0) ω)
    apply le_antisymm
    · refine iSup_le fun t => ?_
      rw [stoppedProcess_const_apply]
      exact ENNReal.ofReal_le_ofReal (hXmono ω (min_le_right _ _))
    · have hval : stoppedProcess X (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) (n : ℝ≥0) ω = X (n : ℝ≥0) ω := by
        rw [stoppedProcess_const_apply]
        simp
      rw [← hval]
      exact le_iSup (fun t => ENNReal.ofReal (stoppedProcess X
        (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) t ω)) (n : ℝ≥0)
  change HasIntegrableLimit P (stoppedProcess X (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)))
  change ∫⁻ ω, terminalValue (stoppedProcess X (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0))) ω ∂P < ∞
  rw [hterm]
  exact hXn_fin n

/-- The path measure of a linear increasing path is a multiple of Lebesgue measure. -/
private lemma pathMeasure_const_mul_time (c : ℝ≥0) :
    pathMeasure (fun t : ℝ≥0 => (c : ℝ) * (t : ℝ)) = c • lebesgueNNReal := by
  have hmono : Monotone (fun t : ℝ≥0 => (c : ℝ) * (t : ℝ)) := fun s t hst =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast hst) (NNReal.coe_nonneg c)
  have hcont : Continuous (fun t : ℝ≥0 => (c : ℝ) * (t : ℝ)) :=
    continuous_const.mul NNReal.continuous_coe
  have hrc : IsRightContinuous (fun t : ℝ≥0 => (c : ℝ) * (t : ℝ)) := fun t =>
    hcont.continuousWithinAt
  have h0 : pathMeasure (fun t : ℝ≥0 => (c : ℝ) * (t : ℝ)) {0} = 0 := by
    rw [(pathMeasure_spec hmono hrc).2.1 0, Kallenberg.Internal.Compensator.pathJump_zero,
      ENNReal.ofReal_zero]
  have hfin : ∀ t, pathMeasure (fun t : ℝ≥0 => (c : ℝ) * (t : ℝ)) (Set.Ioc 0 t) ≠ ∞ := by
    intro t
    rw [(pathMeasure_spec hmono hrc).1 0 t]
    exact ENNReal.ofReal_ne_top
  refine measure_ext_Ioc_zero h0 ?_ hfin (fun t => ?_)
  · rw [Measure.smul_apply, lebesgueNNReal,
      Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.comap_apply]
    simp
  · rw [Measure.smul_apply, (pathMeasure_spec hmono hrc).1 0 t,
      Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp only [ENNReal.coe_zero, tsub_zero]
    rw [ENNReal.smul_def, smul_eq_mul]
    have hsub : (c : ℝ) * (t : ℝ) - (c : ℝ) * ((0 : ℝ≥0) : ℝ) = (c : ℝ) * (t : ℝ) := by
      simp
    rw [hsub, ENNReal.ofReal_mul (NNReal.coe_nonneg c)]
    simp [ENNReal.ofReal_coe_nnreal]

/-- A linear deterministic process is increasing. -/
lemma isIncreasingProcess_const_mul_time {Ω : Type*} {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) (c : ℝ≥0) :
    IsIncreasingProcess 𝓕 (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)) where
  adapted t := measurable_const
  zero ω := by simp
  mono ω s t hst := by
    have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    exact mul_le_mul_of_nonneg_left hstR (NNReal.coe_nonneg c)
  isRightContinuous ω t := by
    have hcont : Continuous (fun s : ℝ≥0 => (c : ℝ) * (s : ℝ)) :=
      continuous_const.mul NNReal.continuous_coe
    exact hcont.continuousWithinAt

/-- A linear deterministic process is predictable. -/
lemma isStronglyPredictable_const_mul_time {Ω : Type*} {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) (c : ℝ≥0) :
    IsStronglyPredictable 𝓕 (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)) := by
  have hstrong : StronglyAdapted 𝓕 (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)) := by
    intro t
    exact stronglyMeasurable_const
  have hcont : Continuous (fun t : ℝ≥0 => (c : ℝ) * (t : ℝ)) :=
    continuous_const.mul NNReal.continuous_coe
  have hlc : ∀ _ : Ω, IsLeftContinuous (fun t : ℝ≥0 => (c : ℝ) * (t : ℝ)) := fun _ =>
    hcont.isLeftContinuous
  exact Kallenberg.Internal.Compensator.isStronglyPredictable_of_isLeftContinuous hstrong hlc

/-- The predictable σ-field is contained in the product σ-field. -/
lemma predictable_le_prod {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} :
    𝓕.predictable ≤ (inferInstance : MeasurableSpace ℝ≥0).prod m := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · exact MeasurableSet.prod (measurableSet_singleton _) (𝓕.le ⊥ A hA)
  · exact MeasurableSet.prod (measurableSet_Ioi (a := (i : ℝ≥0))) (𝓕.le i A hA)

/-- Converting a lower Lebesgue integral of a bounded exponential to a real integral. -/
private lemma toReal_lintegral_exp_leftLim {Ω : Type*} {Xleft : ℝ≥0 → Ω → ℝ} (ω : Ω) {u : ℝ}
    (hu : 0 ≤ u) (s t : ℝ≥0) {ν : Measure ℝ≥0} (hν : ν (Set.Ioc s t) < ∞)
    (hXleft_nonneg : ∀ (r : ℝ≥0) (ω : Ω), 0 ≤ Xleft r ω)
    (hXleft_meas : Measurable (fun r : ℝ≥0 => Xleft r ω)) :
    (∫⁻ r in Set.Ioc s t, ENNReal.ofReal (Real.exp (-u * Xleft r ω)) ∂ν).toReal =
      ∫ r in Set.Ioc s t, Real.exp (-u * Xleft r ω) ∂ν := by
  have hfmeas : AEStronglyMeasurable (fun r : ℝ≥0 => Real.exp (-u * Xleft r ω))
      (ν.restrict (Set.Ioc s t)) :=
    (Real.measurable_exp.comp (measurable_const.mul hXleft_meas)).aestronglyMeasurable
  have hbound : ∀ᵐ r ∂(ν.restrict (Set.Ioc s t)),
      ‖Real.exp (-u * Xleft r ω)‖ ≤ 1 := by
    refine Eventually.of_forall fun r => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by
      have hnn := hXleft_nonneg r ω
      nlinarith [hu, hnn])
  have hint : IntegrableOn (fun r : ℝ≥0 => Real.exp (-u * Xleft r ω)) (Set.Ioc s t) ν :=
    IntegrableOn.of_bound hν hfmeas 1 hbound
  have hof := ofReal_integral_eq_lintegral_ofReal (μ := ν.restrict (Set.Ioc s t))
    (f := fun r : ℝ≥0 => Real.exp (-u * Xleft r ω)) hint
    (Eventually.of_forall fun r => (Real.exp_pos _).le)
  rw [← hof]
  exact ENNReal.toReal_ofReal (integral_nonneg fun r => (Real.exp_pos _).le)

/-- The compensator formula integrated against `e^{-u N_{r-}}`: the exponential integral of the
predictable left-limit process has expectation `c` times its Lebesgue integral. -/
lemma integral_exp_leftLim_eq_of_isCompensator {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    (hright : 𝓕.IsRightContinuous) (hcomplete : 𝓕.IsCompleteFor P)
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η)
    (hadapt : Adapted 𝓕 (massProcess η)) (c : ℝ≥0)
    (hcomp : IsCompensator 𝓕 P (massProcess η) (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)))
    (u : ℝ) (hu : 0 ≤ u) (s t : ℝ≥0) (_hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    ∫ ω in A, (∫ r in Set.Ioc s t,
        Real.exp (-u * Function.leftLim (fun q : ℝ≥0 => massProcess η q ω) r) ∂η ω) ∂P
      = (c : ℝ) * ∫ ω in A, (∫ r in Set.Ioc s t,
        Real.exp (-u * Function.leftLim (fun q : ℝ≥0 => massProcess η q ω) r) ∂lebesgueNNReal) ∂P := by
  classical
  have hA_amb : MeasurableSet A := (𝓕.le s) A hA
  let X : ℝ≥0 → Ω → ℝ := massProcess η
  let Xleft : ℝ≥0 → Ω → ℝ := fun r ω => Function.leftLim (fun q => X q ω) r
  let Y : ℝ≥0 → Ω → ℝ := fun t (_ : Ω) => (c : ℝ) * (t : ℝ)
  have hXinc : IsIncreasingProcess 𝓕 X :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 η hη hadapt).1
  have hXpath : ∀ ω, pathMeasure (fun r => X r ω) = η ω :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 η hη hadapt).2
  have hXint := hasLocallyIntegrableLimit_massProcess_of_isCompensator hcomplete hη hadapt c hcomp
  have hYinc := isIncreasingProcess_const_mul_time 𝓕 c
  have hYint := hasLocallyIntegrableLimit_const_mul_time 𝓕 P c
  have hYpred := isStronglyPredictable_const_mul_time 𝓕 c
  have hlin := (@Kallenberg.Internal.Compensator.isCompensator_iff_lintegral_eq
      Ω m P ‹IsProbabilityMeasure P› 𝓕 hright hcomplete X Y hXinc hXint hYinc hYint hYpred).mp hcomp
  have hXcad : ∀ ω, IsCadlag (fun r => X r ω) := fun ω =>
    isCadlag_of_monotone_isRightContinuous (hXinc.mono ω) (hXinc.isRightContinuous ω)
  have hXleft_pred : IsStronglyPredictable 𝓕 Xleft :=
    Kallenberg.Internal.Discounted.isStronglyPredictable_leftLim_of_adapted hadapt hXcad
  have hXleft_meas_pred : Measurable[𝓕.predictable] (Function.uncurry Xleft) :=
    hXleft_pred.measurable
  have hXleft_prod : Measurable (Function.uncurry Xleft) :=
    hXleft_meas_pred.mono predictable_le_prod le_rfl
  have hXleft_nonneg : ∀ (r : ℝ≥0) (ω : Ω), 0 ≤ Xleft r ω := by
    intro r ω
    by_cases hr : r = 0
    · subst r
      have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
      dsimp [Xleft]
      rw [leftLim_eq_of_isBot hbot]
      simp [X, massProcess]
    · have hrpos : 0 < r := pos_iff_ne_zero.mpr hr
      dsimp [Xleft]
      rw [leftLim_massProcess hη hrpos ω]
      exact ENNReal.toReal_nonneg
  let V : ℝ≥0 → Ω → ℝ≥0∞ := fun r ω =>
    if r ∈ Set.Ioc s t ∧ ω ∈ A then
      ENNReal.ofReal (Real.exp (-u * Xleft r ω))
    else 0
  have hVpred : Measurable[𝓕.predictable] (Function.uncurry V) := by
    have hset : MeasurableSet[𝓕.predictable] (Set.Ioc s t ×ˢ A) :=
      measurableSet_predictable_Ioc_prod s t hA
    have hf : Measurable[𝓕.predictable]
        (Function.uncurry fun r ω => ENNReal.ofReal (Real.exp (-u * Xleft r ω))) := by
      have h1 : Measurable[𝓕.predictable] (Function.uncurry fun r ω => (-u) * Xleft r ω) :=
        (measurable_const (a := -u)).mul hXleft_meas_pred
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp h1)
    have hVeq : Function.uncurry V =
        (Set.Ioc s t ×ˢ A).indicator
          (Function.uncurry fun r ω => ENNReal.ofReal (Real.exp (-u * Xleft r ω))) := by
      funext p
      rcases p with ⟨r, ω⟩
      change (if r ∈ Set.Ioc s t ∧ ω ∈ A then _ else 0) =
        (Set.Ioc s t ×ˢ A).indicator (fun p : ℝ≥0 × Ω =>
          ENNReal.ofReal (Real.exp (-u * Xleft p.1 p.2))) (r, ω)
      by_cases hp : r ∈ Set.Ioc s t ∧ ω ∈ A
      · rw [ite_eq_left hp, Set.indicator_of_mem (Set.mem_prod.mpr hp)]
      · rw [ite_eq_right hp, Set.indicator_of_notMem (by rwa [Set.mem_prod])]
    rw [hVeq]
    exact hf.indicator hset
  have hlinV := hlin V hVpred
  let G : Ω → ℝ≥0∞ := fun ω =>
    ∫⁻ r in Set.Ioc s t, ENNReal.ofReal (Real.exp (-u * Xleft r ω)) ∂η ω
  let H : Ω → ℝ≥0∞ := fun ω =>
    ∫⁻ r in Set.Ioc s t, ENNReal.ofReal (Real.exp (-u * Xleft r ω)) ∂lebesgueNNReal
  have hXleft_meas_r : ∀ ω : Ω, Measurable (fun r : ℝ≥0 => Xleft r ω) := fun ω =>
    hXleft_prod.comp (measurable_id.prodMk measurable_const)
  have hG_meas : Measurable G := by
    let V0 : ℝ≥0 → Ω → ℝ≥0∞ := fun r ω =>
      if r ∈ Set.Ioc s t then ENNReal.ofReal (Real.exp (-u * Xleft r ω)) else 0
    have hV0pred : Measurable[𝓕.predictable] (Function.uncurry V0) := by
      have hf : Measurable[𝓕.predictable]
          (Function.uncurry fun r ω => ENNReal.ofReal (Real.exp (-u * Xleft r ω))) := by
        have h1 : Measurable[𝓕.predictable] (Function.uncurry fun r ω => (-u) * Xleft r ω) :=
          (measurable_const (a := -u)).mul hXleft_meas_pred
        exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp h1)
      have hV0eq : Function.uncurry V0 =
          (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator
            (Function.uncurry fun r ω => ENNReal.ofReal (Real.exp (-u * Xleft r ω))) := by
        funext p
        rcases p with ⟨r, ω⟩
        change (if r ∈ Set.Ioc s t then _ else 0) =
          (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator
            (fun p : ℝ≥0 × Ω => ENNReal.ofReal (Real.exp (-u * Xleft p.1 p.2))) (r, ω)
        by_cases hp : r ∈ Set.Ioc s t
        · have hmem : (r, ω) ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) :=
            Set.mem_prod.mpr ⟨hp, Set.mem_univ ω⟩
          rw [ite_eq_left hp, Set.indicator_of_mem hmem]
        · have hmem : (r, ω) ∉ Set.Ioc s t ×ˢ (Set.univ : Set Ω) :=
            fun h => hp (Set.mem_prod.mp h).1
          rw [ite_eq_right hp, Set.indicator_of_notMem hmem]
      rw [hV0eq]
      exact hf.indicator (measurableSet_predictable_Ioc_prod s t (by measurability))
    have hV0prod : Measurable (Function.uncurry V0) :=
      hV0pred.mono predictable_le_prod le_rfl
    have hStieltjes : Measurable (fun ω => stieltjesLIntegral V0 X ω) := by
      let _ : IsSFiniteKernel (Kallenberg.Internal.Compensator.nodePathKernel X hXinc) :=
        Kallenberg.Internal.Compensator.nodeIsSFiniteKernel_pathKernel X hXinc
      simpa [stieltjesLIntegral, Kallenberg.Internal.Compensator.nodePathKernel] using
        hV0prod.lintegral_kernel_prod_left (κ := Kallenberg.Internal.Compensator.nodePathKernel X hXinc)
    have hGeq : G = fun ω => stieltjesLIntegral V0 X ω := by
      funext ω
      dsimp only [G, stieltjesLIntegral, V0]
      rw [hXpath ω]
      have hind : (fun r : ℝ≥0 => if r ∈ Set.Ioc s t then
            ENNReal.ofReal (Real.exp (-u * Xleft r ω)) else 0) =
          (Set.Ioc s t).indicator (fun r : ℝ≥0 =>
            ENNReal.ofReal (Real.exp (-u * Xleft r ω))) := by
        funext r
        by_cases hr : r ∈ Set.Ioc s t <;> simp [hr]
      rw [hind, lintegral_indicator measurableSet_Ioc]
    rw [hGeq]
    exact hStieltjes
  have hH_meas : Measurable H := by
    let fH : ℝ≥0 × Ω → ℝ≥0∞ := fun p =>
      if p.1 ∈ Set.Ioc s t then ENNReal.ofReal (Real.exp (-u * Xleft p.1 p.2)) else 0
    have hg : Measurable (fun p : ℝ≥0 × Ω =>
        ENNReal.ofReal (Real.exp (-u * Xleft p.1 p.2))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_const (a := -u)).mul hXleft_prod))
    have hfH : Measurable fH := by
      have hEq : fH = (Set.Ioc s t ×ˢ (Set.univ : Set Ω)).indicator
          (fun p : ℝ≥0 × Ω => ENNReal.ofReal (Real.exp (-u * Xleft p.1 p.2))) := by
        funext p
        dsimp only [fH]
        by_cases hp : p.1 ∈ Set.Ioc s t
        · have hmem : p ∈ Set.Ioc s t ×ˢ (Set.univ : Set Ω) :=
            Set.mem_prod.mpr ⟨hp, Set.mem_univ p.2⟩
          rw [ite_eq_left hp, Set.indicator_of_mem hmem]
        · have hmem : p ∉ Set.Ioc s t ×ˢ (Set.univ : Set Ω) :=
            fun h => hp (Set.mem_prod.mp h).1
          rw [ite_eq_right hp, Set.indicator_of_notMem hmem]
      rw [hEq]
      exact hg.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
    have hH_eq : H = fun ω => ∫⁻ r, fH (r, ω) ∂lebesgueNNReal := by
      funext ω
      dsimp only [H, fH]
      rw [← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro r
      by_cases hr : r ∈ Set.Ioc s t <;> simp [hr]
    rw [hH_eq]
    exact Measurable.lintegral_prod_left' (μ := lebesgueNNReal) hfH
  -- pointwise expressions of the two Stieltjes integrals
  have hLHS_pt (ω : Ω) : stieltjesLIntegral V X ω = A.indicator G ω := by
    dsimp only [stieltjesLIntegral]
    rw [hXpath ω]
    by_cases hω : ω ∈ A
    · have hind : (fun r => V r ω) = (Set.Ioc s t).indicator
          (fun r => ENNReal.ofReal (Real.exp (-u * Xleft r ω))) := by
        funext r
        change (if r ∈ Set.Ioc s t ∧ ω ∈ A then _ else 0) =
          (Set.Ioc s t).indicator (fun r : ℝ≥0 =>
            ENNReal.ofReal (Real.exp (-u * Xleft r ω))) r
        by_cases hr : r ∈ Set.Ioc s t
        · rw [ite_eq_left (show r ∈ Set.Ioc s t ∧ ω ∈ A from ⟨hr, hω⟩),
            Set.indicator_of_mem hr]
        · rw [ite_eq_right (fun h => hr h.1), Set.indicator_of_notMem hr]
      rw [hind, lintegral_indicator measurableSet_Ioc]
      simp [G, hω]
    · have hzero : (fun r => V r ω) = fun _ => (0 : ℝ≥0∞) := by
        funext r
        simp [V, hω]
      rw [hzero]
      simp [G, hω]
  have hRHS_pt (ω : Ω) :
      stieltjesLIntegral V (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)) ω =
        (c : ℝ≥0∞) * A.indicator H ω := by
    dsimp only [stieltjesLIntegral]
    rw [pathMeasure_const_mul_time c, lintegral_smul_measure]
    by_cases hω : ω ∈ A
    · have hind : (fun r => V r ω) = (Set.Ioc s t).indicator
          (fun r => ENNReal.ofReal (Real.exp (-u * Xleft r ω))) := by
        funext r
        change (if r ∈ Set.Ioc s t ∧ ω ∈ A then _ else 0) =
          (Set.Ioc s t).indicator (fun r : ℝ≥0 =>
            ENNReal.ofReal (Real.exp (-u * Xleft r ω))) r
        by_cases hr : r ∈ Set.Ioc s t
        · rw [ite_eq_left (show r ∈ Set.Ioc s t ∧ ω ∈ A from ⟨hr, hω⟩), Set.indicator_of_mem hr]
        · rw [ite_eq_right (fun h => hr h.1), Set.indicator_of_notMem hr]
      rw [hind, lintegral_indicator measurableSet_Ioc]
      rw [ENNReal.smul_def, smul_eq_mul]
      simp [H, hω]
    · have hzero : (fun r => V r ω) = fun _ => (0 : ℝ≥0∞) := by
        funext r
        simp [V, hω]
      rw [hzero]
      simp [H, hω]
  have h_eq_enn : ∫⁻ ω in A, G ω ∂P = ∫⁻ ω in A, (c : ℝ≥0∞) * H ω ∂P := by
    have hleft : ∫⁻ ω in A, G ω ∂P =
        ∫⁻ ω, stieltjesLIntegral V X ω ∂P := by
      rw [← lintegral_indicator hA_amb]
      apply lintegral_congr
      intro ω
      rw [hLHS_pt ω]
    have hright : ∫⁻ ω in A, (c : ℝ≥0∞) * H ω ∂P =
        ∫⁻ ω, stieltjesLIntegral V (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)) ω ∂P := by
      rw [← lintegral_indicator hA_amb]
      apply lintegral_congr
      intro ω
      rw [hRHS_pt ω]
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [hleft, hlinV, ← hright]
  have hG_lt_top (ω : Ω) : G ω < ∞ := by
    calc G ω ≤ ∫⁻ r in Set.Ioc s t, (1 : ℝ≥0∞) ∂η ω := by
          refine lintegral_mono fun r => ?_
          have he : Real.exp (-u * Xleft r ω) ≤ 1 := by
            refine Real.exp_le_one_iff.mpr ?_
            have hnn := hXleft_nonneg r ω
            nlinarith [hu, hnn]
          simpa using ENNReal.ofReal_le_one.mpr he
      _ = η ω (Set.Ioc s t) := by simp
      _ < ∞ := by
            have hsub : Set.Ioc s t ⊆ Set.Ioc 0 t :=
              fun x hx => ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hx.1, hx.2⟩
            exact lt_of_le_of_lt (measure_mono hsub) (massProcess_Ioc_lt_top hη ω t)
  have hH_lt_top (ω : Ω) : H ω < ∞ := by
    calc H ω ≤ ∫⁻ r in Set.Ioc s t, (1 : ℝ≥0∞) ∂lebesgueNNReal := by
          refine lintegral_mono fun r => ?_
          have he : Real.exp (-u * Xleft r ω) ≤ 1 := by
            refine Real.exp_le_one_iff.mpr ?_
            have hnn := hXleft_nonneg r ω
            nlinarith [hu, hnn]
          simpa using ENNReal.ofReal_le_one.mpr he
      _ = lebesgueNNReal (Set.Ioc s t) := by simp
      _ = (t - s : ℝ≥0) := Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc s t
      _ < ∞ := ENNReal.coe_lt_top
  have hG_real (ω : Ω) : (G ω).toReal = ∫ r in Set.Ioc s t,
      Real.exp (-u * Xleft r ω) ∂η ω := by
    have hsub : Set.Ioc s t ⊆ Set.Ioc 0 t :=
      fun x hx => ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hx.1, hx.2⟩
    exact toReal_lintegral_exp_leftLim ω hu s t
      (lt_of_le_of_lt (measure_mono hsub) (massProcess_Ioc_lt_top hη ω t))
      hXleft_nonneg (hXleft_meas_r ω)
  have hH_real (ω : Ω) : (H ω).toReal = ∫ r in Set.Ioc s t,
      Real.exp (-u * Xleft r ω) ∂lebesgueNNReal :=
    toReal_lintegral_exp_leftLim ω hu s t (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; exact ENNReal.coe_lt_top)
      hXleft_nonneg (hXleft_meas_r ω)
  have hA_restrict : AEMeasurable G (P.restrict A) := hG_meas.aemeasurable.restrict
  have hcH_meas : Measurable (fun ω => (c : ℝ≥0∞) * H ω) := measurable_const.mul hH_meas
  have hcH_restrict : AEMeasurable (fun ω => (c : ℝ≥0∞) * H ω) (P.restrict A) :=
    hcH_meas.aemeasurable.restrict
  have hcH_lt_top : ∀ᵐ ω ∂(P.restrict A), (c : ℝ≥0∞) * H ω < ∞ := by
    refine Eventually.of_forall fun ω => ?_
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hH_lt_top ω)
  have hG_int_eq : (∫⁻ ω in A, G ω ∂P).toReal =
      ∫ ω in A, (G ω).toReal ∂P := by
    rw [← integral_toReal hA_restrict (Eventually.of_forall fun ω => hG_lt_top ω)]
  have hcH_int_eq : (∫⁻ ω in A, (c : ℝ≥0∞) * H ω ∂P).toReal =
      ∫ ω in A, ((c : ℝ≥0∞) * H ω).toReal ∂P := by
    rw [← integral_toReal hcH_restrict hcH_lt_top]
  have h_eq_real : ∫ ω in A, (G ω).toReal ∂P =
      ∫ ω in A, ((c : ℝ≥0∞) * H ω).toReal ∂P := by
    rw [← hG_int_eq, ← hcH_int_eq, h_eq_enn]
  rw [show (∫ ω in A, (∫ r in Set.Ioc s t,
        Real.exp (-u * Function.leftLim (fun q : ℝ≥0 => massProcess η q ω) r) ∂η ω) ∂P)
      = ∫ ω in A, (G ω).toReal ∂P by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact (hG_real ω).symm]
  rw [show (∫ ω in A, (∫ r in Set.Ioc s t,
        Real.exp (-u * Function.leftLim (fun q : ℝ≥0 => massProcess η q ω) r) ∂lebesgueNNReal) ∂P)
      = ∫ ω in A, (H ω).toReal ∂P by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact (hH_real ω).symm]
  rw [h_eq_real]
  calc ∫ ω in A, ((c : ℝ≥0∞) * H ω).toReal ∂P
      = ∫ ω in A, (c : ℝ) * (H ω).toReal ∂P := by
          apply integral_congr_ae
          filter_upwards [] with ω
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    _ = (c : ℝ) * ∫ ω in A, (H ω).toReal ∂P := by
          rw [integral_const_mul]

end Kallenberg.Internal.PointProcesses
