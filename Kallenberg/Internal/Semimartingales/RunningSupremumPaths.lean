/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.BrownianCalculus.StoppedProcess

/-! # The running supremum of a càdlàg process

The real-valued running supremum `t ↦ sup_{s ≤ t} |Y_s|` of a process with càdlàg paths: it is
right-continuous and adapted, its jumps are bounded by those of `Y`, and its increments after a time
`t₀` are bounded by the supremum of `Y - Y^{t₀}`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-- The terminal value of the real-valued running supremum is the total supremum. -/
theorem terminalValue_runningSup_toReal {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hfin : ∀ t, runningSup M t ω ≠ ∞) :
    terminalValue (fun t ω => (runningSup M t ω).toReal) ω = totalSup M ω := by
  unfold terminalValue
  calc ⨆ t : ℝ≥0, ENNReal.ofReal ((runningSup M t ω).toReal)
      = ⨆ t : ℝ≥0, runningSup M t ω := by
        refine iSup_congr fun t => ENNReal.ofReal_toReal (hfin t)
    _ = totalSup M ω := (monotone_runningSup_and_iSup_eq M ω).2

/-- The running supremum of a càdlàg path, converted to a real number, is right-continuous. -/
theorem isRightContinuous_runningSup_toReal {Ω : Type*} {M : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hM : IsCadlag fun t => M t ω) :
    IsRightContinuous fun t => (runningSup M t ω).toReal := by
  have hfin (t : ℝ≥0) : runningSup M t ω ≠ ∞ := (runningSup_lt_top_of_isCadlag hM t).ne
  have hmono : Monotone fun t : ℝ≥0 => (runningSup M t ω).toReal := fun s t hst =>
    ENNReal.toReal_mono (hfin t) ((monotone_runningSup_and_iSup_eq M ω).1 hst)
  have hle (t : ℝ≥0) : |M t ω| ≤ (runningSup M t ω).toReal := by
    have h1 : ‖M t ω‖ₑ ≤ runningSup M t ω := le_iSup₂ (f := fun s (_ : s ≤ t) => ‖M s ω‖ₑ) t le_rfl
    have h2 := ENNReal.toReal_mono (hfin t) h1
    rwa [toReal_enorm, Real.norm_eq_abs] at h2
  intro t
  show Tendsto (fun s : ℝ≥0 => (runningSup M s ω).toReal) (𝓝[>] t)
    (𝓝 ((runningSup M t ω).toReal))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using lt_of_lt_of_le ha (hmono (le_of_lt hs))
  · obtain ⟨c, hc1, hc2⟩ := exists_between hb
    have hev : ∀ᶠ s in 𝓝[>] t, |M s ω| < c :=
      ((hM.isRightContinuous t).abs).eventually (gt_mem_nhds (lt_of_le_of_lt (hle t) hc1))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    filter_upwards [Ioo_mem_nhdsGT (show t < u from hu)] with s hs
    refine lt_of_le_of_lt ?_ hc2
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg.trans hc1.le
    refine ENNReal.toReal_le_of_le_ofReal hc0 (iSup₂_le fun r hr => ?_)
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt r t with hrt | hrt
    · exact ((hle r).trans (hmono hrt)).trans hc1.le
    · exact le_of_lt (hsub ⟨hrt, hr.trans_lt hs.2⟩)

/-- For an adapted process with right-continuous paths, the running supremum converted to a real
number is measurable for the filtration at each time. -/
theorem measurable_runningSup_toReal_of_adapted {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} (hM : Adapted 𝓕 M)
    (hMrc : ∀ ω, IsRightContinuous fun t => M t ω) (t : ℝ≥0) :
    Measurable[𝓕 t] (fun ω => (runningSup M t ω).toReal) := by
  have h1 : Measurable[𝓕 t] (fun ω => runningSup M t ω) := by
    have hfun : (fun ω => runningSup M t ω) =
        fun ω => max ‖M t ω‖ₑ (⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) ≤ t), ‖M (q : ℝ≥0) ω‖ₑ) := by
      funext ω
      exact runningSup_eq_iSup_rat M ω (hMrc ω) t
    rw [hfun]
    refine Measurable.max (measurable_enorm.comp (hM t)) ?_
    refine Measurable.iSup fun q => ?_
    by_cases hq : (q : ℝ≥0) ≤ t
    · have hfunq : (fun ω => ⨆ (_ : (q : ℝ≥0) ≤ t), ‖M (q : ℝ≥0) ω‖ₑ) =
          fun ω => ‖M (q : ℝ≥0) ω‖ₑ := by
        funext ω
        simp [hq]
      rw [hfunq]
      exact measurable_enorm.comp ((hM (q : ℝ≥0)).mono (𝓕.mono hq) le_rfl)
    · have hfunq : (fun ω => ⨆ (_ : (q : ℝ≥0) ≤ t), ‖M (q : ℝ≥0) ω‖ₑ) = fun _ => 0 := by
        funext ω
        simp [hq]
      rw [hfunq]
      exact measurable_const
  exact h1.ennreal_toReal

/-- The jump of a càdlàg path at `t` is at most twice its running supremum up to `t`. -/
theorem abs_pathJump_le_two_mul_runningSup_toReal {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hY : IsCadlag fun t => Y t ω) (t : ℝ≥0) :
    |pathJump (fun s => Y s ω) t| ≤ 2 * (runningSup Y t ω).toReal := by
  have hfin : runningSup Y t ω ≠ ∞ := (runningSup_lt_top_of_isCadlag hY t).ne
  have hbound : ∀ s ≤ t, ‖Y s ω‖ₑ ≤ runningSup Y t ω :=
    fun s hs => le_iSup₂ (f := fun u (_ : u ≤ t) => ‖Y u ω‖ₑ) s hs
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simp [Kallenberg.Internal.Compensator.pathJump_zero]
  · have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have hleft : |Function.leftLim (fun s => Y s ω) t| ≤ (runningSup Y t ω).toReal := by
      have hlim : Tendsto (fun s => |Y s ω|) (𝓝[<] t) (𝓝 |Function.leftLim (fun s => Y s ω) t|) :=
        (hY.tendsto_nhdsLT_leftLim t).abs
      have hev : ∀ᶠ s in 𝓝[<] t, |Y s ω| ≤ (runningSup Y t ω).toReal := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s ≤ t := le_of_lt hs
        have hto : (‖Y s ω‖ₑ).toReal = |Y s ω| := by
          rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
        rw [← hto]
        exact ENNReal.toReal_mono hfin (hbound s hs')
      exact le_of_tendsto hlim hev
    have ht_le : |Y t ω| ≤ (runningSup Y t ω).toReal := by
      have h1 := ENNReal.toReal_mono hfin (hbound t le_rfl)
      rwa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h1
    rw [pathJump]
    calc |Y t ω - Function.leftLim (fun s => Y s ω) t| ≤ |Y t ω| + |Function.leftLim (fun s => Y s ω) t| := abs_sub _ _
      _ ≤ 2 * (runningSup Y t ω).toReal := by linarith

/-- The jump of the real-valued running supremum of a càdlàg path is bounded by the jump of the
path. -/
theorem runningSup_toReal_sub_leftLim_le_abs_pathJump {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hY : IsCadlag fun t => Y t ω) (t : ℝ≥0) :
    (runningSup Y t ω).toReal - Function.leftLim (fun s : ℝ≥0 => (runningSup Y s ω).toReal) t ≤
      |pathJump (fun s => Y s ω) t| := by
  let A : ℝ≥0 → ℝ := fun s => (runningSup Y s ω).toReal
  let L : ℝ := Function.leftLim A t
  change A t - L ≤ |pathJump (fun s => Y s ω) t|
  have hAmono : Monotone A := fun s t hst =>
    ENNReal.toReal_mono (runningSup_lt_top_of_isCadlag hY t).ne
      ((monotone_runningSup_and_iSup_eq Y ω).1 hst)
  by_cases ht : t = 0
  · subst t
    have hleft0 : L = A 0 :=
      leftLim_eq_of_isBot (f := A) (a := (0 : ℝ≥0)) (fun b => bot_le)
    rw [hleft0, sub_self]
    exact abs_nonneg _
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hL_le_At : L ≤ A t := hAmono.leftLim_le le_rfl
    have hL_nonneg : 0 ≤ L := by
      have h0 : A 0 ≤ L := hAmono.le_leftLim htpos
      have hA0 : 0 ≤ A 0 := ENNReal.toReal_nonneg
      linarith
    have hAs_le_L : ∀ s < t, A s ≤ L := fun s hs => hAmono.le_leftLim hs
    have hleftY_le_L : |Function.leftLim (fun s => Y s ω) t| ≤ L := by
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
      have hlim : Tendsto (fun s => |Y s ω|) (𝓝[<] t) (𝓝 |Function.leftLim (fun s => Y s ω) t|) :=
        (hY.tendsto_nhdsLT_leftLim t).abs
      have hev : ∀ᶠ s in 𝓝[<] t, |Y s ω| ≤ L := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hfin : runningSup Y s ω ≠ ∞ := (runningSup_lt_top_of_isCadlag hY s).ne
        have h1 := ENNReal.toReal_mono hfin
          (le_iSup₂ (f := fun u (_ : u ≤ s) => ‖Y u ω‖ₑ) s le_rfl)
        rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h1
        exact h1.trans (hAs_le_L s hs)
      exact le_of_tendsto hlim hev
    have hAt_le_max : A t ≤ max L |Y t ω| := by
      have hrun : runningSup Y t ω ≤ max (ENNReal.ofReal L) ‖Y t ω‖ₑ := by
        refine iSup₂_le fun s hs => ?_
        by_cases hst : s = t
        · subst hst
          exact le_max_right _ _
        · have hlt : s < t := lt_of_le_of_ne hs hst
          have hfin : runningSup Y s ω ≠ ∞ := (runningSup_lt_top_of_isCadlag hY s).ne
          have h1 : ‖Y s ω‖ₑ ≤ runningSup Y s ω :=
            le_iSup₂ (f := fun u (_ : u ≤ s) => ‖Y u ω‖ₑ) s le_rfl
          have h2 : runningSup Y s ω = ENNReal.ofReal (A s) :=
            (ENNReal.ofReal_toReal hfin).symm
          rw [h2] at h1
          exact (h1.trans (ENNReal.ofReal_le_ofReal (hAs_le_L s hlt))).trans (le_max_left _ _)
      have hRHS_lt : max (ENNReal.ofReal L) ‖Y t ω‖ₑ < ∞ := by
        rw [max_lt_iff]
        exact ⟨ENNReal.ofReal_lt_top, enorm_lt_top⟩
      have hRHS_ne_top : max (ENNReal.ofReal L) ‖Y t ω‖ₑ ≠ ∞ := hRHS_lt.ne
      have hto := ENNReal.toReal_mono hRHS_ne_top hrun
      rw [ENNReal.toReal_max ENNReal.ofReal_ne_top enorm_lt_top.ne, ENNReal.toReal_ofReal hL_nonneg] at hto
      rw [toReal_enorm, Real.norm_eq_abs] at hto
      simpa [A] using hto
    rw [pathJump]
    rcases le_total |Y t ω| L with hcase | hcase
    · have hmax : max L |Y t ω| = L := max_eq_left hcase
      have hAt_le_L : A t ≤ L := hAt_le_max.trans_eq hmax
      exact (sub_nonpos.mpr hAt_le_L).trans (abs_nonneg _)
    · have hmax : max L |Y t ω| = |Y t ω| := max_eq_right hcase
      have hAt_le : A t ≤ |Y t ω| := hAt_le_max.trans_eq hmax
      have hsubabs : |Y t ω| - |Function.leftLim (fun s => Y s ω) t| ≤
          |Y t ω - Function.leftLim (fun s => Y s ω) t| := abs_sub_abs_le_abs_sub _ _
      linarith

/-- The total supremum of a stopped difference is at most twice the total supremum. -/
theorem totalSup_sub_stoppedProcess_const_le {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (t₀ : ℝ≥0) (ω : Ω) :
    totalSup (fun s ω => Y s ω - stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω) ω ≤
      2 * totalSup Y ω := by
  unfold totalSup
  refine iSup_le fun s => ?_
  have h1 : ‖Y s ω - stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω‖ₑ ≤
      ‖Y s ω‖ₑ + ‖stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω‖ₑ := enorm_sub_le
  have h2 : ‖stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω‖ₑ ≤ totalSup Y ω := by
    rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
    exact le_iSup (fun u : ℝ≥0 => ‖Y u ω‖ₑ) (min s t₀)
  have h3 : ‖Y s ω‖ₑ ≤ totalSup Y ω := le_iSup (fun u : ℝ≥0 => ‖Y u ω‖ₑ) s
  calc ‖Y s ω - stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω‖ₑ
      ≤ ‖Y s ω‖ₑ + ‖stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω‖ₑ := h1
    _ ≤ totalSup Y ω + totalSup Y ω := add_le_add h3 h2
    _ = 2 * totalSup Y ω := by ring

/-- The total supremum of `Y` minus the running supremum at `t₀` is bounded by the total supremum of
`Y - Y^{t₀}`. -/
theorem ofReal_totalSup_sub_runningSup_le_totalSup_sub_stoppedProcess {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ}
    (hYcad : ∀ ω, IsCadlag fun t => Y t ω) (t₀ : ℝ≥0) (ω : Ω) (hSfin : totalSup Y ω ≠ ∞) :
    ENNReal.ofReal ((totalSup Y ω).toReal - (runningSup Y t₀ ω).toReal) ≤
      totalSup (fun s ω => Y s ω - stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω) ω := by
  have hfin_t : runningSup Y t₀ ω ≠ ∞ := (runningSup_lt_top_of_isCadlag (hYcad ω) t₀).ne
  have hA_le : (runningSup Y t₀ ω).toReal ≤ (totalSup Y ω).toReal := by
    refine ENNReal.toReal_mono hSfin ?_
    calc runningSup Y t₀ ω ≤ ⨆ t, runningSup Y t ω := le_iSup (fun t : ℝ≥0 => runningSup Y t ω) t₀
      _ = totalSup Y ω := (monotone_runningSup_and_iSup_eq Y ω).2
  have hA_nonneg : 0 ≤ (runningSup Y t₀ ω).toReal := ENNReal.toReal_nonneg
  have hof : ENNReal.ofReal ((totalSup Y ω).toReal - (runningSup Y t₀ ω).toReal) =
      totalSup Y ω - runningSup Y t₀ ω := by
    rw [ENNReal.ofReal_sub _ hA_nonneg, ENNReal.ofReal_toReal hSfin, ENNReal.ofReal_toReal hfin_t]
  rw [hof]
  refine tsub_le_iff_right.mpr ?_
  have hX : ∀ s : ℝ≥0, ‖Y s ω‖ₑ ≤
      ‖Y s ω - stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω‖ₑ + runningSup Y t₀ ω := by
    intro s
    have h1 : ‖Y s ω‖ₑ ≤ ‖Y s ω - stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω‖ₑ +
        ‖stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω‖ₑ := by
      have := enorm_add_le (Y s ω - stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω)
        (stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω)
      simpa using this
    have h2 : ‖stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω‖ₑ ≤ runningSup Y t₀ ω := by
      rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
      exact le_iSup₂ (f := fun u (_ : u ≤ t₀) => ‖Y u ω‖ₑ) (min s t₀) (min_le_right _ _)
    exact h1.trans (add_le_add le_rfl h2)
  calc totalSup Y ω = ⨆ s : ℝ≥0, ‖Y s ω‖ₑ := rfl
    _ ≤ ⨆ s : ℝ≥0, (‖Y s ω - stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω‖ₑ +
          runningSup Y t₀ ω) :=
        iSup_le fun s => (hX s).trans
          (le_iSup (fun s : ℝ≥0 => ‖Y s ω - stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω‖ₑ +
            runningSup Y t₀ ω) s)
    _ = (⨆ s : ℝ≥0, ‖Y s ω - stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω‖ₑ) +
          runningSup Y t₀ ω := (ENNReal.iSup_add (f := fun s : ℝ≥0 =>
            ‖Y s ω - stoppedProcess Y (fun _ => (t₀ : WithTop ℝ≥0)) s ω‖ₑ)
            (a := runningSup Y t₀ ω)).symm

/-- For an adapted càdlàg process, the total supremum is measurable. -/
theorem measurable_totalSup_of_isCadlag {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {Y : ℝ≥0 → Ω → ℝ} (hYad : Adapted 𝓕 Y)
    (hYcad : ∀ ω, IsCadlag fun t => Y t ω) : Measurable (totalSup Y) := by
  have hfun : totalSup Y = fun ω => ⨆ q : ℚ≥0, ‖Y (q : ℝ≥0) ω‖ₑ := by
    funext ω
    exact totalSup_eq_iSup_rat Y ω (hYcad ω).isRightContinuous
  rw [hfun]
  exact Measurable.iSup fun q =>
    measurable_enorm.comp (((hYad (q : ℝ≥0)).mono (𝓕.le (q : ℝ≥0)) le_rfl))

end Kallenberg.Internal.Semimartingales
