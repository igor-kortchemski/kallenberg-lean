/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Brownian.StrongMarkov
public import Kallenberg.Brownian.ArcsineLaws
public import Kallenberg.Martingale.ContinuousTime
public import Kallenberg.Internal.BrownianCalculus.BrownianExponential
public import Kallenberg.InfinitelyDivisible.LevyKhinchin
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Internal.Brownian.FutureIncrements
public import Kallenberg.Internal.Brownian.Reflection
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Kallenberg.Internal.LevyProcesses.EuclideanLine
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
public import Kallenberg.Internal.LevyProcesses.RationalExitTimes
public import Kallenberg.Internal.LevyProcesses.RationalTimes
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # The first passage times of Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.StableProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- For continuous paths, the first exit time from `(-∞, r]` only depends on the first time the path
exceeds `r`. -/
private lemma sInf_image_firstExitTime_eq {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hBc : Continuous fun t ↦ B t ω) (r : ℝ≥0) :
    firstExitTime B (Set.Iic (r : ℝ)) ω = firstExitTime (maxProcess B) (Set.Iic (r : ℝ)) ω := by
  unfold firstExitTime debut
  let f : ℝ≥0 → WithTop ℝ≥0 := fun t ↦ (t : WithTop ℝ≥0)
  let S : Set ℝ≥0 := {t | r < B t ω}
  let C : Set ℝ≥0 := {t | r < maxProcess B t ω}
  have hCB : ∀ t, t ∈ C ↔ ∃ s ∈ S, s ≤ t := by
    intro t
    have hM := isGreatest_maxProcess (X := B) (ω := ω) hBc t
    constructor
    · intro ht
      obtain ⟨s, hst, hMs⟩ := hM.1
      change B s ω = maxProcess B t ω at hMs
      refine ⟨s, ?_, hst⟩
      change r < B s ω
      rw [hMs]
      exact ht
    · rintro ⟨s, hs, hst⟩
      change r < maxProcess B t ω
      exact lt_of_lt_of_le hs (hM.2 ⟨s, hst, rfl⟩)
  have hSC : S ⊆ C := fun t ht ↦ (hCB t).2 ⟨t, ht, le_rfl⟩
  change sInf (f '' {t | ¬ B t ω ≤ r}) = sInf (f '' {t | ¬ maxProcess B t ω ≤ r})
  have h1 : {t | ¬ B t ω ≤ r} = S := by ext t; exact not_le
  have h2 : {t | ¬ maxProcess B t ω ≤ r} = C := by ext t; exact not_le
  rw [h1, h2]
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, hst⟩ := (hCB t).1 ht
    exact le_trans (sInf_le ⟨s, hs, rfl⟩) (WithTop.coe_le_coe.2 hst)
  · apply le_sInf
    rintro _ ⟨s, hs, rfl⟩
    exact sInf_le ⟨s, hSC hs, rfl⟩

/-- [kallenberg2021], before Theorem 16.12: almost surely, for all `r ≥ 0`, the first time when the
maximum process `M_t = sup_{s ≤ t} B_s` of a Brownian motion exceeds `r` is the first time when `B`
exceeds `r`. -/
theorem ae_firstExitTime_maxProcess_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ r : ℝ≥0, firstExitTime (maxProcess B) (Set.Iic (r : ℝ)) ω = firstExitTime B (Set.Iic (r : ℝ)) ω := by
  filter_upwards [hB.cont] with ω hω r
  exact (sInf_image_firstExitTime_eq (B := B) (ω := ω) hω r).symm

end Kallenberg.Internal.LevyProcesses

namespace Kallenberg.Internal.LevyProcesses

/-- The scale `√(2 t log log t)` tends to infinity. -/
private lemma tendsto_lil_atTop :
    Tendsto (fun t : ℝ≥0 => Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ)))) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlog : Tendsto (fun t : ℝ≥0 => Real.log (Real.log (t : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hcoe)
  filter_upwards [hlog.eventually (eventually_ge_atTop 1),
    hcoe.eventually (eventually_ge_atTop (max 1 (M ^ 2)))] with t h1 h2
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := le_trans (le_max_left _ _) h2
  have hM2 : M ^ 2 ≤ (t : ℝ) := le_trans (le_max_right _ _) h2
  have htpos : 0 < (t : ℝ) := lt_of_lt_of_le zero_lt_one ht1
  have hlogpos : 0 < Real.log (Real.log (t : ℝ)) := lt_of_lt_of_le zero_lt_one h1
  have hprod : 0 ≤ 2 * (t : ℝ) * Real.log (Real.log (t : ℝ)) := by positivity
  have hM2le : M ^ 2 ≤ 2 * (t : ℝ) * Real.log (Real.log (t : ℝ)) := by
    calc M ^ 2 ≤ (t : ℝ) := hM2
      _ ≤ 2 * (t : ℝ) := by linarith
      _ = 2 * (t : ℝ) * 1 := by ring
      _ ≤ 2 * (t : ℝ) * Real.log (Real.log (t : ℝ)) := by gcongr
  by_cases hM : 0 ≤ M
  · exact (Real.le_sqrt hM hprod).2 hM2le
  · linarith [Real.sqrt_nonneg (2 * (t : ℝ) * Real.log (Real.log (t : ℝ)))]

/-- A real Brownian motion reaches every positive level almost surely. -/
private lemma ae_exists_gt_of_isBrownianReal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, 0 < c → ∃ t : ℝ≥0, c < B t ω := by
  filter_upwards [Kallenberg.ae_limsup_div_sqrt_log_log_eq_one hB] with ω hω
  have hω := hω.2
  intro c hc
  by_contra hno
  push Not at hno
  let lil : ℝ≥0 → ℝ := fun t => Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ)))
  let f : ℝ≥0 → EReal := fun t => ((B t ω / lil t : ℝ) : EReal)
  have hlim : limsup f atTop = 1 := by
    -- the theorem has `√(2 * t * Real.log (Real.log ↑t))`, equal to `lil t`
    simpa [f, lil] using hω
  have hev : ∀ᶠ t : ℝ≥0 in atTop, f t ≤ ((1 / 2 : ℝ) : EReal) := by
    have hlarge := tendsto_lil_atTop.eventually (eventually_ge_atTop (max (2 * c) 1))
    filter_upwards [hlarge] with t ht
    have hposlil : 0 < lil t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
    have h2c : 2 * c ≤ lil t := le_trans (le_max_left _ _) ht
    have hdiv : B t ω / lil t ≤ c / lil t := div_le_div_of_nonneg_right (hno t) hposlil.le
    have hcdiv : c / lil t ≤ 1 / 2 := (div_le_iff₀ hposlil).2 (by linarith)
    exact EReal.coe_le_coe_iff.2 (hdiv.trans hcdiv)
  have hle : limsup f atTop ≤ ((1 / 2 : ℝ) : EReal) := limsup_le_of_le (h := hev)
  have h12 : (1 : EReal) ≤ ((1 / 2 : ℝ) : EReal) := by
    rw [← hlim]
    exact hle
  have h12' : (1 : ℝ) ≤ (1 / 2 : ℝ) := EReal.coe_le_coe_iff.1 h12
  norm_num at h12'

/-- Almost surely, the first exit time of a Brownian path from `(-∞, 0]` is `0`. -/
private lemma ae_exitTime_zero_eq_zero_of_isBrownianReal {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, firstExitTime B (Set.Iic (0 : ℝ)) ω = 0 := by
  filter_upwards [Kallenberg.ae_limsup_div_sqrt_log_log_eq_one hB] with ω hω
  have hlim0 := hω.1
  have hevpos : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0,
      0 < Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (1 / t))) := by
    have hexp : (0 : ℝ≥0) < Real.toNNReal (Real.exp (-1)) :=
      Real.toNNReal_pos.2 (Real.exp_pos _)
    have hlt_exp : (Real.toNNReal (Real.exp (-1)) : ℝ) = Real.exp (-1) := by
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    filter_upwards [Ioo_mem_nhdsGT hexp] with t ht
    have htpos : 0 < (t : ℝ) := by exact_mod_cast ht.1
    have htlt : (t : ℝ) < Real.exp (-1) := by
      have htc := NNReal.coe_lt_coe.2 ht.2
      rwa [hlt_exp] at htc
    have hexp1 : Real.exp (1 : ℝ) = (Real.exp 1)⁻¹⁻¹ := by rw [inv_inv]
    have hone : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 zero_lt_one
    have hinv : Real.exp 1 < ((1 / t : ℝ≥0) : ℝ) := by
      have h1t : ((1 / t : ℝ≥0) : ℝ) = 1 / (t : ℝ) := by simp
      rw [h1t, lt_div_iff₀ htpos]
      have htmp : (t : ℝ) * Real.exp 1 < 1 := by
        have hmul : (t : ℝ) * Real.exp 1 < Real.exp (-1) * Real.exp 1 :=
          mul_lt_mul_of_pos_right htlt (Real.exp_pos 1)
        rw [← Real.exp_add] at hmul
        simpa using hmul
      linarith
    have hlog1 : (1 : ℝ) < Real.log ((1 / t : ℝ≥0) : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hinv
    have hloglog : 0 < Real.log (Real.log ((1 / t : ℝ≥0) : ℝ)) :=
      Real.log_pos (by linarith)
    have hprod : 0 < 2 * (t : ℝ) * Real.log (Real.log (1 / t)) := by
      have : 0 < Real.log (Real.log ((1 / t : ℝ≥0) : ℝ)) := hloglog
      norm_num only [NNReal.coe_div, NNReal.coe_one] at this ⊢
      nlinarith
    simpa only [Real.sqrt_pos] using hprod
  have hfreq : ∃ᶠ t : ℝ≥0 in 𝓝[>] 0, (0 : ℝ) < B t ω := by
    by_contra hno
    push Not at hno
    have hle : limsup (fun t : ℝ≥0 => ((B t ω / Real.sqrt (2 * (t : ℝ) *
        Real.log (Real.log (1 / t))) : ℝ) : EReal)) (𝓝[>] 0) ≤ ((1 / 2 : ℝ) : EReal) := by
      apply limsup_le_of_le (h := ?_)
      filter_upwards [hno, hevpos] with t hbt hpos
      have hquot : B t ω / Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (1 / t))) ≤ 1 / 2 := by
        have hle0 : B t ω / Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (1 / t))) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hbt hpos.le
        linarith
      exact EReal.coe_le_coe_iff.2 hquot
    have h12 : (1 : EReal) ≤ ((1 / 2 : ℝ) : EReal) := by
      rw [← hlim0]
      exact hle
    have h12' : (1 : ℝ) ≤ (1 / 2 : ℝ) := EReal.coe_le_coe_iff.1 h12
    norm_num at h12'
  have hT0le : firstExitTime B (Set.Iic (0 : ℝ)) ω ≤ (0 : WithTop ℝ≥0) := by
    by_contra hnot
    push Not at hnot
    cases hT : firstExitTime B (Set.Iic (0 : ℝ)) ω with
    | top =>
        obtain ⟨t, hbt, ht⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ≥0) < 1))).exists
        have hle : firstExitTime B (Set.Iic (0 : ℝ)) ω ≤ (t : WithTop ℝ≥0) := by
          unfold firstExitTime debut
          refine sInf_le ⟨t, ?_, rfl⟩
          simpa using hbt
        rw [hT] at hle
        have heq : (⊤ : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := le_antisymm hle le_top
        exact WithTop.coe_ne_top heq.symm
    | coe u =>
        rw [hT] at hnot
        have hu : (0 : ℝ≥0) < u := WithTop.coe_lt_coe.1 hnot
        obtain ⟨t, hbt, ht⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hu)).exists
        have hle : firstExitTime B (Set.Iic (0 : ℝ)) ω ≤ (t : WithTop ℝ≥0) := by
          unfold firstExitTime debut
          refine sInf_le ⟨t, ?_, rfl⟩
          simpa using hbt
        rw [hT] at hle
        exact not_lt_of_ge (WithTop.coe_le_coe.1 hle) ht.2
  exact le_antisymm hT0le (bot_le : (0 : WithTop ℝ≥0) ≤ _)

/-- Almost surely, for a Brownian motion, the first exit time from `(-∞, r]` is finite for every
`r ≥ 0`. -/
private lemma ae_exitTime_ne_top_of_isBrownianReal {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ r : ℝ≥0, firstExitTime B (Set.Iic (r : ℝ)) ω ≠ ⊤ := by
  filter_upwards [ae_exists_gt_of_isBrownianReal hB] with ω hω r
  have hc : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  obtain ⟨t, ht⟩ := hω ((r : ℝ) + 1) hc
  have hle : firstExitTime B (Set.Iic (r : ℝ)) ω ≤ (t : WithTop ℝ≥0) := by
    unfold firstExitTime debut
    refine sInf_le ⟨t, ?_, rfl⟩
    change ¬ B t ω ≤ (r : ℝ)
    linarith
  exact ne_top_of_le_ne_top (fun h => WithTop.coe_ne_top h) hle

end Kallenberg.Internal.LevyProcesses

namespace Kallenberg.Internal.LevyProcesses

/-- The infimum of times at which a path exceeds level `r`. -/
private noncomputable def exitTimePath (w : ℝ≥0 → ℝ) (r : ℝ≥0) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | (r : ℝ) < w t})

private lemma firstExitTime_eq_exitTimePath {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (ω : Ω) :
    firstExitTime B (Set.Iic (r : ℝ)) ω = exitTimePath (fun t ↦ B t ω) r :=
  firstExitTime_eq_sInf B r ω

private lemma exitTimePath_mono (w : ℝ≥0 → ℝ) {r s : ℝ≥0} (hrs : r ≤ s) :
    exitTimePath w r ≤ exitTimePath w s := by
  unfold exitTimePath
  apply le_sInf
  rintro _ ⟨t, ht, rfl⟩
  have hrsR : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
  exact sInf_le ⟨t, lt_of_le_of_lt hrsR ht, rfl⟩

private lemma exitTimePath_lt_top_iff (w : ℝ≥0 → ℝ) (r : ℝ≥0) :
    exitTimePath w r < ⊤ ↔ ∃ t : ℝ≥0, (r : ℝ) < w t := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hempty : {t : ℝ≥0 | (r : ℝ) < w t} = ∅ := by
      ext t
      simp [hne t]
    have : exitTimePath w r = ⊤ := by
      rw [exitTimePath, hempty, Set.image_empty]
      exact WithTop.sInf_empty
    exact h.ne this
  · rintro ⟨t, ht⟩
    exact lt_of_le_of_lt (sInf_le ⟨t, ht, rfl⟩) (WithTop.coe_lt_top t)

private lemma exitTimePath_value_of_continuous {w : ℝ≥0 → ℝ} (hw : Continuous w) {r : ℝ≥0}
    (hw0 : w 0 ≤ (r : ℝ)) (hfin : exitTimePath w r ≠ ⊤) :
    w (WithTop.untopD 0 (exitTimePath w r)) = (r : ℝ) := by
  classical
  cases hT : exitTimePath w r with
  | top => exact (hfin hT).elim
  | coe u =>
      simp only [WithTop.untopD_coe]
      have hsInf : exitTimePath w r =
          sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | (r : ℝ) < w t}) := rfl
      have hu_le : ∀ t : ℝ≥0, (r : ℝ) < w t → u ≤ t := by
        intro t ht
        have := sInf_le (show (t : WithTop ℝ≥0) ∈
          (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | (r : ℝ) < w t} from ⟨t, ht, rfl⟩)
        rw [← hsInf, hT] at this
        exact WithTop.coe_le_coe.1 this
      have hr_le : (r : ℝ) ≤ w u := by
        by_contra hlt
        obtain ⟨v, huv, hsub⟩ := exists_Ico_subset_of_mem_nhds
          (hw.continuousAt.eventually (gt_mem_nhds (not_le.1 hlt))) ⟨u + 1, lt_add_one u⟩
        have hTv : exitTimePath w r < (v : WithTop ℝ≥0) := hT ▸ WithTop.coe_lt_coe.2 huv
        rw [hsInf, sInf_lt_iff] at hTv
        obtain ⟨_, ⟨t, ht, rfl⟩, htv⟩ := hTv
        have h : w t < r := hsub ⟨hu_le t ht, WithTop.coe_lt_coe.1 htv⟩
        exact lt_asymm h ht
      refine le_antisymm ?_ hr_le
      by_contra hnot
      push Not at hnot
      have hupos : 0 < u := by
        by_contra hu0
        have hu_eq : u = 0 := le_antisymm (not_lt.1 hu0) bot_le
        rw [hu_eq] at hnot
        exact not_lt_of_ge hw0 hnot
      have hev : ∀ᶠ s in 𝓝 u, (r : ℝ) < w s :=
        hw.continuousAt.eventually (lt_mem_nhds hnot)
      obtain ⟨l, U, hu_mem, hsub⟩ :=
        (mem_nhds_iff_exists_Ioo_subset' (show ∃ l : ℝ≥0, l < u from ⟨0, hupos⟩)
          (show ∃ U : ℝ≥0, u < U from ⟨u + 1, lt_add_one u⟩)).1 hev
      have hlu : l < u := hu_mem.1
      let s : ℝ≥0 := (l + u) / 2
      have hls : l < s := by
        dsimp [s]
        rw [lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
        calc l * 2 = l + l := by ring
          _ < l + u := add_lt_add_right hlu l
      have hsu : s < u := by
        dsimp [s]
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
        calc l + u < u + u := by simpa [add_comm] using add_lt_add_left hlu u
          _ = u * 2 := by ring
      have hsS : (r : ℝ) < w s := hsub ⟨hls, hsu.trans hu_mem.2⟩
      have hle_us : u ≤ s := hu_le s hsS
      exact not_lt_of_ge hle_us hsu

private lemma sInf_coe_image_add (a : ℝ≥0) (S : Set ℝ≥0) :
    sInf ((fun u : ℝ≥0 ↦ ((a + u : ℝ≥0) : WithTop ℝ≥0)) '' S) =
      (a : WithTop ℝ≥0) + sInf ((fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Set.image_empty, WithTop.sInf_empty]
    rfl
  · have hmap : sInf ((fun u : ℝ≥0 ↦ a + u) '' S) = a + sInf S :=
      (Monotone.map_csInf_of_continuousAt (f := fun u : ℝ≥0 ↦ a + u)
        (continuous_const.add continuous_id).continuousAt
        (fun u v h => by simpa only [add_comm] using add_le_add_left h a)
        hne (OrderBot.bddBelow S)).symm
    have hL : sInf ((fun u : ℝ≥0 ↦ ((a + u : ℝ≥0) : WithTop ℝ≥0)) '' S) =
        ((sInf ((fun u : ℝ≥0 ↦ a + u) '' S) : ℝ≥0) : WithTop ℝ≥0) := by
      symm
      rw [WithTop.coe_sInf' (hne.image _) (OrderBot.bddBelow _)]
      congr 1
      rw [Set.image_image]
    have hR : sInf ((fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' S) =
        ((sInf S : ℝ≥0) : WithTop ℝ≥0) :=
      (WithTop.coe_sInf' hne (OrderBot.bddBelow S)).symm
    rw [hL, hR, hmap]
    simp

end Kallenberg.Internal.LevyProcesses

namespace Kallenberg.Internal.LevyProcesses

/-- For a continuous path, after its first exit time from `(-∞, r]`, the first exit time from
`(-∞, r + h]` is the same as the first exit time from `(-∞, h]` for the shifted path. -/
private lemma exitTimePath_add_shift {w : ℝ≥0 → ℝ} (hw : Continuous w) {r : ℝ≥0}
    (hw0 : w 0 ≤ (r : ℝ)) (hfin : exitTimePath w r ≠ ⊤) (h : ℝ≥0) :
    exitTimePath w (r + h) =
      exitTimePath w r +
        exitTimePath (fun u : ℝ≥0 ↦ w (WithTop.untopD 0 (exitTimePath w r) + u) -
          w (WithTop.untopD 0 (exitTimePath w r))) h := by
  classical
  let a : ℝ≥0 := WithTop.untopD 0 (exitTimePath w r)
  have hT : (a : WithTop ℝ≥0) = exitTimePath w r := by
    cases h : exitTimePath w r with
    | top => exact (hfin h).elim
    | coe u =>
        dsimp only [a]
        rw [h, WithTop.untopD_coe]
  have hwa : w a = (r : ℝ) := exitTimePath_value_of_continuous hw hw0 hfin
  let Sh : Set ℝ≥0 := {v : ℝ≥0 | (h : ℝ) < w (a + v) - w a}
  have hset : {u : ℝ≥0 | ((r + h : ℝ≥0) : ℝ) < w u} =
      (fun v : ℝ≥0 ↦ a + v) '' Sh := by
    ext u
    constructor
    · intro hu
      change ((r + h : ℝ≥0) : ℝ) < w u at hu
      have huR : ((r : ℝ≥0) : ℝ) < w u := by
        have hle : ((r : ℝ≥0) : ℝ) ≤ ((r + h : ℝ≥0) : ℝ) := by
          exact_mod_cast le_add_right le_rfl
        linarith
      have hau : a ≤ u := by
        have hle := sInf_le (show (u : WithTop ℝ≥0) ∈
          (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | ((r : ℝ≥0) : ℝ) < w t}
          from ⟨u, huR, rfl⟩)
        change exitTimePath w r ≤ (u : WithTop ℝ≥0) at hle
        rw [← hT] at hle
        exact WithTop.coe_le_coe.1 hle
      refine ⟨u - a, ?_, add_tsub_cancel_of_le hau⟩
      change (h : ℝ) < w (a + (u - a)) - w a
      rw [add_tsub_cancel_of_le hau, hwa]
      have hcast : ((r + h : ℝ≥0) : ℝ) = (r : ℝ) + (h : ℝ) := by
        push_cast; rfl
      rw [hcast] at hu
      linarith
    · rintro ⟨v, hv, rfl⟩
      change ((r + h : ℝ≥0) : ℝ) < w (a + v)
      change (h : ℝ) < w (a + v) - w a at hv
      have hv' : (h : ℝ) < w (a + v) - w a := hv
      rw [hwa] at hv'
      have hcast : ((r + h : ℝ≥0) : ℝ) = (r : ℝ) + (h : ℝ) := by
        push_cast; rfl
      rw [hcast]
      linarith
  change exitTimePath w (r + h) =
    exitTimePath w r + exitTimePath (fun u : ℝ≥0 ↦ w (a + u) - w a) h
  rw [← hT]
  change sInf ((fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' {u : ℝ≥0 | ((r + h : ℝ≥0) : ℝ) < w u}) =
    (a : WithTop ℝ≥0) + sInf ((fun v : ℝ≥0 ↦ (v : WithTop ℝ≥0)) '' Sh)
  rw [hset, Set.image_image]
  exact sInf_coe_image_add a Sh

end Kallenberg.Internal.LevyProcesses

namespace Kallenberg.Internal.LevyProcesses

private lemma exitTimePath_coe_untopD {w : ℝ≥0 → ℝ} {r : ℝ≥0}
    (hfin : exitTimePath w r ≠ ⊤) :
    (((WithTop.untopD 0 (exitTimePath w r) : ℝ≥0)) : WithTop ℝ≥0) = exitTimePath w r := by
  cases h : exitTimePath w r with
  | top => exact (hfin h).elim
  | coe u => rw [WithTop.untopD_coe]

private lemma exitTimePath_untopD_mono (w : ℝ≥0 → ℝ) (hfin : ∀ r, exitTimePath w r ≠ ⊤) :
    Monotone fun r : ℝ≥0 => WithTop.untopD 0 (exitTimePath w r) := by
  intro r s hrs
  rw [← WithTop.coe_le_coe, exitTimePath_coe_untopD (hfin r), exitTimePath_coe_untopD (hfin s)]
  exact exitTimePath_mono w hrs

private lemma exitTimePath_rightContinuous (w : ℝ≥0 → ℝ) (hfin : ∀ r, exitTimePath w r ≠ ⊤) :
    IsRightContinuous fun r : ℝ≥0 => WithTop.untopD 0 (exitTimePath w r) := by
  intro a
  rw [ContinuousWithinAt]
  apply tendsto_order.2
  constructor
  · intro y hy
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hmono : WithTop.untopD 0 (exitTimePath w a) ≤ WithTop.untopD 0 (exitTimePath w r) :=
      exitTimePath_untopD_mono w hfin hr.le
    exact lt_of_lt_of_le hy hmono
  · intro y hy
    have hlt : exitTimePath w a < (y : WithTop ℝ≥0) := by
      rw [← exitTimePath_coe_untopD (hfin a)]
      exact WithTop.coe_lt_coe.2 hy
    have hsInf : exitTimePath w a =
        sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | (a : ℝ) < w t}) := rfl
    rw [hsInf, sInf_lt_iff] at hlt
    obtain ⟨x, hxmem, hxlt⟩ := hlt
    obtain ⟨t, htS, rfl⟩ := hxmem
    have hty : t < y := WithTop.coe_lt_coe.1 hxlt
    have hwt_nonneg : (0 : ℝ) ≤ w t :=
      le_of_lt (lt_of_le_of_lt (NNReal.coe_nonneg a) htS)
    have ha_lt_b : a < Real.toNNReal (w t) := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hwt_nonneg]
      exact htS
    obtain ⟨q, hq0, haq, hqb⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 ha_lt_b
    filter_upwards [Ioo_mem_nhdsGT haq] with r hr
    have hrw : ((r : ℝ≥0) : ℝ) < w t := by
      have h1 : ((r : ℝ≥0) : ℝ) < ((Real.toNNReal q : ℝ≥0) : ℝ) := by exact_mod_cast hr.2
      have h2 : ((Real.toNNReal q : ℝ≥0) : ℝ) < ((Real.toNNReal (w t) : ℝ≥0) : ℝ) := by
        exact_mod_cast hqb
      rw [Real.coe_toNNReal _ hwt_nonneg] at h2
      exact lt_trans h1 h2
    have hle : exitTimePath w r ≤ (t : WithTop ℝ≥0) :=
      sInf_le ⟨t, hrw, rfl⟩
    have hrf_le_t : WithTop.untopD 0 (exitTimePath w r) ≤ t := by
      rw [← WithTop.coe_le_coe, exitTimePath_coe_untopD (hfin r)]
      exact hle
    exact lt_of_le_of_lt hrf_le_t hty

private lemma isCadlag_exitTimePath (w : ℝ≥0 → ℝ) (hfin : ∀ r, exitTimePath w r ≠ ⊤) :
    IsCadlag fun r : ℝ≥0 => WithTop.untopD 0 (exitTimePath w r) where
  isRightContinuous := exitTimePath_rightContinuous w hfin
  tendsto_nhdsLT x :=
    ⟨sSup ((fun r : ℝ≥0 => WithTop.untopD 0 (exitTimePath w r)) '' Iio x),
      (exitTimePath_untopD_mono w hfin).tendsto_nhdsLT x⟩

/-- Path properties of the first exit time process of a Brownian motion, for all levels at once. -/
private lemma ae_firstExitTime_path_properties_of_isBrownianReal {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, (∀ r : ℝ≥0, firstExitTime B (Set.Iic (r : ℝ)) ω ≠ ⊤) ∧
      (Monotone fun r : ℝ≥0 ↦ (firstExitTime B (Set.Iic (r : ℝ)) ω).untopD 0) ∧
      IsCadlag fun r : ℝ≥0 ↦ (firstExitTime B (Set.Iic (r : ℝ)) ω).untopD 0 := by
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero, ae_exitTime_ne_top_of_isBrownianReal hB]
    with ω hcont h0 hfin
  have hpathfin : ∀ r : ℝ≥0, exitTimePath (fun t ↦ B t ω) r ≠ ⊤ := by
    intro r
    rw [← firstExitTime_eq_exitTimePath B r ω]
    exact hfin r
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [firstExitTime_eq_exitTimePath B r ω]
    exact hpathfin r
  · intro r s hrs
    change WithTop.untopD 0 (firstExitTime B (Set.Iic (r : ℝ)) ω) ≤
      WithTop.untopD 0 (firstExitTime B (Set.Iic (s : ℝ)) ω)
    rw [firstExitTime_eq_exitTimePath B r ω, firstExitTime_eq_exitTimePath B s ω]
    exact exitTimePath_untopD_mono (fun t ↦ B t ω) hpathfin hrs
  · have hfun : (fun r : ℝ≥0 => (firstExitTime B (Set.Iic (r : ℝ)) ω).untopD 0) =
        fun r : ℝ≥0 => WithTop.untopD 0 (exitTimePath (fun t ↦ B t ω) r) := by
      funext r
      rw [firstExitTime_eq_exitTimePath B r ω]
    rw [hfun]
    exact isCadlag_exitTimePath (fun t ↦ B t ω) hpathfin

end Kallenberg.Internal.LevyProcesses

namespace Kallenberg.Internal.LevyProcesses

private lemma isBrownianVec_toEuclideanOne {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hY : IsBrownianReal Y P) :
    IsBrownianVec (fun t ω ↦ toEuclideanOne (Y t ω)) P := by
  refine ⟨fun i => ?_, iIndepFun.of_subsingleton⟩
  have hcoord : (fun t ω ↦ (toEuclideanOne (Y t ω)) i) = Y := by
    funext t ω
    fin_cases i
    simp [toEuclideanOne_apply]
  rw [hcoord]
  exact hY

private lemma isBrownianReal_of_indistinguishable {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B Y : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hYB : ∀ᵐ ω ∂P, ∀ t, Y t ω = B t ω) (hYc : ∀ ω, Continuous fun t ↦ Y t ω) :
    IsBrownianReal Y P := by
  refine ⟨hB.toIsPreBrownianReal.congr fun t => ?_, ?_⟩
  · filter_upwards [hYB] with ω hω
    exact (hω t).symm
  · exact ae_of_all P hYc

/-! ### The Lévy measure -/

/-- Integrability of `min x 1` for the measure `x^{-3/2} dx` on the half-line. -/
private lemma integrableOn_min_mul_rpow :
    IntegrableOn (fun x : ℝ ↦ min x 1 * x ^ (-(3 / 2) : ℝ)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2) : ℝ)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [min_eq_left hx.2]
    nth_rw 2 [← Real.rpow_one x]
    rw [← Real.rpow_add hx.1]
    norm_num
  · refine (integrableOn_Ioi_rpow_of_lt (a := (-(3 / 2) : ℝ)) (by norm_num) zero_lt_one).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [min_eq_right (le_of_lt hx), one_mul]

private lemma one_sub_exp_nonneg {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-(u * x)) := by
  have : Real.exp (-(u * x)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hu hx))
  linarith

private lemma one_sub_exp_le {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    1 - Real.exp (-(u * x)) ≤ (u + 1) * min x 1 := by
  have h1 := Real.add_one_le_exp (-(u * x))
  have h2 := (Real.exp_pos (-(u * x))).le
  rcases le_total x 1 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

private lemma integrableOn_one_sub_exp {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun x : ℝ ↦ (1 - Real.exp (-(u * x))) * x ^ (-(3 / 2) : ℝ)) (Ioi 0) := by
  refine (integrableOn_min_mul_rpow.const_mul (u + 1)).mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ ?_)
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  rw [Real.norm_of_nonneg (mul_nonneg (one_sub_exp_nonneg hu hx0) (Real.rpow_nonneg hx0 _)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (one_sub_exp_le hu hx0) (Real.rpow_nonneg hx0 _)

/-- The integral `∫_0^∞ (1 - e^{-u x}) x^{-3/2} dx = 2 √(π u)`, by integration by parts. -/
private lemma integral_one_sub_exp {u : ℝ} (hu : 0 < u) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(u * x))) * x ^ (-(3 / 2) : ℝ) = 2 * √Real.pi * √u := by
  let F : ℝ → ℝ := fun x ↦ -2 * x ^ (-(1 / 2) : ℝ) * (1 - Real.exp (-(u * x)))
  let G : ℝ → ℝ := fun x ↦ x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(u * x))
  have hG : ∫ x in Ioi (0 : ℝ), G x = (1 / u) ^ (1 / 2 : ℝ) * √Real.pi := by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hu, Real.Gamma_one_half_eq]
  have hGi : IntegrableOn G (Ioi 0) := by
    by_contra h
    have h0 := integral_undef h
    rw [hG] at h0
    have : 0 < (1 / u) ^ (1 / 2 : ℝ) * √Real.pi := by positivity
    exact this.ne' h0
  have hI := integrableOn_one_sub_exp hu.le
  have hder (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt F ((1 - Real.exp (-(u * x))) * x ^ (-(3 / 2) : ℝ) - 2 * u * G x) x := by
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-(1 / 2) : ℝ)) (-(1 / 2) * x ^ (-(1 / 2) - 1 : ℝ)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(u * x))) (-(Real.exp (-(u * x)) * -(u * 1))) x :=
      ((((hasDerivAt_id x).const_mul u).neg).exp).const_sub 1
    refine ((h1.const_mul (-2)).mul h2).congr_deriv ?_
    have e1 : (-(1 / 2) - 1 : ℝ) = -(3 / 2) := by norm_num
    have e2 : ((1 / 2 : ℝ) - 1) = -(1 / 2) := by norm_num
    simp only [G, e1, e2]
    ring
  have hF0 : F 0 = 0 := by simp [F]
  have hbd (x : ℝ) (hx : 0 < x) : |F x| ≤ 2 * u * x ^ (1 / 2 : ℝ) := by
    have h0 := one_sub_exp_nonneg hu.le hx.le
    have h1 : 1 - Real.exp (-(u * x)) ≤ u * x := by
      have := Real.add_one_le_exp (-(u * x)); linarith
    have h2 : x ^ (1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) * x := by
      nth_rw 3 [← Real.rpow_one x]
      rw [← Real.rpow_add hx]; norm_num
    have h3 := Real.rpow_nonneg hx.le (-(1 / 2) : ℝ)
    simp only [F]
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h3, h2]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left h1 h3]
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hF0]
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ 2 * u * x ^ (1 / 2 : ℝ)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using hbd x hx
    · have h : Tendsto (fun x : ℝ ↦ 2 * u * x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 (2 * u * (0 : ℝ) ^ (1 / 2 : ℝ))) :=
        ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto).const_mul _
      rw [Real.zero_rpow (by norm_num), mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ 2 * x ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)).const_mul 2
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h0 := one_sub_exp_nonneg hu.le hx.le
    have h1 : 1 - Real.exp (-(u * x)) ≤ 1 := by linarith [Real.exp_pos (-(u * x))]
    have h3 := Real.rpow_nonneg hx.le (-(1 / 2) : ℝ)
    simp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h3]
    norm_num
    nlinarith
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hder (hI.sub (hGi.const_mul (2 * u))) hlim
  rw [integral_sub hI (hGi.const_mul (2 * u)), integral_const_mul, hG, hF0, sub_zero, sub_eq_zero] at h
  rw [h, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
  have hs : √u * √u = u := Real.mul_self_sqrt hu.le
  have hs0 : √u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  field_simp
  linear_combination (-1 : ℝ) * hs

private lemma stableLevyMeasure_half_eq (c : ℝ≥0) :
    stableLevyMeasure (1 / 2) c 0 =
      (volume.restrict (Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (c * x ^ (-(3 / 2) : ℝ)) := by
  rw [stableLevyMeasure, ← withDensity_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), ite_eq_left hx, abs_of_pos hx]
    norm_num
  · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx), ite_eq_right hx]
    simp

private lemma lintegral_min_stableLevyMeasure_half (c : ℝ≥0) :
    ∫⁻ x, min ‖x‖ₑ 1 ∂stableLevyMeasure (1 / 2) c 0 < ∞ := by
  rw [stableLevyMeasure_half_eq, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lt_of_le_of_lt (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_))
    ((integrableOn_min_mul_rpow.const_mul (c : ℝ)).lintegral_lt_top)
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have h1 : 0 ≤ (c : ℝ) * x ^ (-(3 / 2) : ℝ) := mul_nonneg c.2 (Real.rpow_nonneg hx0 _)
  simp only [Pi.mul_apply]
  rw [Real.enorm_eq_ofReal hx0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min, ← ENNReal.ofReal_mul h1]
  congr 1
  ring

private lemma integral_one_sub_exp_stableLevyMeasure {u : ℝ} (hu : 0 ≤ u) :
    ∫ x, (1 - Real.exp (-(u * x))) ∂stableLevyMeasure (1 / 2) (√(2 * Real.pi))⁻¹.toNNReal 0 = √(2 * u) := by
  have hc : (((√(2 * Real.pi))⁻¹.toNNReal : ℝ≥0) : ℝ) = (√(2 * Real.pi))⁻¹ :=
    Real.coe_toNNReal _ (by positivity)
  rw [stableLevyMeasure_half_eq, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hc]
  have h : ∫ x in Ioi (0 : ℝ), (ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * x ^ (-(3 / 2) : ℝ))).toReal •
      (1 - Real.exp (-(u * x))) =
      ∫ x in Ioi (0 : ℝ), (√(2 * Real.pi))⁻¹ * ((1 - Real.exp (-(u * x))) * x ^ (-(3 / 2) : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have h1 := Real.rpow_nonneg (le_of_lt hx) (-(3 / 2) : ℝ)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [h, integral_const_mul]
  rcases hu.eq_or_lt with rfl | hu
  · simp
  · rw [integral_one_sub_exp hu, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
    have h3 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp
    linear_combination (-1 : ℝ) * h2

/-- The characteristic pair of the first passage time of the level `1`. -/
private noncomputable def passagePair : OrthantPair 1 where
  drift := toEuclideanOne ((0 : ℝ≥0) : ℝ)
  levy := (stableLevyMeasure (1 / 2) (√(2 * Real.pi))⁻¹.toNNReal 0).map toEuclideanOne
  drift_mem := toEuclideanOne_mem_nonnegOrthant le_rfl
  levy_compl := by
    have hS : MeasurableSet (nonnegOrthant 1)ᶜ :=
      (Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant (d := 1)).measurableSet.compl
    rw [Measure.map_apply continuous_toEuclideanOne.measurable hS, stableLevyMeasure_half_eq]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply (continuous_toEuclideanOne.measurable hS)]
    refine measure_mono_null (t := ∅) (fun x hx ↦ ?_) measure_empty
    exact hx.1 (toEuclideanOne_mem_nonnegOrthant (le_of_lt hx.2))
  levy_zero := by
    rw [Measure.map_apply continuous_toEuclideanOne.measurable (measurableSet_singleton _), stableLevyMeasure_half_eq]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply (continuous_toEuclideanOne.measurable (measurableSet_singleton _))]
    refine measure_mono_null (t := ∅) (fun x hx ↦ ?_) measure_empty
    have h1 : toEuclideanOne x = 0 := hx.1
    have h2 := toEuclideanOne_apply x
    rw [h1] at h2
    exact (ne_of_gt hx.2) h2.symm
  lintegral_lt_top := by
    rw [lintegral_map (by fun_prop) continuous_toEuclideanOne.measurable]
    have h (x : ℝ) : ‖toEuclideanOne x‖ₑ = ‖x‖ₑ := by
      simp [toEuclideanOne, enorm_eq_nnnorm]
    simp only [h]
    exact lintegral_min_stableLevyMeasure_half _

/-- A law on the half-line with Laplace transform `e^{-√(2 u)}` has drift `0` and the Lévy measure
`(2 π)^{-1/2} x^{-3/2} dx`. -/
private lemma hasNonnegCharacteristics_of_laplace {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) (h0 : ∀ᵐ ω ∂P, 0 ≤ ξ ω)
    (hL : ∀ u : ℝ, 0 ≤ u → ∫ ω, Real.exp (-(u * ξ ω)) ∂P = Real.exp (-√(2 * u))) :
    HasNonnegCharacteristics (P.map ξ) 0 (stableLevyMeasure (1 / 2) (√(2 * Real.pi))⁻¹.toNNReal 0) := by
  refine ⟨passagePair, rfl, rfl, ?_⟩
  obtain ⟨μ, hμ, hμ0, hμT⟩ := passagePair.exists_hasOrthantCharacteristics
  have hm := continuous_toEuclideanOne.measurable
  have hS : MeasurableSet (nonnegOrthant 1)ᶜ :=
    (Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant (d := 1)).measurableSet.compl
  have hp : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ).2 inferInstance
  have hp' : IsProbabilityMeasure ((P.map ξ).map toEuclideanOne) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hp
  suffices h : (P.map ξ).map toEuclideanOne = μ by rw [h]; exact hμT
  refine Kallenberg.Internal.InfinitelyDivisible.eq_of_laplaceTransform_eq_on_nonnegOrthant ?_ hμ0 fun u hu ↦ ?_
  · rw [Measure.map_apply hm hS, Measure.map_apply_of_aemeasurable hξ (hm hS)]
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 h0)
    exact fun h ↦ hω (toEuclideanOne_mem_nonnegOrthant h)
  · have h1 := hμT.laplaceTransform_eq hu
    rw [laplaceTransform] at h1
    rw [h1]
    have hu0 : 0 ≤ u 0 := hu 0
    rw [← toEuclideanOne_coordinate u, integral_map hm.aemeasurable (by fun_prop),
      integral_map hξ (by simp only [inner_toEuclideanOne]; fun_prop)]
    simp only [passagePair]
    rw [integral_map hm.aemeasurable (by fun_prop)]
    simp only [inner_toEuclideanOne, NNReal.coe_zero, mul_zero, zero_add]
    rw [hL _ hu0, integral_one_sub_exp_stableLevyMeasure hu0]

/-! ### Independent increments -/

/-! ### Passage times of a Brownian motion without exceptional paths -/

/-- The finite passage time of the level `r`. -/
private noncomputable def passage (w : ℝ≥0 → ℝ) (r : ℝ≥0) : ℝ≥0 := (exitTimePath w r).untopD 0

/-- A Brownian motion such that every path is continuous, starts at `0`, and is unbounded above. -/
private structure IsGoodBrownian {Ω : Type*} {m : MeasurableSpace Ω} (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (W t)
  continuous : ∀ ω, Continuous fun t ↦ W t ω
  zero : ∀ ω, W 0 ω = 0
  unbounded : ∀ ω (r : ℝ≥0), ∃ t, (r : ℝ) < W t ω
  isBrownianReal : IsBrownianReal W P

section Path

variable {w : ℝ≥0 → ℝ}

private lemma coe_passage (hu : ∀ r : ℝ≥0, ∃ t, (r : ℝ) < w t) (r : ℝ≥0) :
    (passage w r : WithTop ℝ≥0) = exitTimePath w r :=
  exitTimePath_coe_untopD ((exitTimePath_lt_top_iff w r).2 (hu r)).ne

private lemma passage_lt_iff (hu : ∀ r : ℝ≥0, ∃ t, (r : ℝ) < w t) (r t : ℝ≥0) :
    passage w r < t ↔ ∃ s < t, (r : ℝ) < w s := by
  rw [← WithTop.coe_lt_coe, coe_passage hu, exitTimePath, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hst⟩
    exact ⟨s, WithTop.coe_lt_coe.1 hst, hs⟩
  · rintro ⟨s, hst, hs⟩
    exact ⟨_, ⟨s, hs, rfl⟩, WithTop.coe_lt_coe.2 hst⟩

private lemma apply_passage (hw : Continuous w) (hw0 : w 0 = 0) (hu : ∀ r : ℝ≥0, ∃ t, (r : ℝ) < w t) (r : ℝ≥0) :
    w (passage w r) = r :=
  exitTimePath_value_of_continuous hw (hw0.trans_le r.2) ((exitTimePath_lt_top_iff w r).2 (hu r)).ne

private lemma le_of_le_passage (hw : Continuous w) (hw0 : w 0 = 0) (hu : ∀ r : ℝ≥0, ∃ t, (r : ℝ) < w t) {r s : ℝ≥0}
    (hs : s ≤ passage w r) : w s ≤ r := by
  rcases hs.eq_or_lt with rfl | hs
  · exact (apply_passage hw hw0 hu r).le
  · by_contra h
    exact lt_irrefl s (hs.trans_le (le_of_forall_gt fun t ht ↦ (passage_lt_iff hu r t).2 ⟨s, ht, not_le.1 h⟩))

private lemma passage_mono (hu : ∀ r : ℝ≥0, ∃ t, (r : ℝ) < w t) : Monotone (passage w) :=
  exitTimePath_untopD_mono w fun r ↦ ((exitTimePath_lt_top_iff w r).2 (hu r)).ne

private lemma passage_add (hw : Continuous w) (hw0 : w 0 = 0) (hu : ∀ r : ℝ≥0, ∃ t, (r : ℝ) < w t) (r h : ℝ≥0) :
    passage w (r + h) = passage w r + passage (fun u ↦ w (passage w r + u) - w (passage w r)) h := by
  have h1 := exitTimePath_add_shift hw (hw0.trans_le r.2) ((exitTimePath_lt_top_iff w r).2 (hu r)).ne h
  have h2 : ∀ s : ℝ≥0, ∃ t, (s : ℝ) < w (passage w r + t) - w (passage w r) := by
    intro s
    obtain ⟨t, ht⟩ := hu (r + s)
    have hrt : passage w r ≤ t := by
      by_contra hlt
      have h3 := le_of_le_passage hw hw0 hu (not_le.1 hlt).le
      rw [NNReal.coe_add] at ht
      linarith [NNReal.coe_nonneg s]
    refine ⟨t - passage w r, ?_⟩
    rw [add_tsub_cancel_of_le hrt, apply_passage hw hw0 hu]
    rw [NNReal.coe_add] at ht
    linarith
  apply WithTop.coe_injective
  rw [WithTop.coe_add, coe_passage hu, coe_passage h2, coe_passage hu]
  exact h1

private lemma passage_eq_rat (hw : Continuous w) (hw0 : w 0 = 0) (r : ℝ≥0) :
    passage w r = (exitTimeRat r w).untopD 0 := by
  rw [exitTimeRat_eq_sInf hw (hw0.trans_le r.2)]
  rfl

private lemma passage_scale (hu : ∀ r : ℝ≥0, ∃ t, (r : ℝ) < w t) {q : ℝ≥0} (hq : 0 < q)
    (hu' : ∀ r : ℝ≥0, ∃ t, (r : ℝ) < (q : ℝ)⁻¹ * w (q ^ 2 * t)) (r : ℝ≥0) :
    passage w (q * r) = q ^ 2 * passage (fun t ↦ (q : ℝ)⁻¹ * w (q ^ 2 * t)) r := by
  have hq' : (0 : ℝ) < q := hq
  have hq2 : 0 < q ^ 2 := pow_pos hq 2
  refine eq_of_forall_gt_iff fun t ↦ ?_
  rw [mul_comm (q ^ 2), ← lt_div_iff₀ hq2, passage_lt_iff hu, passage_lt_iff hu']
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s / q ^ 2, (div_lt_div_iff_of_pos_right hq2).2 hs, ?_⟩
    rw [mul_div_cancel₀ _ hq2.ne', inv_mul_eq_div, lt_div_iff₀ hq', mul_comm]
    exact_mod_cast h
  · rintro ⟨s, hs, h⟩
    refine ⟨q ^ 2 * s, ?_, ?_⟩
    · rw [mul_comm]; exact (lt_div_iff₀ hq2).1 hs
    · rw [inv_mul_eq_div, lt_div_iff₀ hq', mul_comm] at h
      exact_mod_cast h

end Path

private lemma measurable_nnreal_of_Iio {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℝ≥0}
    (h : ∀ s, MeasurableSet (f ⁻¹' Iio s)) : Measurable f :=
  measurable_of_Iio h

section Process

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}

/-- A Brownian motion is indistinguishable from one without exceptional paths: on a null set, the
path is replaced by `t ↦ t`. -/
private lemma exists_isGoodBrownian {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∃ W, IsGoodBrownian W P ∧ ∀ᵐ ω ∂P, ∀ t, W t ω = B t ω := by
  classical
  obtain ⟨Y, hYm, hYc, hY0, hYB⟩ := Kallenberg.Internal.Brownian.exists_continuous_modification hB
  have hne := ae_exitTime_ne_top_of_isBrownianReal (isBrownianReal_of_indistinguishable hB hYB hYc)
  let N := toMeasurable P {ω | ¬ ∀ r : ℝ≥0, firstExitTime Y (Iic (r : ℝ)) ω ≠ ⊤}
  have hN : P N = 0 := (measure_toMeasurable _).trans (ae_iff.1 hne)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then (t : ℝ) else Y t ω
  have hWB : ∀ᵐ ω ∂P, ∀ t, W t ω = B t ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN, hYB] with ω hω h t
    exact (ite_eq_right hω).trans (h t)
  have hWc (ω : Ω) : Continuous fun t ↦ W t ω := by
    by_cases hω : ω ∈ N
    · simpa only [W, ite_eq_left hω] using NNReal.continuous_coe
    · simpa only [W, ite_eq_right hω] using hYc ω
  refine ⟨W, ⟨fun t ↦ Measurable.ite hNm measurable_const (hYm t), hWc, fun ω ↦ ?_, fun ω r ↦ ?_,
    isBrownianReal_of_indistinguishable hB hWB hWc⟩, hWB⟩
  · by_cases hω : ω ∈ N
    · simp only [W, ite_eq_left hω, NNReal.coe_zero]
    · simp only [W, ite_eq_right hω, hY0]
  · by_cases hω : ω ∈ N
    · refine ⟨r + 1, ?_⟩
      simp only [W, ite_eq_left hω]
      push_cast
      linarith
    · simp only [W, ite_eq_right hω]
      have h : ∀ r : ℝ≥0, firstExitTime Y (Iic (r : ℝ)) ω ≠ ⊤ := by
        by_contra h
        exact hω (subset_toMeasurable _ _ h)
      have h1 := h r
      rw [firstExitTime_eq_exitTimePath] at h1
      exact (exitTimePath_lt_top_iff _ r).1 (lt_top_iff_ne_top.2 h1)

omit [IsProbabilityMeasure P] in
private lemma measurableSet_passage_lt (hW : IsGoodBrownian W P) {𝓕 : Filtration ℝ≥0 m} (had : Adapted 𝓕 W)
    (r : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) : MeasurableSet[𝓕 t] {ω | passage (fun t ↦ W t ω) r < s} := by
  have h : {ω | passage (fun t ↦ W t ω) r < s} =
      ⋃ n : {n : ℕ // TopologicalSpace.denseSeq ℝ≥0 n < s},
        {ω | (r : ℝ) < W (TopologicalSpace.denseSeq ℝ≥0 n) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [passage_lt_iff (hW.unbounded ω)]
    constructor
    · rintro ⟨v, hv, h⟩
      have hO : IsOpen (Iio s ∩ (fun t ↦ W t ω) ⁻¹' Ioi (r : ℝ)) :=
        isOpen_Iio.inter (isOpen_Ioi.preimage (hW.continuous ω))
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open hO ⟨v, hv, h⟩
      exact ⟨⟨n, hn.1⟩, hn.2⟩
    · rintro ⟨⟨n, hn⟩, h⟩
      exact ⟨_, hn, h⟩
  rw [h]
  exact MeasurableSet.iUnion fun n ↦ 𝓕.mono (n.2.le.trans hst) _ (had _ measurableSet_Ioi)

omit [IsProbabilityMeasure P] in
private lemma isWeaklyOptional_passage (hW : IsGoodBrownian W P) {𝓕 : Filtration ℝ≥0 m} (had : Adapted 𝓕 W) (r : ℝ≥0) :
    IsWeaklyOptional 𝓕 fun ω ↦ (passage (fun t ↦ W t ω) r : WithTop ℝ≥0) := by
  intro t _
  simpa only [WithTop.coe_lt_coe] using measurableSet_passage_lt hW had r le_rfl

omit [IsProbabilityMeasure P] in
private lemma measurable_passage_rightSpace (hW : IsGoodBrownian W P) {𝓕 : Filtration ℝ≥0 m} (had : Adapted 𝓕 W)
    {u r : ℝ≥0} (hur : u ≤ r) :
    Measurable[(isWeaklyOptional_passage hW had r).rightSpace] fun ω ↦ passage (fun t ↦ W t ω) u := by
  refine @measurable_nnreal_of_Iio Ω (isWeaklyOptional_passage hW had r).rightSpace _ fun s ↦ ?_
  have hτ := isWeaklyOptional_passage hW had r
  rw [(Kallenberg.rightSpace_eq hτ).1, (Kallenberg.rightSpace_eq hτ).2]
  refine ⟨𝓕.le s _ (measurableSet_passage_lt hW had u le_rfl), fun t _ ↦ ?_⟩
  have h : (fun ω ↦ passage (fun t ↦ W t ω) u) ⁻¹' Iio s ∩
      {ω | (passage (fun t ↦ W t ω) r : WithTop ℝ≥0) < t} =
      {ω | passage (fun t ↦ W t ω) u < min s t} ∩ {ω | passage (fun t ↦ W t ω) r < t} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq, WithTop.coe_lt_coe, lt_min_iff]
    exact ⟨fun h ↦ ⟨⟨h.1, (passage_mono (hW.unbounded ω) hur).trans_lt h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [h]
  exact (measurableSet_passage_lt hW had u (min_le_right s t)).inter (measurableSet_passage_lt hW had r le_rfl)

/-- The strong Markov property of a real Brownian motion. -/
private lemma strongMarkov_real (hW : IsBrownianReal W P) {𝓕 : Filtration ℝ≥0 m}
    (hF : HasIndepFutureIncrements W 𝓕 P) {τ : Ω → ℝ≥0} (hτ : IsWeaklyOptional 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ W t ω) (fun ω (t : ℝ≥0) ↦ W (τ ω + t) ω - W (τ ω) ω) P P ∧
      Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ W (τ ω + t) ω - W (τ ω) ω) inferInstance)
        hτ.rightSpace P := by
  have hm := continuous_toEuclideanOne.measurable
  let Ψ : (ℝ≥0 → ℝ) → ℝ≥0 → EuclideanSpace ℝ (Fin 1) := fun y t ↦ toEuclideanOne (y t)
  have hΨ : Measurable Ψ := measurable_pi_iff.2 fun t ↦ hm.comp (measurable_pi_apply t)
  let Φ : (ℝ≥0 → EuclideanSpace ℝ (Fin 1)) → ℝ≥0 → ℝ := fun y t ↦ y t 0
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun t ↦
    (show Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 by fun_prop).comp (measurable_pi_apply t)
  have hF' : HasIndepFutureIncrements (fun t ω ↦ toEuclideanOne (W t ω)) 𝓕 P := by
    refine ⟨fun t ↦ hm.comp (hF.adapted t), fun s ↦ indep_of_indep_of_le_left (hF.indep s) ?_⟩
    have e : (fun ω (t : ℝ≥0) ↦ toEuclideanOne (W (s + t) ω) - toEuclideanOne (W s ω)) =
        Ψ ∘ fun ω (t : ℝ≥0) ↦ W (s + t) ω - W s ω := by
      funext ω t
      exact toEuclideanOne_sub _ _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hΨ.comap_le
  obtain ⟨-, h1, h2⟩ := Kallenberg.hasStrongMarkovAt_and_identDistrib_and_indep (isBrownianVec_toEuclideanOne hW) hF' hτ
  have e1 : (fun ω (t : ℝ≥0) ↦ W t ω) = Φ ∘ fun ω (t : ℝ≥0) ↦ toEuclideanOne (W t ω) := by
    funext ω t
    exact (toEuclideanOne_apply _).symm
  have e2 : (fun ω (t : ℝ≥0) ↦ W (τ ω + t) ω - W (τ ω) ω) =
      Φ ∘ fun ω (t : ℝ≥0) ↦ toEuclideanOne (W (τ ω + t) ω) - toEuclideanOne (W (τ ω) ω) := by
    funext ω t
    simp only [Function.comp_apply, Φ, toEuclideanOne_sub, toEuclideanOne_apply]
  rw [e2]
  refine ⟨e1 ▸ h1.comp hΦ, indep_of_indep_of_le_left h2 ?_⟩
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hΦ.comap_le

/-- The measurable functional that gives the passage time of the level `r` of a continuous path. -/
private noncomputable def passageFun (r : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ := (((exitTimeRat r w).untopD 0 : ℝ≥0) : ℝ)

private lemma measurable_passageFun (r : ℝ≥0) : Measurable (passageFun r) :=
  measurable_coe_nnreal_real.comp ((measurable_exitTimeRat r).untopD 0)

omit [IsProbabilityMeasure P] in
private lemma measurable_path (hW : IsGoodBrownian W P) : Measurable fun ω (t : ℝ≥0) ↦ W t ω :=
  measurable_pi_iff.2 hW.measurable

omit [IsProbabilityMeasure P] in
private lemma coe_passage_eq (hW : IsGoodBrownian W P) (r : ℝ≥0) (ω : Ω) :
    (passage (fun t ↦ W t ω) r : ℝ) = passageFun r fun t ↦ W t ω :=
  congrArg _ (passage_eq_rat (hW.continuous ω) (hW.zero ω) r)

omit [IsProbabilityMeasure P] in
private lemma measurable_passage (hW : IsGoodBrownian W P) (r : ℝ≥0) :
    Measurable fun ω ↦ (passage (fun t ↦ W t ω) r : ℝ) := by
  simp only [coe_passage_eq hW]
  exact (measurable_passageFun r).comp (measurable_path hW)

/-- The increments of the passage times: law, and independence of the past. -/
private lemma identDistrib_and_indep_passage (hW : IsGoodBrownian W P) {𝓕 : Filtration ℝ≥0 m}
    (hF : HasIndepFutureIncrements W 𝓕 P) (r h : ℝ≥0) :
    IdentDistrib (fun ω ↦ (passage (fun t ↦ W t ω) h : ℝ))
        (fun ω ↦ (passage (fun t ↦ W t ω) (r + h) : ℝ) - passage (fun t ↦ W t ω) r) P P ∧
      Indep (MeasurableSpace.comap
        (fun ω ↦ (passage (fun t ↦ W t ω) (r + h) : ℝ) - passage (fun t ↦ W t ω) r) inferInstance)
        (isWeaklyOptional_passage hW hF.adapted r).rightSpace P := by
  obtain ⟨h1, h2⟩ := strongMarkov_real hW.isBrownianReal hF (isWeaklyOptional_passage hW hF.adapted r)
  have e1 : (fun ω ↦ (passage (fun t ↦ W t ω) h : ℝ)) = passageFun h ∘ fun ω (t : ℝ≥0) ↦ W t ω :=
    funext fun ω ↦ coe_passage_eq hW h ω
  have e2 : (fun ω ↦ (passage (fun t ↦ W t ω) (r + h) : ℝ) - passage (fun t ↦ W t ω) r) =
      passageFun h ∘ fun ω (t : ℝ≥0) ↦
        W (passage (fun t ↦ W t ω) r + t) ω - W (passage (fun t ↦ W t ω) r) ω := by
    funext ω
    rw [passage_add (hW.continuous ω) (hW.zero ω) (hW.unbounded ω) r h, NNReal.coe_add, add_sub_cancel_left]
    refine congrArg _ (passage_eq_rat ?_ ?_ h)
    · exact ((hW.continuous ω).comp (continuous_const.add continuous_id)).sub continuous_const
    · simp
  rw [e1, e2]
  refine ⟨h1.comp (measurable_passageFun h), indep_of_indep_of_le_left h2 ?_⟩
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_passageFun h).comap_le

/-- The passage times form a subordinator. -/
private lemma isSubordinator_passage (hW : IsGoodBrownian W P) :
    IsSubordinator (fun r ω ↦ (passage (fun t ↦ W t ω) r : ℝ)) P := by
  have hF := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_real hW.measurable hW.isBrownianReal
  have hinc := identDistrib_and_indep_passage hW hF
  have hzero : ∀ᵐ ω ∂P, (passage (fun t ↦ W t ω) 0 : ℝ) = 0 := by
    filter_upwards [ae_exitTime_zero_eq_zero_of_isBrownianReal hW.isBrownianReal] with ω hω
    have h := firstExitTime_eq_exitTimePath W 0 ω
    rw [NNReal.coe_zero, hω] at h
    rw [passage, ← h]
    rfl
  have hsmall : TendstoInMeasure P (fun r ω ↦ (passage (fun t ↦ W t ω) r : ℝ)) (𝓝 0) fun _ ↦ 0 := by
    intro ε hε
    refine tendsto_of_seq_tendsto fun v hv ↦ ?_
    refine tendstoInMeasure_of_tendsto_ae (f := fun n ω ↦ (passage (fun t ↦ W t ω) (v n) : ℝ))
      (fun n ↦ (measurable_passage hW (v n)).aestronglyMeasurable) ?_ ε hε
    filter_upwards [hzero] with ω hω
    have h1 : ContinuousWithinAt (passage fun t ↦ W t ω) (Ici 0) 0 :=
      continuousWithinAt_Ioi_iff_Ici.1 (exitTimePath_rightContinuous (fun t ↦ W t ω)
        (fun r ↦ ((exitTimePath_lt_top_iff _ r).2 (hW.unbounded ω r)).ne) 0)
    have h2 : Tendsto (passage fun t ↦ W t ω) (𝓝 0) (𝓝 (passage (fun t ↦ W t ω) 0)) := by
      have h3 : Ici (0 : ℝ≥0) = univ := Set.eq_univ_of_forall fun x ↦ (zero_le : (0 : ℝ≥0) ≤ x)
      rw [h3] at h1
      simpa only [ContinuousWithinAt, nhdsWithin_univ] using h1
    have h3 := ((NNReal.continuous_coe.tendsto _).comp h2).comp hv
    rw [hω] at h3
    exact h3
  refine ⟨⟨hzero, fun s t h ↦ (hinc s h).1.symm.trans (hinc t h).1, ?_, fun t ↦ ?_⟩,
    fun t ↦ ae_of_all _ fun ω ↦ NNReal.coe_nonneg _⟩
  · refine hasIndepIncrements_of_forall_indep
      (fun r ↦ (isWeaklyOptional_passage hW hF.adapted r).rightSpace) (fun s t hst ↦ ?_) fun s t hst ↦ ?_
    · exact measurable_coe_nnreal_real.comp (measurable_passage_rightSpace hW hF.adapted hst)
    · obtain ⟨h, rfl⟩ := exists_add_of_le hst
      exact (hinc s h).2
  · rw [tendstoInMeasure_iff_norm] at hsmall ⊢
    intro ε hε
    have key (s t : ℝ≥0) (hst : s ≤ t) :
        P {ω | ε ≤ ‖(passage (fun t ↦ W t ω) t : ℝ) - passage (fun t ↦ W t ω) s‖} =
          P {ω | ε ≤ ‖(passage (fun t ↦ W t ω) (t - s) : ℝ) - 0‖} := by
      have h1 := (hinc s (t - s)).1.measure_mem_eq (s := {x : ℝ | ε ≤ ‖x‖})
        (measurableSet_le measurable_const measurable_norm)
      rw [add_tsub_cancel_of_le hst] at h1
      simp only [sub_zero]
      exact h1.symm
    have h1 : Tendsto (fun s : ℝ≥0 ↦ max s t - min s t) (𝓝 t) (𝓝 0) := by
      have h : Continuous fun s : ℝ≥0 ↦ max s t - min s t := by fun_prop
      simpa using h.tendsto t
    refine ((hsmall ε hε).comp h1).congr fun s ↦ ?_
    simp only [Function.comp_apply]
    rcases le_total s t with h | h
    · rw [max_eq_right h, min_eq_left h, ← key s t h]
      simp only [norm_sub_rev]
    · rw [max_eq_left h, min_eq_right h, ← key t s h]

/-! ### The Laplace transform -/

/-- Optional sampling at a bounded time, compared with the time `0`. -/
private lemma integral_zero_le_integral_stoppedValue {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {Y : ℝ≥0 → Ω → ℝ} (hY : Submartingale Y 𝓕 P) (hrc : ∀ ω, IsRightContinuous fun t ↦ Y t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hbdd : IsAEBoundedTime P τ) :
    ∫ ω, Y 0 ω ∂P ≤ ∫ ω, stoppedValue Y τ ω ∂P := by
  have hσ : IsStoppingTime 𝓕 fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const 𝓕 0
  obtain ⟨-, h2⟩ := Kallenberg.submartingale_stoppedValue_min_le_condExp hY (ae_of_all _ hrc) hσ hτ hbdd
  have h3 : (fun ω ↦ min ((0 : ℝ≥0) : WithTop ℝ≥0) (τ ω)) = fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0) := funext fun ω ↦ by
    cases τ ω with
    | top => exact min_eq_left le_top
    | coe s => exact min_eq_left (WithTop.coe_le_coe.2 zero_le)
  have hle : hσ.ambientSpace ≤ m := fun A hA ↦ hA.1
  rw [← integral_condExp (f := stoppedValue Y τ) hle]
  rw [h3, stoppedValue_const] at h2
  exact integral_mono_ae (hY.integrable 0) integrable_condExp h2

/-- The Laplace transform of the passage time, by the stopped exponential martingale. -/
private lemma integral_exp_passage (hW : IsGoodBrownian W P) (r : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    ∫ ω, Real.exp (-(c ^ 2 / 2 * passage (fun t ↦ W t ω) r)) ∂P = Real.exp (-(c * r)) := by
  have hF := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_real hW.measurable hW.isBrownianReal
  have hF' := hasIndepFutureIncrements_rightCont
    (.of_forall fun ω t ↦ (hW.continuous ω).continuousWithinAt) hF
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (c * W t ω - c ^ 2 * (t : ℝ) / 2)
  have hM : Martingale M (Filtration.induced W hW.measurable).rightCont P :=
    Kallenberg.Internal.BrownianCalculus.martingale_exp_mul_brownian ⟨hW.isBrownianReal, hF'⟩ c
  have hMc (ω : Ω) : Continuous fun t ↦ M t ω := by
    have := hW.continuous ω
    fun_prop
  let τ : ℕ → Ω → ℝ≥0 := fun n ω ↦ min (passage (fun t ↦ W t ω) r) n
  have hτ (n : ℕ) : IsStoppingTime (Filtration.induced W hW.measurable).rightCont
      fun ω ↦ (τ n ω : WithTop ℝ≥0) := by
    have h := (Kallenberg.isWeaklyOptional_iff.1 (isWeaklyOptional_passage hW hF.adapted r)).min_const (n : ℝ≥0)
    simpa only [τ, WithTop.coe_min] using h
  have hbdd (n : ℕ) : IsAEBoundedTime P fun ω ↦ (τ n ω : WithTop ℝ≥0) :=
    ⟨n, ae_of_all _ fun ω ↦ WithTop.coe_le_coe.2 (min_le_right _ _)⟩
  have hM0 : ∫ ω, M 0 ω ∂P = 1 := by simp [M, hW.zero]
  have hone (n : ℕ) : ∫ ω, M (τ n ω) ω ∂P = 1 := by
    have h1 := integral_zero_le_integral_stoppedValue hM.submartingale
      (fun ω t ↦ (hMc ω).continuousWithinAt) (hτ n) (hbdd n)
    have h2 := integral_zero_le_integral_stoppedValue hM.neg.submartingale
      (fun ω t ↦ (hMc ω).neg.continuousWithinAt) (hτ n) (hbdd n)
    have h3 : ∫ ω, stoppedValue M (fun ω ↦ (τ n ω : WithTop ℝ≥0)) ω ∂P = ∫ ω, M (τ n ω) ω ∂P := rfl
    have h4 : ∫ ω, stoppedValue (-M) (fun ω ↦ (τ n ω : WithTop ℝ≥0)) ω ∂P = -∫ ω, M (τ n ω) ω ∂P :=
      integral_neg _
    have h5 : ∫ ω, (-M) 0 ω ∂P = -∫ ω, M 0 ω ∂P := integral_neg _
    rw [h3, hM0] at h1
    rw [h4, h5, hM0] at h2
    linarith
  have hWu : Measurable (Function.uncurry W) :=
    measurable_uncurry_of_continuous_of_measurable hW.continuous hW.measurable
  have hpm : Measurable fun ω ↦ passage (fun t ↦ W t ω) r := by
    have h := (measurable_passage hW r).real_toNNReal
    simpa only [Real.toNNReal_coe] using h
  have hlim : Tendsto (fun n : ℕ ↦ ∫ ω, M (τ n ω) ω ∂P) atTop
      (𝓝 (∫ ω, Real.exp (c * r) * Real.exp (-(c ^ 2 / 2 * passage (fun t ↦ W t ω) r)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (c * r)) (fun n ↦ ?_) (integrable_const _)
      (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · have h1 : Measurable (τ n) := hpm.min measurable_const
      have h2 : Measurable fun ω ↦ W (τ n ω) ω := hWu.comp (h1.prodMk measurable_id)
      exact (Real.measurable_exp.comp ((h2.const_mul c).sub
        (((measurable_coe_nnreal_real.comp h1).const_mul (c ^ 2)).div_const 2))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.2 ?_
      have h1 : W (τ n ω) ω ≤ r :=
        le_of_le_passage (hW.continuous ω) (hW.zero ω) (hW.unbounded ω) (min_le_left _ _)
      have h2 : 0 ≤ c ^ 2 * (τ n ω : ℝ) / 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left h1 hc]
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (passage (fun t ↦ W t ω) r)
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : τ n ω = passage (fun t ↦ W t ω) r := min_eq_left (hN.trans (Nat.cast_le.2 hn))
      simp only [M]
      rw [h1, apply_passage (hW.continuous ω) (hW.zero ω) (hW.unbounded ω), ← Real.exp_add]
      congr 1
      ring
  simp only [hone] at hlim
  have h := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [integral_const_mul] at h
  rw [Real.exp_neg]
  exact eq_inv_of_mul_eq_one_right h

/-! ### Stability -/

omit [IsProbabilityMeasure P] in
/-- The process of the passage times is strictly `1/2`-stable, by Brownian scaling. -/
private lemma isStrictlyStable_passage (hW : IsGoodBrownian W P) :
    IsStrictlyStable (fun r ω ↦ (passage (fun t ↦ W t ω) r : ℝ)) (1 / 2) P := by
  intro q hq
  have hq' : (0 : ℝ) < q := hq
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ (q : ℝ)⁻¹ * W (q ^ 2 * t) ω
  have hVB : IsBrownianReal V P := by
    have h := hW.isBrownianReal.smul (c := q ^ 2) (pow_pos hq 2).ne'
    have e : √((q ^ 2 : ℝ≥0) : ℝ) = q := by rw [NNReal.coe_pow, Real.sqrt_sq hq'.le]
    simpa only [e] using h
  have hV : IsGoodBrownian V P := by
    refine ⟨fun t ↦ (hW.measurable _).const_mul _, fun ω ↦ ?_, fun ω ↦ ?_, fun ω r ↦ ?_, hVB⟩
    · exact continuous_const.mul ((hW.continuous ω).comp (continuous_const.mul continuous_id))
    · simp only [V, mul_zero, hW.zero]
    · obtain ⟨t, ht⟩ := hW.unbounded ω (q * r)
      refine ⟨t / q ^ 2, ?_⟩
      simp only [V]
      rw [mul_div_cancel₀ _ (pow_pos hq 2).ne', inv_mul_eq_div, lt_div_iff₀ hq', mul_comm]
      exact_mod_cast ht
  let H : (ℝ≥0 → ℝ) → ℝ≥0 → ℝ := fun w r ↦ (q : ℝ) ^ (1 / 2 : ℝ)⁻¹ * passageFun r w
  have hH : Measurable H := measurable_pi_iff.2 fun r ↦ (measurable_passageFun r).const_mul _
  have hlaw : IdentDistrib (fun ω (t : ℝ≥0) ↦ V t ω) (fun ω (t : ℝ≥0) ↦ W t ω) P P :=
    ⟨(measurable_path hV).aemeasurable, (measurable_path hW).aemeasurable,
      Kallenberg.Internal.Brownian.map_path_eq_of_isPreBrownianReal hVB.toIsPreBrownianReal
        hW.isBrownianReal.toIsPreBrownianReal (measurable_path hV).aemeasurable (measurable_path hW).aemeasurable⟩
  have hpow : (q : ℝ) ^ (1 / 2 : ℝ)⁻¹ = (q : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast]
    norm_num
  have e1 : (fun ω (r : ℝ≥0) ↦ (passage (fun t ↦ W t ω) (q * r) : ℝ)) = H ∘ fun ω (t : ℝ≥0) ↦ V t ω := by
    funext ω r
    rw [passage_scale (hW.unbounded ω) hq (hV.unbounded ω) r, NNReal.coe_mul, NNReal.coe_pow]
    simp only [Function.comp_apply, H, hpow]
    rw [← coe_passage_eq hV]
  have e2 : (fun ω (r : ℝ≥0) ↦ (q : ℝ) ^ (1 / 2 : ℝ)⁻¹ * (passage (fun t ↦ W t ω) r : ℝ)) =
      H ∘ fun ω (t : ℝ≥0) ↦ W t ω := by
    funext ω r
    simp only [Function.comp_apply, H]
    rw [← coe_passage_eq hW]
  change IdentDistrib (fun ω (r : ℝ≥0) ↦ (passage (fun t ↦ W t ω) (q * r) : ℝ))
    (fun ω (r : ℝ≥0) ↦ (q : ℝ) ^ (1 / 2 : ℝ)⁻¹ * (passage (fun t ↦ W t ω) r : ℝ)) P P
  rw [e1, e2]
  exact hlaw.comp hH

/-! ### Transfer to an indistinguishable process -/

end Process

/-- [kallenberg2021], Theorem 16.12 (Lévy): for a real Brownian motion `B`, let
`T_r = inf {t ≥ 0 ; B_t > r}`, the first exit time of `B` from `(-∞, r]`. Almost surely all the
`T_r`, `r ≥ 0`, are finite, and `r ↦ T_r` is non-decreasing and right-continuous with left limits.
The process `T` is a strictly `1/2`-stable subordinator with drift `0` and with the Lévy measure
`(2 π)^{-1/2} x^{-3/2} dx` on `(0, ∞)`. -/
theorem isSubordinator_firstExitTime_of_isBrownianReal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {T : ℝ≥0 → Ω → WithTop ℝ≥0}
    (hT : ∀ r : ℝ≥0, T r = firstExitTime B (Set.Iic (r : ℝ))) :
    (∀ᵐ ω ∂P, (∀ r, T r ω ≠ ⊤) ∧ (Monotone fun r ↦ T r ω) ∧ IsCadlag fun r ↦ (T r ω).untopD 0) ∧
      IsSubordinator (fun r ω ↦ (((T r ω).untopD 0 : ℝ≥0) : ℝ)) P ∧
        IsStrictlyStable (fun r ω ↦ (((T r ω).untopD 0 : ℝ≥0) : ℝ)) (1 / 2) P ∧
          HasNonnegCharacteristics (P.map fun ω ↦ (((T 1 ω).untopD 0 : ℝ≥0) : ℝ)) 0
            (stableLevyMeasure (1 / 2) (√(2 * Real.pi))⁻¹.toNNReal 0) := by
  obtain ⟨W, hW, hWB⟩ := exists_isGoodBrownian hB
  have hWT : ∀ᵐ ω ∂P, ∀ r : ℝ≥0, (passage (fun t ↦ W t ω) r : ℝ) = (((T r ω).untopD 0 : ℝ≥0) : ℝ) := by
    filter_upwards [hWB] with ω hω r
    rw [hT, firstExitTime_eq_exitTimePath, passage]
    simp only [hω]
  have hm (r : ℝ≥0) := (measurable_passage hW r).aemeasurable (μ := P)
  refine ⟨?_, isSubordinator_congr (isSubordinator_passage hW) hm hWT, fun q hq ↦ ?_, ?_⟩
  · filter_upwards [ae_firstExitTime_path_properties_of_isBrownianReal hB] with ω hω
    simp only [hT]
    refine ⟨hω.1, fun r s hrs ↦ ?_, hω.2.2⟩
    simp only [firstExitTime_eq_exitTimePath]
    exact exitTimePath_mono _ hrs
  · have h := isStrictlyStable_passage hW q hq
    refine ((IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans h).trans
      (IdentDistrib.of_ae_eq h.aemeasurable_snd ?_)
    · filter_upwards [hWT] with ω hω
      funext r
      exact hω (q * r)
    · filter_upwards [hWT] with ω hω
      funext r
      rw [hω r]
  · rw [← Measure.map_congr (hWT.mono fun ω hω ↦ hω 1)]
    refine hasNonnegCharacteristics_of_laplace (hm 1) (ae_of_all _ fun ω ↦ NNReal.coe_nonneg _) fun u hu ↦ ?_
    have h := integral_exp_passage hW 1 (Real.sqrt_nonneg (2 * u))
    rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ u two_ne_zero, NNReal.coe_one, mul_one] at h
    exact h

end Kallenberg.Internal.LevyProcesses
