/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.SiteMarks

/-! # Càdlàg paths with given jumps

`exists_isCadlag_pathJump_eq`: a function `j` on `[0, ∞)` with values in the unit ball of a Banach
space and `j 0 = 0`, such that `{s ≤ t | |j s| > ε}` is finite for all `t` and `ε > 0`, is the jump
function of a càdlàg path. The path is the sum over the dyadic levels of `|j|` of tents which start
at the sites of the level and decrease to zero on short disjoint intervals. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

section Tent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine ramp on `[s, s + δ]` with value `v` at `s` and `0` at `s + δ`, extended by `0`
outside the interval. -/
private noncomputable def tentRamp (s δ : ℝ≥0) (v : E) (t : ℝ≥0) : E :=
  if s ≤ t ∧ t < s + δ then (1 - ((t : ℝ) - (s : ℝ)) / (δ : ℝ)) • v else 0

private lemma tentRamp_eq_affine {s δ : ℝ≥0} {v : E} {t : ℝ≥0}
    (h1 : s ≤ t) (h2 : t < s + δ) :
    tentRamp s δ v t = (1 - ((t : ℝ) - (s : ℝ)) / (δ : ℝ)) • v := by
  simp [tentRamp, h1, h2]

private lemma tentRamp_eq_zero_of_lt {s δ : ℝ≥0} {v : E} {t : ℝ≥0} (h : t < s) :
    tentRamp s δ v t = 0 := by
  simp [tentRamp, not_le.2 h]

private lemma tentRamp_eq_zero_of_ge {s δ : ℝ≥0} {v : E} {t : ℝ≥0} (h : s + δ ≤ t) :
    tentRamp s δ v t = 0 := by
  simp [tentRamp, not_lt.2 h]

private lemma tentRamp_norm_le {s δ : ℝ≥0} {v : E} (hδ : 0 < δ) {t : ℝ≥0}
    (h1 : s ≤ t) (h2 : t < s + δ) : ‖tentRamp s δ v t‖ ≤ ‖v‖ := by
  rw [tentRamp_eq_affine h1 h2]
  have hδpos : (0 : ℝ) < δ := by exact_mod_cast hδ
  have ht1 : (0 : ℝ) ≤ (t : ℝ) - (s : ℝ) := by
    exact sub_nonneg.mpr (by exact_mod_cast h1)
  have ht2 : (t : ℝ) - (s : ℝ) < δ := by
    have : (t : ℝ) < (s : ℝ) + (δ : ℝ) := by exact_mod_cast h2
    linarith
  have hr0 : 0 ≤ (t : ℝ) - (s : ℝ) := ht1
  have hcoef0 : 0 ≤ 1 - ((t : ℝ) - (s : ℝ)) / (δ : ℝ) := by
    have : ((t : ℝ) - (s : ℝ)) / (δ : ℝ) ≤ 1 := (div_le_one hδpos).2 ht2.le
    linarith
  have hcoef1 : 1 - ((t : ℝ) - (s : ℝ)) / (δ : ℝ) ≤ 1 := by
    have : 0 ≤ ((t : ℝ) - (s : ℝ)) / (δ : ℝ) := div_nonneg ht1 hδpos.le
    linarith
  calc ‖(1 - ((t : ℝ) - (s : ℝ)) / (δ : ℝ)) • v‖
      = |1 - ((t : ℝ) - (s : ℝ)) / (δ : ℝ)| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = (1 - ((t : ℝ) - (s : ℝ)) / (δ : ℝ)) * ‖v‖ := by rw [abs_of_nonneg hcoef0]
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hcoef1 (norm_nonneg v)
    _ = ‖v‖ := by ring

private lemma tentRamp_continuousOn_Ici {s δ : ℝ≥0} (hδ : 0 < δ) (v : E) :
    ContinuousOn (tentRamp s δ v) (Set.Ici s) := by
  let g : ℝ≥0 → E := fun t => (max (0 : ℝ) (1 - ((t : ℝ) - (s : ℝ)) / (δ : ℝ))) • v
  have hg : Continuous g := by
    have hcoe : Continuous fun t : ℝ≥0 => (t : ℝ) := continuous_subtype_val
    have hlin : Continuous fun t : ℝ≥0 => 1 - ((t : ℝ) - (s : ℝ)) / (δ : ℝ) :=
      continuous_const.sub ((hcoe.sub continuous_const).div_const (δ : ℝ))
    exact (continuous_const.max hlin).smul continuous_const
  refine hg.continuousOn.congr ?_
  intro t ht
  have hst : s ≤ t := ht
  have hδpos : (0 : ℝ) < δ := by exact_mod_cast hδ
  by_cases hlt : t < s + δ
  · rw [tentRamp_eq_affine hst hlt]
    have hcoef : 0 ≤ 1 - ((t : ℝ) - (s : ℝ)) / (δ : ℝ) := by
      have h1 : (0 : ℝ) ≤ (t : ℝ) - (s : ℝ) := by
        exact sub_nonneg.mpr (by exact_mod_cast hst)
      have h2 : (t : ℝ) - (s : ℝ) < δ := by
        have : (t : ℝ) < (s : ℝ) + (δ : ℝ) := by exact_mod_cast hlt
        linarith
      have : ((t : ℝ) - (s : ℝ)) / (δ : ℝ) ≤ 1 := (div_le_one hδpos).2 h2.le
      linarith
    rw [show g t = (max (0 : ℝ) (1 - ((t : ℝ) - (s : ℝ)) / (δ : ℝ))) • v from rfl,
      max_eq_right hcoef]
  · have hge : s + δ ≤ t := le_of_not_gt hlt
    rw [tentRamp_eq_zero_of_ge hge]
    have hcoef : 1 - ((t : ℝ) - (s : ℝ)) / (δ : ℝ) ≤ 0 := by
      have h2 : δ ≤ (t : ℝ) - (s : ℝ) := by
        have : (s : ℝ) + (δ : ℝ) ≤ (t : ℝ) := by exact_mod_cast hge
        linarith
      have : 1 ≤ ((t : ℝ) - (s : ℝ)) / (δ : ℝ) := (le_div_iff₀ hδpos).2 (by simpa using h2)
      linarith
    rw [show g t = (max (0 : ℝ) (1 - ((t : ℝ) - (s : ℝ)) / (δ : ℝ))) • v from rfl,
      max_eq_left hcoef, zero_smul]

private lemma tentRamp_continuousAt_of_gt {s δ : ℝ≥0} (hδ : 0 < δ) {v : E} {t : ℝ≥0}
    (hst : s < t) : ContinuousAt (tentRamp s δ v) t :=
  (tentRamp_continuousOn_Ici hδ v).continuousAt (Ici_mem_nhds hst)

private lemma tentRamp_continuousAt_of_lt {s δ : ℝ≥0} {v : E} {t : ℝ≥0}
    (hts : t < s) : ContinuousAt (tentRamp s δ v) t := by
  have hconst : ContinuousAt (fun _ : ℝ≥0 => (0 : E)) t := continuousAt_const
  refine hconst.congr ?_
  filter_upwards [Iio_mem_nhds hts] with u hu
  exact (tentRamp_eq_zero_of_lt hu).symm

private lemma isCadlag_tentRamp {s δ : ℝ≥0} (hδ : 0 < δ) (v : E) :
    IsCadlag (tentRamp s δ v) where
  isRightContinuous t := by
    rcases lt_trichotomy t s with hts | heq | hst
    · exact (tentRamp_continuousAt_of_lt hts).continuousWithinAt
    · subst t
      have hcont := (tentRamp_continuousOn_Ici hδ v).continuousWithinAt (le_rfl : s ∈ Set.Ici s)
      exact hcont.mono (Set.Ioi_subset_Ici_self)
    · exact (tentRamp_continuousAt_of_gt hδ hst).continuousWithinAt
  tendsto_nhdsLT t := by
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [show 𝓝[<] (0 : ℝ≥0) = ⊥ from by
        rw [show Set.Iio (0 : ℝ≥0) = ∅ by ext; simp, nhdsWithin_empty]]
      exact ⟨0, tendsto_bot⟩
    · have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht0)
      rcases le_or_gt t s with hts | hst
      · refine ⟨0, ?_⟩
        refine (tendsto_const_nhds (x := (0 : E))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hus : u < s := lt_of_lt_of_le hu hts
        exact (tentRamp_eq_zero_of_lt hus).symm
      · exact ⟨tentRamp s δ v t, (tentRamp_continuousAt_of_gt hδ hst).continuousWithinAt⟩

private lemma pathJump_tentRamp {s δ : ℝ≥0} (hδ : 0 < δ) (v : E) (hs : 0 < s) :
    pathJump (tentRamp s δ v) s = v := by
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt (a := s) ⟨0, hs⟩
  have hleft_lim : Tendsto (tentRamp s δ v) (𝓝[<] s) (𝓝 (0 : E)) := by
    refine (tendsto_const_nhds (x := (0 : E))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (tentRamp_eq_zero_of_lt hu).symm
  have hleft : Function.leftLim (tentRamp s δ v) s = 0 :=
    leftLim_eq_of_tendsto (h := hne) hleft_lim
  rw [pathJump, hleft, sub_zero]
  rw [tentRamp_eq_affine le_rfl (lt_add_of_pos_right s hδ)]
  simp

end Tent

section CadlagJumps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dyadic level `k` of the nonzero values of `j`: the points whose norm is in
`(2^{-(k+1)}, 2^{-k}]`. -/
private def siteLevel (j : ℝ≥0 → E) (k : ℕ) : Set ℝ≥0 :=
  {s | 0 < s ∧ (1 / 2 : ℝ) ^ (k + 1) < ‖j s‖ ∧ ‖j s‖ ≤ (1 / 2 : ℝ) ^ k}

omit [NormedSpace ℝ E] in
private lemma siteLevel_finite_inter {j : ℝ≥0 → E}
    (hfin : ∀ t : ℝ≥0, ∀ ε : ℝ, 0 < ε → {s : ℝ≥0 | 0 < s ∧ s ≤ t ∧ ε < ‖j s‖}.Finite)
    (k : ℕ) (t : ℝ≥0) : (siteLevel j k ∩ Set.Icc 0 t).Finite := by
  have hε : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  refine (hfin t _ hε).subset ?_
  intro s hs
  exact ⟨hs.1.1, hs.2.2, hs.1.2.1⟩

omit [NormedSpace ℝ E] in
private lemma siteLevel_finite_le {j : ℝ≥0 → E}
    (hfin : ∀ t : ℝ≥0, ∀ ε : ℝ, 0 < ε → {s : ℝ≥0 | 0 < s ∧ s ≤ t ∧ ε < ‖j s‖}.Finite)
    (k : ℕ) (t : ℝ≥0) : {s : siteLevel j k | (s : ℝ≥0) ≤ t}.Finite := by
  have hpre := (siteLevel_finite_inter hfin k t).preimage
    (f := (Subtype.val : siteLevel j k → ℝ≥0)) (by
      intro x _ y _ hxy
      exact Subtype.ext hxy)
  have hEq : {s : siteLevel j k | (s : ℝ≥0) ≤ t} =
      (Subtype.val : siteLevel j k → ℝ≥0) ⁻¹' (siteLevel j k ∩ Set.Icc 0 t) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc, s.2, true_and]
    constructor
    · intro hs
      exact ⟨by exact bot_le, hs⟩
    · intro hs
      exact hs.2
  rw [hEq]
  exact hpre

omit [NormedSpace ℝ E] in
/-- For a locally finite level, there is a positive separation `δ` smaller than `1` and
smaller than the gap to every later point of the level. -/
private lemma exists_level_delta {j : ℝ≥0 → E}
    (hfin : ∀ t : ℝ≥0, ∀ ε : ℝ, 0 < ε → {s : ℝ≥0 | 0 < s ∧ s ≤ t ∧ ε < ‖j s‖}.Finite)
    (k : ℕ) (s : ℝ≥0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧ ∀ r ∈ siteLevel j k, s < r → s + δ < r := by
  classical
  let B : Set ℝ≥0 := {r | r ∈ siteLevel j k ∧ s < r ∧ r ≤ s + 1}
  have hBfin : B.Finite := by
    refine (siteLevel_finite_inter hfin k (s + 1)).subset ?_
    intro r hr
    exact ⟨hr.1, le_of_lt hr.1.1, hr.2.2⟩
  by_cases hne : B.Nonempty
  · let F : Finset ℝ≥0 := hBfin.toFinset
    have hFne : F.Nonempty := by
      obtain ⟨r, hr⟩ := hne
      exact ⟨r, by simp [F, hBfin.mem_toFinset, hr]⟩
    let m : ℝ≥0 := F.min' hFne
    have hm_mem : m ∈ B := by
      have := Finset.min'_mem F hFne
      simpa [F, hBfin.mem_toFinset] using this
    have hsm : s < m := hm_mem.2.1
    have hmr : ∀ r ∈ B, m ≤ r := by
      intro r hr
      exact Finset.min'_le F r (by simp [F, hBfin.mem_toFinset, hr])
    refine ⟨min 1 ((m - s) / 2), ?_, min_le_left _ _, ?_⟩
    · have hpos : (0 : ℝ≥0) < m - s := tsub_pos_iff_lt.mpr hsm
      have hhalf : (0 : ℝ≥0) < (m - s) / 2 := by positivity
      exact lt_min (by norm_num) hhalf
    · intro r hr hsr
      by_cases hrs : r ≤ s + 1
      · have hrB : r ∈ B := ⟨hr, hsr, hrs⟩
        have hmle : m ≤ r := hmr r hrB
        have hhalf_le : (m - s) / 2 ≤ (r - s) / 2 := by
          gcongr
        have hdelta_le : min 1 ((m - s) / 2) ≤ (r - s) / 2 :=
          (min_le_right _ _).trans hhalf_le
        have hmid : s + (r - s) / 2 < r := by
          rw [← NNReal.coe_lt_coe]
          push_cast
          have hcoe : ((r - s : ℝ≥0) : ℝ) = (r : ℝ) - (s : ℝ) := by
            exact NNReal.coe_sub (le_of_lt hsr)
          rw [hcoe]
          have : (s : ℝ) < (r : ℝ) := by exact_mod_cast hsr
          linarith
        exact lt_of_le_of_lt (add_le_add_right hdelta_le s) hmid
      · have hs1r : s + 1 < r := lt_of_not_ge hrs
        have hdelta_le : min 1 ((m - s) / 2) ≤ 1 := min_le_left _ _
        exact lt_of_le_of_lt (add_le_add_right hdelta_le s) (by simpa using hs1r)
  · refine ⟨1, by norm_num, le_rfl, ?_⟩
    intro r hr hsr
    have hnle : ¬ r ≤ s + 1 := by
      intro hrs
      exact hne ⟨r, hr, hsr, hrs⟩
    exact lt_of_not_ge hnle

/-- The finite sum of tent ramps at the level `k`. -/
private noncomputable def levelSum (j : ℝ≥0 → E) (δ : ℕ → ℝ≥0 → ℝ≥0) (k : ℕ) (t : ℝ≥0) : E :=
  ∑' s : {s : ℝ≥0 // s ∈ siteLevel j k},
    tentRamp (s : ℝ≥0) (δ k (s : ℝ≥0)) (j (s : ℝ≥0)) t

private lemma levelSum_eq_finset {j : ℝ≥0 → E} {δ : ℕ → ℝ≥0 → ℝ≥0}
    (hfin : ∀ t : ℝ≥0, ∀ ε : ℝ, 0 < ε → {s : ℝ≥0 | 0 < s ∧ s ≤ t ∧ ε < ‖j s‖}.Finite)
    (k : ℕ) (t : ℝ≥0) :
    levelSum j δ k t =
      ∑ s ∈ (siteLevel_finite_le hfin k t).toFinset,
        tentRamp (s : ℝ≥0) (δ k (s : ℝ≥0)) (j (s : ℝ≥0)) t := by
  classical
  refine tsum_eq_sum ?_
  intro s hs
  have hnotle : ¬ (s : ℝ≥0) ≤ t := by
    intro hle
    exact hs (by simpa [Set.Finite.mem_toFinset] using hle)
  have hlt : t < (s : ℝ≥0) := lt_of_not_ge hnotle
  exact tentRamp_eq_zero_of_lt hlt

omit [NormedSpace ℝ E] in
private lemma levelSum_support_unique {j : ℝ≥0 → E} {δ : ℕ → ℝ≥0 → ℝ≥0}
    (hsep : ∀ k s r, r ∈ siteLevel j k → s < r → s + δ k s < r)
    (k : ℕ) {t : ℝ≥0} {s r : {s : ℝ≥0 // s ∈ siteLevel j k}}
    (hst : (s : ℝ≥0) ≤ t) (hts : t < (s : ℝ≥0) + δ k (s : ℝ≥0))
    (hrt : (r : ℝ≥0) ≤ t) (htr : t < (r : ℝ≥0) + δ k (r : ℝ≥0)) : s = r := by
  by_contra hne
  rcases lt_or_gt_of_ne (show (s : ℝ≥0) ≠ (r : ℝ≥0) from fun h => hne (Subtype.ext h)) with hsr | hrs
  · have hsep' := hsep k (s : ℝ≥0) (r : ℝ≥0) r.2 hsr
    exact (lt_irrefl (r : ℝ≥0)) (hrt.trans_lt (hts.trans hsep'))
  · have hsep' := hsep k (r : ℝ≥0) (s : ℝ≥0) s.2 hrs
    exact (lt_irrefl (s : ℝ≥0)) (hst.trans_lt (htr.trans hsep'))

private lemma norm_levelSum_le {j : ℝ≥0 → E} {δ : ℕ → ℝ≥0 → ℝ≥0}
    (hfin : ∀ t : ℝ≥0, ∀ ε : ℝ, 0 < ε → {s : ℝ≥0 | 0 < s ∧ s ≤ t ∧ ε < ‖j s‖}.Finite)
    (hδpos : ∀ k s, 0 < δ k s)
    (hsep : ∀ k s r, r ∈ siteLevel j k → s < r → s + δ k s < r)
    (k : ℕ) (t : ℝ≥0) : ‖levelSum j δ k t‖ ≤ (1 / 2 : ℝ) ^ k := by
  classical
  let F : Finset {s : ℝ≥0 // s ∈ siteLevel j k} := (siteLevel_finite_le hfin k t).toFinset
  rw [levelSum_eq_finset hfin k t]
  by_cases hne : ∃ s ∈ F, (s : ℝ≥0) ≤ t ∧ t < (s : ℝ≥0) + δ k (s : ℝ≥0)
  · obtain ⟨s0, hs0F, hs0le, hs0lt⟩ := hne
    have hsum_eq : ∑ s ∈ F, tentRamp (s : ℝ≥0) (δ k (s : ℝ≥0)) (j (s : ℝ≥0)) t =
        tentRamp (s0 : ℝ≥0) (δ k (s0 : ℝ≥0)) (j (s0 : ℝ≥0)) t := by
      refine Finset.sum_eq_single s0 ?_ ?_
      · intro s hsF hne0
        have hnot : ¬ ((s : ℝ≥0) ≤ t ∧ t < (s : ℝ≥0) + δ k (s : ℝ≥0)) := by
          rintro ⟨hsle, hslt⟩
          have hsle' : (s : ℝ≥0) ≤ t := hsle
          have hsu := s.2
          -- get positivity of s from siteLevel
          have hspos : 0 < (s : ℝ≥0) := s.2.1
          have hsup : (s : ℝ≥0) ∈ siteLevel j k := s.2
          have hseq := levelSum_support_unique hsep k (s := s) (r := s0) hsle hslt hs0le hs0lt
          exact hne0 hseq
        by_cases hle : (s : ℝ≥0) ≤ t
        · have hge : (s : ℝ≥0) + δ k (s : ℝ≥0) ≤ t := le_of_not_gt (fun h => hnot ⟨hle, h⟩)
          exact tentRamp_eq_zero_of_ge hge
        · exact tentRamp_eq_zero_of_lt (lt_of_not_ge hle)
      · intro hs0not
        exact absurd hs0F hs0not
    rw [hsum_eq]
    have hn := tentRamp_norm_le (s := (s0 : ℝ≥0)) (δ := δ k (s0 : ℝ≥0))
      (v := j (s0 : ℝ≥0)) (hδpos k (s0 : ℝ≥0)) hs0le hs0lt
    exact hn.trans s0.2.2.2
  · have hzero : ∀ s ∈ F, tentRamp (s : ℝ≥0) (δ k (s : ℝ≥0)) (j (s : ℝ≥0)) t = 0 := by
      intro s hsF
      by_cases hle : (s : ℝ≥0) ≤ t
      · have hge : (s : ℝ≥0) + δ k (s : ℝ≥0) ≤ t := by
          by_contra hlt
          exact hne ⟨s, hsF, hle, lt_of_not_ge hlt⟩
        exact tentRamp_eq_zero_of_ge hge
      · exact tentRamp_eq_zero_of_lt (lt_of_not_ge hle)
    rw [Finset.sum_eq_zero hzero, norm_zero]
    positivity

omit [NormedSpace ℝ E] in
private lemma isCadlag_finset_sum {ι : Type*} (F : Finset ι) {f : ι → ℝ≥0 → E}
    (hf : ∀ i ∈ F, IsCadlag (f i)) :
    IsCadlag (fun t : ℝ≥0 => ∑ i ∈ F, f i t) := by
  classical
  revert hf
  refine Finset.induction_on F ?_ ?_
  · intro _
    simp
  · intro a F ha ih hf
    have h1 : IsCadlag (f a) := hf a (Finset.mem_insert_self a F)
    have h2 : IsCadlag (fun t : ℝ≥0 => ∑ i ∈ F, f i t) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd : IsCadlag (fun t : ℝ≥0 => f a t + ∑ i ∈ F, f i t) := by
      have h := h1.add h2
      have hfun : (f a + (fun t : ℝ≥0 => ∑ i ∈ F, f i t)) =
          (fun t : ℝ≥0 => f a t + ∑ i ∈ F, f i t) := by
        funext t
        rfl
      simpa only [hfun] using h
    simpa only [Finset.sum_insert ha] using hadd

omit [NormedSpace ℝ E] in
private lemma leftLim_finset_sum {ι : Type*} (F : Finset ι) {f : ι → ℝ≥0 → E}
    (hf : ∀ i ∈ F, IsCadlag (f i)) (s : ℝ≥0) :
    Function.leftLim (fun t : ℝ≥0 => ∑ i ∈ F, f i t) s =
      ∑ i ∈ F, Function.leftLim (f i) s := by
  classical
  revert hf
  refine Finset.induction_on F ?_ ?_
  · intro _
    have hzero : Function.leftLim (fun _ : ℝ≥0 => (0 : E)) s = 0 := by
      rcases eq_or_neBot (𝓝[<] s) with hbot | hne
      · exact leftLim_eq_of_eq_bot _ hbot
      · exact leftLim_eq_of_tendsto (h := hne) tendsto_const_nhds
    simpa using hzero
  · intro a F ha ih hf
    have h1 : IsCadlag (f a) := hf a (Finset.mem_insert_self a F)
    have h2 : IsCadlag (fun t : ℝ≥0 => ∑ i ∈ F, f i t) :=
      isCadlag_finset_sum F (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hstep := leftLim_add_of_isCadlag h1 h2 s
    have hfun : (fun t : ℝ≥0 => ∑ i ∈ insert a F, f i t) =
        fun t : ℝ≥0 => f a t + ∑ i ∈ F, f i t := by
      funext t
      rw [Finset.sum_insert ha]
    rw [hfun, hstep, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

omit [NormedSpace ℝ E] in
private lemma pathJump_finset_sum {ι : Type*} (F : Finset ι) {f : ι → ℝ≥0 → E}
    (hf : ∀ i ∈ F, IsCadlag (f i)) (s : ℝ≥0) :
    pathJump (fun t : ℝ≥0 => ∑ i ∈ F, f i t) s =
      ∑ i ∈ F, pathJump (f i) s := by
  rw [pathJump, leftLim_finset_sum F hf s]
  simp only [pathJump]
  rw [← Finset.sum_sub_distrib]

private lemma isCadlag_levelSum {j : ℝ≥0 → E} {δ : ℕ → ℝ≥0 → ℝ≥0}
    (hfin : ∀ t : ℝ≥0, ∀ ε : ℝ, 0 < ε → {s : ℝ≥0 | 0 < s ∧ s ≤ t ∧ ε < ‖j s‖}.Finite)
    (hδpos : ∀ k s, 0 < δ k s) (k : ℕ) :
    IsCadlag (levelSum j δ k) := by
  classical
  constructor
  · intro t0
    let T : ℝ≥0 := t0 + 1
    have ht0T : t0 < T := lt_add_of_pos_right t0 (by norm_num)
    let F : Finset {s : ℝ≥0 // s ∈ siteLevel j k} := (siteLevel_finite_le hfin k T).toFinset
    let g : ℝ≥0 → E := fun u =>
      ∑ s ∈ F, tentRamp (s : ℝ≥0) (δ k (s : ℝ≥0)) (j (s : ℝ≥0)) u
    have hgcad : IsCadlag g :=
      isCadlag_finset_sum F (fun s _ =>
        isCadlag_tentRamp (hδpos k (s : ℝ≥0)) (j (s : ℝ≥0)))
    have hEq : ∀ u < T, levelSum j δ k u = g u := by
      intro u hu
      rw [levelSum]
      refine tsum_eq_sum ?_
      intro s hs
      have hnotle : ¬ (s : ℝ≥0) ≤ T := by
        intro hle
        exact hs (by simpa [F, Set.Finite.mem_toFinset] using hle)
      exact tentRamp_eq_zero_of_lt (lt_trans hu (lt_of_not_ge hnotle))
    have hcont_g : ContinuousWithinAt g (Set.Ioi t0) t0 := hgcad.isRightContinuous t0
    have hev : levelSum j δ k =ᶠ[𝓝[>] t0] g := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht0T)] with u hu
      exact hEq u hu
    have hval : levelSum j δ k t0 = g t0 := hEq t0 ht0T
    exact hcont_g.congr_of_eventuallyEq hev hval
  · intro t0
    let T : ℝ≥0 := t0 + 1
    have ht0T : t0 < T := lt_add_of_pos_right t0 (by norm_num)
    let F : Finset {s : ℝ≥0 // s ∈ siteLevel j k} := (siteLevel_finite_le hfin k T).toFinset
    let g : ℝ≥0 → E := fun u =>
      ∑ s ∈ F, tentRamp (s : ℝ≥0) (δ k (s : ℝ≥0)) (j (s : ℝ≥0)) u
    have hgcad : IsCadlag g :=
      isCadlag_finset_sum F (fun s _ =>
        isCadlag_tentRamp (hδpos k (s : ℝ≥0)) (j (s : ℝ≥0)))
    have hEq : ∀ u < T, levelSum j δ k u = g u := by
      intro u hu
      rw [levelSum]
      refine tsum_eq_sum ?_
      intro s hs
      have hnotle : ¬ (s : ℝ≥0) ≤ T := by
        intro hle
        exact hs (by simpa [F, Set.Finite.mem_toFinset] using hle)
      exact tentRamp_eq_zero_of_lt (lt_trans hu (lt_of_not_ge hnotle))
    obtain ⟨l, hl⟩ := hgcad.tendsto_nhdsLT t0
    refine ⟨l, ?_⟩
    refine hl.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht0T)] with u hu
    exact (hEq u hu).symm

open Classical in
private lemma pathJump_levelSum {j : ℝ≥0 → E} {δ : ℕ → ℝ≥0 → ℝ≥0}
    (hfin : ∀ t : ℝ≥0, ∀ ε : ℝ, 0 < ε → {s : ℝ≥0 | 0 < s ∧ s ≤ t ∧ ε < ‖j s‖}.Finite)
    (hδpos : ∀ k s, 0 < δ k s) (k : ℕ) {s : ℝ≥0} (hs : 0 < s) :
    pathJump (levelSum j δ k) s = if s ∈ siteLevel j k then j s else 0 := by
  classical
  let T : ℝ≥0 := s + 1
  have hsT : s < T := lt_add_of_pos_right s (by norm_num)
  let F : Finset {r : ℝ≥0 // r ∈ siteLevel j k} := (siteLevel_finite_le hfin k T).toFinset
  let g : ℝ≥0 → E := fun u =>
    ∑ r ∈ F, tentRamp (r : ℝ≥0) (δ k (r : ℝ≥0)) (j (r : ℝ≥0)) u
  have hLcad : IsCadlag (levelSum j δ k) := isCadlag_levelSum hfin hδpos k
  have hgcad : IsCadlag g :=
    isCadlag_finset_sum F (fun r _ =>
      isCadlag_tentRamp (hδpos k (r : ℝ≥0)) (j (r : ℝ≥0)))
  have hEq : ∀ u < T, levelSum j δ k u = g u := by
    intro u hu
    rw [levelSum]
    refine tsum_eq_sum ?_
    intro r hr
    have hnotle : ¬ (r : ℝ≥0) ≤ T := by
      intro hle
      exact hr (by simpa [F, Set.Finite.mem_toFinset] using hle)
    exact tentRamp_eq_zero_of_lt (lt_trans hu (lt_of_not_ge hnotle))
  have hleft : Function.leftLim (levelSum j δ k) s = Function.leftLim g s := by
    rcases eq_or_neBot (𝓝[<] s) with hbot | hne
    · rw [leftLim_eq_of_eq_bot _ hbot, leftLim_eq_of_eq_bot _ hbot]
      exact hEq s hsT
    · refine tendsto_nhds_unique (hLcad.tendsto_nhdsLT_leftLim s) ?_
      refine (hgcad.tendsto_nhdsLT_leftLim s).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsT)] with u _ huT
      exact (hEq u huT).symm
  have hval : levelSum j δ k s = g s := hEq s hsT
  change pathJump (levelSum j δ k) s = _
  rw [pathJump, hval, hleft, ← pathJump]
  rw [pathJump_finset_sum F (fun r _ => isCadlag_tentRamp (hδpos k (r : ℝ≥0)) (j (r : ℝ≥0))) s]
  by_cases hmem : s ∈ siteLevel j k
  · have hmemF : (⟨s, hmem⟩ : {r : ℝ≥0 // r ∈ siteLevel j k}) ∈ F := by
      simpa [F, Set.Finite.mem_toFinset] using hsT.le
    rw [ite_eq_left hmem]
    have hsum_eq : ∑ r ∈ F, pathJump (tentRamp (r : ℝ≥0) (δ k (r : ℝ≥0)) (j (r : ℝ≥0))) s =
        pathJump (tentRamp s (δ k s) (j s)) s := by
      refine Finset.sum_eq_single (⟨s, hmem⟩ : {r : ℝ≥0 // r ∈ siteLevel j k}) ?_ ?_
      · intro r hr hne
        have hne' : (r : ℝ≥0) ≠ s := fun h => hne (Subtype.ext h)
        have hcont : ContinuousAt (tentRamp (r : ℝ≥0) (δ k (r : ℝ≥0)) (j (r : ℝ≥0))) s := by
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact tentRamp_continuousAt_of_gt (hδpos k (r : ℝ≥0)) hlt
          · exact tentRamp_continuousAt_of_lt hgt
        exact pathJump_eq_zero_of_continuousAt hcont
      · intro hnot
        exact absurd hmemF hnot
    rw [hsum_eq, pathJump_tentRamp (hδpos k s) (j s) hs]
  · rw [ite_eq_right hmem]
    refine Finset.sum_eq_zero ?_
    intro r hr
    have hne' : (r : ℝ≥0) ≠ s := by
      intro h
      exact hmem (h ▸ r.2)
    have hcont : ContinuousAt (tentRamp (r : ℝ≥0) (δ k (r : ℝ≥0)) (j (r : ℝ≥0))) s := by
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact tentRamp_continuousAt_of_gt (hδpos k (r : ℝ≥0)) hlt
      · exact tentRamp_continuousAt_of_lt hgt
    exact pathJump_eq_zero_of_continuousAt hcont

omit [NormedSpace ℝ E] in
private lemma exists_mem_siteLevel_of_pos_norm {j : ℝ≥0 → E} {s : ℝ≥0}
    (hj0 : j 0 = 0) (hpos : 0 < ‖j s‖) (hle : ‖j s‖ ≤ 1) :
    ∃ k : ℕ, s ∈ siteLevel j k := by
  classical
  have htend : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hev : ∀ᶠ m in atTop, (1 / 2 : ℝ) ^ m < ‖j s‖ :=
    htend.eventually (Iio_mem_nhds hpos)
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < ‖j s‖ := by
    obtain ⟨m, hm⟩ := eventually_atTop.1 hev
    exact ⟨m, hm m le_rfl⟩
  let m0 := Nat.find hex
  have hm0 : (1 / 2 : ℝ) ^ m0 < ‖j s‖ := Nat.find_spec hex
  have hm0_pos : 0 < m0 := by
    by_contra h
    have h0 : m0 = 0 := Nat.eq_zero_of_not_pos h
    rw [h0, pow_zero] at hm0
    linarith
  let k := m0 - 1
  have hk1 : k + 1 = m0 := by omega
  have hklt : k < m0 := by omega
  have hle_k : ‖j s‖ ≤ (1 / 2 : ℝ) ^ k := by
    have hnot := Nat.find_min hex hklt
    exact le_of_not_gt hnot
  have hs_pos : 0 < s := by
    by_contra hs0
    have hsz : s = 0 := le_antisymm (le_of_not_gt hs0) bot_le
    rw [hsz, hj0, norm_zero] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  refine ⟨k, hs_pos, ?_, hle_k⟩
  rw [hk1]
  exact hm0

omit [NormedSpace ℝ E] in
private lemma siteLevel_unique {j : ℝ≥0 → E} {s : ℝ≥0} {k l : ℕ}
    (hk : s ∈ siteLevel j k) (hl : s ∈ siteLevel j l) : k = l := by
  by_contra hkl
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · have hle : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hl.2.2, hk.2.1, hle]
  · have hle : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (l + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hk.2.2, hl.2.1, hle]

private lemma levelSum_zero (j : ℝ≥0 → E) (δ : ℕ → ℝ≥0 → ℝ≥0) (k : ℕ) :
    levelSum j δ k 0 = 0 := by
  rw [levelSum]
  simpa using tsum_eq_sum (s := ∅) (f := fun s : {s : ℝ≥0 // s ∈ siteLevel j k} =>
    tentRamp (s : ℝ≥0) (δ k (s : ℝ≥0)) (j (s : ℝ≥0)) 0)
    (fun s _ => tentRamp_eq_zero_of_lt s.2.1)

/-- Let `j` be a function on `[0, ∞)` with `j 0 = 0` and `|j| ≤ 1`, such that for all `t` and
`ε > 0` the set of the `s ≤ t` with `|j s| > ε` is finite. Then `j` is the jump function of a càdlàg
path starting from `0`. -/
lemma exists_isCadlag_pathJump_eq [CompleteSpace E] {j : ℝ≥0 → E}
    (hj0 : j 0 = 0) (hjnorm : ∀ s, ‖j s‖ ≤ 1)
    (hfin : ∀ t : ℝ≥0, ∀ ε : ℝ, 0 < ε → {s : ℝ≥0 | 0 < s ∧ s ≤ t ∧ ε < ‖j s‖}.Finite) :
    ∃ b : ℝ≥0 → E, IsCadlag b ∧ b 0 = 0 ∧ ∀ s, 0 < s → pathJump b s = j s := by
  classical
  let δ : ℕ → ℝ≥0 → ℝ≥0 := fun k s => Classical.choose (exists_level_delta hfin k s)
  have hδspec : ∀ k s, 0 < δ k s ∧ δ k s ≤ 1 ∧ ∀ r ∈ siteLevel j k, s < r → s + δ k s < r :=
    fun k s => Classical.choose_spec (exists_level_delta hfin k s)
  have hδpos : ∀ k s, 0 < δ k s := fun k s => (hδspec k s).1
  have hδsep : ∀ k s r, r ∈ siteLevel j k → s < r → s + δ k s < r :=
    fun k s r hr hsr => (hδspec k s).2.2 r hr hsr
  let b : ℝ≥0 → E := fun t => ∑' k : ℕ, levelSum j δ k t
  let P : ℕ → ℝ≥0 → E := fun N t => ∑ k ∈ Finset.range N, levelSum j δ k t
  have hlevel_cad : ∀ k, IsCadlag (levelSum j δ k) := fun k => isCadlag_levelSum hfin hδpos k
  have hP_cad : ∀ N, IsCadlag (P N) := fun N =>
    isCadlag_finset_sum (Finset.range N) (fun k _ => hlevel_cad k)
  have hnorm_level : ∀ k t, ‖levelSum j δ k t‖ ≤ (1 / 2 : ℝ) ^ k :=
    fun k t => norm_levelSum_le hfin hδpos hδsep k t
  have hgeom : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsummable : ∀ t, Summable fun k : ℕ => levelSum j δ k t := by
    intro t
    exact Summable.of_norm_bounded hgeom (fun k => hnorm_level k t)
  have hsummable_norm : ∀ t, Summable fun k : ℕ => ‖levelSum j δ k t‖ := by
    intro t
    exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hnorm_level k t) hgeom
  let C : ℝ := ∑' m : ℕ, (1 / 2 : ℝ) ^ m
  have hC_nonneg : 0 ≤ C := tsum_nonneg fun _ => by positivity
  have hgeom_sum : Summable fun m : ℕ => (1 / 2 : ℝ) ^ m := hgeom
  have htail : ∀ N t, ‖b t - P N t‖ ≤ C * (1 / 2 : ℝ) ^ N := by
    intro N t
    let f : ℕ → E := fun k => levelSum j δ k t
    have hf : Summable f := hsummable t
    have hsplit := hf.sum_add_tsum_compl (s := Finset.range N)
    have hb_eq : b t = P N t + ∑' x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ}, f x.1 := by
      change (∑' k : ℕ, f k) = (∑ k ∈ Finset.range N, f k) + ∑' x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ}, f x.1
      rw [← hsplit]
    have hdiff : b t - P N t = ∑' x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ}, f x.1 := by
      rw [hb_eq, add_sub_cancel_left]
    rw [hdiff]
    have htail_norm_summable : Summable fun x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ} => ‖f x.1‖ :=
      (hsummable_norm t).subtype _
    have hR_summable : Summable fun x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ} => (1 / 2 : ℝ) ^ x.1 :=
      hgeom.subtype _
    have hnorm_tail : ‖∑' x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ}, f x.1‖ ≤
        ∑' x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ}, ‖f x.1‖ :=
      norm_tsum_le_tsum_norm htail_norm_summable
    have hle1 : ∑' x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ}, ‖f x.1‖ ≤
        ∑' x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ}, (1 / 2 : ℝ) ^ x.1 :=
      Summable.tsum_le_tsum (fun x => hnorm_level x.1 t) htail_norm_summable hR_summable
    let e : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ} ≃ ℕ :=
      { toFun := fun x => x.1 - N,
        invFun := fun m => ⟨m + N, by simp⟩,
        left_inv := by
          intro x
          ext
          have hx : N ≤ x.1 := by
            have := x.2
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at this
            exact this
          dsimp
          omega,
        right_inv := by
          intro m
          dsimp
          omega }
    have hreindex : ∑' x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ}, (1 / 2 : ℝ) ^ x.1 =
        ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + N) := by
      calc ∑' x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ}, (1 / 2 : ℝ) ^ x.1
          = ∑' m : ℕ, (1 / 2 : ℝ) ^ ((e.symm m).1) :=
            (Equiv.tsum_eq e.symm (fun x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ} => (1 / 2 : ℝ) ^ x.1)).symm
        _ = ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + N) := by
            simp [e]
    have hpow_sum : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + N) = C * (1 / 2 : ℝ) ^ N := by
      have hfun : (fun m : ℕ => (1 / 2 : ℝ) ^ (m + N)) =
          fun m => (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ m := by
        funext m
        rw [pow_add]
        ring
      rw [hfun, tsum_mul_left, mul_comm]
    calc ‖∑' x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ}, f x.1‖
        ≤ ∑' x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ}, ‖f x.1‖ := hnorm_tail
      _ ≤ ∑' x : {x : ℕ // x ∈ (Finset.range N : Set ℕ)ᶜ}, (1 / 2 : ℝ) ^ x.1 := hle1
      _ = ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + N) := hreindex
      _ = C * (1 / 2 : ℝ) ^ N := hpow_sum
  have hpow_zero : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htail_zero : Tendsto (fun N : ℕ => C * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using hpow_zero.const_mul C
  have htail_dist : ∀ n : ℕ, dist (C * (1 / 2 : ℝ) ^ n) 0 = C * (1 / 2 : ℝ) ^ n := by
    intro n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nonneg (by positivity))]
  have hP_tendsto : ∀ T : ℝ≥0, Tendsto (fun N => ⨆ u : ℝ≥0, ⨆ (_ : u ≤ T),
      ‖P N u - b u‖ₑ) atTop (𝓝 0) := by
    intro T
    have hlim : Tendsto (fun N => ENNReal.ofReal (C * (1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
      have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
      rw [← h0]
      exact ENNReal.continuous_ofReal.tendsto 0 |>.comp htail_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
    intro N
    refine iSup_le fun u => iSup_le fun _ => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa only [norm_sub_rev] using htail N u)
  have hb_cad : IsCadlag b := by
    constructor
    · intro t0
      change Tendsto b (𝓝[>] t0) (𝓝 (b t0))
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hpos2 : (0 : ℝ) < ε / 2 := by positivity
      have hpos4 : (0 : ℝ) < ε / 4 := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 htail_zero (ε / 4) hpos4)
      have hPN : Tendsto (P N) (𝓝[>] t0) (𝓝 (P N t0)) := (hP_cad N).isRightContinuous t0
      have hPN_ev : ∀ᶠ u in 𝓝[>] t0, dist (P N u) (P N t0) < ε / 2 :=
        (Metric.tendsto_nhds.1 hPN) (ε / 2) hpos2
      filter_upwards [hPN_ev] with u hu
      have hb1 : ‖b u - P N u‖ ≤ C * (1 / 2 : ℝ) ^ N := by
        simpa only [norm_sub_rev] using htail N u
      have hb2 : ‖P N t0 - b t0‖ ≤ C * (1 / 2 : ℝ) ^ N := by
        simpa only [norm_sub_rev] using htail N t0
      have htri : ‖b u - b t0‖ ≤ ‖b u - P N u‖ + ‖P N u - P N t0‖ + ‖P N t0 - b t0‖ := by
        have heq : b u - b t0 = (b u - P N u) + (P N u - P N t0) + (P N t0 - b t0) := by abel
        rw [heq]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hNu : ‖P N u - P N t0‖ = dist (P N u) (P N t0) := (dist_eq_norm _ _).symm
      calc dist (b u) (b t0) = ‖b u - b t0‖ := dist_eq_norm _ _
        _ ≤ ‖b u - P N u‖ + ‖P N u - P N t0‖ + ‖P N t0 - b t0‖ := htri
        _ < (ε / 4) + (ε / 2) + (ε / 4) := by
            have hNt0 := hN N le_rfl
            have hN' : C * (1 / 2 : ℝ) ^ N < ε / 4 := by
              simpa only [htail_dist] using hNt0
            rw [hNu]
            linarith [hb1, hb2, hu, hN']
        _ = ε := by ring
    · intro t0
      rcases eq_or_ne t0 0 with rfl | ht0
      · refine ⟨0, ?_⟩
        rw [show 𝓝[<] (0 : ℝ≥0) = ⊥ from by
          rw [show Set.Iio (0 : ℝ≥0) = ∅ by ext; simp, nhdsWithin_empty]]
        exact tendsto_bot
      · have htpos : 0 < t0 := lt_of_le_of_ne bot_le (Ne.symm ht0)
        let l : ℕ → E := fun N => Classical.choose ((hP_cad N).tendsto_nhdsLT t0)
        have hl_tendsto : ∀ N, Tendsto (P N) (𝓝[<] t0) (𝓝 (l N)) :=
          fun N => Classical.choose_spec ((hP_cad N).tendsto_nhdsLT t0)
        have hne : (𝓝[<] t0).NeBot := nhdsLT_neBot_of_exists_lt (a := t0) ⟨0, htpos⟩
        have hl_cauchy : CauchySeq l := by
          rw [Metric.cauchySeq_iff]
          intro ε hε
          have hpos4 : (0 : ℝ) < ε / 4 := by positivity
          obtain ⟨N0, hN0⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 htail_zero (ε / 4) hpos4)
          refine ⟨N0, fun M hM N hN => ?_⟩
          have hMe : ∀ᶠ u in 𝓝[<] t0, dist (P M u) (l M) < ε / 4 :=
            (Metric.tendsto_nhds.1 (hl_tendsto M)) (ε / 4) hpos4
          have hNe : ∀ᶠ u in 𝓝[<] t0, dist (P N u) (l N) < ε / 4 :=
            (Metric.tendsto_nhds.1 (hl_tendsto N)) (ε / 4) hpos4
          have : (𝓝[<] t0).NeBot := hne
          obtain ⟨u, huM, huN⟩ := (hMe.and hNe).exists
          have hMtail : ‖b u - P M u‖ ≤ C * (1 / 2 : ℝ) ^ M := by
            simpa only [norm_sub_rev] using htail M u
          have hNtail : ‖b u - P N u‖ ≤ C * (1 / 2 : ℝ) ^ N := by
            simpa only [norm_sub_rev] using htail N u
          have hMbound : C * (1 / 2 : ℝ) ^ M < ε / 4 := by
            simpa only [htail_dist] using hN0 M hM
          have hNbound : C * (1 / 2 : ℝ) ^ N < ε / 4 := by
            simpa only [htail_dist] using hN0 N hN
          have htri : dist (l M) (l N) ≤
              dist (l M) (P M u) + dist (P M u) (b u) + dist (b u) (P N u) + dist (P N u) (l N) := by
            calc dist (l M) (l N)
                ≤ dist (l M) (P M u) + dist (P M u) (l N) := dist_triangle _ _ _
              _ ≤ dist (l M) (P M u) + (dist (P M u) (b u) + dist (b u) (l N)) := by
                    gcongr; exact dist_triangle _ _ _
              _ ≤ dist (l M) (P M u) + (dist (P M u) (b u) +
                    (dist (b u) (P N u) + dist (P N u) (l N))) := by
                    gcongr; exact dist_triangle _ _ _
              _ = _ := by ring
          rw [dist_comm (l M) (P M u)] at htri
          have h1 : dist (P M u) (b u) = ‖P M u - b u‖ := dist_eq_norm _ _
          have h2 : dist (b u) (P N u) = ‖b u - P N u‖ := dist_eq_norm _ _
          have h1' : ‖P M u - b u‖ ≤ C * (1 / 2 : ℝ) ^ M := by
            simpa only [norm_sub_rev] using htail M u
          rw [h1, h2] at htri
          have hdistM : dist (P M u) (l M) < ε / 4 := huM
          have hdistN : dist (P N u) (l N) < ε / 4 := huN
          linarith
        obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hl_cauchy
        refine ⟨L, ?_⟩
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hpos3 : (0 : ℝ) < ε / 3 := by positivity
        obtain ⟨N1, hN1⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 htail_zero (ε / 3) hpos3)
        obtain ⟨N2, hN2⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hL (ε / 3) hpos3)
        let N := max N1 N2
        have hNtail : C * (1 / 2 : ℝ) ^ N < ε / 3 := by
          simpa only [htail_dist] using hN1 N (le_max_left _ _)
        have hNL : dist (l N) L < ε / 3 := hN2 N (le_max_right _ _)
        have hNe : ∀ᶠ u in 𝓝[<] t0, dist (P N u) (l N) < ε / 3 :=
          (Metric.tendsto_nhds.1 (hl_tendsto N)) (ε / 3) hpos3
        filter_upwards [hNe] with u hu
        have hb_tail : ‖b u - P N u‖ ≤ C * (1 / 2 : ℝ) ^ N := by
          simpa only [norm_sub_rev] using htail N u
        calc dist (b u) L
            ≤ dist (b u) (P N u) + dist (P N u) (l N) + dist (l N) L := by
              calc dist (b u) L ≤ dist (b u) (P N u) + dist (P N u) L := dist_triangle _ _ _
                _ ≤ dist (b u) (P N u) + (dist (P N u) (l N) + dist (l N) L) := by
                      gcongr; exact dist_triangle _ _ _
                _ = _ := by ring
          _ < ε / 3 + ε / 3 + ε / 3 := by
              simp only [dist_eq_norm] at hu hNL ⊢
              linarith [hb_tail, hu, hNL, hNtail]
          _ = ε := by ring
  have hb_zero : b 0 = 0 := by
    simp only [b]
    simpa using tsum_eq_sum (s := ∅) (f := fun k : ℕ => levelSum j δ k 0)
      (fun k _ => levelSum_zero j δ k)
  have hb_jumps : ∀ s, 0 < s → pathJump b s = j s := by
    intro s hs
    have hPjump : ∀ N, pathJump (P N) s =
        ∑ k ∈ Finset.range N, if s ∈ siteLevel j k then j s else 0 := by
      intro N
      dsimp only [P]
      rw [pathJump_finset_sum (Finset.range N) (fun k _ => hlevel_cad k) s]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact pathJump_levelSum hfin hδpos k hs
    have hlim_jump : Tendsto (fun N => pathJump (P N) s) atTop (𝓝 (pathJump b s)) :=
      tendsto_pathJump_of_tendsto_iSup hP_cad hb_cad (hP_tendsto s)
    by_cases hpos : 0 < ‖j s‖
    · have hle : ‖j s‖ ≤ 1 := hjnorm s
      obtain ⟨k0, hk0⟩ := exists_mem_siteLevel_of_pos_norm hj0 hpos hle
      have hev : ∀ᶠ N in atTop, pathJump (P N) s = j s := by
        filter_upwards [eventually_gt_atTop k0] with N hN
        rw [hPjump N]
        have hk0mem : k0 ∈ Finset.range N := Finset.mem_range.mpr hN
        refine (Finset.sum_eq_single k0 ?_ ?_).trans ?_
        · intro k hkrange hne
          have hnot : s ∉ siteLevel j k := by
            intro hmem
            exact hne (siteLevel_unique hmem hk0)
          rw [ite_eq_right hnot]
        · intro hnot
          exact absurd hk0mem hnot
        · rw [ite_eq_left hk0]
      exact tendsto_nhds_unique hlim_jump (tendsto_const_nhds.congr' (by
        filter_upwards [hev] with N hN
        exact hN.symm))
    · have hzero_norm : ‖j s‖ = 0 := le_antisymm (le_of_not_gt hpos) (norm_nonneg _)
      have hjs : j s = 0 := norm_eq_zero.mp hzero_norm
      rw [hjs]
      have hzero_path : ∀ N, pathJump (P N) s = 0 := by
        intro N
        rw [hPjump N]
        refine Finset.sum_eq_zero ?_
        intro k _
        have hnot : s ∉ siteLevel j k := by
          intro hmem
          have hlt := hmem.2.1
          rw [hjs, norm_zero] at hlt
          exact absurd hlt (not_lt_of_ge (by positivity))
        rw [ite_eq_right hnot]
      have hlim0 : Tendsto (fun N => pathJump (P N) s) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards with N
          exact (hzero_path N).symm)
      rw [tendsto_nhds_unique hlim_jump hlim0]
  exact ⟨b, hb_cad, hb_zero, hb_jumps⟩

end CadlagJumps

end Kallenberg.Internal.LevyProcesses
