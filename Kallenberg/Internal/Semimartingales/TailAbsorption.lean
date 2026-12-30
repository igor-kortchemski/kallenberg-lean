/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.ModerateGrowth
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Auxiliary results: Integrating and absorbing strict tails

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialMaxima`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales.TailAbsorption

/-- Generalized inverse of a nondecreasing continuous function `φ` on `ℝ≥0`: the infimum of `r` with
`t < φ r`. -/
private noncomputable def invφ (φ : ℝ≥0 → ℝ≥0) (t : ℝ) : ℝ≥0 :=
  sInf {r : ℝ≥0 | t < (φ r : ℝ)}

private lemma invφ_map_eq {φ : ℝ≥0 → ℝ≥0} (hφ : Monotone φ) (hcont : Continuous φ)
    (h0 : φ 0 = 0) {t : ℝ} (ht : 0 < t)
    (hne : {r : ℝ≥0 | t < (φ r : ℝ)}.Nonempty) :
    (φ (invφ φ t) : ℝ) = t := by
  have hle : (φ (invφ φ t) : ℝ) ≤ t := by
    by_cases hx0 : invφ φ t = 0
    · rw [hx0, h0]
      exact ht.le
    · have hxpos : 0 < invφ φ t := pos_iff_ne_zero.mpr hx0
      have hlim : Tendsto (fun r : ℝ≥0 => (φ r : ℝ)) (𝓝[<] (invφ φ t))
          (𝓝 (φ (invφ φ t) : ℝ)) :=
        ((NNReal.continuous_coe.comp hcont).tendsto _).mono_left nhdsWithin_le_nhds
      have hne' : (𝓝[<] (invφ φ t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hxpos⟩
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hrn : ¬ t < (φ r : ℝ) := by
        intro hrs
        exact absurd hr (not_lt.mpr (csInf_le (s := {r : ℝ≥0 | t < (φ r : ℝ)}) (OrderBot.bddBelow _) hrs))
      exact not_lt.mp hrn
  have hge : t ≤ (φ (invφ φ t) : ℝ) := by
    have hlim : Tendsto (fun r : ℝ≥0 => (φ r : ℝ)) (𝓝[>] (invφ φ t))
        (𝓝 (φ (invφ φ t) : ℝ)) :=
      ((NNReal.continuous_coe.comp hcont).tendsto _).mono_left nhdsWithin_le_nhds
    have hne' : (𝓝[>] (invφ φ t)).NeBot :=
      nhdsGT_neBot_of_exists_gt ⟨invφ φ t + 1, by simp⟩
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt hne hr
    exact hs.le.trans (hφ hsr.le)
  exact le_antisymm hle hge

private lemma lt_φ_iff_invφ_lt {φ : ℝ≥0 → ℝ≥0} (hφ : Monotone φ) (hcont : Continuous φ)
    (h0 : φ 0 = 0) {t : ℝ} (ht : 0 < t)
    (hne : {r : ℝ≥0 | t < (φ r : ℝ)}.Nonempty) (r : ℝ≥0) :
    t < (φ r : ℝ) ↔ invφ φ t < r := by
  constructor
  · intro hr
    by_contra hle
    have hle' : r ≤ invφ φ t := le_of_not_gt hle
    by_cases heq : r = invφ φ t
    · rw [heq] at hr
      linarith [invφ_map_eq hφ hcont h0 ht hne]
    · have hlt : r < invφ φ t := lt_of_le_of_ne hle' heq
      have hrr : invφ φ t ≤ r :=
        csInf_le (s := {r : ℝ≥0 | t < (φ r : ℝ)}) (OrderBot.bddBelow _) hr
      exact absurd hlt (not_lt_of_ge hrr)
  · intro hxr
    obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt hne hxr
    exact hs.trans_le (hφ hsr.le)

private lemma invφ_pos {φ : ℝ≥0 → ℝ≥0} (hφ : Monotone φ) (hcont : Continuous φ)
    (h0 : φ 0 = 0) {t : ℝ} (ht : 0 < t)
    (hne : {r : ℝ≥0 | t < (φ r : ℝ)}.Nonempty) : 0 < invφ φ t := by
  have h := invφ_map_eq hφ hcont h0 ht hne
  by_contra hle
  have hx0 : invφ φ t = 0 := le_antisymm (not_lt.mp hle) zero_le
  rw [hx0, h0] at h
  simp at h
  linarith

private lemma monotoneExtension_lt_iff_invφ {φ : ℝ≥0 → ℝ≥0} (hφ : Monotone φ)
    (hcont : Continuous φ) (h0 : φ 0 = 0) {t : ℝ} (ht : 0 < t)
    (hne : {r : ℝ≥0 | t < (φ r : ℝ)}.Nonempty) (u : ℝ≥0∞) :
    ENNReal.ofReal t < NNReal.monotoneExtension φ u ↔ (invφ φ t : ℝ≥0∞) < u := by
  rw [NNReal.monotoneExtension]
  simp only [lt_iSup_iff, exists_prop]
  constructor
  · rintro ⟨r, hr, hlt⟩
    have hlt' : t < (φ r : ℝ) := (ENNReal.ofReal_lt_coe_iff ht.le).mp hlt
    have hxr : invφ φ t < r := (lt_φ_iff_invφ_lt hφ hcont h0 ht hne r).mp hlt'
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hxr) hr
  · intro hxu
    obtain ⟨r, hxr, hru⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hxu
    have hxr' : invφ φ t < r := ENNReal.coe_lt_coe.mp hxr
    have htr : t < (φ r : ℝ) := (lt_φ_iff_invφ_lt hφ hcont h0 ht hne r).mpr hxr'
    exact ⟨r, hru.le, (ENNReal.ofReal_lt_coe_iff ht.le).mpr htr⟩

private lemma not_monotoneExtension_lt_of_not_exists {φ : ℝ≥0 → ℝ≥0} {t : ℝ} (ht : 0 ≤ t)
    (hne : ¬ ({r : ℝ≥0 | t < (φ r : ℝ)}).Nonempty) (u : ℝ≥0∞) :
    ¬ ENNReal.ofReal t < NNReal.monotoneExtension φ u := by
  intro h
  rw [NNReal.monotoneExtension] at h
  simp only [lt_iSup_iff, exists_prop] at h
  rcases h with ⟨r, _, hlt⟩
  exact hne ⟨r, (ENNReal.ofReal_lt_coe_iff ht).mp hlt⟩

private lemma monotoneExtension_mul_le {φ : ℝ≥0 → ℝ≥0} (hφ : Monotone φ) {r H : ℝ≥0}
    (hr : 0 < r) (hH : 1 ≤ H) (hbound : ∀ x : ℝ≥0, φ (r * x) ≤ H * φ x) (u : ℝ≥0∞) :
    NNReal.monotoneExtension φ ((r : ℝ≥0∞) * u) ≤
      (H : ℝ≥0∞) * NNReal.monotoneExtension φ u := by
  have hcoe : ∀ r : ℝ≥0, NNReal.monotoneExtension φ r = (φ r : ℝ≥0∞) :=
    (Kallenberg.Internal.Semimartingales.monotoneExtension_coe_and_totalSup.{0, 0} hφ).1
  by_cases hu : u = ∞
  · subst hu
    rw [ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hr.ne')]
    have h1H : (1 : ℝ≥0∞) ≤ (H : ℝ≥0∞) := by
      rw [← ENNReal.coe_one]
      exact ENNReal.coe_le_coe.mpr hH
    calc
      NNReal.monotoneExtension φ ∞ = (1 : ℝ≥0∞) * NNReal.monotoneExtension φ ∞ :=
        (one_mul _).symm
      _ ≤ (H : ℝ≥0∞) * NNReal.monotoneExtension φ ∞ := by gcongr
  · lift u to ℝ≥0 using hu
    rw [← ENNReal.coe_mul, hcoe (r * u), hcoe u, ← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.mpr (hbound u)

private lemma lintegral_min_eq_integral_layers {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → ℝ≥0∞) (hf : AEMeasurable f P) (n : ℕ) :
    ∫⁻ ω, min (n : ℝ≥0∞) (f ω) ∂P =
      ∫⁻ t in Set.Ioo (0 : ℝ) n, P {ω | ENNReal.ofReal t < f ω} := by
  rcases n with _ | n
  · simp
  have hn : (n + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero n
  let g : Ω → ℝ := fun ω => (min ((n + 1 : ℕ) : ℝ≥0∞) (f ω)).toReal
  have hg_meas : AEMeasurable g P := (aemeasurable_const.min hf).ennreal_toReal
  have hg_nn : 0 ≤ᵐ[P] g := Eventually.of_forall fun ω => ENNReal.toReal_nonneg
  have hmin_ne_top : ∀ ω, min ((n + 1 : ℕ) : ℝ≥0∞) (f ω) ≠ ∞ := fun ω =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top (n + 1)) (min_le_left _ _)
  have hofReal_g : ∀ ω, ENNReal.ofReal (g ω) = min ((n + 1 : ℕ) : ℝ≥0∞) (f ω) := fun ω =>
    ENNReal.ofReal_toReal (hmin_ne_top ω)
  have hpt : ∀ t : ℝ, 0 < t → P {ω | t < g ω} =
      if t < ((n + 1 : ℕ) : ℝ) then
        P {ω | ENNReal.ofReal t < f ω}
      else 0 := by
    intro t ht
    have hset : {ω | t < g ω} =
        if t < ((n + 1 : ℕ) : ℝ) then {ω | ENNReal.ofReal t < f ω} else ∅ := by
      ext ω
      have h1 : t < g ω ↔ ENNReal.ofReal t < min ((n + 1 : ℕ) : ℝ≥0∞) (f ω) :=
        (ENNReal.ofReal_lt_iff_lt_toReal ht.le (hmin_ne_top ω)).symm
      by_cases htn : t < ((n + 1 : ℕ) : ℝ)
      · simp only [ite_eq_left htn, Set.mem_ofPred_eq]
        rw [h1, lt_min_iff]
        constructor
        · rintro ⟨_, h2⟩
          exact h2
        · intro h2
          exact ⟨(ENNReal.ofReal_lt_natCast hn).mpr htn, h2⟩
      · simp only [ite_eq_right htn, Set.mem_empty_iff_false, Set.mem_ofPred_eq]
        rw [h1, lt_min_iff]
        constructor
        · rintro ⟨h1, _⟩
          exact absurd ((ENNReal.ofReal_lt_natCast hn).mp h1) htn
        · intro h
          exact absurd h (by simp)
    rw [hset]
    split_ifs with htn
    · rfl
    · simp
  calc
    ∫⁻ ω, min ((n + 1 : ℕ) : ℝ≥0∞) (f ω) ∂P
        = ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := by simp [hofReal_g]
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < g ω} :=
          lintegral_eq_lintegral_meas_lt P hg_nn hg_meas
    _ = ∫⁻ t in Set.Ioi (0 : ℝ),
          (if t < ((n + 1 : ℕ) : ℝ) then P {ω | ENNReal.ofReal t < f ω} else 0) := by
          refine setLIntegral_congr_fun measurableSet_Ioi ?_
          intro t ht
          exact hpt t ht
    _ = ∫⁻ t in Set.Ioo (0 : ℝ) ((n + 1 : ℕ) : ℝ), P {ω | ENNReal.ofReal t < f ω} := by
          rw [← lintegral_indicator measurableSet_Ioi,
            ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr ?_
          intro t
          by_cases ht : 0 < t
          · by_cases htn : t < ((n + 1 : ℕ) : ℝ)
            · rw [Set.indicator_of_mem (by exact ht),
                Set.indicator_of_mem (by exact ⟨ht, htn⟩), ite_eq_left htn]
            · rw [Set.indicator_of_mem (by exact ht),
                Set.indicator_of_notMem (by exact fun h => htn h.2), ite_eq_right htn]
          · rw [Set.indicator_of_notMem (by exact ht),
              Set.indicator_of_notMem (by exact fun h => ht h.1)]

private lemma coe_lt_coe_mul_iff {k x : ℝ≥0} (hk : 0 < k) {u : ℝ≥0∞} :
    (x : ℝ≥0∞) < (k : ℝ≥0∞) * u ↔ ((x / k : ℝ≥0) : ℝ≥0∞) < u := by
  rw [ENNReal.coe_div hk.ne',
    ENNReal.div_lt_iff (Or.inl (ENNReal.coe_ne_zero.mpr hk.ne')) (Or.inl ENNReal.coe_ne_top),
    mul_comm]

private lemma monotoneExtension_mul_lt_iff_invφ_div {φ : ℝ≥0 → ℝ≥0} (hφ : Monotone φ)
    (hcont : Continuous φ) (h0 : φ 0 = 0) {t : ℝ} (ht : 0 < t)
    (hne : {r : ℝ≥0 | t < (φ r : ℝ)}.Nonempty) {k : ℝ≥0} (hk : 0 < k) (u : ℝ≥0∞) :
    ENNReal.ofReal t < NNReal.monotoneExtension φ ((k : ℝ≥0∞) * u) ↔
      ((invφ φ t / k : ℝ≥0) : ℝ≥0∞) < u := by
  rw [monotoneExtension_lt_iff_invφ hφ hcont h0 ht hne ((k : ℝ≥0∞) * u)]
  exact coe_lt_coe_mul_iff hk

private lemma measurable_measure_lt {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun t : ℝ => P {ω | ENNReal.ofReal t < f ω}) := by
  have hset : MeasurableSet {p : ℝ × Ω | ENNReal.ofReal p.1 < f p.2} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hf.comp measurable_snd)
  exact measurable_measure_prodMk_left hset

private lemma measurable_measure_lt_of_aemeasurable {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) :
    Measurable (fun t : ℝ => P {ω | ENNReal.ofReal t < f ω}) := by
  have heq : (fun t : ℝ => P {ω | ENNReal.ofReal t < f ω}) =
      (fun t : ℝ => P {ω | ENNReal.ofReal t < hf.mk f ω}) := by
    funext t
    exact measure_congr (by
      filter_upwards [hf.ae_eq_mk] with ω hω
      simp [hω])
  rw [heq]
  exact measurable_measure_lt hf.measurable_mk

/-- Absorption of the tail of a random variable `U` into those of `U` at one third and of another
random variable `V`, for moderate growth test functions: the assumption gives a uniform domination
of the strict tail of `U` at `3x` by those of `U` at `x` and `V` at `bx / 2`; integrating layer by
layer absorbs the tail of `U`. -/
theorem absorb (c : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ φ : ℝ≥0 → ℝ≥0, NNReal.HasModerateGrowth φ c →
      -- `_m` is the ambient σ-field; it is used implicitly through the instance in `P`.
      ∀ {Ω : Type u} {_m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        (U V : Ω → ℝ≥0∞), AEMeasurable U P → AEMeasurable V P →
        (∀ b x : ℝ≥0, 0 < b → b ≤ 1 → 0 < x →
          P {ω | (3 * x : ℝ≥0) < U ω} ≤
            4 * (b : ℝ≥0∞) * P {ω | x < U ω} +
              6 * P {ω | (b * x / 2 : ℝ≥0) < V ω}) →
        (∫⁻ ω, NNReal.monotoneExtension φ (U ω) ∂P) ≤
          K * ∫⁻ ω, NNReal.monotoneExtension φ (V ω) ∂P := by
  obtain ⟨h, _, hhbound⟩ := exists_forall_hasModerateGrowth_map_mul_le c
  let H : ℝ≥0 → ℝ≥0 := fun r => max 1 (h r)
  have hH1 : ∀ r, 1 ≤ H r := fun r => le_max_left 1 (h r)
  have hHpos : ∀ r, 0 < H r := fun r => lt_of_lt_of_le zero_lt_one (hH1 r)
  have hHbound : ∀ φ : ℝ≥0 → ℝ≥0, NNReal.HasModerateGrowth φ c →
      ∀ r x : ℝ≥0, φ (r * x) ≤ H r * φ x := by
    intro φ hφ r x
    exact le_trans (hhbound φ hφ r x) (mul_le_mul_left (le_max_right 1 (h r)) (φ x))
  let b : ℝ≥0 := 1 / (8 * H 3)
  have hbpos : 0 < b := by
    unfold b
    positivity
  have hble : b ≤ 1 := by
    unfold b
    refine NNReal.div_le_of_le_mul ?_
    rw [one_mul]
    calc (1 : ℝ≥0) ≤ H 3 := hH1 3
      _ = 1 * H 3 := (one_mul _).symm
      _ ≤ 8 * H 3 := mul_le_mul_left (by norm_num : (1 : ℝ≥0) ≤ 8) (H 3)
  refine ⟨12 * H (6 / b), ?_⟩
  intro φ hφ Ω _m P _ U V hU hV hdom
  have hφmono : Monotone φ := hφ.monotone
  have hφcont : Continuous φ := hφ.continuous
  have hφ0 : φ 0 = 0 := hφ.zero
  have hφbar_meas : Measurable (NNReal.monotoneExtension φ) := by
    apply Monotone.measurable
    intro x y hxy
    unfold NNReal.monotoneExtension
    exact iSup_le fun r => iSup_le fun hr => le_iSup₂_of_le r (le_trans hr hxy) le_rfl
  have hφbarU : AEMeasurable (fun ω => NNReal.monotoneExtension φ (U ω)) P :=
    hφbar_meas.comp_aemeasurable hU
  have hφbarV : AEMeasurable (fun ω => NNReal.monotoneExtension φ (V ω)) P :=
    hφbar_meas.comp_aemeasurable hV
  have hφbar3U : AEMeasurable
      (fun ω => NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)) P :=
    hφbar_meas.comp_aemeasurable (hU.const_mul ((3 : ℝ≥0) : ℝ≥0∞))
  have hφbar6bV : AEMeasurable
      (fun ω => NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)) P :=
    hφbar_meas.comp_aemeasurable (hV.const_mul ((6 / b : ℝ≥0) : ℝ≥0∞))
  have hmeas1 : Measurable (fun t : ℝ =>
      P {ω | ENNReal.ofReal t <
        NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)}) :=
    measurable_measure_lt_of_aemeasurable hφbar3U
  have hmeas2 : Measurable (fun t : ℝ =>
      P {ω | ENNReal.ofReal t <
        NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)}) :=
    measurable_measure_lt_of_aemeasurable hφbar6bV
  have htrunc : ∀ n : ℕ,
      (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P) ≤
        ((12 * H (6 / b) : ℝ≥0) : ℝ≥0∞) *
          ∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P := by
    intro n
    have htail : ∀ t : ℝ, 0 < t →
        P {ω | ENNReal.ofReal t < NNReal.monotoneExtension φ (U ω)} ≤
          4 * (b : ℝ≥0∞) *
              P {ω | ENNReal.ofReal t <
                NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)} +
            6 * P {ω | ENNReal.ofReal t <
                NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)} := by
      intro t ht
      by_cases hne : {r : ℝ≥0 | t < (φ r : ℝ)}.Nonempty
      · set x := invφ φ t with hx
        have hxpos : 0 < x := invφ_pos hφmono hφcont hφ0 ht hne
        have hx3pos : 0 < x / 3 := div_pos hxpos (by norm_num)
        have hdom' := hdom b (x / 3) hbpos hble hx3pos
        have h3x : (3 : ℝ≥0) * (x / 3) = x := by field_simp
        have hbx : b * (x / 3) / 2 = b * x / 6 := by ring
        rw [h3x, hbx] at hdom'
        have hset1 : {ω | ENNReal.ofReal t < NNReal.monotoneExtension φ (U ω)} =
            {ω | (x : ℝ≥0∞) < U ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          have h := monotoneExtension_lt_iff_invφ hφmono hφcont hφ0 ht hne (U ω)
          simpa [hx] using h
        have hset2 : {ω | ENNReal.ofReal t <
              NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)} =
            {ω | ((x / 3 : ℝ≥0) : ℝ≥0∞) < U ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          have h := monotoneExtension_mul_lt_iff_invφ_div hφmono hφcont hφ0 ht hne
            (k := 3) (by norm_num) (U ω)
          simpa [hx] using h
        have hset3 : {ω | ENNReal.ofReal t <
              NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)} =
            {ω | ((b * x / 6 : ℝ≥0) : ℝ≥0∞) < V ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          have h := monotoneExtension_mul_lt_iff_invφ_div hφmono hφcont hφ0 ht hne
            (k := 6 / b) (div_pos (by norm_num) hbpos) (V ω)
          have hdiv : x / (6 / b) = b * x / 6 := by
            field_simp [hbpos.ne']
          rw [← hx] at h
          rw [h, hdiv]
        rw [hset1, hset2, hset3]
        exact hdom'
      · have hU0 : P {ω | ENNReal.ofReal t < NNReal.monotoneExtension φ (U ω)} = 0 := by
          have hempty : {ω | ENNReal.ofReal t < NNReal.monotoneExtension φ (U ω)} = ∅ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
            exact ⟨fun h => not_monotoneExtension_lt_of_not_exists ht.le hne (U ω) h,
              False.elim⟩
          rw [hempty, measure_empty]
        rw [hU0]
        exact zero_le
    have hA_layers :
        (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P) =
          ∫⁻ t in Set.Ioo (0 : ℝ) n,
            P {ω | ENNReal.ofReal t < NNReal.monotoneExtension φ (U ω)} :=
      lintegral_min_eq_integral_layers P _ hφbarU n
    have hB1_layers :
        (∫⁻ ω, min (n : ℝ≥0∞)
            (NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)) ∂P) =
          ∫⁻ t in Set.Ioo (0 : ℝ) n,
            P {ω | ENNReal.ofReal t <
              NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)} :=
      lintegral_min_eq_integral_layers P _ hφbar3U n
    have hB2_layers :
        (∫⁻ ω, min (n : ℝ≥0∞)
            (NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)) ∂P) =
          ∫⁻ t in Set.Ioo (0 : ℝ) n,
            P {ω | ENNReal.ofReal t <
              NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)} :=
      lintegral_min_eq_integral_layers P _ hφbar6bV n
    have hint :
        (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P) ≤
          4 * (b : ℝ≥0∞) *
              (∫⁻ ω, min (n : ℝ≥0∞)
                (NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)) ∂P) +
            6 * (∫⁻ ω, min (n : ℝ≥0∞)
                (NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)) ∂P) := by
      rw [hA_layers]
      calc ∫⁻ t in Set.Ioo (0 : ℝ) n,
            P {ω | ENNReal.ofReal t < NNReal.monotoneExtension φ (U ω)}
          ≤ ∫⁻ t in Set.Ioo (0 : ℝ) n,
              (4 * (b : ℝ≥0∞) *
                  P {ω | ENNReal.ofReal t <
                    NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)} +
                6 * P {ω | ENNReal.ofReal t <
                    NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)}) := by
                refine setLIntegral_mono' measurableSet_Ioo ?_
                intro t ht
                exact htail t ht.1
        _ = 4 * (b : ℝ≥0∞) *
              (∫⁻ t in Set.Ioo (0 : ℝ) n,
                P {ω | ENNReal.ofReal t <
                  NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)}) +
            6 * (∫⁻ t in Set.Ioo (0 : ℝ) n,
                P {ω | ENNReal.ofReal t <
                  NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)}) := by
                have hsplit := lintegral_add_left'
                  (μ := volume.restrict (Set.Ioo (0 : ℝ) n))
                  (f := fun t : ℝ =>
                    4 * (b : ℝ≥0∞) *
                      P {ω | ENNReal.ofReal t <
                        NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)})
                  (g := fun t : ℝ =>
                    6 * P {ω | ENNReal.ofReal t <
                      NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)})
                  (hmeas1.aemeasurable.const_mul (4 * (b : ℝ≥0∞)))
                rw [hsplit,
                  lintegral_const_mul'' (μ := volume.restrict (Set.Ioo (0 : ℝ) n))
                    (4 * (b : ℝ≥0∞)) hmeas1.aemeasurable,
                  lintegral_const_mul'' (μ := volume.restrict (Set.Ioo (0 : ℝ) n))
                    6 hmeas2.aemeasurable]
        _ = 4 * (b : ℝ≥0∞) *
              (∫⁻ ω, min (n : ℝ≥0∞)
                (NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)) ∂P) +
            6 * (∫⁻ ω, min (n : ℝ≥0∞)
                (NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)) ∂P) := by
                rw [hB1_layers, hB2_layers]
    have hscale1 :
        (∫⁻ ω, min (n : ℝ≥0∞)
            (NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)) ∂P) ≤
          ((H 3 : ℝ≥0) : ℝ≥0∞) *
            (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P) := by
      calc (∫⁻ ω, min (n : ℝ≥0∞)
              (NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)) ∂P)
          ≤ ∫⁻ ω, ((H 3 : ℝ≥0) : ℝ≥0∞) *
              min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P := by
              refine lintegral_mono fun ω => ?_
              have h1 : NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω) ≤
                  ((H 3 : ℝ≥0) : ℝ≥0∞) * NNReal.monotoneExtension φ (U ω) :=
                monotoneExtension_mul_le hφmono (r := 3) (H := H 3) (by norm_num)
                  (hH1 3) (hHbound φ hφ 3) (U ω)
              have h2 : (n : ℝ≥0∞) ≤ ((H 3 : ℝ≥0) : ℝ≥0∞) * (n : ℝ≥0∞) := by
                calc (n : ℝ≥0∞) = 1 * (n : ℝ≥0∞) := (one_mul _).symm
                  _ ≤ ((H 3 : ℝ≥0) : ℝ≥0∞) * (n : ℝ≥0∞) :=
                      mul_le_mul_left (by exact_mod_cast hH1 3) _
              calc min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω))
                  ≤ min (((H 3 : ℝ≥0) : ℝ≥0∞) * (n : ℝ≥0∞))
                      (((H 3 : ℝ≥0) : ℝ≥0∞) * NNReal.monotoneExtension φ (U ω)) :=
                    min_le_min h2 h1
                _ = ((H 3 : ℝ≥0) : ℝ≥0∞) *
                      min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) := by
                    rw [mul_min]
        _ = ((H 3 : ℝ≥0) : ℝ≥0∞) *
              (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P) := by
              rw [lintegral_const_mul'' _ (aemeasurable_const.min hφbarU)]
    have hscale2 :
        (∫⁻ ω, min (n : ℝ≥0∞)
            (NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)) ∂P) ≤
          ((H (6 / b) : ℝ≥0) : ℝ≥0∞) *
            (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P) := by
      calc (∫⁻ ω, min (n : ℝ≥0∞)
              (NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)) ∂P)
          ≤ ∫⁻ ω, ((H (6 / b) : ℝ≥0) : ℝ≥0∞) *
              min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P := by
              refine lintegral_mono fun ω => ?_
              have h1 : NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω) ≤
                  ((H (6 / b) : ℝ≥0) : ℝ≥0∞) * NNReal.monotoneExtension φ (V ω) :=
                monotoneExtension_mul_le hφmono (r := 6 / b) (H := H (6 / b))
                  (div_pos (by norm_num) hbpos) (hH1 (6 / b)) (hHbound φ hφ (6 / b)) (V ω)
              have h2 : (n : ℝ≥0∞) ≤ ((H (6 / b) : ℝ≥0) : ℝ≥0∞) * (n : ℝ≥0∞) := by
                calc (n : ℝ≥0∞) = 1 * (n : ℝ≥0∞) := (one_mul _).symm
                  _ ≤ ((H (6 / b) : ℝ≥0) : ℝ≥0∞) * (n : ℝ≥0∞) :=
                      mul_le_mul_left (by exact_mod_cast hH1 (6 / b)) _
              calc min (n : ℝ≥0∞)
                      (NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω))
                  ≤ min (((H (6 / b) : ℝ≥0) : ℝ≥0∞) * (n : ℝ≥0∞))
                      (((H (6 / b) : ℝ≥0) : ℝ≥0∞) * NNReal.monotoneExtension φ (V ω)) :=
                    min_le_min h2 h1
                _ = ((H (6 / b) : ℝ≥0) : ℝ≥0∞) *
                      min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) := by
                    rw [mul_min]
        _ = ((H (6 / b) : ℝ≥0) : ℝ≥0∞) *
              (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P) := by
              rw [lintegral_const_mul'' _ (aemeasurable_const.min hφbarV)]
    have hcomb :
        (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P) ≤
          (1 / 2 : ℝ≥0∞) *
              (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P) +
            6 * ((H (6 / b) : ℝ≥0) : ℝ≥0∞) *
              (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P) := by
      have hcoef : 4 * (b : ℝ≥0∞) * ((H 3 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
        have hbval : (4 : ℝ≥0) * b * H 3 = 1 / 2 := by
          unfold b
          field_simp [(hHpos 3).ne']
          ring
        calc 4 * (b : ℝ≥0∞) * ((H 3 : ℝ≥0) : ℝ≥0∞)
            = ((4 * b * H 3 : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
          _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by rw [hbval]
          _ = (1 / 2 : ℝ≥0∞) := by
              rw [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
                ENNReal.coe_ofNat]
      calc (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P)
          ≤ 4 * (b : ℝ≥0∞) *
                (∫⁻ ω, min (n : ℝ≥0∞)
                  (NNReal.monotoneExtension φ (((3 : ℝ≥0) : ℝ≥0∞) * U ω)) ∂P) +
              6 * (∫⁻ ω, min (n : ℝ≥0∞)
                  (NNReal.monotoneExtension φ (((6 / b : ℝ≥0) : ℝ≥0∞) * V ω)) ∂P) := hint
        _ ≤ 4 * (b : ℝ≥0∞) *
                (((H 3 : ℝ≥0) : ℝ≥0∞) *
                  (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P)) +
              6 * (((H (6 / b) : ℝ≥0) : ℝ≥0∞) *
                  (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P)) := by
              gcongr
        _ = (4 * (b : ℝ≥0∞) * ((H 3 : ℝ≥0) : ℝ≥0∞)) *
                (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P) +
              6 * ((H (6 / b) : ℝ≥0) : ℝ≥0∞) *
                (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P) := by
              simp only [mul_assoc]
        _ = (1 / 2 : ℝ≥0∞) *
                (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P) +
              6 * ((H (6 / b) : ℝ≥0) : ℝ≥0∞) *
                (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P) := by
              rw [hcoef]
    have hAn_top :
        (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P) ≠ ∞ := by
      have hle : (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P) ≤
          (n : ℝ≥0∞) := by
        calc (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P)
            ≤ ∫⁻ ω, (n : ℝ≥0∞) ∂P := lintegral_mono fun ω => min_le_left _ _
          _ = (n : ℝ≥0∞) * P Set.univ := lintegral_const _
          _ = (n : ℝ≥0∞) := by simp
      exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hle
    have hBn_top :
        (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P) ≠ ∞ := by
      have hle : (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P) ≤
          (n : ℝ≥0∞) := by
        calc (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P)
            ≤ ∫⁻ ω, (n : ℝ≥0∞) ∂P := lintegral_mono fun ω => min_le_left _ _
          _ = (n : ℝ≥0∞) * P Set.univ := lintegral_const _
          _ = (n : ℝ≥0∞) := by simp
      exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hle
    have h1top : (1 / 2 : ℝ≥0∞) *
        (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P) ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) hAn_top
    have h6top : 6 * ((H (6 / b) : ℝ≥0) : ℝ≥0∞) *
        (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P) ≠ ∞ :=
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top) hBn_top
    have hRHS_top : (1 / 2 : ℝ≥0∞) *
          (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P) +
        6 * ((H (6 / b) : ℝ≥0) : ℝ≥0∞) *
          (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨h1top, h6top⟩
    have htoReal_le :
        (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P).toReal ≤
          (1 / 2 : ℝ) *
              (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P).toReal +
            6 * (H (6 / b) : ℝ) *
              (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P).toReal := by
      have h := ENNReal.toReal_mono hRHS_top hcomb
      rw [ENNReal.toReal_add h1top h6top] at h
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at h
      simpa [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
        ENNReal.coe_toReal] using h
    have htoReal_final :
        (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) ∂P).toReal ≤
          (12 * (H (6 / b) : ℝ)) *
            (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P).toReal := by
      linarith
    have hK_top : (((12 * H (6 / b) : ℝ≥0) : ℝ≥0∞) *
        (∫⁻ ω, min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P)) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hBn_top
    apply (ENNReal.toReal_le_toReal hAn_top hK_top).mp
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    simpa [NNReal.coe_mul] using htoReal_final
  have hmeasU : ∀ n : ℕ, AEMeasurable
      (fun ω => min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω))) P :=
    fun n => aemeasurable_const.min hφbarU
  have hmeasV : ∀ n : ℕ, AEMeasurable
      (fun ω => min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω))) P :=
    fun n => aemeasurable_const.min hφbarV
  have hmonoU : ∀ᵐ ω ∂P, Monotone fun n : ℕ =>
      min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω)) :=
    Eventually.of_forall fun ω m n hmn =>
      min_le_min (by exact_mod_cast hmn) le_rfl
  have hmonoV : ∀ᵐ ω ∂P, Monotone fun n : ℕ =>
      min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) :=
    Eventually.of_forall fun ω m n hmn =>
      min_le_min (by exact_mod_cast hmn) le_rfl
  have hsupU : (fun ω => ⨆ n : ℕ,
      min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω))) =
      fun ω => NNReal.monotoneExtension φ (U ω) := by
    funext ω
    apply le_antisymm
    · exact iSup_le fun n => min_le_right _ _
    · by_cases htop : NNReal.monotoneExtension φ (U ω) = ∞
      · rw [htop]
        have htop' : (⨆ n : ℕ, min (n : ℝ≥0∞) (∞ : ℝ≥0∞)) = ∞ := by
          simpa using ENNReal.iSup_natCast
        rw [htop']
      · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt htop
        exact le_trans (le_min (le_of_lt hN) le_rfl)
          (le_iSup (fun n : ℕ =>
            min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (U ω))) N)
  have hsupV : (fun ω => ⨆ n : ℕ,
      min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω))) =
      fun ω => NNReal.monotoneExtension φ (V ω) := by
    funext ω
    apply le_antisymm
    · exact iSup_le fun n => min_le_right _ _
    · by_cases htop : NNReal.monotoneExtension φ (V ω) = ∞
      · rw [htop]
        have htop' : (⨆ n : ℕ, min (n : ℝ≥0∞) (∞ : ℝ≥0∞)) = ∞ := by
          simpa using ENNReal.iSup_natCast
        rw [htop']
      · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt htop
        exact le_trans (le_min (le_of_lt hN) le_rfl)
          (le_iSup (fun n : ℕ =>
            min (n : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω))) N)
  rw [← hsupU, ← hsupV, lintegral_iSup' hmeasU hmonoU, lintegral_iSup' hmeasV hmonoV]
  exact iSup_le fun n =>
    le_trans (htrunc n)
      (mul_le_mul_right
        (le_iSup (fun m : ℕ =>
          ∫⁻ ω, min (m : ℝ≥0∞) (NNReal.monotoneExtension φ (V ω)) ∂P) n) _)

end Kallenberg.Internal.Semimartingales.TailAbsorption
