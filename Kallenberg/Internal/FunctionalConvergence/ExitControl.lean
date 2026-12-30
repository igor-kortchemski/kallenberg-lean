/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness
public import Kallenberg.Internal.FunctionalConvergence.TimeEquivalence
public import Kallenberg.Internal.FunctionalConvergence.ExitChain
public import Kallenberg.Internal.FunctionalConvergence.ShortSpacings
public import Kallenberg.Internal.FunctionalConvergence.CutSets
public import Kallenberg.Internal.FunctionalConvergence.TimeRounding
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Order.LiminfLimsup

/-! # Auxiliary results: Count exits and build the good partition

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- On the event where `m` successive exits occur before `t`, at least half of the first `m`
successive exit spacings are shorter than `d`, provided `m * d > 2 * t`. -/
private lemma card_short_of_exitChain {t d : ℝ≥0} {m : ℕ} {σ : ℕ → ℝ≥0}
    (hdpos : 0 < d) (h0 : σ 0 = 0) (hmono : ∀ k, σ k ≤ σ (k + 1))
    (hmd : 2 * (t : ℝ) < (m : ℝ) * (d : ℝ)) (hσm : σ m < t) :
    m ≤ 2 * (((Finset.range m).filter
      (fun k => σ (k + 1) < t ∧ σ (k + 1) < σ k + d)).card) := by
  classical
  let S := (Finset.range m).filter (fun k => σ (k + 1) < t ∧ σ (k + 1) < σ k + d)
  have hmono' : Monotone σ := monotone_nat_of_le_succ hmono
  have hstep : ∀ k ∈ Finset.range m,
      (d : ℝ) ≤ ((σ (k + 1) : ℝ) - (σ k : ℝ)) + (if k ∈ S then (d : ℝ) else 0) := by
    intro k hk
    have hklt : k < m := Finset.mem_range.mp hk
    have hk1_le : k + 1 ≤ m := Nat.succ_le_of_lt hklt
    have hσk1_t : σ (k + 1) < t := (hmono' hk1_le).trans_lt hσm
    by_cases hkS : k ∈ S
    · simp only [hkS, ↓reduceIte]
      have hk_nonneg : (0 : ℝ) ≤ (σ (k + 1) : ℝ) - (σ k : ℝ) := by
        have hle : (σ k : ℝ) ≤ (σ (k + 1) : ℝ) := by exact_mod_cast hmono k
        linarith
      linarith
    · simp only [hkS, ↓reduceIte, add_zero]
      have hnot : ¬ σ (k + 1) < σ k + d := fun h =>
        hkS (Finset.mem_filter.mpr ⟨hk, hσk1_t, h⟩)
      have hle : σ k + d ≤ σ (k + 1) := le_of_not_gt hnot
      have hle' : (σ k : ℝ) + (d : ℝ) ≤ (σ (k + 1) : ℝ) := by exact_mod_cast hle
      linarith
  have hsum := Finset.sum_le_sum hstep
  have hsumI : ∑ k ∈ Finset.range m, (if k ∈ S then (d : ℝ) else 0) ≤
      (S.card : ℝ) * (d : ℝ) := by
    rw [← Finset.sum_filter (p := fun k => k ∈ S)]
    have hfilter : (Finset.range m).filter (fun k => k ∈ S) = S := by
      ext k
      constructor
      · intro hk
        exact (Finset.mem_filter.mp hk).2
      · intro hk
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, hk⟩
    rw [hfilter, Finset.sum_const, nsmul_eq_mul]
  have hsum_le : (m : ℝ) * (d : ℝ) ≤ (σ m : ℝ) + (S.card : ℝ) * (d : ℝ) := by
    calc
      (m : ℝ) * (d : ℝ) = ∑ k ∈ Finset.range m, (d : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range m,
            (((σ (k + 1) : ℝ) - (σ k : ℝ)) + (if k ∈ S then (d : ℝ) else 0)) := hsum
      _ = (∑ k ∈ Finset.range m, ((σ (k + 1) : ℝ) - (σ k : ℝ))) +
            ∑ k ∈ Finset.range m, (if k ∈ S then (d : ℝ) else 0) :=
        Finset.sum_add_distrib
      _ = ((σ m : ℝ) - (σ 0 : ℝ)) +
            ∑ k ∈ Finset.range m, (if k ∈ S then (d : ℝ) else 0) := by
        congr 1
        exact Finset.sum_range_sub (fun k => (σ k : ℝ)) m
      _ = (σ m : ℝ) +
            ∑ k ∈ Finset.range m, (if k ∈ S then (d : ℝ) else 0) := by
        rw [h0]; norm_num
      _ ≤ (σ m : ℝ) + (S.card : ℝ) * (d : ℝ) := by gcongr
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hσmR : (σ m : ℝ) < (t : ℝ) := by exact_mod_cast hσm
  have hm_sub : ((m : ℝ) - (S.card : ℝ)) * (d : ℝ) ≤ (σ m : ℝ) := by
    nlinarith [hsum_le]
  have h2 : (2 * ((m : ℝ) - (S.card : ℝ))) * (d : ℝ) < (m : ℝ) * (d : ℝ) := by
    nlinarith [hm_sub, hσmR, hmd]
  have h3 : 2 * ((m : ℝ) - (S.card : ℝ)) < (m : ℝ) :=
    (mul_lt_mul_iff_of_pos_right hdR).mp h2
  have h4 : (m : ℝ) < 2 * (S.card : ℝ) := by linarith
  have hnat : m < 2 * S.card := by exact_mod_cast h4
  exact le_of_lt hnat

/-- For a path with successive exits `σ k`, if `σ m ≥ t` and no exit spacing among the first
`m` exits before `t` is shorter than `δ`, then for every `0 < h ≤ δ` the times `σ k < t`, `k < m`,
form a partition with spacing at least `h` and oscillations at most `2 * e`. -/
private lemma exists_cuts_of_exitChain {S : Type*} [PseudoMetricSpace S]
    {x : ℝ≥0 → S} {σ : ℕ → ℝ≥0} {t δ : ℝ≥0} {e : ℝ≥0∞} {m : ℕ} {h : ℝ}
    (ht : 0 < t) (hm : 0 < m) (h0 : σ 0 = 0)
    (hmono : ∀ k, σ k ≤ σ (k + 1))
    (hosc : ∀ k, ∀ r ∈ Set.Ico (σ k) (σ (k + 1)), edist (x (σ k)) (x r) ≤ e)
    (hgoodm : t ≤ σ m)
    (hgoodδ : ∀ k < m, ¬ (σ (k + 1) < t ∧ σ (k + 1) < σ k + δ))
    (hhδ : h ≤ (δ : ℝ)) :
    ∃ C : Finset ℝ≥0, CutSets.Fits t h C ∧ CutSets.Quiet x t C (2 * e) := by
  classical
  have hmono' : Monotone σ := monotone_nat_of_le_succ hmono
  let I := (Finset.range m).filter (fun k => σ k < t)
  let C : Finset ℝ≥0 := I.image σ
  refine ⟨C, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h0I : 0 ∈ I := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, h0 ▸ ht⟩
    refine Finset.mem_image.mpr ⟨0, h0I, ?_⟩
    exact h0
  · intro c hc
    obtain ⟨k, hkI, hkc⟩ := Finset.mem_image.mp hc
    have hkt : σ k < t := (Finset.mem_filter.mp hkI).2
    rw [← hkc]
    exact hkt
  · intro a ha b hb hab
    obtain ⟨i, hiI, hia⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hjI, hjb⟩ := Finset.mem_image.mp hb
    have hi_m : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hiI).1
    have hj_m : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hjI).1
    have hσj_t : σ j < t := (Finset.mem_filter.mp hjI).2
    have hlt : σ i < σ j := by
      simpa only [hia, hjb] using hab
    have hij : i < j := by
      by_contra hnot
      have hle : σ j ≤ σ i := hmono' (le_of_not_gt hnot)
      exact not_lt_of_ge hle hlt
    have hσi1_t : σ (i + 1) < t := by
      have hle : σ (i + 1) ≤ σ j := hmono' (Nat.succ_le_of_lt hij)
      exact hle.trans_lt hσj_t
    have hnot := hgoodδ i (lt_trans hij hj_m)
    have hgap : σ i + δ ≤ σ (i + 1) := by
      rcases not_and_or.mp hnot with h | h
      · exact absurd hσi1_t h
      · exact le_of_not_gt h
    have hgapj : σ i + δ ≤ σ j := hgap.trans (hmono' (Nat.succ_le_of_lt hij))
    have hgapR : (σ i : ℝ) + (δ : ℝ) ≤ (σ j : ℝ) := by exact_mod_cast hgapj
    rw [← hjb, ← hia]
    linarith
  · intro r s hr hs hcuts
    let Pr := (Finset.range m).filter (fun k => σ k ≤ r)
    have h0Pr : 0 ∈ Pr := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, by rw [h0]; exact zero_le⟩
    have hPrne : Pr.Nonempty := ⟨0, h0Pr⟩
    let k := Pr.max' hPrne
    have hkPr : k ∈ Pr := Finset.max'_mem Pr hPrne
    have hk_m : k < m := Finset.mem_range.mp (Finset.mem_filter.mp hkPr).1
    have hσk_le_r : σ k ≤ r := (Finset.mem_filter.mp hkPr).2
    have hσk_t : σ k < t := hσk_le_r.trans_lt hr
    have hσkC : σ k ∈ C := by
      refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_m, hσk_t⟩
    let Ps := (Finset.range m).filter (fun j => σ j ≤ s)
    have h0Ps : 0 ∈ Ps := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, by rw [h0]; exact zero_le⟩
    have hPsne : Ps.Nonempty := ⟨0, h0Ps⟩
    let l := Ps.max' hPsne
    have hlPs : l ∈ Ps := Finset.max'_mem Ps hPsne
    have hl_m : l < m := Finset.mem_range.mp (Finset.mem_filter.mp hlPs).1
    have hσl_le_s : σ l ≤ s := (Finset.mem_filter.mp hlPs).2
    have hσl_t : σ l < t := hσl_le_s.trans_lt hs
    have hσlC : σ l ∈ C := by
      refine Finset.mem_image.mpr ⟨l, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl_m, hσl_t⟩
    have hkl : k = l := by
      apply le_antisymm
      · have hσk_le_s : σ k ≤ s := (hcuts (σ k) hσkC).mp hσk_le_r
        exact Finset.le_max' Ps k (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hk_m, hσk_le_s⟩)
      · have hσl_le_r : σ l ≤ r := (hcuts (σ l) hσlC).mpr hσl_le_s
        exact Finset.le_max' Pr l (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hl_m, hσl_le_r⟩)
    subst l
    have hσs_le_s : σ k ≤ s := by rw [hkl]; exact hσl_le_s
    have hk_next : r < σ (k + 1) := by
      by_cases hk1 : k + 1 < m
      · by_contra hnot
        have hle : σ (k + 1) ≤ r := le_of_not_gt hnot
        have hmem : k + 1 ∈ Pr := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hk1, hle⟩
        have hlemax : k + 1 ≤ k := Finset.le_max' Pr (k + 1) hmem
        omega
      · have hkm1 : k + 1 = m := by omega
        have ht_le : t ≤ σ (k + 1) := by rwa [hkm1]
        exact hr.trans_le ht_le
    have hk_next_s : s < σ (k + 1) := by
      by_cases hk1 : k + 1 < m
      · by_contra hnot
        have hle : σ (k + 1) ≤ s := le_of_not_gt hnot
        have hmem : k + 1 ∈ Ps := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hk1, hle⟩
        have hlemax' : k + 1 ≤ Ps.max' hPsne := Finset.le_max' Ps (k + 1) hmem
        have hlemax : k + 1 ≤ k := by rwa [← hkl] at hlemax'
        omega
      · have hkm1 : k + 1 = m := by omega
        have ht_le : t ≤ σ (k + 1) := by rwa [hkm1]
        exact hs.trans_le ht_le
    have hrIco : r ∈ Set.Ico (σ k) (σ (k + 1)) := ⟨hσk_le_r, hk_next⟩
    have hsIco : s ∈ Set.Ico (σ k) (σ (k + 1)) := ⟨hσs_le_s, hk_next_s⟩
    have hr_osc : edist (x (σ k)) (x r) ≤ e := hosc k r hrIco
    have hs_osc : edist (x (σ k)) (x s) ≤ e := hosc k s hsIco
    calc
      edist (x r) (x s) ≤ edist (x r) (x (σ k)) + edist (x (σ k)) (x s) :=
        edist_triangle _ _ _
      _ = edist (x (σ k)) (x r) + edist (x (σ k)) (x s) := by rw [edist_comm]
      _ ≤ e + e := add_le_add hr_osc hs_osc
      _ = 2 * e := by rw [two_mul]

/-- If the probability of every short exit gap is at most `e`, then the probability that `m`
exits happen before `t` is at most `2 * e`, provided `m * d > 2 * t`. -/
private lemma measure_exit_lt_le_two_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] {X : Ω → CadlagMap ℝ≥0 S} (hX : Measurable X)
    {t d : ℝ≥0} {e : ℝ≥0∞} {m : ℕ} {σ : ℕ → Ω → ℝ≥0}
    (hdpos : 0 < d) (hσ0 : ∀ ω, σ 0 ω = 0)
    (hσopt : ∀ k, IsWeaklyOptional (CadlagMap.inducedFiltration X hX)
      (fun ω => (σ k ω : WithTop ℝ≥0)))
    (hσmono : ∀ k ω, σ k ω ≤ σ (k + 1) ω)
    (hmd : 2 * (t : ℝ) < (m : ℝ) * (d : ℝ))
    (hshort : ∀ k, P {ω | σ (k + 1) ω < t ∧ σ (k + 1) ω < σ k ω + d} ≤ e) :
    P {ω | σ m ω < t} ≤ 2 * e := by
  classical
  let E : Set Ω := {ω | σ m ω < t}
  let B : ℕ → Set Ω := fun k => {ω | σ (k + 1) ω < t ∧ σ (k + 1) ω < σ k ω + d}
  have hσmeas : ∀ k, Measurable (σ k) :=
    fun k => TimeRounding.measurable_of_isWeaklyOptional (hσopt k)
  have hEmeas : MeasurableSet E :=
    measurableSet_lt (α := ℝ≥0) (hσmeas m) measurable_const
  have hBmeas : ∀ k, MeasurableSet (B k) := fun k => by
    have h1 : Measurable fun ω : Ω => σ (k + 1) ω := hσmeas (k + 1)
    have h2 : Measurable fun ω : Ω => σ k ω + d := (hσmeas k).add measurable_const
    exact (measurableSet_lt (α := ℝ≥0) h1 measurable_const).inter
      (measurableSet_lt (α := ℝ≥0) h1 h2)
  have hpoint : ∀ ω, (m : ℝ≥0∞) * E.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
      2 * ∑ k ∈ Finset.range m, (B k).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    by_cases hωE : ω ∈ E
    · have hωm : σ m ω < t := hωE
      rw [Set.indicator_of_mem hωE, mul_one]
      let Sω := (Finset.range m).filter
        (fun k => σ (k + 1) ω < t ∧ σ (k + 1) ω < σ k ω + d)
      have hcard : m ≤ 2 * Sω.card := by
        simpa only [Sω] using
          card_short_of_exitChain (σ := fun k => σ k ω) hdpos (hσ0 ω)
            (fun k => hσmono k ω) hmd hωm
      have hsum : (∑ k ∈ Finset.range m,
          (B k).indicator (fun _ => (1 : ℝ≥0∞)) ω) = (Sω.card : ℝ≥0∞) := by
        have hite : (∑ k ∈ Finset.range m,
            (B k).indicator (fun _ => (1 : ℝ≥0∞)) ω) =
            ∑ k ∈ Finset.range m, if k ∈ Sω then (1 : ℝ≥0∞) else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          by_cases hkS : k ∈ Sω
          · have hωB : ω ∈ B k := (Finset.mem_filter.mp hkS).2
            simp [Set.indicator_of_mem hωB, hkS]
          · have hωB : ω ∉ B k := fun h =>
              hkS (Finset.mem_filter.mpr ⟨hk, h⟩)
            simp [Set.indicator_of_notMem hωB, hkS]
        rw [hite, ← Finset.sum_filter]
        have hfilter : (Finset.range m).filter (fun k => k ∈ Sω) = Sω := by
          ext k
          constructor
          · intro hk
            exact (Finset.mem_filter.mp hk).2
          · intro hk
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, hk⟩
        rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcardE : (m : ℝ≥0∞) ≤ 2 * (Sω.card : ℝ≥0∞) := by exact_mod_cast hcard
      rw [hsum]
      exact hcardE
    · rw [Set.indicator_of_notMem hωE, mul_zero]
      exact zero_le
  have hInt := lintegral_mono (μ := P) hpoint
  have hL : ∫⁻ ω, (m : ℝ≥0∞) * E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P =
      (m : ℝ≥0∞) * P E := by
    have heq : (fun ω => (m : ℝ≥0∞) * E.indicator (fun _ => (1 : ℝ≥0∞)) ω) =
        E.indicator (fun _ => (m : ℝ≥0∞)) := by
      funext ω
      by_cases h : ω ∈ E
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    rw [heq, lintegral_indicator_const hEmeas]
  have hsum_meas : Measurable fun ω =>
      ∑ k ∈ Finset.range m, (B k).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    Finset.measurable_sum _ fun k _ => measurable_const.indicator (hBmeas k)
  have hR : ∫⁻ ω, 2 * ∑ k ∈ Finset.range m,
        (B k).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P =
      2 * ∑ k ∈ Finset.range m, P (B k) := by
    rw [lintegral_const_mul (2 : ℝ≥0∞) hsum_meas, lintegral_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl
      intro k hk
      exact lintegral_indicator_one (hBmeas k)
    · intro k hk
      exact measurable_const.indicator (hBmeas k)
  have hsumP : ∑ k ∈ Finset.range m, P (B k) ≤ (m : ℝ≥0∞) * e := by
    calc
      ∑ k ∈ Finset.range m, P (B k) ≤ ∑ k ∈ Finset.range m, e :=
        Finset.sum_le_sum fun k _ => hshort k
      _ = (m : ℝ≥0∞) * e := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbound : (m : ℝ≥0∞) * P E ≤ (m : ℝ≥0∞) * (2 * e) := by
    calc
      (m : ℝ≥0∞) * P E = ∫⁻ ω, (m : ℝ≥0∞) * E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
        hL.symm
      _ ≤ ∫⁻ ω, 2 * ∑ k ∈ Finset.range m,
            (B k).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := hInt
      _ = 2 * ∑ k ∈ Finset.range m, P (B k) := hR
      _ ≤ 2 * ((m : ℝ≥0∞) * e) := by gcongr
      _ = (m : ℝ≥0∞) * (2 * e) := by ring
  have hmpos : 0 < m := by
    by_contra hnot
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hnot
    rw [hm0] at hmd
    have htR : (0 : ℝ) ≤ (t : ℝ) := by positivity
    norm_num at hmd
    linarith
  have hm_ne_zero : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hmpos.ne'
  have hm_ne_top : (m : ℝ≥0∞) ≠ ⊤ := by
    simp
  exact (ENNReal.mul_le_mul_iff_right hm_ne_zero hm_ne_top).mp hbound

section AldousTarget

variable {Ω : ℕ → Type*} {S : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {X : ∀ n, Ω n → CadlagMap ℝ≥0 S}

/-- [kallenberg2021], Theorem 23.11 (Aldous): let `X 0, X 1, …` be càdlàg processes with values in a
separable metric space `S`. Suppose that `ρ (X n (τ n), X n (τ n + h n)) → 0` in probability, for
all times `τ n`, optional for the filtration induced by `X n`, bounded by a constant independent of
`n`, and all constants `h n > 0` with `h n → 0`. Then `limsup_n E (w̃_t (X n, h) ∧ 1) → 0` as
`h → 0`, for every `t > 0`. The condition is assumed here only for times with finitely many values,
so that the theorem contains the version for all optional times. -/
theorem tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition (hX : ∀ n, Measurable (X n))
    (hcond : AldousCondition X P fun n ↦
      {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite})
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun h ↦ limsup (fun n ↦ ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  by_cases hatop : a = ⊤
  · subst a
    exact Filter.Eventually.of_forall fun _ => le_top
  have han : 0 < a.toNNReal := ENNReal.toNNReal_pos ha.ne' hatop
  let e₀ : ℝ≥0 := min (1 / 2) (a.toNNReal / 10)
  have he₀_pos : 0 < e₀ := by
    exact lt_min (by norm_num) (div_pos han (by norm_num))
  have he₀_le_half : e₀ ≤ 1 / 2 := min_le_left _ _
  have h5e₀_lt : 5 * e₀ < a.toNNReal := by
    have h1 : 5 * e₀ ≤ a.toNNReal / 2 := by
      calc
        5 * e₀ ≤ 5 * (a.toNNReal / 10) := by
          gcongr
          exact min_le_right _ _
        _ = a.toNNReal / 2 := by ring
    exact h1.trans_lt (half_lt_self han)
  let e : ℝ≥0∞ := (e₀ : ℝ≥0∞)
  have hepos : 0 < e := by
    change (0 : ℝ≥0∞) < (e₀ : ℝ≥0∞)
    exact ENNReal.coe_pos.mpr he₀_pos
  have he_le_one : e ≤ 1 := by
    have hhalf : e ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr he₀_le_half
    exact hhalf.trans (by norm_num)
  have h5e_lt : 5 * e < a := by
    have h5eq : (5 : ℝ≥0∞) * (e₀ : ℝ≥0∞) = ((5 * e₀ : ℝ≥0) : ℝ≥0∞) := by
      change (((5 : ℝ≥0) : ℝ≥0∞) * (e₀ : ℝ≥0∞)) = ((5 * e₀ : ℝ≥0) : ℝ≥0∞)
      rw [ENNReal.coe_mul]
    change (5 : ℝ≥0∞) * (e₀ : ℝ≥0∞) < a
    rw [h5eq, ← ENNReal.coe_toNNReal hatop]
    exact ENNReal.coe_lt_coe.mpr h5e₀_lt
  let 𝓣weak : ∀ n, Set (Ω n → ℝ≥0) := fun n =>
    {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hX n))
      (fun ω => (τ ω : WithTop ℝ≥0))}
  have hc : IsEquicontinuousAtTimes X P 𝓣weak :=
    ((aldousCondition_tfae_isEquicontinuousAtTimes hX).out 1 6).mp hcond
  choose σ hσ using fun n => ExitChain.exists_successive_exits (hX n) ht _
  have hσ0 : ∀ n ω, σ n 0 ω = 0 := fun n => (hσ n).1
  have hσopt : ∀ n k, IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hX n))
      (fun ω => (σ n k ω : WithTop ℝ≥0)) := fun n => (hσ n).2.1
  have hσprop : ∀ n k ω, σ n k ω ≤ σ n (k + 1) ω ∧ σ n (k + 1) ω ≤ t ∧
      (σ n (k + 1) ω < t → e ≤ edist (X n ω (σ n k ω)) (X n ω (σ n (k + 1) ω))) ∧
      ∀ r ∈ Set.Ico (σ n k ω) (σ n (k + 1) ω),
        edist (X n ω (σ n k ω)) (X n ω r) ≤ e := fun n => (hσ n).2.2
  obtain ⟨d, hdpos, hd_event_all⟩ :=
    ShortSpacings.exists_short_gap_bound (t := t) (e := e) (b := e) hX hc ht hepos he_le_one hepos
  have hd_event : ∀ᶠ n in atTop, ∀ k,
      P n {ω | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + d} ≤ e := by
    filter_upwards [hd_event_all] with n hn
    intro k
    exact hn (σ n k) (σ n (k + 1)) (hσopt n k) (hσopt n (k + 1)) (by
      intro ω
      exact ⟨(hσprop n k ω).1, (hσprop n k ω).2.1, (hσprop n k ω).2.2.1⟩)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (2 * (t : ℝ) / (d : ℝ))
  have hmd : 2 * (t : ℝ) < (m : ℝ) * (d : ℝ) := by
    rwa [div_lt_iff₀ hdR] at hm_gt
  have hmpos : 0 < m := by
    by_contra hnot
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hnot
    rw [hm0] at hmd
    have htR : (0 : ℝ) ≤ (t : ℝ) := by positivity
    norm_num at hmd
    linarith
  have hm_ne_zero : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hmpos.ne'
  have hm_ne_top : (m : ℝ≥0∞) ≠ ⊤ := by simp
  let b2 : ℝ≥0∞ := e / (m : ℝ≥0∞)
  have hb2pos : 0 < b2 := ENNReal.div_pos hepos.ne' hm_ne_top
  obtain ⟨δ, hδpos, hδ_event_all⟩ :=
    ShortSpacings.exists_short_gap_bound (t := t) (e := e) (b := b2) hX hc ht hepos he_le_one hb2pos
  have hδ_event : ∀ᶠ n in atTop, ∀ k,
      P n {ω | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + δ} ≤ b2 := by
    filter_upwards [hδ_event_all] with n hn
    intro k
    exact hn (σ n k) (σ n (k + 1)) (hσopt n k) (hσopt n (k + 1)) (by
      intro ω
      exact ⟨(hσprop n k ω).1, (hσprop n k ω).2.1, (hσprop n k ω).2.2.1⟩)
  have hEm_event : ∀ᶠ n in atTop, P n {ω | σ n m ω < t} ≤ 2 * e := by
    filter_upwards [hd_event] with n hn
    exact measure_exit_lt_le_two_mul (P := P n) (X := X n) (hX n) hdpos
      (hσ0 n) (hσopt n) (fun k ω => (hσprop n k ω).1) hmd hn
  have hbound_event : ∀ᶠ n in atTop,
      P n {ω | σ n m ω < t} ≤ 2 * e ∧
        (∀ k, P n {ω | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + d} ≤ e) ∧
        (∀ k, P n {ω | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + δ} ≤ b2) := by
    filter_upwards [hEm_event, hd_event, hδ_event] with n hEm hd hδ
    exact ⟨hEm, hd, hδ⟩
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδpos
  have hevent_limsup : ∀ᶠ h : ℝ in 𝓝[>] 0,
      limsup (fun n ↦ ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n) atTop ≤ 5 * e := by
    filter_upwards [Ioo_mem_nhdsGT hδR] with h hh
    have hhδ : h ≤ (δ : ℝ) := hh.2.le
    have hσmeas_of : ∀ n k, Measurable (σ n k) :=
      fun n k => TimeRounding.measurable_of_isWeaklyOptional (hσopt n k)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hbound_event] with n hn
    let A : Set (Ω n) := {ω | σ n m ω < t} ∪
      ⋃ k ∈ Finset.range m,
        {ω | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + δ}
    have hσmeas : ∀ k, Measurable (σ n k) := hσmeas_of n
    have hEmeas : MeasurableSet {ω : Ω n | σ n m ω < t} :=
      measurableSet_lt (α := ℝ≥0) (hσmeas m) measurable_const
    have hBmeas : ∀ k, MeasurableSet
        {ω : Ω n | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + δ} := by
      intro k
      have h1 : Measurable fun ω : Ω n => σ n (k + 1) ω := hσmeas (k + 1)
      have h2 : Measurable fun ω : Ω n => σ n k ω + δ := (hσmeas k).add measurable_const
      exact (measurableSet_lt (α := ℝ≥0) h1 measurable_const).inter
        (measurableSet_lt (α := ℝ≥0) h1 h2)
    have hAmeas : MeasurableSet A :=
      hEmeas.union (Finset.measurableSet_biUnion _ (fun k _ => hBmeas k))
    have hpoint : ∀ ω, min (modifiedModulus (X n ω) t h) 1 ≤
        2 * e + A.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      intro ω
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem hωA]
        exact (min_le_right _ _).trans le_add_self
      · have hωE : ω ∉ {ω : Ω n | σ n m ω < t} := fun hE => hωA (Or.inl hE)
        have hωB : ∀ k ∈ Finset.range m, ω ∉
            {ω : Ω n | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + δ} := by
          intro k hk hmem
          exact hωA (Or.inr (Set.mem_biUnion hk hmem))
        have hgoodm : t ≤ σ n m ω := le_of_not_gt hωE
        have hgoodδ : ∀ k < m, ¬ (σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + δ) :=
          fun k hk hpred => hωB k (Finset.mem_range.mpr hk) hpred
        have hosc : ∀ k, ∀ r ∈ Set.Ico (σ n k ω) (σ n (k + 1) ω),
            edist (X n ω (σ n k ω)) (X n ω r) ≤ e := fun k r hr =>
          (hσprop n k ω).2.2.2 r hr
        obtain ⟨C, hFit, hQuiet⟩ := exists_cuts_of_exitChain (x := X n ω)
          (σ := fun k => σ n k ω) (e := e) ht hmpos (hσ0 n ω)
          (fun k => (hσprop n k ω).1) hosc hgoodm hgoodδ hhδ
        have hmod : modifiedModulus (X n ω) t h ≤ 2 * e := CutSets.bound hFit hQuiet
        have hmin : min (modifiedModulus (X n ω) t h) 1 ≤ 2 * e :=
          (min_le_left _ _).trans hmod
        simpa [Set.indicator_of_notMem hωA] using hmin
    have hInt := lintegral_mono (μ := P n) hpoint
    have hIntR : ∫⁻ ω, (2 * e + A.indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂P n =
        2 * e + P n A := by
      rw [lintegral_add_left measurable_const,
        lintegral_indicator_const hAmeas (1 : ℝ≥0∞), lintegral_const, measure_univ,
        mul_one, one_mul]
    have hUnion_le : P n (⋃ k ∈ Finset.range m,
          {ω | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + δ}) ≤
        ∑ k ∈ Finset.range m,
          P n {ω | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + δ} :=
      measure_biUnion_finset_le (μ := P n) (Finset.range m) _
    have hsum_le₁ : ∑ k ∈ Finset.range m,
          P n {ω | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + δ} ≤
        ∑ k ∈ Finset.range m, b2 :=
      Finset.sum_le_sum fun k _ => hn.2.2 k
    have hsum_le₂ : ∑ k ∈ Finset.range m, b2 ≤ (m : ℝ≥0∞) * b2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hA_le : P n A ≤ 2 * e + e := by
      calc
        P n A ≤ P n {ω | σ n m ω < t} +
            P n (⋃ k ∈ Finset.range m,
              {ω | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + δ}) :=
          measure_union_le _ _
        _ ≤ 2 * e + ∑ k ∈ Finset.range m,
              P n {ω | σ n (k + 1) ω < t ∧ σ n (k + 1) ω < σ n k ω + δ} :=
          add_le_add hn.1 hUnion_le
        _ ≤ 2 * e + ∑ k ∈ Finset.range m, b2 :=
          add_le_add le_rfl hsum_le₁
        _ ≤ 2 * e + (m : ℝ≥0∞) * b2 :=
          add_le_add le_rfl hsum_le₂
        _ = 2 * e + e := by
          rw [ENNReal.mul_div_cancel hm_ne_zero hm_ne_top]
    calc
      ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n
          ≤ ∫⁻ ω, (2 * e + A.indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂P n := hInt
      _ = 2 * e + P n A := hIntR
      _ ≤ 2 * e + (2 * e + e) := add_le_add le_rfl hA_le
      _ = 5 * e := by ring
  filter_upwards [hevent_limsup] with h hh
  exact hh.trans h5e_lt.le

end AldousTarget

end Kallenberg.Internal.FunctionalConvergence
