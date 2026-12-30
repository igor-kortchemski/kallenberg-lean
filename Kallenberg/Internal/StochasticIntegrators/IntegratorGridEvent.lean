/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.IntegratorIntervalMass
public import Kallenberg.Compensator.PredictableTimes

/-! # Increasing processes close to the identity

If nondecreasing processes `A_n` satisfy `A_n(t) → t` in probability for each `t`, then `A_n` is
uniformly close to the identity on a bounded interval, on an event whose probability tends to one:
it is enough to look at the times of a finite grid. The file also bounds the measure given by an
increasing path to the times where the path is at most `K`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

/-- The measure of an increasing path `A` with `A 0 = 0` gives mass at most `K` to the times `s`
with `A s ≤ K`. -/
lemma pathMeasure_setOf_le_le_ofReal {A : ℝ≥0 → ℝ} (hmono : Monotone A) (hrc : IsRightContinuous A)
    (hA0 : A 0 = 0) (T : ℝ≥0) (K : ℝ) :
    pathMeasure A {s : ℝ≥0 | s ∈ Set.Ioc 0 T ∧ A s ≤ K} ≤ ENNReal.ofReal K := by
  let E : Set ℝ≥0 := {s : ℝ≥0 | s ∈ Set.Ioc 0 T ∧ A s ≤ K}
  change pathMeasure A E ≤ ENNReal.ofReal K
  have hIoc (s : ℝ≥0) (hs : A s ≤ K) : pathMeasure A (Set.Ioc 0 s) ≤ ENNReal.ofReal K := by
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hmono hrc).1 0 s, hA0, sub_zero]
    exact ENNReal.ofReal_le_ofReal hs
  rcases E.eq_empty_or_nonempty with hE | hE
  · simp [hE]
  have hbdd : BddAbove E := ⟨T, fun s hs => hs.1.2⟩
  by_cases hr : sSup E ∈ E
  · have hsub : E ⊆ Set.Ioc 0 (sSup E) := fun s hs => ⟨hs.1.1, le_csSup hbdd hs⟩
    exact (measure_mono hsub).trans (hIoc _ hr.2)
  · have hsub : E ⊆ Set.univ ∩ Set.Ioo 0 (sSup E) := fun s hs =>
      ⟨Set.mem_univ s, hs.1.1, lt_of_le_of_ne (le_csSup hbdd hs) fun h => hr (h ▸ hs)⟩
    refine (measure_mono hsub).trans ?_
    rw [measure_inter_Ioo_eq_iSup]
    refine iSup_le fun q => ?_
    split_ifs with hq
    · obtain ⟨s, hs, hqs⟩ := exists_lt_of_lt_csSup hE hq
      rw [Set.univ_inter]
      exact hIoc _ ((hmono hqs.le).trans hs.2)
    · exact zero_le

/-- If the nondecreasing processes `A_n` satisfy `A_n(t) → t` in probability for each `t > 0`, then
for all `T` and `ε > 0` there are events of probability tending to one on which `|A_n(s) - s| ≤ ε`
for all `s ≤ T`. -/
lemma exists_measurableSet_forall_abs_sub_le
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    {A : ∀ n, ℝ≥0 → Ω n → ℝ}
    (hAmeas : ∀ n (r : ℝ≥0), Measurable (fun ω => A n r ω))
    (hA0 : ∀ n ω, A n 0 ω = 0)
    (hAmono : ∀ n ω, Monotone fun r : ℝ≥0 => A n r ω)
    (hprob : ∀ t : ℝ≥0, 0 < t → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ε ≤ |A n t ω - t|}) atTop (𝓝 0))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ∀ n, Set (Ω n),
      (∀ n, ∀ ω ∈ G n, ∀ s ≤ T, |A n s ω - s| ≤ ε) ∧
      (∀ n, MeasurableSet (G n)) ∧ Tendsto (fun n => P n (G n)ᶜ) atTop (𝓝 0) := by
  classical
  let δ : ℝ≥0 := Real.toNNReal (ε / 2)
  have hδ : (δ : ℝ) = ε / 2 := Real.coe_toNNReal _ (by linarith)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((T : ℝ) / (ε / 2))
  have hTlt : (T : ℝ) < ((M₀ + 1 : ℕ) : ℝ) * (ε / 2) := by
    have h1 : (T : ℝ) < (M₀ : ℝ) * (ε / 2) := by
      rw [div_lt_iff₀ (by linarith)] at hM₀
      linarith
    have h2 : (0 : ℝ) < (ε / 2) := by linarith
    have h3 : (M₀ : ℝ) ≤ ((M₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M₀
    nlinarith
  let t : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * δ
  have ht_cast (k : ℕ) : (t k : ℝ) = (k : ℝ) * (ε / 2) := by
    dsimp only [t]
    rw [NNReal.coe_mul, NNReal.coe_natCast, hδ]
  refine ⟨fun n => {ω : Ω n | ∀ k ≤ M₀ + 1, |A n (t k) ω - t k| ≤ ε / 2}, ?_, ?_, ?_⟩
  · intro n ω hgood s hsT
    by_cases hs0 : s = 0
    · subst hs0
      simp [hA0 n ω, hε.le]
    · have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs0
      have hex : ∃ k : ℕ, s ≤ t k := by
        refine ⟨M₀ + 1, ?_⟩
        rw [← NNReal.coe_le_coe]
        have hsR : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
        have ht : (t (M₀ + 1) : ℝ) = ((M₀ + 1 : ℕ) : ℝ) * (ε / 2) := ht_cast _
        rw [ht]; linarith
      let k := Nat.find hex
      have hks : s ≤ t k := Nat.find_spec hex
      have hkmin : ∀ j < k, ¬ s ≤ t j := fun j hj => Nat.find_min hex hj
      have hk_le : k ≤ M₀ + 1 := Nat.find_min' hex (by
        rw [← NNReal.coe_le_coe]
        have hsR : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
        have ht : (t (M₀ + 1) : ℝ) = ((M₀ + 1 : ℕ) : ℝ) * (ε / 2) := ht_cast _
        rw [ht]; linarith)
      have hkpos : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        have hks0 := hks
        rw [hk_eq] at hks0
        have : (s : ℝ) ≤ 0 := by
          have h := NNReal.coe_le_coe.mpr hks0
          simpa [t] using h
        have : (s : ℝ) > 0 := by exact_mod_cast hs_pos
        linarith
      let k' := k - 1
      have hk'succ : k' + 1 = k := Nat.sub_add_cancel hkpos
      have ht'_lt : t k' < s := lt_of_not_ge (hkmin k' (Nat.sub_one_lt (Nat.pos_iff_ne_zero.mp hkpos)))
      have htk_le : t k' ≤ t k := by
        dsimp only [t]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1 : (k' : ℝ≥0) ≤ (k : ℝ≥0))
          (zero_le : (0 : ℝ≥0) ≤ δ)
      have hgap : (t k : ℝ) - (t k' : ℝ) = ε / 2 := by
        rw [ht_cast, ht_cast]
        have hk_cast : (k : ℝ) = (k' : ℝ) + 1 := by
          rw [← hk'succ]; push_cast; ring
        rw [hk_cast]
        ring
      have hsle : (s : ℝ) ≤ (t k : ℝ) := NNReal.coe_le_coe.mpr hks
      have ht'R : (t k' : ℝ) < (s : ℝ) := NNReal.coe_lt_coe.mpr ht'_lt
      have hle_k : (s : ℝ) - (t k' : ℝ) ≤ ε / 2 := by linarith
      have hle_k' : (t k : ℝ) - (s : ℝ) ≤ ε / 2 := by linarith
      by_contra hnot
      have hnotle : ε < |A n s ω - (s : ℝ)| := by
        exact lt_of_not_ge (by simpa only [abs_abs] using hnot)
      rcases lt_abs.mp hnotle with hpos | hneg
      · have hmono := hAmono n ω (show s ≤ t k from hks)
        have hgt : ε / 2 < A n (t k) ω - (t k : ℝ) := by
          have : (A n s ω - (s : ℝ)) - ((t k : ℝ) - (s : ℝ)) ≤
              A n (t k) ω - (t k : ℝ) := by linarith
          linarith
        have hgoodk := hgood k hk_le
        have hbad : ε / 2 < |A n (t k) ω - (t k : ℝ)| := by
          rw [abs_of_pos (by linarith [show (0:ℝ) < ε/2 by linarith])]
          linarith
        exact not_lt_of_ge hgoodk hbad
      · have hmono := hAmono n ω (show t k' ≤ s from ht'_lt.le)
        have hsAs : ε / 2 < (s : ℝ) - A n s ω := by
          have : (s : ℝ) - A n s ω = -(A n s ω - (s : ℝ)) := by ring
          rw [this]; linarith
        have hgt : ε / 2 < (t k' : ℝ) - A n (t k') ω := by
          have : (s : ℝ) - A n s ω - ((s : ℝ) - (t k' : ℝ)) ≤
              (t k' : ℝ) - A n (t k') ω := by linarith
          linarith
        have hgoodk := hgood k' (le_trans (Nat.sub_le k 1) hk_le)
        have hbad : ε / 2 < |A n (t k') ω - (t k' : ℝ)| := by
          have hneg : A n (t k') ω - (t k' : ℝ) < 0 := by linarith
          rw [abs_of_neg hneg]
          linarith
        exact not_lt_of_ge hgoodk hbad
  · intro n
    have hmeas_abs (k : ℕ) : Measurable fun ω =>
        |A n (t k) ω - (t k : ℝ)| := by
      have h1 : Measurable (fun ω : Ω n => A n (t k) ω - (t k : ℝ)) :=
        (hAmeas n (t k)).sub measurable_const
      exact continuous_abs.measurable.comp h1
    have hEq : {ω : Ω n | ∀ k ≤ M₀ + 1, |A n (t k) ω - (t k : ℝ)| ≤ ε / 2} =
        ⋂ k : ℕ, {ω : Ω n | k ≤ M₀ + 1 → |A n (t k) ω - (t k : ℝ)| ≤ ε / 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    beta_reduce
    rw [hEq]
    refine MeasurableSet.iInter fun k => ?_
    by_cases hk : k ≤ M₀ + 1
    · simp only [hk, true_implies]
      exact measurableSet_le (hmeas_abs k) measurable_const
    · simp only [hk, false_implies, Set.ofPred_true]
      exact MeasurableSet.univ
  · have hbad_le : ∀ n, P n {ω : Ω n | ¬ (∀ k ≤ M₀ + 1,
        |A n (t k) ω - (t k : ℝ)| ≤ ε / 2)} ≤
        ∑ k ∈ Finset.range (M₀ + 2), P n {ω : Ω n | ε / 2 ≤ |A n (t k) ω - (t k : ℝ)|} := by
      intro n
      have hsub : {ω : Ω n | ¬ (∀ k ≤ M₀ + 1, |A n (t k) ω - (t k : ℝ)| ≤ ε / 2)} ⊆
          ⋃ k ∈ Finset.range (M₀ + 2), {ω : Ω n | ε / 2 ≤ |A n (t k) ω - (t k : ℝ)|} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range] at hω ⊢
        push Not at hω
        obtain ⟨k, hkM, hklt⟩ := hω
        exact ⟨k, Nat.lt_succ_of_le hkM, le_of_lt (by simpa using hklt)⟩
      exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    have hterm : ∀ k ∈ Finset.range (M₀ + 2),
        Tendsto (fun n => P n {ω : Ω n | ε / 2 ≤ |A n (t k) ω - (t k : ℝ)|}) atTop (𝓝 0) := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hempty : ∀ n, {ω : Ω n | ε / 2 ≤ |A n (t 0) ω - (t 0 : ℝ)|} = ∅ := by
          intro n
          ext ω
          simp [t, hA0 n ω, show ¬ (ε / 2 ≤ (0 : ℝ)) by linarith]
        simp [hempty]
      · have htpos : 0 < t k := by
          rw [← NNReal.coe_pos, ht_cast]
          have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
          positivity
        exact hprob (t k) htpos (ε / 2) (by linarith)
    have hsum := tendsto_finsetSum (Finset.range (M₀ + 2)) hterm
    simp only [Finset.sum_const_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n => zero_le) hbad_le

end Kallenberg.Internal.StochasticIntegrators
