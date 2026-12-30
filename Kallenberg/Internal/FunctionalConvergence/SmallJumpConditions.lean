/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsMartingaleEmbedding
public import Kallenberg.Internal.FunctionalConvergence.DvoretzkyInequality

/-! # Auxiliary results

Small jumps in probability against small conditional probabilities of jumps.

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SmallJumps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- Step for [kallenberg2021], Theorem 22.17 (iii): for a filtration `𝓕` on `ℕ`, events
`U k ∈ 𝓕 (k + 1)`, and `0 < δ < ∞`, the probability that the sum of the conditional probabilities is
at least `δ` is at most `(1 + δ⁻¹)` times the probability of the union of the events. The sums and
integrals are in `[0, ∞]`. -/
theorem measure_tsum_condLExp_ge_le_mul_measure_iUnion {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℕ m} {U : ℕ → Set Ω}
    (hU : ∀ k, MeasurableSet[𝓕 (k + 1)] (U k)) {δ : ℝ≥0∞} (hδ0 : 0 < δ) (hδ : δ ≠ ∞) :
    P {ω | δ ≤ ∑' k, P⁻[(U k).indicator 1 | 𝓕 k] ω} ≤ (1 + δ⁻¹) * P (⋃ k, U k) := by
  classical
  let p : ℕ → Ω → ℝ≥0∞ := fun k => P⁻[(U k).indicator 1 | 𝓕 k]
  let V : ℕ → Set Ω := fun k => {ω | ∀ j < k, ω ∉ U j}
  let W : ℕ → Set Ω := fun k => V k ∩ U k
  let q : Ω → ℝ≥0∞ := fun ω => ∑' k, (V k).indicator (p k) ω
  have hV (k : ℕ) : MeasurableSet[𝓕 k] (V k) := by
    have h : V k = ⋂ j ∈ Finset.range k, (U j)ᶜ := by
      ext ω
      simp [V, Finset.mem_range]
    rw [h]
    refine MeasurableSet.biInter (Finset.countable_toSet (Finset.range k)) ?_
    intro j hj
    exact (((𝓕).mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) _ (hU j)).compl
  have hV_ambient (k : ℕ) : MeasurableSet (V k) := (𝓕.le k) _ (hV k)
  have hU_ambient (k : ℕ) : MeasurableSet (U k) := (𝓕.le (k + 1)) _ (hU k)
  have hW_meas (k : ℕ) : MeasurableSet (W k) := (hV_ambient k).inter (hU_ambient k)
  have hW_disj : Pairwise fun i j => Disjoint (W i) (W j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hωi hωj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hωj.1 i hlt hωi.2
    · exact hωi.1 j hgt hωj.2
  have hW_union : (⋃ k, W k) = ⋃ k, U k := by
    apply le_antisymm
    · intro ω hω
      rw [Set.mem_iUnion] at hω
      rcases hω with ⟨k, hk⟩
      exact Set.mem_iUnion.mpr ⟨k, hk.2⟩
    · intro ω hω
      rw [Set.mem_iUnion] at hω
      let k0 := Nat.find hω
      have hk0 : ω ∈ U k0 := Nat.find_spec hω
      have hVk0 : ω ∈ V k0 := fun j hj => Nat.find_min hω hj
      exact Set.mem_iUnion.mpr ⟨k0, hVk0, hk0⟩
  have hq_lintegral : ∫⁻ ω, q ω ∂P = P (⋃ k, U k) := by
    calc
      ∫⁻ ω, q ω ∂P = ∫⁻ ω, ∑' k, (V k).indicator (p k) ω ∂P := rfl
      _ = ∑' k, ∫⁻ ω, (V k).indicator (p k) ω ∂P := by
        rw [lintegral_tsum]
        intro k
        exact ((measurable_condLExp' (𝓕 k) P _).indicator (hV_ambient k)).aemeasurable
      _ = ∑' k, P (W k) := by
        apply tsum_congr
        intro k
        calc
          ∫⁻ ω, (V k).indicator (p k) ω ∂P = ∫⁻ ω in V k, p k ω ∂P :=
            lintegral_indicator (hV_ambient k) (p k)
          _ = ∫⁻ ω in V k, (U k).indicator 1 ω ∂P :=
            setLIntegral_condLExp (𝓕.le k) P ((U k).indicator 1) (hV k)
          _ = ∫⁻ ω, (V k).indicator ((U k).indicator 1) ω ∂P :=
            (lintegral_indicator (hV_ambient k) ((U k).indicator 1)).symm
          _ = ∫⁻ ω, (W k).indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
            simp only [Set.indicator_indicator, W]
          _ = P (W k) := lintegral_indicator_one (hW_meas k)
      _ = P (⋃ k, W k) := (measure_iUnion hW_disj hW_meas).symm
      _ = P (⋃ k, U k) := by rw [hW_union]
  have hoff : ∀ ω, ω ∉ ⋃ k, U k → q ω = ∑' k, p k ω := by
    intro ω hω
    have hVmem : ∀ k, ω ∈ V k := by
      intro k j hj
      exact fun hmem => hω (Set.mem_iUnion.mpr ⟨j, hmem⟩)
    apply tsum_congr
    intro k
    exact Set.indicator_of_mem (hVmem k) (p k)
  have hsub : {ω | δ ≤ ∑' k, p k ω} ⊆ (⋃ k, U k) ∪ {ω | δ ≤ q ω} := by
    intro ω hω
    by_cases hmem : ω ∈ ⋃ k, U k
    · exact Set.mem_union_left _ hmem
    · exact Set.mem_union_right _ (by simpa [hoff ω hmem] using hω)
  have hq_meas : Measurable q := by
    apply Measurable.tsum
    intro k
    exact (measurable_condLExp' (𝓕 k) P _).indicator (hV_ambient k)
  calc
    P {ω | δ ≤ ∑' k, p k ω} ≤ P ((⋃ k, U k) ∪ {ω | δ ≤ q ω}) := measure_mono hsub
    _ ≤ P (⋃ k, U k) + P {ω | δ ≤ q ω} := measure_union_le _ _
    _ ≤ P (⋃ k, U k) + (∫⁻ ω, q ω ∂P) / δ :=
      add_le_add le_rfl (meas_ge_le_lintegral_div hq_meas.aemeasurable hδ0.ne' hδ)
    _ = P (⋃ k, U k) + P (⋃ k, U k) / δ := by rw [hq_lintegral]
    _ = (1 + δ⁻¹) * P (⋃ k, U k) := by
      rw [div_eq_mul_inv, mul_comm (P (⋃ k, U k)) δ⁻¹, add_mul, one_mul]

private lemma measurableSet_lt_abs_sub {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℕ m}
    {M : ℕ → Ω → ℝ} (hM : Adapted 𝓕 M) (ε : ℝ) (k : ℕ) :
    MeasurableSet[𝓕 (k + 1)] {ω | ε < |M (k + 1) ω - M k ω|} := by
  have hsub : Measurable[𝓕 (k + 1)] (fun ω => M (k + 1) ω - M k ω) :=
    (hM (k + 1)).sub ((hM k).mono ((𝓕).mono (Nat.le_succ k)) le_rfl)
  have habs : Measurable[𝓕 (k + 1)] (fun ω => |M (k + 1) ω - M k ω|) :=
    continuous_abs.measurable.comp hsub
  exact measurableSet_lt measurable_const habs

/-- [kallenberg2021], Theorem 22.17 (iii), the comparison of the two conditions: for adapted
processes `M^n` in discrete time, each on its own probability space, `sup_k |ΔM^n_k| → 0` in
probability if and only if `∑_k P(|ΔM^n_k| > ε | 𝓕^n_{k-1}) → 0` in probability for every `ε > 0`.
The sums are in `[0, ∞]`. -/
theorem tendsto_measure_iSup_enorm_sub_iff_tsum_condLExp {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {𝓕 : ∀ n, Filtration ℕ (m n)} {M : ∀ n, ℕ → Ω n → ℝ}
    (hM : ∀ n, Adapted (𝓕 n) (M n)) :
    (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}) atTop (𝓝 0)) ↔
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → Tendsto (fun n ↦ P n {ω | δ ≤
        ∑' k, (P n)⁻[{ω | ε < |M n (k + 1) ω - M n k ω|}.indicator 1 | 𝓕 n k] ω}) atTop (𝓝 0) := by
  constructor
  · intro hsup ε hε δ hδ
    let U : ∀ n, ℕ → Set (Ω n) := fun n k => {ω | ε < |M n (k + 1) ω - M n k ω|}
    have hU : ∀ n k, MeasurableSet[𝓕 n (k + 1)] (U n k) :=
      fun n k => measurableSet_lt_abs_sub (hM n) ε k
    let δ' : ℝ≥0∞ := min δ 1
    have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
    have hδ'ne : δ' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1)
    have hconst : 1 + δ'⁻¹ ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hδ'0.ne'⟩
    have hbound (n : ℕ) : P n {ω | δ ≤ ∑' k, (P n)⁻[(U n k).indicator 1 | 𝓕 n k] ω} ≤
        (1 + δ'⁻¹) * P n {ω | ENNReal.ofReal ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ} := by
      have hsub1 : {ω : Ω n | δ ≤ ∑' k, (P n)⁻[(U n k).indicator 1 | 𝓕 n k] ω} ⊆
          {ω : Ω n | δ' ≤ ∑' k, (P n)⁻[(U n k).indicator 1 | 𝓕 n k] ω} :=
        fun ω hω => le_trans (min_le_left δ 1) hω
      have hsub2 : (⋃ k, U n k) ⊆ {ω : Ω n | ENNReal.ofReal ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ} := by
        intro ω hω
        rw [Set.mem_iUnion] at hω
        obtain ⟨k, hk⟩ := hω
        have hpos : 0 < |M n (k + 1) ω - M n k ω| := lt_trans hε hk
        have hlt : ENNReal.ofReal ε < ‖M n (k + 1) ω - M n k ω‖ₑ := by
          rw [Real.enorm_eq_ofReal_abs]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hk
        exact le_of_lt (lt_of_lt_of_le hlt (le_iSup (fun j => ‖M n (j + 1) ω - M n j ω‖ₑ) k))
      calc
        P n {ω | δ ≤ ∑' k, (P n)⁻[(U n k).indicator 1 | 𝓕 n k] ω}
          ≤ P n {ω | δ' ≤ ∑' k, (P n)⁻[(U n k).indicator 1 | 𝓕 n k] ω} := measure_mono hsub1
        _ ≤ (1 + δ'⁻¹) * P n (⋃ k, U n k) :=
          measure_tsum_condLExp_ge_le_mul_measure_iUnion (hU n) hδ'0 hδ'ne
        _ ≤ (1 + δ'⁻¹) * P n {ω | ENNReal.ofReal ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ} :=
          mul_le_mul_right (measure_mono hsub2) _
    have hlim := hsup (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    have hlim_mul : Tendsto (fun n => (1 + δ'⁻¹) * P n {ω | ENNReal.ofReal ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ})
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hconst)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_mul
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall hbound)
  · intro hcond ε hε
    obtain ⟨r, _, hrpos_enn, hrlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hrpos : 0 < r := ENNReal.ofReal_pos.mp hrpos_enn
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    have hhalf : 0 < η / 2 := ENNReal.half_pos hη.ne'
    have hlim := ENNReal.tendsto_nhds_zero.mp (hcond r hrpos (η / 2) hhalf) (η / 2) hhalf
    filter_upwards [hlim] with n hn
    let U : ℕ → Set (Ω n) := fun k => {ω | r < |M n (k + 1) ω - M n k ω|}
    change P n {ω | η / 2 ≤ ∑' k, (P n)⁻[(U k).indicator 1 | 𝓕 n k] ω} ≤ η / 2 at hn
    have hU : ∀ k, MeasurableSet[𝓕 n (k + 1)] (U k) := fun k => measurableSet_lt_abs_sub (hM n) r k
    have hsub : {ω : Ω n | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ} ⊆ ⋃ k, U k := by
      intro ω hω
      have hlt : ENNReal.ofReal r < ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ := lt_of_lt_of_le hrlt hω
      obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt
      have hk' : ENNReal.ofReal r < ENNReal.ofReal |M n (k + 1) ω - M n k ω| := by
        simpa [Real.enorm_eq_ofReal_abs] using hk
      have hkabs : r < |M n (k + 1) ω - M n k ω| := (ENNReal.ofReal_lt_ofReal_iff'.mp hk').1
      exact Set.mem_iUnion.mpr ⟨k, hkabs⟩
    have hDv : P n (⋃ k, U k) ≤ P n {ω | η / 2 < ∑' k, (P n)⁻[(U k).indicator 1 | 𝓕 n k] ω} + η / 2 := by
      let A : ℕ → Set (Ω n) := fun j => Nat.casesOn j ∅ U
      have hA : ∀ k, MeasurableSet[𝓕 n (k + 1)] (A (k + 1)) := by
        intro k
        exact hU k
      exact measure_iUnion_le_measure_tsum_condLExp_add (P := P n) (𝓕 := 𝓕 n) (A := A) hA (η / 2)
    have hmono : P n {ω : Ω n | η / 2 < ∑' k, (P n)⁻[(U k).indicator 1 | 𝓕 n k] ω} ≤
        P n {ω : Ω n | η / 2 ≤ ∑' k, (P n)⁻[(U k).indicator 1 | 𝓕 n k] ω} :=
      measure_mono (fun ω (hω : η / 2 < ∑' k, (P n)⁻[(U k).indicator 1 | 𝓕 n k] ω) => le_of_lt hω)
    calc
      P n {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}
        ≤ P n (⋃ k, U k) := measure_mono hsub
      _ ≤ P n {ω | η / 2 < ∑' k, (P n)⁻[(U k).indicator 1 | 𝓕 n k] ω} + η / 2 := hDv
      _ ≤ P n {ω | η / 2 ≤ ∑' k, (P n)⁻[(U k).indicator 1 | 𝓕 n k] ω} + η / 2 :=
        add_le_add_left hmono (η / 2)
      _ ≤ η / 2 + η / 2 := add_le_add_left hn (η / 2)
      _ = η := ENNReal.add_halves η

end Kallenberg.Internal.FunctionalConvergence
