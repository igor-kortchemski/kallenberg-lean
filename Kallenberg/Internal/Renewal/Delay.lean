/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.RandomWalk.LadderTimes

/-! # Auxiliary results: renewal measure and delay law

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RenewalBasic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Renewal

/-! ### Renewal measure -/

/-- Check of `Measure.renewalMeasure`: for a law `μ ≠ δ₀` on `[0, ∞)`, the renewal measure is
carried by `[0, ∞)` and finite on bounded sets. -/
theorem renewalMeasure_isBoundedlyFinite {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hne : μ ≠ Measure.dirac 0) : μ.renewalMeasure (Set.Iio 0) = 0 ∧ μ.renewalMeasure.IsBoundedlyFinite := by
  have hIio : μ.renewalMeasure (Set.Iio 0) = 0 := by
    rw [Measure.renewalMeasure, Measure.sum_apply _ measurableSet_Iio]
    simp [convPower_Iio_eq_zero hμ]
  refine ⟨hIio, ⟨fun B hB => ?_⟩⟩
  obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : ℝ)
  let R := max r 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hBR : B ⊆ Metric.closedBall (0 : ℝ) R :=
    hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hsub : B ⊆ Set.Iio (0 : ℝ) ∪ Set.Icc 0 R := by
    intro x hxB
    have hxd : dist x 0 ≤ R := Metric.mem_closedBall.mp (hBR hxB)
    rw [Real.dist_eq, sub_zero] at hxd
    by_cases hx : x < 0
    · exact Or.inl hx
    · exact Or.inr ⟨le_of_not_gt hx, le_trans (le_abs_self x) hxd⟩
  have hq_lt_one := lintegral_exp_neg_lt_one hμ hne
  have hden_pos : 0 < 1 - ∫⁻ x, ENNReal.ofReal (Real.exp (-x)) ∂μ :=
    tsub_pos_iff_lt.mpr hq_lt_one
  calc
    μ.renewalMeasure B ≤ μ.renewalMeasure (Set.Iio (0 : ℝ) ∪ Set.Icc 0 R) :=
      measure_mono hsub
    _ ≤ μ.renewalMeasure (Set.Iio (0 : ℝ)) + μ.renewalMeasure (Set.Icc 0 R) :=
      measure_union_le _ _
    _ = μ.renewalMeasure (Set.Icc 0 R) := by rw [hIio, zero_add]
    _ ≤ ENNReal.ofReal (Real.exp R) *
          (1 - ∫⁻ x, ENNReal.ofReal (Real.exp (-x)) ∂μ)⁻¹ :=
      renewalMeasure_Icc_le hμ hne
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr hden_pos)

/-! ### Equilibrium delay -/

/-- The equilibrium delay is carried by `[0, ∞)`. -/
private lemma equilibriumDelay_apply_Iio (μ : Measure ℝ) :
    μ.equilibriumDelay (Set.Iio 0) = 0 := by
  have hzero : (volume.restrict (Set.Ici (0 : ℝ))).restrict (Set.Iio (0 : ℝ)) = 0 := by
    rw [Measure.restrict_restrict measurableSet_Iio]
    have hdisj : Set.Iio (0 : ℝ) ∩ Set.Ici (0 : ℝ) = ∅ := by
      ext x; simp
    rw [hdisj]
    simp
  rw [Measure.equilibriumDelay, Measure.smul_apply, withDensity_apply _ measurableSet_Iio]
  rw [show (∫⁻ s in Set.Iio (0 : ℝ), μ (Set.Ioi s) ∂volume.restrict (Set.Ici (0 : ℝ)))
      = ∫⁻ s, μ (Set.Ioi s) ∂((volume.restrict (Set.Ici (0 : ℝ))).restrict (Set.Iio (0 : ℝ))) from rfl]
  rw [hzero]
  simp

/-- Value of the equilibrium delay on the intervals `[0, t]`. -/
private lemma equilibriumDelay_apply_Icc (μ : Measure ℝ) (t : ℝ≥0) :
    μ.equilibriumDelay (Set.Icc 0 (t : ℝ)) =
      (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ *
        ∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume := by
  have hsub : Set.Icc (0 : ℝ) (t : ℝ) ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have htrans : Set.Icc (0 : ℝ) (t : ℝ) ∩ Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) (t : ℝ) :=
    Set.inter_eq_left.mpr hsub
  rw [Measure.equilibriumDelay, Measure.smul_apply, withDensity_apply _ measurableSet_Icc]
  congr 1
  rw [show (∫⁻ s in Set.Icc (0 : ℝ) (t : ℝ), μ (Set.Ioi s) ∂volume.restrict (Set.Ici (0 : ℝ)))
      = ∫⁻ s, μ (Set.Ioi s) ∂((volume.restrict (Set.Ici (0 : ℝ))).restrict (Set.Icc 0 (t : ℝ)))
      from rfl]
  rw [Measure.restrict_restrict measurableSet_Icc, htrans]

/-- The equilibrium delay of a law on `[0, ∞)` with mean in `(0, ∞)` is a probability measure. -/
private lemma equilibriumDelay_univ {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ) (hfin : ∫⁻ x, ENNReal.ofReal x ∂μ < ∞) :
    μ.equilibriumDelay Set.univ = 1 := by
  rw [Measure.equilibriumDelay, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ]
  rw [setLIntegral_univ]
  have hint : ∫⁻ s, μ (Set.Ioi s) ∂(volume.restrict (Set.Ici (0 : ℝ))) =
      ∫⁻ x, ENNReal.ofReal x ∂μ := by
    exact lintegral_Ici_measure_Ioi_eq_lintegral_ofReal hμ
  rw [hint]
  change (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ * (∫⁻ x, ENNReal.ofReal x ∂μ) = 1
  exact ENNReal.inv_mul_cancel (ne_of_gt hpos) (ne_of_lt hfin)

/-- The equilibrium delay of a law on `[0, ∞)` with mean in `(0, ∞)` is the unique measure on
`[0, ∞)` with the prescribed values on `[0, t]`. -/
private lemma eq_equilibriumDelay_of_apply_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hfin : ∫⁻ x, ENNReal.ofReal x ∂μ < ∞) {ν : Measure ℝ} (hν0 : ν (Set.Iio 0) = 0)
    (hν : ∀ t : ℝ≥0, ν (Set.Icc 0 (t : ℝ)) =
      (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ *
        ∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) ∂volume) :
    ν = μ.equilibriumDelay := by
  let M := ∫⁻ x, ENNReal.ofReal x ∂μ
  have hM : M⁻¹ * M = 1 := ENNReal.inv_mul_cancel (ne_of_gt hpos) (ne_of_lt hfin)
  have hcomp : ν (Set.Ici (0 : ℝ)) = ν Set.univ := by
    apply measure_eq_measure_of_null_sdiff (Set.subset_univ _)
    have hdiff : Set.univ \ Set.Ici (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
    rw [hdiff]
    exact hν0
  have hunion : (⋃ n : ℕ, Set.Icc (0 : ℝ) (n : ℝ)) = Set.Ici (0 : ℝ) := by
    ext x; constructor
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact hn.1
    · intro hx
      obtain ⟨n, hN⟩ := exists_nat_ge x
      exact Set.mem_iUnion.mpr ⟨n, hx, hN⟩
  have hmono : Monotone (fun n : ℕ => Set.Icc (0 : ℝ) (n : ℝ)) := by
    intro m n hmn x hx
    exact ⟨hx.1, le_trans hx.2 (by exact_mod_cast hmn)⟩
  have htend_measure : Tendsto (fun n : ℕ => ν (Set.Icc (0 : ℝ) (n : ℝ))) atTop
      (𝓝 (ν (Set.Ici (0 : ℝ)))) := by
    have := tendsto_measure_iUnion_atTop (μ := ν) hmono
    rwa [hunion] at this
  have hmono_int : Monotone (fun n : ℕ =>
      ∫⁻ s in Set.Icc (0 : ℝ) (n : ℝ), μ (Set.Ioi s) ∂volume) := by
    intro m n hmn
    change ∫⁻ s in Set.Icc (0 : ℝ) (m : ℝ), μ (Set.Ioi s) ∂volume ≤
      ∫⁻ s in Set.Icc (0 : ℝ) (n : ℝ), μ (Set.Ioi s) ∂volume
    rw [← lintegral_indicator measurableSet_Icc (μ := volume) (f := fun s => μ (Set.Ioi s)),
        ← lintegral_indicator measurableSet_Icc (μ := volume) (f := fun s => μ (Set.Ioi s))]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) (m : ℝ)
    · have hx' : x ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
        ⟨hx.1, le_trans hx.2 (by exact_mod_cast hmn)⟩
      simp [hx, hx']
    · simp [hx]
  have hsup_eq : (⨆ n : ℕ, ∫⁻ s in Set.Icc (0 : ℝ) (n : ℝ), μ (Set.Ioi s) ∂volume) = M :=
    tendsto_nhds_unique (tendsto_atTop_iSup hmono_int) (tendsto_lintegral_Icc_measure_Ioi hμ)
  have hmono_rhs : Monotone (fun n : ℕ => M⁻¹ *
      ∫⁻ s in Set.Icc (0 : ℝ) (n : ℝ), μ (Set.Ioi s) ∂volume) :=
    fun m n hmn => mul_le_mul_of_nonneg_left (hmono_int hmn) zero_le
  have htend_rhs : Tendsto (fun n : ℕ => M⁻¹ *
      ∫⁻ s in Set.Icc (0 : ℝ) (n : ℝ), μ (Set.Ioi s) ∂volume) atTop (𝓝 (M⁻¹ * M)) := by
    have h := tendsto_atTop_iSup hmono_rhs
    rwa [← ENNReal.mul_iSup, hsup_eq] at h
  have htend_lhs : Tendsto (fun n : ℕ => ν (Set.Icc (0 : ℝ) (n : ℝ))) atTop (𝓝 (M⁻¹ * M)) := by
    apply htend_rhs.congr'
    filter_upwards with n
    let t : ℝ≥0 := ⟨n, Nat.cast_nonneg n⟩
    have ht : (t : ℝ) = (n : ℝ) := rfl
    have hn := hν t
    rw [ht] at hn
    simpa [M] using hn.symm
  have hν_univ : ν Set.univ = 1 := by
    have hval : ν (Set.Ici (0 : ℝ)) = M⁻¹ * M := tendsto_nhds_unique htend_measure htend_lhs
    rw [← hcomp, hval, hM]
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  apply Measure.ext_of_Iic ν μ.equilibriumDelay
  intro a
  have he_Iio := equilibriumDelay_apply_Iio μ
  by_cases ha : a < 0
  · have hsub : Set.Iic a ⊆ Set.Iio (0 : ℝ) := fun x hx => lt_of_le_of_lt hx ha
    rw [measure_mono_null hsub hν0, measure_mono_null hsub he_Iio]
  · have ha0 : 0 ≤ a := le_of_not_gt ha
    let t : ℝ≥0 := ⟨a, ha0⟩
    have ht : (t : ℝ) = a := rfl
    have hunion : Set.Iic a = Set.Iio (0 : ℝ) ∪ Set.Icc 0 a := by
      ext x; constructor
      · intro hx
        rcases lt_or_ge x 0 with hlt | hge
        · exact Or.inl hlt
        · exact Or.inr ⟨hge, hx⟩
      · rintro (hlt | hx)
        · exact le_of_lt (lt_of_lt_of_le hlt ha0)
        · exact hx.2
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Icc 0 a) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact not_lt.mpr hx2.1 hx1
    have hνIic : ν (Set.Iic a) = ν (Set.Icc 0 a) := by
      rw [hunion, measure_union hdisj measurableSet_Icc, hν0, zero_add]
    have heIic : μ.equilibriumDelay (Set.Iic a) = μ.equilibriumDelay (Set.Icc 0 a) := by
      rw [hunion, measure_union hdisj measurableSet_Icc, he_Iio, zero_add]
    rw [hνIic, heIic, ← ht, equilibriumDelay_apply_Icc μ t]
    simpa [M] using hν t

/-- Check of `Measure.equilibriumDelay`: for a law `μ` on `[0, ∞)` with mean `m ∈ (0, ∞)`, it is a
law on `[0, ∞)`, and it is the only measure `ν` on `[0, ∞)` with `ν [0, t] = m⁻¹ ∫_0^t μ (s, ∞) ds`
for all `t ≥ 0`. -/
theorem equilibriumDelay_spec {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ) (hfin : ∫⁻ x, ENNReal.ofReal x ∂μ < ∞) :
    IsProbabilityMeasure μ.equilibriumDelay ∧ μ.equilibriumDelay (Set.Iio 0) = 0 ∧
      ∀ ν : Measure ℝ, ν (Set.Iio 0) = 0 →
        ((∀ t : ℝ≥0, ν (Set.Icc 0 (t : ℝ)) =
          (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ * ∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s)) ↔ ν = μ.equilibriumDelay) := by
  refine ⟨⟨equilibriumDelay_univ hμ hpos hfin⟩, equilibriumDelay_apply_Iio μ, fun ν hν0 => ?_⟩
  constructor
  · intro hν
    exact eq_equilibriumDelay_of_apply_Icc hμ hpos hfin hν0 hν
  · rintro rfl
    exact equilibriumDelay_apply_Icc μ

/-! ### Strict ascending ladder height of a walk with nonnegative steps -/

/-- The partial sum `w 0 + ⋯ + w (n - 1)` of a sequence of increments. -/
private def walkSum (n : ℕ) (w : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range n, w k

private lemma walkSum_zero (w : ℕ → ℝ) : walkSum 0 w = 0 := by
  simp [walkSum]

private lemma walkSum_succ (n : ℕ) (w : ℕ → ℝ) : walkSum (n + 1) w = walkSum n w + w n := by
  simp [walkSum, Finset.sum_range_succ]

private lemma measurable_walkSum (n : ℕ) : Measurable (walkSum n) := by
  unfold walkSum
  exact Finset.measurable_sum _ (fun k _ => measurable_pi_apply k)

/-- On the product space of a probability law on `[0, ∞)`, all coordinates are almost surely
nonnegative. -/
private lemma ae_nonneg_coord {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
    ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => μ), ∀ k : ℕ, 0 ≤ w k := by
  rw [MeasureTheory.ae_all_iff]
  intro k
  have hpre' : (Measure.infinitePi fun _ : ℕ => μ)
      ((fun w : ℕ → ℝ => w k) ⁻¹' Set.Iio 0) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply k) measurableSet_Iio]
    rw [Measure.infinitePi_map_eval (fun _ : ℕ => μ) k]
    exact hμ
  have hpre : (Measure.infinitePi fun _ : ℕ => μ)
      ((fun w : ℕ → ℝ => w k) ⁻¹' Set.Iio 0) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply k) measurableSet_Iio]
    rw [Measure.infinitePi_map_eval (fun _ : ℕ => μ) k]
    exact hμ
  rw [MeasureTheory.ae_iff]
  have hset : {w : ℕ → ℝ | ¬ 0 ≤ w k} =
      (fun w : ℕ → ℝ => w k) ⁻¹' Set.Iio 0 := by ext w; simp
  rw [hset]
  exact hpre

/-- For nonnegative increments, the first strict ascending ladder time is `n ≥ 1` iff the first
`n - 1` increments vanish and the `n`-th increment is positive. -/
private lemma strictAscTime_eq_nat_iff {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) {n : ℕ} (hn : 0 < n) :
    strictAscTime walkSum 1 w = (n : ℕ∞) ↔
      (∀ j < n - 1, w j = 0) ∧ 0 < w (n - 1) := by
  change ladderTime (· < ·) (fun k => walkSum k w) 1 = (n : ℕ∞) ↔ _
  rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· < ·) (fun k => walkSum k w) n]
  have hz : walkSum 0 w = 0 := walkSum_zero w
  simp only [hz]
  constructor
  · rintro ⟨_, hposn, hle⟩
    have hsum0 : ∀ i, i < n → walkSum i w = 0 := by
      intro i hi
      by_cases hi0 : i = 0
      · subst i
        exact hz
      · have hnot : ¬ 0 < walkSum i w := hle i (Nat.pos_of_ne_zero hi0) hi
        have hge : 0 ≤ walkSum i w := by
          unfold walkSum
          exact Finset.sum_nonneg (fun k _ => hw k)
        exact le_antisymm (le_of_not_gt hnot) hge
    have hn1 : n - 1 < n := Nat.sub_one_lt (ne_of_gt hn)
    have hzero : ∀ j < n - 1, w j = 0 := by
      intro j hj
      have h1 : walkSum (j + 1) w = 0 := hsum0 (j + 1) (by omega)
      have h0 : walkSum j w = 0 := hsum0 j (by omega)
      have hsucc := walkSum_succ j w
      rw [h0, zero_add] at hsucc
      exact hsucc.symm.trans h1
    have hwn : 0 < w (n - 1) := by
      have h0 : walkSum (n - 1) w = 0 := hsum0 (n - 1) hn1
      have hne : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt hn)
      have hsucc := walkSum_succ (n - 1) w
      rw [h0, zero_add, hne] at hsucc
      rwa [hsucc] at hposn
    exact ⟨hzero, hwn⟩
  · rintro ⟨hzero, hwpos⟩
    have hsum0 : ∀ i, i < n → walkSum i w = 0 := by
      intro i hi
      unfold walkSum
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      exact hzero j (by omega)
    have hsum_n : walkSum n w = w (n - 1) := by
      have h0 : walkSum (n - 1) w = 0 := hsum0 (n - 1) (Nat.sub_one_lt (ne_of_gt hn))
      have hne : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt hn)
      have hsucc := walkSum_succ (n - 1) w
      rw [h0, zero_add, hne] at hsucc
      exact hsucc
    refine ⟨hn, ?_, ?_⟩
    · rw [hsum_n]
      exact hwpos
    · intro i _ hin
      rw [hsum0 i hin]
      exact lt_irrefl 0

/-- The first strict ascending ladder time is never `0`. -/
private lemma strictAscTime_ne_zero (w : ℕ → ℝ) :
    strictAscTime walkSum 1 w ≠ (0 : ℕ∞) := by
  change ladderTime (· < ·) (fun k => walkSum k w) 1 ≠ (0 : ℕ∞)
  intro h
  have h' := (Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· < ·) (fun k => walkSum k w) 0).1 h
  exact absurd h'.1 (lt_irrefl 0)

/-- For a finite set of indices, the set of sequences whose partial sums at those indices are
nonpositive is measurable. -/
private lemma measurableSet_forall_finset_sum_le (s : Finset ℕ) :
    MeasurableSet {w : ℕ → ℝ | ∀ i ∈ s, walkSum i w ≤ 0} := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hset : {w : ℕ → ℝ | ∀ i ∈ insert a s, walkSum i w ≤ 0} =
        {w | walkSum a w ≤ 0} ∩ {w | ∀ i ∈ s, walkSum i w ≤ 0} := by
      ext w
      simp
    rw [hset]
    exact (measurableSet_le (measurable_walkSum a) measurable_const).inter ih

/-- The level sets of the first strict ascending ladder time are measurable. -/
private lemma measurableSet_strictAscTime_eq (n : ℕ) :
    MeasurableSet {w : ℕ → ℝ | strictAscTime walkSum 1 w = (n : ℕ∞)} := by
  by_cases hn : n = 0
  · subst n
    have hset : {w : ℕ → ℝ | strictAscTime walkSum 1 w = ((0 : ℕ) : ℕ∞)} = ∅ := by
      ext w
      simp [strictAscTime_ne_zero]
    rw [hset]
    exact MeasurableSet.empty
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let s := (Finset.range n).filter (fun i => 0 < i)
    have hset : {w : ℕ → ℝ | strictAscTime walkSum 1 w = (n : ℕ∞)} =
        {w | 0 < walkSum n w} ∩ {w | ∀ i ∈ s, walkSum i w ≤ 0} := by
      ext w
      change ladderTime (· < ·) (fun k => walkSum k w) 1 = (n : ℕ∞) ↔ _
      rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· < ·) (fun k => walkSum k w) n]
      have hz : walkSum 0 w = 0 := walkSum_zero w
      constructor
      · rintro ⟨_, hposn, hle⟩
        refine ⟨?_, ?_⟩
        · rw [hz] at hposn
          exact hposn
        · change ∀ i ∈ s, walkSum i w ≤ 0
          intro i hi
          simp only [s, Finset.mem_filter, Finset.mem_range] at hi
          exact le_of_not_gt (hle i hi.2 hi.1)
      · rintro ⟨hposn, hle⟩
        refine ⟨hnpos, ?_, ?_⟩
        · rw [hz]
          exact hposn
        · intro i hi0 hin
          have hi : i ∈ s := by simp [s, Finset.mem_filter, Finset.mem_range, hi0, hin]
          have hle_i : walkSum i w ≤ 0 := hle i hi
          rw [hz]
          exact not_lt.mpr hle_i
    rw [hset]
    exact (measurableSet_lt measurable_const (measurable_walkSum n)).inter
      (measurableSet_forall_finset_sum_le s)

/-- If the first `n - 1` increments vanish and the `n`-th is positive, then the first strict
ascending ladder time is `n` and the partial sum at time `n` equals the `n`-th increment. -/
private lemma strictAscTime_eq_nat_of_prefix {w : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hzero : ∀ j < n - 1, w j = 0) (hwpos : 0 < w (n - 1)) :
    strictAscTime walkSum 1 w = (n : ℕ∞) ∧ walkSum n w = w (n - 1) := by
  have hsum0 : ∀ i, i < n → walkSum i w = 0 := by
    intro i hi
    unfold walkSum
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    exact hzero j (by omega)
  have hsum_n : walkSum n w = w (n - 1) := by
    have h0 : walkSum (n - 1) w = 0 := hsum0 (n - 1) (Nat.sub_one_lt (ne_of_gt hn))
    have hne : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt hn)
    have hsucc := walkSum_succ (n - 1) w
    rw [h0, zero_add, hne] at hsucc
    exact hsucc
  refine ⟨?_, hsum_n⟩
  change ladderTime (· < ·) (fun k => walkSum k w) 1 = (n : ℕ∞)
  rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· < ·) (fun k => walkSum k w) n]
  refine ⟨hn, ?_, ?_⟩
  · rw [walkSum_zero, hsum_n]
    exact hwpos
  · intro i _ hin
    rw [walkSum_zero, hsum0 i hin]
    exact lt_irrefl 0

/-- The event that the first strict ascending ladder time is finite. -/
private lemma measurableSet_strictAscTime_lt_top :
    MeasurableSet {w : ℕ → ℝ | strictAscTime walkSum 1 w < ⊤} := by
  have hset : {w : ℕ → ℝ | strictAscTime walkSum 1 w < ⊤} =
      ⋃ n : ℕ, {w | strictAscTime walkSum 1 w = (n : ℕ∞)} := by
    ext w
    constructor
    · intro hw
      have hne : strictAscTime walkSum 1 w ≠ ⊤ := ne_top_of_lt hw
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      simpa using hn.symm
    · intro hw
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw
      have hτn : strictAscTime walkSum 1 w = (n : ℕ∞) := by simpa using hn
      change strictAscTime walkSum 1 w < ⊤
      rw [hτn]
      exact ENat.natCast_lt_top n
  rw [hset]
  exact MeasurableSet.iUnion (fun n => measurableSet_strictAscTime_eq n)

/-- The value of the first strict ascending ladder height, with value `0` when the ladder time is
infinite. -/
private noncomputable def ladderValue (w : ℕ → ℝ) : ℝ :=
  if strictAscTime walkSum 1 w < ⊤ then walkSum (strictAscTime walkSum 1 w).toNat w else 0

/-- On the event where the ladder time is finite, `stoppedValue` is `ladderValue`. -/
private lemma stoppedValue_eq_ladderValue (w : ℕ → ℝ)
    (hw : strictAscTime walkSum 1 w < ⊤) :
    stoppedValue walkSum (strictAscTime walkSum 1) w = ladderValue w := by
  have hne : strictAscTime walkSum 1 w ≠ ⊤ := ne_top_of_lt hw
  have hcoe : ((strictAscTime walkSum 1 w).toNat : ℕ∞) = strictAscTime walkSum 1 w :=
    ENat.natCast_toNat hne
  rw [ladderValue]
  simp only [hw, ite_true]
  unfold stoppedValue
  rw [← hcoe]
  simp [WithTop.untopA]

/-- The ladder height, extended by `0` at an infinite ladder time, is measurable. -/
private lemma measurable_ladderValue : Measurable ladderValue := by
  apply measurable_of_Iio
  intro r
  have hset : ladderValue ⁻¹' Set.Iio r =
      (if (0 : ℝ) < r then {w | strictAscTime walkSum 1 w = ⊤} else ∅) ∪
        ⋃ n : ℕ, {w : ℕ → ℝ | strictAscTime walkSum 1 w = (n : ℕ∞)} ∩
          {w | walkSum n w < r} := by
    ext w
    by_cases htop : strictAscTime walkSum 1 w = ⊤
    · have hnot : ¬ strictAscTime walkSum 1 w < ⊤ := by rw [htop]; exact not_lt.mpr le_rfl
      have hunion_false : w ∉ ⋃ n : ℕ, {w : ℕ → ℝ | strictAscTime walkSum 1 w = (n : ℕ∞)} ∩
          {w | walkSum n w < r} := by
        intro hmem
        obtain ⟨n, hn, _⟩ := Set.mem_iUnion.mp hmem
        have hτn : strictAscTime walkSum 1 w = (n : ℕ∞) := by simpa using hn
        rw [htop] at hτn
        exact ENat.natCast_ne_top n hτn.symm
      rw [Set.mem_preimage, Set.mem_Iio, ladderValue, ite_eq_right hnot, Set.mem_union]
      by_cases hr : (0 : ℝ) < r <;> simp [hr, htop, hunion_false]
    · have hlt : strictAscTime walkSum 1 w < ⊤ := WithTop.lt_top_iff_ne_top.mpr htop
      have hcoe : ((strictAscTime walkSum 1 w).toNat : ℕ∞) = strictAscTime walkSum 1 w :=
        ENat.natCast_toNat htop
      have hfirst : w ∉ (if (0 : ℝ) < r then {w | strictAscTime walkSum 1 w = ⊤} else ∅) := by
        by_cases hr : (0 : ℝ) < r <;> simp [hr, htop]
      rw [Set.mem_preimage, Set.mem_Iio, ladderValue, ite_eq_left hlt, Set.mem_union]
      constructor
      · intro hmem
        refine Or.inr ?_
        refine Set.mem_iUnion.mpr ⟨(strictAscTime walkSum 1 w).toNat, ?_, ?_⟩
        · change strictAscTime walkSum 1 w = ((strictAscTime walkSum 1 w).toNat : ℕ∞)
          exact hcoe.symm
        · simpa [ENat.toNat_natCast] using hmem
      · intro hmem
        rcases hmem with hcont | hunion
        · exact absurd hcont hfirst
        · obtain ⟨n, hn, hmem⟩ := Set.mem_iUnion.mp hunion
          have hτn : strictAscTime walkSum 1 w = (n : ℕ∞) := by simpa using hn
          have hn_eq : (strictAscTime walkSum 1 w).toNat = n := by
            rw [hτn, ENat.toNat_natCast]
          simpa [hn_eq] using hmem
  have htop_meas : MeasurableSet {w : ℕ → ℝ | strictAscTime walkSum 1 w = ⊤} := by
    have hset_top : {w : ℕ → ℝ | strictAscTime walkSum 1 w = ⊤} =
        {w : ℕ → ℝ | strictAscTime walkSum 1 w < ⊤}ᶜ := by
      ext w
      constructor
      · intro hw
        have : ¬ strictAscTime walkSum 1 w < ⊤ := by rw [hw]; exact not_lt.mpr le_rfl
        simpa using this
      · intro hw
        have hnot : ¬ strictAscTime walkSum 1 w < ⊤ := by simpa using hw
        exact le_antisymm le_top (le_of_not_gt hnot)
    rw [hset_top]
    exact measurableSet_strictAscTime_lt_top.compl
  rw [hset]
  apply MeasurableSet.union
  · by_cases hr : (0 : ℝ) < r
    · simp only [hr, ite_true]
      exact htop_meas
    · simp only [hr, ite_false]
      exact MeasurableSet.empty
  · exact MeasurableSet.iUnion fun n =>
      (measurableSet_strictAscTime_eq n).inter
        (measurableSet_lt (measurable_walkSum n) measurable_const)

/-- Measure of the event that the ladder time is `n ≥ 1` and the partial sum at time `n` lies in
`B`. -/
private lemma measure_strictAscTime_eq_inter {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) {n : ℕ} (hn : 0 < n) {B : Set ℝ} (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : ℕ => μ)
      {w : ℕ → ℝ | strictAscTime walkSum 1 w = (n : ℕ∞) ∧ walkSum n w ∈ B}
    = (μ {0}) ^ (n - 1) * μ (B ∩ Set.Ioi 0) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => μ
  let Z : Set (ℕ → ℝ) := {w | ∀ k, 0 ≤ w k}
  have hZae : ∀ᵐ w ∂P, w ∈ Z := by
    filter_upwards [ae_nonneg_coord hμ] with w hw
    exact hw
  have hZc : P {w : ℕ → ℝ | w ∉ Z} = 0 := MeasureTheory.ae_iff.mp hZae
  let A : Set (ℕ → ℝ) :=
    {w | strictAscTime walkSum 1 w = (n : ℕ∞) ∧ walkSum n w ∈ B}
  let C : Set (ℕ → ℝ) :=
    {w | (∀ j < n - 1, w j = 0) ∧ w (n - 1) ∈ B ∩ Set.Ioi 0}
  have hC_sub_A : C ⊆ A := by
    intro w hw
    obtain ⟨hzero, hwB⟩ := hw
    have hwpos : 0 < w (n - 1) := hwB.2
    obtain ⟨hτ, hsum⟩ := strictAscTime_eq_nat_of_prefix hn hzero hwpos
    exact ⟨hτ, by rw [hsum]; exact hwB.1⟩
  have hA_diff_sub : A \ C ⊆ {w : ℕ → ℝ | w ∉ Z} := by
    intro w hw
    rw [Set.mem_sdiff] at hw
    by_contra hnot
    have hwZ : w ∈ Z := by simpa using hnot
    obtain ⟨hτn, hBsum⟩ := hw.1
    obtain ⟨hzero, hwpos⟩ := (strictAscTime_eq_nat_iff hwZ hn).mp hτn
    have hsum_eq : walkSum n w = w (n - 1) :=
      (strictAscTime_eq_nat_of_prefix hn hzero hwpos).2
    have hwB : w (n - 1) ∈ B ∩ Set.Ioi 0 := ⟨by rwa [hsum_eq] at hBsum, hwpos⟩
    exact hw.2 ⟨hzero, hwB⟩
  have hAC : P A = P C := by
    symm
    apply measure_eq_measure_of_null_sdiff hC_sub_A
    exact measure_mono_null hA_diff_sub hZc
  let t : ℕ → Set ℝ := fun i => if i = n - 1 then B ∩ Set.Ioi 0 else {0}
  have hC : C = (↑(Finset.range n) : Set ℕ).pi t := by
    ext w
    constructor
    · rintro ⟨hzero, hwB⟩ i hi
      rw [Finset.mem_coe, Finset.mem_range] at hi
      by_cases hin : i = n - 1
      · subst i
        simpa [t] using hwB
      · have hilt : i < n - 1 := by omega
        simp [t, hin, hzero i hilt]
    · intro h
      constructor
      · intro j hj
        have hmem : w j ∈ t j :=
          h j (by rw [Finset.mem_coe, Finset.mem_range]; omega)
        have hne : j ≠ n - 1 := by omega
        simpa [t, hne] using hmem
      · have hmem : w (n - 1) ∈ t (n - 1) :=
          h (n - 1) (by rw [Finset.mem_coe, Finset.mem_range]; omega)
        simpa [t] using hmem
  have ht_meas : ∀ i ∈ Finset.range n, MeasurableSet (t i) := by
    intro i _
    by_cases hin : i = n - 1
    · simp [t, hin, hB.inter measurableSet_Ioi]
    · simp [t, hin]
  have hPC : P C = ∏ i ∈ Finset.range n, μ (t i) := by
    rw [hC]
    exact Measure.infinitePi_pi (fun _ : ℕ => μ) (s := Finset.range n) (t := t) ht_meas
  have hprod : (∏ i ∈ Finset.range n, μ (t i)) =
      (μ {0}) ^ (n - 1) * μ (B ∩ Set.Ioi 0) := by
    have hn1 : 1 ≤ n := Nat.succ_le_of_lt hn
    conv_lhs => rw [← Nat.sub_add_cancel hn1]
    rw [Finset.prod_range_succ]
    have hleft : (∏ i ∈ Finset.range (n - 1), μ (t i)) = (μ {0}) ^ (n - 1) := by
      calc
        (∏ i ∈ Finset.range (n - 1), μ (t i)) =
            ∏ _i ∈ Finset.range (n - 1), μ ({0} : Set ℝ) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          have hne : i ≠ n - 1 := by omega
          simp [t, hne]
        _ = (μ {0}) ^ (n - 1) := by simp [Finset.prod_const]
    rw [hleft]
    have htlast : t (n - 1) = B ∩ Set.Ioi 0 := by simp [t]
    rw [htlast]
  have hPA : P A = (μ {0}) ^ (n - 1) * μ (B ∩ Set.Ioi 0) := by
    rw [hAC, hPC, hprod]
  exact hPA

/-- For a probability law `μ` on `[0, ∞)`, the ladder height law is `(1 - μ {0})⁻¹` times the
restriction of `μ` to `(0, ∞)`. -/
private lemma ladderHeightLaw_eq_smul_restrict {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) :
    μ.ladderHeightLaw = (1 - μ {0})⁻¹ • μ.restrict (Set.Ioi 0) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => μ
  let s : Set (ℕ → ℝ) := {w | strictAscTime walkSum 1 w < ⊤}
  have hs_meas : MeasurableSet s := measurableSet_strictAscTime_lt_top
  have hg_meas : Measurable ladderValue := measurable_ladderValue
  have hg_ae : stoppedValue walkSum (strictAscTime walkSum 1) =ᵐ[P.restrict s] ladderValue := by
    filter_upwards [MeasureTheory.ae_restrict_mem hs_meas] with w hw
    exact stoppedValue_eq_ladderValue w hw
  have hlaw : μ.ladderHeightLaw = (P.restrict s).map ladderValue := by
    rw [Measure.ladderHeightLaw]
    change (P.restrict s).map (stoppedValue walkSum (strictAscTime walkSum 1)) = _
    rw [Measure.map_congr hg_ae]
  apply Measure.ext
  intro B hB
  rw [hlaw, Measure.map_apply hg_meas hB, Measure.restrict_apply (hg_meas hB)]
  have hpre_eq : ladderValue ⁻¹' B ∩ s =
      ⋃ n : ℕ, {w : ℕ → ℝ | strictAscTime walkSum 1 w = (n : ℕ∞) ∧ walkSum n w ∈ B} := by
    ext w
    constructor
    · rintro ⟨hval, hwlt⟩
      have hwlt' : strictAscTime walkSum 1 w < ⊤ := by simpa [s] using hwlt
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hwlt')
      have hτn : strictAscTime walkSum 1 w = (n : ℕ∞) := hn.symm
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      have htoNat : (strictAscTime walkSum 1 w).toNat = n := by rw [hτn, ENat.toNat_natCast]
      have hsum_mem : walkSum n w ∈ B := by
        have hlv : ladderValue w = walkSum n w := by
          simp [ladderValue, hwlt', htoNat]
        have hval' : ladderValue w ∈ B := hval
        rwa [hlv] at hval'
      exact ⟨hτn, hsum_mem⟩
    · intro hw
      obtain ⟨n, hτn, hBsum⟩ := Set.mem_iUnion.mp hw
      have hlt : strictAscTime walkSum 1 w < ⊤ := by
        rw [hτn]
        exact ENat.natCast_lt_top n
      have htoNat : (strictAscTime walkSum 1 w).toNat = n := by rw [hτn, ENat.toNat_natCast]
      exact ⟨by simp [ladderValue, hlt, htoNat, hBsum], hlt⟩
  rw [hpre_eq]
  have hdisj : Pairwise (Function.onFun Disjoint (fun n : ℕ =>
      {w : ℕ → ℝ | strictAscTime walkSum 1 w = (n : ℕ∞) ∧ walkSum n w ∈ B})) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro w hwm hwn
    have hcast : (m : ℕ∞) = (n : ℕ∞) := hwm.1.symm.trans hwn.1
    exact hmn (Nat.cast_injective hcast)
  have hmeas : ∀ n : ℕ, MeasurableSet
      {w : ℕ → ℝ | strictAscTime walkSum 1 w = (n : ℕ∞) ∧ walkSum n w ∈ B} :=
    fun n => (measurableSet_strictAscTime_eq n).inter ((measurable_walkSum n) hB)
  rw [measure_iUnion hdisj hmeas]
  have hzero : (Measure.infinitePi fun _ : ℕ => μ)
      {w : ℕ → ℝ | strictAscTime walkSum 1 w = ((0 : ℕ) : ℕ∞) ∧ walkSum 0 w ∈ B} = 0 := by
    have hsub : {w : ℕ → ℝ | strictAscTime walkSum 1 w = ((0 : ℕ) : ℕ∞) ∧ walkSum 0 w ∈ B} ⊆
        {w | strictAscTime walkSum 1 w = (0 : ℕ∞)} := fun w hw => hw.1
    refine measure_mono_null hsub ?_
    have hset : {w : ℕ → ℝ | strictAscTime walkSum 1 w = (0 : ℕ∞)} = ∅ := by
      ext w
      simp [strictAscTime_ne_zero]
    rw [hset]
    simp
  have htsum : (∑' n : ℕ, (Measure.infinitePi fun _ : ℕ => μ)
      {w : ℕ → ℝ | strictAscTime walkSum 1 w = (n : ℕ∞) ∧ walkSum n w ∈ B}) =
      ∑' n : ℕ, (μ {0}) ^ n * μ (B ∩ Set.Ioi 0) := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    rw [hzero, zero_add]
    apply tsum_congr
    intro n
    have h := measure_strictAscTime_eq_inter hμ (Nat.succ_pos n) hB
    simpa using h
  rw [htsum, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [Measure.smul_apply, Measure.restrict_apply hB]
  rfl

/-- An algebraic identity in `[0, ∞]`: multiplying a mean and a tail integral by a positive finite
scalar does not change the normalized tail density. -/
private lemma inv_mul_mul_eq {c M I : ENNReal} (hc0 : c ≠ 0) (hcT : c ≠ ⊤) :
    (c * M)⁻¹ * (c * I) = M⁻¹ * I := by
  by_cases hM0 : M = 0
  · subst M
    by_cases hI0 : I = 0
    · simp [hI0]
    · have hcI : c * I ≠ 0 := mul_ne_zero hc0 hI0
      rw [mul_zero, ENNReal.inv_zero, ENNReal.top_mul hcI, ENNReal.top_mul hI0]
  · by_cases hMT : M = ⊤
    · subst M
      have hcM : c * ⊤ = ⊤ := ENNReal.mul_top hc0
      simp [hcM]
    · have hinv : (c * M)⁻¹ = c⁻¹ * M⁻¹ := ENNReal.mul_inv (Or.inl hc0) (Or.inr hM0)
      rw [hinv]
      calc
        (c⁻¹ * M⁻¹) * (c * I) = (c⁻¹ * c) * (M⁻¹ * I) := by ring
        _ = M⁻¹ * I := by rw [ENNReal.inv_mul_cancel hc0 hcT, one_mul]

/-- Rescaling a measure by a positive finite scalar leaves its equilibrium delay unchanged. -/
private lemma equilibriumDelay_smul {ν : Measure ℝ} {c : ENNReal} (hc0 : c ≠ 0) (hcT : c ≠ ⊤) :
    (c • ν).equilibriumDelay = ν.equilibriumDelay := by
  ext B hB
  have htail_meas : Measurable (fun s : ℝ => ν (Set.Ioi s)) := measurable_measure_Ioi ν
  rw [Measure.equilibriumDelay, Measure.equilibriumDelay, Measure.smul_apply, Measure.smul_apply]
  rw [withDensity_apply _ hB, withDensity_apply _ hB]
  have hmean : ∫⁻ x, ENNReal.ofReal x ∂(c • ν) = c * ∫⁻ x, ENNReal.ofReal x ∂ν := by
    rw [lintegral_smul_measure]
    rfl
  have htail : ∀ s : ℝ, (c • ν) (Set.Ioi s) = c * ν (Set.Ioi s) := by
    intro s
    rw [Measure.smul_apply]
    rfl
  have hintegral : ∫⁻ s in B, (c • ν) (Set.Ioi s) ∂volume.restrict (Set.Ici (0 : ℝ)) =
      c * ∫⁻ s in B, ν (Set.Ioi s) ∂volume.restrict (Set.Ici (0 : ℝ)) := by
    simp_rw [htail]
    rw [lintegral_const_mul _ htail_meas]
  rw [hmean, hintegral]
  exact inv_mul_mul_eq hc0 hcT

/-- Removing the atom at `0` does not change the mean of a law on `[0, ∞)`. -/
private lemma lintegral_restrict_Ioi_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) :
    ∫⁻ x, ENNReal.ofReal x ∂(μ.restrict (Set.Ioi 0)) = ∫⁻ x, ENNReal.ofReal x ∂μ := by
  have hae_nonneg : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [MeasureTheory.ae_iff]
    have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
    rw [hset]
    exact hμ
  have hae : (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => ENNReal.ofReal x) =ᵐ[μ]
      fun x => ENNReal.ofReal x := by
    filter_upwards [hae_nonneg] with x hx
    by_cases hpos : 0 < x
    · simp [hpos]
    · have hx0 : x = 0 := le_antisymm (le_of_not_gt hpos) hx
      simp [hx0]
  rw [← lintegral_indicator measurableSet_Ioi (fun x : ℝ => ENNReal.ofReal x)]
  exact lintegral_congr_ae hae

/-- Removing the atom at `0` does not change the equilibrium delay of a law on `[0, ∞)`. -/
private lemma equilibriumDelay_restrict_Ioi0 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) :
    (μ.restrict (Set.Ioi 0)).equilibriumDelay = μ.equilibriumDelay := by
  have hmean := lintegral_restrict_Ioi_eq hμ
  have htail_eq : ∀ s ∈ Set.Ici (0 : ℝ),
      (μ.restrict (Set.Ioi 0)) (Set.Ioi s) = μ (Set.Ioi s) := by
    intro s hs
    rw [Measure.restrict_apply' measurableSet_Ioi]
    have hsub : Set.Ioi s ⊆ Set.Ioi (0 : ℝ) := fun x hx => lt_of_le_of_lt hs hx
    rw [Set.inter_eq_left.mpr hsub]
  have hwd : (volume.restrict (Set.Ici (0 : ℝ))).withDensity
        (fun s => (μ.restrict (Set.Ioi 0)) (Set.Ioi s)) =
      (volume.restrict (Set.Ici (0 : ℝ))).withDensity (fun s => μ (Set.Ioi s)) := by
    apply withDensity_congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
    exact htail_eq s hs
  rw [Measure.equilibriumDelay, Measure.equilibriumDelay, hmean, hwd]

/-- If the mean is `0` and all tails on `[0, ∞)` vanish, the equilibrium delay is the zero measure.
-/
private lemma equilibriumDelay_eq_zero_of_tail_zero {μ : Measure ℝ}
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ = 0)
    (htail : ∀ s ∈ Set.Ici (0 : ℝ), μ (Set.Ioi s) = 0) :
    μ.equilibriumDelay = 0 := by
  ext B hB
  have hmeas_tail : Measurable (fun s : ℝ => μ (Set.Ioi s)) := measurable_measure_Ioi μ
  rw [Measure.equilibriumDelay, Measure.smul_apply, withDensity_apply _ hB]
  have hzero_int : ∫⁻ s in B, μ (Set.Ioi s) ∂volume.restrict (Set.Ici (0 : ℝ)) = 0 := by
    rw [show (∫⁻ s in B, μ (Set.Ioi s) ∂volume.restrict (Set.Ici (0 : ℝ)))
        = ∫⁻ s, μ (Set.Ioi s) ∂((volume.restrict (Set.Ici (0 : ℝ))).restrict B) from rfl]
    rw [Measure.restrict_restrict hB]
    rw [lintegral_eq_zero_iff' hmeas_tail.aemeasurable]
    filter_upwards [MeasureTheory.ae_restrict_mem (hB.inter measurableSet_Ici)] with s hs
    exact htail s hs.2
  rw [hmean, hzero_int]
  simp

/-- The equilibrium delay of the zero measure is zero. -/
private lemma equilibriumDelay_zero : (0 : Measure ℝ).equilibriumDelay = 0 := by
  apply equilibriumDelay_eq_zero_of_tail_zero
  · simp
  · intro s _
    simp

/-- The equilibrium delay of the Dirac mass at `0` is zero. -/
private lemma equilibriumDelay_dirac_zero : (Measure.dirac (0 : ℝ)).equilibriumDelay = 0 := by
  apply equilibriumDelay_eq_zero_of_tail_zero
  · simp
  · intro s hs
    rw [Measure.dirac_apply]
    simp [not_lt.mpr hs]

/-- Check of `Measure.ladderHeightLaw`: for a law `μ` on `[0, ∞)`, the delay laws of 12.19 and 12.20
agree. The ladder heights skip the steps equal to `0`, and this does not change the delay law. -/
theorem equilibriumDelay_ladderHeightLaw {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
    μ.ladderHeightLaw.equilibriumDelay = μ.equilibriumDelay := by
  have hLH := ladderHeightLaw_eq_smul_restrict hμ
  by_cases hp : μ {0} = 1
  · have hcompl : μ (({0} : Set ℝ)ᶜ) = 0 := by
      rw [measure_compl (measurableSet_singleton 0) (ne_of_lt (measure_lt_top μ _)), measure_univ, hp]
      simp
    have hIoi : μ (Set.Ioi 0) = 0 := by
      apply measure_mono_null ?_ hcompl
      intro x hx
      simp only [Set.mem_Ioi] at hx
      simp [ne_of_gt hx]
    have hd : μ = Measure.dirac 0 := eq_dirac_zero_of_measure_Iio_Ioi_eq_zero hμ hIoi
    have hrest : μ.restrict (Set.Ioi 0) = 0 := Measure.restrict_eq_zero.mpr hIoi
    rw [hLH, hp, hrest, smul_zero, hd, equilibriumDelay_zero, equilibriumDelay_dirac_zero]
  · have hp_le : μ {0} ≤ 1 := by
      simpa using measure_mono (Set.subset_univ ({0} : Set ℝ)) (μ := μ)
    have hp_lt : μ {0} < 1 := lt_of_le_of_ne hp_le hp
    have hden_pos : 0 < 1 - μ {0} := tsub_pos_iff_lt.mpr hp_lt
    have hden_lt_top : 1 - μ {0} < ⊤ :=
      lt_of_le_of_lt (tsub_le_self : 1 - μ {0} ≤ 1) ENNReal.one_lt_top
    have hc_ne_top : (1 - μ {0})⁻¹ ≠ ⊤ := ne_of_lt (ENNReal.inv_lt_top.mpr hden_pos)
    have hc_ne_zero : (1 - μ {0})⁻¹ ≠ 0 := by
      intro hc
      exact hden_lt_top.ne (ENNReal.inv_eq_zero.mp hc)
    rw [hLH, equilibriumDelay_smul hc_ne_zero hc_ne_top, equilibriumDelay_restrict_Ioi0 hμ]

end Kallenberg.Internal.Renewal

