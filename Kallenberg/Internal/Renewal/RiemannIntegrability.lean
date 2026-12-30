/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Auxiliary results: the definitions for the renewal equation

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RenewalBasic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Renewal

/-- Check of `overshoot`: if `x` reaches `[t, ∞)`, then `overshoot x t` is `x n - t ≥ 0` for the
first `n` with `x n ≥ t`. -/
theorem overshoot_spec {x : ℕ → ℝ} {t : ℝ} (h : ∃ n, t ≤ x n) :
    ∃ n, t ≤ x n ∧ (∀ k < n, x k < t) ∧ overshoot x t = x n - t ∧ 0 ≤ overshoot x t := by
  classical
  let S : Set ℕ := {n | t ≤ x n}
  have hS : S.Nonempty := h
  have hn : sInf S ∈ S := Nat.sInf_mem hS
  refine ⟨sInf S, hn, ?_, rfl, sub_nonneg.mpr hn⟩
  intro k hk
  simpa [S, not_le] using Nat.notMem_of_lt_sInf hk

/-- Check of `IsLocallyBoundedFun`: it means that the function is bounded on every compact set. -/
theorem isLocallyBoundedFun_iff (f : ℝ≥0 → ℝ) :
    IsLocallyBoundedFun f ↔ ∀ K, IsCompact K → ∃ C, ∀ s ∈ K, |f s| ≤ C := by
  constructor
  · intro hf K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ≥0)
    obtain ⟨C, hC⟩ := hf (NNReal.mk (max r 0) (le_max_right r 0))
    refine ⟨C, ?_⟩
    intro s hs
    have hsr : s ∈ Metric.closedBall (0 : ℝ≥0) r := hr hs
    rw [Metric.mem_closedBall, NNReal.dist_eq] at hsr
    simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg] at hsr
    refine hC s ?_
    change (s : ℝ) ≤ max r 0
    exact hsr.trans (le_max_left r 0)
  · intro hf t
    obtain ⟨C, hC⟩ := hf (Set.Icc 0 t) isCompact_Icc
    exact ⟨C, fun s hs ↦ hC s ⟨zero_le, hs⟩⟩

/-- Check of `halfLineConv`: the convolution with the Dirac mass at `r ≥ 0` is the translate of `F`
by `r`, extended by `0` before `r`. At `t = r` the value is `F 0`. -/
theorem halfLineConv_dirac (F : ℝ≥0 → ℝ) (r t : ℝ≥0) :
    halfLineConv F (Measure.dirac (r : ℝ)) t = if r ≤ t then F (t - r) else 0 := by
  rw [halfLineConv, setIntegral_dirac]
  by_cases hrt : r ≤ t
  · have hmem : (r : ℝ) ∈ Set.Icc (0 : ℝ) (t : ℝ) := by
      refine ⟨r.coe_nonneg, ?_⟩
      exact_mod_cast hrt
    simp [hrt, hmem, Real.toNNReal_coe]
  · have hmem : (r : ℝ) ∉ Set.Icc (0 : ℝ) (t : ℝ) := by
      intro h
      exact hrt (NNReal.coe_le_coe.mp h.2)
    simp [hrt, hmem]

/-- Check of `regularStep`: it is the sum of formula (13). -/
theorem regularStep_eq_tsum {h : ℝ≥0} (hh : 0 < h) (a : ℕ → ℝ) (t : ℝ≥0) :
    regularStep h a t = ∑' j : ℕ, a j * (Set.Ico (j : ℝ≥0) (j + 1)).indicator (fun _ ↦ (1 : ℝ)) (t / h) := by
  classical
  have _ : 0 < h := hh
  have hfl : (⌊t / h⌋₊ : ℝ≥0) ≤ t / h := Nat.floor_le zero_le
  have hflt : t / h < (⌊t / h⌋₊ : ℝ≥0) + 1 := Nat.lt_floor_add_one _
  rw [tsum_eq_single (⌊t / h⌋₊)]
  · have hmem : t / h ∈ Set.Ico ((⌊t / h⌋₊ : ℝ≥0)) ((⌊t / h⌋₊ : ℝ≥0) + 1) := ⟨hfl, hflt⟩
    simp [regularStep, hmem]
  · intro j hj
    have hnot : t / h ∉ Set.Ico (j : ℝ≥0) (j + 1) := by
      rintro ⟨hle, hlt⟩
      rcases lt_or_gt_of_ne hj with hltj | hgtj
      · have : (j : ℝ≥0) + 1 ≤ (⌊t / h⌋₊ : ℝ≥0) := by
          exact_mod_cast Nat.succ_le_of_lt hltj
        exact (not_lt_of_ge (hfl.trans' this)) hlt
      · have : (⌊t / h⌋₊ : ℝ≥0) + 1 ≤ (j : ℝ≥0) := by
          exact_mod_cast Nat.succ_le_of_lt hgtj
        exact (not_le_of_gt hflt) (this.trans hle)
    simp [hnot]

/-- Which cell of the partition with mesh `h` contains `t`. -/
theorem regularStep_mem_cell_iff {h : ℝ≥0} (hh : 0 < h) (j : ℕ) (t : ℝ≥0) :
    t ∈ Set.Ico ((j : ℝ≥0) * h) (((j : ℝ≥0) * h) + h) ↔ ⌊t / h⌋₊ = j := by
  rw [Nat.floor_eq_iff (zero_le : (0 : ℝ≥0) ≤ t / h)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(le_div_iff₀ hh).2 h1, ?_⟩
    rw [div_lt_iff₀ hh]
    simpa [Nat.cast_add, add_mul] using h2
  · rintro ⟨h1, h2⟩
    refine ⟨(le_div_iff₀ hh).1 h1, ?_⟩
    rw [div_lt_iff₀ hh] at h2
    simpa [Nat.cast_add, add_mul] using h2

/-- The Lebesgue integral of a nonnegative regular step function. -/
theorem lintegral_regularStep {h : ℝ≥0} (hh : 0 < h) (a : ℕ → ℝ) :
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (regularStep h a t) ∂lebesgueNNReal
      = ∑' j : ℕ, ENNReal.ofReal (a j) * (h : ℝ≥0∞) := by
  let s : ℕ → Set ℝ≥0 := fun j => Set.Ico ((j : ℝ≥0) * h) (((j : ℝ≥0) * h) + h)
  have hcover : (⋃ j : ℕ, s j) = Set.univ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨⌊t / h⌋₊, (regularStep_mem_cell_iff hh _ t).2 rfl⟩
  have hdisj : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro t hi hj
    have hi' := (regularStep_mem_cell_iff hh i t).1 hi
    have hj' := (regularStep_mem_cell_iff hh j t).1 hj
    exact hij (hi'.symm.trans hj')
  calc
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (regularStep h a t) ∂lebesgueNNReal
        = ∫⁻ t in ⋃ j, s j, ENNReal.ofReal (regularStep h a t) ∂lebesgueNNReal := by
          rw [hcover, Measure.restrict_univ]
    _ = ∑' j : ℕ, ∫⁻ t in s j, ENNReal.ofReal (regularStep h a t) ∂lebesgueNNReal :=
          lintegral_iUnion (fun j => measurableSet_Ico) hdisj _
    _ = ∑' j : ℕ, ENNReal.ofReal (a j) * (h : ℝ≥0∞) := by
          refine tsum_congr fun j => ?_
          have hcongr : ∫⁻ t in s j, ENNReal.ofReal (regularStep h a t) ∂lebesgueNNReal
              = ∫⁻ t in s j, ENNReal.ofReal (a j) ∂lebesgueNNReal := by
            refine setLIntegral_congr_fun measurableSet_Ico ?_
            intro t ht
            simp only [regularStep, (regularStep_mem_cell_iff hh j t).1 ht]
          rw [hcongr, setLIntegral_const]
          congr 1
          rw [lebesgueNNReal_apply_Ico]
          simp

/-- If the absolute value of a regular step function has finite Lebesgue integral, its coefficients
are uniformly bounded. -/
theorem exists_bound_of_lintegral_abs_regularStep_lt_top {h : ℝ≥0} (hh : 0 < h) (a : ℕ → ℝ)
    (hint : ∫⁻ t : ℝ≥0, ENNReal.ofReal |regularStep h a t| ∂lebesgueNNReal < ∞) :
    ∃ C, ∀ j, |a j| ≤ C := by
  have hlin : ∫⁻ t : ℝ≥0, ENNReal.ofReal (regularStep h (fun j => |a j|) t) ∂lebesgueNNReal < ∞ := by
    convert hint using 2
    ext t
    simp [regularStep]
  rw [lintegral_regularStep hh (fun j => |a j|)] at hlin
  rw [ENNReal.tsum_mul_right] at hlin
  have hh0 : (h : ℝ≥0∞) ≠ 0 := by exact_mod_cast hh.ne'
  have hsum : ∑' j : ℕ, ENNReal.ofReal |a j| < ∞ := by
    rcases (ENNReal.mul_lt_top_iff.mp hlin) with ⟨h1, _⟩ | h1 | h1
    · exact h1
    · rw [h1]
      exact ENNReal.zero_lt_top
    · exact (hh0 h1).elim
  have hzero : Tendsto (fun j : ℕ => ENNReal.ofReal |a j|) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum.ne
  have hlt : ∀ᶠ j in atTop, ENNReal.ofReal |a j| < 1 :=
    hzero.eventually (Iio_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hlt
  obtain ⟨N, hN⟩ := hlt
  refine ⟨1 + ∑ j ∈ Finset.range N, |a j|, fun j => ?_⟩
  by_cases hj : j < N
  · have hnonneg : ∀ k ∈ Finset.range N, 0 ≤ |a k| := fun k _ => abs_nonneg _
    have hle : |a j| ≤ ∑ k ∈ Finset.range N, |a k| :=
      Finset.single_le_sum hnonneg (Finset.mem_range.mpr hj)
    linarith
  · have hjN : N ≤ j := le_of_not_gt hj
    have hlt1 : ENNReal.ofReal |a j| < 1 := hN j hjN
    have habs : |a j| < 1 := ENNReal.ofReal_lt_one.mp hlt1
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range N, |a k| := Finset.sum_nonneg (fun k _ => abs_nonneg _)
    linarith

/-- Check of `IsDirectlyRiemannIntegrable`: a directly Riemann integrable function is bounded. -/
theorem IsDirectlyRiemannIntegrable_exists_bound {f : ℝ≥0 → ℝ} (hf : IsDirectlyRiemannIntegrable f) :
    ∃ C, ∀ t, |f t| ≤ C := by
  rcases hf.exists_step with ⟨lo, up, hlo_step, hup_step, hbound, hlim⟩
  have hfin : ∃ N : ℕ, ∫⁻ t : ℝ≥0, ENNReal.ofReal (up N t - lo N t) ∂lebesgueNNReal < ∞ := by
    have hlt : ∀ᶠ n in atTop,
        ∫⁻ t : ℝ≥0, ENNReal.ofReal (up n t - lo n t) ∂lebesgueNNReal < 1 :=
      hlim.eventually (Iio_mem_nhds zero_lt_one)
    rw [Filter.eventually_atTop] at hlt
    obtain ⟨N, hN⟩ := hlt
    exact ⟨N, (hN N le_rfl).trans ENNReal.one_lt_top⟩
  obtain ⟨N, hN⟩ := hfin
  have hf_lin : ∫⁻ t : ℝ≥0, ENNReal.ofReal |f t| ∂lebesgueNNReal < ∞ := by
    have h := hf.integrable.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at h
    simpa [Real.norm_eq_abs] using h
  have hf_meas : Measurable (fun t : ℝ≥0 => ENNReal.ofReal |f t|) :=
    (continuous_abs.measurable.comp hf.measurable).ennreal_ofReal
  have hup_fin : ∫⁻ t : ℝ≥0, ENNReal.ofReal |up N t| ∂lebesgueNNReal < ∞ := by
    have hdiff_fin : ∫⁻ t : ℝ≥0, ENNReal.ofReal (up N t - f t) ∂lebesgueNNReal < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono (fun t => ENNReal.ofReal_le_ofReal ?_)) hN
      have hlo := (hbound N t).1
      linarith
    have hle : ∀ t : ℝ≥0, ENNReal.ofReal |up N t| ≤
        ENNReal.ofReal |f t| + ENNReal.ofReal (up N t - f t) := by
      intro t
      have hsub : 0 ≤ up N t - f t := sub_nonneg.mpr (hbound N t).2
      rw [← ENNReal.ofReal_add (abs_nonneg _) hsub]
      apply ENNReal.ofReal_le_ofReal
      have h := abs_add_le (f t) (up N t - f t)
      have hup : up N t = f t + (up N t - f t) := by ring
      rw [hup]
      simpa [abs_of_nonneg hsub] using h
    have hmono := lintegral_mono (μ := lebesgueNNReal) hle
    rw [lintegral_add_left hf_meas _] at hmono
    exact lt_of_le_of_lt hmono (ENNReal.add_lt_top.mpr ⟨hf_lin, hdiff_fin⟩)
  have hlo_fin : ∫⁻ t : ℝ≥0, ENNReal.ofReal |lo N t| ∂lebesgueNNReal < ∞ := by
    have hdiff_fin : ∫⁻ t : ℝ≥0, ENNReal.ofReal (f t - lo N t) ∂lebesgueNNReal < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono (fun t => ENNReal.ofReal_le_ofReal ?_)) hN
      have hup := (hbound N t).2
      linarith
    have hle : ∀ t : ℝ≥0, ENNReal.ofReal |lo N t| ≤
        ENNReal.ofReal |f t| + ENNReal.ofReal (f t - lo N t) := by
      intro t
      have hsub : 0 ≤ f t - lo N t := sub_nonneg.mpr (hbound N t).1
      rw [← ENNReal.ofReal_add (abs_nonneg _) hsub]
      apply ENNReal.ofReal_le_ofReal
      have h := abs_add_le (f t) (-(f t - lo N t))
      rw [abs_neg, abs_of_nonneg hsub] at h
      have heq : f t + -(f t - lo N t) = lo N t := by ring
      rwa [heq] at h
    have hmono := lintegral_mono (μ := lebesgueNNReal) hle
    rw [lintegral_add_left hf_meas _] at hmono
    exact lt_of_le_of_lt hmono (ENNReal.add_lt_top.mpr ⟨hf_lin, hdiff_fin⟩)
  obtain ⟨hup, hup_pos, bup, hup_eq⟩ := hup_step N
  obtain ⟨hlo, hlo_pos, blo, hlo_eq⟩ := hlo_step N
  have hup_fin' : ∫⁻ t : ℝ≥0, ENNReal.ofReal |regularStep hup bup t| ∂lebesgueNNReal < ∞ := by
    simpa [hup_eq] using hup_fin
  have hlo_fin' : ∫⁻ t : ℝ≥0, ENNReal.ofReal |regularStep hlo blo t| ∂lebesgueNNReal < ∞ := by
    simpa [hlo_eq] using hlo_fin
  obtain ⟨Cup, hCup⟩ := exists_bound_of_lintegral_abs_regularStep_lt_top hup_pos bup hup_fin'
  obtain ⟨Clo, hClo⟩ := exists_bound_of_lintegral_abs_regularStep_lt_top hlo_pos blo hlo_fin'
  refine ⟨max Clo Cup, fun t => ?_⟩
  have hup_t : |up N t| ≤ Cup := by
    rw [hup_eq]
    simpa [regularStep] using hCup ⌊t / hup⌋₊
  have hlo_t : |lo N t| ≤ Clo := by
    rw [hlo_eq]
    simpa [regularStep] using hClo ⌊t / hlo⌋₊
  have hlo_lower : -Clo ≤ lo N t := (abs_le.mp hlo_t).1
  have hup_upper : up N t ≤ Cup := (abs_le.mp hup_t).2
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact le_trans (neg_le_neg (le_max_left Clo Cup)) (le_trans hlo_lower (hbound N t).1)
  · exact le_trans (hbound N t).2 (le_trans hup_upper (le_max_right Clo Cup))

/-- Check of `IsDirectlyRiemannIntegrable`: a nonincreasing, integrable function `f ≥ 0` is directly
Riemann integrable. -/
theorem isDirectlyRiemannIntegrable_of_antitone {f : ℝ≥0 → ℝ} (hf : Antitone f) (h0 : ∀ t, 0 ≤ f t)
    (hint : Integrable f lebesgueNNReal) : IsDirectlyRiemannIntegrable f := by
  let h : ℕ → ℝ≥0 := fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹
  have hpos : ∀ n, 0 < h n := by
    intro n
    exact inv_pos.mpr (by positivity)
  let upCoeff : ℕ → ℕ → ℝ := fun n j => f ((j : ℝ≥0) * h n)
  let loCoeff : ℕ → ℕ → ℝ := fun n j => f (((j + 1 : ℕ) : ℝ≥0) * h n)
  let up : ℕ → ℝ≥0 → ℝ := fun n => regularStep (h n) (upCoeff n)
  let lo : ℕ → ℝ≥0 → ℝ := fun n => regularStep (h n) (loCoeff n)
  have hbound : ∀ n t, lo n t ≤ f t ∧ f t ≤ up n t := by
    intro n t
    have hfl_le : ((⌊t / h n⌋₊ : ℝ≥0)) ≤ t / h n := Nat.floor_le zero_le
    have hfl_lt : t / h n < (⌊t / h n⌋₊ : ℝ≥0) + 1 := Nat.lt_floor_add_one _
    have hle_mul : (⌊t / h n⌋₊ : ℝ≥0) * h n ≤ t := (le_div_iff₀ (hpos n)).1 hfl_le
    have hlt_mul : t < ((⌊t / h n⌋₊ : ℝ≥0) + 1) * h n := (div_lt_iff₀ (hpos n)).1 hfl_lt
    have hle_succ : ((⌊t / h n⌋₊ : ℝ≥0) + 1) * h n = (((⌊t / h n⌋₊ + 1 : ℕ) : ℝ≥0) * h n) := by
      norm_cast
    have hlt_mul' : t < ((⌊t / h n⌋₊ + 1 : ℕ) : ℝ≥0) * h n := by
      rwa [← hle_succ]
    constructor
    · simpa [lo, regularStep, loCoeff] using hf (le_of_lt hlt_mul')
    · simpa [up, regularStep, upCoeff] using hf hle_mul
  refine ⟨hf.measurable, hint, ?_⟩
  refine ⟨lo, up, ?_, ?_, hbound, ?_⟩
  · intro n
    exact ⟨h n, hpos n, loCoeff n, rfl⟩
  · intro n
    exact ⟨h n, hpos n, upCoeff n, rfl⟩
  · have hgap_eq : ∀ n t, up n t - lo n t =
        regularStep (h n) (fun j => upCoeff n j - loCoeff n j) t := by
      intro n t
      simp [up, lo, regularStep]
    have hgap_lin : ∀ n, ∫⁻ t : ℝ≥0, ENNReal.ofReal (up n t - lo n t) ∂lebesgueNNReal
        = ∑' j : ℕ, ENNReal.ofReal (upCoeff n j - loCoeff n j) * (h n : ℝ≥0∞) := by
      intro n
      simp_rw [hgap_eq n]
      exact lintegral_regularStep (hpos n) (fun j => upCoeff n j - loCoeff n j)
    have hsum_bound : ∀ n, ∑' j : ℕ, ENNReal.ofReal (upCoeff n j - loCoeff n j)
        ≤ ENNReal.ofReal (f 0) := by
      intro n
      refine ENNReal.tsum_le_of_sum_range_le (fun N => ?_)
      have hreal_sum : ∀ M : ℕ, ∑ j ∈ Finset.range M, (upCoeff n j - loCoeff n j)
          = f 0 - f ((M : ℝ≥0) * h n) := by
        intro M
        induction M with
        | zero => simp [upCoeff, loCoeff]
        | succ M ih =>
            rw [Finset.sum_range_succ, ih]
            simp only [upCoeff, loCoeff]
            have hcast : (((M + 1 : ℕ) : ℝ≥0) * h n) = (M : ℝ≥0) * h n + h n := by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            rw [hcast]
            ring
      have hnonneg : ∀ j ∈ Finset.range N, 0 ≤ upCoeff n j - loCoeff n j := by
        intro j _
        refine sub_nonneg.mpr ?_
        exact hf (by
          gcongr
          exact_mod_cast Nat.le_succ j)
      rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, hreal_sum N]
      apply ENNReal.ofReal_le_ofReal
      exact sub_le_self _ (h0 _)
    have hbound_lin : ∀ n, ∫⁻ t : ℝ≥0, ENNReal.ofReal (up n t - lo n t) ∂lebesgueNNReal
        ≤ ENNReal.ofReal (f 0) * (h n : ℝ≥0∞) := by
      intro n
      rw [hgap_lin n, ENNReal.tsum_mul_right]
      gcongr
      exact hsum_bound n
    have hh_tendsto : Tendsto (fun n : ℕ => (h n : ℝ≥0∞)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      refine h1.congr' ?_
      filter_upwards with n
      dsimp only [h]
      exact (ENNReal.coe_inv (show ((n + 1 : ℕ) : ℝ≥0) ≠ 0 by norm_cast)).symm
    have hbound_tendsto : Tendsto (fun n : ℕ => ENNReal.ofReal (f 0) * (h n : ℝ≥0∞))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hh_tendsto (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tendsto
      (fun _ => zero_le) hbound_lin

/-- Check of `IsDirectlyRiemannIntegrable`: a continuous function with compact support is directly
Riemann integrable. -/
theorem isDirectlyRiemannIntegrable_of_hasCompactSupport {f : ℝ≥0 → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    IsDirectlyRiemannIntegrable f := by
  obtain ⟨K, hK, hKf⟩ := (exists_compact_iff_hasCompactSupport (f := f)).mpr hs
  obtain ⟨T, hT⟩ := hK.bddAbove
  let N : ℕ := ⌊T⌋₊ + 1
  have hTN : T < (N : ℝ≥0) := by
    simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one T
  have hzero : ∀ t : ℝ≥0, (N : ℝ≥0) ≤ t → f t = 0 := by
    intro t ht
    by_contra hne
    exact hne (hKf t (fun htK => (not_le_of_gt hTN) (ht.trans (hT htK))))
  have hC : ∃ C : ℝ, ∀ t, |f t| ≤ C := by
    have hcomp : IsCompact (Set.range f) := hs.isCompact_range hf
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨C, fun t => ?_⟩
    have ht : f t ∈ Metric.closedBall (0 : ℝ) C := hC ⟨t, rfl⟩
    simpa [Metric.mem_closedBall, Real.dist_eq] using ht
  obtain ⟨C, hC⟩ := hC
  have hfin : ∫⁻ t : ℝ≥0, ENNReal.ofReal |f t| ∂lebesgueNNReal < ∞ := by
    let ind : ℝ≥0 → ℝ≥0∞ := (Set.Ico (0 : ℝ≥0) ((N : ℝ≥0) + 1)).indicator (fun _ => 1)
    have hind_le : ∀ t : ℝ≥0, ENNReal.ofReal |f t| ≤ ENNReal.ofReal C * ind t := by
      intro t
      by_cases ht : t ∈ Set.Ico (0 : ℝ≥0) ((N : ℝ≥0) + 1)
      · simp only [ind, Set.indicator_of_mem ht, mul_one]
        exact ENNReal.ofReal_le_ofReal (hC t)
      · simp only [ind, Set.indicator_of_notMem ht, mul_zero]
        have hge : (N : ℝ≥0) + 1 ≤ t := by
          by_contra hlt
          exact ht ⟨zero_le, not_le.mp hlt⟩
        have htN : (N : ℝ≥0) ≤ t := le_trans (by exact_mod_cast Nat.le_succ N) hge
        rw [hzero t htN, abs_zero, ENNReal.ofReal_zero]
    have hmono := lintegral_mono (μ := lebesgueNNReal) hind_le
    have hind_meas : Measurable ind := measurable_const.indicator measurableSet_Ico
    have hcalc : ∫⁻ t : ℝ≥0, ENNReal.ofReal C * ind t ∂lebesgueNNReal
        = ENNReal.ofReal C * ((N : ℝ≥0) + 1 : ℝ≥0∞) := by
      rw [lintegral_const_mul _ hind_meas]
      have hind_eq : ∫⁻ t : ℝ≥0, ind t ∂lebesgueNNReal = ((N : ℝ≥0) + 1 : ℝ≥0∞) := by
        simp only [ind]
        rw [lintegral_indicator_const measurableSet_Ico (1 : ℝ≥0∞), one_mul, lebesgueNNReal_apply_Ico]
        simp
      rw [hind_eq]
    rw [hcalc] at hmono
    exact lt_of_le_of_lt hmono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp))
  have hint : Integrable f lebesgueNNReal :=
    ⟨hf.measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_norm f).2 (by simpa [Real.norm_eq_abs] using hfin)⟩
  have hUC : UniformContinuousOn f (Set.Icc (0 : ℝ≥0) ((N : ℝ≥0) + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  let eps : ℕ → ℝ := fun n => (((n + 1 : ℕ) : ℝ))⁻¹
  have heps_pos : ∀ n, 0 < eps n := by
    intro n
    positivity
  have hexists_delta : ∀ n, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc (0 : ℝ≥0) ((N : ℝ≥0) + 1),
      ∀ y ∈ Set.Icc (0 : ℝ≥0) ((N : ℝ≥0) + 1), dist x y ≤ δ → dist (f x) (f y) ≤ eps n / 2 := by
    intro n
    obtain ⟨δ, hδ, h⟩ := (Metric.uniformContinuousOn_iff_le.mp hUC) (eps n / 2) (half_pos (heps_pos n))
    exact ⟨δ, hδ, h⟩
  let delta : ℕ → ℝ := fun n => Classical.choose (hexists_delta n)
  have hdelta_pos : ∀ n, 0 < delta n := fun n => (Classical.choose_spec (hexists_delta n)).1
  have hdelta_spec : ∀ n, ∀ x ∈ Set.Icc (0 : ℝ≥0) ((N : ℝ≥0) + 1),
      ∀ y ∈ Set.Icc (0 : ℝ≥0) ((N : ℝ≥0) + 1), dist x y ≤ delta n → dist (f x) (f y) ≤ eps n / 2 :=
    fun n => (Classical.choose_spec (hexists_delta n)).2
  let h : ℕ → ℝ≥0 := fun n => min (((n + 1 : ℕ) : ℝ≥0)⁻¹) (Real.toNNReal (delta n / 2))
  have hpos : ∀ n, 0 < h n := by
    intro n
    refine lt_min (inv_pos.mpr (by positivity)) ?_
    exact Real.toNNReal_pos.mpr (half_pos (hdelta_pos n))
  have hle1 : ∀ n, h n ≤ 1 := by
    intro n
    refine (min_le_left _ _).trans ?_
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hle_delta : ∀ n, (h n : ℝ) ≤ delta n := by
    intro n
    have h1 : h n ≤ Real.toNNReal (delta n / 2) := min_le_right _ _
    have h2 : (h n : ℝ) ≤ ((delta n) / 2) := by
      calc
        (h n : ℝ) ≤ (Real.toNNReal (delta n / 2) : ℝ) := NNReal.coe_le_coe.mpr h1
        _ = delta n / 2 := Real.coe_toNNReal _ (le_of_lt (half_pos (hdelta_pos n)))
    linarith [half_lt_self (hdelta_pos n)]
  let cell : ℕ → ℕ → Set ℝ≥0 := fun n j =>
    Set.Icc ((j : ℝ≥0) * h n) (((j : ℝ≥0) * h n) + h n)
  have hcell_compact : ∀ n j, IsCompact (cell n j) := fun _ _ => isCompact_Icc
  have hbddAbove : ∀ n j, BddAbove (f '' cell n j) :=
    fun n j => (hcell_compact n j).image hf |>.bddAbove
  have hbddBelow : ∀ n j, BddBelow (f '' cell n j) :=
    fun n j => (hcell_compact n j).image hf |>.bddBelow
  let upCoeff : ℕ → ℕ → ℝ := fun n j => sSup (f '' cell n j)
  let loCoeff : ℕ → ℕ → ℝ := fun n j => sInf (f '' cell n j)
  let up : ℕ → ℝ≥0 → ℝ := fun n => regularStep (h n) (upCoeff n)
  let lo : ℕ → ℝ≥0 → ℝ := fun n => regularStep (h n) (loCoeff n)
  have hmem_cell : ∀ n (t : ℝ≥0), t ∈ cell n ⌊t / h n⌋₊ := by
    intro n t
    have hfl_le : (⌊t / h n⌋₊ : ℝ≥0) ≤ t / h n := Nat.floor_le zero_le
    have hfl_lt : t / h n < (⌊t / h n⌋₊ : ℝ≥0) + 1 := Nat.lt_floor_add_one _
    have hle_mul : (⌊t / h n⌋₊ : ℝ≥0) * h n ≤ t := (le_div_iff₀ (hpos n)).1 hfl_le
    have hlt_mul : t < ((⌊t / h n⌋₊ : ℝ≥0) + 1) * h n := (div_lt_iff₀ (hpos n)).1 hfl_lt
    refine ⟨hle_mul, ?_⟩
    rw [add_mul, one_mul] at hlt_mul
    exact le_of_lt hlt_mul
  have hbound : ∀ n t, lo n t ≤ f t ∧ f t ≤ up n t := by
    intro n t
    have ht_cell := hmem_cell n t
    have hfmem : f t ∈ f '' cell n ⌊t / h n⌋₊ := ⟨t, ht_cell, rfl⟩
    constructor
    · simpa [lo, regularStep, loCoeff] using csInf_le (hbddBelow n _) hfmem
    · simpa [up, regularStep, upCoeff] using le_csSup (hbddAbove n _) hfmem
  have hgap_zero : ∀ n (j : ℕ), (N : ℝ≥0) ≤ (j : ℝ≥0) * h n → upCoeff n j - loCoeff n j = 0 := by
    intro n j hjN
    have himage : f '' cell n j = {0} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hxN : (N : ℝ≥0) ≤ x := le_trans hjN hx.1
        simp [hzero x hxN]
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        refine ⟨(j : ℝ≥0) * h n, ?_, ?_⟩
        · exact ⟨le_rfl, self_le_add_right _ _⟩
        · exact hzero _ (le_trans hjN le_rfl)
    simp [upCoeff, loCoeff, himage]
  have hgap_le : ∀ n (j : ℕ), (j : ℝ≥0) * h n < (N : ℝ≥0) → upCoeff n j - loCoeff n j ≤ eps n := by
    intro n j hjN
    let a : ℝ≥0 := (j : ℝ≥0) * h n
    have ha_cell : a ∈ cell n j := ⟨le_rfl, self_le_add_right _ _⟩
    have hcell_sub : cell n j ⊆ Set.Icc (0 : ℝ≥0) ((N : ℝ≥0) + 1) := by
      intro x hx
      refine ⟨zero_le, ?_⟩
      have hright : a + h n < (N : ℝ≥0) + 1 := add_lt_add_of_lt_of_le hjN (hle1 n)
      exact le_of_lt (lt_of_le_of_lt hx.2 hright)
    have hdist_delta : ∀ x ∈ cell n j, dist x a ≤ delta n := by
      intro x hx
      have hdist : dist x a ≤ (h n : ℝ) := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hx.1))]
        have hxle' : (x : ℝ) ≤ (a : ℝ) + (h n : ℝ) := by exact_mod_cast hx.2
        linarith
      exact hdist.trans (hle_delta n)
    have hfx_le : ∀ y ∈ f '' cell n j, y ≤ f a + eps n / 2 := by
      rintro y ⟨x, hx, rfl⟩
      have hdist_eps : dist (f x) (f a) ≤ eps n / 2 :=
        hdelta_spec n x (hcell_sub hx) a (hcell_sub ha_cell) (hdist_delta x hx)
      have habs : |f x - f a| ≤ eps n / 2 := by simpa [Real.dist_eq] using hdist_eps
      linarith [(abs_le.mp habs).2]
    have hfx_ge : ∀ y ∈ f '' cell n j, f a - eps n / 2 ≤ y := by
      rintro y ⟨x, hx, rfl⟩
      have hdist_eps : dist (f x) (f a) ≤ eps n / 2 :=
        hdelta_spec n x (hcell_sub hx) a (hcell_sub ha_cell) (hdist_delta x hx)
      have habs : |f x - f a| ≤ eps n / 2 := by simpa [Real.dist_eq] using hdist_eps
      linarith [(abs_le.mp habs).1]
    have hne : (f '' cell n j).Nonempty := ⟨f a, a, ha_cell, rfl⟩
    have hsup_le : sSup (f '' cell n j) ≤ f a + eps n / 2 := csSup_le hne hfx_le
    have hinf_ge : f a - eps n / 2 ≤ sInf (f '' cell n j) := le_csInf hne hfx_ge
    change sSup (f '' cell n j) - sInf (f '' cell n j) ≤ eps n
    linarith
  have hind_gap : ∀ n (t : ℝ≥0),
      ENNReal.ofReal (up n t - lo n t) ≤
        ENNReal.ofReal (eps n) * (Set.Ico (0 : ℝ≥0) ((N : ℝ≥0) + 1)).indicator (fun _ => (1 : ℝ≥0∞)) t := by
    intro n t
    let j := ⌊t / h n⌋₊
    have hup_lo : up n t - lo n t = upCoeff n j - loCoeff n j := by
      simp [up, lo, regularStep, j]
    rw [hup_lo]
    by_cases hlt : (j : ℝ≥0) * h n < (N : ℝ≥0)
    · have hle : upCoeff n j - loCoeff n j ≤ eps n := hgap_le n j hlt
      have htIco : t ∈ Set.Ico (0 : ℝ≥0) ((N : ℝ≥0) + 1) := by
        refine ⟨zero_le, ?_⟩
        have htcell := hmem_cell n t
        have hright : (j : ℝ≥0) * h n + h n < (N : ℝ≥0) + 1 :=
          add_lt_add_of_lt_of_le hlt (hle1 n)
        exact lt_of_le_of_lt htcell.2 hright
      rw [Set.indicator_of_mem htIco, mul_one]
      exact ENNReal.ofReal_le_ofReal hle
    · have hge : (N : ℝ≥0) ≤ (j : ℝ≥0) * h n := le_of_not_gt hlt
      rw [hgap_zero n j hge]
      simp
  have hlin_le : ∀ n, ∫⁻ t : ℝ≥0, ENNReal.ofReal (up n t - lo n t) ∂lebesgueNNReal
      ≤ ENNReal.ofReal (eps n) * ((N : ℝ≥0) + 1 : ℝ≥0∞) := by
    intro n
    have hmono := lintegral_mono (μ := lebesgueNNReal) (hind_gap n)
    have hcalc : ∫⁻ t : ℝ≥0, ENNReal.ofReal (eps n) *
        (Set.Ico (0 : ℝ≥0) ((N : ℝ≥0) + 1)).indicator (fun _ => (1 : ℝ≥0∞)) t ∂lebesgueNNReal
        = ENNReal.ofReal (eps n) * ((N : ℝ≥0) + 1 : ℝ≥0∞) := by
      rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Ico)]
      congr 1
      rw [lintegral_indicator_const measurableSet_Ico (1 : ℝ≥0∞), one_mul, lebesgueNNReal_apply_Ico]
      simp
    rwa [hcalc] at hmono
  have heps_enn : ∀ n : ℕ, ENNReal.ofReal (eps n) = (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
    intro n
    dsimp only [eps]
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_cast
  have heps_tendsto : Tendsto (fun n : ℕ => ENNReal.ofReal (eps n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine h1.congr ?_
    intro n
    exact (heps_enn n).symm
  have hbound_tendsto : Tendsto (fun n : ℕ => ENNReal.ofReal (eps n) * ((N : ℝ≥0) + 1 : ℝ≥0∞))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const heps_tendsto (Or.inr (by simp))
  have hlim : Tendsto (fun n : ℕ => ∫⁻ t : ℝ≥0, ENNReal.ofReal (up n t - lo n t) ∂lebesgueNNReal)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tendsto
      (fun _ => zero_le) hlin_le
  refine ⟨hf.measurable, hint, ?_⟩
  refine ⟨lo, up, ?_, ?_, hbound, hlim⟩
  · intro n
    exact ⟨h n, hpos n, loCoeff n, rfl⟩
  · intro n
    exact ⟨h n, hpos n, upCoeff n, rfl⟩

end Kallenberg.Internal.Renewal
