/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.Semimartingales.CompensatedPoissonBracket
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.EMetricSpace.Weak
import all Kallenberg.Internal.Semimartingales.CompensatedPoissonBracket

/-! # Auxiliary results: Sparse Poisson approximation before occupation

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionClocks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Semimartingales
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-- Chebyshev bound for the number of points of a Poisson measure, compared to its mean. -/
private lemma poissonMeasure_natCast_tail (r : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    poissonMeasure r {n : ℕ | c ≤ |(n : ℝ) - (r : ℝ)|} ≤
      ENNReal.ofReal ((r : ℝ) / c ^ 2) := by
  let X : ℕ → ℝ := fun n => (n : ℝ)
  have hX : MemLp X 2 (poissonMeasure r) := memLp_two_natCast_poissonMeasure r
  have hmean : ∫ n : ℕ, X n ∂poissonMeasure r = (r : ℝ) :=
    integral_natCast_poissonMeasure r
  have hsq : ∫ n : ℕ, (X n) ^ 2 ∂poissonMeasure r = (r : ℝ) + (r : ℝ) ^ 2 :=
    integral_sq_natCast_poissonMeasure r
  have hvar : variance X (poissonMeasure r) = (r : ℝ) := by
    rw [variance_eq_sub hX]
    change (∫ n : ℕ, X n ^ 2 ∂poissonMeasure r) -
      (∫ n : ℕ, X n ∂poissonMeasure r) ^ 2 = (r : ℝ)
    rw [hmean, hsq]
    ring
  have hcheb := meas_ge_le_variance_div_sq (μ := poissonMeasure r) (X := X) hX hc
  simpa [X, hmean, hvar] using hcheb

/-- Passing a law of a `ℝ≥0∞`-valued cast of a natural number through `ENNReal.toReal`. -/
private lemma hasLaw_toReal_of_hasLaw_natCast
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ≥0∞} {r : ℝ≥0}
    (hZ : HasLaw Z ((poissonMeasure r).map (Nat.cast : ℕ → ℝ≥0∞)) P) :
    HasLaw (fun ω => (Z ω).toReal) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P := by
  have hcomp : HasLaw (fun ω => (Z ω).toReal)
      (((poissonMeasure r).map (Nat.cast : ℕ → ℝ≥0∞)).map ENNReal.toReal) P :=
    (hasLaw_map (ENNReal.measurable_toReal.aemeasurable)).comp hZ
  convert hcomp using 1
  rw [Measure.map_map ENNReal.measurable_toReal measurable_from_nat]
  simp only [Function.comp_def, ENNReal.toReal_natCast]

/-- Tail bound for a natural-valued Poisson count, expressed with the rate divided by
the intensity `m` of the observed set. -/
private lemma measure_bad_le
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ≥0∞} {r : ℝ≥0}
    (hZ : HasLaw Z ((poissonMeasure r).map (Nat.cast : ℕ → ℝ≥0∞)) P)
    {m q : ℝ≥0} (hm : 0 < m) (hr : r = q * m) {η : ℝ} (hη : 0 < η) :
    P {ω | η * (m : ℝ) ≤ |(Z ω).toReal - (q : ℝ) * (m : ℝ)|} ≤
      ENNReal.ofReal ((q : ℝ) / (η ^ 2 * (m : ℝ))) := by
  let Y : Ω → ℝ := fun ω => (Z ω).toReal
  have hY : HasLaw Y ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) P :=
    hasLaw_toReal_of_hasLaw_natCast hZ
  let c : ℝ := η * (m : ℝ)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hc : 0 < c := mul_pos hη hmR
  let p : Set ℝ := {x | c ≤ |x - (r : ℝ)|}
  have hp : MeasurableSet p := by
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  have hmeas_eq : P {ω | c ≤ |Y ω - (r : ℝ)|} =
      ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) p :=
    hY.measure_eq hp
  have hmap : ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) p =
      poissonMeasure r {n : ℕ | c ≤ |(n : ℝ) - (r : ℝ)|} := by
    rw [Measure.map_apply measurable_from_nat hp]
    rfl
  have htail := poissonMeasure_natCast_tail r hc
  have hset : {ω | η * (m : ℝ) ≤ |(Z ω).toReal - (q : ℝ) * (m : ℝ)|} =
      {ω | c ≤ |Y ω - (r : ℝ)|} := by
    ext ω
    simp [c, Y, hr, NNReal.coe_mul]
  rw [hset, hmeas_eq, hmap]
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hq : (r : ℝ) = (q : ℝ) * (m : ℝ) := by rw [hr, NNReal.coe_mul]
  have hc_eq : c ^ 2 = η ^ 2 * (m : ℝ) ^ 2 := by dsimp [c]; ring
  rw [hq, hc_eq]
  have hden1 : (0 : ℝ) < η ^ 2 * (m : ℝ) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < η ^ 2 * (m : ℝ) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hEq : (q : ℝ) * (m : ℝ) * (η ^ 2 * (m : ℝ)) =
      (q : ℝ) * (η ^ 2 * (m : ℝ) ^ 2) := by ring
  rw [hEq]

/-- Along a sequence of independent Poisson counts with rates `q * m n` and `m n ≥ n^2`,
the normalized counts are eventually close to `q` almost surely. -/
private lemma ae_eventually_poisson_div_close
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ≥0∞} {m : ℕ → ℝ≥0} {r : ℕ → ℝ≥0} {q : ℝ≥0}
    (hZ : ∀ n, HasLaw (Z n) ((poissonMeasure (r n)).map (Nat.cast : ℕ → ℝ≥0∞)) P)
    (hr : ∀ n, r n = q * m n)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < m n)
    (hge : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0) ^ 2 ≤ m n)
    {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      Z n ω < ∞ ∧ |(Z n ω).toReal / (m n : ℝ) - (q : ℝ)| < η := by
  let bad : ℕ → Set Ω := fun n =>
    {ω | η * (m n : ℝ) ≤ |(Z n ω).toReal - (q : ℝ) * (m n : ℝ)|}
  -- Finiteness of each count.
  have hfin_eq : ∀ n, P {ω | Z n ω = ∞} = 0 := by
    intro n
    have hZfin : P {ω | Z n ω = ∞} =
        ((poissonMeasure (r n)).map (Nat.cast : ℕ → ℝ≥0∞)) {x | x = ∞} :=
      (hZ n).measure_eq (p := fun x => x = ∞) (measurableSet_singleton (∞ : ℝ≥0∞))
    have hp : MeasurableSet {x : ℝ≥0∞ | x = ∞} := measurableSet_singleton ∞
    rw [hZfin, Measure.map_apply measurable_from_nat hp]
    simp [Set.preimage]
  have hfin_ae : ∀ᵐ ω ∂P, ∀ n, Z n ω ≠ ∞ := by
    have hzero : P (⋃ n, {ω | Z n ω = ∞}) = 0 :=
      measure_iUnion_null hfin_eq
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with ω hω n hωtop
    exact hω (Set.mem_iUnion.2 ⟨n, hωtop⟩)
  -- Choose a tail on which `m n > 0` and `m n ≥ n^2`.
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, 0 < m n ∧ (n : ℝ≥0) ^ 2 ≤ m n := by
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 hpos
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 hge
    refine ⟨max (max N1 N2) 1, le_max_right _ _, fun n hn => ?_⟩
    have hN12 : max N1 N2 ≤ n := le_trans (le_max_left _ _) hn
    exact ⟨hN1 n (le_trans (le_max_left _ _) hN12), hN2 n (le_trans (le_max_right _ _) hN12)⟩
  -- Summable domination for the bad sets.
  let f : ℕ → ℝ := fun n => (q : ℝ) / (η ^ 2 * (n : ℝ) ^ 2)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => by
    dsimp [f]
    positivity
  have hf_sum : Summable f := by
    have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have hmul := hbase.mul_left ((q : ℝ) / η ^ 2)
    refine hmul.congr fun n => ?_
    dsimp [f]
    rw [mul_one_div, div_div]
  let g : ℕ → ℝ := fun n => if N ≤ n then f n else 1
  have hg_nonneg : ∀ n, 0 ≤ g n := by
    intro n
    dsimp [g]
    split_ifs
    · exact hf_nonneg n
    · norm_num
  have hg_sum : Summable g := by
    refine hf_sum.congr_atTop ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [g, hn]
  have hbound : ∀ n, P (bad n) ≤ ENNReal.ofReal (g n) := by
    intro n
    by_cases hn : N ≤ n
    · have hnm := hN n hn
      have h1 := measure_bad_le (hZ n) hnm.1 (hr n) hη
      have h2 : ENNReal.ofReal ((q : ℝ) / (η ^ 2 * (m n : ℝ))) ≤
          ENNReal.ofReal ((q : ℝ) / (η ^ 2 * (n : ℝ) ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hη2 : (0 : ℝ) < η ^ 2 := sq_pos_of_ne_zero hη.ne'
        have hmm : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hnm.1
        have hn1 : 1 ≤ n := le_trans hN1 hn
        have hnn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hle : (n : ℝ) ^ 2 ≤ (m n : ℝ) := by exact_mod_cast hnm.2
        have hden1 : (0 : ℝ) < η ^ 2 * (m n : ℝ) := mul_pos hη2 hmm
        have hden2 : (0 : ℝ) < η ^ 2 * (n : ℝ) ^ 2 := mul_pos hη2 (sq_pos_of_pos hnn)
        rw [div_le_div_iff₀ hden1 hden2]
        have hqnonneg : (0 : ℝ) ≤ (q : ℝ) := NNReal.coe_nonneg q
        have hηnonneg : (0 : ℝ) ≤ η ^ 2 := sq_nonneg η
        have hmul : η ^ 2 * (n : ℝ) ^ 2 ≤ η ^ 2 * (m n : ℝ) :=
          mul_le_mul_of_nonneg_left hle hηnonneg
        exact mul_le_mul_of_nonneg_left hmul hqnonneg
      simpa [g, hn] using h1.trans h2
    · have hle_one : P (bad n) ≤ 1 := prob_le_one
      simpa [g, hn, ENNReal.ofReal_one] using hle_one
  have htsum_le : (∑' n, P (bad n)) ≤
      ENNReal.ofReal (∑' n, g n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_sum]
    exact ENNReal.tsum_le_tsum hbound
  have htsum_ne_top : (∑' n, P (bad n)) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt htsum_le ?_)
    exact ENNReal.ofReal_lt_top
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ bad n :=
    ae_eventually_notMem htsum_ne_top
  filter_upwards [hfin_ae, hbc] with ω hfin hbcω
  filter_upwards [hbcω, hpos] with n hbad hposn
  refine ⟨?_, ?_⟩
  · have hne : Z n ω ≠ ∞ := hfin n
    exact lt_top_iff_ne_top.2 hne
  · have hnot : ¬ η * (m n : ℝ) ≤ |(Z n ω).toReal - (q : ℝ) * (m n : ℝ)| := hbad
    have hlt : |(Z n ω).toReal - (q : ℝ) * (m n : ℝ)| < η * (m n : ℝ) := not_le.1 hnot
    have hmR : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hposn
    have hsub : (Z n ω).toReal / (m n : ℝ) - (q : ℝ) =
        ((Z n ω).toReal - (q : ℝ) * (m n : ℝ)) / (m n : ℝ) := by
      field_simp [hmR.ne']
    rw [hsub, abs_div, abs_of_pos hmR, div_lt_iff₀ hmR]
    exact hlt

/-- Lebesgue measure on `ℝ≥0` of `[0, q)` is `q`. -/
private lemma lebesgueNNReal_Iio (q : ℝ≥0) : lebesgueNNReal (Set.Iio q) = (q : ℝ≥0∞) := by
  simpa [show Set.Iio q = Set.Ico (0 : ℝ≥0) q by ext s; simp] using
    Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico 0 q

/-- A Poisson law for the number of points of a process in `T ×ˢ D` when `T` has
Lebesgue measure `q` and `D` has `ν`-measure `m n`. -/
private lemma hasLaw_endpoint
    {E : Type v} [MeasurableSpace E] {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
    {ξ : Ω → Measure (ℝ≥0 × E)} (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod ν) P)
    {D : ℕ → Set E} (hD : ∀ n, MeasurableSet (D n)) {m : ℕ → ℝ≥0}
    (hDm : ∀ n, ν (D n) = (m n : ℝ≥0∞))
    {T : Set ℝ≥0} (hT : MeasurableSet T) {q : ℝ≥0}
    (hTq : lebesgueNNReal T = (q : ℝ≥0∞)) (n : ℕ) :
    HasLaw (fun ω => ξ ω (T ×ˢ D n))
      ((poissonMeasure (q * m n)).map (Nat.cast : ℕ → ℝ≥0∞)) P := by
  have hmeas : MeasurableSet (T ×ˢ D n) := hT.prod (hD n)
  have hprod : (lebesgueNNReal.prod ν) (T ×ˢ D n) = ((q * m n : ℝ≥0) : ℝ≥0∞) := by
    rw [Measure.prod_prod, hTq, hDm n, ← ENNReal.coe_mul]
  have hfin : (lebesgueNNReal.prod ν) (T ×ˢ D n) ≠ ∞ := by
    rw [hprod]
    exact ENNReal.coe_ne_top
  have hlaw := hξ.hasLaw_apply (T ×ˢ D n) hmeas hfin
  rw [hprod] at hlaw
  convert hlaw using 1
  simp

/-- In a compact interval `[0, R]`, any dense sequence has a finite set of values that
brackets every point with gaps smaller than `2 δ`. -/
private lemma exists_finset_dense_bracket {d : ℕ → ℝ≥0} (hd : DenseRange d)
    {R δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ R →
      ∃ a b : ℝ≥0,
        (a = 0 ∨ ∃ j ∈ F, a = d j) ∧ (∃ j ∈ F, b = d j) ∧
        (a : ℝ) ≤ s ∧ s ≤ (b : ℝ) ∧ (b : ℝ) - (a : ℝ) < 2 * δ := by
  let r : ℝ := δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hcover : Set.Icc (0 : ℝ) (R + δ) ⊆
      ⋃ j : ℕ, Metric.ball ((d j : ℝ)) r := by
    intro x hx
    let y : ℝ≥0 := ⟨x, hx.1⟩
    obtain ⟨j, hj⟩ := hd.exists_dist_lt y hr
    have hy : (y : ℝ) = x := rfl
    rw [NNReal.dist_eq, hy] at hj
    exact Set.mem_iUnion.2 ⟨j, by simpa [Metric.mem_ball, Real.dist_eq] using hj⟩
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R + δ)).elim_finite_subcover
    (fun j : ℕ => Metric.ball ((d j : ℝ)) r) (fun _ => Metric.isOpen_ball) hcover
  refine ⟨F, fun s hs0 hsR => ?_⟩
  have hsa : ∃ a : ℝ≥0, (a = 0 ∨ ∃ j ∈ F, a = d j) ∧
      (a : ℝ) ≤ s ∧ s - (a : ℝ) < δ := by
    by_cases hsmall : s < δ
    · refine ⟨0, Or.inl rfl, hs0, by simpa using hsmall⟩
    · have hmem : s - r ∈ Set.Icc (0 : ℝ) (R + δ) := by
        constructor
        · have : r ≤ s := by dsimp [r]; linarith
          linarith
        · have : r ≤ δ := by dsimp [r]; linarith
          linarith
      have hsub := hF hmem
      simp only [Set.mem_iUnion, Metric.mem_ball, Real.dist_eq] at hsub
      obtain ⟨j, hjF, hjdist⟩ := hsub
      have hlt : (d j : ℝ) < s := by
        have := (abs_lt.mp hjdist).1
        dsimp [r] at this
        linarith
      have hgt : s - (d j : ℝ) < δ := by
        have := (abs_lt.mp hjdist).2
        dsimp [r] at this
        linarith
      exact ⟨d j, Or.inr ⟨j, hjF, rfl⟩, hlt.le, hgt⟩
  have hsb : ∃ b : ℝ≥0, (∃ j ∈ F, b = d j) ∧
      s ≤ (b : ℝ) ∧ (b : ℝ) - s < δ := by
    have hmem : s + r ∈ Set.Icc (0 : ℝ) (R + δ) := by
      constructor
      · linarith [hs0, hr]
      · have : r ≤ δ := by dsimp [r]; linarith
        linarith
    have hsub := hF hmem
    simp only [Set.mem_iUnion, Metric.mem_ball, Real.dist_eq] at hsub
    obtain ⟨j, hjF, hjdist⟩ := hsub
    have hgt : s < (d j : ℝ) := by
      have := (abs_lt.mp hjdist).2
      dsimp [r] at this
      linarith
    have hlt : (d j : ℝ) - s < δ := by
      have := (abs_lt.mp hjdist).1
      dsimp [r] at this
      linarith
    exact ⟨d j, ⟨j, hjF, rfl⟩, hgt.le, hlt⟩
  obtain ⟨a, ha, has, hsa'⟩ := hsa
  obtain ⟨b, hb, hsb', hbs'⟩ := hsb
  exact ⟨a, b, ha, hb, has, hsb', by linarith⟩

/-- Used for [kallenberg2021], before Theorem 29.12: for a Poisson process of intensity `λ ⊗ ν` and
sets `A n` with null-measurable finite intensity growing at least like `n^2`, the normalized
counts in the time intervals `[0, s)` and `[0, s]` are almost surely close to `s` uniformly
on compact intervals, uniformly over any `z` between the two counts. -/
theorem ae_sandwich {E : Type v} [MeasurableSpace E] [StandardBorelSpace E]
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure E} [SigmaFinite ν]
    {ξ : Ω → Measure (ℝ≥0 × E)} (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod ν) P)
    {A : ℕ → Set E} (ha : ∀ n, NullMeasurableSet (A n) ν) (hf : ∀ n, ν (A n) ≠ ∞)
    (hg : ∀ᶠ (n : ℕ) in atTop, (n : ℝ≥0∞) ^ 2 ≤ ν (A n)) :
    ∀ᵐ ω ∂P, ∀ R : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ s : ℝ≥0, s ≤ R →
    ∀ z : ℝ≥0∞, ξ ω (Set.Iio s ×ˢ A n) ≤ z → z ≤ ξ ω (Set.Iic s ×ˢ A n) →
    edist (z / ν (A n)) (s : ℝ≥0∞) ≤ ε := by
  classical
  choose B hBsub hBmeas hBeq using fun n => (ha n).exists_measurable_subset_ae_eq
  choose C hCsup hCmeas hCeq using fun n => (ha n).exists_measurable_superset_ae_eq
  let m : ℕ → ℝ≥0 := fun n => (ν (A n)).toNNReal
  have hmA : ∀ n, ν (A n) = (m n : ℝ≥0∞) := fun n => (ENNReal.coe_toNNReal (hf n)).symm
  have hmB : ∀ n, ν (B n) = (m n : ℝ≥0∞) := fun n =>
    (measure_congr (hBeq n)).trans (hmA n)
  have hmC : ∀ n, ν (C n) = (m n : ℝ≥0∞) := fun n =>
    (measure_congr (hCeq n)).trans (hmA n)
  have hg_m : ∀ᶠ n : ℕ in atTop, (n : ℝ≥0) ^ 2 ≤ m n := by
    filter_upwards [hg] with n hn
    rw [hmA n] at hn
    rw [← ENNReal.coe_le_coe]
    simpa [ENNReal.coe_pow] using hn
  have hpos_m : ∀ᶠ n : ℕ in atTop, 0 < m n := by
    filter_upwards [hg_m, eventually_ge_atTop 1] with n hn hn1
    have h1 : (1 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn1
    have h2 : (1 : ℝ≥0) ≤ (n : ℝ≥0) ^ 2 := one_le_pow₀ h1
    exact lt_of_lt_of_le zero_lt_one (h2.trans hn)
  let d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hupper : ∀ j k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ξ ω (Set.Iic (d j) ×ˢ C n) < ∞ ∧
        |(ξ ω (Set.Iic (d j) ×ˢ C n)).toReal / (m n : ℝ) - (d j : ℝ)| <
          (1 : ℝ) / (k + 1) := by
    intro j k
    have hZ : ∀ n, HasLaw (fun ω => ξ ω (Set.Iic (d j) ×ˢ C n))
        ((poissonMeasure ((d j) * m n)).map (Nat.cast : ℕ → ℝ≥0∞)) P := fun n =>
      hasLaw_endpoint hξ hCmeas hmC measurableSet_Iic
        (Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic (d j)) n
    exact ae_eventually_poisson_div_close hZ (fun _ => rfl) hpos_m hg_m (by positivity)
  have hlower : ∀ j k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ξ ω (Set.Iio (d j) ×ˢ B n) < ∞ ∧
        |(ξ ω (Set.Iio (d j) ×ˢ B n)).toReal / (m n : ℝ) - (d j : ℝ)| <
          (1 : ℝ) / (k + 1) := by
    intro j k
    have hZ : ∀ n, HasLaw (fun ω => ξ ω (Set.Iio (d j) ×ˢ B n))
        ((poissonMeasure ((d j) * m n)).map (Nat.cast : ℕ → ℝ≥0∞)) P := fun n =>
      hasLaw_endpoint hξ hBmeas hmB measurableSet_Iio
        (lebesgueNNReal_Iio (d j)) n
    exact ae_eventually_poisson_div_close hZ (fun _ => rfl) hpos_m hg_m (by positivity)
  have hall : ∀ᵐ ω ∂P, ∀ j k : ℕ, ∀ᶠ n in atTop,
      (ξ ω (Set.Iic (d j) ×ˢ C n) < ∞ ∧
        |(ξ ω (Set.Iic (d j) ×ˢ C n)).toReal / (m n : ℝ) - (d j : ℝ)| <
          (1 : ℝ) / (k + 1)) ∧
      (ξ ω (Set.Iio (d j) ×ˢ B n) < ∞ ∧
        |(ξ ω (Set.Iio (d j) ×ˢ B n)).toReal / (m n : ℝ) - (d j : ℝ)| <
          (1 : ℝ) / (k + 1)) := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro k
    filter_upwards [hupper j k, hlower j k] with ω hup hlo
    filter_upwards [hup, hlo] with n hupn hlon
    exact ⟨hupn, hlon⟩
  filter_upwards [hall] with ω hω
  intro R ε hε
  by_cases hεtop : ε = ∞
  · subst hεtop
    filter_upwards with n
    intro s _ z _ _
    exact le_top
  · have hεR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    let δ : ℝ := ε.toReal / 6
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨F, hF⟩ := exists_finset_dense_bracket (d := d) hd (R := (R : ℝ)) (δ := δ) hδ
    have hF_ev : ∀ᶠ n in atTop, ∀ j ∈ F,
        (ξ ω (Set.Iic (d j) ×ˢ C n) < ∞ ∧
          |(ξ ω (Set.Iic (d j) ×ˢ C n)).toReal / (m n : ℝ) - (d j : ℝ)| <
            (1 : ℝ) / (k + 1)) ∧
        (ξ ω (Set.Iio (d j) ×ˢ B n) < ∞ ∧
          |(ξ ω (Set.Iio (d j) ×ˢ B n)).toReal / (m n : ℝ) - (d j : ℝ)| <
            (1 : ℝ) / (k + 1)) := by
      rw [eventually_all_finset]
      intro j _
      exact hω j k
    filter_upwards [hF_ev, hpos_m] with n hbounds hposn
    intro s hsR z hzlo hzhi
    let sR : ℝ := (s : ℝ)
    have hs0 : 0 ≤ sR := s.coe_nonneg
    have hsR' : sR ≤ (R : ℝ) := by exact_mod_cast hsR
    obtain ⟨a, b, ha, hb, hab, hsb, hba⟩ := hF sR hs0 hsR'
    have hL_le_z : ξ ω (Set.Iio s ×ˢ B n) ≤ z := by
      refine le_trans ?_ hzlo
      exact measure_mono (Set.prod_mono_right (hBsub n))
    have hz_le_U : z ≤ ξ ω (Set.Iic s ×ˢ C n) := by
      refine le_trans hzhi ?_
      exact measure_mono (Set.prod_mono_right (hCsup n))
    obtain ⟨jb, hjb, hb_eq⟩ := hb
    have hsb_nn : s ≤ d jb := by
      rw [hb_eq] at hsb
      exact_mod_cast hsb
    have hU_le : ξ ω (Set.Iic s ×ˢ C n) ≤ ξ ω (Set.Iic (d jb) ×ˢ C n) :=
      measure_mono (Set.prod_mono (Set.Iic_subset_Iic.2 hsb_nn) (Set.Subset.refl _))
    have hZU_lt : ξ ω (Set.Iic (d jb) ×ˢ C n) < ∞ := (hbounds jb hjb).1.1
    have hU_lt : ξ ω (Set.Iic s ×ˢ C n) < ∞ := lt_of_le_of_lt hU_le hZU_lt
    have hz_lt : z < ∞ := lt_of_le_of_lt hz_le_U hU_lt
    have hL_lt : ξ ω (Set.Iio s ×ˢ B n) < ∞ := lt_of_le_of_lt hL_le_z hz_lt
    have hz_ne : z ≠ ∞ := hz_lt.ne
    have hL_ne : ξ ω (Set.Iio s ×ˢ B n) ≠ ∞ := hL_lt.ne
    have hU_ne : ξ ω (Set.Iic s ×ˢ C n) ≠ ∞ := hU_lt.ne
    have hmR : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hposn
    let η : ℝ := (1 : ℝ) / (k + 1)
    have hη : 0 < η := by dsimp [η]; positivity
    have hL_lower : (a : ℝ) - η ≤ (ξ ω (Set.Iio s ×ˢ B n)).toReal / (m n : ℝ) := by
      rcases ha with rfl | ⟨ja, hja, ha_eq⟩
      · have hnonneg : (0 : ℝ) ≤ (ξ ω (Set.Iio s ×ˢ B n)).toReal / (m n : ℝ) :=
          div_nonneg ENNReal.toReal_nonneg hmR.le
        have h0 : (0 : ℝ) - η ≤ 0 := by linarith
        exact h0.trans hnonneg
      · rw [ha_eq] at hab
        have hle_nn : d ja ≤ s := by exact_mod_cast hab
        have hlo : ξ ω (Set.Iio (d ja) ×ˢ B n) ≤ ξ ω (Set.Iio s ×ˢ B n) :=
          measure_mono (Set.prod_mono (Set.Iio_subset_Iio hle_nn) (Set.Subset.refl _))
        have htoReal_le : (ξ ω (Set.Iio (d ja) ×ˢ B n)).toReal ≤
            (ξ ω (Set.Iio s ×ˢ B n)).toReal :=
          ENNReal.toReal_mono hL_ne hlo
        have hclose : |(ξ ω (Set.Iio (d ja) ×ˢ B n)).toReal / (m n : ℝ) - (d ja : ℝ)| < η :=
          (hbounds ja hja).2.2
        have hlower' : (d ja : ℝ) - η <
            (ξ ω (Set.Iio (d ja) ×ˢ B n)).toReal / (m n : ℝ) := by
          have := (abs_lt.mp hclose).1
          linarith
        have hdivle : (ξ ω (Set.Iio (d ja) ×ˢ B n)).toReal / (m n : ℝ) ≤
            (ξ ω (Set.Iio s ×ˢ B n)).toReal / (m n : ℝ) :=
          div_le_div_of_nonneg_right htoReal_le hmR.le
        rw [ha_eq]
        linarith
    have hU_upper : (ξ ω (Set.Iic s ×ˢ C n)).toReal / (m n : ℝ) ≤ (b : ℝ) + η := by
      have htoReal_le : (ξ ω (Set.Iic s ×ˢ C n)).toReal ≤
          (ξ ω (Set.Iic (d jb) ×ˢ C n)).toReal :=
        ENNReal.toReal_mono hZU_lt.ne hU_le
      have hclose : |(ξ ω (Set.Iic (d jb) ×ˢ C n)).toReal / (m n : ℝ) - (d jb : ℝ)| < η :=
        (hbounds jb hjb).1.2
      have hupper' : (ξ ω (Set.Iic (d jb) ×ˢ C n)).toReal / (m n : ℝ) < (d jb : ℝ) + η := by
        have := (abs_lt.mp hclose).2
        linarith
      have hdivle : (ξ ω (Set.Iic s ×ˢ C n)).toReal / (m n : ℝ) ≤
          (ξ ω (Set.Iic (d jb) ×ˢ C n)).toReal / (m n : ℝ) :=
        div_le_div_of_nonneg_right htoReal_le hmR.le
      rw [hb_eq]
      linarith
    have hz_lower : (a : ℝ) - η ≤ z.toReal / (m n : ℝ) := by
      have hLz_real : (ξ ω (Set.Iio s ×ˢ B n)).toReal ≤ z.toReal :=
        ENNReal.toReal_mono hz_ne hL_le_z
      have hdivle : (ξ ω (Set.Iio s ×ˢ B n)).toReal / (m n : ℝ) ≤ z.toReal / (m n : ℝ) :=
        div_le_div_of_nonneg_right hLz_real hmR.le
      linarith
    have hz_upper : z.toReal / (m n : ℝ) ≤ (b : ℝ) + η := by
      have hzU_real : z.toReal ≤ (ξ ω (Set.Iic s ×ˢ C n)).toReal :=
        ENNReal.toReal_mono hU_ne hz_le_U
      have hdivle : z.toReal / (m n : ℝ) ≤ (ξ ω (Set.Iic s ×ˢ C n)).toReal / (m n : ℝ) :=
        div_le_div_of_nonneg_right hzU_real hmR.le
      linarith
    have habs : |z.toReal / (m n : ℝ) - sR| < 2 * δ + η := by
      rw [abs_lt]
      constructor <;> linarith
    have h3δ : 2 * δ + η < ε.toReal := by
      dsimp [δ]
      have hk' : η < ε.toReal / 6 := hk
      linarith
    have hlt : |z.toReal / (m n : ℝ) - sR| < ε.toReal := habs.trans h3δ
    rw [hmA n]
    let r0 : ℝ≥0 := (z / (m n : ℝ≥0∞)).toNNReal
    have hzdiv_lt : z / (m n : ℝ≥0∞) < ∞ :=
      ENNReal.div_lt_top hz_ne (by
        have : (0 : ℝ≥0) < m n := hposn
        exact_mod_cast this.ne')
    have hr0_eq : (r0 : ℝ≥0∞) = z / (m n : ℝ≥0∞) := ENNReal.coe_toNNReal hzdiv_lt.ne
    have hr0_real : (r0 : ℝ) = z.toReal / (m n : ℝ) := by
      change (z / (m n : ℝ≥0∞)).toReal = _
      rw [ENNReal.toReal_div]
      rfl
    have hdist : edist r0 s = ENNReal.ofReal |(r0 : ℝ) - (s : ℝ)| := by
      rw [edist_dist, NNReal.dist_eq]
    rw [← hr0_eq, ENNReal.edist_coe, hdist, hr0_real]
    rw [← ENNReal.ofReal_toReal hεtop]
    exact ENNReal.ofReal_le_ofReal hlt.le

end Kallenberg.Internal.LocalTime
