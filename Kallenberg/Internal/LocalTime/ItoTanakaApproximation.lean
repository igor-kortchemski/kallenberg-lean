/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.ProcessCompositionIntegrands
public import Kallenberg.Internal.LocalTime.ConvexSecondDerivativeMeasure
public import Kallenberg.Internal.LocalTime.UniformLocalTimeLevels
public import Kallenberg.Internal.LocalTime.LeftSignOccupationMeasure
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralConvergence
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Topology.Order.Monotone

/-! # Auxiliary results: The formula of Itô and Tanaka

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ItoTanaka`.

For one convex function `g`, the left derivative `D` is replaced by the step function whose value at
`x` is the value of `D` at the largest point of the grid of mesh `2⁻ⁿ` that lies strictly below `x`.
For this step function the formula is a finite combination of the formulas of Tanaka at the levels
of the grid. The limit uses dominated convergence, for the stochastic integral and for the integral
over the levels. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

/-! ### The left derivative of a convex function -/

/-- A convex function on `ℝ` is differentiable at the points of continuity of its left derivative.
-/
private lemma hasDerivAt_of_continuousAt_leftDeriv {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : ℝ}
    (hx : ContinuousAt (fun z ↦ derivWithin f (Set.Iio z) z) x) : HasDerivAt f (derivWithin f (Set.Iio x) x) x := by
  have hl : HasDerivWithinAt f (derivWithin f (Set.Iio x) x) (Set.Iio x) x :=
    hf.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)
  have hr : HasDerivWithinAt f (derivWithin f (Set.Ioi x) x) (Set.Ioi x) x :=
    hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  have heq : derivWithin f (Set.Ioi x) x = derivWithin f (Set.Iio x) x := by
    refine le_antisymm ?_ (hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
    refine ge_of_tendsto (hx.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi x))) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hf.rightDeriv_le_slope_of_mem_interior (by simp) (Set.mem_univ y) hy).trans
      (hf.slope_le_leftDeriv_of_mem_interior (Set.mem_univ x) (by simp) hy)
  rw [heq] at hr
  have h := hl.Iic_of_Iio.union hr.Ici_of_Ioi
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h

/-- A convex function on `ℝ` is the integral of its left derivative. -/
theorem integral_leftDeriv_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (a b : ℝ) :
    ∫ x in a..b, derivWithin f (Set.Iio x) x = f b - f a := by
  have hfcont : Continuous f := by simpa using hf.continuousOn isOpen_univ
  refine integral_eq_of_hasDerivAt_off_countable f _ hf.monotone_leftDeriv_of_univ.countable_not_continuousAt
    hfcont.continuousOn (fun x hx ↦ hasDerivAt_of_continuousAt_leftDeriv hf ?_)
    hf.monotone_leftDeriv_of_univ.intervalIntegrable
  simpa using hx.2

/-- The indicator function of `(a, ∞)` is nondecreasing. -/
private lemma monotone_ite_lt (a : ℝ) : Monotone fun y : ℝ ↦ if a < y then (1 : ℝ) else 0 := by
  intro y z hyz
  by_cases h1 : a < y
  · simp [h1, h1.trans_le hyz]
  · simp only [h1, ite_false]
    split_ifs <;> norm_num

/-- The positive part `(x - a)⁺` is the integral of the indicator function of `(a, ∞)`. -/
private lemma integral_ite_lt (a x : ℝ) :
    ∫ y in (0 : ℝ)..x, (if a < y then (1 : ℝ) else 0) = max (x - a) 0 - max (0 - a) 0 := by
  refine integral_eq_of_hasDerivAt_off_countable (fun y ↦ max (y - a) 0) _ (Set.countable_singleton a)
    (by fun_prop) (fun y hy ↦ ?_) (monotone_ite_lt a).intervalIntegrable
  have hya : y ≠ a := by simpa using hy.2
  rcases lt_or_gt_of_ne hya with h | h
  · rw [ite_eq_right h.le.not_gt]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with z hz
    exact max_eq_right (sub_nonpos.2 (le_of_lt hz))
  · rw [ite_eq_left h]
    refine ((hasDerivAt_id y).sub_const a).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with z hz
    exact max_eq_left (sub_nonneg.2 (le_of_lt hz))

/-! ### The dyadic grid -/

/-- The point of index `i` of the grid of mesh `2⁻ⁿ` that starts at `-n`. -/
private noncomputable def gridPoint (n i : ℕ) : ℝ := -n + i / 2 ^ n

/-- The number of cells of the grid of mesh `2⁻ⁿ` on `[-n, n)`. -/
private def gridSize (n : ℕ) : ℕ := 2 * n * 2 ^ n

private lemma gridPoint_zero (n : ℕ) : gridPoint n 0 = -n := by simp [gridPoint]

private lemma gridPoint_gridSize (n : ℕ) : gridPoint n (gridSize n) = n := by
  have : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [gridPoint, gridSize]
  push_cast
  field_simp
  ring

private lemma gridPoint_succ (n i : ℕ) : gridPoint n (i + 1) = gridPoint n i + ((2 : ℝ) ^ n)⁻¹ := by
  simp only [gridPoint]
  push_cast
  ring

private lemma monotone_gridPoint (n : ℕ) : Monotone (gridPoint n) :=
  monotone_nat_of_le_succ fun i ↦ by
    rw [gridPoint_succ]
    exact le_add_of_nonneg_right (by positivity)

private lemma tendsto_mesh : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
  simpa only [inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num))

private lemma mesh_le_one (n : ℕ) : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-- A telescoping sum over the grid points strictly below `x`: it stops at the last of these points.
-/
private lemma exists_sum_ite_eq {b : ℕ → ℝ} (hb : Monotone b) (F : ℕ → ℝ) (x : ℝ) (M : ℕ) :
    ∃ j ≤ M, ∑ i ∈ Finset.range M, (F (i + 1) - F i) * (if b (i + 1) < x then 1 else 0) = F j - F 0 ∧
      (j = 0 ∨ b j < x) ∧ (j < M → x ≤ b (j + 1)) := by
  induction M with
  | zero => exact ⟨0, le_rfl, by simp, Or.inl rfl, fun h ↦ absurd h (lt_irrefl 0)⟩
  | succ M ih =>
    obtain ⟨j, hj, hsum, h1, h2⟩ := ih
    rw [Finset.sum_range_succ, hsum]
    by_cases hx : b (M + 1) < x
    · have hjM : j = M := by
        by_contra hne
        have hlt : j < M := lt_of_le_of_ne hj hne
        exact absurd ((h2 hlt).trans (hb (by omega))) hx.not_ge
      refine ⟨M + 1, le_rfl, ?_, Or.inr hx, fun h ↦ absurd h (lt_irrefl _)⟩
      rw [ite_eq_left hx, hjM]
      ring
    · refine ⟨j, hj.trans (Nat.le_succ M), ?_, h1, fun h ↦ ?_⟩
      · rw [ite_eq_right hx]
        ring
      · rcases hj.lt_or_eq with hlt | heq
        · exact h2 hlt
        · rw [heq]
          exact not_lt.1 hx

/-- The step function whose value at `x` is the value of `D` at the largest grid point strictly
below `x`. -/
private noncomputable def gridStep (D : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  D (-n) + ∑ i ∈ Finset.range (gridSize n),
    (D (gridPoint n (i + 1)) - D (gridPoint n i)) * (if gridPoint n (i + 1) < x then 1 else 0)

/-- The values of `gridStep` are values of `D` at grid points. -/
private lemma exists_gridStep_eq (D : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ∃ y : ℝ, gridStep D n x = D y ∧ (y = -n ∨ y < x) ∧ (y = n ∨ x ≤ y + ((2 : ℝ) ^ n)⁻¹) := by
  obtain ⟨j, hj, hsum, h1, h2⟩ := exists_sum_ite_eq (monotone_gridPoint n) (fun i ↦ D (gridPoint n i)) x (gridSize n)
  refine ⟨gridPoint n j, ?_, ?_, ?_⟩
  · rw [gridStep, hsum, gridPoint_zero]
    ring
  · rcases h1 with rfl | h1
    · exact Or.inl (gridPoint_zero n)
    · exact Or.inr h1
  · rcases hj.lt_or_eq with hlt | rfl
    · exact Or.inr (gridPoint_succ n j ▸ h2 hlt)
    · exact Or.inl (gridPoint_gridSize n)

/-- The step functions converge at every point to the left-continuous function `D`. -/
private lemma tendsto_gridStep {D : ℝ → ℝ} {x : ℝ} (hD : Tendsto D (𝓝[<] x) (𝓝 (D x))) :
    Tendsto (fun n ↦ gridStep D n x) atTop (𝓝 (D x)) := by
  choose y hy h1 h2 using fun n ↦ exists_gridStep_eq D n x
  simp only [hy]
  have hev : ∀ᶠ n : ℕ in atTop, y n < x ∧ x - ((2 : ℝ) ^ n)⁻¹ ≤ y n := by
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : |x| < n := hN.trans_le (by exact_mod_cast hn)
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hn'
    have hlt : y n < x := by
      rcases h1 n with h | h
      · rwa [h]
      · exact h
    refine ⟨hlt, ?_⟩
    rcases h2 n with h | h
    · exact absurd (h ▸ hlt) hx2.not_gt
    · linarith
  refine hD.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun n h ↦ h.1⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ ↦ x - ((2 : ℝ) ^ n)⁻¹) (h := fun _ ↦ x) ?_
    tendsto_const_nhds (hev.mono fun n h ↦ h.2) (hev.mono fun n h ↦ h.1.le)
  simpa using tendsto_const_nhds.sub tendsto_mesh

/-- The step functions are bounded by one function that is bounded on bounded sets. -/
private lemma abs_gridStep_le {D : ℝ → ℝ} (hD : Monotone D) (n : ℕ) (x : ℝ) :
    |gridStep D n x| ≤ |D (-|x| - 1)| + |D (|x| + 1)| := by
  obtain ⟨y, hy, h1, h2⟩ := exists_gridStep_eq D n x
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx := neg_abs_le x
  have hx' := le_abs_self x
  have h0 := abs_nonneg x
  have hm := mesh_le_one n
  have hu : y ≤ |x| + 1 := by rcases h1 with h | h <;> linarith
  have hl : -|x| - 1 ≤ y := by rcases h2 with h | h <;> linarith
  rw [hy, abs_le]
  constructor
  · linarith [hD hl, neg_abs_le (D (-|x| - 1)), abs_nonneg (D (|x| + 1))]
  · linarith [hD hu, le_abs_self (D (|x| + 1)), abs_nonneg (D (-|x| - 1))]

/-- The step functions are Borel measurable. -/
private lemma measurable_gridStep (D : ℝ → ℝ) (n : ℕ) : Measurable (gridStep D n) := by
  unfold gridStep
  refine measurable_const.add (Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.mul ?_)
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- The primitive of the step function. -/
private noncomputable def gridPrim (D : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  D (-n) * x + ∑ i ∈ Finset.range (gridSize n),
    (D (gridPoint n (i + 1)) - D (gridPoint n i)) * max (x - gridPoint n (i + 1)) 0

private lemma integral_gridStep (D : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ∫ y in (0 : ℝ)..x, gridStep D n y = gridPrim D n x - gridPrim D n 0 := by
  have hint (a : ℝ) : IntervalIntegrable (fun y : ℝ ↦ if a < y then (1 : ℝ) else 0) volume 0 x :=
    (monotone_ite_lt a).intervalIntegrable
  have hsum := IntervalIntegrable.sum (Finset.range (gridSize n))
    fun i _ ↦ (hint (gridPoint n (i + 1))).const_mul (D (gridPoint n (i + 1)) - D (gridPoint n i))
  rw [Finset.sum_fn] at hsum
  unfold gridStep gridPrim
  rw [intervalIntegral.integral_add intervalIntegrable_const hsum,
    intervalIntegral.integral_finsetSum fun i _ ↦ (hint _).const_mul _]
  simp only [intervalIntegral.integral_const_mul, integral_ite_lt, intervalIntegral.integral_const, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- The increments of the primitives of the step functions converge to the increments of the convex
function. -/
private lemma tendsto_gridPrim {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (x : ℝ) :
    Tendsto (fun n ↦ gridPrim (fun z ↦ derivWithin g (Set.Iio z) z) n x - gridPrim (fun z ↦ derivWithin g (Set.Iio z) z) n 0)
      atTop (𝓝 (g x - g 0)) := by
  have hmono := hg.monotone_leftDeriv_of_univ
  simp only [← integral_gridStep, ← integral_leftDeriv_of_convexOn hg 0 x]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ |derivWithin g (Set.Iio (-|x| - 1)) (-|x| - 1)| + |derivWithin g (Set.Iio (|x| + 1)) (|x| + 1)| +
      (|derivWithin g (Set.Iio (-|x| - 1)) (-|x| - 1)| + |derivWithin g (Set.Iio (|x| + 1)) (|x| + 1)|))
    (Eventually.of_forall fun n ↦ (measurable_gridStep _ n).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun y hy ↦ ?_) intervalIntegrable_const
    (ae_of_all _ fun y _ ↦ tendsto_gridStep (tendsto_leftDeriv_nhdsLT_of_convexOn hg y))
  have hyx : |y| ≤ |x| := by
    have := Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hy)
    simpa using this
  obtain ⟨z, hz, h1, h2⟩ := exists_gridStep_eq (fun z ↦ derivWithin g (Set.Iio z) z) n y
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hy1 := neg_abs_le y
  have hy2 := le_abs_self y
  have h0 := abs_nonneg y
  have hm := mesh_le_one n
  have hu : z ≤ |x| + 1 := by rcases h1 with h | h <;> linarith
  have hl : -|x| - 1 ≤ z := by rcases h2 with h | h <;> linarith
  have h3 := hmono hu
  have h4 := hmono hl
  dsimp only at h3 h4 hz
  rw [hz, Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (derivWithin g (Set.Iio (-|x| - 1)) (-|x| - 1)), abs_nonneg (derivWithin g (Set.Iio (|x| + 1)) (|x| + 1)),
      abs_nonneg (derivWithin g (Set.Iio (-|x| - 1)) (-|x| - 1))]
  · linarith [le_abs_self (derivWithin g (Set.Iio (|x| + 1)) (|x| + 1)), abs_nonneg (derivWithin g (Set.Iio (|x| + 1)) (|x| + 1)),
      abs_nonneg (derivWithin g (Set.Iio (-|x| - 1)) (-|x| - 1))]

/-! ### The integral over the levels -/

/-- The measure of a convex function on `ℝ` is locally finite. -/
theorem isLocallyFiniteMeasure_secondDerivMeasure {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    IsLocallyFiniteMeasure hf.secondDerivMeasure := by
  unfold ConvexOn.secondDerivMeasure
  infer_instance

/-- A step function over consecutive half-open cells takes at each point the value of the cell of
this point. -/
private lemma sum_indicator_Ico_eq {b : ℕ → ℝ} (hb : Monotone b) (c : ℕ → ℝ) (x : ℝ) (M : ℕ) :
    (x ∉ Set.Ico (b 0) (b M) ∧ ∑ i ∈ Finset.range M, (Set.Ico (b i) (b (i + 1))).indicator (fun _ ↦ c i) x = 0) ∨
      ∃ i < M, x ∈ Set.Ico (b i) (b (i + 1)) ∧
        ∑ i ∈ Finset.range M, (Set.Ico (b i) (b (i + 1))).indicator (fun _ ↦ c i) x = c i := by
  induction M with
  | zero => exact Or.inl (by simp)
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases hx : x ∈ Set.Ico (b M) (b (M + 1))
    · refine Or.inr ⟨M, Nat.lt_succ_self M, hx, ?_⟩
      rw [Set.indicator_of_mem hx]
      rcases ih with ⟨-, h⟩ | ⟨i, hi, hxi, -⟩
      · rw [h, zero_add]
      · exact absurd (hxi.2.trans_le (hb hi)) hx.1.not_gt
    · rw [Set.indicator_of_notMem hx, add_zero]
      rcases ih with ⟨h1, h⟩ | ⟨i, hi, hxi, h⟩
      · refine Or.inl ⟨fun h2 ↦ ?_, h⟩
        rcases lt_or_ge x (b M) with h3 | h3
        · exact h1 ⟨h2.1, h3⟩
        · exact hx ⟨h3, h2.2⟩
      · exact Or.inr ⟨i, hi.trans (Nat.lt_succ_self M), hxi, h⟩

/-- For a bounded right-continuous function `l` that vanishes outside a bounded set, the sums of the
values of `l` at the right end points of the cells, weighted by the masses of the cells, converge to
the integral of `l`. -/
private lemma tendsto_sum_gridPoint {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) {l : ℝ → ℝ}
    (hl : ∀ x, Tendsto l (𝓝[>] x) (𝓝 (l x))) {C K : ℝ} (hC : ∀ a, |l a| ≤ C) (hK : ∀ a ∉ Set.Icc (-K) K, l a = 0) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range (gridSize n),
      (derivWithin g (Set.Iio (gridPoint n (i + 1))) (gridPoint n (i + 1)) -
        derivWithin g (Set.Iio (gridPoint n i)) (gridPoint n i)) * l (gridPoint n (i + 1)))
      atTop (𝓝 (∫ x, l x ∂hg.secondDerivMeasure)) := by
  have hfin := isLocallyFiniteMeasure_secondDerivMeasure hg
  let s : ℕ → ℕ → Set ℝ := fun n i ↦ Set.Ico (gridPoint n i) (gridPoint n (i + 1))
  let h : ℕ → ℝ → ℝ := fun n x ↦ ∑ i ∈ Finset.range (gridSize n), (s n i).indicator (fun _ ↦ l (gridPoint n (i + 1))) x
  have hlt (n i : ℕ) : hg.secondDerivMeasure (s n i) < ∞ :=
    (measure_mono Set.Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have hint (n : ℕ) : ∫ x, h n x ∂hg.secondDerivMeasure = ∑ i ∈ Finset.range (gridSize n),
      (derivWithin g (Set.Iio (gridPoint n (i + 1))) (gridPoint n (i + 1)) -
        derivWithin g (Set.Iio (gridPoint n i)) (gridPoint n i)) * l (gridPoint n (i + 1)) := by
    have hle (i : ℕ) : gridPoint n i ≤ gridPoint n (i + 1) := monotone_gridPoint n (Nat.le_succ i)
    rw [integral_finsetSum _ fun i _ ↦ (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (hlt n i).ne)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const _ measurableSet_Ico, Measure.real, (secondDerivMeasure_Ico hg).1 _ _,
      ENNReal.toReal_ofReal (sub_nonneg.2 (hg.monotone_leftDeriv_of_univ (hle i))), smul_eq_mul]
  have hval (n : ℕ) (x : ℝ) : (x ∉ Set.Ico (-(n : ℝ)) n ∧ h n x = 0) ∨ ∃ y, x < y ∧ y ≤ x + ((2 : ℝ) ^ n)⁻¹ ∧ h n x = l y := by
    rcases sum_indicator_Ico_eq (monotone_gridPoint n) (fun i ↦ l (gridPoint n (i + 1))) x (gridSize n) with
      ⟨h1, h2⟩ | ⟨i, -, h1, h2⟩
    · rw [gridPoint_zero, gridPoint_gridSize] at h1
      exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨gridPoint n (i + 1), h1.2, ?_, h2⟩
      rw [gridPoint_succ]
      linarith [h1.1]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  simp only [← hint]
  refine tendsto_integral_of_dominated_convergence ((Set.Icc (-K - 1) K).indicator fun _ ↦ C) (fun n ↦ ?_)
    ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const isCompact_Icc.measure_lt_top.ne))
    (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · exact (Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.indicator measurableSet_Ico).aestronglyMeasurable
  · rcases hval n x with ⟨-, h0⟩ | ⟨y, h1, h2, h3⟩
    · rw [h0, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ hC0) x
    · rw [h3]
      by_cases hy : y ∈ Set.Icc (-K) K
      · have hm := mesh_le_one n
        rw [Set.indicator_of_mem (show x ∈ Set.Icc (-K - 1) K from ⟨by linarith [hy.1], h1.le.trans hy.2⟩)]
        exact hC y
      · rw [hK y hy, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ hC0) x
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hl x (Metric.ball_mem_nhds (l x) hε))
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    obtain ⟨N', hN'⟩ := eventually_atTop.1 (tendsto_mesh.eventually (gt_mem_nhds (sub_pos.2 hu)))
    refine ⟨max N N', fun n hn ↦ ?_⟩
    have hn1 : |x| < n := hN.trans_le (by exact_mod_cast (le_max_left N N').trans hn)
    have hn2 := hN' n ((le_max_right N N').trans hn)
    rcases hval n x with ⟨h0, -⟩ | ⟨y, h1, h2, h3⟩
    · exact absurd ⟨(abs_lt.1 hn1).1.le, (abs_lt.1 hn1).2⟩ h0
    · rw [h3]
      exact hsub ⟨h1, by linarith⟩

/-! ### The formula for one convex function -/

/-- A nondecreasing function on `ℝ` is bounded on bounded sets. -/
theorem exists_abs_le_of_monotone {D : ℝ → ℝ} (hD : Monotone D) (r : ℝ) : ∃ C : ℝ, ∀ x, |x| ≤ r → |D x| ≤ C := by
  refine ⟨|D (-r)| + |D r|, fun x hx ↦ ?_⟩
  have h1 := hD (abs_le.1 hx).1
  have h2 := hD (abs_le.1 hx).2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (D (-r)), abs_nonneg (D r)]
  · linarith [le_abs_self (D r), abs_nonneg (D (-r))]

/-- The left derivative of a convex function on `ℝ` is bounded on bounded sets. -/
theorem exists_abs_leftDeriv_le_of_convexOn {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (r : ℝ) :
    ∃ C : ℝ, ∀ x, |x| ≤ r → |derivWithin g (Set.Iio x) x| ≤ C :=
  exists_abs_le_of_monotone hg.monotone_leftDeriv_of_univ r

/-- For a difference of two convex functions, the left derivative is the difference of the left
derivatives. -/
theorem leftDeriv_sub_of_convexOn {g k : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hk : ConvexOn ℝ Set.univ k) (x : ℝ) :
    derivWithin (fun y ↦ g y - k y) (Set.Iio x) x =
      derivWithin g (Set.Iio x) x - derivWithin k (Set.Iio x) x := by
  have h1 : HasDerivWithinAt g (derivWithin g (Set.Iio x) x) (Set.Iio x) x :=
    hg.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)
  have h2 : HasDerivWithinAt k (derivWithin k (Set.Iio x) x) (Set.Iio x) x :=
    hk.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)
  exact (h1.fun_sub h2).derivWithin (uniqueDiffWithinAt_Iio x)

/-- The left derivative of a difference of two convex functions is Borel measurable. -/
theorem measurable_leftDeriv_sub_of_convexOn {g k : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hk : ConvexOn ℝ Set.univ k) :
    Measurable fun x ↦ derivWithin (fun y ↦ g y - k y) (Set.Iio x) x := by
  have h : (fun x ↦ derivWithin (fun y ↦ g y - k y) (Set.Iio x) x) =
      fun x ↦ derivWithin g (Set.Iio x) x - derivWithin k (Set.Iio x) x := by
    funext x
    exact leftDeriv_sub_of_convexOn hg hk x
  rw [h]
  exact hg.monotone_leftDeriv_of_univ.measurable.sub hk.monotone_leftDeriv_of_univ.measurable

/-- The left derivative of a difference of two convex functions is bounded on bounded sets. -/
theorem exists_abs_leftDeriv_sub_le_of_convexOn {g k : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hk : ConvexOn ℝ Set.univ k) (r : ℝ) :
    ∃ C : ℝ, ∀ x, |x| ≤ r → |derivWithin (fun y ↦ g y - k y) (Set.Iio x) x| ≤ C := by
  obtain ⟨Cg, hCg⟩ := exists_abs_leftDeriv_le_of_convexOn hg r
  obtain ⟨Ck, hCk⟩ := exists_abs_leftDeriv_le_of_convexOn hk r
  refine ⟨Cg + Ck, fun x hx ↦ ?_⟩
  rw [leftDeriv_sub_of_convexOn hg hk x]
  exact (abs_sub _ _).trans (add_le_add (hCg x hx) (hCk x hx))

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- The integral of the constant `1` with respect to a continuous semi-martingale `X` is `X - X_0`.
-/
theorem isSemimartingaleIntegral_one (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X) :
    IsSemimartingaleIntegral 𝓕 P X (fun _ _ ↦ 1) fun t ω ↦ X t ω - X 0 ω := by
  obtain ⟨J, hJ⟩ := exists_isSemimartingaleIntegral_comp h𝓕 hX (h := fun _ ↦ 1) measurable_const
    fun r ↦ ⟨1, fun x _ ↦ by simp⟩
  obtain ⟨⟨Q, hQ⟩, -⟩ := exists_isSemimartingaleCovariation_and_unique h𝓕 hX hX
  have hJ' : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ deriv (fun x : ℝ ↦ x) (X t ω)) J := by simpa using hJ
  have hito := ito_formula_real h𝓕 (f := fun x : ℝ ↦ x) contDiff_id hJ' hQ
  refine IsSemimartingaleIntegral.congr h𝓕 hJ (Indistinguishable.refl P X) ?_
  filter_upwards [hito] with ω hω t
  have h0 : finiteVariationIntegral (fun s ω ↦ deriv (deriv fun x : ℝ ↦ x) (X s ω)) Q t ω = 0 := by
    simp [finiteVariationIntegral, pathIntegral]
  have h1 := hω t
  rw [h0] at h1
  linarith

/-- The formula for the primitives of the step functions: a finite combination of the formulas of
Tanaka. -/
private lemma exists_integral_gridStep (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hL : ∀ a, IsSemimartingaleLocalTime 𝓕 P X a (L a)) (D : ℝ → ℝ) (n : ℕ) :
    ∃ J : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ gridStep D n (X t ω)) J ∧
      ∀ᵐ ω ∂P, ∀ t, gridPrim D n (X t ω) - gridPrim D n (X 0 ω) =
        J t ω + 1 / 2 * ∑ i ∈ Finset.range (gridSize n),
          (D (gridPoint n (i + 1)) - D (gridPoint n i)) * L (gridPoint n (i + 1)) t ω := by
  choose T hT hLT using hL
  have h1 := isSemimartingaleIntegral_one h𝓕 hX
  let c : ℕ → ℝ := fun i ↦ (D (gridPoint n (i + 1)) - D (gridPoint n i)) / 2
  have hsum := IsSemimartingaleIntegral.finset_sum h𝓕 (Finset.range (gridSize n)) hX fun i _ ↦
    IsSemimartingaleIntegral.linear_integrand h𝓕 (hT (gridPoint n (i + 1))) h1 (c i) (c i)
  have hJ := IsSemimartingaleIntegral.linear_integrand h𝓕 h1 hsum (D (-n)) 1
  refine ⟨_, IsSemimartingaleIntegral.congr_integrand_ae_all hJ (ae_of_all _ fun ω s ↦ ?_), ?_⟩
  · simp only [gridStep, mul_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.leftSign, sub_pos, c]
    split_ifs <;> ring
  · filter_upwards [ae_all_iff.2 fun i : ℕ ↦ hLT (gridPoint n (i + 1))] with ω hω t
    have hterm : ∑ i ∈ Finset.range (gridSize n), (D (gridPoint n (i + 1)) - D (gridPoint n i)) * max (X t ω - gridPoint n (i + 1)) 0 -
        ∑ i ∈ Finset.range (gridSize n), (D (gridPoint n (i + 1)) - D (gridPoint n i)) * max (X 0 ω - gridPoint n (i + 1)) 0 =
        ∑ i ∈ Finset.range (gridSize n), (c i * T (gridPoint n (i + 1)) t ω + c i * (X t ω - X 0 ω)) +
          1 / 2 * ∑ i ∈ Finset.range (gridSize n),
            (D (gridPoint n (i + 1)) - D (gridPoint n i)) * L (gridPoint n (i + 1)) t ω := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmax (y : ℝ) : max y 0 = (|y| + y) / 2 := by
        rcases le_total y 0 with h | h
        · rw [max_eq_right h, abs_of_nonpos h]
          ring
        · rw [max_eq_left h, abs_of_nonneg h]
          ring
      rw [hω i t, hmax, hmax]
      simp only [c]
      ring
    simp only [gridPrim]
    linarith

/-- Step for Theorem 29.5 (ii) of [kallenberg2021], for one convex function `g`:
`g (X_t) - g (X_0) = ∫_0^t g'(X-) dX + (1/2) ∫ L_t^x μ_g (dx)`, almost surely at all times together,
for any version `I` of the integral. -/
theorem ito_tanaka_formula_of_convexOn (h𝓕 : 𝓕.IsCompleteFor P) {X I : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hI : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ derivWithin g (Set.Iio (X t ω)) (X t ω)) I) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, g (X t ω) - g (X 0 ω) = I t ω + 1 / 2 * ∫ x, L x t ω ∂hg.secondDerivMeasure := by
  let D : ℝ → ℝ := fun x ↦ derivWithin g (Set.Iio x) x
  have hDmono : Monotone D := hg.monotone_leftDeriv_of_univ
  have hX : IsContinuousSemimartingale 𝓕 P X := (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI).1
  obtain ⟨X', hX'ad, hX'c, hXX'⟩ := exists_continuous_indistinguishable h𝓕
    (IsContinuousSemimartingale.adapted hX).stronglyAdapted (IsContinuousSemimartingale.continuous hX)
  choose J hJ hJeq using exists_integral_gridStep h𝓕 hX hL.isSemimartingaleLocalTime D
  let u : ℝ → ℝ := fun x ↦ |D (-|x| - 1)| + |D (|x| + 1)|
  have hu : Measurable u := by
    have h1 : Measurable D := hDmono.measurable
    have h2 : Measurable fun x : ℝ ↦ -|x| - 1 := (continuous_abs.neg.sub continuous_const).measurable
    have h3 : Measurable fun x : ℝ ↦ |x| + 1 := (continuous_abs.add continuous_const).measurable
    exact (continuous_abs.measurable.comp (h1.comp h2)).add (continuous_abs.measurable.comp (h1.comp h3))
  have hub (r : ℝ) : ∃ C : ℝ, ∀ x, |x| ≤ r → |u x| ≤ C := by
    obtain ⟨C, hC⟩ := exists_abs_leftDeriv_le_of_convexOn hg (r + 1)
    refine ⟨C + C, fun x hx ↦ ?_⟩
    have h0 := abs_nonneg x
    rw [abs_of_nonneg (by positivity)]
    refine add_le_add (hC _ ?_) (hC _ ?_)
    · rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
  have hI' : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ D (X' t ω)) I :=
    IsSemimartingaleIntegral.congr_integrand_ae_all hI (hXX'.mono fun ω hω s ↦ by rw [hω s])
  have hJ' (n : ℕ) : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ gridStep D n (X' t ω)) (J n) :=
    IsSemimartingaleIntegral.congr_integrand_ae_all (hJ n) (hXX'.mono fun ω hω s ↦ by rw [hω s])
  have hlim := (tendstoInMeasure_runningSup_integral h𝓕 (X := X) (U := fun t ω ↦ u (X' t ω)) (V := fun t ω ↦ D (X' t ω))
    (W := fun n t ω ↦ gridStep D n (X' t ω))
    (isSemimartingaleIntegrand_comp_of_continuous h𝓕 hX hX'ad hX'c hu hub)
    (isStronglyProgressive_comp_of_continuous hX'ad hX'c hDmono.measurable)
    (fun n ↦ isStronglyProgressive_comp_of_continuous hX'ad hX'c (measurable_gridStep D n))
    (ae_of_all _ fun ω s ↦ tendsto_gridStep (tendsto_leftDeriv_nhdsLT_of_convexOn hg _))
    (ae_of_all _ fun ω n s ↦ abs_gridStep_le hDmono n _)).2.2 I J hI' hJ'
  obtain ⟨φ, hφ, hφlim⟩ := exists_subseq_ae_tendsto_runningSup hlim
  filter_upwards [hφlim, ae_all_iff.2 hJeq, ae_isCadlag_level_of_isSemimartingaleLocalTimeField hL,
    ae_exists_forall_abs_le_of_isSemimartingaleLocalTimeField h𝓕 hL] with ω h1 h2 h3 h4 t
  obtain ⟨C, K, -, hC, hK⟩ := h4 t
  have hJlim : Tendsto (fun k ↦ J (φ k) t ω) atTop (𝓝 (I t ω)) :=
    tendsto_sub_nhds_zero_iff.1 (tendsto_zero_of_tendsto_runningSup (h1 t) le_rfl)
  have hLlim := (tendsto_sum_gridPoint hg (l := fun a ↦ L a t ω) (fun x ↦ ((h3 t).isRightContinuous x).tendsto)
    (fun a ↦ hC a t le_rfl) fun a ha ↦ hK a ha t le_rfl).comp hφ.tendsto_atTop
  have hglim := ((tendsto_gridPrim hg (X t ω)).sub (tendsto_gridPrim hg (X 0 ω))).comp hφ.tendsto_atTop
  have h5 : g (X t ω) - g 0 - (g (X 0 ω) - g 0) = I t ω + 1 / 2 * ∫ x, L x t ω ∂hg.secondDerivMeasure := by
    refine tendsto_nhds_unique hglim ((hJlim.add (hLlim.const_mul (1 / 2))).congr fun k ↦ ?_)
    have := h2 (φ k) t
    simp only [Function.comp_apply]
    linarith
  linarith

/-- [kallenberg2021], Theorem 29.5 (ii) (Meyer, Wang): for `f = g - k` with `g` and `k` convex,
`f (X_t) - f (X_0) = ∫_0^t f'(X-) dX + (1/2) ∫ L_t^x μ_f (dx)`, almost surely at all times together,
where `f'(x-)` is the left derivative and `μ_f = μ_g - μ_k`. The null set may depend on `f`, since
`I` is any version of the integral. -/
theorem ito_tanaka_formula (h𝓕 : 𝓕.IsCompleteFor P) {X I : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) {f g k : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (hk : ConvexOn ℝ Set.univ k)
    (hf : ∀ x, f x = g x - k x)
    (hI : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ derivWithin f (Set.Iio (X t ω)) (X t ω)) I) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f (X t ω) - f (X 0 ω) =
      I t ω + 1 / 2 * (∫ x, L x t ω ∂hg.secondDerivMeasure - ∫ x, L x t ω ∂hk.secondDerivMeasure) := by
  have hX : IsContinuousSemimartingale 𝓕 P X := (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI).1
  obtain ⟨G, hG⟩ := exists_isSemimartingaleIntegral_comp h𝓕 hX hg.monotone_leftDeriv_of_univ.measurable
    (exists_abs_leftDeriv_le_of_convexOn hg)
  obtain ⟨H, hH⟩ := exists_isSemimartingaleIntegral_comp h𝓕 hX hk.monotone_leftDeriv_of_univ.measurable
    (exists_abs_leftDeriv_le_of_convexOn hk)
  have hD (x : ℝ) : 1 * derivWithin g (Set.Iio x) x + -1 * derivWithin k (Set.Iio x) x = derivWithin f (Set.Iio x) x := by
    rw [show f = fun y ↦ g y - k y from funext hf, leftDeriv_sub_of_convexOn hg hk]
    ring
  have hGH := IsSemimartingaleIntegral.congr_integrand_ae_all
    (IsSemimartingaleIntegral.linear_integrand h𝓕 hG hH 1 (-1)) (ae_of_all _ fun ω s ↦ hD (X s ω))
  filter_upwards [isSemimartingaleIntegral_unique h𝓕 hI hGH, ito_tanaka_formula_of_convexOn h𝓕 hL hg hG,
    ito_tanaka_formula_of_convexOn h𝓕 hL hk hH] with ω h1 h2 h3 t
  rw [h1 t, hf, hf]
  linarith [h2 t, h3 t]

end Stochastic

end Kallenberg.Internal.LocalTime
