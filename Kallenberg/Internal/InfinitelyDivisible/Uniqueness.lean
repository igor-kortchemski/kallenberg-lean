/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.MetricSpace.Polish

/-! # Auxiliary results ([kallenberg2021], 7.5, uniqueness)

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.LevyKhinchin`. -/

set_option linter.style.longFile 1900

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex Matrix Function
open Classical
open scoped Topology ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-- The integrand of the Lévy–Khinchin exponent of [kallenberg2021], Corollary 7.6(i). -/
noncomputable def levyKernel (u x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  cexp (⟪u, x⟫ * I) - 1 -
    {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x

/-- The real inner product of two vectors in the nonnegative orthant is nonnegative. -/
theorem inner_nonneg_of_mem_nonnegOrthant {u x : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) (hx : x ∈ nonnegOrthant d) : 0 ≤ ⟪u, x⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact mul_nonneg (hx i) (hu i)

/-- The minimum of the squared norm and one, integrated against a Lévy measure, is finite. -/
theorem integrable_min_norm_sq_one {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ min (‖x‖ ^ 2) 1) ν := by
  refine ⟨?_, ?_⟩
  · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ min (‖x‖ ^ 2) 1).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_enorm]
    have h_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖min (‖x‖ ^ 2) 1‖ₑ) =
        fun x ↦ min (‖x‖ₑ ^ 2) 1 := by
      ext x
      rw [Real.enorm_eq_ofReal (le_min (sq_nonneg _) zero_le_one)]
      rw [ENNReal.ofReal_min, ENNReal.ofReal_pow (norm_nonneg x) 2, ← ofReal_norm]
      simp
    rw [h_eq]
    exact hν.lintegral_lt_top

/-- The exponential Taylor remainder at an imaginary argument is bounded by its square times
an exponential. -/
private lemma norm_exp_mul_I_sub_one_sub_le (θ : ℝ) :
    ‖cexp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I‖ ≤ θ ^ 2 * Real.exp |θ| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((θ : ℂ) * I) 2
  have hsum : (∑ m ∈ Finset.range 2, ((θ : ℂ) * I) ^ m / m.factorial) =
      1 + (θ : ℂ) * I := by
    norm_num [Finset.sum_range_succ]
  rw [hsum] at h
  have hnorm : ‖(θ : ℂ) * I‖ = |θ| := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [hnorm] at h
  have h' : ‖cexp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I‖ ≤ |θ| ^ 2 * Real.exp |θ| := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
  simpa [sq_abs] using h'

/-- A uniform quadratic bound on the Lévy–Khinchin integrand when `‖u‖ ≤ M`. -/
theorem norm_levyKernel_le {u : EuclideanSpace ℝ (Fin d)} {M : ℝ} (hM : 0 ≤ M)
    (hu : ‖u‖ ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    ‖levyKernel u x‖ ≤ max (M ^ 2 * Real.exp M) 2 * min (‖x‖ ^ 2) 1 := by
  let θ : ℝ := ⟪u, x⟫
  have hθ : |θ| ≤ M * ‖x‖ := by
    calc
      |θ| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
      _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg x)
  have hnormθ : ‖(θ : ℂ) * I‖ = |θ| := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hC : 0 ≤ max (M ^ 2 * Real.exp M) 2 := le_trans (by norm_num) (le_max_right _ _)
  by_cases hx : ‖x‖ ≤ 1
  · have hind : {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}.indicator
        (fun x ↦ (⟪u, x⟫ : ℂ) * I) x = (θ : ℂ) * I := by
      simp [Set.indicator_of_mem, hx, θ]
    rw [levyKernel, hind]
    change ‖cexp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I‖ ≤
      max (M ^ 2 * Real.exp M) 2 * min (‖x‖ ^ 2) 1
    have hMx : |θ| ≤ M := by
      calc
        |θ| ≤ M * ‖x‖ := hθ
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hx hM
        _ = M := mul_one M
    have hbound : ‖cexp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I‖ ≤
        M ^ 2 * Real.exp M * ‖x‖ ^ 2 := by
      calc
        ‖cexp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I‖ ≤ θ ^ 2 * Real.exp |θ| :=
          norm_exp_mul_I_sub_one_sub_le θ
        _ = |θ| ^ 2 * Real.exp |θ| := by rw [sq_abs]
        _ ≤ (M * ‖x‖) ^ 2 * Real.exp M := by
          have hsq : |θ| ^ 2 ≤ (M * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hθ 2
          have hexp : Real.exp |θ| ≤ Real.exp M := Real.exp_le_exp.mpr hMx
          exact mul_le_mul hsq hexp (Real.exp_pos _).le (sq_nonneg _)
        _ = M ^ 2 * Real.exp M * ‖x‖ ^ 2 := by ring
    calc
      ‖cexp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I‖
          ≤ M ^ 2 * Real.exp M * ‖x‖ ^ 2 := hbound
      _ = M ^ 2 * Real.exp M * min (‖x‖ ^ 2) 1 := by rw [min_eq_left (pow_le_one₀ (norm_nonneg x) hx)]
      _ ≤ max (M ^ 2 * Real.exp M) 2 * min (‖x‖ ^ 2) 1 := by
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_min (sq_nonneg _) zero_le_one)
  · have hnot : x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} := hx
    have hmin : min (‖x‖ ^ 2) 1 = 1 := by
      rw [min_eq_right]
      nlinarith [norm_nonneg x]
    rw [levyKernel, Set.indicator_of_notMem hnot, sub_zero]
    have htri : ‖cexp ((θ : ℂ) * I) - 1‖ ≤ 2 := by
      calc
        ‖cexp ((θ : ℂ) * I) - 1‖ ≤ ‖cexp ((θ : ℂ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
    calc
      ‖cexp ((θ : ℂ) * I) - 1‖ ≤ 2 := htri
      _ = 2 * min (‖x‖ ^ 2) 1 := by rw [hmin, mul_one]
      _ ≤ max (M ^ 2 * Real.exp M) 2 * min (‖x‖ ^ 2) 1 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- For each fixed `x`, the Lévy–Khinchin integrand is continuous in `u`. -/
theorem continuous_levyKernel_right (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ levyKernel u x := by
  have hinner : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ (⟪u, x⟫ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)
  have h1 : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪u, x⟫ * I) :=
    Complex.continuous_exp.comp (hinner.mul continuous_const)
  have h2 : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦
      {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x := by
    by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}
    · simp only [Set.indicator_of_mem hx]
      exact hinner.mul continuous_const
    · simp only [Set.indicator_of_notMem hx]
      exact continuous_const
  exact (h1.sub continuous_const).sub h2

/-- For each fixed `u`, the Lévy–Khinchin integrand is measurable in `x`. -/
theorem measurable_levyKernel_left (u : EuclideanSpace ℝ (Fin d)) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ levyKernel u x := by
  have hinner : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ (⟪u, x⟫ : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (continuous_const.inner continuous_id).measurable
  have h1 : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪u, x⟫ * I) :=
    Complex.continuous_exp.measurable.comp (hinner.mul measurable_const)
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have h2 : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x :=
    Measurable.indicator (hinner.mul measurable_const) hset
  exact (h1.sub measurable_const).sub h2

/-- The Lévy–Khinchin exponent is continuous in the frequency variable. -/
theorem continuous_levyExponent (T : LevyTriple d) : Continuous (levyExponent T) := by
  have h_int : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ ∫ x, levyKernel u x ∂T.levy) := by
    rw [continuous_iff_continuousAt]
    intro u0
    let M : ℝ := ‖u0‖ + 1
    have hM : 0 ≤ M := by positivity
    let C : ℝ := max (M ^ 2 * Real.exp M) 2
    have hC : 0 ≤ C := le_trans (by norm_num) (le_max_right _ _)
    have hbound_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ C * min (‖x‖ ^ 2) 1) T.levy :=
      (integrable_min_norm_sq_one T.isLevyMeasure).const_mul C
    have hcont : ContinuousAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ∫ x, levyKernel u x ∂T.levy) u0 := by
      refine continuousAt_of_dominated (μ := T.levy) (F := fun u x ↦ levyKernel u x)
        (bound := fun x ↦ C * min (‖x‖ ^ 2) 1) ?_ ?_ hbound_int ?_
      · filter_upwards with u
        exact (measurable_levyKernel_left u).aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds u0 zero_lt_one] with u hu
        have huM : ‖u‖ ≤ M := by
          have hdist : ‖u - u0‖ < 1 := by simpa [dist_eq_norm] using hu
          calc
            ‖u‖ = ‖(u - u0) + u0‖ := by abel_nf
            _ ≤ ‖u - u0‖ + ‖u0‖ := norm_add_le _ _
            _ ≤ 1 + ‖u0‖ := by linarith
            _ = M := by simp [M, add_comm]
        exact ae_of_all _ fun x ↦ norm_levyKernel_le hM huM x
      · exact ae_of_all _ fun x ↦ (continuous_levyKernel_right x).continuousAt
    exact hcont
  have h_lin : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ (⟪u, T.drift⟫ : ℂ) * I := by
    have hinner : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ (⟪u, T.drift⟫ : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)
    exact hinner.mul continuous_const
  have h_quad : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦
      (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) := by
    fun_prop
  have h_quad_c : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦
      ((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) / 2 :=
    (Complex.continuous_ofReal.comp h_quad).div_const 2
  have hsum : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦
      (⟪u, T.drift⟫ * I - ((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) / 2) +
        ∫ x, levyKernel u x ∂T.levy := (h_lin.sub h_quad_c).add h_int
  convert hsum using 1
  ext u
  simp [levyExponent, levyKernel]

/-- The Lévy–Khinchin exponent vanishes at the origin. -/
theorem levyExponent_zero (T : LevyTriple d) : levyExponent T 0 = 0 := by
  simp [levyExponent]

/-- The set `2π i ℤ` is discrete in `ℂ`. -/
private lemma isDiscrete_two_pi_I_mul_int :
    IsDiscrete (Set.range fun n : ℤ ↦ (n : ℂ) * (2 * Real.pi * I)) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro y ⟨n, rfl⟩
  refine ⟨Metric.ball ((n : ℂ) * (2 * Real.pi * I)) (2 * Real.pi),
    Metric.isOpen_ball, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, m, rfl⟩
    simp only [Metric.mem_ball, dist_eq_norm] at hz
    by_contra hne
    have hmne : m ≠ n := by
      intro hmn
      apply hne
      rw [hmn]
    have hnorm : ‖(m : ℂ) * (2 * Real.pi * I) - (n : ℂ) * (2 * Real.pi * I)‖ =
        (|(m - n : ℤ)| : ℝ) * (2 * Real.pi) := by
      have hsub : (m : ℂ) * (2 * Real.pi * I) - (n : ℂ) * (2 * Real.pi * I) =
          (((m - n : ℤ) : ℂ) * ((2 * Real.pi : ℝ) * I)) := by
        push_cast
        ring
      have hnorm_real : ‖((2 * Real.pi : ℝ) : ℂ)‖ = 2 * Real.pi := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hsub, Complex.norm_mul, Complex.norm_mul, hnorm_real, Complex.norm_I, mul_one]
      simp only [Complex.norm_intCast]
    rw [hnorm] at hz
    have hle : (1 : ℝ) ≤ |(m - n : ℤ)| := by
      have h1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hmne)
      exact_mod_cast h1
    have hpos : 0 ≤ 2 * Real.pi := by positivity
    have hle' : 2 * Real.pi ≤ (|(m - n : ℤ)| : ℝ) * (2 * Real.pi) := by
      simpa using mul_le_mul_of_nonneg_right hle hpos
    linarith
  · intro hz
    subst hz
    refine ⟨?_, n, rfl⟩
    rw [Metric.mem_ball, dist_self]
    positivity

/-- Equality of the characteristic exponents after exponentiation implies equality of the
exponents. -/
theorem levyExponent_eq_of_cexp_eq {T T' : LevyTriple d}
    (h : ∀ u, cexp (levyExponent T u) = cexp (levyExponent T' u)) :
    levyExponent T = levyExponent T' := by
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ levyExponent T u - levyExponent T' u
  have hf_cont : Continuous f :=
    (continuous_levyExponent T).sub (continuous_levyExponent T')
  have hf0 : f 0 = 0 := by simp [f, levyExponent_zero]
  have hfmaps : Set.MapsTo f Set.univ (Set.range fun n : ℤ ↦ (n : ℂ) * (2 * Real.pi * I)) := by
    intro u _
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h u)
    exact ⟨n, by simp only [f, hn]; ring⟩
  ext u
  have hconst := IsPreconnected.constant_of_mapsTo isPreconnected_univ
    isDiscrete_two_pi_I_mul_int hf_cont.continuousOn hfmaps (Set.mem_univ u) (Set.mem_univ 0)
  have hzero : f u = 0 := by simpa [hf0] using hconst
  exact sub_eq_zero.mp hzero

/-- The sum of the exponential at `iθ` and at `-iθ` equals `2 cos θ`. -/
private lemma cexp_mul_I_add_cexp_neg_mul_I (θ : ℝ) :
    cexp ((θ : ℂ) * I) + cexp (-((θ : ℂ) * I)) = ((2 * Real.cos θ : ℝ) : ℂ) := by
  have h := Complex.two_cos (θ : ℂ)
  rw [← Complex.ofReal_cos θ] at h
  have h' : cexp ((θ : ℂ) * I) + cexp (-((θ : ℂ) * I)) = 2 * (Real.cos θ : ℂ) := by
    simpa [neg_mul] using h.symm
  rw [h', Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Second difference of the exponential `cexp (a * I)`. -/
private lemma cexp_secondDiff (a b : ℝ) :
    cexp ((a + b : ℝ) * I) + cexp ((a - b : ℝ) * I) - 2 * cexp (a * I) =
      cexp (a * I) * ((2 * Real.cos b - 2 : ℝ) : ℂ) := by
  have h1 : cexp ((a + b : ℝ) * I) = cexp (a * I) * cexp (b * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : cexp ((a - b : ℝ) * I) = cexp (a * I) * cexp (-(b * I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1, h2]
  have hcos := cexp_mul_I_add_cexp_neg_mul_I b
  calc
    cexp (a * I) * cexp (b * I) + cexp (a * I) * cexp (-(b * I)) - 2 * cexp (a * I)
        = cexp (a * I) * (cexp (b * I) + cexp (-(b * I)) - 2) := by ring
    _ = cexp (a * I) * (((2 * Real.cos b : ℝ) : ℂ) - 2) := by rw [hcos]
    _ = cexp (a * I) * ((2 * Real.cos b - 2 : ℝ) : ℂ) := by push_cast; ring

/-- Second difference of the Lévy–Khinchin integrand. -/
theorem levyKernel_secondDiff (u v x : EuclideanSpace ℝ (Fin d)) :
    levyKernel (u + v) x + levyKernel (u - v) x - 2 * levyKernel u x =
      cexp (⟪u, x⟫ * I) * ((2 * Real.cos ⟪v, x⟫ - 2 : ℝ) : ℂ) := by
  unfold levyKernel
  have h := cexp_secondDiff ⟪u, x⟫ ⟪v, x⟫
  by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}
  · simp only [Set.indicator_of_mem hx]
    rw [inner_add_left, inner_sub_left]
    rw [← h]
    push_cast
    ring
  · simp only [Set.indicator_of_notMem hx, sub_zero]
    rw [inner_add_left, inner_sub_left]
    rw [← h]
    ring

/-- The Lévy–Khinchin integrand is integrable against a Lévy measure. -/
theorem integrable_levyKernel (T : LevyTriple d) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (levyKernel u) T.levy := by
  let M : ℝ := ‖u‖
  let C : ℝ := max (M ^ 2 * Real.exp M) 2
  refine Integrable.mono' ((integrable_min_norm_sq_one T.isLevyMeasure).const_mul C)
    (measurable_levyKernel_left u).aestronglyMeasurable ?_
  exact ae_of_all _ fun x ↦ norm_levyKernel_le (norm_nonneg u) le_rfl x

/-- The algebraic second difference of the quadratic form `∑ i j, u_i a_ij u_j`. -/
private lemma sum_secondDiff (a : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    (∑ i, ∑ j, (u + v) i * a i j * (u + v) j) +
        (∑ i, ∑ j, (u - v) i * a i j * (u - v) j) -
        2 * (∑ i, ∑ j, u i * a i j * u j) =
      2 * (∑ i, ∑ j, v i * a i j * v j) := by
  simp only [PiLp.add_apply, PiLp.sub_apply]
  rw [show 2 * (∑ i, ∑ j, u i * a i j * u j) =
      ∑ i, ∑ j, 2 * (u i * a i j * u j) by simp_rw [Finset.mul_sum]]
  rw [show 2 * (∑ i, ∑ j, v i * a i j * v j) =
      ∑ i, ∑ j, 2 * (v i * a i j * v j) by simp_rw [Finset.mul_sum]]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Second difference of the integral term in the Lévy–Khinchin exponent. -/
theorem integral_levyKernel_secondDiff (T : LevyTriple d)
    (u v : EuclideanSpace ℝ (Fin d)) :
    (∫ x, levyKernel u x ∂T.levy) -
      ((∫ x, levyKernel (u + v) x ∂T.levy) + (∫ x, levyKernel (u - v) x ∂T.levy)) / 2 =
    ∫ x, cexp (⟪u, x⟫ * I) * ((1 - Real.cos ⟪v, x⟫ : ℝ) : ℂ) ∂T.levy := by
  let IU : ℂ := ∫ x, levyKernel u x ∂T.levy
  let IV : ℂ := ∫ x, levyKernel (u + v) x ∂T.levy
  let IW : ℂ := ∫ x, levyKernel (u - v) x ∂T.levy
  let IL : ℂ := ∫ x, cexp (⟪u, x⟫ * I) * ((1 - Real.cos ⟪v, x⟫ : ℝ) : ℂ) ∂T.levy
  change IU - (IV + IW) / 2 = IL
  have hU : Integrable (levyKernel u) T.levy := integrable_levyKernel T u
  have hV : Integrable (levyKernel (u + v)) T.levy := integrable_levyKernel T (u + v)
  have hW : Integrable (levyKernel (u - v)) T.levy := integrable_levyKernel T (u - v)
  have hVW : IV + IW - 2 * IU = -2 * IL := by
    have hcomb : IV + IW - 2 * IU =
        ∫ x, (levyKernel (u + v) x + levyKernel (u - v) x - 2 * levyKernel u x) ∂T.levy := by
      have h1 : IV + IW = ∫ x, (levyKernel (u + v) x + levyKernel (u - v) x) ∂T.levy :=
        (integral_add hV hW).symm
      have h2 : (2 : ℂ) * IU = ∫ x, (2 : ℂ) * levyKernel u x ∂T.levy :=
        (integral_const_mul 2 (levyKernel u)).symm
      have hsub := integral_sub (μ := T.levy)
        (f := fun x ↦ levyKernel (u + v) x + levyKernel (u - v) x)
        (g := fun x ↦ (2 : ℂ) * levyKernel u x) (hV.add hW) (hU.const_mul 2)
      rw [h1, h2]
      exact hsub.symm
    rw [hcomb]
    have h1 : (∫ x, (levyKernel (u + v) x + levyKernel (u - v) x - 2 * levyKernel u x) ∂T.levy) =
        ∫ x, cexp (⟪u, x⟫ * I) * ((2 * Real.cos ⟪v, x⟫ - 2 : ℝ) : ℂ) ∂T.levy := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      exact levyKernel_secondDiff u v x
    rw [h1]
    have h2 : (∫ x, cexp (⟪u, x⟫ * I) * ((2 * Real.cos ⟪v, x⟫ - 2 : ℝ) : ℂ) ∂T.levy) =
        ∫ x, (-2 : ℂ) * (cexp (⟪u, x⟫ * I) * ((1 - Real.cos ⟪v, x⟫ : ℝ) : ℂ)) ∂T.levy := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      push_cast
      ring
    rw [h2, integral_const_mul]
  calc
    IU - (IV + IW) / 2 = (2 * IU - (IV + IW)) / 2 := by ring
    _ = (-(IV + IW - 2 * IU)) / 2 := by ring
    _ = (-(-2 * IL)) / 2 := by rw [hVW]
    _ = IL := by ring

/-- The second symmetric difference of the Lévy–Khinchin exponent in the direction `v`. -/
theorem levyExponent_secondDiff (T : LevyTriple d)
    (u v : EuclideanSpace ℝ (Fin d)) :
    levyExponent T u - (levyExponent T (u + v) + levyExponent T (u - v)) / 2 =
      ((∑ i, ∑ j, v i * T.cov i j * v j : ℝ) : ℂ) / 2 +
        ∫ x, cexp (⟪u, x⟫ * I) * ((1 - Real.cos ⟪v, x⟫ : ℝ) : ℂ) ∂T.levy := by
  have hlin : ((⟪u, T.drift⟫ : ℂ) * I) -
      (((⟪u + v, T.drift⟫ : ℂ) * I + (⟪u - v, T.drift⟫ : ℂ) * I) / 2) = 0 := by
    rw [inner_add_left, inner_sub_left]
    push_cast
    ring
  have hquad : (- ((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) / 2) -
      ((- ((∑ i, ∑ j, (u + v) i * T.cov i j * (u + v) j : ℝ) : ℂ) / 2) +
       (- ((∑ i, ∑ j, (u - v) i * T.cov i j * (u - v) j : ℝ) : ℂ) / 2)) / 2 =
      ((∑ i, ∑ j, v i * T.cov i j * v j : ℝ) : ℂ) / 2 := by
    have hsum := sum_secondDiff T.cov u v
    have hsum' : ((∑ i, ∑ j, (u + v) i * T.cov i j * (u + v) j : ℝ) : ℂ) +
        ((∑ i, ∑ j, (u - v) i * T.cov i j * (u - v) j : ℝ) : ℂ) -
        2 * ((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) =
        2 * ((∑ i, ∑ j, v i * T.cov i j * v j : ℝ) : ℂ) := by
      exact_mod_cast hsum
    linear_combination (1 / 4 : ℂ) * hsum'
  have hint := integral_levyKernel_secondDiff T u v
  calc
    levyExponent T u - (levyExponent T (u + v) + levyExponent T (u - v)) / 2
        = (((⟪u, T.drift⟫ : ℂ) * I) -
            (((⟪u + v, T.drift⟫ : ℂ) * I + (⟪u - v, T.drift⟫ : ℂ) * I) / 2)) +
          ((- ((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) / 2) -
            ((- ((∑ i, ∑ j, (u + v) i * T.cov i j * (u + v) j : ℝ) : ℂ) / 2) +
             (- ((∑ i, ∑ j, (u - v) i * T.cov i j * (u - v) j : ℝ) : ℂ) / 2)) / 2) +
          ((∫ x, levyKernel u x ∂T.levy) -
            ((∫ x, levyKernel (u + v) x ∂T.levy) + (∫ x, levyKernel (u - v) x ∂T.levy)) / 2) := by
              simp [levyExponent, levyKernel]
              ring
    _ = ((∑ i, ∑ j, v i * T.cov i j * v j : ℝ) : ℂ) / 2 +
        ∫ x, cexp (⟪u, x⟫ * I) * ((1 - Real.cos ⟪v, x⟫ : ℝ) : ℂ) ∂T.levy := by
          rw [hlin, zero_add, hquad, hint]

/-- A measure with finite `∫ min (|x|²) 1` is σ-finite. -/
theorem isLevyMeasure_sigmaFinite {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) : SigmaFinite ν := by
  let S : Set (Set (EuclideanSpace ℝ (Fin d))) :=
    insert {0} (Set.range fun n : ℕ ↦ {x | 1 / ((n : ℝ) + 1) < ‖x‖})
  refine Measure.sigmaFinite_of_countable (S := S) ?_ ?_ ?_
  · exact (Set.countable_range _).insert _
  · intro s hs
    rw [Set.mem_insert_iff] at hs
    rcases hs with rfl | ⟨n, rfl⟩
    · rw [hν.zero]
      exact ENNReal.zero_lt_top
    · let c : ℝ≥0∞ := min (ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2)) 1
      have hc_pos : 0 < c := by
        refine lt_min ?_ zero_lt_one
        rw [ENNReal.ofReal_pos]
        positivity
      have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ min (‖x‖ₑ ^ 2) 1 := by
        fun_prop
      have hle : {x : EuclideanSpace ℝ (Fin d) | 1 / ((n : ℝ) + 1) < ‖x‖} ⊆
          {x | c ≤ min (‖x‖ₑ ^ 2) 1} := by
        intro x hx
        have hsq : (1 / ((n : ℝ) + 1)) ^ 2 ≤ ‖x‖ ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) (le_of_lt hx) 2
        have hsq' : ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) ≤ ‖x‖ₑ ^ 2 := by
          rw [← ofReal_norm x, ← ENNReal.ofReal_pow (norm_nonneg x) 2]
          exact ENNReal.ofReal_le_ofReal hsq
        exact le_min (le_trans (min_le_left _ _) hsq') (min_le_right _ _)
      have hmarkov := mul_meas_ge_le_lintegral (μ := ν) hmeas c
      have hle_meas : ν {x : EuclideanSpace ℝ (Fin d) | 1 / ((n : ℝ) + 1) < ‖x‖} ≤
          ν {x | c ≤ min (‖x‖ₑ ^ 2) 1} := measure_mono hle
      have hlt : c * ν {x : EuclideanSpace ℝ (Fin d) | 1 / ((n : ℝ) + 1) < ‖x‖} < ∞ := by
        calc
          c * ν {x : EuclideanSpace ℝ (Fin d) | 1 / ((n : ℝ) + 1) < ‖x‖}
              ≤ c * ν {x | c ≤ min (‖x‖ₑ ^ 2) 1} :=
                mul_le_mul_right hle_meas c
          _ ≤ ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := hmarkov
          _ < ∞ := hν.lintegral_lt_top
      rcases ENNReal.mul_lt_top_iff.mp hlt with ⟨-, hfin⟩ | hc0 | hnu0
      · exact hfin
      · exact absurd hc0 hc_pos.ne'
      · simp [one_div] at hnu0 ⊢
        rw [hnu0]
        exact ENNReal.zero_lt_top
  · ext x
    rw [Set.mem_sUnion]
    simp only [Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · refine ⟨{0}, Set.mem_insert _ _, ?_⟩
      simp [hx]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine ⟨{x | 1 / ((n : ℝ) + 1) < ‖x‖}, Set.mem_insert_of_mem _ ⟨n, rfl⟩, hn⟩

/-- The Gaussian factor `1 - exp(-|x|²/2)` appearing in the averaged second difference. -/
noncomputable def gaussianFactor (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - Real.exp (- ‖x‖ ^ 2 / 2)

/-- The Gaussian factor is nonnegative. -/
theorem gaussianFactor_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ gaussianFactor x := by
  rw [gaussianFactor, sub_nonneg]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])

/-- The Gaussian factor is bounded by the Lévy integrability majorant. -/
theorem gaussianFactor_le_min_norm_sq_one (x : EuclideanSpace ℝ (Fin d)) :
    gaussianFactor x ≤ min (‖x‖ ^ 2) 1 := by
  have h1 : gaussianFactor x ≤ ‖x‖ ^ 2 := by
    have hle := Real.add_one_le_exp (- ‖x‖ ^ 2 / 2)
    have hhalf : gaussianFactor x ≤ ‖x‖ ^ 2 / 2 := by
      rw [gaussianFactor]
      linarith
    nlinarith [sq_nonneg ‖x‖]
  have h2 : gaussianFactor x ≤ 1 := by
    rw [gaussianFactor, sub_le_self_iff]
    exact Real.exp_nonneg _
  exact le_min h1 h2

/-- The `ℝ≥0∞`-valued Gaussian factor is dominated by the Lévy majorant. -/
theorem ofReal_gaussianFactor_le_enorm_min (x : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (gaussianFactor x) ≤ min (‖x‖ₑ ^ 2) 1 := by
  have h := gaussianFactor_le_min_norm_sq_one x
  have h' : ENNReal.ofReal (gaussianFactor x) ≤ ENNReal.ofReal (min (‖x‖ ^ 2) 1) :=
    ENNReal.ofReal_le_ofReal h
  have hmin : ENNReal.ofReal (min (‖x‖ ^ 2) 1) = min (‖x‖ₑ ^ 2) 1 := by
    rw [ENNReal.ofReal_min, ENNReal.ofReal_pow (norm_nonneg x) 2, ← ofReal_norm]
    norm_num
  rwa [hmin] at h'

/-- For a nonzero imaginary argument, the characteristic function integrand is integrable
against the standard Gaussian measure. -/
private lemma integrable_exp_mul_I_stdGaussian (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪v, x⟫ * I))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hinner : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ (⟪v, x⟫ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪v, x⟫ * I) :=
    Complex.continuous_exp.comp (hinner.mul continuous_const)
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun v ↦ ?_)
  exact le_of_eq (Complex.norm_exp_ofReal_mul_I ⟪v, x⟫)

/-- The real part of the characteristic function of the standard Gaussian measure. -/
theorem integral_cos_stdGaussian (x : EuclideanSpace ℝ (Fin d)) :
    ∫ v, Real.cos ⟪v, x⟫ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      Real.exp (- ‖x‖ ^ 2 / 2) := by
  have hint := integrable_exp_mul_I_stdGaussian x
  have hre : (∫ v, cexp (⟪v, x⟫ * I)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))).re = Real.exp (- ‖x‖ ^ 2 / 2) := by
    rw [← charFun_apply, charFun_stdGaussian]
    have harg : (- (‖x‖ : ℂ) ^ 2 / 2) = ((- ‖x‖ ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.exp_ofReal_re]
  calc
    ∫ v, Real.cos ⟪v, x⟫ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        = ∫ v, (cexp (⟪v, x⟫ * I)).re ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
          simp
    _ = (∫ v, cexp (⟪v, x⟫ * I)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))).re := integral_re hint
    _ = Real.exp (- ‖x‖ ^ 2 / 2) := hre

/-- The cosine against the standard Gaussian measure is integrable. -/
private lemma integrable_cos_stdGaussian (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.cos ⟪v, x⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ Real.cos ⟪v, x⟫ :=
    Real.continuous_cos.comp (continuous_id.inner continuous_const)
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- The integral of `1 - cos` against the standard Gaussian measure. -/
theorem integral_one_sub_cos_stdGaussian (x : EuclideanSpace ℝ (Fin d)) :
    ∫ v, (1 - Real.cos ⟪v, x⟫) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      1 - Real.exp (- ‖x‖ ^ 2 / 2) := by
  rw [integral_sub (integrable_const 1) (integrable_cos_stdGaussian x)]
  rw [integral_const, probReal_univ, one_smul, integral_cos_stdGaussian]

/-- The lower Lebesgue integral of `1 - cos` against the standard Gaussian measure. -/
theorem lintegral_one_sub_cos_stdGaussian (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ v, ENNReal.ofReal (1 - Real.cos ⟪v, x⟫)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (1 - Real.exp (- ‖x‖ ^ 2 / 2)) := by
  have hint : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ 1 - Real.cos ⟪v, x⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_const 1).sub (integrable_cos_stdGaussian x)
  have hnonneg : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ 1 - Real.cos ⟪v, x⟫ :=
    fun v ↦ sub_nonneg.mpr (Real.cos_le_one _)
  rw [← integral_one_sub_cos_stdGaussian x]
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg)).symm

/-- Coordinates are square-integrable against the standard Gaussian measure. -/
private lemma memLp_coord_stdGaussian (i : Fin d) :
    MemLp (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) 2
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine MemLp.mono' (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).norm
    (by fun_prop) (ae_of_all _ fun v ↦ ?_)
  simpa using PiLp.norm_apply_le v i

/-- Coordinates have zero mean under the standard Gaussian measure. -/
private lemma integral_coord_stdGaussian (i : Fin d) :
    ∫ v, v i ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  have hL : ∀ v : EuclideanSpace ℝ (Fin d), L v = v i := fun v ↦ rfl
  have hid : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).integrable (by norm_num)
  have h := ContinuousLinearMap.integral_comp_comm (L := L) hid
  simpa [hL, integral_id_stdGaussian] using h

/-- Coordinates have identity covariance under the standard Gaussian measure. -/
private lemma integral_coord_mul_coord_stdGaussian (i j : Fin d) :
    ∫ v, v i * v j ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      if i = j then 1 else 0 := by
  have hX := memLp_coord_stdGaussian i
  have hY := memLp_coord_stdGaussian j
  have hcov : cov[fun v : EuclideanSpace ℝ (Fin d) ↦ v i,
      fun v : EuclideanSpace ℝ (Fin d) ↦ v j;
      stdGaussian (EuclideanSpace ℝ (Fin d))] = if i = j then 1 else 0 := by
    rw [← multivariateGaussian_zero_one]
    simpa [Matrix.one_apply] using covariance_eval_multivariateGaussian
      (μ := 0) (S := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.one i j
  have hsub := covariance_eq_sub (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
    (X := fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
    (Y := fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hX hY
  rw [hcov, integral_coord_stdGaussian i, integral_coord_stdGaussian j] at hsub
  simpa using hsub.symm

/-- Coordinate products are integrable against the standard Gaussian measure. -/
private lemma integrable_coord_mul_coord_stdGaussian (i j : Fin d) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * v j)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hnorm_sq : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa using (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).integrable_norm_pow' (p := 2)
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ v i * v j := by fun_prop
  refine Integrable.mono' hnorm_sq hcont.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  calc
    |v i| * |v j| ≤ ‖v‖ * ‖v‖ := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg v)
    _ = ‖v‖ ^ 2 := by ring

/-- The complex quadratic form is integrable against the standard Gaussian measure. -/
private lemma integrable_quadratic_stdGaussian (a : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        ((∑ i, ∑ j, v i * a i j * v j : ℝ) : ℂ) / 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let C : ℝ := (∑ i, ∑ j, |a i j|) / 2
  have hnorm_sq : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa using (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).integrable_norm_pow' (p := 2)
  have hbound : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ C * ‖v‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := hnorm_sq.const_mul C
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
      ((∑ i, ∑ j, v i * a i j * v j : ℝ) : ℂ) / 2 := by fun_prop
  refine Integrable.mono' hbound hcont.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  have hsum_bound : |∑ i, ∑ j, v i * a i j * v j| ≤
      (∑ i, ∑ j, |a i j|) * ‖v‖ ^ 2 := by
    calc
      |∑ i, ∑ j, v i * a i j * v j|
          ≤ ∑ i, ∑ j, |v i * a i j * v j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            exact Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |a i j| * ‖v‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            have hi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
            have hj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
            calc
              |v i| * |a i j| * |v j| ≤ ‖v‖ * |a i j| * ‖v‖ := by
                gcongr
              _ = |a i j| * ‖v‖ ^ 2 := by ring
      _ = (∑ i, ∑ j, |a i j|) * ‖v‖ ^ 2 := by
            simp_rw [← Finset.sum_mul]
  have hcast : ((∑ i, ∑ j, v i * a i j * v j : ℝ) : ℂ) / 2 =
      (((∑ i, ∑ j, v i * a i j * v j : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have h2C : C * 2 = ∑ i, ∑ j, |a i j| := by dsimp [C]; ring
  rw [show C * ‖v‖ ^ 2 * 2 = (∑ i, ∑ j, |a i j|) * ‖v‖ ^ 2 by rw [← h2C]; ring]
  exact hsum_bound

/-- The real quadratic form integral against the standard Gaussian measure. -/
private lemma integral_quadratic_stdGaussian_real (a : Matrix (Fin d) (Fin d) ℝ) :
    ∫ v, (∑ i, ∑ j, v i * a i j * v j : ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = ∑ i, a i i := by
  have hterm : ∀ i j : Fin d, Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * a i j * v j)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    intro i j
    have h := (integrable_coord_mul_coord_stdGaussian i j).const_mul (a i j)
    convert h using 1
    ext v
    ring
  calc
    ∫ v, (∑ i, ∑ j, v i * a i j * v j : ℝ) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        = ∑ i, ∫ v, (∑ j, v i * a i j * v j : ℝ)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          rw [integral_finsetSum]
          intro i _
          exact integrable_finsetSum _ fun j _ ↦ hterm i j
    _ = ∑ i, ∑ j, ∫ v, v i * a i j * v j
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum]
          intro j _
          exact hterm i j
    _ = ∑ i, ∑ j, a i j * ∫ v, v i * v j
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hfun : (fun v : EuclideanSpace ℝ (Fin d) ↦ v i * a i j * v j) =
              fun v ↦ a i j * (v i * v j) := by
            ext v
            ring
          rw [hfun, integral_const_mul]
    _ = ∑ i, a i i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · rw [integral_coord_mul_coord_stdGaussian i i]
            simp
          · intro j _ hj
            rw [integral_coord_mul_coord_stdGaussian i j]
            simp [Ne.symm hj]
          · intro hi
            simp at hi

/-- The complex quadratic form integral against the standard Gaussian measure is half the
trace. -/
private lemma integral_quadratic_stdGaussian (a : Matrix (Fin d) (Fin d) ℝ) :
    ∫ v, ((∑ i, ∑ j, v i * a i j * v j : ℝ) : ℂ) / 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ((∑ i, a i i : ℝ) : ℂ) / 2 := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ∑ i, ∑ j, v i * a i j * v j
  have hq : ∫ v, q v ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = ∑ i, a i i := by
    simpa [q] using integral_quadratic_stdGaussian_real a
  have hcast : (fun v : EuclideanSpace ℝ (Fin d) ↦
      ((∑ i, ∑ j, v i * a i j * v j : ℝ) : ℂ) / 2) =
      fun v ↦ ((2 : ℂ)⁻¹) * (q v : ℂ) := by
    ext v
    dsimp [q]
    ring
  rw [hcast, integral_const_mul]
  have hof : (∫ v, (q v : ℂ) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      Complex.ofReal (∫ v, q v ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hof, hq]
  push_cast
  ring

/-- The kernel `exp(i⟪u,x⟫) (1 - cos ⟪v,x⟫)` of the averaged second difference. -/
noncomputable def secondDiffKernel (u v x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  cexp (⟪u, x⟫ * I) * ((1 - Real.cos ⟪v, x⟫ : ℝ) : ℂ)

/-- The second-difference kernel is integrable on the product of the Gaussian measure and a
Lévy measure. -/
theorem integrable_prod_secondDiffKernel (T : LevyTriple d)
    (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (Function.uncurry (fun v x ↦ secondDiffKernel u v x))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod T.levy) := by
  have : SigmaFinite T.levy := isLevyMeasure_sigmaFinite T.isLevyMeasure
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      secondDiffKernel u z.1 z.2 := by
    unfold secondDiffKernel
    fun_prop
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hnorm_eq : ∀ v x : EuclideanSpace ℝ (Fin d),
      ‖secondDiffKernel u v x‖ₑ = ENNReal.ofReal (1 - Real.cos ⟪v, x⟫) := by
    intro v x
    have hcosnonneg : 0 ≤ 1 - Real.cos ⟪v, x⟫ := sub_nonneg.mpr (Real.cos_le_one _)
    have hnorm : ‖secondDiffKernel u v x‖ = 1 - Real.cos ⟪v, x⟫ := by
      unfold secondDiffKernel
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hcosnonneg]
    rw [← ofReal_norm (secondDiffKernel u v x), hnorm]
  have hmeas : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (1 - Real.cos ⟪z.1, z.2⟫) := by
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 - Real.cos ⟪z.1, z.2⟫ : ℝ) := by
      fun_prop
    exact ENNReal.continuous_ofReal.measurable.comp hc.measurable
  calc
    ∫⁻ z, ‖Function.uncurry (fun v x ↦ secondDiffKernel u v x) z‖ₑ
        ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod T.levy)
        = ∫⁻ z, ENNReal.ofReal (1 - Real.cos ⟪z.1, z.2⟫)
            ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod T.levy) := by
          refine lintegral_congr fun z ↦ ?_
          exact hnorm_eq z.1 z.2
    _ = ∫⁻ x, ∫⁻ v, ENNReal.ofReal (1 - Real.cos ⟪v, x⟫)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ∂T.levy := by
          exact lintegral_prod_symm _ hmeas.aemeasurable
    _ = ∫⁻ x, ENNReal.ofReal (gaussianFactor x) ∂T.levy := by
          refine lintegral_congr fun x ↦ ?_
          rw [lintegral_one_sub_cos_stdGaussian x]
          rfl
    _ ≤ ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂T.levy := by
          refine lintegral_mono fun x ↦ ?_
          exact ofReal_gaussianFactor_le_enorm_min x
    _ < ∞ := T.isLevyMeasure.lintegral_lt_top

/-- Swapping the two integrals in the averaged second difference. -/
theorem integral_integral_secondDiffKernel (T : LevyTriple d)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∫ v, ∫ x, secondDiffKernel u v x ∂T.levy
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      ∫ x, cexp (⟪u, x⟫ * I) * ((gaussianFactor x : ℝ) : ℂ) ∂T.levy := by
  have : SigmaFinite T.levy := isLevyMeasure_sigmaFinite T.isLevyMeasure
  have hF := integrable_prod_secondDiffKernel T u
  calc
    (∫ v, ∫ x, secondDiffKernel u v x ∂T.levy
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
        = ∫ z, Function.uncurry (fun v x ↦ secondDiffKernel u v x) z
            ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod T.levy) :=
          (integral_prod _ hF).symm
    _ = ∫ x, ∫ v, secondDiffKernel u v x
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ∂T.levy :=
          integral_prod_symm _ hF
    _ = ∫ x, cexp (⟪u, x⟫ * I) * ((gaussianFactor x : ℝ) : ℂ) ∂T.levy := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          unfold secondDiffKernel
          dsimp only
          rw [integral_const_mul]
          have h1 : (∫ a, ((1 - Real.cos ⟪a, x⟫ : ℝ) : ℂ)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
              Complex.ofReal (∫ a, (1 - Real.cos ⟪a, x⟫)
                ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
            integral_ofReal (𝕜 := ℂ)
          rw [h1, integral_one_sub_cos_stdGaussian]
          simp [gaussianFactor]

/-- The averaged second symmetric difference of the Lévy–Khinchin exponent. -/
theorem integral_levyExponent_secondDiff (T : LevyTriple d)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∫ v, (levyExponent T u - (levyExponent T (u + v) + levyExponent T (u - v)) / 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      ((∑ i, T.cov i i : ℝ) : ℂ) / 2 +
        ∫ x, cexp (⟪u, x⟫ * I) * ((gaussianFactor x : ℝ) : ℂ) ∂T.levy := by
  have : SigmaFinite T.levy := isLevyMeasure_sigmaFinite T.isLevyMeasure
  have hF_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ∫ x, secondDiffKernel u v x ∂T.levy) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_prod_secondDiffKernel T u).integral_prod_left
  have hQ_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ((∑ i, ∑ j, v i * T.cov i j * v j : ℝ) : ℂ) / 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_quadratic_stdGaussian T.cov
  have hpoint : ∀ v : EuclideanSpace ℝ (Fin d),
      (levyExponent T u - (levyExponent T (u + v) + levyExponent T (u - v)) / 2) =
      ((∑ i, ∑ j, v i * T.cov i j * v j : ℝ) : ℂ) / 2 +
        ∫ x, secondDiffKernel u v x ∂T.levy := by
    intro v
    rw [levyExponent_secondDiff T u v]
    rfl
  calc
    (∫ v, (levyExponent T u - (levyExponent T (u + v) + levyExponent T (u - v)) / 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
        = ∫ v, (((∑ i, ∑ j, v i * T.cov i j * v j : ℝ) : ℂ) / 2 +
            ∫ x, secondDiffKernel u v x ∂T.levy)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          refine integral_congr_ae (ae_of_all _ fun v ↦ hpoint v)
    _ = (∫ v, ((∑ i, ∑ j, v i * T.cov i j * v j : ℝ) : ℂ) / 2
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) +
          ∫ v, ∫ x, secondDiffKernel u v x ∂T.levy
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          rw [integral_add hQ_int hF_int]
    _ = ((∑ i, T.cov i i : ℝ) : ℂ) / 2 +
          ∫ x, cexp (⟪u, x⟫ * I) * ((gaussianFactor x : ℝ) : ℂ) ∂T.levy := by
          rw [integral_quadratic_stdGaussian, integral_integral_secondDiffKernel]

/-- The Gaussian factor is continuous. -/
theorem continuous_gaussianFactor : Continuous (gaussianFactor (d := d)) := by
  unfold gaussianFactor
  fun_prop

/-- The Gaussian factor has finite integral against a Lévy measure. -/
theorem lintegral_gaussianFactor_lt_top (T : LevyTriple d) :
    ∫⁻ x, ENNReal.ofReal (gaussianFactor x) ∂T.levy < ∞ := by
  have hle : (∫⁻ x, ENNReal.ofReal (gaussianFactor x) ∂T.levy) ≤
      ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂T.levy :=
    lintegral_mono fun x ↦ ofReal_gaussianFactor_le_enorm_min x
  exact lt_of_le_of_lt hle T.isLevyMeasure.lintegral_lt_top

/-- The finite measure `(1/2) tr(a) δ₀ + (1 - exp(-|x|²/2)) ν` determined by the averaged second
difference of the Lévy–Khinchin exponent. -/
noncomputable def secondDiffMeasure (T : LevyTriple d) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (ENNReal.ofReal ((∑ i, T.cov i i : ℝ) / 2)) • Measure.dirac 0 +
    T.levy.withDensity (fun x ↦ ENNReal.ofReal (gaussianFactor x))

/-- The second-difference measure is finite. -/
theorem isFiniteMeasure_secondDiffMeasure (T : LevyTriple d) :
    IsFiniteMeasure (secondDiffMeasure T) := by
  constructor
  unfold secondDiffMeasure
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, lintegral_gaussianFactor_lt_top T⟩

/-- The characteristic function of the second-difference measure. -/
theorem charFun_secondDiffMeasure (T : LevyTriple d)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (secondDiffMeasure T) u =
      ((∑ i, T.cov i i : ℝ) : ℂ) / 2 +
        ∫ x, cexp (⟪u, x⟫ * I) * ((gaussianFactor x : ℝ) : ℂ) ∂T.levy := by
  let c : ℝ≥0∞ := ENNReal.ofReal ((∑ i, T.cov i i : ℝ) / 2)
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (gaussianFactor x)
  have htrace_nonneg : 0 ≤ ∑ i, T.cov i i :=
    Finset.sum_nonneg fun i _ ↦ T.posSemidef.diag_nonneg (i := i)
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪x, u⟫ * I) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
  have hfin1 : IsFiniteMeasure (c • Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hfin2 : IsFiniteMeasure (T.levy.withDensity f) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_gaussianFactor_lt_top T
  have : IsFiniteMeasure (c • Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) := hfin1
  have : IsFiniteMeasure (T.levy.withDensity f) := hfin2
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪x, u⟫ * I))
      (c • Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simp)
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪x, u⟫ * I))
      (T.levy.withDensity f) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simp)
  rw [secondDiffMeasure, charFun_apply, integral_add_measure hint1 hint2]
  have h1 : (∫ x, cexp (⟪x, u⟫ * I)
        ∂(c • Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))) =
      ((∑ i, T.cov i i : ℝ) : ℂ) / 2 := by
    rw [integral_smul_measure, integral_dirac]
    have hc : c.toReal = (∑ i, T.cov i i : ℝ) / 2 :=
      ENNReal.toReal_ofReal (by positivity)
    rw [hc, Complex.real_smul]
    simp [Complex.ofReal_div]
  have h2 : (∫ x, cexp (⟪x, u⟫ * I) ∂(T.levy.withDensity f)) =
      ∫ x, cexp (⟪u, x⟫ * I) * ((gaussianFactor x : ℝ) : ℂ) ∂T.levy := by
    rw [integral_withDensity_eq_integral_toReal_smul (f := f)
      (ENNReal.continuous_ofReal.measurable.comp continuous_gaussianFactor.measurable)
      (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hft : (f x).toReal = gaussianFactor x := by
      simp [f, ENNReal.toReal_ofReal (gaussianFactor_nonneg x)]
    rw [hft, Complex.real_smul, ← real_inner_comm x u, mul_comm]
  rw [h1, h2, add_comm]

/-- The Gaussian factor is positive away from the origin. -/
theorem gaussianFactor_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < gaussianFactor x := by
  unfold gaussianFactor
  rw [sub_pos]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have harg : - ‖x‖ ^ 2 / 2 < 0 := by nlinarith [sq_pos_of_pos hnorm]
  calc
    Real.exp (- ‖x‖ ^ 2 / 2) < Real.exp 0 := Real.exp_lt_exp.mpr harg
    _ = 1 := Real.exp_zero

/-- Multiplying the second-difference measure by the inverse Gaussian density recovers the Lévy
measure. -/
theorem withDensity_gaussianDensityInv_secondDiffMeasure (T : LevyTriple d) :
    (secondDiffMeasure T).withDensity (fun x : EuclideanSpace ℝ (Fin d) =>
        if x = 0 then 0 else (ENNReal.ofReal (gaussianFactor x))⁻¹) = T.levy := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (gaussianFactor x)
  let inv : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ if x = 0 then 0 else (f x)⁻¹
  have hf_meas : Measurable f :=
    ENNReal.continuous_ofReal.measurable.comp continuous_gaussianFactor.measurable
  have hinv_meas : Measurable inv := by
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x = 0} :=
      measurableSet_singleton 0
    exact Measurable.ite hset measurable_const hf_meas.inv
  have h1 : ((ENNReal.ofReal ((∑ i, T.cov i i : ℝ) / 2)) •
      Measure.dirac (0 : EuclideanSpace ℝ (Fin d))).withDensity inv = 0 := by
    rw [withDensity_smul_measure, dirac_withDensity]
    have h0 : inv 0 = 0 := by simp [inv]
    rw [h0, zero_smul, smul_zero]
  have hpos_ae : ∀ᵐ x ∂T.levy, f x ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null ?_ T.isLevyMeasure.zero
    intro x hx
    by_contra hne
    have hpos : 0 < gaussianFactor x := gaussianFactor_pos_of_ne_zero hne
    have : f x ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    exact this (not_ne_iff.mp hx)
  have hne_top : ∀ᵐ x ∂T.levy, f x ≠ ∞ :=
    ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top.ne
  have h2 : (T.levy.withDensity f).withDensity inv = T.levy := by
    have hinv_ae : inv =ᵐ[T.levy] fun x ↦ (f x)⁻¹ := by
      change ∀ᵐ x ∂T.levy, inv x = (f x)⁻¹
      rw [ae_iff]
      refine measure_mono_null ?_ T.isLevyMeasure.zero
      intro x hx
      by_contra hne
      have hne0 : x ≠ 0 := by simpa using hne
      have : inv x = (f x)⁻¹ := by simp [inv, hne0]
      exact hx this
    have hinv_ae' : inv =ᵐ[T.levy.withDensity f] fun x ↦ (f x)⁻¹ :=
      (withDensity_absolutelyContinuous T.levy f).ae_eq hinv_ae
    rw [withDensity_congr_ae hinv_ae']
    exact withDensity_inv_same hf_meas hpos_ae hne_top
  unfold secondDiffMeasure
  change ((ENNReal.ofReal ((∑ i, T.cov i i : ℝ) / 2)) • Measure.dirac 0 +
      T.levy.withDensity f).withDensity inv = T.levy
  rw [withDensity_add_measure, h1, h2, zero_add]

/-- Equality of the Lévy–Khinchin exponents implies equality of the associated second-difference
measures. -/
theorem secondDiffMeasure_eq_of_levyExponent_eq {T T' : LevyTriple d}
    (h : levyExponent T = levyExponent T') :
    secondDiffMeasure T = secondDiffMeasure T' := by
  have : IsFiniteMeasure (secondDiffMeasure T) := isFiniteMeasure_secondDiffMeasure T
  have : IsFiniteMeasure (secondDiffMeasure T') := isFiniteMeasure_secondDiffMeasure T'
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_secondDiffMeasure, charFun_secondDiffMeasure]
  have h_int :
      (∫ v, (levyExponent T u - (levyExponent T (u + v) + levyExponent T (u - v)) / 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      (∫ v, (levyExponent T' u - (levyExponent T' (u + v) + levyExponent T' (u - v)) / 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    rw [h]
  rw [integral_levyExponent_secondDiff T u, integral_levyExponent_secondDiff T' u] at h_int
  exact h_int

/-- Equality of the second-difference measures implies equality of the Lévy measures. -/
theorem levy_eq_of_secondDiffMeasure_eq {T T' : LevyTriple d}
    (h : secondDiffMeasure T = secondDiffMeasure T') : T.levy = T'.levy := by
  have h1 := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦
    m.withDensity (fun x ↦ if x = 0 then 0 else (ENNReal.ofReal (gaussianFactor x))⁻¹)) h
  rw [withDensity_gaussianDensityInv_secondDiffMeasure T,
    withDensity_gaussianDensityInv_secondDiffMeasure T'] at h1
  exact h1

/-- The trace of the covariance of a characteristic triple is nonnegative. -/
theorem trace_nonneg (T : LevyTriple d) : 0 ≤ ∑ i, T.cov i i :=
  Finset.sum_nonneg fun i _ ↦ T.posSemidef.diag_nonneg (i := i)

/-- Equality of the second-difference measures implies equality of the covariance traces. -/
theorem trace_eq_of_secondDiffMeasure_eq {T T' : LevyTriple d}
    (h : secondDiffMeasure T = secondDiffMeasure T') :
    (∑ i, T.cov i i : ℝ) = ∑ i, T'.cov i i := by
  have hwd0 : ∀ S : LevyTriple d,
      (S.levy.withDensity (fun x ↦ ENNReal.ofReal (gaussianFactor x))) {0} = 0 := by
    intro S
    rw [withDensity_apply _ (measurableSet_singleton 0)]
    exact setLIntegral_measure_zero _ _ S.isLevyMeasure.zero
  have hsing : ∀ S : LevyTriple d,
      secondDiffMeasure S {0} = ENNReal.ofReal ((∑ i, S.cov i i : ℝ) / 2) := by
    intro S
    unfold secondDiffMeasure
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have hd : (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) {0} = 1 := by simp
    rw [hd, mul_one, hwd0 S, add_zero]
  have hmeas0 := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ m {0}) h
  rw [hsing T, hsing T'] at hmeas0
  have htr_half : ((∑ i, T.cov i i : ℝ) / 2) = ((∑ i, T'.cov i i : ℝ) / 2) := by
    have h := congrArg ENNReal.toReal hmeas0
    have hT : (ENNReal.ofReal ((∑ i, T.cov i i : ℝ) / 2)).toReal =
        (∑ i, T.cov i i : ℝ) / 2 := by
      exact ENNReal.toReal_ofReal (by linarith [trace_nonneg T])
    have hT' : (ENNReal.ofReal ((∑ i, T'.cov i i : ℝ) / 2)).toReal =
        (∑ i, T'.cov i i : ℝ) / 2 := by
      exact ENNReal.toReal_ofReal (by linarith [trace_nonneg T'])
    simpa [hT, hT'] using h
  linarith

/-- A symmetric matrix whose quadratic form vanishes identically is zero. -/
private lemma matrix_eq_of_quadraticForm_eq {a b : Matrix (Fin d) (Fin d) ℝ}
    (ha : a.PosSemidef) (hb : b.PosSemidef)
    (h : ∀ u : EuclideanSpace ℝ (Fin d),
      (∑ i, ∑ j, u i * a i j * u j : ℝ) = ∑ i, ∑ j, u i * b i j * u j) :
    a = b := by
  ext i j
  have hsymm : a j i - b j i = a i j - b i j := by
    have ha_ij : a j i = a i j := by simpa using ha.isHermitian.apply i j
    have hb_ij : b j i = b i j := by simpa using hb.isHermitian.apply i j
    rw [ha_ij, hb_ij]
  have hdiag : ∀ i : Fin d, a i i = b i i := by
    intro i
    have hq := h (EuclideanSpace.single i (1 : ℝ))
    have h1 : (∑ p, ∑ q, (EuclideanSpace.single i (1 : ℝ)) p * a p q *
        (EuclideanSpace.single i (1 : ℝ)) q) = a i i := by
      simp [PiLp.single_apply]
    have h2 : (∑ p, ∑ q, (EuclideanSpace.single i (1 : ℝ)) p * b p q *
        (EuclideanSpace.single i (1 : ℝ)) q) = b i i := by
      simp [PiLp.single_apply]
    rw [h1, h2] at hq
    exact hq
  by_cases hij : i = j
  · subst hij
    exact hdiag i
  · have hq := h (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))
    have h1 : (∑ p, ∑ q, (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)) p *
        a p q * (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)) q) =
        a i i + a i j + a j i + a j j := by
      simp [PiLp.single_apply, Finset.sum_add_distrib, add_mul, mul_add]
      ring
    have h2 : (∑ p, ∑ q, (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)) p *
        b p q * (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)) q) =
        b i i + b i j + b j i + b j j := by
      simp [PiLp.single_apply, Finset.sum_add_distrib, add_mul, mul_add]
      ring
    rw [h1, h2, hdiag i, hdiag j] at hq
    have hsym := hsymm
    linarith

/-- The characteristic triple is determined by its Lévy–Khinchin exponent, up to `2πiℤ`. -/
theorem levyTriple_eq_of_cexp_levyExponent_eq {T T' : LevyTriple d}
    (h : ∀ u, cexp (levyExponent T u) = cexp (levyExponent T' u)) : T = T' := by
  have hΨ : levyExponent T = levyExponent T' := levyExponent_eq_of_cexp_eq h
  have hmeas : secondDiffMeasure T = secondDiffMeasure T' :=
    secondDiffMeasure_eq_of_levyExponent_eq hΨ
  have hlevy : T.levy = T'.levy := levy_eq_of_secondDiffMeasure_eq hmeas
  have hsub : ∀ u : EuclideanSpace ℝ (Fin d),
      (⟪u, T.drift⟫ : ℂ) * I - ((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) / 2 =
      (⟪u, T'.drift⟫ : ℂ) * I - ((∑ i, ∑ j, u i * T'.cov i j * u j : ℝ) : ℂ) / 2 := by
    intro u
    have hu := congrFun hΨ u
    unfold levyExponent at hu
    rw [hlevy] at hu
    exact add_right_cancel hu
  have hinner : ∀ u : EuclideanSpace ℝ (Fin d), ⟪u, T.drift⟫ = ⟪u, T'.drift⟫ := by
    intro u
    have h := congrArg Complex.im (hsub u)
    simpa using h
  have hquad : ∀ u : EuclideanSpace ℝ (Fin d),
      (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) =
      ∑ i, ∑ j, u i * T'.cov i j * u j := by
    intro u
    have h := congrArg Complex.re (hsub u)
    have h' : - ((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2) =
        - ((∑ i, ∑ j, u i * T'.cov i j * u j : ℝ) / 2) := by
      simpa using h
    linarith
  have hdrift : T.drift = T'.drift := by
    have hself : ⟪T.drift - T'.drift, T.drift - T'.drift⟫ = 0 := by
      have h := hinner (T.drift - T'.drift)
      rw [inner_sub_right, h, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  have hcov : T.cov = T'.cov :=
    matrix_eq_of_quadraticForm_eq T.posSemidef T'.posSemidef hquad
  cases T with
  | mk cov drift levy hp hl =>
    cases T' with
    | mk cov' drift' levy' hp' hl' =>
      simp only at hcov hdrift hlevy
      subst cov'
      subst drift'
      subst levy'
      rfl

/-- The all-ones vector in `ℝ^d`. -/
noncomputable def allOnes (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

/-- The closed nonnegative orthant is closed. -/
theorem isClosed_nonnegOrthant : IsClosed (nonnegOrthant (d := d)) := by
  have h : nonnegOrthant (d := d) = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x i} := by
    ext x
    simp [nonnegOrthant]
  rw [h]
  refine isClosed_iInter fun i ↦ ?_
  exact isClosed_le continuous_const (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x i)

/-- The all-ones vector lies in the nonnegative orthant. -/
theorem allOnes_mem_nonnegOrthant : allOnes d ∈ nonnegOrthant d := by
  intro i
  simp [allOnes]

/-- On the nonnegative orthant, the inner product with the all-ones vector is positive away from
the origin. -/
theorem inner_allOnes_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ nonnegOrthant d) (hne : x ≠ 0) : 0 < ⟪allOnes d, x⟫ := by
  have hcoord : ∃ i : Fin d, 0 < x i := by
    by_contra h
    apply hne
    ext i
    have hnot : ¬ 0 < x i := not_exists.mp h i
    exact le_antisymm (le_of_not_gt hnot) (hx i)
  obtain ⟨i, hi⟩ := hcoord
  have hsum : (⟪allOnes d, x⟫ : ℝ) = ∑ j, x j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [allOnes]
  rw [hsum]
  exact Finset.sum_pos' (fun j _ ↦ hx j) ⟨i, Finset.mem_univ i, hi⟩

/-- A measure supported on the nonnegative orthant gives full measure to it. -/
private lemma ae_mem_nonnegOrthant_of_compl_eq_zero {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ (nonnegOrthant d)ᶜ = 0) :
    ∀ᵐ x ∂μ, x ∈ nonnegOrthant d := by
  rw [ae_iff]
  exact hμ

/-- The `min |x| 1` majorant is integrable against a measure with finite integral. -/
private lemma integrable_min_norm_one {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ min ‖x‖ 1) ν := by
  refine ⟨(by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ min ‖x‖ 1).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have h_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖min ‖x‖ 1‖ₑ) =
      fun x ↦ min ‖x‖ₑ 1 := by
    ext x
    rw [Real.enorm_eq_ofReal (le_min (norm_nonneg x) zero_le_one)]
    rw [ENNReal.ofReal_min, ← ofReal_norm]
    simp
  rw [h_eq]
  exact hν

/-- A `1 - exp(-⟪u,x⟫)` factor on the orthant is bounded by `min |x| 1`. -/
theorem one_sub_exp_neg_inner_bounds {u x : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) (hx : x ∈ nonnegOrthant d) :
    0 ≤ 1 - Real.exp (-⟪u, x⟫) ∧
      1 - Real.exp (-⟪u, x⟫) ≤ max ‖u‖ 1 * min ‖x‖ 1 := by
  have ht_nonneg : 0 ≤ ⟪u, x⟫ := inner_nonneg_of_mem_nonnegOrthant hu hx
  have hnonneg : 0 ≤ 1 - Real.exp (-⟪u, x⟫) := by
    rw [sub_nonneg]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hle_t : 1 - Real.exp (-⟪u, x⟫) ≤ ⟪u, x⟫ := by
    have h := Real.add_one_le_exp (-⟪u, x⟫)
    linarith
  have hinner_ub : ⟪u, x⟫ ≤ ‖u‖ * ‖x‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm u x)
  have hbound : 1 - Real.exp (-⟪u, x⟫) ≤ max ‖u‖ 1 * min ‖x‖ 1 := by
    by_cases hx1 : ‖x‖ ≤ 1
    · rw [min_eq_left hx1]
      calc
        1 - Real.exp (-⟪u, x⟫) ≤ ⟪u, x⟫ := hle_t
        _ ≤ ‖u‖ * ‖x‖ := hinner_ub
        _ ≤ max ‖u‖ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
    · rw [min_eq_right (le_of_not_ge hx1)]
      calc
        1 - Real.exp (-⟪u, x⟫) ≤ 1 := by linarith [Real.exp_pos (-⟪u, x⟫)]
        _ = 1 * 1 := by ring
        _ ≤ max ‖u‖ 1 * 1 := mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le_one
  exact ⟨hnonneg, hbound⟩

/-- On the orthant, `1 - exp(-⟪u,x⟫)` is integrable against the Lévy measure of an orthant pair. -/
theorem integrable_one_sub_exp_neg_inner (T : OrthantPair d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - Real.exp (-⟪u, x⟫)) T.levy := by
  let C : ℝ := max ‖u‖ 1
  have hInt : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ C * min ‖x‖ 1) T.levy :=
    (integrable_min_norm_one T.lintegral_lt_top).const_mul C
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - Real.exp (-⟪u, x⟫) := by
    fun_prop
  refine Integrable.mono' hInt hcont.aestronglyMeasurable ?_
  filter_upwards [ae_mem_nonnegOrthant_of_compl_eq_zero T.levy_compl] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (one_sub_exp_neg_inner_bounds hu hx).1]
  exact (one_sub_exp_neg_inner_bounds hu hx).2

/-- The density `1 - exp(-⟪u,x⟫)` has finite integral against the Lévy measure of an orthant pair.
-/
theorem lintegral_one_sub_exp_neg_lt_top (T : OrthantPair d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-⟪u, x⟫)) ∂T.levy < ∞ := by
  have hmeas_min : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ min ‖x‖ₑ 1 := by
    fun_prop
  have hle : (∫⁻ x, ENNReal.ofReal (1 - Real.exp (-⟪u, x⟫)) ∂T.levy) ≤
      ∫⁻ x, ENNReal.ofReal (max ‖u‖ 1) * min ‖x‖ₑ 1 ∂T.levy := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_nonnegOrthant_of_compl_eq_zero T.levy_compl] with x hx
    have hb := (one_sub_exp_neg_inner_bounds hu hx).2
    calc
      ENNReal.ofReal (1 - Real.exp (-⟪u, x⟫))
          ≤ ENNReal.ofReal (max ‖u‖ 1 * min ‖x‖ 1) := ENNReal.ofReal_le_ofReal hb
      _ = ENNReal.ofReal (max ‖u‖ 1) * ENNReal.ofReal (min ‖x‖ 1) := by
            rw [ENNReal.ofReal_mul (le_trans zero_le_one (le_max_right _ _))]
      _ = ENNReal.ofReal (max ‖u‖ 1) * min ‖x‖ₑ 1 := by
            congr 1
            rw [ENNReal.ofReal_min, ← ofReal_norm]
            simp
  have hconst : (∫⁻ x, ENNReal.ofReal (max ‖u‖ 1) * min ‖x‖ₑ 1 ∂T.levy) =
      ENNReal.ofReal (max ‖u‖ 1) * ∫⁻ x, min ‖x‖ₑ 1 ∂T.levy := by
    rw [lintegral_const_mul _ hmeas_min]
  rw [hconst] at hle
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top T.lintegral_lt_top)

/-- The density `1 - exp(-⟪allOnes, x⟫)` on the orthant. -/
noncomputable def orthantDensity (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - Real.exp (-⟪allOnes d, x⟫))

/-- The orthant density is measurable. -/
theorem measurable_orthantDensity : Measurable (orthantDensity (d := d)) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 - Real.exp (-⟪allOnes d, x⟫) : ℝ) := by
    fun_prop
  exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable

/-- Adding the all-ones vector keeps a vector in the nonnegative orthant. -/
private lemma add_allOnes_mem_nonnegOrthant {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) : u + allOnes d ∈ nonnegOrthant d := by
  intro i
  have hui := hu i
  have hcoord : (u + allOnes d) i = u i + 1 := by simp [allOnes]
  rw [hcoord]
  linarith

/-- Exponential functions of inner products with orthant vectors are integrable against a finite
measure supported on the orthant. -/
private lemma integrable_exp_neg_inner_of_support_orthant
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : μ (nonnegOrthant d)ᶜ = 0) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-⟪u, x⟫)) μ := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-⟪u, x⟫) := by
    fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_nonnegOrthant_of_compl_eq_zero hμ] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inner_nonneg_of_mem_nonnegOrthant hu hx))

/-- The orthant density is positive on the orthant away from the origin. -/
theorem orthantDensity_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ nonnegOrthant d) (hne : x ≠ 0) : 0 < orthantDensity x := by
  have hpos : 0 < ⟪allOnes d, x⟫ := inner_allOnes_pos_of_ne_zero hx hne
  have hnonneg : 0 ≤ 1 - Real.exp (-⟪allOnes d, x⟫) := by
    have hexp : Real.exp (-⟪allOnes d, x⟫) < 1 := by
      calc
        Real.exp (-⟪allOnes d, x⟫) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    linarith
  have hposval : 0 < 1 - Real.exp (-⟪allOnes d, x⟫) := by
    have hexp : Real.exp (-⟪allOnes d, x⟫) < 1 := by
      calc
        Real.exp (-⟪allOnes d, x⟫) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    linarith
  exact ENNReal.ofReal_pos.mpr hposval

/-- The finite measure on the orthant associated with an orthant pair. -/
noncomputable def orthantMeasure (T : OrthantPair d) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (ENNReal.ofReal ⟪allOnes d, T.drift⟫) • Measure.dirac 0 +
    T.levy.withDensity orthantDensity

/-- The orthant measure is finite. -/
theorem isFiniteMeasure_orthantMeasure (T : OrthantPair d) :
    IsFiniteMeasure (orthantMeasure T) := by
  constructor
  unfold orthantMeasure
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, lintegral_one_sub_exp_neg_lt_top T allOnes_mem_nonnegOrthant⟩

/-- The orthant measure is supported on the closed nonnegative orthant. -/
theorem orthantMeasure_compl (T : OrthantPair d) :
    orthantMeasure T (nonnegOrthant d)ᶜ = 0 := by
  unfold orthantMeasure
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, withDensity_apply _
    (isClosed_nonnegOrthant.measurableSet.compl)]
  have hdirac : (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ = 0 := by
    rw [Measure.dirac_apply]
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegOrthant d := by
      intro i
      simp
    exact Set.indicator_of_notMem (by simp [Set.mem_compl_iff, h0]) 1
  rw [hdirac, mul_zero, zero_add]
  exact setLIntegral_measure_zero _ _ T.levy_compl

/-- Multiplying the orthant measure by the inverse orthant density recovers the Lévy measure. -/
theorem withDensity_orthantDensityInv_orthantMeasure (T : OrthantPair d) :
    (orthantMeasure T).withDensity (fun x : EuclideanSpace ℝ (Fin d) ↦
        if x = 0 then 0 else (orthantDensity x)⁻¹) = T.levy := by
  let inv : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ if x = 0 then 0 else (orthantDensity x)⁻¹
  have h1 : ((ENNReal.ofReal ⟪allOnes d, T.drift⟫) •
      Measure.dirac (0 : EuclideanSpace ℝ (Fin d))).withDensity inv = 0 := by
    rw [withDensity_smul_measure, dirac_withDensity]
    have h0 : inv 0 = 0 := by simp [inv]
    rw [h0, zero_smul, smul_zero]
  have hne0_ae : ∀ᵐ x ∂T.levy, x ≠ 0 := by
    rw [ae_iff]
    have hset : {x : EuclideanSpace ℝ (Fin d) | ¬ x ≠ 0} = {0} := by
      ext x
      simp
    rw [hset]
    exact T.levy_zero
  have hpos_ae : ∀ᵐ x ∂T.levy, orthantDensity x ≠ 0 := by
    filter_upwards [ae_mem_nonnegOrthant_of_compl_eq_zero T.levy_compl, hne0_ae] with x hx hne
    exact (orthantDensity_pos_of_ne_zero hx hne).ne'
  have hne_top : ∀ᵐ x ∂T.levy, orthantDensity x ≠ ∞ :=
    ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top.ne
  have h2 : (T.levy.withDensity orthantDensity).withDensity inv = T.levy := by
    have hinv_ae : inv =ᵐ[T.levy] fun x ↦ (orthantDensity x)⁻¹ := by
      change ∀ᵐ x ∂T.levy, inv x = (orthantDensity x)⁻¹
      rw [ae_iff]
      refine measure_mono_null ?_ T.levy_zero
      intro x hx
      by_contra hne
      have hne0 : x ≠ 0 := by simpa using hne
      have : inv x = (orthantDensity x)⁻¹ := by simp [inv, hne0]
      exact hx this
    have hinv_ae' : inv =ᵐ[T.levy.withDensity orthantDensity] fun x ↦ (orthantDensity x)⁻¹ :=
      (withDensity_absolutelyContinuous T.levy orthantDensity).ae_eq hinv_ae
    rw [withDensity_congr_ae hinv_ae']
    exact withDensity_inv_same measurable_orthantDensity hpos_ae hne_top
  unfold orthantMeasure
  rw [withDensity_add_measure, h1, h2, zero_add]

/-- The closed nonnegative orthant as a type. -/
private abbrev Orthant (d : ℕ) := ↥(nonnegOrthant d)

/-- The bounded continuous exponential function on the orthant associated with a vector `u`. -/
private noncomputable def orthantExpFun (u : Orthant d) : Orthant d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : Orthant d ↦ Real.exp (-⟪(u : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫),
      Real.continuous_exp.comp
        ((continuous_const.inner continuous_subtype_val).neg)⟩
    1
    (by
      intro x y
      change dist (Real.exp (-⟪(u : EuclideanSpace ℝ (Fin d)),
          (x : EuclideanSpace ℝ (Fin d))⟫))
        (Real.exp (-⟪(u : EuclideanSpace ℝ (Fin d)),
          (y : EuclideanSpace ℝ (Fin d))⟫)) ≤ 1
      rw [Real.dist_eq]
      have hx_pos : 0 < Real.exp (-⟪(u : EuclideanSpace ℝ (Fin d)),
          (x : EuclideanSpace ℝ (Fin d))⟫) := Real.exp_pos _
      have hy_pos : 0 < Real.exp (-⟪(u : EuclideanSpace ℝ (Fin d)),
          (y : EuclideanSpace ℝ (Fin d))⟫) := Real.exp_pos _
      have hx_le : Real.exp (-⟪(u : EuclideanSpace ℝ (Fin d)),
          (x : EuclideanSpace ℝ (Fin d))⟫) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have := inner_nonneg_of_mem_nonnegOrthant u.2 x.2
          linarith)
      have hy_le : Real.exp (-⟪(u : EuclideanSpace ℝ (Fin d)),
          (y : EuclideanSpace ℝ (Fin d))⟫) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have := inner_nonneg_of_mem_nonnegOrthant u.2 y.2
          linarith)
      rw [abs_le]
      constructor <;> linarith)

@[local simp] private lemma orthantExpFun_apply (u x : Orthant d) :
    orthantExpFun u x = Real.exp (-⟪(u : EuclideanSpace ℝ (Fin d)),
      (x : EuclideanSpace ℝ (Fin d))⟫) := rfl

/-- A submodule spanned by a set closed under multiplication is closed under multiplication. -/
private lemma span_mul_mem {α : Type*} [TopologicalSpace α] {s : Set (α →ᵇ ℝ)}
    (hmul : ∀ f ∈ s, ∀ g ∈ s, f * g ∈ Submodule.span ℝ s)
    {f g : α →ᵇ ℝ} (hf : f ∈ Submodule.span ℝ s) (hg : g ∈ Submodule.span ℝ s) :
    f * g ∈ Submodule.span ℝ s := by
  have h1 : ∀ f ∈ s, ∀ g ∈ Submodule.span ℝ s, f * g ∈ Submodule.span ℝ s := by
    intro f hf g hg
    refine Submodule.span_induction (p := fun g _ ↦ f * g ∈ Submodule.span ℝ s) ?_ ?_ ?_ ?_ hg
    · intro g hg
      exact hmul f hf g hg
    · simp
    · intro g h hg hh ihg ihh
      rw [mul_add]
      exact Submodule.add_mem _ ihg ihh
    · intro a g hg ihg
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ a ihg
  refine Submodule.span_induction (p := fun f _ ↦ f * g ∈ Submodule.span ℝ s) ?_ ?_ ?_ ?_ hf
  · intro f hf
    exact h1 f hf g hg
  · simp
  · intro f h hf hh ihf ihh
    rw [add_mul]
    exact Submodule.add_mem _ ihf ihh
  · intro a f hf ihf
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ a ihf

/-- The identity function lies in the span of the orthant exponential functions. -/
private lemma one_mem_orthantSpan :
    (1 : Orthant d →ᵇ ℝ) ∈ Submodule.span ℝ (Set.range (orthantExpFun (d := d))) := by
  refine Submodule.subset_span ⟨⟨0, ?_⟩, ?_⟩
  · intro i
    simp
  · apply BoundedContinuousFunction.ext
    intro x
    rw [orthantExpFun_apply]
    simp

/-- The subalgebra of bounded continuous functions generated by the orthant exponentials. -/
private noncomputable def orthantSubalgebra (d : ℕ) : StarSubalgebra ℝ (Orthant d →ᵇ ℝ) :=
  { carrier := Submodule.span ℝ (Set.range (orthantExpFun (d := d)))
    mul_mem' := by
      intro f g hf hg
      refine span_mul_mem ?_ hf hg
      rintro - ⟨u, rfl⟩ - ⟨v, rfl⟩
      refine Submodule.subset_span ⟨⟨(u : EuclideanSpace ℝ (Fin d)) + (v : EuclideanSpace ℝ (Fin d)),
        ?_⟩, ?_⟩
      · intro i
        rw [PiLp.add_apply]
        exact add_nonneg (u.2 i) (v.2 i)
      · apply BoundedContinuousFunction.ext
        intro x
        rw [orthantExpFun_apply, BoundedContinuousFunction.coe_mul, Pi.mul_apply,
          orthantExpFun_apply, orthantExpFun_apply]
        change Real.exp (-⟪(u : EuclideanSpace ℝ (Fin d)) +
            (v : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫) =
          Real.exp (-⟪(u : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫) *
          Real.exp (-⟪(v : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫)
        rw [inner_add_left, ← Real.exp_add]
        congr 1
        ring
    one_mem' := one_mem_orthantSpan
    add_mem' := fun hf hg ↦ Submodule.add_mem _ hf hg
    zero_mem' := Submodule.zero_mem _
    algebraMap_mem' := by
      intro r
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r one_mem_orthantSpan
    star_mem' := by
      intro f hf
      have hstar : star f = f := by
        ext x
        simp [BoundedContinuousFunction.star_apply]
      simpa [hstar] using hf }

/-- The orthant subalgebra separates points of the orthant. -/
private lemma orthantSubalgebra_separatesPoints :
    (StarSubalgebra.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)
      (orthantSubalgebra d)).SeparatesPoints := by
  intro x y hxy
  have hne : (x : EuclideanSpace ℝ (Fin d)) ≠ (y : EuclideanSpace ℝ (Fin d)) := by
    intro h
    exact hxy (Subtype.ext h)
  have hcoord : ∃ i : Fin d, (x : EuclideanSpace ℝ (Fin d)) i ≠
      (y : EuclideanSpace ℝ (Fin d)) i := by
    by_contra h
    apply hne
    exact PiLp.ext fun i ↦ not_not.mp (not_exists.mp h i)
  obtain ⟨i, hi⟩ := hcoord
  let u : Orthant d :=
    ⟨EuclideanSpace.single i 1, by
      intro j
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji]⟩
  let g : C(Orthant d, ℝ) := BoundedContinuousFunction.toContinuousMapStarₐ ℝ (orthantExpFun u)
  have hgmem : g ∈ (StarSubalgebra.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)
      (orthantSubalgebra d) : Set C(Orthant d, ℝ)) :=
    StarSubalgebra.mem_map.mpr ⟨orthantExpFun u, Submodule.subset_span ⟨u, rfl⟩, rfl⟩
  refine ⟨(g : Orthant d → ℝ), ⟨g, hgmem, rfl⟩, ?_⟩
  have hval : ∀ z : Orthant d,
      (g : Orthant d → ℝ) z = Real.exp (-(z : EuclideanSpace ℝ (Fin d)) i) := by
    intro z
    simp [g, orthantExpFun_apply, u, EuclideanSpace.inner_single_left]
  rw [hval x, hval y]
  intro heq
  have hneg := Real.exp_injective heq
  exact hi (by linarith)

/-- The Laplace integral of the orthant measure is a difference of orthant exponents. -/
theorem integral_exp_neg_inner_orthantMeasure (T : OrthantPair d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    (∫ x, Real.exp (-⟪u, x⟫) ∂(orthantMeasure T)) =
      orthantExponent T (u + allOnes d) - orthantExponent T u := by
  let c : ℝ≥0∞ := ENNReal.ofReal ⟪allOnes d, T.drift⟫
  let μ0 : Measure (EuclideanSpace ℝ (Fin d)) := c • Measure.dirac 0
  let μ1 : Measure (EuclideanSpace ℝ (Fin d)) := T.levy.withDensity orthantDensity
  have hfin0 : IsFiniteMeasure μ0 := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hfin1 : IsFiniteMeasure μ1 := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_one_sub_exp_neg_lt_top T allOnes_mem_nonnegOrthant
  have : IsFiniteMeasure μ0 := hfin0
  have : IsFiniteMeasure μ1 := hfin1
  have hsupp0 : μ0 (nonnegOrthant d)ᶜ = 0 := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegOrthant d := by
      intro i
      simp
    rw [Set.indicator_of_notMem (by simp [Set.mem_compl_iff, h0]), mul_zero]
  have hsupp1 : μ1 (nonnegOrthant d)ᶜ = 0 := by
    rw [withDensity_apply _ (isClosed_nonnegOrthant.measurableSet.compl)]
    exact setLIntegral_measure_zero _ _ T.levy_compl
  have hInt0 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-⟪u, x⟫)) μ0 :=
    integrable_exp_neg_inner_of_support_orthant hsupp0 hu
  have hInt1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-⟪u, x⟫)) μ1 :=
    integrable_exp_neg_inner_of_support_orthant hsupp1 hu
  have horth : orthantMeasure T = μ0 + μ1 := rfl
  rw [horth, integral_add_measure hInt0 hInt1]
  have h0 : (∫ x, Real.exp (-⟪u, x⟫) ∂μ0) = ⟪allOnes d, T.drift⟫ := by
    rw [integral_smul_measure, integral_dirac]
    have hc : c.toReal = ⟪allOnes d, T.drift⟫ :=
      ENNReal.toReal_ofReal
        (inner_nonneg_of_mem_nonnegOrthant allOnes_mem_nonnegOrthant T.drift_mem)
    rw [hc]
    simp
  have h1 : (∫ x, Real.exp (-⟪u, x⟫) ∂μ1) =
      ∫ x, (1 - Real.exp (-⟪allOnes d, x⟫)) * Real.exp (-⟪u, x⟫) ∂T.levy := by
    rw [integral_withDensity_eq_integral_toReal_smul measurable_orthantDensity
      (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_nonnegOrthant_of_compl_eq_zero T.levy_compl] with x hx
    have hpos : 0 ≤ 1 - Real.exp (-⟪allOnes d, x⟫) :=
      (one_sub_exp_neg_inner_bounds allOnes_mem_nonnegOrthant hx).1
    have htoReal : (orthantDensity x).toReal = 1 - Real.exp (-⟪allOnes d, x⟫) := by
      simp [orthantDensity, ENNReal.toReal_ofReal hpos]
    rw [htoReal, smul_eq_mul]
  have hExp : orthantExponent T (u + allOnes d) - orthantExponent T u =
      ⟪allOnes d, T.drift⟫ +
        ∫ x, (1 - Real.exp (-⟪allOnes d, x⟫)) * Real.exp (-⟪u, x⟫) ∂T.levy := by
    unfold orthantExponent
    rw [inner_add_left]
    have hint_u : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - Real.exp (-⟪u, x⟫))
        T.levy := integrable_one_sub_exp_neg_inner T hu
    have hint_u1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        1 - Real.exp (-⟪u + allOnes d, x⟫)) T.levy :=
      integrable_one_sub_exp_neg_inner T (add_allOnes_mem_nonnegOrthant hu)
    have hI : (∫ x, (1 - Real.exp (-⟪u + allOnes d, x⟫)) ∂T.levy) -
        ∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂T.levy =
        ∫ x, ((1 - Real.exp (-⟪u + allOnes d, x⟫)) -
          (1 - Real.exp (-⟪u, x⟫))) ∂T.levy := (integral_sub hint_u1 hint_u).symm
    calc
      (⟪u, T.drift⟫ + ⟪allOnes d, T.drift⟫ +
            ∫ x, (1 - Real.exp (-⟪u + allOnes d, x⟫)) ∂T.levy) -
          (⟪u, T.drift⟫ + ∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂T.levy)
          = ⟪allOnes d, T.drift⟫ +
              ((∫ x, (1 - Real.exp (-⟪u + allOnes d, x⟫)) ∂T.levy) -
                ∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂T.levy) := by ring
      _ = ⟪allOnes d, T.drift⟫ +
            ∫ x, ((1 - Real.exp (-⟪u + allOnes d, x⟫)) -
              (1 - Real.exp (-⟪u, x⟫))) ∂T.levy := by rw [hI]
      _ = ⟪allOnes d, T.drift⟫ +
            ∫ x, (1 - Real.exp (-⟪allOnes d, x⟫)) * Real.exp (-⟪u, x⟫) ∂T.levy := by
          congr 1
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [inner_add_left,
            show -(⟪u, x⟫ + ⟪allOnes d, x⟫) = -⟪u, x⟫ + -⟪allOnes d, x⟫ by ring,
            Real.exp_add]
          ring
  rw [h0, h1, hExp]

/-- Bounded continuous functions are integrable against a finite measure. -/
private lemma integrable_boundedContinuous {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ] (f : α →ᵇ ℝ) :
    Integrable (fun x : α ↦ f x) μ := by
  refine Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ fun x ↦ ?_)
  exact BoundedContinuousFunction.norm_coe_le_norm f x

/-- Integrals against a subtype comap measure in terms of the ambient measure. -/
private lemma integral_comap_subtype_val_bounded
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ (nonnegOrthant d)ᶜ = 0)
    (g : Orthant d →ᵇ ℝ) :
    (∫ x : Orthant d, g x
        ∂(Measure.comap (Subtype.val : Orthant d → EuclideanSpace ℝ (Fin d)) μ)) =
      ∫ x : EuclideanSpace ℝ (Fin d),
        (if hx : x ∈ nonnegOrthant d then g ⟨x, hx⟩ else 0) ∂μ := by
  classical
  have hmeas_s : MeasurableSet (nonnegOrthant d) := isClosed_nonnegOrthant.measurableSet
  let ext_g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ if hx : x ∈ nonnegOrthant d then g ⟨x, hx⟩ else 0
  have h1 : (∫ x : Orthant d, g x
      ∂(Measure.comap (Subtype.val : Orthant d → EuclideanSpace ℝ (Fin d)) μ)) =
      ∫ x in nonnegOrthant d, ext_g x ∂μ := by
    rw [← integral_subtype_comap hmeas_s ext_g]
    congr 1
    ext x
    simp [ext_g, x.2]
  rw [h1]
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_nonnegOrthant_of_compl_eq_zero hμ)]

/-- Finite measures supported on the nonnegative orthant are determined by their Laplace
transforms on the orthant. -/
theorem eq_of_laplaceTransform_eq_on_nonnegOrthant
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (nonnegOrthant d)ᶜ = 0) (hν : ν (nonnegOrthant d)ᶜ = 0)
    (h : ∀ u ∈ nonnegOrthant d,
      ∫ x, Real.exp (-⟪u, x⟫) ∂μ = ∫ x, Real.exp (-⟪u, x⟫) ∂ν) :
    μ = ν := by
  classical
  have hclosed : IsClosed (nonnegOrthant d) := isClosed_nonnegOrthant
  have hmeas_s : MeasurableSet (nonnegOrthant d) := hclosed.measurableSet
  have : PolishSpace (Orthant d) := hclosed.polishSpace
  let μX : Measure (Orthant d) := Measure.comap (Subtype.val : Orthant d → EuclideanSpace ℝ (Fin d)) μ
  let νX : Measure (Orthant d) := Measure.comap (Subtype.val : Orthant d → EuclideanSpace ℝ (Fin d)) ν
  have hfinμX : IsFiniteMeasure μX := by
    constructor
    rw [_root_.comap_subtype_coe_apply hmeas_s μ Set.univ]
    have himg : (Subtype.val : Orthant d → EuclideanSpace ℝ (Fin d)) '' Set.univ =
        nonnegOrthant d := by
      ext x
      constructor
      · rintro ⟨y, -, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩
    rw [himg]
    exact measure_lt_top μ _
  have hfinνX : IsFiniteMeasure νX := by
    constructor
    rw [_root_.comap_subtype_coe_apply hmeas_s ν Set.univ]
    have himg : (Subtype.val : Orthant d → EuclideanSpace ℝ (Fin d)) '' Set.univ =
        nonnegOrthant d := by
      ext x
      constructor
      · rintro ⟨y, -, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩
    rw [himg]
    exact measure_lt_top ν _
  have : IsFiniteMeasure μX := hfinμX
  have : IsFiniteMeasure νX := hfinνX
  have heq : ∀ g ∈ orthantSubalgebra (d := d),
      ∫ x : Orthant d, g x ∂μX = ∫ x : Orthant d, g x ∂νX := by
    intro g hg
    have hspan : g ∈ Submodule.span ℝ (Set.range (orthantExpFun (d := d))) := hg
    refine Submodule.span_induction (s := Set.range (orthantExpFun (d := d)))
      (p := fun g _ ↦ ∫ x : Orthant d, g x ∂μX = ∫ x : Orthant d, g x ∂νX) ?_ ?_ ?_ ?_ hspan
    · rintro - ⟨u, rfl⟩
      rw [integral_comap_subtype_val_bounded hμ (orthantExpFun u),
          integral_comap_subtype_val_bounded hν (orthantExpFun u)]
      have hgen : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))), ρ (nonnegOrthant d)ᶜ = 0 →
          (∫ x : EuclideanSpace ℝ (Fin d),
              (if hx : x ∈ nonnegOrthant d then orthantExpFun u ⟨x, hx⟩ else 0) ∂ρ) =
            ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-⟪(u : EuclideanSpace ℝ (Fin d)), x⟫) ∂ρ := by
        intro ρ hρ
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_nonnegOrthant_of_compl_eq_zero hρ] with x hx
        simp [hx]
      rw [hgen μ hμ, hgen ν hν]
      exact h (u : EuclideanSpace ℝ (Fin d)) u.2
    · simp
    · intro f g hf hg ihf ihg
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (integrable_boundedContinuous f) (integrable_boundedContinuous g),
          integral_add (integrable_boundedContinuous f) (integrable_boundedContinuous g),
          ihf, ihg]
    · intro a f hf ihf
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, ihf]
  have hXY : μX = νX :=
    MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ)
      (orthantSubalgebra_separatesPoints (d := d)) heq
  have hmapμ : (Measure.comap (Subtype.val : Orthant d → EuclideanSpace ℝ (Fin d)) μ).map
      Subtype.val = μ := by
    rw [_root_.map_comap_subtype_coe hmeas_s μ]
    exact Measure.restrict_eq_self_of_ae_mem (ae_mem_nonnegOrthant_of_compl_eq_zero hμ)
  have hmapν : (Measure.comap (Subtype.val : Orthant d → EuclideanSpace ℝ (Fin d)) ν).map
      Subtype.val = ν := by
    rw [_root_.map_comap_subtype_coe hmeas_s ν]
    exact Measure.restrict_eq_self_of_ae_mem (ae_mem_nonnegOrthant_of_compl_eq_zero hν)
  have hmap := congrArg (fun m : Measure (Orthant d) ↦
    m.map (Subtype.val : Orthant d → EuclideanSpace ℝ (Fin d))) hXY
  rwa [hmapμ, hmapν] at hmap

/-- The characteristic pair on the orthant is determined by its Laplace exponent on the orthant. -/
theorem orthantPair_eq_of_orthantExponent_eq {T T' : OrthantPair d}
    (h : ∀ u ∈ nonnegOrthant d, orthantExponent T u = orthantExponent T' u) : T = T' := by
  have : IsFiniteMeasure (orthantMeasure T) := isFiniteMeasure_orthantMeasure T
  have : IsFiniteMeasure (orthantMeasure T') := isFiniteMeasure_orthantMeasure T'
  have hmeas : orthantMeasure T = orthantMeasure T' := by
    apply eq_of_laplaceTransform_eq_on_nonnegOrthant
    · exact orthantMeasure_compl T
    · exact orthantMeasure_compl T'
    · intro u hu
      rw [integral_exp_neg_inner_orthantMeasure T hu,
        integral_exp_neg_inner_orthantMeasure T' hu,
        h u hu, h (u + allOnes d) (add_allOnes_mem_nonnegOrthant hu)]
  have hlevy : T.levy = T'.levy := by
    have h1 := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦
      m.withDensity (fun x ↦ if x = 0 then 0 else (orthantDensity x)⁻¹)) hmeas
    rw [withDensity_orthantDensityInv_orthantMeasure T,
      withDensity_orthantDensityInv_orthantMeasure T'] at h1
    exact h1
  have hdrift : T.drift = T'.drift := by
    ext i
    let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have hu : u ∈ nonnegOrthant d := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp [u]
      · simp [u, hji]
    have horth := h u hu
    have hlevy_int : (∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂T.levy) =
        ∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂T'.levy := by rw [hlevy]
    unfold orthantExponent at horth
    rw [hlevy_int] at horth
    have hinner : ⟪u, T.drift⟫ = ⟪u, T'.drift⟫ := by linarith
    have h1 : ⟪u, T.drift⟫ = T.drift i := by
      simp [u, EuclideanSpace.inner_single_left]
    have h2 : ⟪u, T'.drift⟫ = T'.drift i := by
      simp [u, EuclideanSpace.inner_single_left]
    rw [h1, h2] at hinner
    exact hinner
  cases T with
  | mk drift levy hmem hcomp hzero hlint =>
    cases T' with
    | mk drift' levy' hmem' hcomp' hzero' hlint' =>
      simp only at hdrift hlevy
      subst drift'
      subst levy'
      rfl

end Kallenberg.Internal.InfinitelyDivisible
