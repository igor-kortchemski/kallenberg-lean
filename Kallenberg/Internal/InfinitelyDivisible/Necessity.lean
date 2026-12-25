/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
public import Kallenberg.Internal.InfinitelyDivisible.Approximation
public import Kallenberg.Internal.InfinitelyDivisible.Assembly
public import Kallenberg.Internal.InfinitelyDivisible.Orthant

/-! # Auxiliary results

[kallenberg2021], 7.5, necessity, and the counterexample to the literal reading of 7.7 (iii).

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.LevyKhinchin`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-- A point of `ℝ²` with the two given coordinates. -/
noncomputable def nodePt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then a else b)

/-- The first coordinate of `nodePt`. -/
lemma nodePt_zero (a b : ℝ) : nodePt a b 0 = a := by
  simp [nodePt]

/-- The second coordinate of `nodePt`. -/
lemma nodePt_one (a b : ℝ) : nodePt a b 1 = b := by
  simp [nodePt]

/-- The Euclidean norm of `nodePt`. -/
lemma norm_nodePt (a b : ℝ) : ‖nodePt a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_two]
  simp [nodePt]

/-- The characteristic pair with zero drift and Lévy measure a Dirac mass at a nonzero point of
the nonnegative orthant. -/
noncomputable def nodeDiracOrthantPair (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ nonnegOrthant d) (hx0 : x ≠ 0) : OrthantPair d where
  drift := 0
  levy := Measure.dirac x
  drift_mem := by intro i; simp
  levy_compl := by
    rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hx)]
  levy_zero := by
    rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hx0)]
  lintegral_lt_top := by simp

/-- The Laplace exponent of a characteristic pair with zero drift and Dirac Lévy measure. -/
lemma orthantExponent_nodeDirac (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ nonnegOrthant d) (hx0 : x ≠ 0) (u : EuclideanSpace ℝ (Fin d)) :
    orthantExponent (nodeDiracOrthantPair x hx hx0) u =
      1 - Real.exp (-⟪u, x⟫) := by
  simp [orthantExponent, nodeDiracOrthantPair]

/-- The componentwise truncated drift of a characteristic pair with zero drift and Dirac Lévy
measure. -/
lemma componentwiseTruncDrift_nodeDirac (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ nonnegOrthant d) (hx0 : x ≠ 0) (h : ℝ) :
    (nodeDiracOrthantPair x hx hx0).componentwiseTruncDrift h =
      if ∀ i, x i ≤ h then x else 0 := by
  rw [show (nodeDiracOrthantPair x hx hx0).componentwiseTruncDrift h =
    (0 : EuclideanSpace ℝ (Fin d)) + ∫ y in {y | ∀ i, y i ≤ h}, y ∂Measure.dirac x by rfl]
  rw [zero_add, setIntegral_dirac]
  simp

/-- [kallenberg2021], Theorem 7.7(iii), counterexample to the componentwise reading: the pairs with
zero drift and Lévy measures `δ_(1+1/(n+1), 1)` converge weakly, while their componentwise truncated
drifts do not. -/
theorem not_tendstoIffOrthantCharacteristicsComponentwiseCutoff :
    ¬ TendstoIffOrthantCharacteristicsComponentwiseCutoff := by
  intro hprinted
  let E := EuclideanSpace ℝ (Fin 2)
  let x : ℕ → E := fun n => nodePt (1 + 1 / ((n : ℝ) + 1)) 1
  let x₀ : E := nodePt 1 1
  have hcoord_pos : ∀ n : ℕ, (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by
      positivity
    linarith
  have hx_mem : ∀ n, x n ∈ nonnegOrthant 2 := by
    intro n i
    fin_cases i
    · show 0 ≤ nodePt (1 + 1 / ((n : ℝ) + 1)) 1 0
      rw [nodePt_zero]
      linarith [hcoord_pos n]
    · show 0 ≤ nodePt (1 + 1 / ((n : ℝ) + 1)) 1 1
      rw [nodePt_one]
      norm_num
  have hx0_mem : x₀ ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i
    · show 0 ≤ nodePt 1 1 0
      rw [nodePt_zero]
      norm_num
    · show 0 ≤ nodePt 1 1 1
      rw [nodePt_one]
      norm_num
  have hx_ne : ∀ n, x n ≠ 0 := by
    intro n hzero
    have h0 := congrFun (congrArg WithLp.ofLp hzero) 0
    simp only [x, nodePt_zero, WithLp.ofLp_zero, Pi.zero_apply] at h0
    linarith [hcoord_pos n]
  have hx0_ne : x₀ ≠ 0 := by
    intro hzero
    have h0 := congrFun (congrArg WithLp.ofLp hzero) 0
    simp [x₀, nodePt_zero] at h0
  let T : ℕ → OrthantPair 2 := fun n => nodeDiracOrthantPair (x n) (hx_mem n) (hx_ne n)
  let T₀ : OrthantPair 2 := nodeDiracOrthantPair x₀ hx0_mem hx0_ne
  have hex : ∀ n, ∃ m : Measure E, IsProbabilityMeasure m ∧
      m (nonnegOrthant 2)ᶜ = 0 ∧ HasOrthantCharacteristics m (T n) :=
    fun n => exists_hasOrthantCharacteristics (T n)
  let μ : ℕ → ProbabilityMeasure E := fun n =>
    ⟨Classical.choose (hex n), (Classical.choose_spec (hex n)).1⟩
  have hμsupp : ∀ n, (μ n : Measure E) (nonnegOrthant 2)ᶜ = 0 :=
    fun n => (Classical.choose_spec (hex n)).2.1
  have hμchar : ∀ n, HasOrthantCharacteristics (μ n : Measure E) (T n) :=
    fun n => (Classical.choose_spec (hex n)).2.2
  have hex₀ : ∃ m : Measure E, IsProbabilityMeasure m ∧
      m (nonnegOrthant 2)ᶜ = 0 ∧ HasOrthantCharacteristics m T₀ :=
    exists_hasOrthantCharacteristics T₀
  let μ₀ : ProbabilityMeasure E :=
    ⟨Classical.choose hex₀, (Classical.choose_spec hex₀).1⟩
  have hμ₀supp : (μ₀ : Measure E) (nonnegOrthant 2)ᶜ = 0 :=
    (Classical.choose_spec hex₀).2.1
  have hμ₀char : HasOrthantCharacteristics (μ₀ : Measure E) T₀ :=
    (Classical.choose_spec hex₀).2.2
  have hxlim : Tendsto x atTop (𝓝 x₀) := by
    let e := PiLp.homeomorph (p := 2) (β := fun _ : Fin 2 => ℝ)
    have hpi : Tendsto (fun n : ℕ => e (x n)) atTop (𝓝 (e x₀)) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · show Tendsto (fun n : ℕ => nodePt (1 + 1 / ((n : ℝ) + 1)) 1 0) atTop
          (𝓝 (nodePt 1 1 0))
        simp only [nodePt_zero]
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have h' : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add h
        simpa using h'
      · show Tendsto (fun n : ℕ => nodePt (1 + 1 / ((n : ℝ) + 1)) 1 1) atTop
          (𝓝 (nodePt 1 1 1))
        simp only [nodePt_one]
        exact tendsto_const_nhds
    have hcomp := e.symm.continuous.continuousAt.tendsto.comp hpi
    simpa [e, Function.comp_def] using hcomp
  have hconv : Tendsto μ atTop (𝓝 μ₀) := by
    refine (Kallenberg.weak_convergence_iff_laplace μ μ₀
      (fun n => node_ae_mem_nonnegOrthant (hμsupp n))
      (node_ae_mem_nonnegOrthant hμ₀supp)).mpr ?_
    intro u hu
    have hlap_n : ∀ n, laplaceTransform (μ n : Measure E) u =
        Real.exp (-orthantExponent (T n) u) := fun n =>
      laplaceTransform_eq_exp_neg_orthantExponent (hμchar n) hu
    have hlap_0 : laplaceTransform (μ₀ : Measure E) u =
        Real.exp (-orthantExponent T₀ u) :=
      laplaceTransform_eq_exp_neg_orthantExponent hμ₀char hu
    rw [hlap_0]
    have h1 : ∀ n, orthantExponent (T n) u = 1 - Real.exp (-⟪u, x n⟫) :=
      fun n => orthantExponent_nodeDirac (x n) (hx_mem n) (hx_ne n) u
    have h2 : orthantExponent T₀ u = 1 - Real.exp (-⟪u, x₀⟫) :=
      orthantExponent_nodeDirac x₀ hx0_mem hx0_ne u
    have hE : Tendsto (fun n => orthantExponent (T n) u) atTop (𝓝 (orthantExponent T₀ u)) := by
      simp_rw [h1, h2]
      have hc : Continuous fun y : E => 1 - Real.exp (-⟪u, y⟫) := by fun_prop
      exact hc.continuousAt.tendsto.comp hxlim
    have hcomp : Tendsto (fun n => Real.exp (-orthantExponent (T n) u)) atTop
        (𝓝 (Real.exp (-orthantExponent T₀ u))) :=
      Real.continuous_exp.continuousAt.tendsto.comp hE.neg
    simpa only [hlap_n] using hcomp
  have hsphere : T₀.levy {y | ‖y‖ = 1} = 0 := by
    change Measure.dirac x₀ {y : E | ‖y‖ = 1} = 0
    rw [Measure.dirac_apply]
    have hnorm : ‖x₀‖ = Real.sqrt 2 := by
      change ‖nodePt 1 1‖ = Real.sqrt 2
      rw [norm_nodePt]
      norm_num
    have hne : ‖x₀‖ ≠ 1 := by
      rw [hnorm]
      norm_num
    simp [hne]
  have hiff := hprinted 2 μ μ₀ T T₀ hμchar hμ₀char 1 zero_lt_one hsphere
  have hdrift_conv : Tendsto (fun n => (T n).componentwiseTruncDrift 1) atTop
      (𝓝 (T₀.componentwiseTruncDrift 1)) := hiff.mp hconv |>.1
  have hzero : ∀ n, (T n).componentwiseTruncDrift 1 = 0 := by
    intro n
    rw [componentwiseTruncDrift_nodeDirac]
    have hnot : ¬ ∀ i : Fin 2, x n i ≤ 1 := by
      intro hall
      have h0 : nodePt (1 + 1 / ((n : ℝ) + 1)) 1 0 ≤ 1 := hall 0
      rw [nodePt_zero] at h0
      linarith [hcoord_pos n]
    simp [hnot]
  have hlim0 : Tendsto (fun n => (T n).componentwiseTruncDrift 1) atTop (𝓝 (0 : E)) := by
    have hconst : Tendsto (fun _ : ℕ => (0 : E)) atTop (𝓝 0) := tendsto_const_nhds
    refine hconst.congr' ?_
    filter_upwards with n
    exact (hzero n).symm
  have hT0zero : T₀.componentwiseTruncDrift 1 = 0 :=
    tendsto_nhds_unique hdrift_conv hlim0
  have hT0eq : T₀.componentwiseTruncDrift 1 = x₀ := by
    rw [componentwiseTruncDrift_nodeDirac]
    have hall : ∀ i : Fin 2, x₀ i ≤ 1 := by
      intro i
      fin_cases i
      · simp [x₀, nodePt_zero]
      · simp [x₀, nodePt_one]
    simp [hall]
  have hx0zero : x₀ = 0 := by
    rw [← hT0eq, hT0zero]
  exact hx0_ne hx0zero

/-- Scaling a characteristic triple by the inverse of a positive integer. -/
noncomputable def nodeScaleLevyTriple (T : LevyTriple d) (n : ℕ) : LevyTriple d where
  cov := ((n : ℝ)⁻¹) • T.cov
  drift := ((n : ℝ)⁻¹) • T.drift
  levy := ENNReal.ofReal ((n : ℝ)⁻¹) • T.levy
  posSemidef := T.posSemidef.smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  isLevyMeasure := by
    constructor
    · rw [Measure.smul_apply, smul_eq_mul, T.isLevyMeasure.zero, mul_zero]
    · rw [lintegral_smul_measure]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top T.isLevyMeasure.lintegral_lt_top

/-- The quadratic form of a scaled covariance matrix. -/
private lemma nodeReal_cov_scale (T : LevyTriple d) (n : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ i, ∑ j, u i * ((((n : ℝ)⁻¹) • T.cov) i j) * u j) =
      (n : ℝ)⁻¹ * (∑ i, ∑ j, u i * T.cov i j * u j) := by
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Scaling a characteristic triple scales its Lévy–Khinchin exponent. -/
lemma levyExponent_nodeScaleLevyTriple (T : LevyTriple d) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    levyExponent (nodeScaleLevyTriple T n) u =
      (((n : ℝ)⁻¹ : ℝ) : ℂ) * levyExponent T u := by
  have hc : (ENNReal.ofReal ((n : ℝ)⁻¹)).toReal = (n : ℝ)⁻¹ :=
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n))
  unfold levyExponent
  simp only [nodeScaleLevyTriple]
  rw [integral_smul_measure, hc, Complex.real_smul]
  have hdrift : (((inner ℝ u (((n : ℝ)⁻¹) • T.drift)) : ℝ) : ℂ) =
      (((n : ℝ)⁻¹ : ℝ) : ℂ) * ((⟪u, T.drift⟫ : ℝ) : ℂ) := by
    rw [inner_smul_right]
    push_cast
    ring
  have hcovR := nodeReal_cov_scale T n u
  have hcov : (((∑ i, ∑ j, u i * ((((n : ℝ)⁻¹) • T.cov) i j) * u j) : ℝ) : ℂ) =
      (((n : ℝ)⁻¹ : ℝ) : ℂ) * (((∑ i, ∑ j, u i * T.cov i j * u j) : ℝ) : ℂ) := by
    rw [hcovR]
    push_cast
    ring
  rw [hdrift, hcov]
  ring

/-- A power of the exponential of a scaled complex number. -/
private lemma nodeCexp_scale_pow (n : ℕ) (hn : n ≠ 0) (z : ℂ) :
    cexp ((((n : ℝ)⁻¹ : ℝ) : ℂ) * z) ^ n = cexp z := by
  rw [← Complex.exp_nat_mul]
  congr 1
  have hcast : (((n : ℝ)⁻¹ : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
    rw [Complex.ofReal_inv]
    norm_num
  rw [hcast]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- The characteristic triple of a compound Poisson law with finite characteristic measure. -/
noncomputable def nodeCompoundPoissonTriple (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] (hν0 : ν {0} = 0) : LevyTriple d where
  cov := 0
  drift := ∫ x in {x | ‖x‖ ≤ 1}, x ∂ν
  levy := ν
  posSemidef := Matrix.PosSemidef.zero
  isLevyMeasure := by
    constructor
    · exact hν0
    · have hle : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂ν := by
        apply lintegral_mono
        intro x
        exact min_le_right _ _
      rw [lintegral_const, one_mul] at hle
      exact hle.trans_lt (measure_lt_top ν Set.univ)

/-- The Lévy–Khinchin characteristic function of a compound Poisson law. -/
private lemma nodeCharFun_compoundPoisson_eq_exponent
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] (hν0 : ν {0} = 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun ν.compoundPoisson u = cexp (levyExponent (nodeCompoundPoissonTriple ν hν0) u) := by
  rw [charFun_compoundPoisson]
  congr 1
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  have hA : MeasurableSet A := (isClosed_le continuous_norm continuous_const).measurableSet
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) => cexp (⟪u, x⟫ * I) - 1) ν := by
    refine Integrable.of_bound (by fun_prop) 2 ?_
    refine ae_of_all _ fun x => ?_
    have hnorm : ‖cexp (⟪u, x⟫ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    calc ‖cexp (⟪u, x⟫ * I) - 1‖ ≤ ‖cexp (⟪u, x⟫ * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hnorm, norm_one]; norm_num
  have hgA : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ((⟪u, x⟫ : ℝ) : ℂ) * I)
      (ν.restrict A) := by
    refine Integrable.of_bound (by fun_prop) ‖u‖ ?_
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
    have hinner_le : |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
    exact hinner_le.trans (mul_le_of_le_one_right (norm_nonneg u) hx)
  have hgint : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      A.indicator (fun y => ((⟪u, y⟫ : ℝ) : ℂ) * I) x) ν := by
    rw [integrable_indicator_iff hA]
    exact hgA
  have hker : ∫ x, (cexp (⟪u, x⟫ * I) - 1 -
        A.indicator (fun y => ((⟪u, y⟫ : ℝ) : ℂ) * I) x) ∂ν =
      (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν) -
        ∫ x in A, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂ν := by
    rw [integral_sub h1 hgint, integral_indicator hA]
  have hint_id : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (ν.restrict A) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [ae_restrict_mem hA] with x hx
    simpa [A] using hx
  have hdrift_int : ((⟪u, ∫ x in A, x ∂ν⟫ : ℝ) : ℂ) * I =
      ∫ x in A, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂ν := by
    rw [real_inner_comm]
    have h := complex_inner_integral_eq_integral hint_id u
    simpa [real_inner_comm] using h
  rw [show levyExponent (nodeCompoundPoissonTriple ν hν0) u =
      ((⟪u, ∫ x in A, x ∂ν⟫ : ℝ) : ℂ) * I +
        ∫ x, (cexp (⟪u, x⟫ * I) - 1 -
          A.indicator (fun y => ((⟪u, y⟫ : ℝ) : ℂ) * I) x) ∂ν by
    unfold levyExponent
    simp [nodeCompoundPoissonTriple, A]]
  rw [hker, hdrift_int]
  ring

/-- Convolution roots of a law with characteristics: scaling the triple and taking its law. -/
private lemma node_suff_triple (T : LevyTriple d) (n : ℕ) (hn : n ≠ 0)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hT : HasCharacteristics μ T) :
    ∃ ρ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ρ ∧ ρ.convPower n = μ := by
  let T' := nodeScaleLevyTriple T n
  obtain ⟨ρ, hρprob, hρchar⟩ := exists_hasCharacteristics T'
  have : IsProbabilityMeasure ρ := hρprob
  have : IsFiniteMeasure (ρ.convPower n) := isFiniteMeasure_convPower ρ n
  refine ⟨ρ, hρprob, ?_⟩
  apply Measure.ext_of_charFun
  funext u
  have hrhs : charFun ρ u = cexp (levyExponent T' u) := charFun_eq_cexp_levyExponent hρchar u
  have hμu : charFun μ u = cexp (levyExponent T u) := charFun_eq_cexp_levyExponent hT u
  have hpow : (charFun ρ u) ^ n = charFun μ u := by
    rw [hrhs, hμu, levyExponent_nodeScaleLevyTriple]
    exact nodeCexp_scale_pow n hn (levyExponent T u)
  rw [charFun_convPower ρ n u, hpow]

/-- [kallenberg2021], Theorem 7.5(i), with the convergence-of-exponents supplier as a
hypothesis. -/
theorem isInfinitelyDivisible_iff_exists_hasCharacteristics_of
    (hlevy : ∀ {d : ℕ} {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
      {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d},
      (∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u =
        cexp (levyExponent (T n) u)) →
      Tendsto μ atTop (𝓝 μ₀) →
      ∃ T₀ : LevyTriple d, ∀ u,
        charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u =
          cexp (levyExponent T₀ u))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    μ.IsInfinitelyDivisible ↔ ∃ T : LevyTriple d, HasCharacteristics μ T := by
  constructor
  · intro hdiv
    obtain ⟨ν, ρ, hfin0, hρ, hconv⟩ :=
      (isInfinitelyDivisible_iff_exists_tendsto_compoundPoisson ⟨μ, inferInstance⟩).mp hdiv
    have hTfin : ∀ n, IsFiniteMeasure (ν n) := fun n => (hfin0 n).1
    let T : ℕ → LevyTriple d := fun n =>
      @nodeCompoundPoissonTriple d (ν n) (hTfin n) (hfin0 n).2
    have hchar : ∀ n u, charFun (ρ n : Measure (EuclideanSpace ℝ (Fin d))) u =
        cexp (levyExponent (T n) u) := by
      intro n u
      rw [hρ n]
      have hT_eq : T n = @nodeCompoundPoissonTriple d (ν n) (hTfin n) (hfin0 n).2 := rfl
      rw [hT_eq]
      have : IsFiniteMeasure (ν n) := hTfin n
      exact nodeCharFun_compoundPoisson_eq_exponent (ν n) (hfin0 n).2 u
    obtain ⟨T₀, hT₀⟩ := hlevy (μ := ρ) (μ₀ := ⟨μ, inferInstance⟩) (T := T) hchar hconv
    exact ⟨T₀, hasCharacteristics_of_charFun_eq hT₀⟩
  · rintro ⟨T, hT⟩
    intro n hn
    exact node_suff_triple T n hn μ hT

/-- [kallenberg2021], Theorem 7.7(i), with the convergence-of-exponents supplier as a
hypothesis. -/
theorem isInfinitelyDivisible_of_tendsto_of
    (hlevy : ∀ {d : ℕ} {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
      {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d},
      (∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u =
        cexp (levyExponent (T n) u)) →
      Tendsto μ atTop (𝓝 μ₀) →
      ∃ T₀ : LevyTriple d, ∀ u,
        charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u =
          cexp (levyExponent T₀ u))
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin d))).IsInfinitelyDivisible)
    (h : Tendsto μ atTop (𝓝 μ₀)) :
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).IsInfinitelyDivisible := by
  have hex : ∀ n, ∃ T : LevyTriple d, HasCharacteristics (μ n : Measure (EuclideanSpace ℝ (Fin d))) T := by
    intro n
    exact (isInfinitelyDivisible_iff_exists_hasCharacteristics_of hlevy
      (μ n : Measure (EuclideanSpace ℝ (Fin d)))).mp (hμ n)
  let T : ℕ → LevyTriple d := fun n => Classical.choose (hex n)
  have hT : ∀ n, HasCharacteristics (μ n : Measure (EuclideanSpace ℝ (Fin d))) (T n) :=
    fun n => Classical.choose_spec (hex n)
  have hchar : ∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u =
      cexp (levyExponent (T n) u) :=
    fun n u => charFun_eq_cexp_levyExponent (hT n) u
  obtain ⟨T₀, hT₀⟩ := hlevy (μ := μ) (μ₀ := μ₀) (T := T) hchar h
  exact (isInfinitelyDivisible_iff_exists_hasCharacteristics_of hlevy
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))).mpr
    ⟨T₀, hasCharacteristics_of_charFun_eq hT₀⟩

/-- Scaling a characteristic pair on the orthant by the inverse of a positive integer. -/
noncomputable def nodeScaleOrthantPair (T : OrthantPair d) (n : ℕ) : OrthantPair d where
  drift := ((n : ℝ)⁻¹) • T.drift
  levy := ENNReal.ofReal ((n : ℝ)⁻¹) • T.levy
  drift_mem := by
    intro i
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (T.drift_mem i)
  levy_compl := by
    rw [Measure.smul_apply, smul_eq_mul, T.levy_compl, mul_zero]
  levy_zero := by
    rw [Measure.smul_apply, smul_eq_mul, T.levy_zero, mul_zero]
  lintegral_lt_top := by
    rw [lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top T.lintegral_lt_top

/-- Scaling a characteristic pair scales its Laplace exponent. -/
lemma orthantExponent_nodeScaleOrthantPair (T : OrthantPair d) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    orthantExponent (nodeScaleOrthantPair T n) u =
      (n : ℝ)⁻¹ * orthantExponent T u := by
  have hc : (ENNReal.ofReal ((n : ℝ)⁻¹)).toReal = (n : ℝ)⁻¹ :=
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n))
  unfold orthantExponent
  simp only [nodeScaleOrthantPair]
  rw [integral_smul_measure, hc]
  rw [smul_eq_mul, inner_smul_right]
  ring

/-- The closed nonnegative orthant is measurable. -/
private lemma nodeMeasurableSet_nonnegOrthant : MeasurableSet (nonnegOrthant d) :=
  Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant.measurableSet

/-- The origin belongs to the nonnegative orthant. -/
private lemma nodeZero_mem_nonnegOrthant : (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegOrthant d := by
  intro i; simp

/-- The nonnegative orthant is closed under addition. -/
private lemma nodeNonnegOrthant_add {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ nonnegOrthant d) (hy : y ∈ nonnegOrthant d) : x + y ∈ nonnegOrthant d := by
  intro i
  simp only [PiLp.add_apply]
  exact add_nonneg (hx i) (hy i)

/-- Convolution powers of a finite measure supported on the nonnegative orthant remain supported
there. -/
private theorem nodeConvPower_ae_mem_nonnegOrthant {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d) (n : ℕ) :
    ∀ᵐ x ∂(ν.convPower n), x ∈ nonnegOrthant d := by
  induction n with
  | zero =>
      rw [Measure.convPower]
      simp [nodeZero_mem_nonnegOrthant]
  | succ n ih =>
      have := isFiniteMeasure_convPower ν n
      rw [Measure.convPower, Measure.conv]
      rw [ae_map_iff (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2)
        (μ := (ν.convPower n).prod ν)
        (by fun_prop) (by simpa using nodeMeasurableSet_nonnegOrthant)]
      rw [Measure.ae_prod_iff_ae_ae (nodeMeasurableSet_nonnegOrthant.preimage (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2))]
      filter_upwards [ih] with x hx
      filter_upwards [hν] with y hy
      exact nodeNonnegOrthant_add hx hy

/-- Convolution powers of a measure supported on the nonnegative orthant are supported there. -/
private theorem nodeConvPower_compl_nonnegOrthant {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] (hν : ν (nonnegOrthant d)ᶜ = 0) (n : ℕ) :
    (ν.convPower n) (nonnegOrthant d)ᶜ = 0 := by
  have hae : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d := by rwa [ae_iff]
  have h := nodeConvPower_ae_mem_nonnegOrthant hae n
  rwa [ae_iff] at h

/-- The Laplace integral of a convolution of finite measures factors. -/
private theorem nodeIntegral_exp_conv_nonneg
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, Real.exp (-inner ℝ u x) ∂(μ₁.conv μ₂) =
      (∫ x, Real.exp (-inner ℝ u x) ∂μ₁) * (∫ x, Real.exp (-inner ℝ u x) ∂μ₂) := by
  rw [Measure.conv, integral_map
    (by fun_prop : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2) (μ₁.prod μ₂))
    (by fun_prop : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x))
      (Measure.map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2) (μ₁.prod μ₂)))]
  have hfactor : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Real.exp (-inner ℝ u (p.1 + p.2)) =
        Real.exp (-inner ℝ u p.1) * Real.exp (-inner ℝ u p.2) := by
    intro p
    rw [inner_add_right, neg_add, Real.exp_add]
  simp_rw [hfactor]
  exact integral_prod_mul (μ := μ₁) (ν := μ₂)
    (f := fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x))
    (g := fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u y))

/-- The Laplace integral of a convolution power of a finite measure. -/
private theorem nodeIntegral_exp_convPower_nonneg
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {u : EuclideanSpace ℝ (Fin d)} (n : ℕ) :
    ∫ x, Real.exp (-inner ℝ u x) ∂(ν.convPower n) =
      (∫ x, Real.exp (-inner ℝ u x) ∂ν) ^ n := by
  induction n with
  | zero =>
      rw [Measure.convPower, integral_dirac, pow_zero]
      simp
  | succ n ih =>
      have := isFiniteMeasure_convPower ν n
      rw [Measure.convPower, nodeIntegral_exp_conv_nonneg (μ₁ := ν.convPower n) (μ₂ := ν) u, ih,
        pow_succ]

/-- The compound Poisson law of a finite measure supported on the nonnegative orthant is
supported there. -/
private theorem nodeCompoundPoisson_ae_mem_nonnegOrthant {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d) :
    ∀ᵐ x ∂ν.compoundPoisson, x ∈ nonnegOrthant d := by
  have hA : MeasurableSet (nonnegOrthant d) := nodeMeasurableSet_nonnegOrthant
  have hterm (n : ℕ) : (ν.convPower n) (nonnegOrthant d)ᶜ = 0 := by
    have h := nodeConvPower_ae_mem_nonnegOrthant hν n
    rwa [ae_iff] at h
  have hcompl : (ν.compoundPoisson) (nonnegOrthant d)ᶜ = 0 := by
    rw [Measure.compoundPoisson, Measure.smul_apply, smul_eq_mul,
      Measure.sum_apply _ hA.compl]
    simp_rw [Measure.smul_apply, smul_eq_mul, hterm, mul_zero]
    simp
  rwa [ae_iff]

/-- A compound Poisson law of a finite measure supported on the nonnegative orthant is supported
there. -/
private theorem nodeCompoundPoisson_compl_nonnegOrthant
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (hν : ν (nonnegOrthant d)ᶜ = 0) : ν.compoundPoisson (nonnegOrthant d)ᶜ = 0 := by
  have hae : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d := by rwa [ae_iff]
  have h := nodeCompoundPoisson_ae_mem_nonnegOrthant hae
  rwa [ae_iff] at h

/-- The characteristic pair with zero drift and a given finite Lévy measure on the orthant. -/
noncomputable def nodeOrthantPairOfLevy (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] (hν0 : ν {0} = 0)
    (hνsupp : ν (nonnegOrthant d)ᶜ = 0) : OrthantPair d where
  drift := 0
  levy := ν
  drift_mem := by intro i; simp
  levy_compl := hνsupp
  levy_zero := hν0
  lintegral_lt_top := by
    have hle : ∫⁻ x, min ‖x‖ₑ 1 ∂ν ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂ν := by
      apply lintegral_mono
      intro x
      exact min_le_right _ _
    rw [lintegral_const, one_mul] at hle
    exact hle.trans_lt (measure_lt_top ν Set.univ)

/-- The Laplace exponent of the pair with zero drift and a given Lévy measure. -/
private lemma nodeOrthantExponent_ofLevy (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] (hν0 : ν {0} = 0) (hνsupp : ν (nonnegOrthant d)ᶜ = 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    orthantExponent (nodeOrthantPairOfLevy ν hν0 hνsupp) u =
      ∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂ν := by
  simp [orthantExponent, nodeOrthantPairOfLevy]

/-- A probability law supported on the nonnegative orthant has positive Laplace transform on the
orthant. -/
private lemma nodeLaplaceTransform_pos {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ : μ (nonnegOrthant d)ᶜ = 0)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    0 < laplaceTransform μ u := by
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [node_ae_mem_nonnegOrthant hμ] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (Kallenberg.Internal.LimitTheorems.inner_nonneg_of_nonneg hu hx))
  exact integral_exp_pos (f := fun x : EuclideanSpace ℝ (Fin d) => -inner ℝ u x) hf_int

/-- Convolution roots of a law supported on the orthant are supported there. -/
private lemma nodeConvPower_measure_neg_coord_ge
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ]
    (n : ℕ) (hn : 1 ≤ n) (i : Fin d) :
    (ρ {x | x i < 0}) ^ n ≤ (ρ.convPower n) {x | x i < 0} := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | x i < 0}
  have hA : MeasurableSet A := by
    change MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x i < 0}
    exact (isOpen_lt (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) i)
      continuous_const).measurableSet
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction k with
  | zero =>
      change ρ A ^ 1 ≤ (ρ.convPower 1) A
      rw [pow_one]
      simp [Measure.convPower]
  | succ k ih =>
      have ih' : ρ A ^ (k + 1) ≤ (ρ.convPower (k + 1)) A := ih
      have : IsFiniteMeasure (ρ.convPower (k + 1)) := isFiniteMeasure_convPower ρ (k + 1)
      change ρ A ^ (k + 2) ≤ (ρ.convPower (k + 1)).conv ρ A
      rw [Measure.conv, Measure.map_apply (by fun_prop) hA]
      have hBsub : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ A ∧ p.2 ∈ A} ⊆
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2) ⁻¹' A := by
        intro p hp
        change (p.1 + p.2) i < 0
        simp only [PiLp.add_apply]
        exact add_neg hp.1 hp.2
      calc
        ρ A ^ (k + 2) = ρ A ^ (k + 1) * ρ A := by rw [pow_succ]
        _ ≤ (ρ.convPower (k + 1)) A * ρ A := by gcongr
        _ = ((ρ.convPower (k + 1)).prod ρ) {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ A ∧ p.2 ∈ A} := by
            rw [show {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ A ∧ p.2 ∈ A} = A ×ˢ A from rfl, Measure.prod_prod]
        _ ≤ ((ρ.convPower (k + 1)).prod ρ)
              ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2) ⁻¹' A) :=
            measure_mono hBsub

/-- Convolution roots of a law supported on the nonnegative orthant are supported there. -/
private lemma nodeRoot_compl_nonnegOrthant
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hμ : μ (nonnegOrthant d)ᶜ = 0) (n : ℕ) (hn : n ≠ 0)
    (hpow : ρ.convPower n = μ) :
    ρ (nonnegOrthant d)ᶜ = 0 := by
  have hAunion : (nonnegOrthant d)ᶜ = ⋃ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i < 0} := by
    ext x
    simp [nonnegOrthant, not_forall]
  have hcoord : ∀ i : Fin d, ρ {x : EuclideanSpace ℝ (Fin d) | x i < 0} = 0 := by
    intro i
    let A : Set (EuclideanSpace ℝ (Fin d)) := {x | x i < 0}
    have hAsub : A ⊆ (nonnegOrthant d)ᶜ := by
      intro x hx
      change ¬ ∀ j, 0 ≤ x j
      exact fun hall => (not_le.mpr hx) (hall i)
    have hμA : μ A = 0 := measure_mono_null hAsub hμ
    have hge := nodeConvPower_measure_neg_coord_ge ρ n (Nat.pos_of_ne_zero hn) i
    have hpow0 : ρ A ^ n = 0 := by
      rw [hpow, hμA] at hge
      exact le_antisymm hge zero_le
    by_contra hne
    have hpos : 0 < ρ A := pos_iff_ne_zero.mpr hne
    have hpospow : 0 < ρ A ^ n := ENNReal.pow_pos hpos n
    rw [hpow0] at hpospow
    exact lt_irrefl 0 hpospow
  rw [hAunion]
  apply le_antisymm ?_ zero_le
  calc
    ρ (⋃ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i < 0})
        ≤ ∑ i : Fin d, ρ {x : EuclideanSpace ℝ (Fin d) | x i < 0} :=
          measure_iUnion_fintype_le ρ _
    _ = 0 := by simp [hcoord]

/-- The elementary asymptotic `n (e^(c/n) - 1) → c`. -/
private lemma nodeTendsto_nat_add_one_mul_exp_div_sub_one (c : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (Real.exp (c / ((n : ℝ) + 1)) - 1))
      atTop (𝓝 c) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      |((n : ℝ) + 1) * (Real.exp (c / ((n : ℝ) + 1)) - 1) - c| ≤
        c ^ 2 / ((n : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil |c|)] with n hn
    have hm_pos : 0 < (n : ℝ) + 1 := by positivity
    have hc_le : |c| ≤ (n : ℝ) + 1 := by
      have h1 : |c| ≤ (Nat.ceil |c| : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil |c| : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hx_abs : |c / ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hm_pos]
      exact (div_le_one hm_pos).mpr hc_le
    have hb := Real.abs_exp_sub_one_sub_id_le hx_abs
    have heq : ((n : ℝ) + 1) * (Real.exp (c / ((n : ℝ) + 1)) - 1) - c =
        ((n : ℝ) + 1) * (Real.exp (c / ((n : ℝ) + 1)) - 1 - c / ((n : ℝ) + 1)) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hm_pos]
    calc
      ((n : ℝ) + 1) * |Real.exp (c / ((n : ℝ) + 1)) - 1 - c / ((n : ℝ) + 1)|
          ≤ ((n : ℝ) + 1) * (c / ((n : ℝ) + 1)) ^ 2 := by gcongr
      _ = c ^ 2 / ((n : ℝ) + 1) := by field_simp
  have hlim : Tendsto (fun n : ℕ => |((n : ℝ) + 1) *
      (Real.exp (c / ((n : ℝ) + 1)) - 1) - c|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) hbound ?_
    have h := (tendsto_const_div_atTop_nhds_zero_nat (c ^ 2)).comp (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hlim

/-- If positive reals satisfy `a_n^(n+1) = L`, then `(n+1)(a_n - 1) → log L`. -/
private lemma nodeTendsto_root_sub_one {L : ℝ}
    (a : ℕ → ℝ) (ha0 : ∀ n, 0 < a n) (hpow : ∀ n, a n ^ (n + 1) = L) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (a n - 1)) atTop (𝓝 (Real.log L)) := by
  have hlog : ∀ n, a n = Real.exp (Real.log L / ((n : ℝ) + 1)) := by
    intro n
    have hpowlog : Real.log (a n ^ (n + 1)) = Real.log L := by rw [hpow n]
    rw [Real.log_pow] at hpowlog
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hpowlog
    have hm : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hlogeq : Real.log (a n) = Real.log L / ((n : ℝ) + 1) :=
      eq_div_of_mul_eq hm (by simpa [mul_comm] using hpowlog)
    rw [← hlogeq, Real.exp_log (ha0 n)]
  have hfun : (fun n : ℕ => ((n : ℝ) + 1) * (a n - 1)) =
      fun n : ℕ => ((n : ℝ) + 1) * (Real.exp (Real.log L / ((n : ℝ) + 1)) - 1) := by
    funext n
    rw [hlog n]
  rw [hfun]
  exact nodeTendsto_nat_add_one_mul_exp_div_sub_one (Real.log L)

/-- Convolution roots of a law with orthant characteristics: scaling the pair and taking its
law. -/
private lemma node_orthant_suff (T : OrthantPair d) (n : ℕ) (hn : n ≠ 0)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : μ (nonnegOrthant d)ᶜ = 0) (hT : HasOrthantCharacteristics μ T) :
    ∃ ρ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ρ ∧ ρ.convPower n = μ := by
  let T' := nodeScaleOrthantPair T n
  obtain ⟨ρ, hρprob, hρsupp, hρchar⟩ := exists_hasOrthantCharacteristics T'
  have : IsProbabilityMeasure ρ := hρprob
  have : IsFiniteMeasure (ρ.convPower n) := isFiniteMeasure_convPower ρ n
  refine ⟨ρ, hρprob, ?_⟩
  have hconvsupp : (ρ.convPower n) (nonnegOrthant d)ᶜ = 0 :=
    nodeConvPower_compl_nonnegOrthant hρsupp n
  symm
  refine eq_of_laplaceTransform_eq_on_nonnegOrthant hμ hconvsupp ?_
  intro u hu
  rw [nodeIntegral_exp_convPower_nonneg (ν := ρ) (u := u) n]
  rw [show (∫ x, Real.exp (-inner ℝ u x) ∂μ) = laplaceTransform μ u from rfl,
    laplaceTransform_eq_exp_neg_orthantExponent hT hu]
  rw [show (∫ x, Real.exp (-inner ℝ u x) ∂ρ) = laplaceTransform ρ u from rfl,
    laplaceTransform_eq_exp_neg_orthantExponent hρchar hu]
  rw [← Real.exp_nat_mul]
  congr 1
  rw [orthantExponent_nodeScaleOrthantPair]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- [kallenberg2021], Theorem 7.5(ii), with the convergence-of-exponents supplier as a
hypothesis. -/
theorem isInfinitelyDivisible_iff_exists_hasOrthantCharacteristics_of
    (horth : ∀ {d : ℕ} {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
      {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → OrthantPair d},
      (∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ = 0) →
      (∀ n, ∀ u ∈ nonnegOrthant d,
        laplaceTransform (μ n : Measure (EuclideanSpace ℝ (Fin d))) u =
          Real.exp (-orthantExponent (T n) u)) →
      Tendsto μ atTop (𝓝 μ₀) →
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ = 0 ∧
        ∃ T₀ : OrthantPair d, ∀ u ∈ nonnegOrthant d,
          laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u =
            Real.exp (-orthantExponent T₀ u))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : μ (nonnegOrthant d)ᶜ = 0) :
    μ.IsInfinitelyDivisible ↔ ∃ T : OrthantPair d, HasOrthantCharacteristics μ T := by
  constructor
  · intro hdiv
    let E := EuclideanSpace ℝ (Fin d)
    have hroot : ∀ n : ℕ, ∃ γ : ProbabilityMeasure E,
        (γ : Measure E).convPower (n + 1) = μ := by
      intro n
      obtain ⟨γ, hγprob, hγpow⟩ := hdiv (n + 1) (Nat.succ_ne_zero n)
      exact ⟨⟨γ, hγprob⟩, hγpow⟩
    let γ : ℕ → ProbabilityMeasure E := fun n => Classical.choose (hroot n)
    have hγpow (n : ℕ) : (γ n : Measure E).convPower (n + 1) = μ :=
      Classical.choose_spec (hroot n)
    have hγsupp (n : ℕ) : (γ n : Measure E) (nonnegOrthant d)ᶜ = 0 :=
      nodeRoot_compl_nonnegOrthant hμ (n + 1) (Nat.succ_ne_zero n) (hγpow n)
    let ν : ℕ → Measure E := fun n =>
      (((n + 1 : ℕ) : ℝ≥0∞) • (γ n : Measure E)).restrict {0}ᶜ
    have hνfin (n : ℕ) : IsFiniteMeasure (ν n) := by
      change IsFiniteMeasure ((((n + 1 : ℕ) : ℝ≥0∞) • (γ n : Measure E)).restrict {0}ᶜ)
      have hsmul : IsFiniteMeasure ((((n + 1 : ℕ) : ℝ≥0∞) • (γ n : Measure E))) := by
        constructor
        rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
        exact ENNReal.natCast_lt_top (n + 1)
      infer_instance
    have hν0 (n : ℕ) : ν n {0} = 0 := by
      change ((((n + 1 : ℕ) : ℝ≥0∞) • (γ n : Measure E)).restrict {0}ᶜ) {0} = 0
      rw [Measure.restrict_apply (measurableSet_singleton (0 : E))]
      have hdisj : ({0} : Set E) ∩ {0}ᶜ = ∅ := Set.inter_compl_self {0}
      rw [hdisj, measure_empty]
    have hνsupp (n : ℕ) : ν n (nonnegOrthant d)ᶜ = 0 := by
      have hsubset : (nonnegOrthant d)ᶜ ⊆ ({0} : Set E)ᶜ := by
        intro x hx hx0
        apply hx
        rw [hx0]
        exact nodeZero_mem_nonnegOrthant
      change ((((n + 1 : ℕ) : ℝ≥0∞) • (γ n : Measure E)).restrict {0}ᶜ) (nonnegOrthant d)ᶜ = 0
      rw [Measure.restrict_apply nodeMeasurableSet_nonnegOrthant.compl,
        Set.inter_eq_left.mpr hsubset]
      rw [Measure.smul_apply, smul_eq_mul, hγsupp n, mul_zero]
    let T : ℕ → OrthantPair d := fun n =>
      @nodeOrthantPairOfLevy d (ν n) (hνfin n) (hν0 n) (hνsupp n)
    have hκprob (n : ℕ) : IsProbabilityMeasure ((ν n).compoundPoisson) := by
      have : IsFiniteMeasure (ν n) := hνfin n
      exact isProbabilityMeasure_compoundPoisson (ν n)
    let κ : ℕ → ProbabilityMeasure E := fun n => ⟨(ν n).compoundPoisson, hκprob n⟩
    have hκsupp (n : ℕ) : (κ n : Measure E) (nonnegOrthant d)ᶜ = 0 := by
      change (ν n).compoundPoisson (nonnegOrthant d)ᶜ = 0
      have : IsFiniteMeasure (ν n) := hνfin n
      exact nodeCompoundPoisson_compl_nonnegOrthant (hνsupp n)
    have hintegral_n (n : ℕ) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
        (∫ x, (Real.exp (-inner ℝ u x) - 1) ∂ν n) =
          ((n : ℝ) + 1) * (laplaceTransform (γ n : Measure E) u - 1) := by
      let f : E → ℝ := fun x => Real.exp (-inner ℝ u x) - 1
      let μn : Measure E := (((n + 1 : ℕ) : ℝ≥0∞) • (γ n : Measure E))
      have hrestrict : ∫ x, f x ∂(μn.restrict {0}ᶜ) = ∫ x, f x ∂μn := by
        rw [← integral_indicator (measurableSet_singleton (0 : E)).compl]
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x = 0
        · subst hx
          simp [f]
        · simp [hx]
      have hγexp_int : Integrable (fun x : E => Real.exp (-inner ℝ u x)) (γ n : Measure E) := by
        refine Integrable.of_bound (by fun_prop) 1 ?_
        filter_upwards [node_ae_mem_nonnegOrthant (hγsupp n)] with x hx
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (Kallenberg.Internal.LimitTheorems.inner_nonneg_of_nonneg hu hx))
      have hsub : ∫ x, f x ∂(γ n : Measure E) =
          laplaceTransform (γ n : Measure E) u - 1 := by
        change (∫ x, Real.exp (-inner ℝ u x) - 1 ∂(γ n : Measure E)) = _
        rw [integral_sub hγexp_int (integrable_const (1 : ℝ)), integral_const,
          smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one]
        rfl
      calc
        ∫ x, (Real.exp (-inner ℝ u x) - 1) ∂ν n
            = ∫ x, f x ∂μn := hrestrict
        _ = ((n + 1 : ℕ) : ℝ) * ∫ x, f x ∂(γ n : Measure E) := by
            rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
        _ = ((n : ℝ) + 1) * (laplaceTransform (γ n : Measure E) u - 1) := by
            rw [hsub]
            push_cast
            ring
    have hTlap : ∀ n, ∀ u ∈ nonnegOrthant d,
        laplaceTransform (κ n : Measure E) u = Real.exp (-orthantExponent (T n) u) := by
      intro n u hu
      change laplaceTransform (ν n).compoundPoisson u =
        Real.exp (-orthantExponent (T n) u)
      have : IsFiniteMeasure (ν n) := hνfin n
      rw [laplaceTransform_compoundPoisson_orthant (node_ae_mem_nonnegOrthant (hνsupp n)) hu]
      congr 1
      have hneg : (∫ x, (Real.exp (-inner ℝ u x) - 1) ∂ν n) =
          -(∫ x, (1 - Real.exp (-inner ℝ u x)) ∂ν n) := by
        rw [← integral_neg]
        congr 1
        funext x
        ring
      rw [hneg]
      have hT_eq : T n = @nodeOrthantPairOfLevy d (ν n) (hνfin n) (hν0 n) (hνsupp n) := rfl
      rw [hT_eq, nodeOrthantExponent_ofLevy]
    have hlap_lim : ∀ u ∈ nonnegOrthant d,
        Tendsto (fun n : ℕ => laplaceTransform (κ n : Measure E) u) atTop
          (𝓝 (laplaceTransform μ u)) := by
      intro u hu
      have hLpos : 0 < laplaceTransform μ u := nodeLaplaceTransform_pos hμ hu
      have hL_n_pos : ∀ n, 0 < laplaceTransform (γ n : Measure E) u :=
        fun n => nodeLaplaceTransform_pos (hγsupp n) hu
      have hLpow : ∀ n, (laplaceTransform (γ n : Measure E) u) ^ (n + 1) =
          laplaceTransform μ u := by
        intro n
        rw [← hγpow n]
        change (∫ x, Real.exp (-inner ℝ u x) ∂(γ n : Measure E)) ^ (n + 1) =
          ∫ x, Real.exp (-inner ℝ u x) ∂((γ n : Measure E).convPower (n + 1))
        rw [nodeIntegral_exp_convPower_nonneg (ν := (γ n : Measure E)) (u := u) (n + 1)]
      have hrootlim : Tendsto
          (fun n : ℕ => ((n : ℝ) + 1) * (laplaceTransform (γ n : Measure E) u - 1))
          atTop (𝓝 (Real.log (laplaceTransform μ u))) :=
        nodeTendsto_root_sub_one (fun n => laplaceTransform (γ n : Measure E) u) hL_n_pos hLpow
      have hfun : ∀ n : ℕ, laplaceTransform (κ n : Measure E) u =
          Real.exp (((n : ℝ) + 1) * (laplaceTransform (γ n : Measure E) u - 1)) := by
        intro n
        change laplaceTransform (ν n).compoundPoisson u = _
        have : IsFiniteMeasure (ν n) := hνfin n
        rw [laplaceTransform_compoundPoisson_orthant (node_ae_mem_nonnegOrthant (hνsupp n)) hu,
          hintegral_n n hu]
      simp_rw [hfun]
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp hrootlim
      rwa [Real.exp_log hLpos] at hexp
    have hκconv : Tendsto κ atTop (𝓝 ⟨μ, inferInstance⟩) := by
      refine (Kallenberg.weak_convergence_iff_laplace κ ⟨μ, inferInstance⟩
        (fun n => node_ae_mem_nonnegOrthant (hκsupp n))
        (node_ae_mem_nonnegOrthant hμ)).mpr ?_
      intro u hu
      exact hlap_lim u hu
    have hres := horth (μ := κ) (μ₀ := ⟨μ, inferInstance⟩) (T := T) hκsupp hTlap hκconv
    obtain ⟨_, T₀, hT₀lap⟩ := hres
    obtain ⟨ν₀, hν₀prob, hν₀supp, hν₀char⟩ := exists_hasOrthantCharacteristics T₀
    have : IsProbabilityMeasure ν₀ := hν₀prob
    have heq : μ = ν₀ := by
      refine eq_of_laplaceTransform_eq_on_nonnegOrthant hμ hν₀supp ?_
      intro u hu
      change laplaceTransform μ u = laplaceTransform ν₀ u
      have hμlap : laplaceTransform μ u = Real.exp (-orthantExponent T₀ u) := hT₀lap u hu
      rw [hμlap, ← laplaceTransform_eq_exp_neg_orthantExponent hν₀char hu]
    exact ⟨T₀, by rw [heq]; exact hν₀char⟩
  · rintro ⟨T, hT⟩
    intro n hn
    exact node_orthant_suff T n hn μ hμ hT

/-- [kallenberg2021], Theorem 7.5(i). -/
theorem isInfinitelyDivisible_iff_exists_hasCharacteristics
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    μ.IsInfinitelyDivisible ↔ ∃ T : LevyTriple d, HasCharacteristics μ T :=
  isInfinitelyDivisible_iff_exists_hasCharacteristics_of
    (fun hT hμ ↦ exists_levyTriple_of_tendsto hT hμ) μ

/-- [kallenberg2021], Theorem 7.7(i). -/
theorem isInfinitelyDivisible_of_tendsto {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin d))).IsInfinitelyDivisible) (h : Tendsto μ atTop (𝓝 μ₀)) :
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))).IsInfinitelyDivisible :=
  isInfinitelyDivisible_of_tendsto_of (fun hT hμ ↦ exists_levyTriple_of_tendsto hT hμ) hμ h

/-- [kallenberg2021], Theorem 7.7(ii). -/
theorem tendsto_iff_characteristics {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d} {T₀ : LevyTriple d}
    (hμ : ∀ n, HasCharacteristics (μ n : Measure (EuclideanSpace ℝ (Fin d))) (T n))
    (hμ₀ : HasCharacteristics (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) T₀) {h : ℝ} (hh : 0 < h)
    (hsphere : T₀.levy {x | ‖x‖ = h} = 0) :
    Tendsto μ atTop (𝓝 μ₀) ↔
      Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 (T₀.truncCov h)) ∧
        Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
        TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy :=
  tendsto_iff_of_levyExponent (fun n u ↦ charFun_eq_cexp_levyExponent (hμ n) u)
    (fun u ↦ charFun_eq_cexp_levyExponent hμ₀ u) hh hsphere

/-- [kallenberg2021], Theorem 7.5(ii). -/
theorem isInfinitelyDivisible_iff_exists_hasOrthantCharacteristics
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμ : μ (nonnegOrthant d)ᶜ = 0) :
    μ.IsInfinitelyDivisible ↔ ∃ T : OrthantPair d, HasOrthantCharacteristics μ T :=
  isInfinitelyDivisible_iff_exists_hasOrthantCharacteristics_of
    (fun hsupp hT hμ ↦ exists_orthantPair_of_tendsto hsupp hT hμ) μ hμ

/-- [kallenberg2021], Theorem 7.7(iii), for the Euclidean norm. -/
theorem tendsto_iff_orthantCharacteristics {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → OrthantPair d} {T₀ : OrthantPair d}
    (hμ : ∀ n, HasOrthantCharacteristics (μ n : Measure (EuclideanSpace ℝ (Fin d))) (T n))
    (hμ₀ : HasOrthantCharacteristics (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) T₀) {h : ℝ} (hh : 0 < h)
    (hsphere : T₀.levy {x | ‖x‖ = h} = 0) :
    Tendsto μ atTop (𝓝 μ₀) ↔
      Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
        TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy :=
  tendsto_iff_of_orthantExponent
    (fun n ↦ measure_compl_nonnegOrthant_of_hasOrthantCharacteristics (hμ n))
    (measure_compl_nonnegOrthant_of_hasOrthantCharacteristics hμ₀)
    (fun n _ hu ↦ laplaceTransform_eq_exp_neg_orthantExponent (hμ n) hu)
    (fun _ hu ↦ laplaceTransform_eq_exp_neg_orthantExponent hμ₀ hu) hh hsphere

end Kallenberg.Internal.InfinitelyDivisible
