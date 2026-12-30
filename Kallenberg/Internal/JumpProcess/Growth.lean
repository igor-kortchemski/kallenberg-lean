/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Martingale.Convergence
public import Kallenberg.Internal.Martingale.Closure
public import Kallenberg.Internal.Markov.PathKernel
public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.Internal.JumpProcess.GeneratingFunctions

/-! # Auxiliary results ([kallenberg2021], 13.14 (ii) and (iii))

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.Bienayme`: `X n / μ ^ n` is a
nonnegative martingale, bounded in `L²` when `μ > 1` and the variance is finite, and `P(γ = 0)` is a
fixed point of the generating function, which has at most one fixed point in `[0, 1)` when `μ > 1`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-! ### Fixed points of a generating function -/

section FixedPoints

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- If the generating function has two fixed points in `[0, 1)`, then the variable is almost surely
at most `1`. -/
theorem ae_le_one_of_pgf_eq_self {Y : Ω → ℕ} (hY : Measurable Y) {q p : ℝ} (hq0 : 0 ≤ q) (hqp : q < p)
    (hp1 : p < 1) (hq : pgf Y P q = q) (hp : pgf Y P p = p) : ∀ᵐ ω ∂P, Y ω ≤ 1 := by
  have hq1 : 0 < 1 - q := by linarith
  -- `p` is the barycenter `a q + b`
  obtain ⟨a, b, ha, hb, hab, hpab⟩ : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a * q + b = p := by
    refine ⟨(1 - p) / (1 - q), (p - q) / (1 - q), div_pos (by linarith) hq1, div_pos (by linarith) hq1, ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      ring
  have hlt (k : ℕ) (hk : 2 ≤ k) : p ^ k < a * q ^ k + b := by
    have h := (strictConvexOn_pow hk).2 (Set.mem_Ici.2 hq0) (Set.mem_Ici.2 zero_le_one) (by linarith) ha hb hab
    simp only [smul_eq_mul, mul_one, one_pow, hpab] at h
    exact h
  have hle (k : ℕ) : p ^ k ≤ a * q ^ k + b := by
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · simp [hab]
      · simp [hpab]
    · exact (hlt k hk).le
  have hiq := integrable_pow_natCast (P := P) hY ⟨hq0, by linarith⟩
  have hip := integrable_pow_natCast (P := P) hY ⟨hq0.trans hqp.le, hp1.le⟩
  have hi1 : Integrable (fun ω ↦ a * q ^ Y ω + b) P := (hiq.const_mul a).add (integrable_const b)
  have h0 : ∫ ω, (a * q ^ Y ω + b - p ^ Y ω) ∂P = 0 := by
    rw [integral_sub hi1 hip, integral_add (hiq.const_mul a) (integrable_const b), integral_const_mul]
    change a * pgf Y P q + _ - pgf Y P p = 0
    rw [hq, hp, integral_const, probReal_univ, one_smul, hpab, sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ sub_nonneg.2 (hle (Y ω))) (hi1.sub hip)).1 h0] with ω hω
  by_contra h
  have h1 := hlt (Y ω) (by omega)
  have h2 : a * q ^ Y ω + b - p ^ Y ω = 0 := hω
  linarith

end FixedPoints

/-! ### 13.14 (ii): the martingale -/

section Growth

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℕ}
  [IsProbabilityMeasure ν] {X : ℕ → Ω → ℕ} {𝓕 : Filtration ℕ m}

/-- One step for the mean on an event of the past: `E[X_{n+1}; A] = E[X_n; A] · E X_1` for
`A ∈ 𝓕 n`. -/
theorem setLIntegral_generation_succ (hX : IsBienaymeProcess X ν 𝓕 P) (n : ℕ) {A : Set Ω}
    (hA : MeasurableSet[𝓕 n] A) :
    ∫⁻ ω in A, (X (n + 1) ω : ℝ≥0∞) ∂P = (∫⁻ ω in A, (X n ω : ℝ≥0∞) ∂P) * ∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P := by
  have hm := measurable_of_isBienaymeProcess hX
  have hc := ((Kallenberg.Internal.Markov.hasTransitionKernels_pow_iff (bienaymeKernel ν)).1
    hX.hasTransitionKernels).2 n
  have h := (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (𝓕.le n) (hX.hasTransitionKernels.adapted n)
    (hm (n + 1)) (bienaymeKernel ν)).1 (fun B hB ↦ hc B hB) A hA
  have hcast : Measurable fun y : ℕ ↦ (y : ℝ≥0∞) := measurable_of_countable _
  have h1 : ∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P = ∫⁻ y, (y : ℝ≥0∞) ∂ν := by
    rw [lintegral_generation_eq hX (fun y ↦ (y : ℝ≥0∞)) 1, pow_one, bienaymeKernel_one_eq]
  rw [← lintegral_map (μ := P.restrict A) hcast (hm (n + 1)), h,
    Measure.lintegral_bind (Kernel.aemeasurable _) hcast.aemeasurable, h1,
    ← lintegral_map (μ := P.restrict A) hcast (hm n), ← lintegral_mul_const _ hcast]
  exact lintegral_congr fun y ↦ lintegral_id_convPower ν y

/-- If `X_1` has a finite mean `μ`, then every `X_n` is integrable, with mean `μ ^ n`. -/
theorem integrable_generation (hX : IsBienaymeProcess X ν 𝓕 P) (hint : Integrable (fun ω ↦ (X 1 ω : ℝ)) P) {μ : ℝ}
    (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = μ) (n : ℕ) :
    Integrable (fun ω ↦ (X n ω : ℝ)) P ∧ ∫ ω, (X n ω : ℝ) ∂P = μ ^ n := by
  have hm := measurable_of_isBienaymeProcess hX
  have h1 : ∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P ≠ ∞ := by
    simpa only [ENNReal.ofReal_natCast] using hint.lintegral_lt_top.ne
  constructor
  · have h2 : ∫⁻ ω, (X n ω : ℝ≥0∞) ∂P ≠ ∞ := by
      rw [lintegral_eq_pow hX]
      exact ENNReal.pow_ne_top h1
    have hmn := hm n
    simpa using (integrable_toReal_iff (by fun_prop) (ae_of_all _ fun ω ↦ ENNReal.natCast_ne_top _)).2 h2
  · rw [(memLp_two_natCast_iff (hm n)).2.1, lintegral_eq_pow hX, ENNReal.toReal_pow,
      ← (memLp_two_natCast_iff (hm 1)).2.1, hμ]

omit [IsProbabilityMeasure ν] in
/-- If the offspring law is not the Dirac mass at `0`, then the mean is positive. -/
theorem mean_pos (hX : IsBienaymeProcess X ν 𝓕 P) (hν0 : ν {0} ≠ 1) (hint : Integrable (fun ω ↦ (X 1 ω : ℝ)) P)
    {μ : ℝ} (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = μ) : 0 < μ := by
  have hm := measurable_of_isBienaymeProcess hX
  have hnn : 0 ≤ fun ω ↦ (X 1 ω : ℝ) := fun ω ↦ Nat.cast_nonneg _
  refine lt_of_le_of_ne (hμ ▸ integral_nonneg hnn) fun h0 ↦ hν0 ?_
  rw [← map_one_eq_offspring hX, Measure.map_apply (hm 1) (measurableSet_singleton 0)]
  refine (mem_ae_iff_prob_eq_one (hm 1 (measurableSet_singleton 0))).1 ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hint).1 (hμ.trans h0.symm)] with ω hω
  have h1 : (X 1 ω : ℝ) = 0 := hω
  exact Nat.cast_eq_zero.1 h1

/-- The normalized generation sizes `X n / μ ^ n` form a martingale. -/
theorem martingale_div_pow (hX : IsBienaymeProcess X ν 𝓕 P) (hint : Integrable (fun ω ↦ (X 1 ω : ℝ)) P)
    {μ : ℝ} (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = μ) (hμ0 : 0 < μ) :
    Martingale (fun n ω ↦ (X n ω : ℝ) / μ ^ n) 𝓕 P := by
  have hm := measurable_of_isBienaymeProcess hX
  refine martingale_of_setIntegral_eq_succ (fun n ↦ ?_)
    (fun n ↦ (integrable_generation hX hint hμ n).1.div_const _) fun n A hA ↦ ?_
  · exact ((measurable_of_countable fun k : ℕ ↦ (k : ℝ) / μ ^ n).comp
      (hX.hasTransitionKernels.adapted n)).stronglyMeasurable
  · have h := congrArg ENNReal.toReal (setLIntegral_generation_succ hX n hA)
    rw [ENNReal.toReal_mul, ← (memLp_two_natCast_iff (P := P.restrict A) (hm _)).2.1,
      ← (memLp_two_natCast_iff (P := P.restrict A) (hm _)).2.1, ← (memLp_two_natCast_iff (P := P) (hm 1)).2.1,
      hμ] at h
    rw [integral_div, integral_div, h, pow_succ, mul_div_mul_right _ _ hμ0.ne']

/-- [kallenberg2021], Theorem 13.14 (ii): if `X_1` has a finite mean `μ`, there is a random variable
`γ ≥ 0`, with finite values, such that `μ^{-n} X_n → γ` almost surely. The assumption `ν {0} ≠ 1`
says that `μ > 0`. -/
theorem exists_tendsto_div_pow (hX : IsBienaymeProcess X ν 𝓕 P) (hν0 : ν {0} ≠ 1)
    (hint : Integrable (fun ω ↦ (X 1 ω : ℝ)) P) {μ : ℝ} (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = μ) :
    ∃ γ : Ω → ℝ, Measurable γ ∧ (∀ ω, 0 ≤ γ ω) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (X n ω : ℝ) / μ ^ n) atTop (𝓝 (γ ω)) := by
  have hμ0 := mean_pos hX hν0 hint hμ
  have hM := martingale_div_pow hX hint hμ hμ0
  have hnn (n : ℕ) (ω : Ω) : 0 ≤ (X n ω : ℝ) / μ ^ n := by positivity
  have hbdd (n : ℕ) : eLpNorm (fun ω ↦ (X n ω : ℝ) / μ ^ n) 1 P ≤ (1 : ℝ≥0) := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hM.integrable n)]
    · simp_rw [Real.norm_of_nonneg (hnn n _)]
      rw [integral_div, (integrable_generation hX hint hμ n).2, div_self (pow_pos hμ0 n).ne']
      simp
    · exact (hM.integrable n).aestronglyMeasurable
  have hlim := hM.submartingale.ae_tendsto_limitProcess hbdd
  have hgm : Measurable (𝓕.limitProcess (fun n ω ↦ (X n ω : ℝ) / μ ^ n) P) :=
    Filtration.stronglyMeasurable_limit_process'.measurable
  refine ⟨fun ω ↦ max (𝓕.limitProcess (fun n ω ↦ (X n ω : ℝ) / μ ^ n) P ω) 0, hgm.max measurable_const,
    fun ω ↦ le_max_right _ _, ?_⟩
  filter_upwards [hlim] with ω hω
  rwa [max_eq_left (ge_of_tendsto' hω fun n ↦ hnn n ω)]

/-! ### 13.14 (iii): the mean of the limit -/

/-- If an integer sequence `x` tends to `0`, then the limit of `x n / μ ^ n` is `0`. -/
theorem limit_eq_zero_of_tendsto_zero {x : ℕ → ℕ} {μ c : ℝ}
    (hc : Tendsto (fun n ↦ (x n : ℝ) / μ ^ n) atTop (𝓝 c)) (h : Tendsto x atTop (𝓝 0)) : c = 0 := by
  rw [nhds_discrete, tendsto_pure] at h
  refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with n hn
  simp [hn]

/-- If `μ > 1` and the variance is finite, then the limit of `X n / μ ^ n` is integrable with mean
`1`. -/
theorem integral_limit_eq_one (hX : IsBienaymeProcess X ν 𝓕 P) (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) {μ : ℝ}
    (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = μ) (hμ1 : 1 < μ) {γ : Ω → ℝ}
    (hγ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (X n ω : ℝ) / μ ^ n) atTop (𝓝 (γ ω))) :
    Integrable γ P ∧ ∫ ω, γ ω ∂P = 1 := by
  have hμ0 : 0 < μ := by linarith
  have hint : Integrable (fun ω ↦ (X 1 ω : ℝ)) P := hL2.integrable one_le_two
  have hM := martingale_div_pow hX hint hμ hμ0
  have hmean (n : ℕ) := (integrable_generation hX hint hμ n).2
  have hLn (n : ℕ) : MemLp (fun ω ↦ (X n ω : ℝ) / μ ^ n) 2 P := by
    simpa only [div_eq_mul_inv] using (variance_eq hX hL2 hμ n).1.mul_const (μ ^ n)⁻¹
  set C : ℝ := 1 + Var[fun ω ↦ (X 1 ω : ℝ); P] / (μ - 1) with hC
  have hsq (n : ℕ) : ∫ ω, ((X n ω : ℝ) / μ ^ n) ^ 2 ∂P ≤ C := by
    have h1 : Var[fun ω ↦ (X n ω : ℝ); P] = ∫ ω, (X n ω : ℝ) ^ 2 ∂P - (μ ^ n) ^ 2 := by
      rw [variance_eq_sub (variance_eq hX hL2 hμ n).1, hmean n]
      rfl
    have h2 := (variance_eq hX hL2 hμ n).2.2 hμ1.ne'
    have h3 : ∫ ω, (X n ω : ℝ) ^ 2 ∂P =
        (μ ^ n) ^ 2 + Var[fun ω ↦ (X 1 ω : ℝ); P] / (μ - 1) * (μ ^ (n - 1) * (μ ^ n - 1)) := by
      rw [← sub_eq_iff_eq_add', ← h1, h2]
      ring
    have h4 : μ ^ (n - 1) * (μ ^ n - 1) ≤ (μ ^ n) ^ 2 := by
      have h5 : μ ^ (n - 1) ≤ μ ^ n := pow_le_pow_right₀ hμ1.le (Nat.sub_le n 1)
      have h6 : 0 < μ ^ (n - 1) := pow_pos hμ0 _
      nlinarith
    have h7 : 0 ≤ Var[fun ω ↦ (X 1 ω : ℝ); P] / (μ - 1) :=
      div_nonneg (variance_nonneg _ _) (by linarith)
    simp_rw [div_pow]
    rw [integral_div, div_le_iff₀ (by positivity), h3, hC, add_mul, one_mul]
    gcongr
  have hsup : (⨆ n, eLpNorm (fun ω ↦ (X n ω : ℝ) / μ ^ n) 2 P) < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := C ^ (2 : ℝ)⁻¹))
    rw [(hLn n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun ω ↦ sq_nonneg _) (hsq n) (by norm_num))
  obtain ⟨ξ, hξ, hlim⟩ := (Kallenberg.Internal.Martingale.martingale_exists_tendsto_eLpNorm_iff hM (p := 2) (by norm_num)
    ENNReal.ofNat_ne_top).2 hsup
  have hae : γ =ᵐ[P] ξ := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hLn n).aestronglyMeasurable) hγ)
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlim)
  have hξi : Integrable ξ P := hξ.integrable one_le_two
  have hlim1 : Tendsto (fun n ↦ eLpNorm ((fun ω ↦ (X n ω : ℝ) / μ ^ n) - ξ) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have h1 := tendsto_integral_of_L1' ξ (Eventually.of_forall fun n ↦ hM.integrable n) hlim1
  refine ⟨hξi.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n ↦ ?_)
  rw [integral_div, hmean n, div_self (pow_pos hμ0 n).ne']

/-- [kallenberg2021], Theorem 13.14 (iii), first part: let `X_1` have mean `μ` and a finite
variance, and let `γ` be the almost sure limit of `μ^{-n} X_n` from part (ii). Then `γ` is
integrable, and `E γ = 1` iff `μ > 1`. The Dirac masses at `0` and at `1` are excluded: for the
first, `μ = 0`, and for the second, `γ = 1` and `μ = 1`. -/
theorem integral_limit_eq_one_iff (hX : IsBienaymeProcess X ν 𝓕 P) (_hν0 : ν {0} ≠ 1) (hν1 : ν {1} ≠ 1)
    (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) {μ : ℝ} (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = μ) {γ : Ω → ℝ}
    (hγ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (X n ω : ℝ) / μ ^ n) atTop (𝓝 (γ ω))) :
    Integrable γ P ∧ (∫ ω, γ ω ∂P = 1 ↔ 1 < μ) := by
  rcases lt_or_ge 1 μ with hμ1 | hμ1
  · have h := integral_limit_eq_one hX hL2 hμ hμ1 hγ
    exact ⟨h.1, fun _ ↦ hμ1, fun _ ↦ h.2⟩
  · have hm := measurable_of_isBienaymeProcess hX
    have hfin : ∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P ≠ ∞ := by
      simpa only [ENNReal.ofReal_natCast] using (hL2.integrable one_le_two).lintegral_lt_top.ne
    have hle : ∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P ≤ 1 := by
      rw [← ENNReal.toReal_le_toReal hfin ENNReal.one_ne_top, ← (memLp_two_natCast_iff (hm 1)).2.1, hμ]
      simpa using hμ1
    have h0 : γ =ᵐ[P] fun _ ↦ 0 := by
      filter_upwards [hγ, (ae_tendsto_zero_iff hX hν1).2 hle] with ω h1 h2
      exact limit_eq_zero_of_tendsto_zero h1 h2
    refine ⟨(integrable_const (0 : ℝ)).congr h0.symm, fun h ↦ ?_, fun h ↦ absurd h hμ1.not_gt⟩
    rw [integral_congr_ae h0] at h
    simp at h

/-! ### 13.14 (iii): the zero set of the limit -/

/-- The Laplace transform of the limit of `X n / μ ^ n` satisfies
`E exp(-u γ) = f(E exp(-(u / μ) γ))`. -/
theorem integral_exp_limit_eq_pgf (hX : IsBienaymeProcess X ν 𝓕 P) {μ : ℝ} (hμ0 : 0 < μ) {γ : Ω → ℝ}
    (hγ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (X n ω : ℝ) / μ ^ n) atTop (𝓝 (γ ω))) {u : ℝ} (hu : 0 ≤ u) :
    ∫ ω, Real.exp (-(u * γ ω)) ∂P = pgf (X 1) P (∫ ω, Real.exp (-(u / μ * γ ω)) ∂P) := by
  have hm := measurable_of_isBienaymeProcess hX
  have hI {v : ℝ} (hv : 0 ≤ v) (n : ℕ) : Real.exp (-(v / μ ^ n)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))⟩
  have hlim {v : ℝ} (hv : 0 ≤ v) : Tendsto (fun n ↦ pgf (X n) P (Real.exp (-(v / μ ^ n)))) atTop
      (𝓝 (∫ ω, Real.exp (-(v * γ ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (integrable_pow_natCast (hm n) (hI hv n)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (pow_nonneg (hI hv n).1 _)]
      exact pow_le_one₀ (hI hv n).1 (hI hv n).2
    · filter_upwards [hγ] with ω hω
      refine ((Real.continuous_exp.tendsto _).comp (hω.const_mul v).neg).congr fun n ↦ ?_
      rw [Function.comp_apply, ← Real.exp_nat_mul]
      congr 1
      ring
  have hv : 0 ≤ u / μ := div_nonneg hu hμ0.le
  have h1 : Tendsto (fun n ↦ pgf (X 1) P (pgf (X n) P (Real.exp (-(u / μ / μ ^ n))))) atTop
      (𝓝 (pgf (X 1) P (∫ ω, Real.exp (-(u / μ * γ ω)) ∂P))) := by
    refine tendsto_pgf (hm 1) (fun n ↦ ⟨pgf_nonneg _ (hI hv n).1, ?_⟩) (hlim hv)
    refine (pgf_le_pgf (hm n) (hI hv n).1 (hI hv n).2 le_rfl).trans ?_
    simp [pgf]
  refine tendsto_nhds_unique ((hlim hu).comp (tendsto_add_atTop_nat 1)) (h1.congr fun n ↦ ?_)
  rw [← pgf_add_eq_comp hX 1 n (hI hv n), Function.comp_apply, add_comm 1 n, pow_succ', div_div]

/-- For a variable `γ ≥ 0`, `E exp(-u γ) → P(γ = 0)` as `u → ∞`. -/
theorem tendsto_integral_exp_measureReal_eq_zero {γ : Ω → ℝ} (hγm : Measurable γ) (hγ0 : ∀ ω, 0 ≤ γ ω) {u : ℕ → ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (hu : Tendsto u atTop atTop) :
    Tendsto (fun n ↦ ∫ ω, Real.exp (-(u n * γ ω)) ∂P) atTop (𝓝 (P.real {ω | γ ω = 0})) := by
  have hE : MeasurableSet {ω | γ ω = 0} := hγm (measurableSet_singleton 0)
  rw [← integral_indicator_one hE]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ by fun_prop) (integrable_const _)
    (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (hu0 n) (hγ0 ω)))
  · by_cases h : γ ω = 0
    · have h1 : ω ∈ {ω | γ ω = 0} := h
      rw [Set.indicator_of_mem h1]
      simp [h]
    · have h1 : ω ∉ {ω | γ ω = 0} := h
      rw [Set.indicator_of_notMem h1]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hu.atTop_mul_const (lt_of_le_of_ne (hγ0 ω) (Ne.symm h)))

/-- For `μ > 0` and a measurable limit `γ ≥ 0` of `X n / μ ^ n`, the probability `P(γ = 0)` is a
fixed point of the generating function. -/
theorem pgf_measureReal_limit_eq_zero (hX : IsBienaymeProcess X ν 𝓕 P) {μ : ℝ} (hμ0 : 0 < μ) {γ : Ω → ℝ}
    (hγm : Measurable γ) (hγ0 : ∀ ω, 0 ≤ γ ω)
    (hγ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (X n ω : ℝ) / μ ^ n) atTop (𝓝 (γ ω))) :
    pgf (X 1) P (P.real {ω | γ ω = 0}) = P.real {ω | γ ω = 0} := by
  have hu : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := tendsto_integral_exp_measureReal_eq_zero (P := P) hγm hγ0 (fun n ↦ Nat.cast_nonneg n) hu
  have hv0 (n : ℕ) : 0 ≤ (n : ℝ) / μ := by positivity
  have h2 := tendsto_integral_exp_measureReal_eq_zero (P := P) hγm hγ0 hv0 (hu.atTop_div_const hμ0)
  have hle {v : ℝ} (hv : 0 ≤ v) (ω : Ω) : Real.exp (-(v * γ ω)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hv (hγ0 ω)))
  have h3 := tendsto_pgf (P := P) (measurable_of_isBienaymeProcess hX 1) (fun n ↦ ⟨integral_nonneg fun ω ↦
    (Real.exp_pos _).le, by
      have hi : Integrable (fun ω ↦ Real.exp (-((n : ℝ) / μ * γ ω))) P :=
        (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact hle (hv0 n) ω)
      simpa using integral_mono hi (integrable_const (1 : ℝ)) (hle (hv0 n))⟩) h2
  refine tendsto_nhds_unique (h3.congr fun n ↦ ?_) h1
  exact (integral_exp_limit_eq_pgf hX hμ0 hγ (Nat.cast_nonneg n)).symm

/-- [kallenberg2021], Theorem 13.14 (iii), second part: let `X_1` have mean `μ` and a finite
variance, and let `γ` be the almost sure limit of `μ^{-n} X_n` from part (ii). Then the events
`{γ = 0}` and `{X_n → 0}` agree almost surely, for every value of `μ`. -/
theorem ae_limit_eq_zero_iff_tendsto_zero (hX : IsBienaymeProcess X ν 𝓕 P) (hν0 : ν {0} ≠ 1)
    (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) {μ : ℝ} (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = μ) {γ : Ω → ℝ}
    (hγ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (X n ω : ℝ) / μ ^ n) atTop (𝓝 (γ ω))) :
    ∀ᵐ ω ∂P, γ ω = 0 ↔ Tendsto (fun n ↦ X n ω) atTop (𝓝 0) := by
  have hm := measurable_of_isBienaymeProcess hX
  have hint : Integrable (fun ω ↦ (X 1 ω : ℝ)) P := hL2.integrable one_le_two
  have hμ0 := mean_pos hX hν0 hint hμ
  rcases le_or_gt μ 1 with hμ1 | hμ1
  · -- for `μ ≤ 1`, `X n ≤ X n / μ ^ n`, and an integer smaller than `1` is `0`
    filter_upwards [hγ] with ω hω
    refine ⟨fun h ↦ ?_, limit_eq_zero_of_tendsto_zero hω⟩
    rw [h] at hω
    rw [nhds_discrete, tendsto_pure]
    filter_upwards [hω.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have h1 : (X n ω : ℝ) ≤ (X n ω : ℝ) / μ ^ n :=
      le_div_self (Nat.cast_nonneg _) (pow_pos hμ0 n) (pow_le_one₀ hμ0.le hμ1)
    have h2 : (X n ω : ℝ) < 1 := h1.trans_lt hn
    exact Nat.lt_one_iff.1 (by exact_mod_cast h2)
  · obtain ⟨g, hgm, hg0, hg⟩ := exists_tendsto_div_pow hX hν0 hint hμ
    have hgE : MeasurableSet {ω | g ω = 0} := hgm (measurableSet_singleton 0)
    have hsub : {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} ≤ᵐ[P] {ω | g ω = 0} := by
      filter_upwards [hg] with ω hω h
      exact limit_eq_zero_of_tendsto_zero hω h
    have hp := pgf_measureReal_limit_eq_zero hX hμ0 hgm hg0 hg
    have hq := (isLeast_measureReal_tendsto_zero hX).1
    have hp1 : P.real {ω | g ω = 0} < 1 := by
      refine lt_of_le_of_ne measureReal_le_one fun h ↦ ?_
      have h1 : g =ᵐ[P] fun _ ↦ 0 :=
        (mem_ae_iff_prob_eq_one hgE).2 ((ENNReal.toReal_eq_one_iff _).1 h)
      have h2 := (integral_limit_eq_one hX hL2 hμ hμ1 hg).2
      rw [integral_congr_ae h1] at h2
      simp at h2
    have hle : P.real {ω | g ω = 0} ≤ P.real {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} := by
      by_contra! hlt
      have h1 := ae_le_one_of_pgf_eq_self (hm 1) hq.1.1 hlt hp1 hq.2 hp
      have h2 : ∫ ω, (X 1 ω : ℝ) ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
        integral_mono_ae hint (integrable_const _) (h1.mono fun ω hω ↦ Nat.cast_le_one.2 hω)
      rw [hμ] at h2
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
      linarith
    have heq := ae_eq_of_ae_subset_of_measure_ge hsub
      ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hle)
      (measurableSet_extinction hX).nullMeasurableSet (measure_ne_top _ _)
    filter_upwards [hγ, hg, heq.mem_iff] with ω h1 h2 h3
    rw [tendsto_nhds_unique h1 h2]
    exact h3.symm

end Growth

end Kallenberg.Internal.JumpProcess
