/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.CadlagRegularization
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.LevyProcesses.JumpIntegralChecks
public import Kallenberg.Internal.LevyProcesses.NoCommonJumpIndependence
public import Kallenberg.Internal.LevyProcesses.DeterministicJumpsGaussian
public import Kallenberg.Internal.LevyProcesses.FixedSiteJumpIntegrals
public import Kallenberg.Internal.LevyProcesses.CompensatedJumpIncrements
public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.JumpIntegrals
public import Kallenberg.Internal.LevyProcesses.JumpSets
public import Kallenberg.Internal.LevyProcesses.SigmaFields
public import Kallenberg.Internal.LevyProcesses.SincBounds

/-! # The decomposition of a process with independent increments

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.IndependentIncrements`.

The conditions on the intensity of the jumps of a process `Y` with independent increments are proved
together. Let `Y'` be an independent copy of `Y`. For a partition of `[0, N]`, the product of the
characteristic functions of the symmetrized increments is the one of `Y_N - Y'_N`, which is close to
`1` near `0`. This bounds, uniformly in the partition, the mean of the sum of the truncated squares
of the increments of `Y - Y'`, hence by Fatou's lemma the mean of the sum of the truncated squares
of the jumps of `Y - Y'`. Off the fixed sites, `Y` and `Y'` have no common jumps; at a fixed site,
one gets the truncated variance of the jump. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### Truncated squares and characteristic functions -/

section Truncated

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The characteristic function of a symmetrized real variable is the square of the modulus. -/
private lemma charFun_map_sub_prod {U : Ω → ℝ} (hU : Measurable U) (s : ℝ) :
    charFun ((P.prod P).map fun z ↦ U z.1 - U z.2) s = ((‖charFun (P.map U) s‖ ^ 2 : ℝ) : ℂ) := by
  have hm : Measurable fun z : Ω × Ω ↦ U z.1 - U z.2 := (hU.comp measurable_fst).sub (hU.comp measurable_snd)
  have h1 : ∀ s : ℝ, charFun (P.map U) s = ∫ ω, Complex.exp (s * U ω * Complex.I) ∂P := by
    intro s
    rw [charFun_apply_real, integral_map hU.aemeasurable (by fun_prop)]
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  have h2 : (fun z : Ω × Ω ↦ Complex.exp (s * ((U z.1 - U z.2 : ℝ) : ℂ) * Complex.I)) =
      fun z ↦ Complex.exp (s * U z.1 * Complex.I) * Complex.exp (((-s : ℝ) : ℂ) * U z.2 * Complex.I) := by
    funext z
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h2, integral_prod_mul (fun x ↦ Complex.exp (s * U x * Complex.I))
    (fun y ↦ Complex.exp (((-s : ℝ) : ℂ) * U y * Complex.I)), ← h1 s, ← h1 (-s), charFun_neg, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- The mean of the truncated square of a symmetrized real variable is bounded by an integral of its
characteristic function. -/
private lemma lintegral_min_sq_le {U : Ω → ℝ} (hU : Measurable U) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫⁻ z, ENNReal.ofReal (min ((U z.1 - U z.2) ^ 2) 1) ∂(P.prod P) ≤
      ENNReal.ofReal ((32 / δ ^ 2) * ((2 * δ)⁻¹ * ∫ s in -δ..δ, (1 - ‖charFun (P.map U) s‖ ^ 2))) := by
  have hm : Measurable fun z : Ω × Ω ↦ U z.1 - U z.2 := (hU.comp measurable_fst).sub (hU.comp measurable_snd)
  let ρ : Measure ℝ := (P.prod P).map fun z ↦ U z.1 - U z.2
  have hρ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hUP : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  have hmin : Measurable fun x : ℝ ↦ min (x ^ 2) 1 := by fun_prop
  have hcont : Continuous fun s ↦ ‖charFun (P.map U) s‖ ^ 2 := by fun_prop
  have h1 : ∫⁻ z, ENNReal.ofReal (min ((U z.1 - U z.2) ^ 2) 1) ∂(P.prod P) = ∫⁻ x, ENNReal.ofReal (min (x ^ 2) 1) ∂ρ :=
    (lintegral_map hmin.ennreal_ofReal hm).symm
  have hint : Integrable (fun x : ℝ ↦ min (x ^ 2) 1) ρ := by
    refine Integrable.of_bound hmin.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have hsinc : Integrable (fun x : ℝ ↦ Real.sinc (δ * x)) ρ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_)
    exact Real.abs_sinc_le_one _
  have h2 : ∫ s in -δ..δ, ‖charFun (P.map U) s‖ ^ 2 = 2 * δ * ∫ x, Real.sinc (δ * x) ∂ρ := by
    have h := integral_charFun_Icc (μ := ρ) hδ0
    have h' : (fun s ↦ charFun ρ s) = fun s ↦ ((‖charFun (P.map U) s‖ ^ 2 : ℝ) : ℂ) :=
      funext fun s ↦ charFun_map_sub_prod hU s
    rw [h', intervalIntegral.integral_ofReal] at h
    exact_mod_cast h
  have h3 : (2 * δ)⁻¹ * ∫ s in -δ..δ, (1 - ‖charFun (P.map U) s‖ ^ 2) = 1 - ∫ x, Real.sinc (δ * x) ∂ρ := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _), h2,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    field_simp
    ring
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ le_min (sq_nonneg _) zero_le_one), h3]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : ∫ x, (32 / δ ^ 2) * (1 - Real.sinc (δ * x)) ∂ρ = (32 / δ ^ 2) * (1 - ∫ x, Real.sinc (δ * x) ∂ρ) := by
    rw [integral_const_mul, integral_sub (integrable_const _) hsinc]
    simp
  rw [← h4]
  exact integral_mono hint (((integrable_const _).sub hsinc).const_mul _) fun x ↦ min_sq_one_le_mul_one_sub_sinc hδ0 hδ1 x

/-- If a product of numbers in `[0, 1]` is at least `1 / 2`, then the sum of their distances to `1`
is at most `1`. -/
private lemma sum_one_sub_le_one {ι : Type*} (s : Finset ι) {a : ι → ℝ} (h0 : ∀ i, 0 ≤ a i)
    (h : 1 / 2 ≤ ∏ i ∈ s, a i) : ∑ i ∈ s, (1 - a i) ≤ 1 := by
  have h1 : ∏ i ∈ s, a i ≤ Real.exp (-∑ i ∈ s, (1 - a i)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ ↦ h0 i) fun i _ ↦ ?_
    have := Real.add_one_le_exp (-(1 - a i))
    linarith
  by_contra hlt
  push Not at hlt
  have h2 : Real.exp (-∑ i ∈ s, (1 - a i)) < Real.exp (-1) := Real.exp_lt_exp.2 (by linarith)
  have h3 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.exp_one_gt_d9
    norm_num
    linarith
  linarith

/-- The sum of the means of the truncated squares of the symmetrizations of independent variables is
bounded, if the characteristic function of their sum is large near `0`. -/
private lemma sum_lintegral_min_sq_le {n : ℕ} {W : Fin n → Ω → ℝ} (hW : ∀ k, Measurable (W k)) (hind : iIndepFun W P)
    {S : Ω → ℝ} (hS : S = fun ω ↦ ∑ k, W k ω) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ s ∈ Set.Icc (-δ) δ, 1 / 2 ≤ ‖charFun (P.map S) s‖ ^ 2) :
    ∑ k, ∫⁻ z, ENNReal.ofReal (min ((W k z.1 - W k z.2) ^ 2) 1) ∂(P.prod P) ≤ ENNReal.ofReal (32 / δ ^ 2) := by
  have hW' : ∀ k, IsProbabilityMeasure (P.map (W k)) := fun k ↦
    (Measure.isProbabilityMeasure_map_iff (hW k).aemeasurable).2 inferInstance
  have hcont : ∀ k, Continuous fun s ↦ 1 - ‖charFun (P.map (W k)) s‖ ^ 2 := fun k ↦ by fun_prop
  have hle1 : ∀ k s, ‖charFun (P.map (W k)) s‖ ^ 2 ≤ 1 := fun k s ↦ pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
  have h0 : ∀ k, 0 ≤ (32 / δ ^ 2) * ((2 * δ)⁻¹ * ∫ s in -δ..δ, (1 - ‖charFun (P.map (W k)) s‖ ^ 2)) := by
    intro k
    have : 0 ≤ ∫ s in -δ..δ, (1 - ‖charFun (P.map (W k)) s‖ ^ 2) :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ sub_nonneg.2 (hle1 k s)
    positivity
  refine (Finset.sum_le_sum fun k _ ↦ lintegral_min_sq_le (hW k) hδ0 hδ1).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ h0 k, ← Finset.mul_sum, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← intervalIntegral.integral_finsetSum fun k _ ↦ (hcont k).intervalIntegrable _ _]
  have h1 : ∫ s in -δ..δ, ∑ k, (1 - ‖charFun (P.map (W k)) s‖ ^ 2) ≤ ∫ _ in -δ..δ, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_finsetSum _ fun k _ ↦ hcont k).intervalIntegrable _ _) intervalIntegrable_const fun s hs ↦ ?_
    refine sum_one_sub_le_one _ (fun k ↦ by positivity) ?_
    have h2 := hδ s hs
    rw [hS, hind.charFun_map_fun_sum_eq_prod fun k ↦ (hW k).aemeasurable, Finset.prod_apply, norm_prod,
      ← Finset.prod_pow] at h2
    exact h2
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  have h3 : (2 * δ)⁻¹ * ∫ s in -δ..δ, ∑ k, (1 - ‖charFun (P.map (W k)) s‖ ^ 2) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  calc (32 / δ ^ 2) * ((2 * δ)⁻¹ * ∫ s in -δ..δ, ∑ k, (1 - ‖charFun (P.map (W k)) s‖ ^ 2))
      ≤ (32 / δ ^ 2) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 32 / δ ^ 2 := mul_one _

/-- The characteristic function of a real variable is close to `1` near `0`. -/
private lemma exists_half_le_charFun {S : Ω → ℝ} (hS : Measurable S) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ Set.Icc (-δ) δ, 1 / 2 ≤ ‖charFun (P.map S) s‖ ^ 2 := by
  have hSP : IsProbabilityMeasure (P.map S) := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  have hcont : Continuous fun s ↦ ‖charFun (P.map S) s‖ ^ 2 := by fun_prop
  have h0 : (1 / 2 : ℝ) < ‖charFun (P.map S) 0‖ ^ 2 := by
    rw [charFun_zero]
    simp
    norm_num
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually (lt_mem_nhds h0))
  refine ⟨min (ε / 2) 1, by positivity, min_le_right _ _, fun s hs ↦ (h ?_).le⟩
  rw [Real.dist_eq, sub_zero]
  refine (abs_le.2 hs).trans_lt ((min_le_left _ _).trans_lt (by linarith))

end Truncated

/-! ### Sums over partitions and sums of jumps -/

section Partitions

variable {d : ℕ}

/-- The sum over the coordinates of the truncated squares, a substitute for `|v|² ∧ 1`. -/
private noncomputable def truncSq (v : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := ∑ i, ENNReal.ofReal (min ((v i) ^ 2) 1)

private lemma continuous_truncSq : Continuous (truncSq (d := d)) := by
  unfold truncSq
  refine continuous_finsetSum _ fun i _ ↦ ENNReal.continuous_ofReal.comp ?_
  fun_prop

private lemma truncSq_zero : truncSq (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [truncSq]

/-- The point `k / (n + 1)` of the partition of step `1 / (n + 1)`. -/
private noncomputable def gridTime (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / ((n : ℝ≥0) + 1)

private lemma monotone_gridTime (n : ℕ) : Monotone (gridTime n) := fun a b hab ↦ by
  unfold gridTime
  gcongr

private lemma gridTime_zero (n : ℕ) : gridTime n 0 = 0 := by simp [gridTime]

private lemma gridTime_mul (n N : ℕ) : gridTime n (N * (n + 1)) = N := by
  unfold gridTime
  push_cast
  field_simp

/-- The index of the interval of the partition that contains `s`. -/
private noncomputable def gridIndex (n : ℕ) (s : ℝ≥0) : ℕ := ⌈s * ((n : ℝ≥0) + 1)⌉₊ - 1

private lemma gridIndex_bounds (n : ℕ) {s : ℝ≥0} (hs : 0 < s) :
    gridTime n (gridIndex n s) < s ∧ s ≤ gridTime n (gridIndex n s + 1) := by
  have hpos : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
  have hc : 0 < ⌈s * ((n : ℝ≥0) + 1)⌉₊ := Nat.ceil_pos.2 (by positivity)
  unfold gridTime gridIndex
  rw [div_lt_iff₀ hpos, le_div_iff₀ hpos, Nat.sub_add_cancel hc]
  exact ⟨Nat.lt_ceil.1 (Nat.sub_lt hc one_pos), Nat.le_ceil _⟩

private lemma gridTime_succ (n k : ℕ) : (gridTime n (k + 1) : ℝ) = gridTime n k + 1 / ((n : ℝ) + 1) := by
  unfold gridTime
  push_cast
  ring

private lemma tendsto_gridTime {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun n ↦ gridTime n (gridIndex n s)) atTop (𝓝[<] s) ∧
      Tendsto (fun n ↦ gridTime n (gridIndex n s + 1)) atTop (𝓝[≥] s) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ (gridIndex_bounds n hs).1⟩
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ (s : ℝ) - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ (s : ℝ))
      (by simpa using tendsto_const_nhds.sub h0) tendsto_const_nhds (fun n ↦ ?_) fun n ↦ ?_
    · have h1 : (s : ℝ) ≤ gridTime n (gridIndex n s + 1) := by exact_mod_cast (gridIndex_bounds n hs).2
      rw [gridTime_succ] at h1
      simp only
      linarith
    · exact_mod_cast (gridIndex_bounds n hs).1.le
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ (gridIndex_bounds n hs).2⟩
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ (s : ℝ)) (h := fun n : ℕ ↦ (s : ℝ) + 1 / ((n : ℝ) + 1))
      tendsto_const_nhds (by simpa using tendsto_const_nhds.add h0) (fun n ↦ ?_) fun n ↦ ?_
    · exact_mod_cast (gridIndex_bounds n hs).2
    · have h1 : (gridTime n (gridIndex n s) : ℝ) < s := by exact_mod_cast (gridIndex_bounds n hs).1
      simp only
      rw [gridTime_succ]
      linarith

/-- The sum of the truncated squares of the jumps is at most the limit of the sums over the
partitions. -/
private lemma tsum_truncSq_pathJump_le {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : IsCadlag x) (N : ℕ) :
    ∑' s : Set.Ioc (0 : ℝ≥0) N, truncSq (pathJump x s) ≤
      liminf (fun n ↦ ∑ k ∈ Finset.range (N * (n + 1)), truncSq (x (gridTime n (k + 1)) - x (gridTime n k))) atTop := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  let f : ℕ → ℝ≥0∞ := fun n ↦ ∑ s ∈ F,
    truncSq (x (gridTime n (gridIndex n (s : ℝ≥0) + 1)) - x (gridTime n (gridIndex n (s : ℝ≥0))))
  have hf : Tendsto f atTop (𝓝 (∑ s ∈ F, truncSq (pathJump x s))) := by
    refine tendsto_finsetSum _ fun s _ ↦ (continuous_truncSq.tendsto _).comp ?_
    have h := tendsto_gridTime s.2.1
    have hr : Tendsto x (𝓝[≥] (s : ℝ≥0)) (𝓝 (x s)) := continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous s)
    exact (hr.comp h.2).sub ((hx.tendsto_nhdsLT_leftLim s).comp h.1)
  have hinj : ∀ᶠ n in atTop, ∀ s ∈ F, ∀ t ∈ F, s ≠ t → gridIndex n (s : ℝ≥0) ≠ gridIndex n (t : ℝ≥0) := by
    refine (Filter.eventually_all_finset F).2 fun s _ ↦ (Filter.eventually_all_finset F).2 fun t _ ↦ ?_
    by_cases hst : s = t
    · exact .of_forall fun n h ↦ absurd hst h
    have h1 := (((tendsto_gridTime s.2.1).1.mono_right nhdsWithin_le_nhds).prodMk_nhds
      ((tendsto_gridTime t.2.1).1.mono_right nhdsWithin_le_nhds)).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (Subtype.coe_injective.ne hst))
    filter_upwards [h1] with n hn _ heq
    exact hn (congrArg (gridTime n) heq)
  rw [← hf.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hinj] with n hn
  have h1 : f n = ∑ k ∈ F.image (fun s : Set.Ioc (0 : ℝ≥0) N ↦ gridIndex n (s : ℝ≥0)),
      truncSq (x (gridTime n (k + 1)) - x (gridTime n k)) := by
    rw [Finset.sum_image]
    intro s hs t ht hst
    by_contra hne
    exact hn s hs t ht hne hst
  rw [h1]
  refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hk
  rw [Finset.mem_range]
  by_contra hle
  push Not at hle
  have h2 := monotone_gridTime n hle
  rw [gridTime_mul] at h2
  exact absurd ((gridIndex_bounds n s.2.1).1.trans_le s.2.2) (not_lt.2 h2)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- The mean of the sum of the truncated squares of the increments of `X - X'`, where `X'` is an
independent copy of `X`, is bounded uniformly in the partition. -/
private lemma exists_bound_sum_truncSq (hX : ∀ t, Measurable (X t)) (hind : HasIndepIncrements X P) (N : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ n, ∫⁻ z, ∑ k ∈ Finset.range (N * (n + 1)),
      truncSq ((X (gridTime n (k + 1)) z.1 - X (gridTime n (k + 1)) z.2) - (X (gridTime n k) z.1 - X (gridTime n k) z.2))
        ∂(P.prod P) ≤ C := by
  have hcoord : ∀ i : Fin d, Measurable fun v : EuclideanSpace ℝ (Fin d) ↦ v i := fun i ↦ by fun_prop
  have hS : ∀ i : Fin d, Measurable fun ω ↦ (X N ω - X 0 ω) i := fun i ↦ (hcoord i).comp ((hX _).sub (hX _))
  choose δ hδ0 hδ1 hδ using fun i ↦ exists_half_le_charFun (P := P) (hS i)
  refine ⟨∑ i, ENNReal.ofReal (32 / δ i ^ 2), ENNReal.sum_lt_top.2 fun i _ ↦ ENNReal.ofReal_lt_top, fun n ↦ ?_⟩
  let W : Fin d → ℕ → Ω → ℝ := fun i k ω ↦ (X (gridTime n (k + 1)) ω - X (gridTime n k) ω) i
  have hW : ∀ i k, Measurable (W i k) := fun i k ↦ (hcoord i).comp ((hX _).sub (hX _))
  have hWind : ∀ i, iIndepFun (fun (k : Fin (N * (n + 1))) ↦ W i k) P := fun i ↦
    ((hind.nat (monotone_gridTime n)).comp (fun _ v ↦ v i) fun _ ↦ hcoord i).precomp Fin.val_injective
  have hterm : ∀ i k, Measurable fun z : Ω × Ω ↦ ENNReal.ofReal (min ((W i k z.1 - W i k z.2) ^ 2) 1) := fun i k ↦
    ((((hW i k).comp measurable_fst).sub ((hW i k).comp measurable_snd)).pow_const 2 |>.min measurable_const).ennreal_ofReal
  have h1 : ∀ z : Ω × Ω, ∑ k ∈ Finset.range (N * (n + 1)),
      truncSq ((X (gridTime n (k + 1)) z.1 - X (gridTime n (k + 1)) z.2) - (X (gridTime n k) z.1 - X (gridTime n k) z.2)) =
      ∑ i, ∑ k ∈ Finset.range (N * (n + 1)), ENNReal.ofReal (min ((W i k z.1 - W i k z.2) ^ 2) 1) := by
    intro z
    unfold truncSq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [W, PiLp.sub_apply]
    congr 3
    ring
  simp_rw [h1]
  rw [lintegral_finsetSum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦ hterm i k]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [lintegral_finsetSum _ fun k _ ↦ hterm i k, Finset.sum_range]
  refine sum_lintegral_min_sq_le (fun k ↦ hW i k) (hWind i) ?_ (hδ0 i) (hδ1 i) (hδ i)
  funext ω
  rw [← Finset.sum_range (fun k ↦ W i k ω)]
  simp only [W, PiLp.sub_apply]
  rw [Finset.sum_range_sub (fun k ↦ X (gridTime n k) ω i), gridTime_mul, gridTime_zero]

end Partitions

/-! ### The intensity of the jumps -/

section Intensity

variable {d : ℕ}

private lemma min_enorm_sq_le_truncSq (v : EuclideanSpace ℝ (Fin d)) : min (‖v‖ₑ ^ 2) 1 ≤ truncSq v := by
  have h0 : ∀ i, 0 ≤ min ((v i) ^ 2) 1 := fun i ↦ le_min (sq_nonneg _) zero_le_one
  have h1 : min (‖v‖ ^ 2) 1 ≤ ∑ i, min ((v i) ^ 2) 1 := by
    by_cases h : ∀ i, (v i) ^ 2 ≤ 1
    · rw [EuclideanSpace.real_norm_sq_eq]
      exact (min_le_left _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [min_eq_left (h i)])
    · push Not at h
      obtain ⟨i, hi⟩ := h
      calc min (‖v‖ ^ 2) 1 ≤ min ((v i) ^ 2) 1 := by rw [min_eq_right hi.le]; exact min_le_right _ _
        _ ≤ _ := Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)
  unfold truncSq
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h0 i]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h1)
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma enorm_sq_le_four_mul_truncSq {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 2) : ‖v‖ₑ ^ 2 ≤ 4 * truncSq v := by
  have h0 : ∀ i, 0 ≤ min ((v i) ^ 2) 1 := fun i ↦ le_min (sq_nonneg _) zero_le_one
  have h1 : ‖v‖ ^ 2 ≤ 4 * ∑ i, min ((v i) ^ 2) 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h2 : (v i) ^ 2 ≤ 4 := by
      have h3 : |v i| ≤ 2 := (PiLp.norm_apply_le v i).trans hv
      nlinarith [sq_abs (v i), abs_nonneg (v i)]
    rcases min_choice ((v i) ^ 2) 1 with h | h <;> rw [h] <;> nlinarith [sq_nonneg (v i)]
  unfold truncSq
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h0 i, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h1

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

omit [IsProbabilityMeasure P] in
private lemma measurable_pathJump (hY : ∀ t, Measurable (Y t)) (hYc : ∀ ω, IsCadlag fun t ↦ Y t ω) {s : ℝ≥0} (hs : 0 < s) :
    Measurable fun ω ↦ pathJump (fun t ↦ Y t ω) s := by
  refine measurable_of_tendsto_metrizable (f := fun n ω ↦ Y s ω - Y (gridTime n (gridIndex n s)) ω)
    (fun n ↦ (hY _).sub (hY _)) (tendsto_pi_nhds.2 fun ω ↦ ?_)
  exact tendsto_const_nhds.sub (((hYc ω).tendsto_nhdsLT_leftLim s).comp (tendsto_gridTime hs).1)

/-- The sum of the truncated squares of the jumps of `Y - Y'`, where `Y'` is an independent copy of
`Y`, has a bounded mean. -/
private lemma exists_bound_tsum_truncSq (hY : ∀ t, Measurable (Y t)) (hYc : ∀ ω, IsCadlag fun t ↦ Y t ω)
    (hind : HasIndepIncrements Y P) (N : ℕ) :
    ∃ Φ : Ω × Ω → ℝ≥0∞, Measurable Φ ∧ ∫⁻ z, Φ z ∂(P.prod P) < ∞ ∧ ∀ z, ∑' s : Set.Ioc (0 : ℝ≥0) N,
      truncSq (pathJump (fun t ↦ Y t z.1) s - pathJump (fun t ↦ Y t z.2) s) ≤ Φ z := by
  obtain ⟨C, hC, h⟩ := exists_bound_sum_truncSq hY hind N
  have hm : ∀ n, Measurable fun z : Ω × Ω ↦ ∑ k ∈ Finset.range (N * (n + 1)),
      truncSq ((Y (gridTime n (k + 1)) z.1 - Y (gridTime n (k + 1)) z.2) -
        (Y (gridTime n k) z.1 - Y (gridTime n k) z.2)) := by
    intro n
    refine Finset.measurable_sum _ fun k _ ↦ continuous_truncSq.measurable.comp ?_
    exact (((hY _).comp measurable_fst).sub ((hY _).comp measurable_snd)).sub
      (((hY _).comp measurable_fst).sub ((hY _).comp measurable_snd))
  refine ⟨_, Measurable.liminf hm, ?_, fun z ↦ ?_⟩
  · refine (lintegral_liminf_le hm).trans_lt (lt_of_le_of_lt ?_ hC)
    exact liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (h n)
  · have h1 := tsum_truncSq_pathJump_le ((hYc z.1).sub (hYc z.2)) N
    refine le_trans (le_of_eq (tsum_congr fun s ↦ ?_)) h1
    rw [← pathJump_sub_of_isCadlag (hYc z.1) (hYc z.2)]
    rfl

omit [IsProbabilityMeasure P] in
/-- The mass at the time `s` of the jump point process, in terms of the jump at `s`. -/
private lemma jumpPointMeasure_singleton_prod {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : IsCadlag x) {s : ℝ≥0} (hs : 0 < s)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    jumpPointMeasure x ({s} ×ˢ (JumpVector.val ⁻¹' B)) = (B ∩ {0}ᶜ).indicator 1 (pathJump x s) := by
  have hm : MeasurableSet ({s} ×ˢ (JumpVector.val ⁻¹' B) : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :=
    (measurableSet_singleton s).prod (JumpVector.measurable_val hB)
  by_cases h : pathJump x s ∈ B ∩ {0}ᶜ
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    refine le_antisymm ((measure_mono (Set.prod_mono_right (Set.subset_univ _))).trans
      (jumpPointMeasure_singleton_prod_le_one hx s)) ?_
    let v : JumpVector (EuclideanSpace ℝ (Fin d)) := ⟨pathJump x s, h.2⟩
    have h1 : jumpPointMeasure x {(s, v)} = 1 := (jumpPointMeasure_singleton hx (s, v)).trans (ite_eq_left ⟨hs, rfl⟩)
    rw [← h1]
    exact measure_mono (Set.singleton_subset_iff.2 ⟨rfl, h.1⟩)
  · rw [Set.indicator_of_notMem h]
    by_contra h0
    obtain ⟨s', v, -, hv, hs', hvB⟩ := (jumpPointMeasure_ne_zero_iff hx hm).1 h0
    have hs' : s' = s := hs'
    subst hs'
    have hvB : v.val ∈ B := hvB
    exact h ⟨hv ▸ hvB, by rw [hv]; exact v.2⟩

omit [IsProbabilityMeasure P] in
/-- The law, off `0`, of the jump at `s`. -/
private lemma map_pathJump_restrict (hY : ∀ t, Measurable (Y t)) (hYc : ∀ ω, IsCadlag fun t ↦ Y t ω) (hηm : Measurable η)
    (hη : ∀ᵐ ω ∂P, η ω = jumpMeasure Y ω) {s : ℝ≥0} (hs : 0 < s) :
    (P.map fun ω ↦ pathJump (fun t ↦ Y t ω) s).restrict {0}ᶜ = ((P.bind η).marksOver {s}).map JumpVector.val := by
  have hξ := measurable_pathJump hY hYc hs
  ext B hB
  have hB' : MeasurableSet (B ∩ {0}ᶜ) := hB.inter (measurableSet_singleton 0).compl
  rw [Measure.restrict_apply hB, Measure.map_apply hξ hB', Measure.map_apply JumpVector.measurable_val hB,
    Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ (JumpVector.measurable_val hB),
    Measure.bind_apply ((measurableSet_singleton s).prod (JumpVector.measurable_val hB)) hηm.aemeasurable,
    ← lintegral_indicator_one (hξ hB')]
  refine lintegral_congr_ae ?_
  filter_upwards [hη] with ω hω
  rw [hω, jumpMeasure, jumpPointMeasure_singleton_prod (hYc ω) hs hB]
  rfl

/-- The truncated variance of a random vector is bounded by means for its symmetrization. -/
private lemma unitTruncVariance_le {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) :
    unitTruncVariance ξ P ≤ 4 * ∫⁻ z, truncSq (ξ z.1 - ξ z.2) ∂(P.prod P) + 2 * P {ω | 1 < ‖ξ ω‖} := by
  let A : Set Ω := {ω | ‖ξ ω‖ ≤ 1}
  let L : Set Ω := {ω | 1 < ‖ξ ω‖}
  have hA : MeasurableSet A := measurableSet_le hξ.norm measurable_const
  have hL : MeasurableSet L := measurableSet_lt measurable_const hξ.norm
  let ζ : Ω → EuclideanSpace ℝ (Fin d) := A.indicator ξ
  have hζ : Measurable ζ := hξ.indicator hA
  have hζ1 : ∀ ω, ‖ζ ω‖ ≤ 1 := by
    intro ω
    by_cases h : ω ∈ A
    · simp only [ζ, Set.indicator_of_mem h]
      exact h
    · simp only [ζ, Set.indicator_of_notMem h, norm_zero]
      exact zero_le_one
  have hζi : Integrable ζ P := Integrable.of_bound hζ.aestronglyMeasurable 1 (ae_of_all _ hζ1)
  have hmean : Kallenberg.truncMeanOf ξ P 1 = ∫ ω, ζ ω ∂P := (integral_indicator hA).symm
  have hpt : ∀ ω ω', ‖ζ ω - ζ ω'‖ₑ ^ 2 ≤ 4 * truncSq (ξ ω - ξ ω') + (L.indicator 1 ω + L.indicator 1 ω') := by
    intro ω ω'
    by_cases h : ω ∈ L ∨ ω' ∈ L
    · have h1 : ‖ζ ω - ζ ω'‖ ≤ 1 := by
        have hLA : ∀ w ∈ L, w ∉ A := fun w hw hw' ↦ absurd (show ‖ξ w‖ ≤ 1 from hw') (not_le.2 hw)
        have h0 : ∀ w ∈ L, ζ w = 0 := fun w hw ↦ Set.indicator_of_notMem (hLA w hw) _
        rcases h with h | h
        · rw [h0 _ h, zero_sub, norm_neg]
          exact hζ1 _
        · rw [h0 _ h, sub_zero]
          exact hζ1 _
      have h2 : ‖ζ ω - ζ ω'‖ₑ ^ 2 ≤ 1 := by
        refine pow_le_one₀ bot_le ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.2 h1
      have h3 : (1 : ℝ≥0∞) ≤ L.indicator 1 ω + L.indicator 1 ω' := by
        rcases h with h | h
        · rw [Set.indicator_of_mem h]
          exact le_self_add
        · rw [Set.indicator_of_mem h]
          exact le_add_self
      exact h2.trans (h3.trans le_add_self)
    · push Not at h
      have h1 : ω ∈ A := show ‖ξ ω‖ ≤ 1 from not_lt.1 h.1
      have h2 : ω' ∈ A := show ‖ξ ω'‖ ≤ 1 from not_lt.1 h.2
      have h3 : ‖ξ ω - ξ ω'‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [show ‖ξ ω‖ ≤ 1 from h1, show ‖ξ ω'‖ ≤ 1 from h2])
      simp only [ζ, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      exact (enorm_sq_le_four_mul_truncSq h3).trans le_self_add
  have hcs : ∀ ω, ‖ζ ω - Kallenberg.truncMeanOf ξ P 1‖ₑ ^ 2 ≤ ∫⁻ ω', ‖ζ ω - ζ ω'‖ₑ ^ 2 ∂P := by
    intro ω
    have h1 : ζ ω - Kallenberg.truncMeanOf ξ P 1 = ∫ ω', (ζ ω - ζ ω') ∂P := by
      rw [integral_sub (integrable_const _) hζi, hmean]
      simp
    have hmeas : AEMeasurable (fun ω' ↦ ‖ζ ω - ζ ω'‖ₑ) P := (measurable_const.sub hζ).enorm.aemeasurable
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq P (Real.HolderConjugate.two_two) hmeas
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, one_pow, ENNReal.one_rpow, lintegral_const, measure_univ, ENNReal.rpow_two] at h2
    rw [h1]
    calc ‖∫ ω', (ζ ω - ζ ω') ∂P‖ₑ ^ 2 ≤ ((∫⁻ ω', ‖ζ ω - ζ ω'‖ₑ ^ 2 ∂P) ^ (1 / (2 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ bot_le ((enorm_integral_le_lintegral_enorm _).trans h2) 2
      _ = ∫⁻ ω', ‖ζ ω - ζ ω'‖ₑ ^ 2 ∂P := by
          rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
          norm_num
  have hmT : Measurable fun z : Ω × Ω ↦ truncSq (ξ z.1 - ξ z.2) :=
    continuous_truncSq.measurable.comp ((hξ.comp measurable_fst).sub (hξ.comp measurable_snd))
  have hmL : Measurable (L.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hL
  calc unitTruncVariance ξ P = ∫⁻ ω, ‖ζ ω - Kallenberg.truncMeanOf ξ P 1‖ₑ ^ 2 ∂P := rfl
    _ ≤ ∫⁻ ω, ∫⁻ ω', (4 * truncSq (ξ ω - ξ ω') + (L.indicator 1 ω + L.indicator 1 ω')) ∂P ∂P :=
        lintegral_mono fun ω ↦ (hcs ω).trans (lintegral_mono fun ω' ↦ hpt ω ω')
    _ = ∫⁻ z, (4 * truncSq (ξ z.1 - ξ z.2) + (L.indicator 1 z.1 + L.indicator 1 z.2)) ∂(P.prod P) :=
        (lintegral_prod _ ((hmT.const_mul 4).add ((hmL.comp measurable_fst).add (hmL.comp measurable_snd))).aemeasurable).symm
    _ = 4 * ∫⁻ z, truncSq (ξ z.1 - ξ z.2) ∂(P.prod P) + 2 * P L := by
        have hmL1 : Measurable fun z : Ω × Ω ↦ L.indicator (1 : Ω → ℝ≥0∞) z.1 := hmL.comp measurable_fst
        rw [lintegral_add_left (hmT.const_mul 4), lintegral_const_mul _ hmT, lintegral_add_left hmL1]
        have e1 : ∫⁻ z : Ω × Ω, L.indicator 1 z.1 ∂(P.prod P) = P L := by
          rw [lintegral_prod _ hmL1.aemeasurable]
          simp [lintegral_indicator_one hL]
        have e2 : ∫⁻ z : Ω × Ω, L.indicator 1 z.2 ∂(P.prod P) = P L := by
          have hmL2 : Measurable fun z : Ω × Ω ↦ L.indicator (1 : Ω → ℝ≥0∞) z.2 := hmL.comp measurable_snd
          rw [lintegral_prod _ hmL2.aemeasurable]
          simp [lintegral_indicator_one hL]
        rw [e1, e2, two_mul]

omit [IsProbabilityMeasure P] in
/-- Off the fixed sites, there is almost surely no jump at a given time. -/
private lemma ae_pathJump_eq_zero_of_notMem_fixedSites (hYc : ∀ ω, IsCadlag fun t ↦ Y t ω) (hηm : Measurable η)
    (hη : ∀ᵐ ω ∂P, η ω = jumpMeasure Y ω) {s : ℝ≥0} (hs : 0 < s) (hsD : s ∉ (P.bind η).fixedSites) :
    ∀ᵐ ω ∂P, pathJump (fun t ↦ Y t ω) s = 0 := by
  have hS : MeasurableSet ({s} ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    (measurableSet_singleton s).prod MeasurableSet.univ
  have h0 : P.bind η ({s} ×ˢ Set.univ) = 0 := by simpa [Measure.fixedSites] using hsD
  rw [Measure.bind_apply hS hηm.aemeasurable,
    lintegral_eq_zero_iff (f := fun ω ↦ η ω ({s} ×ˢ Set.univ)) ((Measure.measurable_coe hS).comp hηm)] at h0
  filter_upwards [h0, hη] with ω h1 h2
  by_contra h3
  rw [h2] at h1
  refine (jumpPointMeasure_ne_zero_iff (hYc ω) hS).2 ⟨s, ⟨_, h3⟩, hs, rfl, rfl, trivial⟩ h1

/-- Off the fixed sites, the sum of the truncated squares of the jumps of `Y` has a finite mean. -/
private lemma lintegral_tsum_truncSq_lt_top (hYc : ∀ ω, IsCadlag fun t ↦ Y t ω) (hηm : Measurable η)
    (hη : ∀ᵐ ω ∂P, η ω = jumpMeasure Y ω) {N : ℕ} {Φ : Ω × Ω → ℝ≥0∞} (hΦ : Measurable Φ)
    (hΦi : ∫⁻ z, Φ z ∂(P.prod P) < ∞) (hle : ∀ z, ∑' s : Set.Ioc (0 : ℝ≥0) N,
      truncSq (pathJump (fun t ↦ Y t z.1) s - pathJump (fun t ↦ Y t z.2) s) ≤ Φ z) :
    ∫⁻ ω, ∑' s : ↥(Set.Ioc (0 : ℝ≥0) N \ (P.bind η).fixedSites), truncSq (pathJump (fun t ↦ Y t ω) s) ∂P < ∞ := by
  refine lt_of_le_of_lt ?_ hΦi
  rw [lintegral_prod _ hΦ.aemeasurable]
  refine lintegral_mono fun ω ↦ ?_
  have hc : ({s : ℝ≥0 | pathJump (fun t ↦ Y t ω) s ≠ 0} \ (P.bind η).fixedSites).Countable :=
    (countable_setOf_pathJump_ne_zero (hYc ω)).mono Set.sdiff_subset
  have h1 : ∀ᵐ ω' ∂P, ∀ s ∈ ({s : ℝ≥0 | pathJump (fun t ↦ Y t ω) s ≠ 0} \ (P.bind η).fixedSites),
      pathJump (fun t ↦ Y t ω') s = 0 := by
    refine (ae_ball_iff hc).2 fun s hs ↦ ae_pathJump_eq_zero_of_notMem_fixedSites hYc hηm hη ?_ hs.2
    exact pos_iff_ne_zero.2 fun h ↦ hs.1 (by rw [h]; exact pathJump_zero_eq _)
  calc ∑' s : ↥(Set.Ioc (0 : ℝ≥0) N \ (P.bind η).fixedSites), truncSq (pathJump (fun t ↦ Y t ω) s)
      = ∫⁻ _, ∑' s : ↥(Set.Ioc (0 : ℝ≥0) N \ (P.bind η).fixedSites), truncSq (pathJump (fun t ↦ Y t ω) s) ∂P := by simp
    _ ≤ ∫⁻ ω', Φ (ω, ω') ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [h1] with ω' hω'
      refine le_trans (le_trans (ENNReal.tsum_le_tsum fun s ↦ ?_) (ENNReal.tsum_mono_subtype (fun s : ℝ≥0 ↦
        truncSq (pathJump (fun t ↦ Y t ω) s - pathJump (fun t ↦ Y t ω') s)) Set.sdiff_subset)) (hle (ω, ω'))
      by_cases h : pathJump (fun t ↦ Y t ω) s = 0
      · rw [h, truncSq_zero]
        exact bot_le
      · rw [hω' s ⟨h, s.2.2⟩, sub_zero]

/-- Step for [kallenberg2021], Theorem 16.3: the intensity of the jumps of a process with
independent increments and right-continuous paths with left limits satisfies the conditions of
`Measure.IsJumpIntensity`. -/
theorem isJumpIntensity_bind_jumpMeasure (hY : ∀ t, Measurable (Y t)) (hYc : ∀ ω, IsCadlag fun t ↦ Y t ω)
    (hind : HasIndepIncrements Y P) (hηP : IsExtendedPoissonProcess η P) (hη : ∀ᵐ ω ∂P, η ω = jumpMeasure Y ω) :
    (P.bind η).IsJumpIntensity := by
  let E := EuclideanSpace ℝ (Fin d)
  have hηm : Measurable η := hηP.isMarkedPointProcess.measurable
  let D := (P.bind η).fixedSites
  have hD : D.Countable := Kallenberg.Internal.PointProcesses.countable_fixedSites
    hηP.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure
  have hbf : (P.bind η).IsBoundedlyFinite :=
    (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hηP).1
  refine ⟨?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hS : MeasurableSet ({0} ×ˢ (Set.univ : Set (JumpVector E)) : Set (ℝ≥0 × JumpVector E)) :=
      (measurableSet_singleton _).prod MeasurableSet.univ
    rw [Measure.bind_apply hS hηm.aemeasurable,
      lintegral_eq_zero_iff (f := fun ω ↦ η ω ({0} ×ˢ Set.univ)) ((Measure.measurable_coe hS).comp hηm)]
    filter_upwards [hη] with ω hω
    rw [hω]
    exact jumpPointMeasure_zero_prod (hYc ω)
  · obtain ⟨N, hN⟩ := exists_nat_ge t
    obtain ⟨Φ, hΦ, hΦi, hle⟩ := exists_bound_tsum_truncSq hY hYc hind N
    refine lt_of_le_of_lt ?_ (lintegral_tsum_truncSq_lt_top hYc hηm hη hΦ hΦi hle)
    have hA : MeasurableSet ((Set.Ioc 0 t \ D) ×ˢ (Set.univ : Set (JumpVector E))) :=
      (measurableSet_Ioc.diff hD.measurableSet).prod MeasurableSet.univ
    have hf : Measurable fun p : ℝ≥0 × JumpVector E ↦ min (‖p.2.val‖ₑ ^ 2) 1 :=
      ((JumpVector.measurable_val.comp measurable_snd).enorm.pow_const 2).min measurable_const
    rw [← lintegral_indicator hA, Measure.lintegral_bind hηm.aemeasurable (hf.indicator hA).aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hη] with ω hω
    rw [hω, jumpMeasure, lintegral_jumpPointMeasure (hf.indicator hA)]
    calc _ ≤ ∑' s : {s : ℝ≥0 // 0 < s ∧ pathJump (fun t ↦ Y t ω) s ≠ 0},
            (Set.Ioc (0 : ℝ≥0) N \ D).indicator (fun s ↦ truncSq (pathJump (fun t ↦ Y t ω) s)) s := by
          refine ENNReal.tsum_le_tsum fun s ↦ ?_
          by_cases h : (s : ℝ≥0) ∈ Set.Ioc 0 t \ D
          · have hmem : ((s : ℝ≥0), (⟨pathJump (fun t ↦ Y t ω) s, s.2.2⟩ : JumpVector E)) ∈
                (Set.Ioc 0 t \ D) ×ˢ (Set.univ : Set (JumpVector E)) := ⟨h, trivial⟩
            refine (le_of_eq (Set.indicator_of_mem hmem _)).trans ?_
            rw [Set.indicator_of_mem (show (s : ℝ≥0) ∈ Set.Ioc (0 : ℝ≥0) N \ D from ⟨⟨h.1.1, h.1.2.trans hN⟩, h.2⟩)]
            exact min_enorm_sq_le_truncSq _
          · rw [Set.indicator_of_notMem fun h' ↦ h h'.1]
            exact bot_le
      _ ≤ ∑' s : ℝ≥0, (Set.Ioc (0 : ℝ≥0) N \ D).indicator (fun s ↦ truncSq (pathJump (fun t ↦ Y t ω) s)) s :=
          ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
      _ = _ := (tsum_subtype _ _).symm
  · obtain ⟨N, hN⟩ := exists_nat_ge t
    obtain ⟨Φ, hΦ, hΦi, hle⟩ := exists_bound_tsum_truncSq hY hYc hind N
    let T : Set ℝ≥0 := D ∩ Set.Ioc 0 t
    have hT : T.Countable := hD.mono Set.inter_subset_left
    have : Countable T := hT.to_subtype
    let ξ : ℝ≥0 → Ω → E := fun s ω ↦ pathJump (fun t ↦ Y t ω) s
    have hξ : ∀ s : T, Measurable (ξ s) := fun s ↦ measurable_pathJump hY hYc s.2.2.1
    let B : Set E := {x | 1 < ‖x‖}
    have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_norm
    have hB0 : B ∩ {0}ᶜ = B := by
      refine Set.inter_eq_left.2 fun x hx h0 ↦ ?_
      have hx : 1 < ‖x‖ := hx
      rw [Set.mem_singleton_iff.1 h0, norm_zero] at hx
      linarith
    have hlaw : ∀ s : T, P {ω | 1 < ‖ξ s ω‖} = P.bind η ({(s : ℝ≥0)} ×ˢ (JumpVector.val ⁻¹' B)) := by
      intro s
      have h : (P.map (ξ s)).restrict {0}ᶜ B = (((P.bind η).marksOver {(s : ℝ≥0)}).map JumpVector.val) B := by
        rw [← map_pathJump_restrict hY hYc hηm hη s.2.2.1]
      rw [Measure.restrict_apply hB, hB0, Measure.map_apply (hξ s) hB, Measure.map_apply JumpVector.measurable_val hB,
        Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ (JumpVector.measurable_val hB)] at h
      exact h
    have hspread : ∀ s : T, (P.bind η).siteSpread s ≤
        4 * ∫⁻ z, truncSq (ξ s z.1 - ξ s z.2) ∂(P.prod P) + 3 * P.bind η ({(s : ℝ≥0)} ×ˢ (JumpVector.val ⁻¹' B)) := by
      intro s
      rw [(siteMean_and_siteSpread_of_law_off_zero (hξ s) (map_pathJump_restrict hY hYc hηm hη s.2.2.1)).2, ← hlaw s]
      refine (add_le_add_left (unitTruncVariance_le (hξ s)) _).trans (le_of_eq ?_)
      ring
    refine (ENNReal.tsum_le_tsum hspread).trans_lt ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) ?_, ENNReal.mul_lt_top (by simp) ?_⟩
    · have hm : ∀ s : T, Measurable fun z : Ω × Ω ↦ truncSq (ξ s z.1 - ξ s z.2) := fun s ↦
        continuous_truncSq.measurable.comp (((hξ s).comp measurable_fst).sub ((hξ s).comp measurable_snd))
      rw [← lintegral_tsum fun s : T ↦ (hm s).aemeasurable]
      refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) hΦi
      exact (ENNReal.tsum_mono_subtype (fun s : ℝ≥0 ↦ truncSq (ξ s z.1 - ξ s z.2))
        (show T ⊆ Set.Ioc (0 : ℝ≥0) N from fun s hs ↦ ⟨hs.2.1, hs.2.2.trans hN⟩)).trans (hle z)
    · have hbd : Bornology.IsBounded (Set.Ioc (0 : ℝ≥0) t ×ˢ (JumpVector.val ⁻¹' B : Set (JumpVector E))) := by
        refine (Metric.isBounded_Ioc _ _).prod ?_
        rw [JumpVector_isBounded_iff]
        exact ⟨1, one_pos, fun x hx ↦ le_of_lt hx⟩
      refine lt_of_le_of_lt ?_ (hbf.measure_lt_top_of_isBounded hbd)
      rw [← measure_iUnion]
      · refine measure_mono (Set.iUnion_subset fun s ↦ Set.prod_mono_left ?_)
        exact Set.singleton_subset_iff.2 s.2.2
      · intro s s' hss
        refine Set.disjoint_left.2 fun p hp hp' ↦ hss (Subtype.ext ?_)
        exact (show p.1 = s from hp.1).symm.trans (show p.1 = s' from hp'.1)
      · exact fun s ↦ (measurableSet_singleton _).prod (JumpVector.measurable_val hB)

end Intensity

/-! ### Independence of the paths on disjoint intervals -/

section Intervals

/-- A finite set of times is contained in the range of a non-decreasing sequence that starts at `0`.
-/
private lemma exists_monotone_seq (I : Finset ℝ≥0) :
    ∃ (M : ℕ) (v : ℕ → ℝ≥0), 0 < M ∧ Monotone v ∧ v 0 = 0 ∧ ∀ u ∈ I, ∃ i < M, v i = u := by
  classical
  let K : Finset ℝ≥0 := insert 0 I
  obtain ⟨n, hn⟩ : ∃ n, K.card = n + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨0, Finset.mem_insert_self _ _⟩)
  let e := K.orderEmbOfFin hn
  have hr : ∀ u ∈ K, ∃ i : Fin (n + 1), e i = u := fun u hu ↦ by
    have : u ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hu
    exact this
  refine ⟨n + 1, fun k ↦ e ⟨min k n, by omega⟩, Nat.succ_pos _, fun a b hab ↦ ?_, ?_, fun u hu ↦ ?_⟩
  · exact e.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))
  · obtain ⟨i, hi⟩ := hr 0 (Finset.mem_insert_self _ _)
    refine le_antisymm ?_ bot_le
    rw [← hi]
    exact e.monotone (Fin.mk_le_mk.2 (by simp))
  · obtain ⟨i, hi⟩ := hr u (Finset.mem_insert_of_mem hu)
    refine ⟨i, i.2, ?_⟩
    rw [← hi]
    exact congrArg e (Fin.ext (min_eq_left (Nat.lt_succ_iff.1 i.2)))

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {X : ℝ≥0 → Ω → E}

/-- The path of a process on the interval `[t k, t (k + 1)]`, started at `0`. -/
private def intervalPath (X : ℝ≥0 → Ω → E) (t : ℕ → ℝ≥0) (k : ℕ) (ω : Ω) (u : ℝ≥0) : E :=
  X (min (max u (t k)) (t (k + 1))) ω - X (t k) ω

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma measurable_intervalPath_apply [MeasurableSub₂ E] (hX : ∀ t, Measurable (X t)) (t : ℕ → ℝ≥0) (k : ℕ) (u : ℝ≥0) :
    Measurable fun ω ↦ intervalPath X t k ω u := (hX _).sub (hX _)

/-- The paths of a process with independent increments on the intervals of a partition are
independent. -/
private lemma iIndepFun_intervalPath (hX : ∀ t, Measurable (X t)) (hind : HasIndepIncrements X P) {t : ℕ → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun k ω ↦ intervalPath X t k ω) P := by
  classical
  have hpm := measurable_intervalPath_apply hX t
  let G : ℕ → Finset ℝ≥0 → MeasurableSpace Ω := fun k I ↦
    ⨆ u ∈ I, MeasurableSpace.comap (fun ω ↦ intervalPath X t k ω u) inferInstance
  have hG : iIndep (fun k ↦ ⨆ I, G k I) P := by
    refine iIndep_iSup_of_monotone (fun k I J hIJ ↦ biSup_mono hIJ) (fun k I ↦ iSup₂_le fun u _ ↦ (hpm k u).comap_le) fun I ↦ ?_
    obtain ⟨M, v, hM, hv, hv0, hI⟩ := exists_monotone_seq I
    let r : ℕ → ℝ≥0 := fun j ↦ min (max (v (j % M)) (t (j / M))) (t (j / M + 1))
    have hr0 : ∀ k, r (k * M) = t k := by
      intro k
      simp only [r, Nat.mul_mod_left, Nat.mul_div_cancel _ hM, hv0]
      rw [max_eq_right (show (0 : ℝ≥0) ≤ t k from bot_le), min_eq_left (ht (Nat.le_succ k))]
    have hri : ∀ k i, i < M → r (k * M + i) = min (max (v i) (t k)) (t (k + 1)) := by
      intro k i hi
      have h1 : (k * M + i) % M = i := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      have h2 : (k * M + i) / M = k := by
        rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hi, add_zero]
      simp only [r, h1, h2]
    have hr : Monotone r := by
      refine monotone_nat_of_le_succ fun j ↦ ?_
      have hj : j = j / M * M + j % M := by rw [mul_comm]; exact (Nat.div_add_mod j M).symm
      have hlt : j % M < M := Nat.mod_lt _ hM
      by_cases h : j % M + 1 < M
      · have h1 : j + 1 = j / M * M + (j % M + 1) := by omega
        rw [h1, hri _ _ h]
        conv_lhs => rw [hj, hri _ _ hlt]
        exact min_le_min_right _ (max_le_max_right _ (hv (Nat.le_succ _)))
      · have h1 : j + 1 = (j / M + 1) * M := by
          rw [Nat.succ_mul]
          omega
        rw [h1, hr0]
        exact min_le_right _ _
    have h := hind.nat hr
    rw [iIndepFun_iff_iIndep] at h
    have hle : ∀ j, MeasurableSpace.comap (fun ω ↦ X (r (j + 1)) ω - X (r j) ω) inferInstance ≤ m := fun j ↦
      ((hX _).sub (hX _)).comap_le
    refine iIndep_of_iIndep_of_le (iIndep.biSup_of_pairwiseDisjoint h hle (fun k ↦ {j : ℕ | j / M = k})
      fun k l hkl ↦ Set.disjoint_left.2 fun j hj hj' ↦ hkl ((show j / M = k from hj).symm.trans hj')) fun k ↦ ?_
    refine iSup₂_le fun u hu ↦ ?_
    obtain ⟨i, hi, rfl⟩ := hI u hu
    rw [← measurable_iff_comap_le]
    let H : MeasurableSpace Ω := ⨆ j ∈ {j : ℕ | j / M = k},
      MeasurableSpace.comap (fun ω ↦ X (r (j + 1)) ω - X (r j) ω) inferInstance
    have key : ∀ i < M, Measurable[H] fun ω ↦ X (r (k * M + i)) ω - X (r (k * M)) ω := by
      intro i
      induction i with
      | zero =>
        intro _
        simp only [add_zero, sub_self]
        exact measurable_const
      | succ i ih =>
        intro hi
        have hj : (k * M + i) / M = k := by
          rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega), add_zero]
        have h1 : Measurable[H] fun ω ↦ X (r (k * M + i + 1)) ω - X (r (k * M + i)) ω := by
          rw [measurable_iff_comap_le]
          exact le_iSup₂_of_le (f := fun (j : ℕ) (_ : j ∈ {j : ℕ | j / M = k}) ↦ MeasurableSpace.comap
            (fun ω ↦ X (r (j + 1)) ω - X (r j) ω) inferInstance) (k * M + i) hj le_rfl
        have h2 := Measurable.fun_add h1 (ih (by omega))
        convert h2 using 2 with ω
        exact (sub_add_sub_cancel _ _ _).symm
    have h3 := key i hi
    rw [hri k i hi, hr0] at h3
    exact h3
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le hG fun k ↦ ?_
  rw [← measurable_iff_comap_le]
  refine @Measurable.of_eval _ _ _ (_) _ _ fun u ↦ ?_
  rw [measurable_iff_comap_le]
  refine le_trans ?_ (le_iSup (G k) {u})
  exact le_iSup₂_of_le (f := fun (u' : ℝ≥0) (_ : u' ∈ ({u} : Finset ℝ≥0)) ↦ MeasurableSpace.comap
    (fun ω ↦ intervalPath X t k ω u') inferInstance) u (Finset.mem_singleton_self u) le_rfl

/-- Step for [kallenberg2021], Theorem 16.3: for a process with independent increments and
right-continuous paths with left limits, the pairs formed by an increment and by the jumps in the
same interval are independent, for the intervals of a partition. -/
theorem iIndepFun_increment_prodMk_restrict_jumpMeasure [CompleteSpace E] (hX : ∀ t, Measurable (X t))
    (hXc : ∀ ω, IsCadlag fun t ↦ X t ω) (hind : HasIndepIncrements X P) {η : Ω → Measure (ℝ≥0 × JumpVector E)}
    (hη : ∀ᵐ ω ∂P, η ω = jumpMeasure X ω) {t : ℕ → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun k ω ↦ (X (t (k + 1)) ω - X (t k) ω, (η ω).restrict (Set.Ioc (t k) (t (k + 1)) ×ˢ Set.univ))) P := by
  obtain ⟨J, hJm, -, hJc, -⟩ := exists_measurable_jumpFunctional E
  have h := (iIndepFun_intervalPath hX hind ht).comp (fun k x ↦ (x (t (k + 1)), J x))
    fun k ↦ (measurable_pi_apply _).prodMk hJm
  refine (iIndepFun_congr fun k ↦ ?_).1 h
  filter_upwards [hη] with ω hω
  have h1 : J (intervalPath X t k ω) = (η ω).restrict (Set.Ioc (t k) (t (k + 1)) ×ˢ Set.univ) := by
    rw [hω, jumpMeasure, jumpPointMeasure_restrict_Ioc (hXc ω)]
    exact hJc _ (isCadlag_clamp_sub (hXc ω) _ _)
  have h2 : intervalPath X t k ω (t (k + 1)) = X (t (k + 1)) ω - X (t k) ω := by
    unfold intervalPath
    rw [max_eq_left (ht (Nat.le_succ k)), min_self]
  exact Prod.ext h2 h1

end Intervals

/-! ### The process of the large jumps -/

section LargePart

variable {d : ℕ}

/-- The jump vectors of norm larger than `r`. -/
private def farJumps (d : ℕ) (r : ℝ) : Set (JumpVector (EuclideanSpace ℝ (Fin d))) := {v | r < ‖v.val‖}

private lemma measurableSet_farJumps (r : ℝ) : MeasurableSet (farJumps d r) :=
  measurableSet_lt measurable_const JumpVector.measurable_val.norm

/-- The sum of the jumps of norm larger than `r` at the times in `(0, t]`. -/
private noncomputable def largePart (ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (r : ℝ) (t : ℝ≥0) :
    EuclideanSpace ℝ (Fin d) := ∫ p in Set.Ioc 0 t ×ˢ farJumps d r, p.2.val ∂ρ

private lemma measurable_largePart (r : ℝ) (t : ℝ≥0) :
    Measurable fun ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) ↦ largePart ρ r t :=
  Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure measurable_jump_val
    (measurableSet_Ioc.prod (measurableSet_farJumps r))

variable {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}

/-- If the only jump of norm larger than `r` in `(s, t]` can be at `t`, then the sum of the large
jumps in `(s, t]` is this jump. -/
private lemma setIntegral_mark_eq (hx : IsCadlag x) {r : ℝ} {s t : ℝ≥0} (hst : s < t)
    (h : ∀ u ∈ Set.Ioo s t, ‖pathJump x u‖ ≤ r) :
    IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val) (Set.Ioc s t ×ˢ farJumps d r) (jumpPointMeasure x) ∧
    ∫ p in Set.Ioc s t ×ˢ farJumps d r, p.2.val ∂jumpPointMeasure x = {v | r < ‖v‖}.indicator id (pathJump x t) := by
  have hS : MeasurableSet (Set.Ioc s t ×ˢ farJumps d r) := measurableSet_Ioc.prod (measurableSet_farJumps r)
  have ht : 0 < t := bot_le.trans_lt hst
  by_cases hr : r < ‖pathJump x t‖ ∧ pathJump x t ≠ 0
  · let v : JumpVector (EuclideanSpace ℝ (Fin d)) := ⟨pathJump x t, hr.2⟩
    have hv : (t, v) ∈ Set.Ioc s t ×ˢ farJumps d r := ⟨⟨hst, le_rfl⟩, hr.1⟩
    have h1 : jumpPointMeasure x {(t, v)} = 1 := (jumpPointMeasure_singleton hx (t, v)).trans (ite_eq_left ⟨ht, rfl⟩)
    have hae : (Set.Ioc s t ×ˢ farJumps d r : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) =ᵐ[jumpPointMeasure x]
        ({(t, v)} : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) := by
      refine EventuallyLE.antisymm (ae_le_set.2 ?_) (Eventually.of_forall (Set.singleton_subset_iff.2 hv))
      by_contra h0
      obtain ⟨u, w, -, hw, hu, hne⟩ := (jumpPointMeasure_ne_zero_iff hx (hS.diff (measurableSet_singleton _))).1 h0
      have hu1 : u ∈ Set.Ioc s t := hu.1
      have hu2 : r < ‖w.val‖ := hu.2
      rcases hu1.2.eq_or_lt with rfl | hlt
      · exact hne (Prod.ext rfl (Subtype.ext hw.symm))
      · have := h u ⟨hu1.1, hlt⟩
        rw [hw] at this
        linarith
    constructor
    · rw [integrableOn_congr_set_ae hae]
      exact integrableOn_singleton (by finiteness) (by rw [h1]; exact ENNReal.one_lt_top)
    · rw [setIntegral_congr_set hae, integral_singleton, measureReal_def, h1, ENNReal.toReal_one, one_smul,
        Set.indicator_of_mem (show pathJump x t ∈ {v | r < ‖v‖} from hr.1)]
      rfl
  · have h0 : jumpPointMeasure x (Set.Ioc s t ×ˢ farJumps d r) = 0 := by
      by_contra h0
      obtain ⟨u, w, -, hw, hu1, hu2⟩ := (jumpPointMeasure_ne_zero_iff hx hS).1 h0
      have hu1 : u ∈ Set.Ioc s t := hu1
      have hu2 : r < ‖w.val‖ := hu2
      rcases hu1.2.eq_or_lt with rfl | hlt
      · exact hr ⟨by rw [hw]; exact hu2, by rw [hw]; exact w.2⟩
      · have := h u ⟨hu1.1, hlt⟩
        rw [hw] at this
        linarith
    refine ⟨by rw [IntegrableOn, Measure.restrict_eq_zero.2 h0]; exact integrable_zero_measure, ?_⟩
    rw [setIntegral_measure_zero _ h0]
    by_cases h2 : r < ‖pathJump x t‖
    · have h3 : pathJump x t = 0 := by
        by_contra h3
        exact hr ⟨h2, h3⟩
      rw [Set.indicator_of_mem (show pathJump x t ∈ {v | r < ‖v‖} from h2), h3]
      rfl
    · rw [Set.indicator_of_notMem (show pathJump x t ∉ {v | r < ‖v‖} from h2)]

private lemma integrableOn_mark (hx : IsCadlag x) {r : ℝ} (hr : 0 < r) (s t : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val) (Set.Ioc s t ×ˢ farJumps d r)
      (jumpPointMeasure x) := by
  have hS : MeasurableSet (Set.Ioc s t ×ˢ farJumps d r) := measurableSet_Ioc.prod (measurableSet_farJumps r)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ u ≤ t, ‖pathJump x u‖ ≤ C := by
    have hfin := (finite_setOf_le_norm_pathJump hx t one_pos).image fun u ↦ ‖pathJump x u‖
    obtain ⟨C, hC⟩ := hfin.bddAbove
    refine ⟨max C 1, fun u hu ↦ ?_⟩
    rcases le_total 1 ‖pathJump x u‖ with h | h
    · exact (hC ⟨u, ⟨hu, h⟩, rfl⟩).trans (le_max_left _ _)
    · exact h.trans (le_max_right _ _)
  have hb : Bornology.IsBounded (Set.Ioc s t ×ˢ farJumps d r) := by
    refine (Metric.isBounded_Ioc _ _).prod ?_
    rw [JumpVector_isBounded_iff]
    exact ⟨r, hr, fun v hv ↦ le_of_lt hv⟩
  have hfin := (isBoundedlyFinite_jumpPointMeasure hx).measure_lt_top_of_isBounded hb
  refine IntegrableOn.of_bound hfin measurable_jump_val.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' hS]
  have hm : MeasurableSet {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p ∈ Set.Ioc s t ×ˢ farJumps d r ∧ C < ‖p.2.val‖} :=
    hS.inter (measurableSet_lt measurable_const measurable_jump_val.norm)
  have h0 : jumpPointMeasure x {p | p ∈ Set.Ioc s t ×ˢ farJumps d r ∧ C < ‖p.2.val‖} = 0 := by
    by_contra h0
    obtain ⟨u, w, -, hw, hu, hlt⟩ := (jumpPointMeasure_ne_zero_iff hx hm).1 h0
    have h1 := hC u hu.1.2
    rw [hw] at h1
    exact absurd hlt (not_lt.2 h1)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp hpS
  by_contra hlt
  exact hp ⟨hpS, not_le.1 hlt⟩

private lemma largePart_sub (hx : IsCadlag x) {r : ℝ} (hr : 0 < r) {s t : ℝ≥0} (hst : s ≤ t) :
    largePart (jumpPointMeasure x) r t - largePart (jumpPointMeasure x) r s =
      ∫ p in Set.Ioc s t ×ˢ farJumps d r, p.2.val ∂jumpPointMeasure x := by
  have h1 : (Set.Ioc 0 t ×ˢ farJumps d r : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) =
      Set.Ioc 0 s ×ˢ farJumps d r ∪ Set.Ioc s t ×ˢ farJumps d r := by
    rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ s from bot_le) hst]
  unfold largePart
  rw [h1, setIntegral_union ?_ (measurableSet_Ioc.prod (measurableSet_farJumps r)) (integrableOn_mark hx hr _ _)
    (integrableOn_mark hx hr _ _), add_sub_cancel_left]
  exact Set.disjoint_left.2 fun p hp hp' ↦ absurd hp'.1.1 (not_lt.2 hp.1.2)

private lemma largePart_path (hx : IsCadlag x) {r : ℝ} (hr : 0 < r) :
    IsPureJumpPath (largePart (jumpPointMeasure x) r) ∧
      ∀ t, 0 < t → pathJump (largePart (jumpPointMeasure x) r) t = {v | r < ‖v‖}.indicator id (pathJump x t) := by
  have hsmall : ∀ t : ℝ≥0, ∀ᶠ u in 𝓝[≠] t, ‖pathJump x u‖ < r := fun t ↦
    (tendsto_pathJump_nhdsNE hx t).norm.eventually (eventually_lt_nhds (by simpa using hr))
  have hleft : ∀ t : ℝ≥0, 0 < t → ∀ᶠ s in 𝓝[<] t, largePart (jumpPointMeasure x) r s =
      largePart (jumpPointMeasure x) r t - {v | r < ‖v‖}.indicator id (pathJump x t) := by
    intro t ht
    obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).1 (nhdsLT_le_nhdsNE t (hsmall t))
    filter_upwards [Ioo_mem_nhdsLT ha] with s hs
    rw [← (setIntegral_mark_eq hx hs.2 fun u hu ↦ le_of_lt (hsub ⟨hs.1.trans hu.1, hu.2⟩)).2, ← largePart_sub hx hr hs.2.le]
    abel
  refine ⟨⟨fun t ↦ ?_, fun t ↦ ?_⟩, fun t ht ↦ ?_⟩
  · obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (nhdsGT_le_nhdsNE t (hsmall t))
    filter_upwards [Ioo_mem_nhdsGT hb] with s hs
    have h1 := (setIntegral_mark_eq hx hs.1 fun u hu ↦ le_of_lt (hsub ⟨hu.1, hu.2.trans hs.2⟩)).2
    have h2 : pathJump x s ∉ {v | r < ‖v‖} := fun h ↦ lt_asymm (show r < ‖pathJump x s‖ from h) (hsub hs)
    rw [← largePart_sub hx hr hs.1.le, Set.indicator_of_notMem h2] at h1
    exact sub_eq_zero.1 h1
  · rcases eq_or_ne t 0 with rfl | ht
    · exact ⟨0, by simp⟩
    · exact ⟨_, hleft t (pos_iff_ne_zero.2 ht)⟩
  · have := nhdsLT_neBot_of_pos ht
    rw [pathJump, leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ((hleft t ht).mono fun _ h ↦ h.symm)), sub_sub_cancel]

/-- The jumps of the process of the large jumps are the large jumps. -/
private lemma jumpPointMeasure_largePart (hx : IsCadlag x) {r : ℝ} (hr : 0 < r) :
    jumpPointMeasure (largePart (jumpPointMeasure x) r) = (jumpPointMeasure x).restrict (Set.univ ×ˢ farJumps d r) := by
  classical
  have hS : MeasurableSet (Set.univ ×ˢ farJumps d r : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :=
    MeasurableSet.univ.prod (measurableSet_farJumps r)
  have hL := largePart_path hx hr
  have hLc := isCadlag_of_isPureJumpPath hL.1
  refine eq_of_isPointMeasure_of_singleton (isPointMeasure_jumpPointMeasure hLc)
    (isPointMeasure_restrict (isPointMeasure_jumpPointMeasure hx) hS) fun p ↦ ?_
  rw [Measure.restrict_apply (measurableSet_singleton p), jumpPointMeasure_singleton hLc]
  by_cases hp : r < ‖p.2.val‖
  · have hpS : p ∈ (Set.univ ×ˢ farJumps d r : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) := ⟨trivial, hp⟩
    rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hpS), jumpPointMeasure_singleton hx]
    have hiff : (0 < p.1 ∧ pathJump (largePart (jumpPointMeasure x) r) p.1 = p.2.val) ↔ (0 < p.1 ∧ pathJump x p.1 = p.2.val) := by
      refine and_congr_right fun h0 ↦ ?_
      rw [hL.2 _ h0]
      by_cases h1 : r < ‖pathJump x p.1‖
      · rw [Set.indicator_of_mem (show pathJump x p.1 ∈ {v | r < ‖v‖} from h1)]
        rfl
      · rw [Set.indicator_of_notMem (show pathJump x p.1 ∉ {v | r < ‖v‖} from h1)]
        exact ⟨fun h ↦ absurd h.symm p.2.2, fun h ↦ absurd (h ▸ hp) h1⟩
    by_cases h : 0 < p.1 ∧ pathJump x p.1 = p.2.val
    · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hiff.1 h')]
  · have h2 : ({p} ∩ Set.univ ×ˢ farJumps d r : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) = ∅ :=
      Set.eq_empty_of_forall_notMem fun q hq ↦ hp (by
        have h3 : r < ‖q.2.val‖ := hq.2.2
        rwa [show q = p from hq.1] at h3)
    rw [h2, measure_empty]
    refine ite_eq_right ?_
    rintro ⟨h0, h1⟩
    rw [hL.2 _ h0] at h1
    by_cases h3 : r < ‖pathJump x p.1‖
    · rw [Set.indicator_of_mem (show pathJump x p.1 ∈ {v | r < ‖v‖} from h3)] at h1
      exact absurd ((show pathJump x p.1 = p.2.val from h1) ▸ h3) hp
    · rw [Set.indicator_of_notMem (show pathJump x p.1 ∉ {v | r < ‖v‖} from h3)] at h1
      exact absurd h1.symm p.2.2

end LargePart

/-! ### The decomposition -/

section Decomposition

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

/-- A process with continuous paths that has, jointly with the jumps of `Y`, independent increments,
is independent of the jumps of `Y` of norm larger than `r`. -/
private lemma indepFun_restrict_farJumps (hYc : ∀ ω, IsCadlag fun t ↦ Y t ω) (hηm : Measurable η)
    (hη : ∀ᵐ ω ∂P, η ω = jumpMeasure Y ω) {G : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hG : ∀ t, Measurable (G t))
    (hGc : ∀ᵐ ω ∂P, Continuous fun t ↦ G t ω) (hG0 : ∀ᵐ ω ∂P, G 0 ω = 0)
    (hpair : ∀ t : ℕ → ℝ≥0, Monotone t →
      iIndepFun (fun k ω ↦ (G (t (k + 1)) ω - G (t k) ω, (η ω).restrict (Set.Ioc (t k) (t (k + 1)) ×ˢ Set.univ))) P)
    {r : ℝ} (hr : 0 < r) :
    IndepFun (fun ω t ↦ G t ω) (fun ω ↦ (η ω).restrict (Set.univ ×ˢ farJumps d r)) P := by
  let L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ largePart (η ω) r t
  have hLm : ∀ t, Measurable (L t) := fun t ↦ (measurable_largePart r t).comp hηm
  have hS : MeasurableSet (Set.univ ×ˢ farJumps d r : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :=
    MeasurableSet.univ.prod (measurableSet_farJumps r)
  have hind : HasIndepIncrements (fun t ω ↦ (G t ω, L t ω)) P := by
    rw [hasIndepIncrements_iff_nat]
    intro t ht
    let H : EuclideanSpace ℝ (Fin d) × Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun q ↦ (q.1, ∫ p in Set.univ ×ˢ farJumps d r, p.2.val ∂q.2)
    have hH : Measurable H := measurable_fst.prodMk
      ((Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure measurable_jump_val hS).comp measurable_snd)
    refine (iIndepFun_congr fun k ↦ ?_).1 ((hpair t ht).comp (fun _ ↦ H) fun _ ↦ hH)
    filter_upwards [hη] with ω hω
    refine Prod.ext rfl ?_
    change ∫ p in Set.univ ×ˢ farJumps d r, p.2.val ∂((η ω).restrict (Set.Ioc (t k) (t (k + 1)) ×ˢ Set.univ)) =
      largePart (η ω) r (t (k + 1)) - largePart (η ω) r (t k)
    rw [hω, jumpMeasure, largePart_sub (hYc ω) hr (ht (Nat.le_succ k)), Measure.restrict_restrict hS, Set.prod_inter_prod,
      Set.univ_inter, Set.inter_univ]
  have hLpath : ∀ᵐ ω ∂P, IsPureJumpPath (fun t ↦ L t ω) ∧
      jumpPointMeasure (fun t ↦ L t ω) = (η ω).restrict (Set.univ ×ˢ farJumps d r) := by
    filter_upwards [hη] with ω hω
    have h1 : (fun t ↦ L t ω) = largePart (jumpPointMeasure fun t ↦ Y t ω) r := by
      funext t
      simp only [L]
      rw [hω, jumpMeasure]
    rw [h1, hω, jumpMeasure]
    exact ⟨(largePart_path (hYc ω) hr).1, jumpPointMeasure_largePart (hYc ω) hr⟩
  have hGjump : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ G s ω) t = 0 := by
    filter_upwards [hGc] with ω hω t
    rcases eq_or_ne t 0 with rfl | ht
    · exact pathJump_zero_eq _
    · have := nhdsLT_neBot_of_pos (pos_iff_ne_zero.2 ht)
      have hlim : Tendsto (fun s ↦ G s ω) (𝓝[<] t) (𝓝 (G t ω)) := hω.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [pathJump, leftLim_eq_of_tendsto hlim, sub_self]
  have hL0 : ∀ᵐ ω ∂P, L 0 ω = 0 := by
    refine ae_of_all _ fun ω ↦ ?_
    simp only [L, largePart]
    rw [Set.Ioc_self, Set.empty_prod, setIntegral_empty]
  have h := (indepFun_iff_of_pathJump_eq_zero_or (fun t ↦ (hG t).aemeasurable) (fun t ↦ (hLm t).aemeasurable) hind
    (hGc.mono fun ω hω ↦ hω.isCadlag) (hLpath.mono fun ω hω ↦ hω.1) hG0 hL0
    (hGjump.mono fun ω hω t ↦ Or.inl (hω t))).2 fun t ↦ Or.inl (hGjump.mono fun ω hω ↦ hω t)
  obtain ⟨J, hJm, -, hJc, -⟩ := exists_measurable_jumpFunctional (EuclideanSpace ℝ (Fin d))
  refine (h.comp measurable_id hJm).congr (ae_of_all _ fun ω ↦ rfl) ?_
  filter_upwards [hLpath] with ω hω
  exact (hJc _ (isCadlag_of_isPureJumpPath hω.1)).trans hω.2

/-- A process with continuous paths that has, jointly with the jumps of `Y`, independent increments,
is independent of the jump point process of `Y`. -/
private lemma indepFun_jumps (hYc : ∀ ω, IsCadlag fun t ↦ Y t ω) (hηm : Measurable η)
    (hη : ∀ᵐ ω ∂P, η ω = jumpMeasure Y ω) {G : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hG : ∀ t, Measurable (G t))
    (hGc : ∀ᵐ ω ∂P, Continuous fun t ↦ G t ω) (hG0 : ∀ᵐ ω ∂P, G 0 ω = 0)
    (hpair : ∀ t : ℕ → ℝ≥0, Monotone t →
      iIndepFun (fun k ω ↦ (G (t (k + 1)) ω - G (t k) ω, (η ω).restrict (Set.Ioc (t k) (t (k + 1)) ×ˢ Set.univ))) P) :
    IndepFun (fun ω t ↦ G t ω) η P := by
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n ↦ by positivity
  let A : ℕ → Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := fun n ↦ Set.univ ×ˢ farJumps d (r n)
  have hA : ∀ n, MeasurableSet (A n) := fun n ↦ MeasurableSet.univ.prod (measurableSet_farJumps _)
  have hAmono : Monotone A := by
    intro a b hab p hp
    have h1 : r a < ‖p.2.val‖ := hp.2
    have h2 : r b ≤ r a := one_div_le_one_div_of_le (by positivity) (by simpa using hab)
    exact ⟨trivial, show r b < ‖p.2.val‖ from h2.trans_lt h1⟩
  have hAU : ⋃ n, A n = Set.univ := by
    refine Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 p.2.2)
    exact ⟨n, trivial, hn⟩
  let M : ℕ → MeasurableSpace Ω := fun n ↦ MeasurableSpace.comap (fun ω ↦ (η ω).restrict (A n)) inferInstance
  have hres : ∀ n, Measurable fun ω ↦ (η ω).restrict (A n) := fun n ↦
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hA n)).comp hηm
  have hMm : Monotone M := by
    intro a b hab
    have h1 : (fun ω ↦ (η ω).restrict (A a)) =
        (fun ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) ↦ ρ.restrict (A a)) ∘ fun ω ↦ (η ω).restrict (A b) := by
      funext ω
      exact (Measure.restrict_restrict_of_subset (hAmono hab)).symm
    simp only [M]
    rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hA a)).comap_le
  have hGm : Measurable fun ω t ↦ G t ω := measurable_pi_iff.2 hG
  have hsup : Indep (⨆ n, M n) (MeasurableSpace.comap (fun ω t ↦ G t ω) inferInstance) P := by
    refine indep_iSup_of_monotone (fun n ↦ ?_) (fun n ↦ (hres n).comap_le) hGm.comap_le hMm
    exact ((IndepFun_iff_Indep _ _ _).1 (indepFun_restrict_farJumps hYc hηm hη hG hGc hG0 hpair (hr n))).symm
  refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hsup ?_).symm
  rw [← measurable_iff_comap_le]
  refine @Measure.measurable_of_measurable_coe _ _ _ (_) _ fun C hC ↦ ?_
  have h2 : (fun ω ↦ η ω C) = fun ω ↦ ⨆ n, (η ω).restrict (A n) C := by
    funext ω
    simp only [Measure.restrict_apply hC]
    rw [← Monotone.measure_iUnion fun a b hab ↦ Set.inter_subset_inter_right _ (hAmono hab), ← Set.inter_iUnion, hAU,
      Set.inter_univ]
  rw [h2]
  refine Measurable.iSup fun n ↦ (Measure.measurable_coe hC).comp ?_
  rw [measurable_iff_comap_le]
  exact le_iSup M n

/-- The process `0` is a continuous, centered Gaussian process with independent increments. -/
private lemma isContinuousGaussianAdditive_zero :
    IsContinuousGaussianAdditive (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : EuclideanSpace ℝ (Fin d))) P := by
  have hind : HasIndepIncrements (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : EuclideanSpace ℝ (Fin d))) P := by
    intro n t _
    simp only [sub_self]
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    by_cases h : ∀ i ∈ s, (0 : EuclideanSpace ℝ (Fin d)) ∈ sets i
    · have h1 : ∀ i ∈ s, (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d))) ⁻¹' sets i = Set.univ := fun i hi ↦
        Set.preimage_const_of_mem (h i hi)
      rw [Set.iInter₂_congr h1, Finset.prod_congr rfl fun i hi ↦ by rw [h1 i hi]]
      simp
    · push Not at h
      obtain ⟨i, hi, h0⟩ := h
      have h1 : (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d))) ⁻¹' sets i = ∅ := Set.preimage_const_of_notMem h0
      rw [Finset.prod_eq_zero hi (by rw [h1, measure_empty])]
      exact measure_mono_null (Set.iInter₂_subset i hi) (by rw [h1, measure_empty])
  have h := (exists_pathJump_ae_eq_iff_isGaussianProcess (P := P)
    (X := fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : EuclideanSpace ℝ (Fin d))) (fun _ ↦ aemeasurable_const) hind
    (ae_of_all _ fun _ ↦ continuous_const.isCadlag) (ae_of_all _ fun _ ↦ rfl)).1 ⟨_, ae_of_all _ fun _ _ ↦ rfl⟩
  exact ⟨h.1, fun _ ↦ by simp, ae_of_all _ fun _ ↦ continuous_const, hind, ae_of_all _ fun _ ↦ rfl⟩

/-- [kallenberg2021], Theorem 16.3 (i), for a process with measurable coordinates and regular paths:
a process with independent increments and right-continuous paths with left limits, started at `0`,
has the decomposition of `IsAdditiveDecomposition`. -/
theorem exists_isAdditiveDecomposition_of_isCadlag (hY : ∀ t, Measurable (Y t)) (hYc : ∀ ω, IsCadlag fun t ↦ Y t ω)
    (hind : HasIndepIncrements Y P) (hzero : ∀ᵐ ω ∂P, Y 0 ω = 0) :
    ∃ (b : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (G Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))), IsAdditiveDecomposition Y b G Z η P := by
  obtain ⟨η, hηP, -, hη⟩ := exists_isExtendedPoissonProcess_ae_eq_jumpMeasure (fun t ↦ (hY t).aemeasurable)
    (ae_of_all P hYc) hind
  have hηm : Measurable η := hηP.isMarkedPointProcess.measurable
  have hint := isJumpIntensity_bind_jumpMeasure hY hYc hind hηP hη
  obtain ⟨Z, hZm, hZc, hZ⟩ := exists_isCompensatedJumpIntegral hηP hint
  -- the jumps of `Y - Z` are not random
  have hG₀ := isContinuousGaussianAdditive_zero (P := P) (d := d)
  obtain ⟨⟨b₀, hb₀c, hb₀0, hb₀j⟩, hdec⟩ := exists_isAdditiveDecomposition_of_indepFun hG₀ hηP hint
    (indepFun_const_left (fun _ ↦ 0) η)
  obtain ⟨X₀, Z₀, h₀⟩ := hdec b₀ hb₀c hb₀0 hb₀j
  let R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ Y t ω - Z t ω
  have hRm : ∀ t, Measurable (R t) := fun t ↦ (hY t).sub (hZm t)
  have hRc : ∀ ω, IsCadlag fun t ↦ R t ω := fun ω ↦ (hYc ω).sub (hZc ω)
  have hRj : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ R s ω) t = pathJump b₀ t := by
    filter_upwards [hη, h₀.ae_eq, h₀.ae_eq_jumpMeasure,
      ae_forall_eq_of_isCompensatedJumpIntegral hηP h₀.isCompensatedJumpIntegral hZ] with ω h1 h2 h3 h4 t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [pathJump_zero_eq, pathJump_zero_eq]
    have hX₀ : (fun s ↦ X₀ s ω) = fun s ↦ b₀ s + Z s ω := by
      funext s
      rw [h2 s, h4 s, add_zero]
    have hX₀c : IsCadlag fun s ↦ X₀ s ω := by
      rw [hX₀]
      exact hb₀c.add (hZc ω)
    have h5 : pathJump (fun s ↦ X₀ s ω) t = pathJump (fun s ↦ Y s ω) t :=
      pathJump_eq_of_jumpPointMeasure_eq hX₀c (hYc ω) (h3.symm.trans h1) (pos_iff_ne_zero.2 ht)
    have h6 : pathJump b₀ t = pathJump (fun s ↦ X₀ s ω) t - pathJump (fun s ↦ Z s ω) t := by
      rw [← pathJump_sub_of_isCadlag hX₀c (hZc ω)]
      congr 1
      funext s
      rw [congrFun hX₀ s, add_sub_cancel_right]
    rw [h6, h5]
    exact pathJump_sub_of_isCadlag (hYc ω) (hZc ω) t
  -- the increments of `Y - Z`, jointly with the jumps
  choose H hHm hH using fun (s t : ℝ≥0) (hst : s ≤ t) ↦ exists_measurable_ae_eq_sub_of_isCompensatedJumpIntegral hηP hZ hst
  have hRpair : ∀ t : ℕ → ℝ≥0, Monotone t →
      iIndepFun (fun k ω ↦ (R (t (k + 1)) ω - R (t k) ω, (η ω).restrict (Set.Ioc (t k) (t (k + 1)) ×ˢ Set.univ))) P := by
    intro t ht
    have h := (iIndepFun_increment_prodMk_restrict_jumpMeasure hY hYc hind hη ht).comp
      (fun k q ↦ (q.1 - H _ _ (ht (Nat.le_succ k)) q.2, q.2))
      fun k ↦ (measurable_fst.sub ((hHm _ _ _).comp measurable_snd)).prodMk measurable_snd
    refine (iIndepFun_congr fun k ↦ ?_).1 h
    filter_upwards [hH _ _ (ht (Nat.le_succ k))] with ω hω
    refine Prod.ext ?_ rfl
    change Y (t (k + 1)) ω - Y (t k) ω - H _ _ (ht (Nat.le_succ k)) _ = Y (t (k + 1)) ω - Z (t (k + 1)) ω - (Y (t k) ω - Z (t k) ω)
    rw [← hω]
    abel
  have hRind : HasIndepIncrements R P := by
    rw [hasIndepIncrements_iff_nat]
    exact fun t ht ↦ (hRpair t ht).comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  have hX₀0 := (hasIndepIncrements_of_isAdditiveDecomposition h₀).1
  have hR0 : ∀ᵐ ω ∂P, R 0 ω = 0 := by
    filter_upwards [hzero, hX₀0, h₀.ae_eq, ae_forall_eq_of_isCompensatedJumpIntegral hηP h₀.isCompensatedJumpIntegral hZ]
      with ω h1 h2 h3 h4
    have h5 := h3 0
    rw [h2, hb₀0, h4 0, zero_add, zero_add] at h5
    simp only [R]
    rw [h1, ← h5, sub_zero]
  obtain ⟨-, b, G, hbc, hb0, hG, hRG⟩ := (exists_pathJump_ae_eq_iff_isGaussianProcess (fun t ↦ (hRm t).aemeasurable) hRind
    (ae_of_all _ hRc) hR0).1 ⟨_, hRj⟩
  -- independence of the Gaussian part and of the jumps
  let G' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ R t ω - b t
  have hGG' : ∀ᵐ ω ∂P, ∀ t, G' t ω = G t ω := by
    filter_upwards [hRG] with ω hω t
    simp only [G']
    rw [hω t, add_sub_cancel_left]
  have hG'pair : ∀ t : ℕ → ℝ≥0, Monotone t →
      iIndepFun (fun k ω ↦ (G' (t (k + 1)) ω - G' (t k) ω, (η ω).restrict (Set.Ioc (t k) (t (k + 1)) ×ˢ Set.univ))) P := by
    intro t ht
    have h := (hRpair t ht).comp (fun k q ↦ (q.1 - (b (t (k + 1)) - b (t k)), q.2))
      fun k ↦ (measurable_fst.sub_const _).prodMk measurable_snd
    refine (iIndepFun_congr fun k ↦ ae_of_all _ fun ω ↦ ?_).1 h
    refine Prod.ext ?_ rfl
    exact sub_sub_sub_comm _ _ _ _
  have hindep : IndepFun (fun ω t ↦ G' t ω) η P := by
    refine indepFun_jumps hYc hηm hη (fun t ↦ (hRm t).sub_const _) ?_ ?_ hG'pair
    · filter_upwards [hGG', hG.continuous] with ω h1 h2
      rwa [show (fun t ↦ G' t ω) = fun t ↦ G t ω from funext h1]
    · filter_upwards [hGG', hG.zero] with ω h1 h2
      rw [h1, h2]
  refine ⟨b, G, Z, η, hbc, hb0, hG, hηP, hint, hindep.congr ?_ EventuallyEq.rfl, hZ, ?_, hη⟩
  · filter_upwards [hGG'] with ω hω
    exact funext hω
  · filter_upwards [hRG] with ω hω t
    rw [← hω t]
    exact (sub_add_cancel _ _).symm

/-- [kallenberg2021], Theorem 16.3 (i) (Lévy, Itô, Jacod): a process `X` in `ℝᵈ`, right-continuous
with left limits in probability, with independent increments and `X_0 = 0`, has a version `Y` with
almost surely right-continuous paths with left limits and with the decomposition of
`IsAdditiveDecomposition`. All the terms are on the given probability space, and `η` is the jump
point process of `Y`. -/
theorem exists_isAdditiveDecomposition {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    (hX : IsCadlagInProbability X P) (hindep : HasIndepIncrements X P) (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    ∃ (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (b : ℝ≥0 → EuclideanSpace ℝ (Fin d))
      (G Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))),
      IsVersion P X Y ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧ IsAdditiveDecomposition Y b G Z η P := by
  obtain ⟨Y, hYm, hXY, hYc⟩ := exists_isCadlag_version_of_hasIndepIncrements hXm hindep hX
  have hYind : HasIndepIncrements Y P := by
    intro n t ht
    refine (iIndepFun_congr fun i ↦ ?_).1 (hindep n t ht)
    filter_upwards [hXY (t i.succ), hXY (t i.castSucc)] with ω h1 h2
    rw [h1, h2]
  have hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0 := by
    filter_upwards [hXY 0, hzero] with ω h1 h2
    rw [← h1, h2]
  obtain ⟨b, G, Z, η, h⟩ := exists_isAdditiveDecomposition_of_isCadlag hYm hYc hYind hY0
  exact ⟨Y, b, G, Z, η, hXY, ae_of_all _ hYc, h⟩

end Decomposition

end Kallenberg.Internal.LevyProcesses
