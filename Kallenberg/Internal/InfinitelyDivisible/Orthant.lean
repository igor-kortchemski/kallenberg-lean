/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
public import Kallenberg.Internal.InfinitelyDivisible.Assembly
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.Real.Cardinality

/-! # Auxiliary results ([kallenberg2021], 7.5 (ii) and 7.7 (iii))

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.LevyKhinchin`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg
open scoped Topology ENNReal NNReal RealInnerProductSpace

set_option linter.style.longFile 0

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-- Coordinatewise absolute value on `ℝ^d`, preserving the Euclidean norm and retracting onto the
nonnegative orthant. -/
noncomputable def nodeAbs (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => |x i|)

/-- The coordinates of the retraction `nodeAbs`. -/
lemma nodeAbs_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : nodeAbs x i = |x i| := rfl

/-- The retraction `nodeAbs` lands in the nonnegative orthant. -/
lemma nodeAbs_mem_nonnegOrthant (x : EuclideanSpace ℝ (Fin d)) : nodeAbs x ∈ nonnegOrthant d := by
  intro i
  simp [nodeAbs_apply]

/-- The retraction `nodeAbs` acts as the identity on the nonnegative orthant. -/
lemma nodeAbs_of_mem {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ nonnegOrthant d) :
    nodeAbs x = x := by
  ext i
  simp [nodeAbs_apply, abs_of_nonneg (hx i)]

/-- The retraction `nodeAbs` preserves the Euclidean norm. -/
lemma norm_nodeAbs (x : EuclideanSpace ℝ (Fin d)) : ‖nodeAbs x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [nodeAbs_apply, sq_abs]

/-- The retraction `nodeAbs` is continuous. -/
lemma continuous_nodeAbs : Continuous (nodeAbs (d := d)) := by
  have h : Continuous fun x : EuclideanSpace ℝ (Fin d) => (fun i => |x i|) :=
    continuous_pi (fun i => continuous_abs.comp (by fun_prop))
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d => ℝ)).comp h

/-- `nodeAbs x = 0` iff `x = 0`. -/
lemma nodeAbs_eq_zero_iff (x : EuclideanSpace ℝ (Fin d)) : nodeAbs x = 0 ↔ x = 0 := by
  conv_rhs => rw [← norm_eq_zero]
  rw [← norm_nodeAbs, norm_eq_zero]

/-- On the nonnegative orthant, the Euclidean norm is at most the inner product with the all-ones
vector. -/
lemma norm_le_inner_allOnes {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ nonnegOrthant d) :
    ‖x‖ ≤ ⟪allOnes d, x⟫ := by
  have hinner : (⟪allOnes d, x⟫ : ℝ) = ∑ i, x i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [allOnes]
  rw [hinner]
  set s : ℝ := ∑ i, x i
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => hx i
  have hsq : ‖x‖ ^ 2 ≤ s ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hle : ∀ i : Fin d, x i ≤ s := fun i =>
      Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
    calc
      ∑ i : Fin d, x i ^ 2 ≤ ∑ i : Fin d, x i * s := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa [sq] using mul_le_mul_of_nonneg_left (hle i) (hx i)
      _ = (∑ i : Fin d, x i) * s := by rw [Finset.sum_mul]
      _ = s ^ 2 := by simp only [s]; ring
  nlinarith [norm_nonneg x]

/-- The real orthant density, extended to all of `ℝ^d` through `nodeAbs`. -/
noncomputable def nodeDensityR (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - Real.exp (-⟪allOnes d, nodeAbs x⟫)

/-- The `ℝ≥0∞` orthant density, extended to all of `ℝ^d` through `nodeAbs`. -/
noncomputable def nodeDensity (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (nodeDensityR x)

/-- On the nonnegative orthant, the extended density agrees with the orthant density. -/
lemma nodeDensity_eq_orthantDensity {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ nonnegOrthant d) :
    nodeDensity x = orthantDensity x := by
  rw [nodeDensity, nodeDensityR, orthantDensity, nodeAbs_of_mem hx]

/-- The real orthant density is nonnegative. -/
lemma nodeDensityR_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ nodeDensityR x := by
  unfold nodeDensityR
  have hx : nodeAbs x ∈ nonnegOrthant d := nodeAbs_mem_nonnegOrthant x
  have hinner : 0 ≤ ⟪allOnes d, nodeAbs x⟫ :=
    inner_nonneg_of_mem_nonnegOrthant allOnes_mem_nonnegOrthant hx
  have hle : Real.exp (-⟪allOnes d, nodeAbs x⟫) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  linarith

/-- The real orthant density is at most one. -/
lemma nodeDensityR_le_one (x : EuclideanSpace ℝ (Fin d)) : nodeDensityR x ≤ 1 := by
  unfold nodeDensityR
  have : 0 < Real.exp (-⟪allOnes d, nodeAbs x⟫) := Real.exp_pos _
  linarith

/-- The real orthant density is positive away from the origin. -/
lemma nodeDensityR_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < nodeDensityR x := by
  unfold nodeDensityR
  have hx' : nodeAbs x ≠ 0 := by
    rw [ne_eq, nodeAbs_eq_zero_iff]
    exact hx
  have hpos : 0 < ⟪allOnes d, nodeAbs x⟫ :=
    inner_allOnes_pos_of_ne_zero (nodeAbs_mem_nonnegOrthant x) hx'
  have hexp : Real.exp (-⟪allOnes d, nodeAbs x⟫) < 1 := by
    calc
      Real.exp (-⟪allOnes d, nodeAbs x⟫) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  linarith

/-- The real orthant density is comparable to `min ‖x‖ 1`. -/
lemma nodeDensityR_ge_half_min_norm (x : EuclideanSpace ℝ (Fin d)) :
    min ‖x‖ 1 ≤ 2 * nodeDensityR x := by
  have hx : nodeAbs x ∈ nonnegOrthant d := nodeAbs_mem_nonnegOrthant x
  have hnorm : ‖nodeAbs x‖ = ‖x‖ := norm_nodeAbs x
  set t : ℝ := ⟪allOnes d, nodeAbs x⟫
  have ht_nonneg : 0 ≤ t := inner_nonneg_of_mem_nonnegOrthant allOnes_mem_nonnegOrthant hx
  have hnorm_le : ‖x‖ ≤ t := by
    rw [← hnorm]
    exact norm_le_inner_allOnes hx
  unfold nodeDensityR
  change min ‖x‖ 1 ≤ 2 * (1 - Real.exp (-t))
  by_cases ht : t ≤ 1
  · have hmin : min ‖x‖ 1 = ‖x‖ := min_eq_left (hnorm_le.trans ht)
    rw [hmin]
    have hexp_ge : t / 2 ≤ 1 - Real.exp (-t) := by
      have hpos : 0 < 1 + t := by linarith
      have h_exp : Real.exp t ≥ 1 + t := by
        simpa [add_comm] using Real.add_one_le_exp t
      have h_exp_inv : Real.exp (-t) ≤ (1 + t)⁻¹ := by
        simpa [Real.exp_neg, one_div] using inv_anti₀ hpos h_exp
      have h_inv_le : (1 + t)⁻¹ ≤ 1 - t / 2 := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith [ht, ht_nonneg]
      linarith
    nlinarith [hnorm_le]
  · have ht1 : 1 ≤ t := le_of_not_ge ht
    have hmin_le : min ‖x‖ 1 ≤ 1 := min_le_right _ _
    have hexp_le : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h_two : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hexp1_le : Real.exp (-1) ≤ 1 / 2 := by
      have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h_two
      simpa [Real.exp_neg, one_div] using hinv
    linarith

/-- The `enorm` of `min ‖x‖ 1` is `min ‖x‖ₑ 1`. -/
lemma node_enorm_min_norm_one (x : EuclideanSpace ℝ (Fin d)) :
    ‖min ‖x‖ 1‖ₑ = min ‖x‖ₑ 1 := by
  rw [Real.enorm_eq_ofReal (le_min (norm_nonneg x) zero_le_one)]
  rw [ENNReal.ofReal_min, ← ofReal_norm]
  simp

/-- On the nonnegative orthant, the extended density is bounded by a constant times
`min ‖x‖ₑ 1`. -/
lemma nodeDensity_le_mul_min {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ nonnegOrthant d) :
    nodeDensity x ≤ ENNReal.ofReal (max ‖allOnes d‖ 1) * min ‖x‖ₑ 1 := by
  rw [nodeDensity_eq_orthantDensity hx, orthantDensity]
  have hbound := (one_sub_exp_neg_inner_bounds allOnes_mem_nonnegOrthant hx).2
  calc
    ENNReal.ofReal (1 - Real.exp (-⟪allOnes d, x⟫))
        ≤ ENNReal.ofReal (max ‖allOnes d‖ 1 * min ‖x‖ 1) :=
      ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal (max ‖allOnes d‖ 1) * ENNReal.ofReal (min ‖x‖ 1) :=
      ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (max ‖allOnes d‖ 1) * min ‖x‖ₑ 1 := by
      rw [← node_enorm_min_norm_one, Real.enorm_eq_ofReal (le_min (norm_nonneg x) zero_le_one)]

/-- A measure supported on the nonnegative orthant is almost everywhere supported on it. -/
lemma node_ae_mem_nonnegOrthant {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν (nonnegOrthant d)ᶜ = 0) :
    ∀ᵐ x ∂ν, x ∈ nonnegOrthant d := by
  rw [ae_iff]
  exact hν

/-- The extended density is integrable against a measure supported on the orthant with finite
`min ‖x‖ₑ 1` integral. -/
lemma lintegral_nodeDensity_lt_top {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hsupp : ν (nonnegOrthant d)ᶜ = 0)
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) :
    ∫⁻ x, nodeDensity x ∂ν < ∞ := by
  set K : ℝ≥0∞ := ENNReal.ofReal (max ‖allOnes d‖ 1)
  have h1 : (∫⁻ x, nodeDensity x ∂ν) = ∫⁻ x, orthantDensity x ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [node_ae_mem_nonnegOrthant hsupp] with x hx
    exact nodeDensity_eq_orthantDensity hx
  rw [h1]
  have h2 : (∫⁻ x, orthantDensity x ∂ν) ≤ ∫⁻ x, K * min ‖x‖ₑ 1 ∂ν := by
    refine lintegral_mono_ae ?_
    filter_upwards [node_ae_mem_nonnegOrthant hsupp] with x hx
    simpa [K, nodeDensity_eq_orthantDensity hx] using nodeDensity_le_mul_min hx
  have h3 : (∫⁻ x, K * min ‖x‖ₑ 1 ∂ν) = K * ∫⁻ x, min ‖x‖ₑ 1 ∂ν :=
    lintegral_const_mul K (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ₑ 1)
  have h4 : K * ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞ :=
    ENNReal.mul_lt_top (by simp [K]) hfin
  exact lt_of_le_of_lt h2 (h3 ▸ h4)

/-- The real `min ‖x‖ 1` is integrable against a measure with finite `min ‖x‖ₑ 1` integral. -/
lemma node_integrable_min_norm_one {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ min ‖x‖ 1) ν := by
  refine ⟨(by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ min ‖x‖ 1).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp_rw [node_enorm_min_norm_one]
  exact hfin

/-- The orthant density has finite integral against a measure supported on the orthant with finite
`min ‖x‖ₑ 1` integral. -/
lemma lintegral_orthantDensity_lt_top {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hsupp : ν (nonnegOrthant d)ᶜ = 0) (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) :
    ∫⁻ x, orthantDensity x ∂ν < ∞ := by
  have half := lintegral_nodeDensity_lt_top hsupp hfin
  have hcongr : (∫⁻ x, nodeDensity x ∂ν) = ∫⁻ x, orthantDensity x ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [node_ae_mem_nonnegOrthant hsupp] with x hx
    exact nodeDensity_eq_orthantDensity hx
  rwa [hcongr] at half

/-- For a measure on the orthant with finite `min ‖x‖ₑ 1` integral, mass outside any positive
radius is finite. -/
lemma node_measure_ge_lt_top {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) {a : ℝ} (ha : 0 < a) :
    ν {x : EuclideanSpace ℝ (Fin d) | a ≤ ‖x‖} < ∞ := by
  set S : Set (EuclideanSpace ℝ (Fin d)) := {x | a ≤ ‖x‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  have hc : (0 : ℝ≥0∞) < ENNReal.ofReal (min a 1) := ENNReal.ofReal_pos.mpr (lt_min ha zero_lt_one)
  have hc_top : ENNReal.ofReal (min a 1) ≠ ∞ := ENNReal.ofReal_ne_top
  have hmono : ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal (min a 1)) x ∂ν ≤
      ∫⁻ x, min ‖x‖ₑ 1 ∂ν := by
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have hmin_le : min a 1 ≤ min ‖x‖ 1 := min_le_min hx le_rfl
      calc
        ENNReal.ofReal (min a 1) ≤ ENNReal.ofReal (min ‖x‖ 1) := ENNReal.ofReal_le_ofReal hmin_le
        _ = min ‖x‖ₑ 1 := by
          rw [← node_enorm_min_norm_one x,
            Real.enorm_eq_ofReal (le_min (norm_nonneg x) zero_le_one)]
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hlt : ENNReal.ofReal (min a 1) * ν S < ∞ := by
    rw [← lintegral_indicator_const hS]
    exact lt_of_le_of_lt hmono hfin
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hc.ne'] at hlt
  exact lt_irrefl ∞ hlt

/-! ### Cutoff functions -/

/-- The continuous clamp of `ℝ` into `[0,1]`. -/
noncomputable def nodeClamp (t : ℝ) : ℝ := max 0 (min 1 t)

/-- `nodeClamp` is continuous. -/
lemma continuous_nodeClamp : Continuous nodeClamp := by
  unfold nodeClamp
  fun_prop

/-- `nodeClamp` takes nonnegative values. -/
lemma nodeClamp_nonneg (t : ℝ) : 0 ≤ nodeClamp t := le_max_left _ _

/-- `nodeClamp` is at most one. -/
lemma nodeClamp_le_one (t : ℝ) : nodeClamp t ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- `nodeClamp` vanishes on nonpositive arguments. -/
lemma nodeClamp_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : nodeClamp t = 0 := by
  unfold nodeClamp
  rw [min_eq_right (le_trans ht zero_le_one), max_eq_left ht]

/-- `nodeClamp` equals one on arguments at least one. -/
lemma nodeClamp_eq_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : nodeClamp t = 1 := by
  unfold nodeClamp
  rw [min_eq_left ht, max_eq_right zero_le_one]

/-- A continuous cutoff equal to one on the ball of radius `R` and zero outside the ball of
radius `R + 1`. -/
noncomputable def nodeBallCutoff (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  nodeClamp (R + 1 - ‖x‖)

/-- A continuous cutoff equal to zero near the origin, one outside the ball of radius `R`, and
tending to one at infinity. -/
noncomputable def nodeTailTest (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  nodeClamp (‖x‖ - (R - 1))

/-- The tail cutoff is nonnegative. -/
lemma nodeTailTest_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ nodeTailTest R x :=
  nodeClamp_nonneg _

/-- For `R > 1`, the tail cutoff is a punctured test. -/
lemma isPuncturedTest_nodeTailTest {R : ℝ} (hR : 1 < R) :
    IsPuncturedTest (nodeTailTest (d := d) R) := by
  refine ⟨?_, nodeTailTest_nonneg R, ?_, 1, ?_⟩
  · exact continuous_nodeClamp.comp (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ - (R - 1))
  · have hcont : Tendsto (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) (𝓝 0) (𝓝 0) :=
      (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin d))).mono_right (by simp)
    filter_upwards [hcont.eventually (Iio_mem_nhds (sub_pos.mpr hR))] with x hx
    exact nodeClamp_eq_zero_of_nonpos (by linarith)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).compl_mem_cocompact]
      with x hx
    have hx' : R < ‖x‖ := by simpa using hx
    have hclamp : nodeTailTest R x = 1 := by
      unfold nodeTailTest
      refine nodeClamp_eq_one_of_one_le ?_
      linarith
    simp [hclamp, hε]

/-- The ball cutoff is continuous, bounded in `[0,1]`, equal to one on the closed ball of radius
`R`, and zero outside the open ball of radius `R + 1`. -/
lemma nodeBallCutoff_props (R : ℝ) :
    Continuous (nodeBallCutoff (d := d) R) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ nodeBallCutoff R x ∧ nodeBallCutoff R x ≤ 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R → nodeBallCutoff R x = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), R + 1 ≤ ‖x‖ → nodeBallCutoff R x = 0) := by
  refine ⟨?_, fun x => ⟨nodeClamp_nonneg _, nodeClamp_le_one _⟩, ?_, ?_⟩
  · exact continuous_nodeClamp.comp (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => R + 1 - ‖x‖)
  · intro x hx
    unfold nodeBallCutoff
    exact nodeClamp_eq_one_of_one_le (by linarith)
  · intro x hx
    unfold nodeBallCutoff
    exact nodeClamp_eq_zero_of_nonpos (by linarith)

/-- A continuous annulus cutoff around the sphere of radius `h`: equal to one on the annulus
`|h - δ| ≤ ‖x‖ ≤ h + δ`, supported in the annulus `h - 2δ < ‖x‖ < h + 2δ`, and equal to zero near
the origin and at infinity. -/
noncomputable def nodeAnnulusTest (h δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  nodeClamp ((‖x‖ - (h - 2 * δ)) / δ) * nodeClamp (((h + 2 * δ) - ‖x‖) / δ)

/-- For `0 < δ < h / 2`, the annulus cutoff is a punctured test. -/
lemma isPuncturedTest_nodeAnnulusTest {h δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < h) :
    IsPuncturedTest (nodeAnnulusTest (d := d) h δ) := by
  have hδne : δ ≠ 0 := hδ.ne'
  refine ⟨?_, ?_, ?_, 0, ?_⟩
  · unfold nodeAnnulusTest
    exact (continuous_nodeClamp.comp
      (((continuous_norm.sub continuous_const).div_const _))).mul
      (continuous_nodeClamp.comp
        (((continuous_const.sub continuous_norm).div_const _)))
  · intro x
    exact mul_nonneg (nodeClamp_nonneg _) (nodeClamp_nonneg _)
  · have hcont : Tendsto (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) (𝓝 0) (𝓝 0) :=
      (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin d))).mono_right (by simp)
    filter_upwards [hcont.eventually (Iio_mem_nhds (by linarith : 0 < h - 2 * δ))] with x hx
    have harg : (‖x‖ - (h - 2 * δ)) / δ < 0 := by
      apply div_neg_of_neg_of_pos _ hδ
      linarith
    unfold nodeAnnulusTest
    rw [nodeClamp_eq_zero_of_nonpos (le_of_lt harg)]
    simp
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hset : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (h + 2 * δ))ᶜ ∈
        Filter.cocompact (EuclideanSpace ℝ (Fin d)) :=
      (isCompact_closedBall 0 (h + 2 * δ)).compl_mem_cocompact
    filter_upwards [hset] with x hx
    have hx' : h + 2 * δ < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
    have harg : ((h + 2 * δ) - ‖x‖) / δ < 0 := by
      apply div_neg_of_neg_of_pos _ hδ
      linarith
    have hzero : nodeAnnulusTest h δ x = 0 := by
      unfold nodeAnnulusTest
      rw [nodeClamp_eq_zero_of_nonpos (le_of_lt harg)]
      simp
    simp [hzero, hε]

/-- A function which is eventually zero near the origin vanishes on a small ball. -/
lemma node_exists_pos_forall_norm_lt_eq_zero {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ᶠ x in 𝓝 0, f x = 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, ‖x‖ < a → f x = 0 := by
  rcases Metric.eventually_nhds_iff.mp hf with ⟨a, ha, hball⟩
  refine ⟨a, ha, fun x hx => hball ?_⟩
  simpa [dist_eq_norm] using hx

/-- Mass outside a large ball tends to zero for a measure with finite `min ‖x‖ₑ 1` integral. -/
lemma node_measure_tail_tendsto_zero {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) :
    Tendsto (fun n : ℕ => ν {x : EuclideanSpace ℝ (Fin d) | (n : ℝ) ≤ ‖x‖})
      atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, NullMeasurableSet {x : EuclideanSpace ℝ (Fin d) | (n : ℝ) ≤ ‖x‖} ν :=
    fun n => (measurableSet_le measurable_const continuous_norm.measurable).nullMeasurableSet
  have hanti : Antitone (fun n : ℕ => {x : EuclideanSpace ℝ (Fin d) | (n : ℝ) ≤ ‖x‖}) := by
    intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact le_trans hmn' hx
  have hfin1 : ν {x : EuclideanSpace ℝ (Fin d) | ((1 : ℕ) : ℝ) ≤ ‖x‖} ≠ ∞ := by
    simpa using (node_measure_ge_lt_top (a := (1 : ℝ)) hfin zero_lt_one).ne
  have hlim := tendsto_measure_iInter_atTop hmeas hanti ⟨1, hfin1⟩
  have hinter : (⋂ n : ℕ, {x : EuclideanSpace ℝ (Fin d) | (n : ℝ) ≤ ‖x‖}) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, not_le.mpr hn⟩
  simpa [hinter, Function.comp_def] using hlim

/-- A bounded function which vanishes on a small ball is integrable against a measure with finite
`min ‖x‖ₑ 1` integral. -/
lemma node_integrable_of_bounded_of_zero_on_ball {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f ν) {a M : ℝ} (ha : 0 < a)
    (hf_bdd : ∀ x, ‖f x‖ ≤ M) (hf_zero : ∀ x, ‖x‖ < a → f x = 0) :
    Integrable f ν := by
  set S : Set (EuclideanSpace ℝ (Fin d)) := {x | a ≤ ‖x‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  have hSfin : ν S < ∞ := node_measure_ge_lt_top hfin ha
  have hrestrict : IsFiniteMeasure (ν.restrict S) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hSfin⟩
  have hIntOn : IntegrableOn f S ν := by
    refine Integrable.of_bound (hf_meas.mono_measure Measure.restrict_le_self) M ?_
    exact ae_of_all _ hf_bdd
  have hind : Integrable (S.indicator f) ν := hIntOn.integrable_indicator hS
  have heq : S.indicator f = f := by
    funext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hnorm : ‖x‖ < a := lt_of_not_ge hx
      exact (hf_zero x hnorm).symm
  rwa [heq] at hind

/-- A bounded function which vanishes on a small ball has finite `ofReal` lintegral against a
measure with finite `min ‖x‖ₑ 1` integral. -/
lemma node_lintegral_ofReal_lt_top_of_zero_on_ball {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {a M : ℝ} (ha : 0 < a) (_hM : 0 ≤ M)
    (hf_bdd : ∀ x, ‖f x‖ ≤ M) (hf_zero : ∀ x, ‖x‖ < a → f x = 0) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ν < ∞ := by
  have hle : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤
      ENNReal.ofReal M * ν {x : EuclideanSpace ℝ (Fin d) | a ≤ ‖x‖} := by
    have hpt : (fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (f x)) ≤
        fun x => ENNReal.ofReal M * ({x | a ≤ ‖x‖}.indicator (fun _ => (1 : ℝ≥0∞)) x) := by
      intro x
      dsimp only
      by_cases hx : a ≤ ‖x‖
      · have hxmem : x ∈ {x : EuclideanSpace ℝ (Fin d) | a ≤ ‖x‖} := by simpa using hx
        rw [Set.indicator_of_mem hxmem, mul_one]
        exact ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (hf_bdd x))
      · have hxmem : x ∉ {x : EuclideanSpace ℝ (Fin d) | a ≤ ‖x‖} := by simpa using hx
        rw [Set.indicator_of_notMem hxmem, mul_zero]
        have hx' : ‖x‖ < a := lt_of_not_ge hx
        simp [hf_zero x hx']
    calc
      ∫⁻ x, ENNReal.ofReal (f x) ∂ν
          ≤ ∫⁻ x, ENNReal.ofReal M * ({x | a ≤ ‖x‖}.indicator (fun _ => (1 : ℝ≥0∞)) x) ∂ν :=
        lintegral_mono hpt
      _ = ENNReal.ofReal M * ∫⁻ x, ({x | a ≤ ‖x‖}.indicator (fun _ => (1 : ℝ≥0∞)) x) ∂ν :=
        lintegral_const_mul _ (measurable_const.indicator
          (measurableSet_le measurable_const continuous_norm.measurable))
      _ = ENNReal.ofReal M * ν {x : EuclideanSpace ℝ (Fin d) | a ≤ ‖x‖} := by
        rw [lintegral_indicator_const (measurableSet_le measurable_const continuous_norm.measurable)]
        simp
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (node_measure_ge_lt_top hfin ha))

/-- The tail test has finite `ofReal` lintegral against a measure with finite `min ‖x‖ₑ 1`
integral, and its integral is bounded by the mass outside the ball of radius `R - 1`. -/
lemma node_lintegral_nodeTailTest_le {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) {R : ℝ} (hR : 1 < R) :
    ∫⁻ x, ENNReal.ofReal (nodeTailTest (d := d) R x) ∂ν < ∞ ∧
      ∫⁻ x, ENNReal.ofReal (nodeTailTest (d := d) R x) ∂ν ≤
        ν {x : EuclideanSpace ℝ (Fin d) | R - 1 ≤ ‖x‖} := by
  have hle : ∫⁻ x, ENNReal.ofReal (nodeTailTest (d := d) R x) ∂ν ≤
      ν {x : EuclideanSpace ℝ (Fin d) | R - 1 ≤ ‖x‖} := by
    have hpt : (fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (nodeTailTest R x)) ≤
        fun x => ({x | R - 1 ≤ ‖x‖}.indicator (fun _ => (1 : ℝ≥0∞)) x) := by
      intro x
      dsimp only
      by_cases hx : R - 1 ≤ ‖x‖
      · have hxmem : x ∈ {x : EuclideanSpace ℝ (Fin d) | R - 1 ≤ ‖x‖} := by simpa using hx
        rw [Set.indicator_of_mem hxmem]
        exact ENNReal.ofReal_le_one.mpr (nodeClamp_le_one (‖x‖ - (R - 1)))
      · have hxmem : x ∉ {x : EuclideanSpace ℝ (Fin d) | R - 1 ≤ ‖x‖} := by simpa using hx
        rw [Set.indicator_of_notMem hxmem]
        have hx' : ‖x‖ < R - 1 := lt_of_not_ge hx
        have harg : ‖x‖ - (R - 1) ≤ 0 := by linarith
        simp [nodeTailTest, nodeClamp_eq_zero_of_nonpos harg]
    calc
      ∫⁻ x, ENNReal.ofReal (nodeTailTest (d := d) R x) ∂ν
          ≤ ∫⁻ x, ({x | R - 1 ≤ ‖x‖}.indicator (fun _ => (1 : ℝ≥0∞)) x) ∂ν :=
        lintegral_mono hpt
      _ = ν {x : EuclideanSpace ℝ (Fin d) | R - 1 ≤ ‖x‖} := by
        rw [lintegral_indicator_const (measurableSet_le measurable_const continuous_norm.measurable)]
        simp
  exact ⟨lt_of_le_of_lt hle (node_measure_ge_lt_top hfin (by linarith)), hle⟩

/-- Under punctured convergence, integrals of a nonnegative bounded continuous function which
vanishes near the origin converge. -/
lemma node_tendsto_integral_of_nonneg_of_zero_near_zero
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : TendstoPunctured ν atTop ν₀)
    (hfin_n : ∀ n, ∫⁻ x, min ‖x‖ₑ 1 ∂ν n < ∞)
    (hfin₀ : ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ < ∞)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_zero : ∀ᶠ x in 𝓝 0, f x = 0)
    {M₀ : ℝ} (hf_bdd : ∀ x, f x ≤ M₀) :
    Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂ν₀)) := by
  rcases node_exists_pos_forall_norm_lt_eq_zero hf_zero with ⟨a, ha, hfa⟩
  set M : ℝ := max M₀ 0 + 1 with hM_def
  have hM_pos : 0 < M := by positivity
  have hM_nonneg : 0 ≤ M := le_of_lt hM_pos
  have hfM : ∀ x, ‖f x‖ ≤ M := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
    have h1 : f x ≤ M₀ := hf_bdd x
    have h2 : M₀ ≤ M := by
      have := le_max_left M₀ 0
      dsimp [M]
      linarith
    linarith
  have hconv (μ : Measure (EuclideanSpace ℝ (Fin d))) :
      ∫ x, f x ∂μ = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all μ hf_nonneg) hf_cont.aestronglyMeasurable
  simp_rw [hconv]
  have hTailMass : Tendsto (fun R : ℕ =>
      (ν₀ {x : EuclideanSpace ℝ (Fin d) | (((R - 1 : ℕ) : ℝ) ≤ ‖x‖)}).toReal)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) ≠ ∞ := by norm_num
    have hbase := (ENNReal.tendsto_toReal h0).comp (node_measure_tail_tendsto_zero hfin₀)
    have hshift_nat : Tendsto (fun R : ℕ => R - 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      refine ⟨N + 1, fun n hn => ?_⟩
      omega
    have hcomp := hbase.comp hshift_nat
    simpa [Function.comp_def] using hcomp
  have hBall (R : ℕ) (hR : 1 < (R : ℝ)) :
      Tendsto (fun n => (∫⁻ x, ENNReal.ofReal (f x * nodeBallCutoff (d := d) (R : ℝ) x) ∂ν n).toReal)
        atTop (𝓝 ((∫⁻ x, ENNReal.ofReal (f x * nodeBallCutoff (d := d) (R : ℝ) x) ∂ν₀).toReal)) := by
    set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => f x * nodeBallCutoff (R : ℝ) x
    have hg_cont : Continuous g := hf_cont.mul (nodeBallCutoff_props (d := d) (R : ℝ)).1
    have hg_nonneg : ∀ x, 0 ≤ g x := fun x =>
      mul_nonneg (hf_nonneg x) ((nodeBallCutoff_props (d := d) (R : ℝ)).2.1 x).1
    have hg_zero : ∀ᶠ x in 𝓝 0, g x = 0 := by
      filter_upwards [hf_zero] with x hx
      simp [g, hx]
    have hg_zero_ball : ∀ x, ‖x‖ < a → g x = 0 := by
      intro x hx
      simp [g, hfa x hx]
    have hg_bdd : ∀ x, ‖g x‖ ≤ M := by
      intro x
      have hc := (nodeBallCutoff_props (d := d) (R : ℝ)).2.1 x
      have hgx : 0 ≤ g x := hg_nonneg x
      rw [Real.norm_eq_abs, abs_of_nonneg hgx]
      have h1 : g x ≤ f x * 1 := mul_le_mul_of_nonneg_left hc.2 (hf_nonneg x)
      have h2 : f x ≤ M := by
        have hfx : ‖f x‖ = f x := by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
        rw [← hfx]
        exact hfM x
      calc g x ≤ f x * 1 := h1
        _ = f x := mul_one _
        _ ≤ M := h2
    have hg_test : IsPuncturedTest g := by
      refine ⟨hg_cont, hg_nonneg, hg_zero, 0, ?_⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 1)).compl_mem_cocompact]
        with x hx
      have hx' : (R : ℝ) + 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
      have hcut : nodeBallCutoff (d := d) (R : ℝ) x = 0 :=
        (nodeBallCutoff_props (d := d) (R : ℝ)).2.2.2 x (le_of_lt hx')
      have hzero : g x = 0 := by simp [g, hcut]
      simp [hzero, hε]
    have hlin := hν g hg_test
    have hlt₀ : ∫⁻ x, ENNReal.ofReal (g x) ∂ν₀ < ∞ :=
      node_lintegral_ofReal_lt_top_of_zero_on_ball hfin₀ ha hM_nonneg hg_bdd hg_zero_ball
    have hreal := (ENNReal.tendsto_toReal hlt₀.ne).comp hlin
    simpa [g, Function.comp_def] using hreal
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall : ∀ᶠ R : ℕ in atTop,
      M * (ν₀ {x : EuclideanSpace ℝ (Fin d) | (((R - 1 : ℕ) : ℝ) ≤ ‖x‖)}).toReal < ε / 4 := by
    have hmul := hTailMass.const_mul M
    exact hmul.eventually (Iio_mem_nhds (by linarith))
  rcases eventually_atTop.1 hsmall with ⟨R₀, hR₀⟩
  set R : ℕ := max R₀ 2 with hR_def
  have hR_ge2 : 2 ≤ R := le_max_right _ _
  have hR_tail : M * (ν₀ {x : EuclideanSpace ℝ (Fin d) | (((R - 1 : ℕ) : ℝ) ≤ ‖x‖)}).toReal < ε / 4 :=
    hR₀ R (le_max_left _ _)
  have hR1 : (1 : ℝ) < (R : ℝ) := by
    have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
    linarith
  set Bn : ℕ → ℝ := fun n =>
    (∫⁻ x, ENNReal.ofReal (f x * nodeBallCutoff (d := d) (R : ℝ) x) ∂ν n).toReal
  set B₀ : ℝ :=
    (∫⁻ x, ENNReal.ofReal (f x * nodeBallCutoff (d := d) (R : ℝ) x) ∂ν₀).toReal
  set Un : ℕ → ℝ := fun n =>
    (∫⁻ x, ENNReal.ofReal (nodeTailTest (d := d) (R : ℝ) x) ∂ν n).toReal
  set U₀ : ℝ :=
    (∫⁻ x, ENNReal.ofReal (nodeTailTest (d := d) (R : ℝ) x) ∂ν₀).toReal
  have hUn : Tendsto Un atTop (𝓝 U₀) := by
    have hlin := hν (nodeTailTest (d := d) (R : ℝ)) (isPuncturedTest_nodeTailTest hR1)
    have hfin := node_lintegral_nodeTailTest_le hfin₀ hR1
    have hreal := (ENNReal.tendsto_toReal hfin.1.ne).comp hlin
    exact hreal
  have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
    have hpos : 1 ≤ R := by omega
    rw [Nat.cast_sub hpos]
    norm_num
  have htail_ne : ν₀ {x : EuclideanSpace ℝ (Fin d) | (((R - 1 : ℕ) : ℝ) ≤ ‖x‖)} ≠ ∞ := by
    have hpos : 0 < (((R - 1 : ℕ) : ℝ)) := by
      have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
      rw [hcast]
      linarith
    exact (node_measure_ge_lt_top hfin₀ hpos).ne
  have hU₀_le : U₀ ≤ (ν₀ {x : EuclideanSpace ℝ (Fin d) | (((R - 1 : ℕ) : ℝ) ≤ ‖x‖)}).toReal := by
    have hle := (node_lintegral_nodeTailTest_le hfin₀ hR1).2
    rw [hcast]
    exact ENNReal.toReal_mono (by simpa [hcast] using htail_ne) hle
  have hMU₀ : M * U₀ < ε / 4 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hU₀_le hM_nonneg) hR_tail
  have hMU_event : ∀ᶠ n in atTop, M * Un n < ε / 2 := by
    have hmul := hUn.const_mul M
    exact hmul.eventually (Iio_mem_nhds (by linarith))
  have hB_event : ∀ᶠ n in atTop, |Bn n - B₀| < ε / 4 := by
    have hB := hBall R hR1
    have hball := hB.eventually (Metric.ball_mem_nhds B₀ (by linarith : (0:ℝ) < ε / 4))
    simpa [Real.dist_eq] using hball
  rcases eventually_atTop.1 (hMU_event.and hB_event) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hUn_small : M * Un n < ε / 2 := (hN n hn).1
  have hBn_small : |Bn n - B₀| < ε / 4 := (hN n hn).2
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => f x * nodeBallCutoff (R : ℝ) x
  set h : EuclideanSpace ℝ (Fin d) → ℝ := fun x => f x * (1 - nodeBallCutoff (R : ℝ) x)
  have hg_cont : Continuous g := hf_cont.mul (nodeBallCutoff_props (d := d) (R : ℝ)).1
  have hh_cont : Continuous h := hf_cont.mul
    (continuous_const.sub (nodeBallCutoff_props (d := d) (R : ℝ)).1)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (hf_nonneg x) ((nodeBallCutoff_props (d := d) (R : ℝ)).2.1 x).1
  have hh_nonneg : ∀ x, 0 ≤ h x := by
    intro x
    have hc := (nodeBallCutoff_props (d := d) (R : ℝ)).2.1 x
    exact mul_nonneg (hf_nonneg x) (by linarith)
  have hsplit (μ : Measure (EuclideanSpace ℝ (Fin d)))
      (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂μ < ∞) :
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal =
        (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal + (∫⁻ x, ENNReal.ofReal (h x) ∂μ).toReal := by
    have hg_fin : ∫⁻ x, ENNReal.ofReal (g x) ∂μ < ∞ := by
      refine node_lintegral_ofReal_lt_top_of_zero_on_ball hfin ha hM_nonneg ?_ ?_
      · intro x
        have hc := (nodeBallCutoff_props (d := d) (R : ℝ)).2.1 x
        have hgx : 0 ≤ g x := hg_nonneg x
        rw [Real.norm_eq_abs, abs_of_nonneg hgx]
        have h1 : g x ≤ f x * 1 := mul_le_mul_of_nonneg_left hc.2 (hf_nonneg x)
        have h2 : f x ≤ M := by
          have hfx : ‖f x‖ = f x := by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
          rw [← hfx]
          exact hfM x
        calc g x ≤ f x * 1 := h1
        _ = f x := mul_one _
        _ ≤ M := h2
      · intro x hx
        simp [g, hfa x hx]
    have hh_fin : ∫⁻ x, ENNReal.ofReal (h x) ∂μ < ∞ := by
      refine node_lintegral_ofReal_lt_top_of_zero_on_ball hfin ha hM_nonneg ?_ ?_
      · intro x
        have hc := (nodeBallCutoff_props (d := d) (R : ℝ)).2.1 x
        have hhx : 0 ≤ h x := hh_nonneg x
        rw [Real.norm_eq_abs, abs_of_nonneg hhx]
        have hle1 : 1 - nodeBallCutoff (d := d) (R : ℝ) x ≤ 1 := by linarith
        have h1 : h x ≤ f x * 1 := mul_le_mul_of_nonneg_left hle1 (hf_nonneg x)
        have h2 : f x ≤ M := by
          have hfx : ‖f x‖ = f x := by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
          rw [← hfx]
          exact hfM x
        calc h x ≤ f x * 1 := h1
        _ = f x := mul_one _
        _ ≤ M := h2
      · intro x hx
        simp [h, hfa x hx]
    have hpt : (fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (f x)) =
        fun x => ENNReal.ofReal (g x) + ENNReal.ofReal (h x) := by
      funext x
      have hsum : f x = g x + h x := by
        dsimp [g, h]
        ring
      rw [hsum, ENNReal.ofReal_add (hg_nonneg x) (hh_nonneg x)]
    have hmg : Measurable fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (g x) :=
      ENNReal.measurable_ofReal.comp hg_cont.measurable
    calc
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal
          = (∫⁻ x, (ENNReal.ofReal (g x) + ENNReal.ofReal (h x)) ∂μ).toReal := by rw [hpt]
      _ = ((∫⁻ x, ENNReal.ofReal (g x) ∂μ) + (∫⁻ x, ENNReal.ofReal (h x) ∂μ)).toReal := by
            rw [lintegral_add_left hmg]
      _ = (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal + (∫⁻ x, ENNReal.ofReal (h x) ∂μ).toReal :=
            ENNReal.toReal_add hg_fin.ne hh_fin.ne
  have hTail_le (μ : Measure (EuclideanSpace ℝ (Fin d)))
      (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂μ < ∞) :
      (∫⁻ x, ENNReal.ofReal (h x) ∂μ).toReal ≤
        M * (∫⁻ x, ENNReal.ofReal (nodeTailTest (d := d) (R : ℝ) x) ∂μ).toReal := by
    have hpt : (fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (h x)) ≤
        fun x => ENNReal.ofReal M * ENNReal.ofReal (nodeTailTest (d := d) (R : ℝ) x) := by
      intro x
      dsimp only
      by_cases hx : ‖x‖ ≤ (R : ℝ)
      · have hc : nodeBallCutoff (d := d) (R : ℝ) x = 1 :=
          (nodeBallCutoff_props (d := d) (R : ℝ)).2.2.1 x hx
        have h0 : h x = 0 := by simp [h, hc]
        rw [h0, ENNReal.ofReal_zero]
        exact bot_le
      · have hx' : (R : ℝ) < ‖x‖ := lt_of_not_ge hx
        have hclamp : nodeTailTest (d := d) (R : ℝ) x = 1 := by
          unfold nodeTailTest
          exact nodeClamp_eq_one_of_one_le (by linarith)
        have hle1 : 1 - nodeBallCutoff (d := d) (R : ℝ) x ≤ 1 := by
          have := (nodeBallCutoff_props (d := d) (R : ℝ)).2.1 x
          linarith
        have hleM : h x ≤ M := by
          have h1 : h x ≤ f x * 1 := mul_le_mul_of_nonneg_left hle1 (hf_nonneg x)
          have h2 : f x ≤ M := by
            have hfx : ‖f x‖ = f x := by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
            rw [← hfx]
            exact hfM x
          calc
            h x ≤ f x * 1 := h1
            _ = f x := mul_one _
            _ ≤ M := h2
        rw [hclamp, ENNReal.ofReal_one, mul_one]
        exact ENNReal.ofReal_le_ofReal hleM
    have hmg : Measurable fun x : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (nodeTailTest (d := d) (R : ℝ) x) := by
      have hcont_tail : Continuous (nodeTailTest (d := d) (R : ℝ)) :=
        continuous_nodeClamp.comp
          (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ - ((R : ℝ) - 1))
      exact ENNReal.measurable_ofReal.comp hcont_tail.measurable
    have hmono : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤
        ENNReal.ofReal M * ∫⁻ x, ENNReal.ofReal (nodeTailTest (d := d) (R : ℝ) x) ∂μ := by
      calc
        _ ≤ ∫⁻ x, ENNReal.ofReal M * ENNReal.ofReal (nodeTailTest (d := d) (R : ℝ) x) ∂μ :=
          lintegral_mono hpt
        _ = ENNReal.ofReal M * ∫⁻ x, ENNReal.ofReal (nodeTailTest (d := d) (R : ℝ) x) ∂μ :=
          lintegral_const_mul _ hmg
    have htail_fin := (node_lintegral_nodeTailTest_le hfin hR1).1
    have hmul_fin : ENNReal.ofReal M * ∫⁻ x, ENNReal.ofReal (nodeTailTest (d := d) (R : ℝ) x) ∂μ < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail_fin
    calc
      (∫⁻ x, ENNReal.ofReal (h x) ∂μ).toReal
          ≤ (ENNReal.ofReal M * ∫⁻ x, ENNReal.ofReal (nodeTailTest (d := d) (R : ℝ) x) ∂μ).toReal :=
        ENNReal.toReal_mono hmul_fin.ne hmono
      _ = M * (∫⁻ x, ENNReal.ofReal (nodeTailTest (d := d) (R : ℝ) x) ∂μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nonneg]
  have hsplit_n := hsplit (ν n) (hfin_n n)
  have hsplit₀ := hsplit ν₀ hfin₀
  have hTailn := hTail_le (ν n) (hfin_n n)
  have hTail₀ := hTail_le ν₀ hfin₀
  have hTn_nonneg : 0 ≤ (∫⁻ x, ENNReal.ofReal (h x) ∂ν n).toReal := ENNReal.toReal_nonneg
  have hT₀_nonneg : 0 ≤ (∫⁻ x, ENNReal.ofReal (h x) ∂ν₀).toReal := ENNReal.toReal_nonneg
  have hTn_small : (∫⁻ x, ENNReal.ofReal (h x) ∂ν n).toReal < ε / 2 :=
    lt_of_le_of_lt hTailn hUn_small
  have hT₀_small : (∫⁻ x, ENNReal.ofReal (h x) ∂ν₀).toReal < ε / 4 :=
    lt_of_le_of_lt hTail₀ hMU₀
  simp_rw [hsplit_n, hsplit₀]
  have hrew : ((∫⁻ x, ENNReal.ofReal (g x) ∂ν n).toReal +
        (∫⁻ x, ENNReal.ofReal (h x) ∂ν n).toReal) -
      ((∫⁻ x, ENNReal.ofReal (g x) ∂ν₀).toReal +
        (∫⁻ x, ENNReal.ofReal (h x) ∂ν₀).toReal) =
      ((∫⁻ x, ENNReal.ofReal (g x) ∂ν n).toReal -
        (∫⁻ x, ENNReal.ofReal (g x) ∂ν₀).toReal) +
      ((∫⁻ x, ENNReal.ofReal (h x) ∂ν n).toReal -
        (∫⁻ x, ENNReal.ofReal (h x) ∂ν₀).toReal) := by ring
  rw [Real.dist_eq, hrew]
  have habs : |(∫⁻ x, ENNReal.ofReal (h x) ∂ν n).toReal -
        (∫⁻ x, ENNReal.ofReal (h x) ∂ν₀).toReal| ≤
      (∫⁻ x, ENNReal.ofReal (h x) ∂ν n).toReal +
        (∫⁻ x, ENNReal.ofReal (h x) ∂ν₀).toReal := by
    calc
      _ ≤ |(∫⁻ x, ENNReal.ofReal (h x) ∂ν n).toReal| +
          |(∫⁻ x, ENNReal.ofReal (h x) ∂ν₀).toReal| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg hTn_nonneg, abs_of_nonneg hT₀_nonneg]
  have hmain : |((∫⁻ x, ENNReal.ofReal (g x) ∂ν n).toReal -
        (∫⁻ x, ENNReal.ofReal (g x) ∂ν₀).toReal) +
      ((∫⁻ x, ENNReal.ofReal (h x) ∂ν n).toReal -
        (∫⁻ x, ENNReal.ofReal (h x) ∂ν₀).toReal)| < ε := by
    calc
      _ ≤ |(∫⁻ x, ENNReal.ofReal (g x) ∂ν n).toReal -
            (∫⁻ x, ENNReal.ofReal (g x) ∂ν₀).toReal| +
          |(∫⁻ x, ENNReal.ofReal (h x) ∂ν n).toReal -
            (∫⁻ x, ENNReal.ofReal (h x) ∂ν₀).toReal| := abs_add_le _ _
      _ ≤ |(∫⁻ x, ENNReal.ofReal (g x) ∂ν n).toReal -
            (∫⁻ x, ENNReal.ofReal (g x) ∂ν₀).toReal| +
          ((∫⁻ x, ENNReal.ofReal (h x) ∂ν n).toReal +
            (∫⁻ x, ENNReal.ofReal (h x) ∂ν₀).toReal) := by linarith
      _ < ε := by
        have hg_abs : |(∫⁻ x, ENNReal.ofReal (g x) ∂ν n).toReal -
            (∫⁻ x, ENNReal.ofReal (g x) ∂ν₀).toReal| < ε / 4 := by
          simpa [g, Bn, B₀] using hBn_small
        linarith
  exact hmain

/-- Under punctured convergence, integrals of a bounded continuous function which vanishes near
the origin converge. -/
lemma node_tendsto_integral_of_zero_near_zero
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : TendstoPunctured ν atTop ν₀)
    (hfin_n : ∀ n, ∫⁻ x, min ‖x‖ₑ 1 ∂ν n < ∞)
    (hfin₀ : ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ < ∞)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hf_zero : ∀ᶠ x in 𝓝 0, f x = 0)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ x, |f x| ≤ M) :
    Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂ν₀)) := by
  rcases node_exists_pos_forall_norm_lt_eq_zero hf_zero with ⟨a, ha, hfa⟩
  set fp : EuclideanSpace ℝ (Fin d) → ℝ := fun x => max (f x) 0
  set fm : EuclideanSpace ℝ (Fin d) → ℝ := fun x => max (-f x) 0
  have hfp_cont : Continuous fp := hf_cont.max continuous_const
  have hfm_cont : Continuous fm := hf_cont.neg.max continuous_const
  have hfp_nonneg : ∀ x, 0 ≤ fp x := fun x => le_max_right _ _
  have hfm_nonneg : ∀ x, 0 ≤ fm x := fun x => le_max_right _ _
  have hfp_zero : ∀ᶠ x in 𝓝 0, fp x = 0 := by
    filter_upwards [hf_zero] with x hx
    simp [fp, hx]
  have hfm_zero : ∀ᶠ x in 𝓝 0, fm x = 0 := by
    filter_upwards [hf_zero] with x hx
    simp [fm, hx]
  have hfp_bdd : ∀ x, fp x ≤ M := by
    intro x
    exact max_le (le_trans (le_abs_self _) (hf_bdd x)) hM
  have hfm_bdd : ∀ x, fm x ≤ M := by
    intro x
    exact max_le (by linarith [neg_le_abs (f x), hf_bdd x]) hM
  have hTp := node_tendsto_integral_of_nonneg_of_zero_near_zero hν hfin_n hfin₀
    hfp_cont hfp_nonneg hfp_zero hfp_bdd
  have hTm := node_tendsto_integral_of_nonneg_of_zero_near_zero hν hfin_n hfin₀
    hfm_cont hfm_nonneg hfm_zero hfm_bdd
  have hsub := hTp.sub hTm
  have hInt (μ : Measure (EuclideanSpace ℝ (Fin d)))
      (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂μ < ∞) :
      ∫ x, f x ∂μ = ∫ x, fp x ∂μ - ∫ x, fm x ∂μ := by
    have hfp_zero_ball : ∀ x, ‖x‖ < a → fp x = 0 := by
      intro x hx
      simp [fp, hfa x hx]
    have hfm_zero_ball : ∀ x, ‖x‖ < a → fm x = 0 := by
      intro x hx
      simp [fm, hfa x hx]
    have hfp_int : Integrable fp μ :=
      node_integrable_of_bounded_of_zero_on_ball hfin hfp_cont.aestronglyMeasurable ha
        (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hfp_nonneg x)]; exact hfp_bdd x) hfp_zero_ball
    have hfm_int : Integrable fm μ :=
      node_integrable_of_bounded_of_zero_on_ball hfin hfm_cont.aestronglyMeasurable ha
        (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hfm_nonneg x)]; exact hfm_bdd x) hfm_zero_ball
    have hfun : (fun x => f x) = fun x => fp x - fm x := by
      funext x
      by_cases h : 0 ≤ f x
      · have h1 : fp x = f x := by simp [fp, max_eq_left h]
        have h2 : fm x = 0 := by simp [fm, max_eq_right (show -f x ≤ 0 by linarith)]
        rw [h1, h2]
        ring
      · have hfx : f x ≤ 0 := le_of_not_ge h
        have h1 : fp x = 0 := by simp [fp, max_eq_right hfx]
        have h2 : fm x = -f x := by simp [fm, max_eq_left (show 0 ≤ -f x by linarith)]
        rw [h1, h2]
        ring
    rw [hfun]
    exact integral_sub hfp_int hfm_int
  have hInt_n (n : ℕ) := hInt (ν n) (hfin_n n)
  have hInt₀ := hInt ν₀ hfin₀
  simpa [hInt_n, hInt₀] using hsub

/-- A continuous cutoff equal to one on the ball of radius `δ` and zero outside the ball of radius
`2δ`. -/
noncomputable def nodeNearCutoff (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  nodeClamp (2 - ‖x‖ / δ)

/-- Basic properties of the near-origin cutoff for `δ > 0`. -/
lemma nodeNearCutoff_props {δ : ℝ} (hδ : 0 < δ) :
    Continuous (nodeNearCutoff (d := d) δ) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ nodeNearCutoff δ x ∧ nodeNearCutoff δ x ≤ 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ δ → nodeNearCutoff δ x = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), 2 * δ ≤ ‖x‖ → nodeNearCutoff δ x = 0) := by
  refine ⟨?_, fun x => ⟨nodeClamp_nonneg _, nodeClamp_le_one _⟩, ?_, ?_⟩
  · unfold nodeNearCutoff
    exact continuous_nodeClamp.comp (continuous_const.sub (continuous_norm.div_const δ))
  · intro x hx
    apply nodeClamp_eq_one_of_one_le
    rw [le_sub_iff_add_le]
    have hx' : ‖x‖ / δ ≤ 1 := (div_le_one hδ).mpr hx
    linarith
  · intro x hx
    apply nodeClamp_eq_zero_of_nonpos
    have hx' : 2 ≤ ‖x‖ / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    linarith

/-- A continuous function bounded by `A * min ‖x‖ 1` has integral bounded by the same multiple of
the `min ‖x‖ 1` integral. -/
lemma node_abs_integral_le_of_bound_min {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂μ < ∞)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) {A : ℝ} (_hA : 0 ≤ A)
    (hbound : ∀ x, |g x| ≤ A * min ‖x‖ 1) :
    |∫ x, g x ∂μ| ≤ A * (∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂μ).toReal := by
  have hmin_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ A * min ‖x‖ 1) μ :=
    (node_integrable_min_norm_one hfin).const_mul A
  have hg_int : Integrable g μ :=
    Integrable.mono' hmin_int hg_cont.aestronglyMeasurable (ae_of_all _ hbound)
  have h1 : |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (f := g)
  have h2 : ∫ x, |g x| ∂μ ≤ ∫ x, A * min ‖x‖ 1 ∂μ := by
    refine integral_mono hg_int.abs hmin_int fun x => ?_
    exact hbound x
  have h3 : ∫ x, A * min ‖x‖ 1 ∂μ = A * ∫ x, min ‖x‖ 1 ∂μ := by
    rw [integral_const_mul]
  have h4 : ∫ x, min ‖x‖ 1 ∂μ = (∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂μ).toReal := by
    refine integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => ?_) ?_
    · exact le_min (norm_nonneg x) zero_le_one
    · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ 1).aestronglyMeasurable
  calc
    |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ := h1
    _ ≤ ∫ x, A * min ‖x‖ 1 ∂μ := h2
    _ = A * ∫ x, min ‖x‖ 1 ∂μ := h3
    _ = A * (∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂μ).toReal := by rw [h4]

/-- A continuous function supported in a ball and bounded by `A * min ‖x‖ 1` has integral
bounded by the same multiple of the first moment on that ball. -/
lemma node_abs_integral_le_of_bound_min_on_ball {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂μ < ∞)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) (_hg_int : Integrable g μ)
    {A ρ : ℝ} (_hρ : 0 < ρ) (_hA : 0 ≤ A) (hbound : ∀ x, |g x| ≤ A * min ‖x‖ 1)
    (hsupp : ∀ x, ρ < ‖x‖ → g x = 0) :
    |∫ x, g x ∂μ| ≤ A * (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
      ENNReal.ofReal (min ‖x‖ 1) ∂μ).toReal := by
  have hball : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hmin_ball_fin : (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
      ENNReal.ofReal (min ‖x‖ 1) ∂μ) < ∞ := by
    rw [← lintegral_indicator hball]
    have hle : ∫⁻ x, ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ}.indicator
        (fun x => ENNReal.ofReal (min ‖x‖ 1)) x) ∂μ ≤
        ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂μ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ}
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    have hle2 : ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂μ ≤ ∫⁻ x, min ‖x‖ₑ 1 ∂μ := by
      refine lintegral_mono fun x => ?_
      rw [← node_enorm_min_norm_one,
        Real.enorm_eq_ofReal (le_min (norm_nonneg x) zero_le_one)]
    exact lt_of_le_of_lt (le_trans hle hle2) hfin
  have h1 : |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (f := g)
  have h2 : ∫ x, |g x| ∂μ = (∫⁻ x, ENNReal.ofReal (|g x|) ∂μ).toReal := by
    refine integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => abs_nonneg _) ?_
    exact hg_cont.abs.aestronglyMeasurable
  have hpt : (fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (|g x|)) ≤
      fun x => ENNReal.ofReal A * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ}.indicator
        (fun x => ENNReal.ofReal (min ‖x‖ 1)) x) := by
    intro x
    dsimp only
    by_cases hx : ‖x‖ ≤ ρ
    · have hxmem : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ} := hx
      rw [Set.indicator_of_mem hxmem, ← ENNReal.ofReal_mul _hA]
      exact ENNReal.ofReal_le_ofReal (hbound x)
    · have hxmem : x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ} := hx
      have hx' : ρ < ‖x‖ := lt_of_not_ge hx
      rw [Set.indicator_of_notMem hxmem, mul_zero, hsupp x hx', abs_zero, ENNReal.ofReal_zero]
  have hmono : ∫⁻ x, ENNReal.ofReal (|g x|) ∂μ ≤
      ENNReal.ofReal A * ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
        ENNReal.ofReal (min ‖x‖ 1) ∂μ := by
    have hmeas_min : Measurable (fun x : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (min ‖x‖ 1)) :=
      ENNReal.measurable_ofReal.comp
        (continuous_norm.min (continuous_const (y := (1 : ℝ)))).measurable
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal A * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ}.indicator
          (fun x => ENNReal.ofReal (min ‖x‖ 1)) x) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal A * ∫⁻ x, ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ}.indicator
          (fun x => ENNReal.ofReal (min ‖x‖ 1)) x) ∂μ :=
        lintegral_const_mul _ (hmeas_min.indicator hball)
      _ = ENNReal.ofReal A * ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
          ENNReal.ofReal (min ‖x‖ 1) ∂μ := by rw [lintegral_indicator hball]
  have hmul_fin : ENNReal.ofReal A * (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
      ENNReal.ofReal (min ‖x‖ 1) ∂μ) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmin_ball_fin
  calc
    |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ := h1
    _ = (∫⁻ x, ENNReal.ofReal (|g x|) ∂μ).toReal := h2
    _ ≤ (ENNReal.ofReal A * ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
        ENNReal.ofReal (min ‖x‖ 1) ∂μ).toReal := ENNReal.toReal_mono hmul_fin.ne hmono
    _ = A * (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
        ENNReal.ofReal (min ‖x‖ 1) ∂μ).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal _hA]

/-- Under punctured convergence and a uniform first-moment bound, integrals of a bounded
continuous function which is quadratic at the origin converge. -/
lemma node_tendsto_integral_of_quadratic_zero
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : TendstoPunctured ν atTop ν₀)
    (hfin_n : ∀ n, ∫⁻ x, min ‖x‖ₑ 1 ∂ν n < ∞)
    (hfin₀ : ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ < ∞)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    {M C_f C₁ ρ : ℝ} (hM : 0 ≤ M) (hC_f : 0 ≤ C_f) (hC₁ : 0 ≤ C₁)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hf_bdd : ∀ x, |f x| ≤ M)
    (hf_bound : ∀ x, ‖x‖ ≤ ρ → |f x| ≤ C_f * ‖x‖ ^ 2)
    (hfirst : ∀ n, (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
      ENNReal.ofReal (min ‖x‖ 1) ∂ν n).toReal ≤ C₁) :
    Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂ν₀)) := by
  set C₀ : ℝ := (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
    ENNReal.ofReal (min ‖x‖ 1) ∂ν₀).toReal with hC₀_def
  have hC₀_nonneg : 0 ≤ C₀ := ENNReal.toReal_nonneg
  set Call : ℝ := max C₁ C₀ with hCall_def
  have hCall_nonneg : 0 ≤ Call := le_trans hC₁ (le_max_left _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex : ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ ρ ∧ (2 * C_f * Call) * δ < ε / 3 := by
    let δ0 : ℝ := ε / (6 * (2 * C_f * Call + 1))
    refine ⟨min (ρ / 4) δ0, ?_, ?_, ?_⟩
    · exact lt_min (by positivity) (div_pos hε (by positivity))
    · have : min (ρ / 4) δ0 ≤ ρ / 4 := min_le_left _ _
      nlinarith
    · have hδle : min (ρ / 4) δ0 ≤ δ0 := min_le_right _ _
      have hden : 0 < 6 * (2 * C_f * Call + 1) := by positivity
      have h1 : (2 * C_f * Call) * min (ρ / 4) δ0 ≤ (2 * C_f * Call) * δ0 :=
        mul_le_mul_of_nonneg_left hδle (by positivity)
      have h2 : (2 * C_f * Call) * δ0 = (2 * C_f * Call) * ε / (6 * (2 * C_f * Call + 1)) := by
        dsimp [δ0]; ring
      have h3 : (2 * C_f * Call) * ε / (6 * (2 * C_f * Call + 1)) < ε / 3 := by
        rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
        have hposden : 0 < 2 * C_f * Call + 1 := by positivity
        nlinarith [hε, hCall_nonneg, hC_f, hposden]
      exact lt_of_le_of_lt h1 (h2 ▸ h3)
  rcases hex with ⟨δ, hδ, h2δ, hδsmall⟩
  set ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => nodeNearCutoff (d := d) δ x
  have hψ_props := nodeNearCutoff_props (d := d) hδ
  have hψ_cont : Continuous ψ := hψ_props.1
  have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x => (hψ_props.2.1 x).1
  have hψ_le1 : ∀ x, ψ x ≤ 1 := fun x => (hψ_props.2.1 x).2
  set a : EuclideanSpace ℝ (Fin d) → ℝ := fun x => f x * (1 - ψ x)
  set b : EuclideanSpace ℝ (Fin d) → ℝ := fun x => f x * ψ x
  have ha_cont : Continuous a := hf_cont.mul (continuous_const.sub hψ_cont)
  have hb_cont : Continuous b := hf_cont.mul hψ_cont
  have ha_zero : ∀ᶠ x in 𝓝 0, a x = 0 := by
    have hball : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in 𝓝 0, ‖x‖ < δ := by
      have hcont : Tendsto (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) (𝓝 0) (𝓝 0) :=
        (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin d))).mono_right (by simp)
      exact hcont.eventually (Iio_mem_nhds hδ)
    filter_upwards [hball] with x hx
    have h1 : ψ x = 1 := hψ_props.2.2.1 x (le_of_lt hx)
    simp [a, h1]
  have ha_bdd : ∀ x, |a x| ≤ M := by
    intro x
    have hψ1 : 0 ≤ 1 - ψ x := by linarith [hψ_le1 x]
    have hψ2 : 1 - ψ x ≤ 1 := by linarith [hψ_nonneg x]
    calc
      |a x| = |f x| * (1 - ψ x) := by rw [abs_mul, abs_of_nonneg hψ1]
      _ ≤ |f x| * 1 := mul_le_mul_of_nonneg_left hψ2 (abs_nonneg _)
      _ = |f x| := mul_one _
      _ ≤ M := hf_bdd x
  have ha_conv := node_tendsto_integral_of_zero_near_zero hν hfin_n hfin₀ ha_cont ha_zero hM ha_bdd
  have hb_bound : ∀ x, |b x| ≤ (C_f * (2 * δ)) * min ‖x‖ 1 := by
    intro x
    by_cases hx : 2 * δ ≤ ‖x‖
    · have h0 : ψ x = 0 := hψ_props.2.2.2 x hx
      have : b x = 0 := by simp [b, h0]
      rw [this, abs_zero]
      exact mul_nonneg (mul_nonneg hC_f (by linarith)) (le_min (norm_nonneg x) zero_le_one)
    · have hx' : ‖x‖ < 2 * δ := lt_of_not_ge hx
      have hxρ : ‖x‖ ≤ ρ := by nlinarith [norm_nonneg x, hx', h2δ]
      have hx1 : ‖x‖ ≤ 1 := le_trans hxρ hρ1
      have hmin_lin : min ‖x‖ 1 = ‖x‖ := min_eq_left hx1
      have habsψ : |ψ x| ≤ 1 := by
        rw [abs_of_nonneg (hψ_nonneg x)]
        exact hψ_le1 x
      calc
        |b x| = |f x| * |ψ x| := by rw [abs_mul]
        _ ≤ |f x| * 1 := mul_le_mul_of_nonneg_left habsψ (abs_nonneg _)
        _ = |f x| := mul_one _
        _ ≤ C_f * ‖x‖ ^ 2 := hf_bound x hxρ
        _ ≤ C_f * (‖x‖ * (2 * δ)) := by
          have : ‖x‖ ^ 2 ≤ ‖x‖ * (2 * δ) := by nlinarith [norm_nonneg x, hx']
          exact mul_le_mul_of_nonneg_left this hC_f
        _ = (C_f * (2 * δ)) * min ‖x‖ 1 := by rw [hmin_lin]; ring
  have hInt_decomp (μ : Measure (EuclideanSpace ℝ (Fin d)))
      (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂μ < ∞) :
      Integrable a μ ∧ Integrable b μ ∧
        ∫ x, f x ∂μ = ∫ x, a x ∂μ + ∫ x, b x ∂μ := by
    have ha_zero_ball : ∀ x, ‖x‖ < δ → a x = 0 := by
      intro x hx
      have h1 : ψ x = 1 := hψ_props.2.2.1 x (le_of_lt hx)
      simp [a, h1]
    have ha_int : Integrable a μ :=
      node_integrable_of_bounded_of_zero_on_ball hfin ha_cont.aestronglyMeasurable hδ
        (fun x => by rw [Real.norm_eq_abs]; exact ha_bdd x) ha_zero_ball
    have hmin_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (C_f * (2 * δ)) * min ‖x‖ 1) μ :=
      (node_integrable_min_norm_one hfin).const_mul (C_f * (2 * δ))
    have hb_int : Integrable b μ :=
      Integrable.mono' hmin_int hb_cont.aestronglyMeasurable (ae_of_all _ hb_bound)
    have hsum : (fun x => f x) = fun x => a x + b x := by
      funext x
      dsimp [a, b]
      ring
    have hint : ∫ x, f x ∂μ = ∫ x, a x ∂μ + ∫ x, b x ∂μ := by
      rw [hsum, integral_add ha_int hb_int]
    exact ⟨ha_int, hb_int, hint⟩
  have h_decomp_n (n : ℕ) := hInt_decomp (ν n) (hfin_n n)
  have h_decomp₀ := hInt_decomp ν₀ hfin₀
  have ha_event : ∀ᶠ n in atTop, |(∫ x, a x ∂ν n) - (∫ x, a x ∂ν₀)| < ε / 3 := by
    have hball := ha_conv.eventually (Metric.ball_mem_nhds (∫ x, a x ∂ν₀) (by linarith : (0:ℝ) < ε / 3))
    simpa [Real.dist_eq] using hball
  rcases eventually_atTop.1 ha_event with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hA : |(∫ x, a x ∂ν n) - (∫ x, a x ∂ν₀)| < ε / 3 := hN n hn
  have hb_n : |∫ x, b x ∂ν n| ≤ (C_f * (2 * δ)) * C₁ := by
    have hsupp : ∀ x : EuclideanSpace ℝ (Fin d), ρ < ‖x‖ → b x = 0 := by
      intro x hx
      have hxδ : 2 * δ < ‖x‖ := lt_of_le_of_lt h2δ hx
      have hψ0 : ψ x = 0 := hψ_props.2.2.2 x (le_of_lt hxδ)
      simp [b, hψ0]
    have h := node_abs_integral_le_of_bound_min_on_ball (hfin_n n) hb_cont
      (h_decomp_n n).2.1 hρ (by positivity) hb_bound hsupp
    have hle : (C_f * (2 * δ)) * (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
        ENNReal.ofReal (min ‖x‖ 1) ∂ν n).toReal ≤ (C_f * (2 * δ)) * C₁ :=
      mul_le_mul_of_nonneg_left (hfirst n) (by positivity)
    exact h.trans hle
  have hb₀ : |∫ x, b x ∂ν₀| ≤ (C_f * (2 * δ)) * C₀ := by
    have hsupp : ∀ x : EuclideanSpace ℝ (Fin d), ρ < ‖x‖ → b x = 0 := by
      intro x hx
      have hxδ : 2 * δ < ‖x‖ := lt_of_le_of_lt h2δ hx
      have hψ0 : ψ x = 0 := hψ_props.2.2.2 x (le_of_lt hxδ)
      simp [b, hψ0]
    have h := node_abs_integral_le_of_bound_min_on_ball hfin₀ hb_cont
      (h_decomp₀).2.1 hρ (by positivity) hb_bound hsupp
    rw [hC₀_def]
    exact h
  have hb_n_small : |∫ x, b x ∂ν n| < ε / 3 := by
    have hle : (C_f * (2 * δ)) * C₁ ≤ (C_f * (2 * δ)) * Call :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have hlt : (C_f * (2 * δ)) * Call < ε / 3 := by
      have : (C_f * (2 * δ)) * Call = (2 * C_f * Call) * δ := by ring
      rw [this]
      exact hδsmall
    exact lt_of_le_of_lt (hb_n.trans hle) hlt
  have hb₀_small : |∫ x, b x ∂ν₀| < ε / 3 := by
    have hle : (C_f * (2 * δ)) * C₀ ≤ (C_f * (2 * δ)) * Call :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hlt : (C_f * (2 * δ)) * Call < ε / 3 := by
      have : (C_f * (2 * δ)) * Call = (2 * C_f * Call) * δ := by ring
      rw [this]
      exact hδsmall
    exact lt_of_le_of_lt (hb₀.trans hle) hlt
  have hrew : (∫ x, f x ∂ν n) - (∫ x, f x ∂ν₀) =
      ((∫ x, a x ∂ν n) - (∫ x, a x ∂ν₀)) +
        ((∫ x, b x ∂ν n) - (∫ x, b x ∂ν₀)) := by
    rw [(h_decomp_n n).2.2, h_decomp₀.2.2]
    ring
  rw [Real.dist_eq, hrew]
  calc
    |((∫ x, a x ∂ν n) - (∫ x, a x ∂ν₀)) + ((∫ x, b x ∂ν n) - (∫ x, b x ∂ν₀))|
        ≤ |(∫ x, a x ∂ν n) - (∫ x, a x ∂ν₀)| +
          |(∫ x, b x ∂ν n) - (∫ x, b x ∂ν₀)| := abs_add_le _ _
    _ ≤ |(∫ x, a x ∂ν n) - (∫ x, a x ∂ν₀)| +
          (|∫ x, b x ∂ν n| + |∫ x, b x ∂ν₀|) := by
        have : |(∫ x, b x ∂ν n) - (∫ x, b x ∂ν₀)| ≤
            |∫ x, b x ∂ν n| + |∫ x, b x ∂ν₀| := abs_sub _ _
        linarith
    _ < ε := by linarith

/-- For `s ≥ 0`, `|1 - exp(-s) - s| ≤ 2 s²`. -/
lemma node_abs_one_sub_exp_neg_sub_le (s : ℝ) (hs : 0 ≤ s) :
    |1 - Real.exp (-s) - s| ≤ 2 * s ^ 2 := by
  by_cases h1 : s ≤ 1
  · have h := Real.abs_exp_sub_one_sub_id_le (x := -s) (by rw [abs_neg, abs_of_nonneg hs]; exact h1)
    have heq : 1 - Real.exp (-s) - s = -(Real.exp (-s) - 1 - (-s)) := by ring
    rw [heq, abs_neg]
    nlinarith [sq_nonneg s]
  · have hs1 : 1 ≤ s := le_of_not_ge h1
    have h_exp_le : Real.exp (-s) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have h_exp_nonneg : 0 ≤ Real.exp (-s) := le_of_lt (Real.exp_pos _)
    have hbound : |1 - Real.exp (-s) - s| ≤ 1 + s := by
      have hinner : |1 - Real.exp (-s) - s| ≤ |1 - Real.exp (-s)| + s := by
        simpa [abs_of_nonneg hs] using abs_sub (1 - Real.exp (-s)) s
      have h1' : |1 - Real.exp (-s)| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      linarith
    have hsq : 1 + s ≤ 2 * s ^ 2 := by nlinarith [sq_nonneg (s - 1)]
    exact hbound.trans hsq

/-- The continuous remainder for the truncated orthant exponent at radius `h`, smoothed on the
annulus `(h - δ, h + δ)`. -/
noncomputable def nodeRemainderCont (h δ : ℝ) (u x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - Real.exp (-⟪u, nodeAbs x⟫) -
    (⟪u, nodeAbs x⟫ : ℝ) * nodeClamp ((h + δ - ‖x‖) / (2 * δ))

/-- The remainder in the orthant exponent with cutoff at radius `h`. -/
noncomputable def nodeRemainder (h : ℝ) (u x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - Real.exp (-⟪u, nodeAbs x⟫) -
    (⟪u, nodeAbs x⟫ : ℝ) * (if ‖x‖ ≤ h then 1 else 0)

/-- The smoothed remainder is continuous. -/
lemma continuous_nodeRemainderCont {h δ : ℝ} {u : EuclideanSpace ℝ (Fin d)} :
    Continuous (nodeRemainderCont (d := d) h δ u) := by
  unfold nodeRemainderCont
  have hinner : Continuous fun x : EuclideanSpace ℝ (Fin d) => ⟪u, nodeAbs x⟫ :=
    (continuous_const.inner continuous_nodeAbs)
  have hnorm : Continuous fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ := continuous_norm
  have hclamp : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
      nodeClamp ((h + δ - ‖x‖) / (2 * δ)) :=
    continuous_nodeClamp.comp ((continuous_const.sub hnorm).div_const _)
  exact (continuous_const.sub (Real.continuous_exp.comp hinner.neg)).sub (hinner.mul hclamp)

/-- Under punctured convergence and a uniform first-moment bound, the smoothed remainder
integrals converge. -/
lemma node_tendsto_integral_remainderCont
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : TendstoPunctured ν atTop ν₀)
    (hfin_n : ∀ n, ∫⁻ x, min ‖x‖ₑ 1 ∂ν n < ∞)
    (hfin₀ : ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ < ∞)
    {h δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < h)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d)
    {ρ C₁ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC₁ : 0 ≤ C₁)
    (hfirst : ∀ n, (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
      ENNReal.ofReal (min ‖x‖ 1) ∂ν n).toReal ≤ C₁) :
    Tendsto (fun n => ∫ x, nodeRemainderCont h δ u x ∂ν n) atTop
      (𝓝 (∫ x, nodeRemainderCont h δ u x ∂ν₀)) := by
  have hδpos : 0 < 2 * δ := by linarith
  have hδne : 2 * δ ≠ 0 := hδpos.ne'
  have hhd : 0 < h - δ := by linarith
  set f : EuclideanSpace ℝ (Fin d) → ℝ := nodeRemainderCont (d := d) h δ u
  have hf_cont : Continuous f := continuous_nodeRemainderCont
  -- inner product with `nodeAbs` is nonnegative
  have hinner_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪u, nodeAbs x⟫ := fun x =>
    inner_nonneg_of_mem_nonnegOrthant hu (nodeAbs_mem_nonnegOrthant x)
  -- global bound
  have hM_bound : ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ 1 + ‖u‖ * (h + δ) := by
    intro x
    set s : ℝ := ⟪u, nodeAbs x⟫
    have hs : 0 ≤ s := hinner_nonneg x
    have hψ_props : 0 ≤ nodeClamp ((h + δ - ‖x‖) / (2 * δ)) ∧
        nodeClamp ((h + δ - ‖x‖) / (2 * δ)) ≤ 1 :=
      ⟨nodeClamp_nonneg _, nodeClamp_le_one _⟩
    have h_exp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h_exp_nonneg : 0 ≤ Real.exp (-s) := le_of_lt (Real.exp_pos _)
    have hs_le : s ≤ ‖u‖ * ‖nodeAbs x‖ := by
      calc s ≤ |s| := le_abs_self s
        _ ≤ ‖u‖ * ‖nodeAbs x‖ := abs_real_inner_le_norm u (nodeAbs x)
    have hnorm_x : ‖nodeAbs x‖ = ‖x‖ := norm_nodeAbs x
    have h1 : |1 - Real.exp (-s)| ≤ 1 := by
      have : 0 ≤ 1 - Real.exp (-s) := by linarith
      rw [abs_of_nonneg this]
      linarith
    have h2 : |s * nodeClamp ((h + δ - ‖x‖) / (2 * δ))| ≤ ‖u‖ * (h + δ) := by
      rw [abs_mul, abs_of_nonneg hs, abs_of_nonneg hψ_props.1]
      by_cases hx : ‖x‖ ≤ h + δ
      · have hsbound : s ≤ ‖u‖ * (h + δ) := by
          calc s ≤ ‖u‖ * ‖nodeAbs x‖ := hs_le
            _ = ‖u‖ * ‖x‖ := by rw [hnorm_x]
            _ ≤ ‖u‖ * (h + δ) := mul_le_mul_of_nonneg_left hx (norm_nonneg u)
        calc s * nodeClamp ((h + δ - ‖x‖) / (2 * δ))
            ≤ s * 1 := mul_le_mul_of_nonneg_left hψ_props.2 hs
          _ = s := mul_one s
          _ ≤ ‖u‖ * (h + δ) := hsbound
      · have hx' : h + δ < ‖x‖ := lt_of_not_ge hx
        have harg : (h + δ - ‖x‖) / (2 * δ) ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg (by linarith) hδpos.le
        simp [nodeClamp_eq_zero_of_nonpos harg]
        exact mul_nonneg (norm_nonneg u) (by linarith)
    have hrew : f x = (1 - Real.exp (-s)) - s * nodeClamp ((h + δ - ‖x‖) / (2 * δ)) := rfl
    rw [hrew]
    calc
      |(1 - Real.exp (-s)) - s * nodeClamp ((h + δ - ‖x‖) / (2 * δ))|
          ≤ |1 - Real.exp (-s)| + |s * nodeClamp ((h + δ - ‖x‖) / (2 * δ))| := abs_sub _ _
      _ ≤ 1 + ‖u‖ * (h + δ) := add_le_add h1 h2
  -- local quadratic bound on the unit ball
  set C_f : ℝ := max (2 * ‖u‖ ^ 2) ((1 + ‖u‖) / (h - δ) ^ 2) with hC_f_def
  have hC_f_nonneg : 0 ≤ C_f := by
    apply le_trans _ (le_max_left _ _)
    positivity
  have hquad : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 →
      |f x| ≤ C_f * ‖x‖ ^ 2 := by
    intro x hx1
    set s : ℝ := ⟪u, nodeAbs x⟫
    have hs : 0 ≤ s := hinner_nonneg x
    have hs_le : s ≤ ‖u‖ * ‖x‖ := by
      calc s ≤ |s| := le_abs_self s
        _ ≤ ‖u‖ * ‖nodeAbs x‖ := abs_real_inner_le_norm u (nodeAbs x)
        _ = ‖u‖ * ‖x‖ := by rw [norm_nodeAbs]
    by_cases hx : ‖x‖ ≤ h - δ
    · have harg : 1 ≤ (h + δ - ‖x‖) / (2 * δ) := by
        rw [le_div_iff₀ hδpos]
        linarith
      have hclamp : nodeClamp ((h + δ - ‖x‖) / (2 * δ)) = 1 :=
        nodeClamp_eq_one_of_one_le harg
      have hrew : f x = 1 - Real.exp (-s) - s := by
        simp [f, nodeRemainderCont, s, hclamp]
      rw [hrew]
      have hq := node_abs_one_sub_exp_neg_sub_le s hs
      have hs2 : s ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
        have := pow_le_pow_left₀ hs hs_le 2
        simpa [mul_pow] using this
      calc
        |1 - Real.exp (-s) - s| ≤ 2 * s ^ 2 := hq
        _ ≤ 2 * (‖u‖ ^ 2 * ‖x‖ ^ 2) := by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖x‖]
        _ ≤ C_f * ‖x‖ ^ 2 := by
          have : 2 * ‖u‖ ^ 2 ≤ C_f := le_max_left _ _
          nlinarith [sq_nonneg ‖x‖]
    · have hx' : h - δ < ‖x‖ := lt_of_not_ge hx
      have hnorm_pos : 0 < ‖x‖ := lt_trans hhd hx'
      have hsq_ge : (h - δ) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have h_exp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h_exp_nonneg : 0 ≤ Real.exp (-s) := le_of_lt (Real.exp_pos _)
      have hψ_le1 : nodeClamp ((h + δ - ‖x‖) / (2 * δ)) ≤ 1 := nodeClamp_le_one _
      have hψ_nonneg : 0 ≤ nodeClamp ((h + δ - ‖x‖) / (2 * δ)) := nodeClamp_nonneg _
      have hs_le_u : s ≤ ‖u‖ := by
        calc s ≤ ‖u‖ * ‖x‖ := hs_le
          _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg u)
          _ = ‖u‖ := mul_one _
      have hbound1 : |1 - Real.exp (-s)| ≤ 1 := by
        have : 0 ≤ 1 - Real.exp (-s) := by linarith
        rw [abs_of_nonneg this]; linarith
      have hbound2 : |s * nodeClamp ((h + δ - ‖x‖) / (2 * δ))| ≤ ‖u‖ := by
        rw [abs_mul, abs_of_nonneg hs, abs_of_nonneg hψ_nonneg]
        calc s * nodeClamp ((h + δ - ‖x‖) / (2 * δ))
            ≤ s * 1 := mul_le_mul_of_nonneg_left hψ_le1 hs
          _ = s := mul_one s
          _ ≤ ‖u‖ := hs_le_u
      have hrew : f x = (1 - Real.exp (-s)) -
          s * nodeClamp ((h + δ - ‖x‖) / (2 * δ)) := rfl
      rw [hrew]
      have habs : |(1 - Real.exp (-s)) - s * nodeClamp ((h + δ - ‖x‖) / (2 * δ))| ≤ 1 + ‖u‖ := by
        calc
          _ ≤ |1 - Real.exp (-s)| + |s * nodeClamp ((h + δ - ‖x‖) / (2 * δ))| := abs_sub _ _
          _ ≤ 1 + ‖u‖ := add_le_add hbound1 hbound2
      have hCf : (1 + ‖u‖) / (h - δ) ^ 2 ≤ C_f := le_max_right _ _
      calc
        |(1 - Real.exp (-s)) - s * nodeClamp ((h + δ - ‖x‖) / (2 * δ))|
            ≤ 1 + ‖u‖ := habs
        _ = ((1 + ‖u‖) / (h - δ) ^ 2) * (h - δ) ^ 2 := by
          field_simp [ne_of_gt (sq_pos_of_pos hhd)]
        _ ≤ ((1 + ‖u‖) / (h - δ) ^ 2) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (div_nonneg (by positivity) (sq_nonneg _))
        _ ≤ C_f * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hCf (sq_nonneg _)
  have hM_pos : 0 ≤ 1 + ‖u‖ * (h + δ) := by
    have : 0 ≤ h + δ := by linarith
    nlinarith [norm_nonneg u]
  exact node_tendsto_integral_of_quadratic_zero hν hfin_n hfin₀ hf_cont
    (M := 1 + ‖u‖ * (h + δ)) (ρ := ρ) hM_pos hC_f_nonneg hC₁ hρ hρ1 hM_bound
    (fun x hx => hquad x (le_trans hx hρ1)) hfirst

/-- The mass of a thin annulus around the sphere of radius `h` tends to zero when the sphere has
zero mass. -/
lemma node_annulus_measure_tendsto_zero {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) {h : ℝ} (hh : 0 < h)
    (hsphere : ν {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = h} = 0) :
    Tendsto (fun m : ℕ => (ν {x : EuclideanSpace ℝ (Fin d) |
        h - h / (m + 3) < ‖x‖ ∧ ‖x‖ < h + h / (m + 3)}).toReal) atTop (𝓝 0) := by
  set S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m =>
    {x | h - h / (m + 3) < ‖x‖ ∧ ‖x‖ < h + h / (m + 3)} with hS_def
  have hmeas : ∀ m : ℕ, NullMeasurableSet (S m) ν := by
    intro m
    have hm1 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | h - h / (m + 3) < ‖x‖} :=
      measurableSet_lt measurable_const continuous_norm.measurable
    have hm2 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ < h + h / (m + 3)} :=
      measurableSet_lt continuous_norm.measurable measurable_const
    exact (hm1.inter hm2).nullMeasurableSet
  have hanti : Antitone S := by
    intro m n hmn x hx
    have hden : (0 : ℝ) < ((m : ℝ) + 3) := by positivity
    have hle : (m : ℝ) + 3 ≤ (n : ℝ) + 3 := by exact_mod_cast (show m + 3 ≤ n + 3 by omega)
    have hfrac : h / ((n : ℝ) + 3) ≤ h / ((m : ℝ) + 3) :=
      div_le_div_of_nonneg_left hh.le hden hle
    constructor
    · have : h - h / ((m : ℝ) + 3) ≤ h - h / ((n : ℝ) + 3) := by linarith
      exact lt_of_le_of_lt this hx.1
    · have : h + h / ((n : ℝ) + 3) ≤ h + h / ((m : ℝ) + 3) := by linarith
      exact lt_of_lt_of_le hx.2 this
  have hfin0 : ν (S 0) ≠ ∞ := by
    have hsub : S 0 ⊆ {x : EuclideanSpace ℝ (Fin d) | h / 3 ≤ ‖x‖} := by
      intro x hx
      have hx' : h - h / 3 < ‖x‖ := by simpa [S] using hx.1
      have : h / 3 ≤ ‖x‖ := by linarith [hh]
      exact this
    have hpos : 0 < h / 3 := by positivity
    exact ne_top_of_le_ne_top (node_measure_ge_lt_top hfin hpos).ne (measure_mono hsub)
  have hlim := tendsto_measure_iInter_atTop hmeas hanti ⟨0, hfin0⟩
  have hinter : (⋂ m : ℕ, S m) = {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = h} := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · intro hx
      apply le_antisymm
      · by_contra hlt
        have hlt' : h < ‖x‖ := lt_of_not_ge hlt
        have hpos' : 0 < ‖x‖ - h := by linarith
        obtain ⟨m, hm⟩ := exists_nat_gt (h / (‖x‖ - h) - 3)
        have hden : (0 : ℝ) < (m : ℝ) + 3 := by positivity
        have hmul : h / (‖x‖ - h) < (m : ℝ) + 3 := by linarith
        have hmul' : h < ((m : ℝ) + 3) * (‖x‖ - h) := (div_lt_iff₀ hpos').mp hmul
        have hbound : h / ((m : ℝ) + 3) < ‖x‖ - h := by
          rw [div_lt_iff₀ hden]
          linarith
        have hxS := hx m
        have hup : ‖x‖ < h + h / ((m : ℝ) + 3) := by simpa [S] using hxS.2
        linarith
      · by_contra hlt
        have hlt' : ‖x‖ < h := lt_of_not_ge hlt
        have hpos' : 0 < h - ‖x‖ := by linarith
        obtain ⟨m, hm⟩ := exists_nat_gt (h / (h - ‖x‖) - 3)
        have hden : (0 : ℝ) < (m : ℝ) + 3 := by positivity
        have hmul : h / (h - ‖x‖) < (m : ℝ) + 3 := by linarith
        have hmul' : h < ((m : ℝ) + 3) * (h - ‖x‖) := (div_lt_iff₀ hpos').mp hmul
        have hbound : h / ((m : ℝ) + 3) < h - ‖x‖ := by
          rw [div_lt_iff₀ hden]
          linarith
        have hxS := hx m
        have hlow : h - h / ((m : ℝ) + 3) < ‖x‖ := by simpa [S] using hxS.1
        linarith
    · intro hx m
      have hx' : ‖x‖ = h := hx
      have hpos' : 0 < h / ((m : ℝ) + 3) := div_pos hh (by positivity)
      dsimp [S]
      constructor
      · rw [hx']; linarith
      · rw [hx']; linarith
  have h0 : (0 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hreal := (ENNReal.tendsto_toReal h0).comp (by simpa [hinter, hsphere] using hlim)
  simpa [S, Function.comp_def] using hreal

/-- A continuous function bounded globally and quadratic on the unit ball is integrable against a
measure with finite `min ‖x‖ₑ 1` integral. -/
lemma node_integrable_of_quadratic {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂μ < ∞)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hf_bdd : ∀ x, |f x| ≤ M)
    (hf_quad : ∀ x, ‖x‖ ≤ 1 → |f x| ≤ C * ‖x‖ ^ 2) :
    Integrable f μ := by
  have hmin_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 * C) * min ‖x‖ 1) μ :=
    (node_integrable_min_norm_one hfin).const_mul (2 * C)
  set S : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 ≤ ‖x‖} with hS_def
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  have hSfin : μ S < ∞ := node_measure_ge_lt_top hfin zero_lt_one
  have hrestrict : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hSfin⟩
  have houtOn : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) => M) S μ :=
    Integrable.of_bound (aestronglyMeasurable_const) M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg hM])
  have hout_int : Integrable (S.indicator (fun _ : EuclideanSpace ℝ (Fin d) => M)) μ :=
    houtOn.integrable_indicator hS
  have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      (2 * C) * min ‖x‖ 1 + S.indicator (fun _ => M) x) μ :=
    hmin_int.add hout_int
  refine Integrable.mono' hg_int hf_meas (ae_of_all _ fun x => ?_)
  have hmin_nonneg : 0 ≤ min ‖x‖ 1 := le_min (norm_nonneg x) zero_le_one
  have hind_nonneg : 0 ≤ S.indicator (fun _ : EuclideanSpace ℝ (Fin d) => M) x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hM
    · rw [Set.indicator_of_notMem hx]
  by_cases hx : ‖x‖ ≤ 1
  · have hquad := hf_quad x hx
    have hsq : ‖x‖ ^ 2 ≤ 2 * min ‖x‖ 1 := by
      have hmin : min ‖x‖ 1 = ‖x‖ := min_eq_left hx
      rw [hmin]
      nlinarith [norm_nonneg x, hx]
    calc
      ‖f x‖ = |f x| := by simp [Real.norm_eq_abs]
      _ ≤ C * ‖x‖ ^ 2 := hquad
      _ ≤ C * (2 * min ‖x‖ 1) := by
        exact mul_le_mul_of_nonneg_left hsq hC
      _ = (2 * C) * min ‖x‖ 1 := by ring
      _ ≤ (2 * C) * min ‖x‖ 1 + S.indicator (fun _ : EuclideanSpace ℝ (Fin d) => M) x :=
        le_add_of_nonneg_right hind_nonneg
  · have hx' : x ∈ S := by
      simp [S, le_of_not_ge hx]
    rw [Set.indicator_of_mem hx']
    calc
      ‖f x‖ = |f x| := by simp [Real.norm_eq_abs]
      _ ≤ M := hf_bdd x
      _ ≤ (2 * C) * min ‖x‖ 1 + M := by
        have : 0 ≤ (2 * C) * min ‖x‖ 1 := mul_nonneg (by positivity) hmin_nonneg
        linarith

/-- Bounds for a remainder of the form `1 - exp(-⟨u,·⟩) - ⟨u,·⟩ * ψ`. -/
lemma node_remainder_form_bounds {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d)
    {a R : ℝ} (ha : 0 < a) (haR : a ≤ R)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    (hψ_one : ∀ x, ‖x‖ ≤ a → ψ x = 1)
    (hψ_zero : ∀ x, R < ‖x‖ → ψ x = 0) :
    (∀ x, |1 - Real.exp (-⟪u, nodeAbs x⟫) - (⟪u, nodeAbs x⟫ : ℝ) * ψ x| ≤
        1 + ‖u‖ * R) ∧
      (∀ x, ‖x‖ ≤ 1 →
        |1 - Real.exp (-⟪u, nodeAbs x⟫) - (⟪u, nodeAbs x⟫ : ℝ) * ψ x| ≤
          max (2 * ‖u‖ ^ 2) ((1 + ‖u‖) / a ^ 2) * ‖x‖ ^ 2) := by
  have hR_nonneg : 0 ≤ R := le_trans ha.le haR
  refine ⟨?_, ?_⟩
  · intro x
    set s : ℝ := ⟪u, nodeAbs x⟫
    have hs : 0 ≤ s := inner_nonneg_of_mem_nonnegOrthant hu (nodeAbs_mem_nonnegOrthant x)
    have hs_le : s ≤ ‖u‖ * ‖x‖ := by
      calc s ≤ |s| := le_abs_self s
        _ ≤ ‖u‖ * ‖nodeAbs x‖ := abs_real_inner_le_norm u (nodeAbs x)
        _ = ‖u‖ * ‖x‖ := by rw [norm_nodeAbs]
    have h_exp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h_exp_nonneg : 0 ≤ Real.exp (-s) := le_of_lt (Real.exp_pos _)
    have h1 : |1 - Real.exp (-s)| ≤ 1 := by
      have : 0 ≤ 1 - Real.exp (-s) := by linarith
      rw [abs_of_nonneg this]; linarith
    have h2 : |s * ψ x| ≤ ‖u‖ * R := by
      by_cases hx : R < ‖x‖
      · rw [hψ_zero x hx, mul_zero, abs_zero]
        exact mul_nonneg (norm_nonneg u) hR_nonneg
      · have hx' : ‖x‖ ≤ R := le_of_not_gt hx
        rw [abs_mul, abs_of_nonneg hs, abs_of_nonneg (hψ0 x)]
        calc s * ψ x ≤ s * 1 := mul_le_mul_of_nonneg_left (hψ1 x) hs
          _ = s := mul_one s
          _ ≤ ‖u‖ * R := le_trans hs_le (mul_le_mul_of_nonneg_left hx' (norm_nonneg u))
    calc
      |1 - Real.exp (-s) - s * ψ x| ≤ |1 - Real.exp (-s)| + |s * ψ x| := abs_sub _ _
      _ ≤ 1 + ‖u‖ * R := add_le_add h1 h2
  · intro x hx1
    set s : ℝ := ⟪u, nodeAbs x⟫
    have hs : 0 ≤ s := inner_nonneg_of_mem_nonnegOrthant hu (nodeAbs_mem_nonnegOrthant x)
    have hs_le : s ≤ ‖u‖ * ‖x‖ := by
      calc s ≤ |s| := le_abs_self s
        _ ≤ ‖u‖ * ‖nodeAbs x‖ := abs_real_inner_le_norm u (nodeAbs x)
        _ = ‖u‖ * ‖x‖ := by rw [norm_nodeAbs]
    have hC_nonneg : 0 ≤ max (2 * ‖u‖ ^ 2) ((1 + ‖u‖) / a ^ 2) := by
      apply le_trans _ (le_max_left _ _); positivity
    by_cases hx : ‖x‖ ≤ a
    · have hψx : ψ x = 1 := hψ_one x hx
      have hrew : 1 - Real.exp (-s) - s * ψ x = 1 - Real.exp (-s) - s := by rw [hψx, mul_one]
      rw [hrew]
      have hq := node_abs_one_sub_exp_neg_sub_le s hs
      have hs2 : s ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
        have := pow_le_pow_left₀ hs hs_le 2
        simpa [mul_pow] using this
      calc
        |1 - Real.exp (-s) - s| ≤ 2 * s ^ 2 := hq
        _ ≤ 2 * (‖u‖ ^ 2 * ‖x‖ ^ 2) := by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖x‖]
        _ ≤ max (2 * ‖u‖ ^ 2) ((1 + ‖u‖) / a ^ 2) * ‖x‖ ^ 2 := by
          have : 2 * ‖u‖ ^ 2 ≤ max (2 * ‖u‖ ^ 2) ((1 + ‖u‖) / a ^ 2) := le_max_left _ _
          nlinarith [sq_nonneg ‖x‖]
    · have hx' : a < ‖x‖ := lt_of_not_ge hx
      have hsq_ge : a ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have h_exp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h_exp_nonneg : 0 ≤ Real.exp (-s) := le_of_lt (Real.exp_pos _)
      have h1 : |1 - Real.exp (-s)| ≤ 1 := by
        have : 0 ≤ 1 - Real.exp (-s) := by linarith
        rw [abs_of_nonneg this]; linarith
      have h2 : |s * ψ x| ≤ ‖u‖ := by
        rw [abs_mul, abs_of_nonneg hs, abs_of_nonneg (hψ0 x)]
        calc s * ψ x ≤ s * 1 := mul_le_mul_of_nonneg_left (hψ1 x) hs
          _ = s := mul_one s
          _ ≤ ‖u‖ * ‖x‖ := hs_le
          _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg u)
          _ = ‖u‖ := mul_one _
      have habs : |1 - Real.exp (-s) - s * ψ x| ≤ 1 + ‖u‖ := by
        calc
          _ ≤ |1 - Real.exp (-s)| + |s * ψ x| := abs_sub _ _
          _ ≤ 1 + ‖u‖ := add_le_add h1 h2
      have hCf : (1 + ‖u‖) / a ^ 2 ≤ max (2 * ‖u‖ ^ 2) ((1 + ‖u‖) / a ^ 2) := le_max_right _ _
      calc
        |1 - Real.exp (-s) - s * ψ x| ≤ 1 + ‖u‖ := habs
        _ = ((1 + ‖u‖) / a ^ 2) * a ^ 2 := by
          field_simp [ne_of_gt (sq_pos_of_pos ha)]
        _ ≤ ((1 + ‖u‖) / a ^ 2) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (div_nonneg (by positivity) (sq_nonneg _))
        _ ≤ max (2 * ‖u‖ ^ 2) ((1 + ‖u‖) / a ^ 2) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hCf (sq_nonneg _)

/-- Pointwise comparison between the sharp and smoothed remainders. -/
lemma node_abs_nodeRemainder_sub_nodeRemainderCont_le {h δ : ℝ} (hδ : 0 < δ)
    (h2δ : 2 * δ < h) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d)
    (x : EuclideanSpace ℝ (Fin d)) :
    |nodeRemainder h u x - nodeRemainderCont h δ u x| ≤
      ‖u‖ * (h + δ) * nodeAnnulusTest h δ x := by
  have h2δpos : 0 < 2 * δ := by linarith
  set s : ℝ := ⟪u, nodeAbs x⟫
  have hs : 0 ≤ s := inner_nonneg_of_mem_nonnegOrthant hu (nodeAbs_mem_nonnegOrthant x)
  set b : ℝ := if ‖x‖ ≤ h then 1 else 0
  set ψ : ℝ := nodeClamp ((h + δ - ‖x‖) / (2 * δ))
  have hψ0 : 0 ≤ ψ := nodeClamp_nonneg _
  have hψ1 : ψ ≤ 1 := nodeClamp_le_one _
  have hrew : nodeRemainder h u x - nodeRemainderCont h δ u x = s * (ψ - b) := by
    unfold nodeRemainder nodeRemainderCont
    dsimp [b, ψ, s]
    ring
  rw [hrew, abs_mul, abs_of_nonneg hs]
  by_cases hx1 : ‖x‖ ≤ h - δ
  · have hxh : ‖x‖ ≤ h := by linarith
    have hb : b = 1 := by simp [b, hxh]
    have harg : 1 ≤ (h + δ - ‖x‖) / (2 * δ) := by
      rw [le_div_iff₀ h2δpos]
      linarith
    have hψ : ψ = 1 := nodeClamp_eq_one_of_one_le harg
    rw [hb, hψ, sub_self, abs_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg u) (by linarith)) (mul_nonneg (nodeClamp_nonneg _) (nodeClamp_nonneg _))
  · have hx1' : h - δ < ‖x‖ := lt_of_not_ge hx1
    by_cases hx2 : h + δ ≤ ‖x‖
    · have hb : b = 0 := by
        have : ¬ ‖x‖ ≤ h := by linarith
        simp [b, this]
      have hψ : ψ = 0 := nodeClamp_eq_zero_of_nonpos (by
        apply div_nonpos_of_nonpos_of_nonneg (by linarith) h2δpos.le)
      rw [hb, hψ, sub_self, abs_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg u) (by linarith)) (mul_nonneg (nodeClamp_nonneg _) (nodeClamp_nonneg _))
    · have hx2' : ‖x‖ < h + δ := lt_of_not_ge hx2
      have hann : nodeAnnulusTest h δ x = 1 := by
        unfold nodeAnnulusTest
        have harg1 : 1 ≤ (‖x‖ - (h - 2 * δ)) / δ := by
          rw [le_div_iff₀ hδ]; linarith
        have harg2 : 1 ≤ ((h + 2 * δ) - ‖x‖) / δ := by
          rw [le_div_iff₀ hδ]; linarith
        rw [nodeClamp_eq_one_of_one_le harg1, nodeClamp_eq_one_of_one_le harg2, mul_one]
      have hbψ : |b - ψ| ≤ 1 := by
        rw [abs_le]
        constructor
        · have hb0 : 0 ≤ b := by by_cases h : ‖x‖ ≤ h <;> simp [b, h]
          have hb1 : b ≤ 1 := by by_cases h : ‖x‖ ≤ h <;> simp [b, h]
          linarith
        · have hb0 : 0 ≤ b := by by_cases h : ‖x‖ ≤ h <;> simp [b, h]
          have hb1 : b ≤ 1 := by by_cases h : ‖x‖ ≤ h <;> simp [b, h]
          linarith
      have hs_le : s ≤ ‖u‖ * (h + δ) := by
        calc s ≤ |s| := le_abs_self s
          _ ≤ ‖u‖ * ‖nodeAbs x‖ := abs_real_inner_le_norm u (nodeAbs x)
          _ = ‖u‖ * ‖x‖ := by rw [norm_nodeAbs]
          _ ≤ ‖u‖ * (h + δ) := mul_le_mul_of_nonneg_left hx2'.le (norm_nonneg u)
      rw [hann, mul_one]
      calc
        s * |ψ - b| ≤ s * 1 := mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using hbψ) hs
        _ = s := mul_one s
        _ ≤ ‖u‖ * (h + δ) := hs_le

/-- Difference of the sharp and smoothed remainder integrals, bounded by the annulus test. -/
lemma node_abs_integral_remainder_sub_cont_le {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂μ < ∞)
    {h δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < h)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    |∫ x, nodeRemainder h u x ∂μ - ∫ x, nodeRemainderCont h δ u x ∂μ| ≤
      ‖u‖ * (h + δ) * (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ x) ∂μ).toReal := by
  have hhd : 0 < h - δ := by linarith
  have hhR : h - δ ≤ h + δ := by linarith
  have hR_pos : 0 ≤ h + δ := by linarith
  have hψ_cont_props : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      nodeClamp ((h + δ - ‖x‖) / (2 * δ))) :=
    continuous_nodeClamp.comp ((continuous_const.sub continuous_norm).div_const _)
  have hψ_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ nodeClamp ((h + δ - ‖x‖) / (2 * δ)) :=
    fun x => nodeClamp_nonneg _
  have hψ_le1 : ∀ x : EuclideanSpace ℝ (Fin d), nodeClamp ((h + δ - ‖x‖) / (2 * δ)) ≤ 1 :=
    fun x => nodeClamp_le_one _
  have hψ_one : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ h - δ →
      nodeClamp ((h + δ - ‖x‖) / (2 * δ)) = 1 := by
    intro x hx
    apply nodeClamp_eq_one_of_one_le
    rw [le_div_iff₀ (by linarith : 0 < 2 * δ)]
    linarith
  have hψ_zero : ∀ x : EuclideanSpace ℝ (Fin d), h + δ < ‖x‖ →
      nodeClamp ((h + δ - ‖x‖) / (2 * δ)) = 0 := by
    intro x hx
    apply nodeClamp_eq_zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hstep0 : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ (if ‖x‖ ≤ h then (1 : ℝ) else 0) := by
    intro x; by_cases hx : ‖x‖ ≤ h <;> simp [hx]
  have hstep1 : ∀ x : EuclideanSpace ℝ (Fin d), (if ‖x‖ ≤ h then (1 : ℝ) else 0) ≤ 1 := by
    intro x; by_cases hx : ‖x‖ ≤ h <;> simp [hx]
  have hstep_one : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ h →
      (if ‖x‖ ≤ h then (1 : ℝ) else 0) = 1 := by intro x hx; simp [hx]
  have hstep_zero : ∀ x : EuclideanSpace ℝ (Fin d), h + δ < ‖x‖ →
      (if ‖x‖ ≤ h then (1 : ℝ) else 0) = 0 := by
    intro x hx
    have hx' : ¬ ‖x‖ ≤ h := by linarith
    simp [hx']
  have hbounds_step0 : ∀ x, |nodeRemainder h u x| ≤ 1 + ‖u‖ * (h + δ) := by
    have hs := node_remainder_form_bounds hu (a := h) (R := h + δ) (by linarith)
      (by linarith) hstep0 hstep1 hstep_one hstep_zero
    exact hs.1
  have hbounds_step1 : ∀ x, ‖x‖ ≤ 1 →
      |nodeRemainder h u x| ≤ max (2 * ‖u‖ ^ 2) ((1 + ‖u‖) / h ^ 2) * ‖x‖ ^ 2 := by
    have hs := node_remainder_form_bounds hu (a := h) (R := h + δ) (by linarith)
      (by linarith) hstep0 hstep1 hstep_one hstep_zero
    exact hs.2
  have hrem_meas : AEStronglyMeasurable (nodeRemainder (d := d) h u) μ := by
    unfold nodeRemainder
    have hinner : Measurable fun x : EuclideanSpace ℝ (Fin d) => ⟪u, nodeAbs x⟫ :=
      (continuous_const.inner continuous_nodeAbs).measurable
    have hstep : Measurable fun x : EuclideanSpace ℝ (Fin d) => (if ‖x‖ ≤ h then (1 : ℝ) else 0) :=
      measurable_const.ite (measurableSet_le continuous_norm.measurable measurable_const)
        measurable_const
    exact (measurable_const.sub ((Real.continuous_exp.measurable).comp hinner.neg)).sub
      (hinner.mul hstep) |>.aestronglyMeasurable
  have hM_pos : 0 ≤ 1 + ‖u‖ * (h + δ) := by
    have : 0 ≤ h + δ := by linarith
    nlinarith [norm_nonneg u]
  have hC_rem : 0 ≤ max (2 * ‖u‖ ^ 2) ((1 + ‖u‖) / h ^ 2) :=
    le_trans (by positivity) (le_max_left _ _)
  have hC_cont : 0 ≤ max (2 * ‖u‖ ^ 2) ((1 + ‖u‖) / (h - δ) ^ 2) :=
    le_trans (by positivity) (le_max_left _ _)
  have hrem_int : Integrable (nodeRemainder h u) μ :=
    node_integrable_of_quadratic hfin hrem_meas hM_pos hC_rem
      (by intro x; exact hbounds_step0 x) hbounds_step1
  have hcont_int : Integrable (nodeRemainderCont h δ u) μ := by
    refine node_integrable_of_quadratic hfin continuous_nodeRemainderCont.aestronglyMeasurable
      hM_pos hC_cont ?_ ?_
    · intro x
      have hglobal := (node_remainder_form_bounds (a := h - δ) (R := h + δ) hu hhd hhR hψ_nonneg hψ_le1 hψ_one hψ_zero).1 x
      simpa [nodeRemainderCont] using hglobal
    · intro x hx
      have hquad := (node_remainder_form_bounds (a := h - δ) (R := h + δ) hu hhd hhR hψ_nonneg hψ_le1 hψ_one hψ_zero).2 x hx
      simpa [nodeRemainderCont] using hquad
  have hdiff : Integrable (fun x => nodeRemainder h u x - nodeRemainderCont h δ u x) μ :=
    hrem_int.sub hcont_int
  have htest_zero_ball : ∀ x, ‖x‖ < h - 2 * δ → nodeAnnulusTest (d := d) h δ x = 0 := by
    intro x hx
    unfold nodeAnnulusTest
    have harg : (‖x‖ - (h - 2 * δ)) / δ < 0 := by
      apply div_neg_of_neg_of_pos _ hδ
      linarith
    simp [nodeClamp_eq_zero_of_nonpos (le_of_lt harg)]
  have htest_bdd : ∀ x, ‖nodeAnnulusTest (d := d) h δ x‖ ≤ 1 := by
    intro x
    have hnn : 0 ≤ nodeAnnulusTest (d := d) h δ x := by
      unfold nodeAnnulusTest; exact mul_nonneg (nodeClamp_nonneg _) (nodeClamp_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold nodeAnnulusTest
    calc
      nodeClamp _ * nodeClamp _ ≤ 1 * 1 := by
        apply mul_le_mul (nodeClamp_le_one _) (nodeClamp_le_one _)
          (nodeClamp_nonneg _) zero_le_one
      _ = 1 := mul_one _
  have hconst_test_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      ‖u‖ * (h + δ) * nodeAnnulusTest h δ x) μ := by
    have htest_int : Integrable (nodeAnnulusTest (d := d) h δ) μ :=
      node_integrable_of_bounded_of_zero_on_ball hfin
        (by
          unfold nodeAnnulusTest
          exact ((continuous_nodeClamp.comp
            (((continuous_norm.sub continuous_const).div_const δ))).mul
            (continuous_nodeClamp.comp
              (((continuous_const.sub continuous_norm).div_const δ)))).aestronglyMeasurable)
        (by linarith : 0 < h - 2 * δ)
        (by intro x; rw [Real.norm_eq_abs]; exact htest_bdd x) htest_zero_ball
    exact htest_int.const_mul _
  have hpoint : ∀ x, |nodeRemainder h u x - nodeRemainderCont h δ u x| ≤
      ‖u‖ * (h + δ) * nodeAnnulusTest h δ x :=
    fun x => node_abs_nodeRemainder_sub_nodeRemainderCont_le hδ h2δ hu x
  have h1 : |∫ x, nodeRemainder h u x ∂μ - ∫ x, nodeRemainderCont h δ u x ∂μ| =
      |∫ x, (nodeRemainder h u x - nodeRemainderCont h δ u x) ∂μ| := by
    rw [integral_sub hrem_int hcont_int]
  rw [h1]
  have h2 : |∫ x, (nodeRemainder h u x - nodeRemainderCont h δ u x) ∂μ| ≤
      ∫ x, |nodeRemainder h u x - nodeRemainderCont h δ u x| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := μ) (f := fun x => nodeRemainder h u x - nodeRemainderCont h δ u x)
  have h3 : ∫ x, |nodeRemainder h u x - nodeRemainderCont h δ u x| ∂μ ≤
      ∫ x, ‖u‖ * (h + δ) * nodeAnnulusTest h δ x ∂μ :=
    integral_mono hdiff.abs hconst_test_int hpoint
  have h4 : ∫ x, ‖u‖ * (h + δ) * nodeAnnulusTest h δ x ∂μ =
      ‖u‖ * (h + δ) * ∫ x, nodeAnnulusTest h δ x ∂μ := by
    rw [integral_const_mul]
  have h5 : ∫ x, nodeAnnulusTest (d := d) h δ x ∂μ =
      (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ x) ∂μ).toReal := by
    refine integral_eq_lintegral_of_nonneg_ae (ae_of_all μ fun x => ?_) ?_
    · unfold nodeAnnulusTest; exact mul_nonneg (nodeClamp_nonneg _) (nodeClamp_nonneg _)
    · unfold nodeAnnulusTest
      exact (((continuous_nodeClamp.comp
        (((continuous_norm.sub continuous_const).div_const δ))).mul
        (continuous_nodeClamp.comp
          (((continuous_const.sub continuous_norm).div_const δ)))).aestronglyMeasurable)
  calc
    |∫ x, (nodeRemainder h u x - nodeRemainderCont h δ u x) ∂μ|
        ≤ ∫ x, |nodeRemainder h u x - nodeRemainderCont h δ u x| ∂μ := h2
    _ ≤ ∫ x, ‖u‖ * (h + δ) * nodeAnnulusTest h δ x ∂μ := h3
    _ = ‖u‖ * (h + δ) * ∫ x, nodeAnnulusTest h δ x ∂μ := h4
    _ = ‖u‖ * (h + δ) * (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ x) ∂μ).toReal := by
      rw [h5]

/-- Under punctured convergence, the sharp remainder integrals converge when the limiting Lévy
measure does not charge the sphere of radius `h`. -/
lemma node_tendsto_integral_remainder
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : TendstoPunctured ν atTop ν₀)
    (hfin_n : ∀ n, ∫⁻ x, min ‖x‖ₑ 1 ∂ν n < ∞)
    (hfin₀ : ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ < ∞)
    {h : ℝ} (hh : 0 < h)
    (hsphere : ν₀ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = h} = 0)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d)
    {ρ C₁ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC₁ : 0 ≤ C₁)
    (hfirst : ∀ n, (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
      ENNReal.ofReal (min ‖x‖ 1) ∂ν n).toReal ≤ C₁) :
    Tendsto (fun n => ∫ x, nodeRemainder h u x ∂ν n) atTop
      (𝓝 (∫ x, nodeRemainder h u x ∂ν₀)) := by
  by_cases hu0 : u = 0
  · subst hu0
    simp [nodeRemainder]
  have hnorm_u_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let δ : ℕ → ℝ := fun m => h / (2 * ((m : ℝ) + 3))
  have hδ_pos : ∀ m : ℕ, 0 < δ m := by
    intro m; dsimp [δ]; positivity
  have hδ2 : ∀ m : ℕ, 2 * δ m < h := by
    intro m
    dsimp [δ]
    have hden : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have hrew : 2 * (h / (2 * ((m : ℝ) + 3))) = h / ((m : ℝ) + 3) := by
      field_simp
    rw [hrew, div_lt_iff₀ hden]
    nlinarith
  have hS_tend := node_annulus_measure_tendsto_zero hfin₀ hh hsphere
  set C_ann : ℝ := ‖u‖ * (2 * h) with hC_ann_def
  have hC_ann_pos : 0 < C_ann := mul_pos hnorm_u_pos (by linarith)
  -- The annulus test is dominated by the indicator of the thin annulus `S m`.
  have htest_le_S : ∀ (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))),
      ∫⁻ x, min ‖x‖ₑ 1 ∂μ < ∞ →
      (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h (δ m) x) ∂μ).toReal ≤
        (μ {x : EuclideanSpace ℝ (Fin d) |
          h - h / ((m : ℝ) + 3) < ‖x‖ ∧ ‖x‖ < h + h / ((m : ℝ) + 3)}).toReal := by
    intro m μ hfinμ
    set S : Set (EuclideanSpace ℝ (Fin d)) :=
      {x | h - h / ((m : ℝ) + 3) < ‖x‖ ∧ ‖x‖ < h + h / ((m : ℝ) + 3)} with hS_def
    have hpt : (fun x : EuclideanSpace ℝ (Fin d) =>
          ENNReal.ofReal (nodeAnnulusTest h (δ m) x)) ≤
        fun x => S.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      intro x
      dsimp only
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        have hnn : 0 ≤ nodeAnnulusTest (d := d) h (δ m) x := by
          unfold nodeAnnulusTest; exact mul_nonneg (nodeClamp_nonneg _) (nodeClamp_nonneg _)
        have hle1 : nodeAnnulusTest (d := d) h (δ m) x ≤ 1 := by
          unfold nodeAnnulusTest
          calc
            nodeClamp _ * nodeClamp _ ≤ 1 * 1 := by
              apply mul_le_mul (nodeClamp_le_one _) (nodeClamp_le_one _)
                (nodeClamp_nonneg _) zero_le_one
            _ = 1 := mul_one _
        exact ENNReal.ofReal_le_one.mpr hle1
      · rw [Set.indicator_of_notMem hx]
        have hzero : nodeAnnulusTest (d := d) h (δ m) x = 0 := by
          unfold nodeAnnulusTest
          have hδm : 2 * δ m = h / ((m : ℝ) + 3) := by
            dsimp [δ]; field_simp
          by_cases hlow : ‖x‖ ≤ h - 2 * δ m
          · have harg : (‖x‖ - (h - 2 * δ m)) / δ m ≤ 0 := by
              apply div_nonpos_of_nonpos_of_nonneg _ (hδ_pos m).le
              linarith
            simp [nodeClamp_eq_zero_of_nonpos harg]
          · have hlow' : h - 2 * δ m < ‖x‖ := lt_of_not_ge hlow
            have hhigh : h + 2 * δ m ≤ ‖x‖ := by
              by_contra hcontra
              have hlt : ‖x‖ < h + 2 * δ m := lt_of_not_ge hcontra
              apply hx
              dsimp [S, hS_def]
              constructor
              · rwa [← hδm]
              · rwa [← hδm]
            have harg : ((h + 2 * δ m) - ‖x‖) / δ m ≤ 0 := by
              apply div_nonpos_of_nonpos_of_nonneg _ (hδ_pos m).le
              linarith
            simp [nodeClamp_eq_zero_of_nonpos harg]
        simp [hzero]
    have hle_lin : ∫⁻ x, ENNReal.ofReal (nodeAnnulusTest h (δ m) x) ∂μ ≤
        ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := lintegral_mono hpt
    have hSfin : μ S < ∞ := by
      have hsub : S ⊆ {x : EuclideanSpace ℝ (Fin d) | h / 2 ≤ ‖x‖} := by
        intro x hx
        have hden : (0 : ℝ) < (m : ℝ) + 3 := by positivity
        have hfrac : h / ((m : ℝ) + 3) ≤ h / 3 := by
          apply div_le_div_of_nonneg_left hh.le (by norm_num) (by
            have : (3 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
            linarith)
        have hx' : h - h / ((m : ℝ) + 3) < ‖x‖ := hx.1
        have : h / 2 ≤ h - h / ((m : ℝ) + 3) := by linarith
        exact le_trans this hx'.le
      exact lt_of_le_of_lt (measure_mono hsub) (node_measure_ge_lt_top hfinμ (by positivity))
    have hrhs : ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ = μ S := by
      rw [lintegral_indicator_const (by
        have hm1 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | h - h / ((m : ℝ) + 3) < ‖x‖} :=
          measurableSet_lt measurable_const continuous_norm.measurable
        have hm2 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ < h + h / ((m : ℝ) + 3)} :=
          measurableSet_lt continuous_norm.measurable measurable_const
        exact hm1.inter hm2)]
      simp
    exact ENNReal.toReal_mono hSfin.ne (by rw [← hrhs]; exact hle_lin)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall : ∀ᶠ m : ℕ in atTop,
      C_ann * (ν₀ {x : EuclideanSpace ℝ (Fin d) |
        h - h / ((m : ℝ) + 3) < ‖x‖ ∧ ‖x‖ < h + h / ((m : ℝ) + 3)}).toReal < ε / 8 := by
    have hmul := hS_tend.const_mul C_ann
    exact hmul.eventually (Iio_mem_nhds (by linarith))
  rcases eventually_atTop.1 hsmall with ⟨m₀, hm₀⟩
  have hm_tail : C_ann * (ν₀ {x : EuclideanSpace ℝ (Fin d) |
        h - h / ((m₀ : ℝ) + 3) < ‖x‖ ∧ ‖x‖ < h + h / ((m₀ : ℝ) + 3)}).toReal < ε / 8 :=
    hm₀ m₀ le_rfl
  set δ₀ : ℝ := δ m₀ with hδ₀_def
  have hδ₀_pos : 0 < δ₀ := hδ_pos m₀
  have h2δ₀ : 2 * δ₀ < h := hδ2 m₀
  have hcont_conv := node_tendsto_integral_remainderCont hν hfin_n hfin₀ hδ₀_pos h2δ₀ hu hρ hρ1 hC₁ hfirst
  have hcont_event : ∀ᶠ n in atTop,
      |(∫ x, nodeRemainderCont h δ₀ u x ∂ν n) - (∫ x, nodeRemainderCont h δ₀ u x ∂ν₀)| < ε / 4 := by
    have hball := hcont_conv.eventually (Metric.ball_mem_nhds
      (∫ x, nodeRemainderCont h δ₀ u x ∂ν₀) (by linarith : (0:ℝ) < ε / 4))
    simpa [Real.dist_eq] using hball
  set S₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | h - h / ((m₀ : ℝ) + 3) < ‖x‖ ∧ ‖x‖ < h + h / ((m₀ : ℝ) + 3)} with hS₀_def
  have hS₀fin : ν₀ S₀ < ∞ := by
    have htest_fin := htest_le_S m₀ ν₀ hfin₀
    -- use `node_measure_ge_lt_top` via subset as before
    have hsub : S₀ ⊆ {x : EuclideanSpace ℝ (Fin d) | h / 2 ≤ ‖x‖} := by
      intro x hx
      have hden : (0 : ℝ) < (m₀ : ℝ) + 3 := by positivity
      have hfrac : h / ((m₀ : ℝ) + 3) ≤ h / 3 := by
        apply div_le_div_of_nonneg_left hh.le (by norm_num)
        have : (3 : ℝ) ≤ (m₀ : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m₀]
        linarith
      have : h / 2 ≤ h - h / ((m₀ : ℝ) + 3) := by linarith
      exact le_trans this hx.1.le
    exact lt_of_le_of_lt (measure_mono hsub) (node_measure_ge_lt_top hfin₀ (by positivity))
  have htest_punct := isPuncturedTest_nodeAnnulusTest (d := d) (h := h) (δ := δ₀) hδ₀_pos h2δ₀
  have hU_conv : Tendsto (fun n : ℕ =>
      (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ₀ x) ∂ν n).toReal) atTop
      (𝓝 ((∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ₀ x) ∂ν₀).toReal)) := by
    have hlin := hν (nodeAnnulusTest (d := d) h δ₀) htest_punct
    have hfin_U : (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ₀ x) ∂ν₀) < ∞ :=
      lt_of_le_of_lt (lintegral_mono (f := fun x => ENNReal.ofReal (nodeAnnulusTest h δ₀ x))
        (g := fun x => S₀.indicator (fun _ => (1 : ℝ≥0∞)) x) (by
          -- same domination as above
          intro x
          dsimp only
          by_cases hx : x ∈ S₀
          · rw [Set.indicator_of_mem hx]
            have hnn : 0 ≤ nodeAnnulusTest (d := d) h δ₀ x := by
              unfold nodeAnnulusTest; exact mul_nonneg (nodeClamp_nonneg _) (nodeClamp_nonneg _)
            have hle1 : nodeAnnulusTest (d := d) h δ₀ x ≤ 1 := by
              unfold nodeAnnulusTest
              calc
                nodeClamp _ * nodeClamp _ ≤ 1 * 1 := by
                  apply mul_le_mul (nodeClamp_le_one _) (nodeClamp_le_one _)
                    (nodeClamp_nonneg _) zero_le_one
                _ = 1 := mul_one _
            exact ENNReal.ofReal_le_one.mpr hle1
          · rw [Set.indicator_of_notMem hx]
            have hzero : nodeAnnulusTest (d := d) h δ₀ x = 0 := by
              unfold nodeAnnulusTest
              have hδm : 2 * δ₀ = h / ((m₀ : ℝ) + 3) := by
                dsimp [δ₀, δ]; field_simp
              by_cases hlow : ‖x‖ ≤ h - 2 * δ₀
              · have harg : (‖x‖ - (h - 2 * δ₀)) / δ₀ ≤ 0 := by
                  apply div_nonpos_of_nonpos_of_nonneg _ hδ₀_pos.le
                  linarith
                simp [nodeClamp_eq_zero_of_nonpos harg]
              · have hlow' : h - 2 * δ₀ < ‖x‖ := lt_of_not_ge hlow
                have hhigh : h + 2 * δ₀ ≤ ‖x‖ := by
                  by_contra hcontra
                  have hlt : ‖x‖ < h + 2 * δ₀ := lt_of_not_ge hcontra
                  apply hx
                  dsimp [S₀, hS₀_def]
                  constructor <;> rwa [← hδm]
                have harg : ((h + 2 * δ₀) - ‖x‖) / δ₀ ≤ 0 := by
                  apply div_nonpos_of_nonpos_of_nonneg _ hδ₀_pos.le
                  linarith
                simp [nodeClamp_eq_zero_of_nonpos harg]
            simp [hzero]))
        (by
          rw [lintegral_indicator_const (by
            have hm1 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | h - h / ((m₀ : ℝ) + 3) < ‖x‖} :=
              measurableSet_lt measurable_const continuous_norm.measurable
            have hm2 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ < h + h / ((m₀ : ℝ) + 3)} :=
              measurableSet_lt continuous_norm.measurable measurable_const
            exact hm1.inter hm2)]
          simp [hS₀fin])
    have hreal := (ENNReal.tendsto_toReal hfin_U.ne).comp hlin
    exact hreal
  have hU₀_le : (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ₀ x) ∂ν₀).toReal ≤
      (ν₀ S₀).toReal := by
    have := htest_le_S m₀ ν₀ hfin₀
    simpa [S₀, δ₀] using this
  have hU_event : ∀ᶠ n in atTop,
      (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ₀ x) ∂ν n).toReal <
        (ν₀ S₀).toReal + ε / (4 * C_ann) := by
    have hpos : 0 < ε / (4 * C_ann) := by positivity
    have hlt : (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ₀ x) ∂ν₀).toReal <
        (ν₀ S₀).toReal + ε / (4 * C_ann) := by linarith
    exact hU_conv.eventually (Iio_mem_nhds hlt)
  rcases eventually_atTop.1 (hcont_event.and hU_event) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hcont_small : |(∫ x, nodeRemainderCont h δ₀ u x ∂ν n) -
      (∫ x, nodeRemainderCont h δ₀ u x ∂ν₀)| < ε / 4 := (hN n hn).1
  have hU_small : (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ₀ x) ∂ν n).toReal <
      (ν₀ S₀).toReal + ε / (4 * C_ann) := (hN n hn).2
  have hdiff_n := node_abs_integral_remainder_sub_cont_le (hfin_n n) hδ₀_pos h2δ₀ hu
  have hdiff₀ := node_abs_integral_remainder_sub_cont_le hfin₀ hδ₀_pos h2δ₀ hu
  have hC_le : ‖u‖ * (h + δ₀) ≤ C_ann := by
    have hδ_le : δ₀ ≤ h / 2 := by
      dsimp [δ₀, δ]
      have hden : (1 : ℝ) ≤ (m₀ : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m₀]
      have : h / (2 * ((m₀ : ℝ) + 3)) ≤ h / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hh, hden]
      exact this
    nlinarith [norm_nonneg u]
  have hdiff_n_le : |(∫ x, nodeRemainder h u x ∂ν n) -
      (∫ x, nodeRemainderCont h δ₀ u x ∂ν n)| ≤
      C_ann * ((ν₀ S₀).toReal + ε / (4 * C_ann)) := by
    calc
      _ ≤ ‖u‖ * (h + δ₀) * (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ₀ x) ∂ν n).toReal :=
        hdiff_n
      _ ≤ C_ann * (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ₀ x) ∂ν n).toReal :=
        mul_le_mul_of_nonneg_right hC_le ENNReal.toReal_nonneg
      _ ≤ C_ann * ((ν₀ S₀).toReal + ε / (4 * C_ann)) :=
        mul_le_mul_of_nonneg_left hU_small.le hC_ann_pos.le
  have hdiff₀_le : |(∫ x, nodeRemainder h u x ∂ν₀) -
      (∫ x, nodeRemainderCont h δ₀ u x ∂ν₀)| ≤ C_ann * (ν₀ S₀).toReal := by
    calc
      _ ≤ ‖u‖ * (h + δ₀) * (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ₀ x) ∂ν₀).toReal :=
        hdiff₀
      _ ≤ C_ann * (∫⁻ x, ENNReal.ofReal (nodeAnnulusTest (d := d) h δ₀ x) ∂ν₀).toReal :=
        mul_le_mul_of_nonneg_right hC_le ENNReal.toReal_nonneg
      _ ≤ C_ann * (ν₀ S₀).toReal :=
        mul_le_mul_of_nonneg_left hU₀_le hC_ann_pos.le
  have hCε : C_ann * ((ν₀ S₀).toReal + ε / (4 * C_ann)) < 3 * ε / 8 := by
    have hcancel : C_ann * (ε / (4 * C_ann)) = ε / 4 := by
      field_simp [ne_of_gt hC_ann_pos]
    have : C_ann * ((ν₀ S₀).toReal + ε / (4 * C_ann)) =
        C_ann * (ν₀ S₀).toReal + ε / 4 := by rw [mul_add, hcancel]
    rw [this]
    linarith
  set A : ℝ := (∫ x, nodeRemainder h u x ∂ν n) -
    (∫ x, nodeRemainderCont h δ₀ u x ∂ν n) with hA_def
  set B : ℝ := (∫ x, nodeRemainderCont h δ₀ u x ∂ν n) -
    (∫ x, nodeRemainderCont h δ₀ u x ∂ν₀) with hB_def
  set C : ℝ := (∫ x, nodeRemainderCont h δ₀ u x ∂ν₀) -
    (∫ x, nodeRemainder h u x ∂ν₀) with hC_def
  have hrewA : (∫ x, nodeRemainder h u x ∂ν n) - (∫ x, nodeRemainder h u x ∂ν₀) =
      A + B + C := by
    dsimp [A, B, C]; ring
  rw [Real.dist_eq, hrewA]
  have hA_bound : |A| ≤ C_ann * ((ν₀ S₀).toReal + ε / (4 * C_ann)) := by
    simpa [A, hA_def] using hdiff_n_le
  have hB_bound : |B| < ε / 4 := by simpa [B, hB_def] using hcont_small
  have hC_bound : |C| ≤ C_ann * (ν₀ S₀).toReal := by
    have : |C| = |(∫ x, nodeRemainder h u x ∂ν₀) -
        (∫ x, nodeRemainderCont h δ₀ u x ∂ν₀)| := by
      dsimp [C]; rw [abs_sub_comm]
    rw [this]
    exact hdiff₀_le
  calc
    |A + B + C| ≤ |A + B| + |C| := abs_add_le _ _
    _ ≤ (|A| + |B|) + |C| := by
      have := abs_add_le A B
      linarith
    _ < ε := by
      have hCε' : C_ann * (ν₀ S₀).toReal < ε / 8 := by simpa [S₀] using hm_tail
      linarith [hA_bound, hB_bound, hC_bound, hCε, hCε']

/-- The ball-truncated identity map is integrable against a Lévy measure. -/
lemma node_integrable_indicator_ball {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) (h : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => {x | ‖x‖ ≤ h}.indicator id x) ν := by
  have hmin_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (max h 1) * min ‖x‖ 1) ν :=
    (node_integrable_min_norm_one hfin).const_mul (max h 1)
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) =>
      {x | ‖x‖ ≤ h}.indicator id x) ν :=
    ((continuous_id.aestronglyMeasurable).indicator
      (measurableSet_le continuous_norm.measurable measurable_const))
  refine Integrable.mono' hmin_int hmeas (ae_of_all _ fun x => ?_)
  by_cases hx : ‖x‖ ≤ h
  · rw [Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hx)]
    have hnorm_le : ‖x‖ ≤ max h 1 * min ‖x‖ 1 := by
      by_cases h1 : h ≤ 1
      · have hx1 : ‖x‖ ≤ 1 := le_trans hx h1
        rw [min_eq_left hx1]
        calc ‖x‖ ≤ 1 * ‖x‖ := by rw [one_mul]
          _ ≤ max h 1 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right h 1) (norm_nonneg x)
      · have h1' : 1 ≤ h := le_of_not_ge h1
        have hmax : max h 1 = h := max_eq_left h1'
        rw [hmax]
        by_cases hx1 : ‖x‖ ≤ 1
        · rw [min_eq_left hx1]
          nlinarith [norm_nonneg x, h1', hx]
        · rw [min_eq_right (le_of_not_ge hx1), mul_one]
          exact hx
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using hnorm_le
  · rw [Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hx)]
    simp only [norm_zero]
    exact mul_nonneg (le_trans zero_le_one (le_max_right h 1))
      (le_min (norm_nonneg x) zero_le_one)

/-- The inner product with the truncated drift equals the drift term plus the truncated first
moment. -/
lemma inner_truncDrift_eq (T : OrthantPair d) (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, T.truncDrift h⟫ = ⟪u, T.drift⟫ +
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, ⟪u, x⟫ ∂T.levy := by
  unfold OrthantPair.truncDrift
  rw [inner_add_right]
  congr 1
  have hball_set : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hball_int := node_integrable_indicator_ball T.lintegral_lt_top h
  have hcomp := ContinuousLinearMap.integral_comp_comm (innerSL ℝ u) hball_int
  have hrew : (∫ x, innerSL ℝ u ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator id x) ∂T.levy)
      = ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, ⟪u, x⟫ ∂T.levy := by
    rw [← integral_indicator hball_set]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : ‖x‖ ≤ h <;> simp [hx, innerSL_apply_apply]
  have hball_eq : (∫ x, {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator id x ∂T.levy)
      = ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x ∂T.levy := by
    rw [integral_indicator hball_set]
    simp
  calc
    ⟪u, ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x ∂T.levy⟫
        = (innerSL ℝ u) (∫ x, {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator id x ∂T.levy) := by
          rw [hball_eq, innerSL_apply_apply]
    _ = ∫ x, innerSL ℝ u ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator id x) ∂T.levy :=
          hcomp.symm
    _ = ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, ⟪u, x⟫ ∂T.levy := hrew

/-- Decomposition of the orthant exponent at cutoff radius `h`. -/
lemma orthantExponent_eq_truncDrift_add_integral (T : OrthantPair d) {h : ℝ}
    (u : EuclideanSpace ℝ (Fin d)) (hu : u ∈ nonnegOrthant d) :
    orthantExponent T u = ⟪u, T.truncDrift h⟫ + ∫ x, nodeRemainder h u x ∂T.levy := by
  have hball_set : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have h1_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      1 - Real.exp (-⟪u, x⟫)) T.levy := integrable_one_sub_exp_neg_inner T hu
  have hball_vec := node_integrable_indicator_ball T.lintegral_lt_top h
  have h2_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      ⟪u, x⟫ * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x)) T.levy := by
    have hmeas2 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) =>
        ⟪u, x⟫ * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x)) T.levy :=
      ((continuous_const.inner continuous_id).measurable.mul
        (measurable_const.indicator hball_set)).aestronglyMeasurable
    refine Integrable.mono' ((hball_vec.norm).const_mul ‖u‖) hmeas2 ?_
    filter_upwards with x
    by_cases hx : ‖x‖ ≤ h
    · rw [Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hx),
        Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hx), id]
      calc
        ‖⟪u, x⟫ * (1 : ℝ)‖ = |⟪u, x⟫| := by simp [Real.norm_eq_abs]
        _ ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
    · rw [Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hx),
        Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hx)]
      simp
  have hinner_eq : (∫ x, ⟪u, x⟫ * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator
      (fun _ => (1 : ℝ)) x) ∂T.levy) =
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, ⟪u, x⟫ ∂T.levy := by
    rw [← integral_indicator hball_set]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : ‖x‖ ≤ h
    · simp [hx]
    · simp [hx]
  have hnode_eq : ∀ᵐ x ∂T.levy, nodeRemainder h u x =
      (1 - Real.exp (-⟪u, x⟫)) -
        ⟪u, x⟫ * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator (fun _ => (1 : ℝ)) x) := by
    filter_upwards [node_ae_mem_nonnegOrthant T.levy_compl] with x hx
    unfold nodeRemainder
    rw [nodeAbs_of_mem hx]
    by_cases hxh : ‖x‖ ≤ h <;> simp [hxh]
  have hR_int : ∫ x, nodeRemainder h u x ∂T.levy =
      ∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂T.levy -
        ∫ x, ⟪u, x⟫ * ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator
          (fun _ => (1 : ℝ)) x) ∂T.levy := by
    rw [integral_congr_ae hnode_eq]
    exact integral_sub h1_int h2_int
  unfold orthantExponent
  rw [hR_int, hinner_eq, inner_truncDrift_eq]
  ring

/-- The orthant exponent vanishes at the origin. -/
lemma orthantExponent_zero (T : OrthantPair d) : orthantExponent T 0 = 0 := by
  unfold orthantExponent
  simp

/-- The orthant exponent is nonnegative on the orthant. -/
lemma orthantExponent_nonneg (T : OrthantPair d) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) : 0 ≤ orthantExponent T u := by
  unfold orthantExponent
  have hdrift : 0 ≤ ⟪u, T.drift⟫ := inner_nonneg_of_mem_nonnegOrthant hu T.drift_mem
  have hint : 0 ≤ ∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂T.levy := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [node_ae_mem_nonnegOrthant T.levy_compl] with x hx
    exact (one_sub_exp_neg_inner_bounds hu hx).1
  linarith

/-- The orthant exponent is monotone in the dual variable on the orthant. -/
lemma orthantExponent_mono (T : OrthantPair d) {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) (huv : ∀ i, u i ≤ v i) :
    orthantExponent T u ≤ orthantExponent T v := by
  have hv : v ∈ nonnegOrthant d := fun i => le_trans (hu i) (huv i)
  unfold orthantExponent
  have hdrift : ⟪u, T.drift⟫ ≤ ⟪v, T.drift⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (huv i) (T.drift_mem i)
  have hint : (∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂T.levy) ≤
      ∫ x, (1 - Real.exp (-⟪v, x⟫)) ∂T.levy := by
    refine integral_mono_ae (integrable_one_sub_exp_neg_inner T hu)
      (integrable_one_sub_exp_neg_inner T hv) ?_
    filter_upwards [node_ae_mem_nonnegOrthant T.levy_compl] with x hx
    have hux : ⟪u, x⟫ ≤ ⟪v, x⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_left (huv i) (hx i)
    have hexp : Real.exp (-⟪v, x⟫) ≤ Real.exp (-⟪u, x⟫) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  linarith

/-- Subadditivity of the orthant exponent on the orthant. -/
lemma orthantExponent_add_le (T : OrthantPair d) {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) (hv : v ∈ nonnegOrthant d) :
    orthantExponent T (u + v) ≤ orthantExponent T u + orthantExponent T v := by
  have huv : u + v ∈ nonnegOrthant d := fun i => add_nonneg (hu i) (hv i)
  unfold orthantExponent
  rw [inner_add_left]
  have hpoint : ∀ᵐ x ∂T.levy,
      1 - Real.exp (-⟪u + v, x⟫) ≤
        (1 - Real.exp (-⟪u, x⟫)) + (1 - Real.exp (-⟪v, x⟫)) := by
    filter_upwards [node_ae_mem_nonnegOrthant T.levy_compl] with x hx
    have hux : 0 ≤ ⟪u, x⟫ := inner_nonneg_of_mem_nonnegOrthant hu hx
    have hvx : 0 ≤ ⟪v, x⟫ := inner_nonneg_of_mem_nonnegOrthant hv hx
    rw [inner_add_left]
    have hprod : Real.exp (-(⟪u, x⟫ + ⟪v, x⟫)) =
        Real.exp (-⟪u, x⟫) * Real.exp (-⟪v, x⟫) := by
      rw [← Real.exp_add]; ring_nf
    rw [hprod]
    have h1 : 0 ≤ 1 - Real.exp (-⟪u, x⟫) := by
      have := Real.exp_le_one_iff.mpr (by linarith : -⟪u, x⟫ ≤ 0)
      linarith
    have h2 : 0 ≤ 1 - Real.exp (-⟪v, x⟫) := by
      have := Real.exp_le_one_iff.mpr (by linarith : -⟪v, x⟫ ≤ 0)
      linarith
    nlinarith [Real.exp_pos (-⟪u, x⟫), Real.exp_pos (-⟪v, x⟫)]
  have hint := integral_mono_ae (integrable_one_sub_exp_neg_inner T huv)
    ((integrable_one_sub_exp_neg_inner T hu).add (integrable_one_sub_exp_neg_inner T hv)) hpoint
  have hint2 : (∫ x, 1 - Real.exp (-⟪u + v, x⟫) ∂T.levy) ≤
      (∫ x, 1 - Real.exp (-⟪u, x⟫) ∂T.levy) + (∫ x, 1 - Real.exp (-⟪v, x⟫) ∂T.levy) := by
    calc
      _ ≤ ∫ x, ((1 - Real.exp (-⟪u, x⟫)) + (1 - Real.exp (-⟪v, x⟫))) ∂T.levy := by
            simpa [Pi.add_apply] using hint
      _ = _ := integral_add (integrable_one_sub_exp_neg_inner T hu)
            (integrable_one_sub_exp_neg_inner T hv)
  linarith

/-- The mass of the orthant measure is the orthant exponent at the all-ones vector. -/
lemma orthantMeasure_univ_toReal (T : OrthantPair d) :
    ((orthantMeasure T) Set.univ).toReal = orthantExponent T (allOnes d) := by
  have h := integral_exp_neg_inner_orthantMeasure T (u := 0) (by
    intro i; simp)
  have hleft : (∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫)
      ∂(orthantMeasure T)) = ((orthantMeasure T) Set.univ).toReal := by
    have : (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫))
        = fun _ => (1 : ℝ) := by
      funext x; simp
    rw [this, integral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [hleft] at h
  have h0 : orthantExponent T (0 + allOnes d) - orthantExponent T 0 = orthantExponent T (allOnes d) := by
    rw [zero_add, orthantExponent_zero, sub_zero]
  rw [h0] at h
  exact h

/-- A nonnegative function on a measurable set: Bochner integral equals the real value of its
`ofReal` lintegral. -/
lemma node_setIntegral_eq_toReal_lintegral {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_meas : AEStronglyMeasurable f μ) :
    ∫ x in s, f x ∂μ = (∫⁻ x in s, ENNReal.ofReal (f x) ∂μ).toReal := by
  rw [← integral_indicator hs]
  have h1 : 0 ≤ᵐ[μ] s.indicator f := ae_of_all _ fun x => by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]; exact hf_nonneg x
    · simp [hx]
  have h2 : AEStronglyMeasurable (s.indicator f) μ := hf_meas.indicator hs
  rw [integral_eq_lintegral_of_nonneg_ae h1 h2]
  congr 1
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s <;> simp [hx]

/-- The inner product with the identity on a ball is integrable against a Lévy measure. -/
lemma node_integrable_inner_indicator_ball {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      {x | ‖x‖ ≤ h}.indicator (fun x => ⟪u, x⟫) x) ν := by
  have hball_set : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hball_int := node_integrable_indicator_ball hfin h
  have hnorm_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      ‖u‖ * ‖{x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator id x‖) ν :=
    hball_int.norm.const_mul ‖u‖
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) =>
      {x | ‖x‖ ≤ h}.indicator (fun x => ⟪u, x⟫) x) ν :=
    (((continuous_const.inner continuous_id).measurable).indicator hball_set).aestronglyMeasurable
  refine Integrable.mono' hnorm_int hmeas (ae_of_all _ fun x => ?_)
  by_cases hx : ‖x‖ ≤ h
  · have hxmem : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} := hx
    rw [Set.indicator_of_mem hxmem, Set.indicator_of_mem hxmem, id]
    exact norm_inner_le_norm u x
  · have hxmem : x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} := hx
    simp [hxmem]

/-- From convergence of the truncated drift at radius `h`, the first moment on the ball of radius
`min h 1` is uniformly bounded for the sequence of Lévy measures. -/
lemma node_local_first_moment_bound {T : ℕ → OrthantPair d} {T₀ : OrthantPair d} {h : ℝ}
    (hh : 0 < h)
    (hB : Tendsto (fun n => (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h))) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ n,
      (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ min h 1},
        ENNReal.ofReal (min ‖x‖ 1) ∂(T n).levy).toReal ≤ C₁ := by
  have hinner_tend : Tendsto (fun n => ⟪allOnes d, (T n).truncDrift h⟫) atTop
      (𝓝 (⟪allOnes d, T₀.truncDrift h⟫)) :=
    ((continuous_const.inner continuous_id).tendsto _).comp hB
  have hbdd : BddAbove (Set.range fun n => ⟪allOnes d, (T n).truncDrift h⟫) :=
    hinner_tend.bddAbove_range
  rcases hbdd with ⟨U, hU⟩
  refine ⟨max U 0, le_max_right _ _, fun n => ?_⟩
  set ρ : ℝ := min h 1 with hρ_def
  have hρ_pos : 0 < ρ := lt_min hh zero_lt_one
  have hρ_le_h : ρ ≤ h := min_le_left _ _
  set S : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ ρ} with hS_def
  set Sh : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h} with hSh_def
  have hS : MeasurableSet S := measurableSet_le continuous_norm.measurable measurable_const
  have hSh : MeasurableSet Sh := measurableSet_le continuous_norm.measurable measurable_const
  have hmin_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ min ‖x‖ 1 :=
    fun x => le_min (norm_nonneg x) zero_le_one
  have hmin_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ 1)
      (T n).levy :=
    (continuous_norm.min continuous_const).aestronglyMeasurable
  have hinner_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      Sh.indicator (fun x => ⟪allOnes d, x⟫) x) (T n).levy :=
    node_integrable_inner_indicator_ball (T n).lintegral_lt_top h (allOnes d)
  have hmin_ball_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      S.indicator (fun x => min ‖x‖ 1) x) (T n).levy :=
    ((node_integrable_min_norm_one (T n).lintegral_lt_top)).indicator hS
  have hpt : ∀ᵐ x ∂(T n).levy,
      S.indicator (fun x => min ‖x‖ 1) x ≤ Sh.indicator (fun x => ⟪allOnes d, x⟫) x := by
    filter_upwards [node_ae_mem_nonnegOrthant (T n).levy_compl] with x hxorth
    by_cases hxS : x ∈ S
    · have hxρ : ‖x‖ ≤ ρ := hxS
      have hxh : x ∈ Sh := le_trans hxρ hρ_le_h
      rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxh]
      calc min ‖x‖ 1 ≤ ‖x‖ := min_le_left _ _
        _ ≤ ⟪allOnes d, x⟫ := norm_le_inner_allOnes hxorth
    · rw [Set.indicator_of_notMem hxS]
      by_cases hxh : x ∈ Sh
      · rw [Set.indicator_of_mem hxh]
        exact inner_nonneg_of_mem_nonnegOrthant allOnes_mem_nonnegOrthant hxorth
      · rw [Set.indicator_of_notMem hxh]
  have hmono := integral_mono_ae hmin_ball_int hinner_int hpt
  rw [integral_indicator hS, integral_indicator hSh] at hmono
  have hLHS : (∫⁻ x in S, ENNReal.ofReal (min ‖x‖ 1) ∂(T n).levy).toReal =
      ∫ x in S, min ‖x‖ 1 ∂(T n).levy :=
    (node_setIntegral_eq_toReal_lintegral hS hmin_nonneg hmin_meas).symm
  rw [hLHS]
  have hinner_eq := inner_truncDrift_eq (T n) h (allOnes d)
  have hdrift_nonneg : 0 ≤ ⟪allOnes d, (T n).drift⟫ :=
    inner_nonneg_of_mem_nonnegOrthant allOnes_mem_nonnegOrthant (T n).drift_mem
  have hB_le : ⟪allOnes d, (T n).truncDrift h⟫ ≤ max U 0 :=
    le_trans (hU ⟨n, rfl⟩) (le_max_left _ _)
  linarith

/-- Convergence of truncated drifts and punctured Lévy convergence imply pointwise convergence of
the orthant exponents, at a radius where the limiting Lévy measure has no sphere mass. -/
lemma orthantExponent_tendsto_of_truncDrift_punctured {T : ℕ → OrthantPair d}
    {T₀ : OrthantPair d} {h : ℝ} (hh : 0 < h)
    (hsphere : T₀.levy {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = h} = 0)
    (hB : Tendsto (fun n => (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)))
    (hν : TendstoPunctured (fun n => (T n).levy) atTop T₀.levy) :
    ∀ u ∈ nonnegOrthant d,
      Tendsto (fun n => orthantExponent (T n) u) atTop (𝓝 (orthantExponent T₀ u)) := by
  rcases node_local_first_moment_bound (T := T) (T₀ := T₀) hh hB with ⟨C₁, hC₁, hfirst⟩
  intro u hu
  have hρ_pos : 0 < min h 1 := lt_min hh zero_lt_one
  have hρ_le1 : min h 1 ≤ 1 := min_le_right _ _
  have hinner : Tendsto (fun n => ⟪u, (T n).truncDrift h⟫) atTop
      (𝓝 (⟪u, T₀.truncDrift h⟫)) :=
    ((continuous_const.inner continuous_id).tendsto _).comp hB
  have hrem := node_tendsto_integral_remainder (ν := fun n => (T n).levy) (ν₀ := T₀.levy)
    hν (fun n => (T n).lintegral_lt_top) T₀.lintegral_lt_top hh hsphere hu hρ_pos hρ_le1 hC₁ hfirst
  have hsum := hinner.add hrem
  have hEq_n : ∀ n : ℕ, orthantExponent (T n) u =
      ⟪u, (T n).truncDrift h⟫ + ∫ x, nodeRemainder h u x ∂(T n).levy :=
    fun n => orthantExponent_eq_truncDrift_add_integral (T n) u hu
  have hEq₀ : orthantExponent T₀ u =
      ⟪u, T₀.truncDrift h⟫ + ∫ x, nodeRemainder h u x ∂T₀.levy :=
    orthantExponent_eq_truncDrift_add_integral T₀ u hu
  have hseq : Tendsto (fun n => orthantExponent (T n) u) atTop
      (𝓝 (⟪u, T₀.truncDrift h⟫ + ∫ x, nodeRemainder h u x ∂T₀.levy)) := by
    simpa only [hEq_n] using hsum
  simpa [hEq₀] using hseq

/-- Pointwise domination of `min ‖x‖ 1` by twice the orthant density on the orthant. -/
lemma node_min_norm_le_two_orthantDensityR {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ nonnegOrthant d) :
    min ‖x‖ 1 ≤ 2 * (1 - Real.exp (-⟪allOnes d, x⟫)) := by
  have h := nodeDensityR_ge_half_min_norm x
  have hnode : nodeDensityR x = 1 - Real.exp (-⟪allOnes d, x⟫) := by
    unfold nodeDensityR
    rw [nodeAbs_of_mem hx]
  rwa [hnode] at h

/-- `min (‖x‖ₑ ^ 2) 1` is everywhere dominated by `min ‖x‖ₑ 1`, hence its `lintegral` is no
larger. -/
lemma node_lintegral_min_sq_le_min (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν ≤ ∫⁻ x, min ‖x‖ₑ 1 ∂ν := by
  refine lintegral_mono fun x => ?_
  set r : ℝ≥0∞ := ‖x‖ₑ
  by_cases hr : r ≤ 1
  · have hmul : r * r ≤ r := by simpa using mul_le_mul_of_nonneg_left hr (bot_le : (0 : ℝ≥0∞) ≤ r)
    have hsquare : r ^ 2 ≤ r := by simpa [sq] using hmul
    rw [min_eq_left (le_trans hsquare (le_trans hr le_rfl)), min_eq_left hr]
    exact hsquare
  · have hr1 : 1 ≤ r := le_of_not_ge hr
    have hsquare : 1 ≤ r ^ 2 := by
      have := mul_le_mul' hr1 hr1
      simpa [sq] using this
    rw [min_eq_right hsquare, min_eq_right hr1]

/-- Convergence of the orthant exponents at the all-ones vector bounds the first moments of the
Lévy measures uniformly. -/
lemma node_first_moment_bound_of_exp {T : ℕ → OrthantPair d} {L : ℝ}
    (hE1 : Tendsto (fun n => orthantExponent (T n) (allOnes d)) atTop (𝓝 L)) :
    ∃ C : ℝ≥0, ∀ n, ∫⁻ x, min ‖x‖ₑ 1 ∂(T n).levy ≤ C := by
  have hbdd : BddAbove (Set.range fun n => orthantExponent (T n) (allOnes d)) :=
    hE1.bddAbove_range
  rcases hbdd with ⟨U, hU⟩
  refine ⟨Real.toNNReal (2 * max U 0), fun n => ?_⟩
  have hE_nonneg : 0 ≤ orthantExponent (T n) (allOnes d) :=
    orthantExponent_nonneg (T n) allOnes_mem_nonnegOrthant
  have hE_le : orthantExponent (T n) (allOnes d) ≤ max U 0 :=
    le_trans (hU ⟨n, rfl⟩) (le_max_left _ _)
  have hmin_meas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ 1)
      (T n).levy := (continuous_norm.min continuous_const).aestronglyMeasurable
  have hmin_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ min ‖x‖ 1 :=
    fun x => le_min (norm_nonneg x) zero_le_one
  have hmin_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ 1) (T n).levy :=
    node_integrable_min_norm_one (T n).lintegral_lt_top
  have hone_int : Integrable (fun x => 1 - Real.exp (-⟪allOnes d, x⟫)) (T n).levy :=
    integrable_one_sub_exp_neg_inner (T n) allOnes_mem_nonnegOrthant
  have hpt : ∀ᵐ x ∂(T n).levy, min ‖x‖ 1 ≤ 2 * (1 - Real.exp (-⟪allOnes d, x⟫)) := by
    filter_upwards [node_ae_mem_nonnegOrthant (T n).levy_compl] with x hxorth
    exact node_min_norm_le_two_orthantDensityR hxorth
  have hmono := integral_mono_ae hmin_int (hone_int.const_mul 2) hpt
  rw [integral_const_mul] at hmono
  have hLHS : (∫⁻ x, min ‖x‖ₑ 1 ∂(T n).levy).toReal =
      ∫ x, min ‖x‖ 1 ∂(T n).levy := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ₑ 1) =
        fun x => ENNReal.ofReal (min ‖x‖ 1) := by
      funext x
      rw [← node_enorm_min_norm_one x,
        Real.enorm_eq_ofReal (le_min (norm_nonneg x) zero_le_one)]
    rw [hfun, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hmin_nonneg) hmin_meas]
  have hw_le : ∫ x, (1 - Real.exp (-⟪allOnes d, x⟫)) ∂(T n).levy ≤
      orthantExponent (T n) (allOnes d) := by
    have hdrift_nonneg : 0 ≤ ⟪allOnes d, (T n).drift⟫ :=
      inner_nonneg_of_mem_nonnegOrthant allOnes_mem_nonnegOrthant (T n).drift_mem
    unfold orthantExponent
    linarith
  have hfin : (∫⁻ x, min ‖x‖ₑ 1 ∂(T n).levy) ≠ ∞ := (T n).lintegral_lt_top.ne
  have hreal_bound : (∫⁻ x, min ‖x‖ₑ 1 ∂(T n).levy).toReal ≤ 2 * max U 0 := by
    rw [hLHS]
    linarith [hmono, hw_le, hE_le]
  rw [← ENNReal.ofReal_toReal hfin]
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal (2 * max U 0) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by simpa using hreal_bound)

/-- Convergence of the orthant exponents at `allOnes` bounds the second moments of the Lévy
measures uniformly. -/
lemma node_second_moment_bound_of_exp {T : ℕ → OrthantPair d} {L : ℝ}
    (hE1 : Tendsto (fun n => orthantExponent (T n) (allOnes d)) atTop (𝓝 L)) :
    ∃ C : ℝ≥0, ∀ n, ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂(T n).levy ≤ C := by
  rcases node_first_moment_bound_of_exp hE1 with ⟨C, hC⟩
  exact ⟨C, fun n => le_trans (node_lintegral_min_sq_le_min (T n).levy) (hC n)⟩

/-- The Lévy measure of an `OrthantPair` satisfies `Measure.IsLevyMeasure`. -/
lemma node_isLevyMeasure_levy_of_orthantPair (T : OrthantPair d) :
    T.levy.IsLevyMeasure :=
  ⟨T.levy_zero, lt_of_le_of_lt (node_lintegral_min_sq_le_min T.levy) T.lintegral_lt_top⟩

/-- Weak convergence of orthant-supported laws from convergence of truncated drifts and punctured
Lévy convergence, assuming the Laplace formula for the laws. -/
lemma tendsto_orthant_of_truncDrift_punctured
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {T : ℕ → OrthantPair d} {T₀ : OrthantPair d}
    (hsupp : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ = 0)
    (hsupp₀ : (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ = 0)
    (hT : ∀ n, ∀ u ∈ nonnegOrthant d,
      laplaceTransform (μ n : Measure (EuclideanSpace ℝ (Fin d))) u =
        Real.exp (-orthantExponent (T n) u))
    (hT₀ : ∀ u ∈ nonnegOrthant d,
      laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u =
        Real.exp (-orthantExponent T₀ u))
    {h : ℝ} (hh : 0 < h) (hsphere : T₀.levy {x | ‖x‖ = h} = 0)
    (hB : Tendsto (fun n => (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)))
    (hν : TendstoPunctured (fun n => (T n).levy) atTop T₀.levy) :
    Tendsto μ atTop (𝓝 μ₀) := by
  refine (Kallenberg.weak_convergence_iff_laplace μ μ₀
    (fun n => node_ae_mem_nonnegOrthant (hsupp n))
    (node_ae_mem_nonnegOrthant hsupp₀)).mpr ?_
  intro u hu
  have hE := orthantExponent_tendsto_of_truncDrift_punctured hh hsphere hB hν u hu
  have hcomp : Tendsto (fun n => Real.exp (-orthantExponent (T n) u)) atTop
      (𝓝 (Real.exp (-orthantExponent T₀ u))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hE.neg
  simpa only [hT _ u hu, hT₀ u hu] using hcomp

/-- The total mass of the orthant measure is the `ofReal` of the orthant exponent at the
all-ones vector. -/
lemma orthantMeasure_univ (T : OrthantPair d) :
    orthantMeasure T Set.univ = ENNReal.ofReal (orthantExponent T (allOnes d)) := by
  have : IsFiniteMeasure (orthantMeasure T) := isFiniteMeasure_orthantMeasure T
  symm
  rw [← orthantMeasure_univ_toReal T]
  exact ENNReal.ofReal_toReal (measure_ne_top (orthantMeasure T) Set.univ)

/-- The orthant measure normalized to a probability measure, when its mass is nonzero. -/
noncomputable def nodeNormalizedOrthantMeasure (T : OrthantPair d)
    (h : orthantExponent T (allOnes d) ≠ 0) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨ENNReal.ofReal ((orthantExponent T (allOnes d))⁻¹) • orthantMeasure T, by
    have hm_nonneg : 0 ≤ orthantExponent T (allOnes d) :=
      orthantExponent_nonneg T allOnes_mem_nonnegOrthant
    have hm_pos : 0 < orthantExponent T (allOnes d) := lt_of_le_of_ne hm_nonneg (Ne.symm h)
    constructor
    rw [Measure.smul_apply, smul_eq_mul, orthantMeasure_univ,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_nonneg)]
    rw [inv_mul_cancel₀ hm_pos.ne', ENNReal.ofReal_one]⟩

/-- The Laplace transform of the normalized orthant measure is the normalized difference of
orthant exponents. -/
lemma laplaceTransform_nodeNormalizedOrthantMeasure (T : OrthantPair d)
    (h : orthantExponent T (allOnes d) ≠ 0) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) :
    laplaceTransform (nodeNormalizedOrthantMeasure T h : Measure (EuclideanSpace ℝ (Fin d))) u =
      (orthantExponent T (u + allOnes d) - orthantExponent T u) /
        orthantExponent T (allOnes d) := by
  have hm_nonneg : 0 ≤ orthantExponent T (allOnes d) :=
    orthantExponent_nonneg T allOnes_mem_nonnegOrthant
  have hm_pos : 0 < orthantExponent T (allOnes d) := lt_of_le_of_ne hm_nonneg (Ne.symm h)
  unfold laplaceTransform
  change (∫ x, Real.exp (-inner ℝ u x) ∂
      (ENNReal.ofReal ((orthantExponent T (allOnes d))⁻¹) • orthantMeasure T)) = _
  rw [integral_smul_measure, smul_eq_mul]
  have hcoeff : (ENNReal.ofReal ((orthantExponent T (allOnes d))⁻¹)).toReal =
      (orthantExponent T (allOnes d))⁻¹ := ENNReal.toReal_ofReal (inv_nonneg.mpr hm_nonneg)
  rw [hcoeff]
  have hint : (∫ x, Real.exp (-inner ℝ u x) ∂orthantMeasure T) =
      orthantExponent T (u + allOnes d) - orthantExponent T u := by
    have h' := integral_exp_neg_inner_orthantMeasure T hu
    -- `inner ℝ u x` agrees with `⟪u, x⟫` on Euclidean space
    simpa [real_inner_comm] using h'
  rw [hint, div_eq_mul_inv]
  ring

/-- For a finite measure, the real-radius tail mass tends to zero. -/
lemma node_measure_tail_tendsto_zero_real {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) :
    Tendsto (fun R : ℝ => ν {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖}) atTop (𝓝 0) := by
  have hmeas : ∀ R : ℝ, NullMeasurableSet {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖} ν :=
    fun R => (measurableSet_lt measurable_const continuous_norm.measurable).nullMeasurableSet
  have hanti : Antitone (fun R : ℝ => {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖}) := by
    intro a b hab x hx
    exact lt_of_le_of_lt hab hx
  have hfin1 : ν {x : EuclideanSpace ℝ (Fin d) | (1 : ℝ) < ‖x‖} ≠ ∞ := by
    have hsub : {x : EuclideanSpace ℝ (Fin d) | (1 : ℝ) < ‖x‖} ⊆ {x | (1 : ℝ) ≤ ‖x‖} := by
      intro x hx
      exact le_of_lt (by simpa using hx)
    exact ne_top_of_le_ne_top (node_measure_ge_lt_top hfin zero_lt_one).ne (measure_mono hsub)
  have hlim := tendsto_measure_iInter_atTop hmeas hanti ⟨1, hfin1⟩
  have hinter : (⋂ R : ℝ, {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖}) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨‖x‖ + 1, by linarith⟩
  simpa [hinter, Function.comp_def] using hlim

/-- Finitely many Lévy tails can be made uniformly small outside a common radius. -/
lemma node_exists_finset_tail_lt {T : ℕ → OrthantPair d} (N : ℕ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ R₀ : ℝ, ∀ n < N, ∀ R ≥ R₀, (T n).levy {x | R < ‖x‖} ≤ η := by
  induction N with
  | zero => exact ⟨0, by intro n hn; omega⟩
  | succ N ih =>
    rcases ih with ⟨R₀, hR₀⟩
    have htailN := node_measure_tail_tendsto_zero_real (T N).lintegral_lt_top
    have hev := htailN.eventually (Iio_mem_nhds hη)
    rcases eventually_atTop.1 hev with ⟨R₁, hR₁⟩
    refine ⟨max R₀ R₁, fun n hn R hR => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn' | rfl
    · exact hR₀ n hn' R (le_trans (le_max_left _ _) hR)
    · exact (hR₁ R (le_trans (le_max_right _ _) hR)).le

/-- A tail bound for a Lévy measure in terms of the orthant exponent at a vector `u` which is at
least `1` on the tail. -/
lemma node_tail_measure_le_exp (T : OrthantPair d) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) {R : ℝ}
    (hinner : ∀ x ∈ nonnegOrthant d, R < ‖x‖ → 1 ≤ ⟪u, x⟫) :
    ENNReal.ofReal (1 - Real.exp (-1)) * T.levy {x | R < ‖x‖} ≤
      ENNReal.ofReal (orthantExponent T u) := by
  set tail : Set (EuclideanSpace ℝ (Fin d)) := {x | R < ‖x‖} with htail_def
  have htail_meas : MeasurableSet tail :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      1 - Real.exp (-⟪u, x⟫)) T.levy := integrable_one_sub_exp_neg_inner T hu
  have hf_nonneg_ae : 0 ≤ᵐ[T.levy] (fun x : EuclideanSpace ℝ (Fin d) =>
      1 - Real.exp (-⟪u, x⟫)) := by
    filter_upwards [node_ae_mem_nonnegOrthant T.levy_compl] with x hx
    exact (one_sub_exp_neg_inner_bounds hu hx).1
  have hofReal : ENNReal.ofReal (∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂T.levy) =
      ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-⟪u, x⟫)) ∂T.levy :=
    ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg_ae
  have htail_le : ENNReal.ofReal (1 - Real.exp (-1)) * T.levy tail ≤
      ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-⟪u, x⟫)) ∂T.levy := by
    rw [← setLIntegral_const, ← lintegral_indicator htail_meas]
    have hmono : ∀ᵐ x ∂T.levy, tail.indicator (fun _ => ENNReal.ofReal (1 - Real.exp (-1))) x ≤
        ENNReal.ofReal (1 - Real.exp (-⟪u, x⟫)) := by
      filter_upwards [node_ae_mem_nonnegOrthant T.levy_compl] with x hx
      by_cases hxt : x ∈ tail
      · rw [Set.indicator_of_mem hxt]
        have hxR : R < ‖x‖ := hxt
        have hinner1 := hinner x hx hxR
        have hexp : Real.exp (-⟪u, x⟫) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [Set.indicator_of_notMem hxt]
        exact bot_le
    exact lintegral_mono_ae hmono
  have hdrift_nonneg : 0 ≤ ⟪u, T.drift⟫ :=
    inner_nonneg_of_mem_nonnegOrthant hu T.drift_mem
  have hexp_le : ENNReal.ofReal (∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂T.levy) ≤
      ENNReal.ofReal (orthantExponent T u) := by
    apply ENNReal.ofReal_le_ofReal
    unfold orthantExponent
    linarith
  rw [← hofReal] at htail_le
  exact htail_le.trans hexp_le

/-- If the orthant exponents converge at every orthant vector and the limit tends to zero along
the ray `ε • 1`, then the supremum of the Lévy tail masses tends to zero. -/
lemma node_tendsto_iSup_levy_tail_of_orthantExponent {T : ℕ → OrthantPair d}
    {Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : ∀ u ∈ nonnegOrthant d,
      Tendsto (fun n => orthantExponent (T n) u) atTop (𝓝 (Φ₀ u)))
    (hΦ₀_tend : Tendsto (fun ε : ℝ => Φ₀ (ε • allOnes d)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ ⨆ n, (T n).levy {x | R < ‖x‖}) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact (not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ b) hb).elim
  · intro b hb
    obtain ⟨δ, hδ, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < b := by
      by_cases htop : b = ⊤
      · exact ⟨1, zero_lt_one, by simp [htop]⟩
      · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' htop
        refine ⟨b.toReal / 2, by positivity, ?_⟩
        calc
          ENNReal.ofReal (b.toReal / 2) < ENNReal.ofReal b.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hb_pos).mpr (by linarith)
          _ = b := ENNReal.ofReal_toReal htop
    set c : ℝ := 1 - Real.exp (-1) with hc_def
    have hc_pos : 0 < c := by
      have h1 : Real.exp (-1) < 1 := by
        rw [Real.exp_lt_one_iff]
        norm_num
      dsimp [c]
      linarith
    set target : ℝ := (δ / 2) * c with htarget_def
    have htarget_pos : 0 < target := by positivity
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), Φ₀ (ε • allOnes d) < target / 2 :=
      hΦ₀_tend.eventually (Iio_mem_nhds (by positivity))
    rw [eventually_nhdsWithin_iff] at hsmall
    rw [Metric.eventually_nhds_iff] at hsmall
    rcases hsmall with ⟨ε0, hε0, hε0prop⟩
    set ε : ℝ := ε0 / 2 with hε_def
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < ε0 := by dsimp [ε]; linarith
    have hdist : dist ε 0 < ε0 := by
      simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt
    have hΦε : Φ₀ (ε • allOnes d) < target / 2 := hε0prop hdist hε_pos
    have hu_mem : ε • allOnes d ∈ nonnegOrthant d := fun i => by
      simp [PiLp.smul_apply, allOnes, hε_pos.le]
    have hconvε := hconv (ε • allOnes d) hu_mem
    have hev_n : ∀ᶠ n in atTop,
        orthantExponent (T n) (ε • allOnes d) < target :=
      hconvε.eventually (Iio_mem_nhds (by linarith))
    rcases eventually_atTop.1 hev_n with ⟨N, hN⟩
    have hfinite : ∃ R₀ : ℝ, ∀ n < N, ∀ R ≥ R₀,
        (T n).levy {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖} ≤ ENNReal.ofReal (δ / 2) :=
      node_exists_finset_tail_lt (T := T) N (by positivity)
    rcases hfinite with ⟨Rf, hRf⟩
    refine Filter.eventually_atTop.mpr ⟨max (1 / ε) Rf, fun R hR => ?_⟩
    have hRε : 1 / ε ≤ R := le_trans (le_max_left _ _) hR
    have hRRf : Rf ≤ R := le_trans (le_max_right _ _) hR
    have hall : ∀ n, (T n).levy {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖} ≤
        ENNReal.ofReal (δ / 2) := by
      intro n
      by_cases hn : n < N
      · exact hRf n hn R hRRf
      · have hn' : N ≤ n := le_of_not_gt hn
        have hinner : ∀ x ∈ nonnegOrthant d,
            R < ‖x‖ → 1 ≤ ⟪ε • allOnes d, x⟫ := by
          intro x hx hxR
          have hnorm : ‖x‖ ≤ ⟪allOnes d, x⟫ := norm_le_inner_allOnes hx
          have h1R : 1 ≤ ε * R := by
            have hmul : ε * (1 / ε) ≤ ε * R := mul_le_mul_of_nonneg_left hRε hε_pos.le
            have hcancel : ε * (1 / ε) = 1 := by field_simp [hε_pos.ne']
            linarith
          have hin : (ε • allOnes d : EuclideanSpace ℝ (Fin d)) = ε • allOnes d := rfl
          have hinner_smul : ⟪ε • allOnes d, x⟫ = ε * ⟪allOnes d, x⟫ := by
            rw [inner_smul_left]
            simp
          rw [hinner_smul]
          calc 1 ≤ ε * R := h1R
            _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_left hxR.le hε_pos.le
            _ ≤ ε * ⟪allOnes d, x⟫ := mul_le_mul_of_nonneg_left hnorm hε_pos.le
        have htail := node_tail_measure_le_exp (T n) hu_mem hinner
        have hExp := hN n hn'
        have hExp_nonneg : 0 ≤ orthantExponent (T n) (ε • allOnes d) :=
          orthantExponent_nonneg (T n) hu_mem
        have hbound : ENNReal.ofReal c * (T n).levy {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖} ≤
            ENNReal.ofReal target := by
          refine htail.trans ?_
          exact ENNReal.ofReal_le_ofReal hExp.le
        have hc_nn : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc_pos
        have hfin_c : (ENNReal.ofReal c) ≠ ∞ := ENNReal.ofReal_ne_top
        have hle_div : (T n).levy {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖} ≤
            ENNReal.ofReal target / ENNReal.ofReal c := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hc_nn.ne') (Or.inl hfin_c)]
          simpa [mul_comm] using hbound
        have hc_cancel : ENNReal.ofReal target / ENNReal.ofReal c = ENNReal.ofReal (δ / 2) := by
          rw [← ENNReal.ofReal_div_of_pos hc_pos]
          congr 1
          dsimp [target]
          field_simp [hc_pos.ne']
        rwa [hc_cancel] at hle_div
    have hsup : (⨆ n, (T n).levy {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖}) ≤
        ENNReal.ofReal (δ / 2) := iSup_le hall
    have hlt : ENNReal.ofReal (δ / 2) < b := by
      have hltδ : ENNReal.ofReal (δ / 2) < ENNReal.ofReal δ :=
        (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith)
      exact hltδ.trans hδb
    exact lt_of_le_of_lt hsup hlt

/-- `nodeClamp` is positive on positive arguments. -/
lemma nodeClamp_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < nodeClamp t :=
  lt_of_lt_of_le (lt_min zero_lt_one ht) (le_max_right _ _)

/-- A punctured test detecting points outside the orthant within a ball of radius `R`. -/
noncomputable def nodeSupportTest (R : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min (Metric.infDist x (nonnegOrthant d)) 1 *
    nodeTailTest (1 + 1 / ((m : ℝ) + 1)) x * nodeBallCutoff R x

/-- The support-detecting test is a punctured test. -/
lemma isPuncturedTest_nodeSupportTest {R : ℝ} (_hR : 0 < R) (m : ℕ) :
    IsPuncturedTest (nodeSupportTest (d := d) R m) := by
  have hden_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have htail_cont : Continuous (nodeTailTest (d := d) (1 + 1 / ((m : ℝ) + 1))) :=
    continuous_nodeClamp.comp
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
        ‖x‖ - ((1 + 1 / ((m : ℝ) + 1)) - 1))
  have hball_cont : Continuous (nodeBallCutoff (d := d) R) := (nodeBallCutoff_props R).1
  have hdist_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
      min (Metric.infDist x (nonnegOrthant d)) 1 :=
    ((Metric.continuous_infDist_pt _).min continuous_const)
  refine ⟨?_, ?_, ?_, 0, ?_⟩
  · exact (hdist_cont.mul htail_cont).mul hball_cont
  · intro x
    have hdist : 0 ≤ min (Metric.infDist x (nonnegOrthant d)) 1 :=
      le_min Metric.infDist_nonneg zero_le_one
    have htail : 0 ≤ nodeTailTest (1 + 1 / ((m : ℝ) + 1)) x := nodeTailTest_nonneg _ x
    have hball : 0 ≤ nodeBallCutoff R x := ((nodeBallCutoff_props R).2.1 x).1
    exact mul_nonneg (mul_nonneg hdist htail) hball
  · have hcont : Tendsto (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) (𝓝 0) (𝓝 0) :=
      (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin d))).mono_right (by simp)
    filter_upwards [hcont.eventually (Iio_mem_nhds (by positivity : 0 < 1 / ((m : ℝ) + 1)))]
      with x hx
    have harg : ‖x‖ - ((1 + 1 / ((m : ℝ) + 1)) - 1) ≤ 0 := by
      have : ‖x‖ ≤ 1 / ((m : ℝ) + 1) := le_of_lt hx
      linarith
    have hzero : nodeTailTest (1 + 1 / ((m : ℝ) + 1)) x = 0 :=
      nodeClamp_eq_zero_of_nonpos harg
    unfold nodeSupportTest
    rw [hzero]; simp
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).compl_mem_cocompact]
      with x hx
    have hx' : R + 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
    have hball : nodeBallCutoff R x = 0 :=
      (nodeBallCutoff_props R).2.2.2 x (le_of_lt hx')
    have hzero : nodeSupportTest R m x = 0 := by simp [nodeSupportTest, hball]
    simp [hzero, hε]

/-- Punctured convergence from measures supported on the closed orthant gives a limiting measure
supported on the orthant. -/
lemma node_support_orthant_of_tendstoPunctured
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hsupp : ∀ n, ν n (nonnegOrthant d)ᶜ = 0)
    (hν : TendstoPunctured ν atTop ν₀) :
    ν₀ (nonnegOrthant d)ᶜ = 0 := by
  have hnonempty : (nonnegOrthant d).Nonempty := ⟨0, fun i => by simp⟩
  have hnull_one : ∀ R : ℝ, 0 < R → ν₀ ((nonnegOrthant d)ᶜ ∩ {x | ‖x‖ ≤ R}) = 0 := by
    intro R hR
    have htest_zero : ∀ m : ℕ,
        ∫⁻ x, ENNReal.ofReal (nodeSupportTest (d := d) R m x) ∂ν₀ = 0 := by
      intro m
      have htest := isPuncturedTest_nodeSupportTest (d := d) hR m
      have hlin_n : ∀ n, ∫⁻ x, ENNReal.ofReal (nodeSupportTest (d := d) R m x) ∂ν n = 0 := by
        intro n
        have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) =>
            ENNReal.ofReal (nodeSupportTest R m x) :=
          ENNReal.measurable_ofReal.comp htest.continuous.measurable
        rw [lintegral_eq_zero_iff hmeas]
        filter_upwards [node_ae_mem_nonnegOrthant (hsupp n)] with x hx
        have hdist : Metric.infDist x (nonnegOrthant d) = 0 := Metric.infDist_zero_of_mem hx
        have hzero : nodeSupportTest R m x = 0 := by simp [nodeSupportTest, hdist]
        simp [hzero]
      have hlim := hν (nodeSupportTest (d := d) R m) htest
      have hconst : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (nodeSupportTest (d := d) R m x) ∂ν n)
          atTop (𝓝 (0 : ℝ≥0∞)) := by
        simp [hlin_n]
      exact tendsto_nhds_unique hlim hconst
    have hnull_each : ∀ m : ℕ, ν₀ {x | nodeSupportTest (d := d) R m x ≠ 0} = 0 := by
      intro m
      have htest := isPuncturedTest_nodeSupportTest (d := d) hR m
      have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) =>
          ENNReal.ofReal (nodeSupportTest R m x) :=
        ENNReal.measurable_ofReal.comp htest.continuous.measurable
      have hae : ∀ᵐ x ∂ν₀, ENNReal.ofReal (nodeSupportTest R m x) = 0 :=
        (lintegral_eq_zero_iff hmeas).mp (htest_zero m)
      have hnull_of : ν₀ {x : EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal (nodeSupportTest R m x) ≠ 0} = 0 := by
        rw [ae_iff] at hae
        simpa [not_not] using hae
      refine measure_mono_null ?_ hnull_of
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      intro hof
      have hle : nodeSupportTest R m x ≤ 0 := ENNReal.ofReal_eq_zero.mp hof
      exact hx (le_antisymm hle (htest.nonneg x))
    have hsub : (nonnegOrthant d)ᶜ ∩ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ R} ⊆
        ⋃ m : ℕ, {x | nodeSupportTest (d := d) R m x ≠ 0} := by
      intro x hx
      have hxC : x ∉ nonnegOrthant d := hx.1
      have hxR : ‖x‖ ≤ R := hx.2
      have hpos_norm : 0 < ‖x‖ := by
        by_contra hnot
        have hzero : ‖x‖ = 0 := le_antisymm (le_of_not_gt hnot) (norm_nonneg x)
        exact hxC (by rw [norm_eq_zero.mp hzero]; intro i; simp)
      have hpos_inf : 0 < Metric.infDist x (nonnegOrthant d) :=
        (isClosed_nonnegOrthant.notMem_iff_infDist_pos hnonempty).mp hxC
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ‖x‖)
      have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hfrac : 1 / ((m : ℝ) + 1) < ‖x‖ := by
        have hm' : (1 : ℝ) / ‖x‖ < (m : ℝ) + 1 := by linarith
        have hmul : 1 < ((m : ℝ) + 1) * ‖x‖ := (div_lt_iff₀ hpos_norm).mp hm'
        rw [div_lt_iff₀ hden]
        simpa [mul_comm] using hmul
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      simp only [Set.mem_ofPred_eq]
      unfold nodeSupportTest
      have htail_pos : 0 < nodeTailTest (1 + 1 / ((m : ℝ) + 1)) x := by
        unfold nodeTailTest
        apply nodeClamp_pos_of_pos
        linarith
      have hdist_pos : 0 < min (Metric.infDist x (nonnegOrthant d)) 1 :=
        lt_min hpos_inf zero_lt_one
      have hball_one : nodeBallCutoff R x = 1 :=
        (nodeBallCutoff_props R).2.2.1 x hxR
      rw [hball_one, mul_one]
      exact (mul_pos hdist_pos htail_pos).ne'
    have hnull_union : ν₀ (⋃ m : ℕ, {x : EuclideanSpace ℝ (Fin d) |
        nodeSupportTest (d := d) R m x ≠ 0}) = 0 :=
      measure_iUnion_null hnull_each
    exact measure_mono_null hsub hnull_union
  have hcover : (nonnegOrthant d)ᶜ = ⋃ n : ℕ, (nonnegOrthant d)ᶜ ∩
      {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ (n + 1 : ℝ)} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_and_left]
    constructor
    · intro hxC
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact ⟨hxC, n, by linarith⟩
    · rintro ⟨hxC, n, -⟩
      exact hxC
  rw [hcover]
  exact measure_iUnion_null fun n => hnull_one (n + 1 : ℝ) (by positivity)

/-- `min (‖x‖ₑ ^ 2) 1` is the `ofReal` of the real minimum. -/
lemma node_min_enorm_sq_eq_ofReal {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    min (‖x‖ₑ ^ 2) 1 = ENNReal.ofReal (min (‖x‖ ^ 2) 1) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_min]

/-- A measure with finite second-moment integral has finite mass outside every positive radius. -/
lemma node_measure_ge_lt_top_of_isLevyMeasure {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {a : ℝ} (ha : 0 < a) :
    ν {x : EuclideanSpace ℝ (Fin d) | a ≤ ‖x‖} < ∞ := by
  set S : Set (EuclideanSpace ℝ (Fin d)) := {x | a ≤ ‖x‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  have hc : (0 : ℝ≥0∞) < ENNReal.ofReal (min (a ^ 2) 1) :=
    ENNReal.ofReal_pos.mpr (lt_min (sq_pos_of_pos ha) zero_lt_one)
  have hmono : ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal (min (a ^ 2) 1)) x ∂ν ≤
      ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := by
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, node_min_enorm_sq_eq_ofReal]
      have hmin_le : min (a ^ 2) 1 ≤ min (‖x‖ ^ 2) 1 :=
        min_le_min (by have hx' : a ≤ ‖x‖ := hx; nlinarith [hx']) le_rfl
      exact ENNReal.ofReal_le_ofReal hmin_le
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hlt : ENNReal.ofReal (min (a ^ 2) 1) * ν S < ∞ := by
    rw [← lintegral_indicator_const hS]
    exact lt_of_le_of_lt hmono hν.lintegral_lt_top
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hc.ne'] at hlt
  exact lt_irrefl ∞ hlt

/-- `nodeClamp` is monotone. -/
lemma monotone_nodeClamp : Monotone nodeClamp := by
  intro a b hab
  unfold nodeClamp
  exact max_le_max le_rfl (min_le_min le_rfl hab)

/-- A cutoff which is zero near the origin, one on an expanding annulus, and zero outside an
expanding ball. -/
noncomputable def nodeMomentCutoff (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  nodeClamp ((‖x‖ - 1 / ((m : ℝ) + 1)) / (1 / ((m : ℝ) + 1))) *
    nodeBallCutoff ((m : ℝ) + 1) x

/-- Basic properties of `nodeMomentCutoff`. -/
lemma nodeMomentCutoff_props (m : ℕ) :
    Continuous (nodeMomentCutoff (d := d) m) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ nodeMomentCutoff m x ∧ nodeMomentCutoff m x ≤ 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 / ((m : ℝ) + 1) → nodeMomentCutoff m x = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), (m : ℝ) + 2 ≤ ‖x‖ → nodeMomentCutoff m x = 0) := by
  have hc : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hcont_low : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
      nodeClamp ((‖x‖ - 1 / ((m : ℝ) + 1)) / (1 / ((m : ℝ) + 1))) :=
    continuous_nodeClamp.comp (by fun_prop)
  have hcont_high : Continuous (nodeBallCutoff (d := d) ((m : ℝ) + 1)) :=
    (nodeBallCutoff_props _).1
  refine ⟨hcont_low.mul hcont_high, ?_, ?_, ?_⟩
  · intro x
    refine ⟨?_, ?_⟩
    · exact mul_nonneg (nodeClamp_nonneg _) ((nodeBallCutoff_props _).2.1 x).1
    · calc
        nodeClamp _ * nodeBallCutoff ((m : ℝ) + 1) x ≤ 1 * 1 := by
          apply mul_le_mul (nodeClamp_le_one _) ((nodeBallCutoff_props _).2.1 x).2
            ((nodeBallCutoff_props _).2.1 x).1 zero_le_one
        _ = 1 := mul_one _
  · intro x hx
    have harg : (‖x‖ - 1 / ((m : ℝ) + 1)) / (1 / ((m : ℝ) + 1)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hc.le
      linarith
    unfold nodeMomentCutoff
    rw [nodeClamp_eq_zero_of_nonpos harg, zero_mul]
  · intro x hx
    have hball : nodeBallCutoff ((m : ℝ) + 1) x = 0 :=
      (nodeBallCutoff_props _).2.2.2 x (by linarith)
    unfold nodeMomentCutoff
    rw [hball, mul_zero]

/-- `nodeMomentCutoff m` is monotone in `m`. -/
lemma monotone_nodeMomentCutoff (x : EuclideanSpace ℝ (Fin d)) :
    Monotone (fun m : ℕ => nodeMomentCutoff (d := d) m x) := by
  intro m n hmn
  have hden_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hden_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hcn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hfrac : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left zero_le_one hden_m
    exact_mod_cast (show m + 1 ≤ n + 1 by omega)
  have hlow_arg : (‖x‖ - 1 / ((m : ℝ) + 1)) / (1 / ((m : ℝ) + 1)) ≤
      (‖x‖ - 1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hcm hcn]
    rw [one_div, one_div]
    field_simp [hden_m.ne', hden_n.ne']
    have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (show m + 1 ≤ n + 1 by omega)
    have hx_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith [hcast, hx_nonneg]
  have hlow : nodeClamp ((‖x‖ - 1 / ((m : ℝ) + 1)) / (1 / ((m : ℝ) + 1))) ≤
      nodeClamp ((‖x‖ - 1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1))) :=
    monotone_nodeClamp hlow_arg
  have hhigh_arg : ((m : ℝ) + 1 + 1 - ‖x‖) ≤ ((n : ℝ) + 1 + 1 - ‖x‖) := by
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hhigh : nodeBallCutoff ((m : ℝ) + 1) x ≤ nodeBallCutoff ((n : ℝ) + 1) x := by
    unfold nodeBallCutoff
    exact monotone_nodeClamp hhigh_arg
  have hlow_nn : 0 ≤ nodeClamp ((‖x‖ - 1 / ((m : ℝ) + 1)) / (1 / ((m : ℝ) + 1))) :=
    nodeClamp_nonneg _
  have hhigh_m_nn : 0 ≤ nodeBallCutoff ((m : ℝ) + 1) x := ((nodeBallCutoff_props _).2.1 x).1
  have hlow_n_nn : 0 ≤ nodeClamp ((‖x‖ - 1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1))) :=
    nodeClamp_nonneg _
  unfold nodeMomentCutoff
  exact mul_le_mul hlow hhigh hhigh_m_nn hlow_n_nn

/-- The moment test is a punctured test. -/
lemma isPuncturedTest_nodeMomentTest (m : ℕ) :
    IsPuncturedTest (fun x : EuclideanSpace ℝ (Fin d) =>
      min ‖x‖ 1 * nodeMomentCutoff (d := d) m x) := by
  have hcut := nodeMomentCutoff_props (d := d) m
  have hc : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  refine ⟨?_, ?_, ?_, 0, ?_⟩
  · exact ((continuous_norm.min continuous_const).mul hcut.1)
  · intro x
    exact mul_nonneg (le_min (norm_nonneg x) zero_le_one) (hcut.2.1 x).1
  · have hcont : Tendsto (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) (𝓝 0) (𝓝 0) :=
      (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin d))).mono_right (by simp)
    filter_upwards [hcont.eventually (Iio_mem_nhds hc)] with x hx
    rw [hcut.2.2.1 x (le_of_lt hx), mul_zero]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
        ((m : ℝ) + 2)).compl_mem_cocompact] with x hx
    have hx' : (m : ℝ) + 2 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
    rw [hcut.2.2.2 x (le_of_lt hx'), mul_zero]
    simp [hε]

/-- Punctured convergence and a uniform first-moment bound on a sequence give the same
first-moment bound for the limiting measure. -/
lemma node_lintegral_min_norm_le_of_tendstoPunctured
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : TendstoPunctured ν atTop ν₀) {C : ℝ≥0}
    (hC : ∀ n, ∫⁻ x, min ‖x‖ₑ 1 ∂ν n ≤ (C : ℝ≥0∞)) :
    ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ ≤ (C : ℝ≥0∞) := by
  have hEqMin : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
      (∫⁻ x, min ‖x‖ₑ 1 ∂μ) = ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂μ := by
    intro μ
    refine lintegral_congr fun x => ?_
    rw [← node_enorm_min_norm_one x,
      Real.enorm_eq_ofReal (le_min (norm_nonneg x) zero_le_one)]
  set g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x =>
    min ‖x‖ 1 * nodeMomentCutoff (d := d) m x with hg_def
  have hg_test : ∀ m, IsPuncturedTest (g m) := fun m => isPuncturedTest_nodeMomentTest m
  have hg_mono : ∀ x : EuclideanSpace ℝ (Fin d), Monotone (fun m => g m x) := by
    intro x m n hmn
    have hcut_mono := monotone_nodeMomentCutoff (d := d) x hmn
    have hmin_nn : 0 ≤ min ‖x‖ 1 := le_min (norm_nonneg x) zero_le_one
    exact mul_le_mul_of_nonneg_left hcut_mono hmin_nn
  have hg_tend : ∀ x : EuclideanSpace ℝ (Fin d),
      Tendsto (fun m => g m x) atTop (𝓝 (min ‖x‖ 1)) := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hzero : ∀ m : ℕ, g m 0 = 0 := by
        intro m
        have hcut0 : nodeMomentCutoff (d := d) m 0 = 0 := by
          unfold nodeMomentCutoff
          have hlow : nodeClamp ((‖(0 : EuclideanSpace ℝ (Fin d))‖ - 1 / ((m : ℝ) + 1)) /
              (1 / ((m : ℝ) + 1))) = 0 := by
            apply nodeClamp_eq_zero_of_nonpos
            have hc : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
            apply div_nonpos_of_nonpos_of_nonneg _ hc.le
            simp
            linarith
          rw [hlow, zero_mul]
        unfold g
        rw [hcut0, mul_zero]
      have hfun : (fun m : ℕ => g m 0) = fun _ => (0 : ℝ) := funext hzero
      rw [hfun]
      simp
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x‖ (2 / ‖x‖))
      have hev : ∀ᶠ m : ℕ in atTop, g m x = min ‖x‖ 1 := by
        refine eventually_atTop.2 ⟨N, fun m hm => ?_⟩
        have hNle : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hmax : max ‖x‖ (2 / ‖x‖) < (m : ℝ) := lt_of_lt_of_le hN (by linarith)
        have hup : ‖x‖ ≤ (m : ℝ) + 1 := by linarith [le_max_left ‖x‖ (2 / ‖x‖)]
        have htwo : 2 / ‖x‖ < (m : ℝ) + 1 := by linarith [le_max_right ‖x‖ (2 / ‖x‖)]
        have hc : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        have hlow_one : nodeClamp ((‖x‖ - 1 / ((m : ℝ) + 1)) /
            (1 / ((m : ℝ) + 1))) = 1 := by
          apply nodeClamp_eq_one_of_one_le
          rw [le_div_iff₀ hc]
          have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have htwo' : 2 / ((m : ℝ) + 1) ≤ ‖x‖ := by
            rw [div_le_iff₀ hden]
            have hm2 := (div_lt_iff₀ hnorm_pos).mp htwo
            simpa [mul_comm] using hm2.le
          have hmul2 : 2 * (1 / ((m : ℝ) + 1)) ≤ ‖x‖ := by
            simpa [div_eq_mul_inv, one_div] using htwo'
          linarith
        have hhigh_one : nodeBallCutoff ((m : ℝ) + 1) x = 1 :=
          (nodeBallCutoff_props _).2.2.1 x hup
        unfold g nodeMomentCutoff
        rw [hlow_one, hhigh_one, mul_one, mul_one]
      exact tendsto_const_nhds.congr' (hev.mono fun m hm => hm.symm)
  have hC_g : ∀ (m : ℕ) (n : ℕ),
      ∫⁻ x, ENNReal.ofReal (g m x) ∂ν n ≤ (C : ℝ≥0∞) := by
    intro m n
    calc
      ∫⁻ x, ENNReal.ofReal (g m x) ∂ν n ≤ ∫⁻ x, min ‖x‖ₑ 1 ∂ν n := by
        refine lintegral_mono fun x => ?_
        have hcut_le : nodeMomentCutoff (d := d) m x ≤ 1 := (nodeMomentCutoff_props m).2.1 x |>.2
        have hcut_nn : 0 ≤ nodeMomentCutoff (d := d) m x :=
          (nodeMomentCutoff_props m).2.1 x |>.1
        have hmin_nn : 0 ≤ min ‖x‖ 1 := le_min (norm_nonneg x) zero_le_one
        calc
          ENNReal.ofReal (g m x) = ENNReal.ofReal (min ‖x‖ 1 * nodeMomentCutoff m x) := rfl
          _ ≤ ENNReal.ofReal (min ‖x‖ 1 * 1) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcut_le hmin_nn)
          _ = ENNReal.ofReal (min ‖x‖ 1) := by rw [mul_one]
          _ = min ‖x‖ₑ 1 := by
            rw [← node_enorm_min_norm_one x,
              Real.enorm_eq_ofReal (le_min (norm_nonneg x) zero_le_one)]
      _ ≤ (C : ℝ≥0∞) := hC n
  have hC_nu₀ : ∀ m : ℕ, ∫⁻ x, ENNReal.ofReal (g m x) ∂ν₀ ≤ (C : ℝ≥0∞) := by
    intro m
    have hlim := hν (g m) (hg_test m)
    exact le_of_tendsto hlim (Eventually.of_forall fun n => hC_g m n)
  have hsup_point : ∀ x : EuclideanSpace ℝ (Fin d),
      (⨆ m : ℕ, ENNReal.ofReal (g m x)) = ENNReal.ofReal (min ‖x‖ 1) := by
    intro x
    have hofReal_mono : Monotone (ENNReal.ofReal : ℝ → ℝ≥0∞) :=
      fun a b hab => ENNReal.ofReal_le_ofReal hab
    have hmono : Monotone (fun m : ℕ => ENNReal.ofReal (g m x)) := by
      intro m n hmn
      exact hofReal_mono (hg_mono x hmn)
    have hlim_x : Tendsto (fun m : ℕ => ENNReal.ofReal (g m x)) atTop
        (𝓝 (ENNReal.ofReal (min ‖x‖ 1))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hg_tend x)
    exact iSup_eq_of_tendsto hmono hlim_x
  have hmeas : ∀ m : ℕ, Measurable fun x : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (g m x) := by
    intro m
    have hcont : Continuous (g m) := by
      have hcut := (nodeMomentCutoff_props (d := d) m).1
      exact (continuous_norm.min continuous_const).mul hcut
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  have hmono_fun : Monotone (fun m : ℕ => fun x : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (g m x)) := by
    intro m n hmn x
    exact ENNReal.ofReal_le_ofReal (hg_mono x hmn)
  calc
    ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀
        = ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂ν₀ := hEqMin ν₀
    _ = ∫⁻ x, (⨆ m : ℕ, ENNReal.ofReal (g m x)) ∂ν₀ := by
          refine lintegral_congr fun x => (hsup_point x).symm
    _ = ⨆ m : ℕ, ∫⁻ x, ENNReal.ofReal (g m x) ∂ν₀ := by
          rw [lintegral_iSup hmeas hmono_fun]
    _ ≤ (C : ℝ≥0∞) := iSup_le hC_nu₀

/-- If a measure has finite first moment `∫ min ‖x‖ 1`, there is a radius in `(0, 1)` whose
sphere has zero mass. -/
lemma node_exists_pos_lt_one_sphere_eq_zero {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ < ∞) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ ν₀ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = h} = 0 := by
  set bad : Set ℝ := {r : ℝ | 0 < r ∧ 0 < ν₀ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r}}
    with hbad_def
  have hbad_count : bad.Countable := by
    have hcover : bad ⊆ ⋃ m : ℕ,
        {r : ℝ | 0 < (ν₀.restrict {x : EuclideanSpace ℝ (Fin d) | 1 / ((m : ℝ) + 1) ≤ ‖x‖})
          {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r}} := by
      intro r hr
      have hr_pos : 0 < r := hr.1
      have hr' : 0 < ν₀ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r} := hr.2
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / r)
      have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hfrac : 1 / ((m : ℝ) + 1) < r := by
        have hm' : (1 : ℝ) / r < (m : ℝ) + 1 := by linarith
        have hmul : 1 < ((m : ℝ) + 1) * r := (div_lt_iff₀ hr_pos).mp hm'
        rw [div_lt_iff₀ hden]
        simpa [mul_comm] using hmul
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      have hBmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r} :=
        (measurableSet_singleton r).preimage continuous_norm.measurable
      have hsubset : {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r} ⊆
          {x : EuclideanSpace ℝ (Fin d) | 1 / ((m : ℝ) + 1) ≤ ‖x‖} := by
        intro x hx
        rw [Set.mem_ofPred_eq] at hx ⊢
        rw [hx]
        exact hfrac.le
      have hrestrict : (ν₀.restrict {x : EuclideanSpace ℝ (Fin d) | 1 / ((m : ℝ) + 1) ≤ ‖x‖})
          {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r} = ν₀ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r} := by
        rw [Measure.restrict_apply hBmeas, Set.inter_eq_left.mpr hsubset]
      change 0 < (ν₀.restrict {x : EuclideanSpace ℝ (Fin d) | 1 / ((m : ℝ) + 1) ≤ ‖x‖})
        {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r}
      rw [hrestrict]
      exact hr'
    refine (Set.countable_iUnion fun m => ?_).mono hcover
    have hSmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 1 / ((m : ℝ) + 1) ≤ ‖x‖} :=
      measurableSet_le measurable_const continuous_norm.measurable
    have hSfin : ν₀ {x : EuclideanSpace ℝ (Fin d) | 1 / ((m : ℝ) + 1) ≤ ‖x‖} < ∞ :=
      node_measure_ge_lt_top hfin (by positivity)
    have : IsFiniteMeasure (ν₀.restrict {x : EuclideanSpace ℝ (Fin d) |
        1 / ((m : ℝ) + 1) ≤ ‖x‖}) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hSfin⟩
    exact Measure.countable_meas_level_set_pos (μ := ν₀.restrict
      {x : EuclideanSpace ℝ (Fin d) | 1 / ((m : ℝ) + 1) ≤ ‖x‖}) continuous_norm.measurable
  have hnot_sub : ¬ Set.Ioo (0 : ℝ) 1 ⊆ bad := by
    intro hsub
    have hcnt : (Set.Ioo (0 : ℝ) 1).Countable := hbad_count.mono hsub
    rw [Cardinal.Real.Ioo_countable_iff] at hcnt
    linarith
  rw [Set.not_subset] at hnot_sub
  rcases hnot_sub with ⟨h, hhIoo, hhnotbad⟩
  refine ⟨h, hhIoo.1, hhIoo.2, ?_⟩
  have hnot_pos : ¬ 0 < ν₀ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = h} := by
    intro hpos
    exact hhnotbad ⟨hhIoo.1, hpos⟩
  exact le_antisymm (le_of_not_gt hnot_pos) bot_le

/-- The sharp remainder integral can be written as the difference of the first term and the
truncated linear term, for any finite-first-moment measure supported on the orthant. -/
lemma node_integral_remainder_eq {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hsupp : ν (nonnegOrthant d)ᶜ = 0) (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞)
    {h : ℝ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    ∫ x, nodeRemainder h u x ∂ν =
      (∫ x, (1 - Real.exp (-⟪u, x⟫)) ∂ν) -
        ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, ⟪u, x⟫ ∂ν := by
  have hmin_int := node_integrable_min_norm_one hfin
  have h1_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      1 - Real.exp (-⟪u, x⟫)) ν := by
    refine Integrable.mono' (hmin_int.const_mul (max ‖u‖ 1))
      ((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.inner continuous_id).neg)).aestronglyMeasurable) ?_
    filter_upwards [node_ae_mem_nonnegOrthant hsupp] with x hxC
    have h := one_sub_exp_neg_inner_bounds hu hxC
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have h2_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      {x | ‖x‖ ≤ h}.indicator (fun x => ⟪u, x⟫) x) ν :=
    node_integrable_inner_indicator_ball hfin h u
  have hnode_eq : ∀ᵐ x ∂ν, nodeRemainder h u x =
      (1 - Real.exp (-⟪u, x⟫)) - ({x | ‖x‖ ≤ h}.indicator (fun x => ⟪u, x⟫) x) := by
    filter_upwards [node_ae_mem_nonnegOrthant hsupp] with x hxC
    unfold nodeRemainder
    rw [nodeAbs_of_mem hxC]
    by_cases hxh : ‖x‖ ≤ h <;> simp [hxh]
  rw [integral_congr_ae hnode_eq, integral_sub h1_int h2_int]
  rw [integral_indicator (measurableSet_le continuous_norm.measurable measurable_const)]

/-- The inner product commutes with the ball integral of the identity. -/
lemma node_inner_integral_ball_eq {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x ∂ν⟫ =
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, ⟪u, x⟫ ∂ν := by
  have hball_set : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hball_int := node_integrable_indicator_ball hfin h
  have hcomp := ContinuousLinearMap.integral_comp_comm (innerSL ℝ u) hball_int
  have hrew : (∫ x, innerSL ℝ u ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator id x) ∂ν)
      = ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, ⟪u, x⟫ ∂ν := by
    rw [← integral_indicator hball_set]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : ‖x‖ ≤ h <;> simp [hx, innerSL_apply_apply]
  have hball_eq : (∫ x, {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator id x ∂ν)
      = ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x ∂ν := by
    rw [integral_indicator hball_set]
    simp
  calc
    ⟪u, ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x ∂ν⟫
        = (innerSL ℝ u) (∫ x, {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator id x ∂ν) := by
          rw [hball_eq, innerSL_apply_apply]
    _ = ∫ x, innerSL ℝ u ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}.indicator id x) ∂ν :=
          hcomp.symm
    _ = ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, ⟪u, x⟫ ∂ν := hrew

/-- For a measure supported on the orthant with finite first moment, the normalized truncated
exponential integral vanishes as the parameter tends to infinity. -/
lemma node_tendsto_div_integral_one_sub_exp
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hsupp : ν₀ (nonnegOrthant d)ᶜ = 0) (hfin : ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ < ∞) (i : Fin d) :
    Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) *
      ∫ x, (1 - Real.exp (-(((n : ℝ) + 1) * x i))) ∂ν₀) atTop (𝓝 0) := by
  set t : ℕ → ℝ := fun n => (n : ℝ) + 1 with ht_def
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n => by dsimp [t]; positivity
  have ht_end : Tendsto t atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt B
    refine ⟨N, fun n hn => ?_⟩
    have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [t]
    linarith
  set F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x =>
    (1 - Real.exp (-(t n * x i))) / t n with hF_def
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) ν₀ := by
    intro n
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
        (1 - Real.exp (-(t n * x i))) / t n := by fun_prop
    exact hcont.aestronglyMeasurable
  have hbound_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ 1) ν₀ :=
    node_integrable_min_norm_one hfin
  have hbound : ∀ n, ∀ᵐ x ∂ν₀, ‖F n x‖ ≤ min ‖x‖ 1 := by
    intro n
    filter_upwards [node_ae_mem_nonnegOrthant hsupp] with x hx
    have hxi : 0 ≤ x i := hx i
    have hxi_le : x i ≤ ‖x‖ := (le_abs_self _).trans (PiLp.norm_apply_le x i)
    have hnonneg : 0 ≤ 1 - Real.exp (-(t n * x i)) := by
      have harg : 0 ≤ t n * x i := mul_nonneg (ht_pos n).le hxi
      have : Real.exp (-(t n * x i)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hxi_le : x i ≤ ‖x‖ := (le_abs_self _).trans (PiLp.norm_apply_le x i)
    have hdiv_le : (1 - Real.exp (-(t n * x i))) / t n ≤ min ‖x‖ 1 := by
      have hnum_le : 1 - Real.exp (-(t n * x i)) ≤ t n * x i := by
        have := Real.add_one_le_exp (-(t n * x i))
        linarith
      by_cases hx1 : ‖x‖ ≤ 1
      · rw [min_eq_left hx1, div_le_iff₀ (ht_pos n)]
        have ht1 : 1 ≤ t n := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [hnum_le, hxi_le, ht_pos n, ht1]
      · rw [min_eq_right (le_of_not_ge hx1), div_le_iff₀ (ht_pos n)]
        have hnum_le1 : 1 - Real.exp (-(t n * x i)) ≤ 1 := by
          have := Real.exp_pos (-(t n * x i))
          linarith
        have ht1 : 1 ≤ t n := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [hnum_le1, ht1]
    have hdiv_nn : 0 ≤ (1 - Real.exp (-(t n * x i))) / t n := div_nonneg hnonneg (ht_pos n).le
    dsimp [F]
    rw [abs_of_nonneg hdiv_nn]
    exact hdiv_le
  have hlim : ∀ᵐ x ∂ν₀, Tendsto (fun n : ℕ => F n x) atTop (𝓝 0) := by
    filter_upwards [node_ae_mem_nonnegOrthant hsupp] with x hx
    have hxi : 0 ≤ x i := hx i
    have hnonneg : ∀ n : ℕ, 0 ≤ F n x := by
      intro n
      have harg : 0 ≤ t n * x i := mul_nonneg (ht_pos n).le hxi
      have hle : Real.exp (-(t n * x i)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact div_nonneg (by linarith) (ht_pos n).le
    have hupper : ∀ n : ℕ, F n x ≤ 1 / t n := by
      intro n
      dsimp [F]
      have hnum_le1 : 1 - Real.exp (-(t n * x i)) ≤ 1 := by
        have := Real.exp_pos (-(t n * x i))
        linarith
      exact div_le_div_of_nonneg_right hnum_le1 (ht_pos n).le
    have hzero_tend : Tendsto (fun n : ℕ => (1 : ℝ) / t n) atTop (𝓝 0) :=
      ht_end.const_div_atTop (1 : ℝ)
    refine squeeze_zero (fun n => hnonneg n) (fun n => hupper n) hzero_tend
  have hDCT := tendsto_integral_of_dominated_convergence (μ := ν₀)
    (F := F) (f := fun _ => (0 : ℝ)) (bound := fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ 1)
    hF_meas hbound_int hbound hlim
  have hDCT0 : Tendsto (fun n : ℕ => ∫ x, F n x ∂ν₀) atTop (𝓝 0) := by
    simpa using hDCT
  have hEq : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) *
      ∫ x, (1 - Real.exp (-(((n : ℝ) + 1) * x i))) ∂ν₀ = ∫ x, F n x ∂ν₀ := by
    intro n
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp [F, t]
    ring
  refine hDCT0.congr' (Eventually.of_forall fun n => (hEq n).symm)

/-- Extraction of a limiting characteristic pair on the orthant from a punctured-convergent
subsequence of Lévy measures and pointwise convergence of the orthant exponents. -/
lemma exists_orthantPair_of_subseq_tendstoPunctured
    {T : ℕ → OrthantPair d} {k : ℕ → ℕ} (_hk : StrictMono k)
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} (hν₀ : ν₀.IsLevyMeasure)
    (hν : TendstoPunctured (fun n => (T (k n)).levy) atTop ν₀)
    {C₁ : ℝ≥0}
    (hfirst_bound : ∀ n, ∫⁻ x, min ‖x‖ₑ 1 ∂(T (k n)).levy ≤ (C₁ : ℝ≥0∞))
    {h : ℝ} (hh : 0 < h) (hsphere : ν₀ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = h} = 0)
    {Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : ∀ u ∈ nonnegOrthant d,
      Tendsto (fun n => orthantExponent (T (k n)) u) atTop (𝓝 (Φ₀ u))) :
    ∃ T' : OrthantPair d, T'.levy = ν₀ ∧
      ∀ u ∈ nonnegOrthant d, orthantExponent T' u = Φ₀ u := by
  have hsupp₀ : ν₀ (nonnegOrthant d)ᶜ = 0 :=
    node_support_orthant_of_tendstoPunctured (fun n => (T (k n)).levy_compl) hν
  have hCν₀ : ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ ≤ (C₁ : ℝ≥0∞) :=
    node_lintegral_min_norm_le_of_tendstoPunctured hν hfirst_bound
  have hfin₀ : ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ < ∞ := lt_of_le_of_lt hCν₀ (by simp)
  set ρ : ℝ := min h 1 with hρ_def
  have hρ_pos : 0 < ρ := lt_min hh zero_lt_one
  have hρ_le1 : ρ ≤ 1 := min_le_right _ _
  have hCreal : (0 : ℝ) ≤ (C₁ : ℝ) := C₁.coe_nonneg
  have hfirst_local : ∀ n,
      (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
        ENNReal.ofReal (min ‖x‖ 1) ∂(T (k n)).levy).toReal ≤ (C₁ : ℝ) := by
    intro n
    have hball_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ} :=
      measurableSet_le continuous_norm.measurable measurable_const
    have hle_lin : ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
          ENNReal.ofReal (min ‖x‖ 1) ∂(T (k n)).levy ≤
        ∫⁻ x, min ‖x‖ₑ 1 ∂(T (k n)).levy := by
      rw [← lintegral_indicator hball_meas]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ}
      · rw [Set.indicator_of_mem hx]
        rw [← node_enorm_min_norm_one x,
          Real.enorm_eq_ofReal (le_min (norm_nonneg x) zero_le_one)]
      · rw [Set.indicator_of_notMem hx]
        exact bot_le
    have hto := ENNReal.toReal_mono (by simp : (C₁ : ℝ≥0∞) ≠ ∞)
      (le_trans hle_lin (hfirst_bound n))
    simpa using hto
  have hrem_conv : ∀ u ∈ nonnegOrthant d,
      Tendsto (fun n => ∫ x, nodeRemainder h u x ∂(T (k n)).levy) atTop
        (𝓝 (∫ x, nodeRemainder h u x ∂ν₀)) := by
    intro u hu
    exact node_tendsto_integral_remainder (ν := fun n => (T (k n)).levy) (ν₀ := ν₀)
      hν (fun n => (T (k n)).lintegral_lt_top) hfin₀ hh hsphere hu hρ_pos hρ_le1 hCreal hfirst_local
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i => EuclideanSpace.single i 1
  have he_mem : ∀ i, e i ∈ nonnegOrthant d := by
    intro i j
    by_cases hji : j = i
    · subst hji
      simp [e]
    · simp [e, hji]
  have he_coord : ∀ (i : Fin d) (v : EuclideanSpace ℝ (Fin d)), ⟪e i, v⟫ = v i := by
    intro i v
    change ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i
    rw [EuclideanSpace.inner_single_left]
    simp
  let Bcoord : Fin d → ℝ := fun i => Φ₀ (e i) - ∫ x, nodeRemainder h (e i) x ∂ν₀
  have hcoord : ∀ i : Fin d,
      Tendsto (fun n => (T (k n)).truncDrift h i) atTop (𝓝 (Bcoord i)) := by
    intro i
    have hE := hconv (e i) (he_mem i)
    have hR := hrem_conv (e i) (he_mem i)
    have hsub := hE.sub hR
    have hfun : (fun n => (T (k n)).truncDrift h i) = fun n =>
        orthantExponent (T (k n)) (e i) -
          ∫ x, nodeRemainder h (e i) x ∂(T (k n)).levy := by
      funext n
      have hdecomp := orthantExponent_eq_truncDrift_add_integral (T (k n)) (h := h) (e i) (he_mem i)
      have hin : ⟪e i, (T (k n)).truncDrift h⟫ = (T (k n)).truncDrift h i := he_coord i _
      rw [hdecomp, hin]
      ring
    have htarget : Tendsto (fun n => orthantExponent (T (k n)) (e i) -
        ∫ x, nodeRemainder h (e i) x ∂(T (k n)).levy) atTop (𝓝 (Bcoord i)) := by
      simpa [Bcoord] using hsub
    rwa [hfun]
  let B : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 Bcoord
  have hBcoord : ∀ i : Fin d, B i = Bcoord i := fun i => rfl
  have hcoord_pi : Tendsto (fun n => (EuclideanSpace.equiv (Fin d) ℝ) ((T (k n)).truncDrift h))
      atTop (𝓝 ((EuclideanSpace.equiv (Fin d) ℝ) B)) := by
    rw [tendsto_pi_nhds]
    intro i
    have hfun : (fun n => ((EuclideanSpace.equiv (Fin d) ℝ) ((T (k n)).truncDrift h)) i) =
        fun n => (T (k n)).truncDrift h i := rfl
    have hlim : ((EuclideanSpace.equiv (Fin d) ℝ) B) i = Bcoord i := by
      simp [B, EuclideanSpace.equiv]
    rw [hfun, hlim]
    exact hcoord i
  have hB : Tendsto (fun n => (T (k n)).truncDrift h) atTop (𝓝 B) := by
    have hsymm := ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto _).comp hcoord_pi
    have hfun : (fun n => (EuclideanSpace.equiv (Fin d) ℝ).symm
        ((EuclideanSpace.equiv (Fin d) ℝ) ((T (k n)).truncDrift h))) =
        fun n => (T (k n)).truncDrift h := by
      funext n
      exact (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply _
    have hlim : (EuclideanSpace.equiv (Fin d) ℝ).symm
        ((EuclideanSpace.equiv (Fin d) ℝ) B) = B :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply B
    rw [← hfun, ← hlim]
    exact hsymm
  have hΦ₀_formula : ∀ u ∈ nonnegOrthant d,
      Φ₀ u = ⟪u, B⟫ + ∫ x, nodeRemainder h u x ∂ν₀ := by
    intro u hu
    have hinner_tend : Tendsto (fun n => ⟪u, (T (k n)).truncDrift h⟫) atTop (𝓝 ⟪u, B⟫) :=
      ((continuous_const.inner continuous_id).tendsto _).comp hB
    have hsl := hinner_tend.add (hrem_conv u hu)
    have hfun : (fun n => orthantExponent (T (k n)) u) = fun n =>
        ⟪u, (T (k n)).truncDrift h⟫ + ∫ x, nodeRemainder h u x ∂(T (k n)).levy := by
      funext n
      exact orthantExponent_eq_truncDrift_add_integral (T (k n)) (h := h) u hu
    have hsl' : Tendsto (fun n => orthantExponent (T (k n)) u) atTop
        (𝓝 (⟪u, B⟫ + ∫ x, nodeRemainder h u x ∂ν₀)) := by
      rwa [hfun]
    exact tendsto_nhds_unique (hconv u hu) hsl'
  let J : EuclideanSpace ℝ (Fin d) := ∫ x in {x | ‖x‖ ≤ h}, x ∂ν₀
  let a : EuclideanSpace ℝ (Fin d) := B - J
  have hinner_J : ∀ u : EuclideanSpace ℝ (Fin d),
      ⟪u, J⟫ = ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, ⟪u, x⟫ ∂ν₀ :=
    fun u => node_inner_integral_ball_eq hfin₀ h u
  have ha_mem : a ∈ nonnegOrthant d := by
    intro i
    let t : ℕ → ℝ := fun n => (n : ℝ) + 1
    have ht_pos : ∀ n : ℕ, 0 < t n := fun n => by dsimp [t]; positivity
    have hΦ_nonneg : ∀ n : ℕ, 0 ≤ Φ₀ (t n • e i) := by
      intro n
      have hu_mem : t n • e i ∈ nonnegOrthant d := fun j =>
        mul_nonneg (ht_pos n).le (he_mem i j)
      exact ge_of_tendsto (hconv _ hu_mem)
        (Eventually.of_forall fun m => orthantExponent_nonneg _ hu_mem)
    have hidentity : ∀ n : ℕ, Φ₀ (t n • e i) =
        t n * a i + ∫ x, (1 - Real.exp (-(t n * x i))) ∂ν₀ := by
      intro n
      have hu_mem : t n • e i ∈ nonnegOrthant d := fun j =>
        mul_nonneg (ht_pos n).le (he_mem i j)
      have hinner_smul : ∀ x : EuclideanSpace ℝ (Fin d),
          ⟪t n • e i, x⟫ = t n * x i := by
        intro x
        rw [inner_smul_left, he_coord i x]
        simp
      have hinner_B : ⟪t n • e i, B⟫ = t n * B i := by
        rw [inner_smul_left, he_coord i B]
        simp
      have hJ_coord : J i = ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x i ∂ν₀ := by
        have h1 : J i = ⟪e i, J⟫ := (he_coord i J).symm
        rw [h1, hinner_J (e i)]
        exact integral_congr_ae (ae_of_all _ fun x => he_coord i x)
      have hlinear : (∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h},
          ⟪t n • e i, x⟫ ∂ν₀) = t n * J i := by
        have hcongr : (fun x : EuclideanSpace ℝ (Fin d) => ⟪t n • e i, x⟫) =
            fun x => t n * x i := funext hinner_smul
        rw [hcongr, integral_const_mul, hJ_coord]
      have hrem := node_integral_remainder_eq (h := h) hsupp₀ hfin₀ hu_mem
      have hfirst_eq : (∫ x : EuclideanSpace ℝ (Fin d),
          1 - Real.exp (-⟪t n • e i, x⟫) ∂ν₀) =
          ∫ x, (1 - Real.exp (-(t n * x i))) ∂ν₀ := by
        exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hinner_smul x])
      rw [hΦ₀_formula _ hu_mem, hinner_B, hrem, hfirst_eq, hlinear]
      have ha_i : a i = B i - J i := rfl
      rw [ha_i]
      ring
    have hdiv_id : ∀ n : ℕ, Φ₀ (t n • e i) / t n =
        a i + (1 / t n) * ∫ x, (1 - Real.exp (-(t n * x i))) ∂ν₀ := by
      intro n
      rw [hidentity n, add_div, mul_div_cancel_left₀ _ (ht_pos n).ne']
      congr 1
      ring
    have hDCT := node_tendsto_div_integral_one_sub_exp hsupp₀ hfin₀ i
    have hlim_a : Tendsto (fun n : ℕ =>
        a i + (1 / t n) * ∫ x, (1 - Real.exp (-(t n * x i))) ∂ν₀) atTop (𝓝 (a i)) := by
      have h := (tendsto_const_nhds (x := a i)).add hDCT
      simpa [t] using h
    have hlim_div : Tendsto (fun n : ℕ => Φ₀ (t n • e i) / t n) atTop (𝓝 (a i)) := by
      refine hlim_a.congr' (Eventually.of_forall fun n => ?_)
      exact (hdiv_id n).symm
    exact ge_of_tendsto hlim_div (Eventually.of_forall fun n =>
      div_nonneg (hΦ_nonneg n) (ht_pos n).le)
  let T' : OrthantPair d :=
    { drift := a
      levy := ν₀
      drift_mem := ha_mem
      levy_compl := hsupp₀
      levy_zero := hν₀.zero
      lintegral_lt_top := hfin₀ }
  refine ⟨T', rfl, ?_⟩
  have htrunc_B : T'.truncDrift h = B := by
    unfold OrthantPair.truncDrift
    dsimp [T', a]
    abel
  have hB_T' : Tendsto (fun n => (T (k n)).truncDrift h) atTop (𝓝 (T'.truncDrift h)) := by
    rw [htrunc_B]
    exact hB
  have hexp_tend := orthantExponent_tendsto_of_truncDrift_punctured
    (T := fun n => T (k n)) (T₀ := T') hh (by simpa [T'] using hsphere) hB_T' hν
  intro u hu
  exact (tendsto_nhds_unique (hconv u hu) (hexp_tend u hu)).symm

/-- [kallenberg2021], Theorem 7.7(iii), closure on the nonnegative orthant: weak limits of laws with
orthant exponents are supported on the orthant and have an orthant exponent. -/
theorem exists_orthantPair_of_tendsto {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → OrthantPair d}
    (hsupp : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ = 0)
    (hT : ∀ n, ∀ u ∈ nonnegOrthant d,
      laplaceTransform (μ n : Measure (EuclideanSpace ℝ (Fin d))) u =
        Real.exp (-orthantExponent (T n) u))
    (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ = 0 ∧
      ∃ T₀ : OrthantPair d, ∀ u ∈ nonnegOrthant d,
        laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u =
          Real.exp (-orthantExponent T₀ u) := by
  classical
  -- The limit law is supported on the closed orthant.
  have hsupp₀ : (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ = 0 := by
    have hopen : IsOpen (nonnegOrthant d)ᶜ := isClosed_nonnegOrthant.isOpen_compl
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hopen
    have hzero : (atTop : Filter ℕ).liminf
        (fun n => (μ n : Measure (EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ) = 0 := by
      simp [hsupp]
    simpa [hzero] using hle
  -- Positivity of the limiting Laplace transform on the orthant.
  have hLpos : ∀ u ∈ nonnegOrthant d, 0 < laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u := by
    intro u hu
    unfold laplaceTransform
    have hInt : Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x))
        (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine Integrable.of_bound
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x)).aestronglyMeasurable
        1 ?_
      filter_upwards [node_ae_mem_nonnegOrthant hsupp₀] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (inner_nonneg_of_mem_nonnegOrthant hu hx))
    have : NeZero (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) := ⟨by
      intro h0
      have h1 : (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) Set.univ = 1 := measure_univ
      rw [h0] at h1
      simp at h1⟩
    exact integral_exp_pos hInt
  let Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun u =>
    -Real.log (laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u)
  have hconv : ∀ u ∈ nonnegOrthant d,
      Tendsto (fun n => orthantExponent (T n) u) atTop (𝓝 (Φ₀ u)) := by
    intro u hu
    have hlap : Tendsto (fun n => laplaceTransform (μ n : Measure (EuclideanSpace ℝ (Fin d))) u)
        atTop (𝓝 (laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u)) :=
      Kallenberg.Internal.LimitTheorems.tendsto_laplaceIntegral_of_tendsto μ μ₀
        (fun n => node_ae_mem_nonnegOrthant (hsupp n))
        (node_ae_mem_nonnegOrthant hsupp₀) hμ (fun i => hu i)
    have hExp : Tendsto (fun n => Real.exp (-orthantExponent (T n) u)) atTop
        (𝓝 (laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u)) := by
      have hEq : (fun n => Real.exp (-orthantExponent (T n) u)) =
          fun n => laplaceTransform (μ n : Measure (EuclideanSpace ℝ (Fin d))) u := by
        funext n
        exact (hT n u hu).symm
      rw [hEq]
      exact hlap
    have hlog := (Real.continuousAt_log (hLpos u hu).ne').tendsto.comp hExp
    have hneg : Tendsto (fun n => -orthantExponent (T n) u) atTop
        (𝓝 (Real.log (laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u))) := by
      simpa [Function.comp_def, Real.log_exp] using hlog
    simpa [Φ₀] using hneg.neg
  -- The limiting exponent tends to zero along `ε • 1`.
  have hΦ₀_tend : Tendsto (fun ε : ℝ => Φ₀ (ε • allOnes d)) (𝓝[>] 0) (𝓝 0) := by
    have hpath : Tendsto (fun ε : ℝ => ε • allOnes d) (𝓝[>] 0) (𝓝[nonnegOrthant d] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have hbase : Tendsto (fun ε : ℝ => ε • allOnes d) (𝓝[>] 0) (𝓝 ((0 : ℝ) • allOnes d)) :=
          hid.smul_const (allOnes d)
        simpa using hbase
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        intro i
        exact mul_nonneg (le_of_lt hε) (allOnes_mem_nonnegOrthant i)
    have hcont0 := Kallenberg.Internal.LimitTheorems.continuousWithinAt_laplaceIntegral
      (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (node_ae_mem_nonnegOrthant hsupp₀)
      (u := (0 : EuclideanSpace ℝ (Fin d)))
    have hlap0 : Tendsto (fun ε : ℝ => laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
        (ε • allOnes d)) (𝓝[>] 0) (𝓝 (laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) 0)) :=
      hcont0.tendsto.comp hpath
    have hlap0_one : laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) 0 = 1 := by
      unfold laplaceTransform
      simp [measureReal_def]
    rw [hlap0_one] at hlap0
    have hlog0 := (Real.continuousAt_log one_ne_zero).tendsto.comp hlap0
    simpa [Φ₀, Real.log_one] using hlog0.neg
  -- Uniform bounds and tail tightness.
  have hE1 : Tendsto (fun n => orthantExponent (T n) (allOnes d)) atTop (𝓝 (Φ₀ (allOnes d))) :=
    hconv (allOnes d) allOnes_mem_nonnegOrthant
  rcases node_first_moment_bound_of_exp hE1 with ⟨C₁, hC₁⟩
  rcases node_second_moment_bound_of_exp hE1 with ⟨C₂, hC₂⟩
  have htail := node_tendsto_iSup_levy_tail_of_orthantExponent hconv hΦ₀_tend
  -- Extract a punctured-convergent subsequence of Lévy measures.
  obtain ⟨k, ν₀, hk, hν₀, hνpunct⟩ := exists_subseq_tendstoPunctured
    (fun n => node_isLevyMeasure_levy_of_orthantPair (T n)) hC₂ htail
  have hC₁_sub : ∀ n, ∫⁻ x, min ‖x‖ₑ 1 ∂(T (k n)).levy ≤ (C₁ : ℝ≥0∞) :=
    fun n => hC₁ (k n)
  have hCν₀ : ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ ≤ (C₁ : ℝ≥0∞) :=
    node_lintegral_min_norm_le_of_tendstoPunctured hνpunct hC₁_sub
  have hfin₀ : ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ < ∞ := lt_of_le_of_lt hCν₀ (by simp)
  obtain ⟨h, hh, hh1, hsphere⟩ := node_exists_pos_lt_one_sphere_eq_zero (ν₀ := ν₀) hfin₀
  have hk_tend : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨N, fun n hn => ?_⟩
    exact le_trans hn (hk.id_le n)
  have hconv_sub : ∀ u ∈ nonnegOrthant d,
      Tendsto (fun n => orthantExponent (T (k n)) u) atTop (𝓝 (Φ₀ u)) :=
    fun u hu => (hconv u hu).comp hk_tend
  obtain ⟨T₀, hlevy₀, hexp₀⟩ := exists_orthantPair_of_subseq_tendstoPunctured
    (T := T) (k := k) hk hν₀ hνpunct hC₁_sub hh hsphere hconv_sub
  refine ⟨hsupp₀, T₀, ?_⟩
  intro u hu
  have hE := hexp₀ u hu
  have hEq : Real.exp (-orthantExponent T₀ u) =
      laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u := by
    rw [hE]
    dsimp [Φ₀]
    rw [neg_neg, Real.exp_log (hLpos u hu)]
  exact hEq.symm

/-- Along the ray `ε • 1` inside the orthant, the orthant exponent tends to zero when the
corresponding Laplace transform is continuous at the origin. -/
lemma orthantExponent_tendsto_zero_along_ray
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T₀ : OrthantPair d}
    (hsupp₀ : (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ = 0)
    (hT₀ : ∀ u ∈ nonnegOrthant d,
      laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u =
        Real.exp (-orthantExponent T₀ u)) :
    Tendsto (fun ε : ℝ => orthantExponent T₀ (ε • allOnes d)) (𝓝[>] 0) (𝓝 0) := by
  have hpath : Tendsto (fun ε : ℝ => ε • allOnes d) (𝓝[>] 0) (𝓝[nonnegOrthant d] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hbase : Tendsto (fun ε : ℝ => ε • allOnes d) (𝓝[>] 0)
          (𝓝 ((0 : ℝ) • allOnes d)) := hid.smul_const (allOnes d)
      simpa using hbase
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      intro i
      exact mul_nonneg (le_of_lt hε) (allOnes_mem_nonnegOrthant i)
  have hcont0 := Kallenberg.Internal.LimitTheorems.continuousWithinAt_laplaceIntegral
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (node_ae_mem_nonnegOrthant hsupp₀)
    (u := (0 : EuclideanSpace ℝ (Fin d)))
  have hlap0 : Tendsto (fun ε : ℝ => laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
      (ε • allOnes d)) (𝓝[>] 0)
      (𝓝 (laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) 0)) :=
    hcont0.tendsto.comp hpath
  have hlap0_one : laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) 0 = 1 := by
    unfold laplaceTransform
    simp [measureReal_def]
  rw [hlap0_one] at hlap0
  have hlog0 := (Real.continuousAt_log one_ne_zero).tendsto.comp hlap0
  have hElog : ∀ u ∈ nonnegOrthant d, orthantExponent T₀ u =
      -Real.log (laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u) := by
    intro u hu
    rw [hT₀ u hu, Real.log_exp]
    ring
  have hneglog : Tendsto (fun ε : ℝ =>
      -Real.log (laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (ε • allOnes d)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := hlog0.neg
    simpa [Real.log_one] using h
  refine hneglog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hmem : ε • allOnes d ∈ nonnegOrthant d := fun i =>
    mul_nonneg (le_of_lt hε) (allOnes_mem_nonnegOrthant i)
  exact (hElog (ε • allOnes d) hmem).symm

/-- Restricting a global first-moment bound to the ball of radius `ρ ≤ 1`. -/
lemma node_ball_first_moment_le_of_global
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {C₁ : ℝ≥0} {ρ : ℝ} (_hρ1 : ρ ≤ 1)
    (hC : ∫⁻ x, min ‖x‖ₑ 1 ∂ν ≤ (C₁ : ℝ≥0∞)) :
    (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
      ENNReal.ofReal (min ‖x‖ 1) ∂ν).toReal ≤ (C₁ : ℝ) := by
  have hball_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hle_lin : ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
        ENNReal.ofReal (min ‖x‖ 1) ∂ν ≤ ∫⁻ x, min ‖x‖ₑ 1 ∂ν := by
    rw [← lintegral_indicator hball_meas]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ}
    · rw [Set.indicator_of_mem hx]
      rw [← node_enorm_min_norm_one x,
        Real.enorm_eq_ofReal (le_min (norm_nonneg x) zero_le_one)]
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hto := ENNReal.toReal_mono (by simp : (C₁ : ℝ≥0∞) ≠ ∞) (le_trans hle_lin hC)
  simpa using hto

/-- Any subsequence of orthant exponents converging to a fixed limit has a further subsequence
whose truncated drifts converge and whose Lévy measures converge puncturedly. -/
lemma exists_subseq_truncDrift_punctured_of_orthantExponent_tendsto
    {T : ℕ → OrthantPair d} {T₀ : OrthantPair d}
    {h : ℝ} (hh : 0 < h) (hsphere : T₀.levy {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = h} = 0)
    (hconv : ∀ u ∈ nonnegOrthant d,
      Tendsto (fun n => orthantExponent (T n) u) atTop (𝓝 (orthantExponent T₀ u)))
    (hE₀_ray : Tendsto (fun ε : ℝ => orthantExponent T₀ (ε • allOnes d)) (𝓝[>] 0) (𝓝 0))
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ l : ℕ → ℕ, StrictMono l ∧
      Tendsto (fun m => (T (ns (l m))).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
      TendstoPunctured (fun m => (T (ns (l m))).levy) atTop T₀.levy := by
  let Tsub : ℕ → OrthantPair d := fun n => T (ns n)
  have hconv_sub : ∀ u ∈ nonnegOrthant d,
      Tendsto (fun n => orthantExponent (Tsub n) u) atTop (𝓝 (orthantExponent T₀ u)) :=
    fun u hu => (hconv u hu).comp hns
  have hE1 := hconv_sub (allOnes d) allOnes_mem_nonnegOrthant
  rcases node_first_moment_bound_of_exp hE1 with ⟨C₁, hC₁⟩
  rcases node_second_moment_bound_of_exp hE1 with ⟨C₂, hC₂⟩
  have htail := node_tendsto_iSup_levy_tail_of_orthantExponent hconv_sub hE₀_ray
  obtain ⟨k, ν₀, hk, hν₀, hνpunct⟩ := exists_subseq_tendstoPunctured
    (fun n => node_isLevyMeasure_levy_of_orthantPair (Tsub n)) hC₂ htail
  have hC₁_sub : ∀ n, ∫⁻ x, min ‖x‖ₑ 1 ∂(Tsub (k n)).levy ≤ (C₁ : ℝ≥0∞) :=
    fun n => hC₁ (k n)
  have hCν₀ : ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ ≤ (C₁ : ℝ≥0∞) :=
    node_lintegral_min_norm_le_of_tendstoPunctured hνpunct hC₁_sub
  have hfin₀ : ∫⁻ x, min ‖x‖ₑ 1 ∂ν₀ < ∞ := lt_of_le_of_lt hCν₀ (by simp)
  obtain ⟨h', hh', hh'1, hsphere'⟩ := node_exists_pos_lt_one_sphere_eq_zero (ν₀ := ν₀) hfin₀
  have hk_tend : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨N, fun n hn => le_trans hn (hk.id_le n)⟩
  have hconv_subsub : ∀ u ∈ nonnegOrthant d,
      Tendsto (fun n => orthantExponent (Tsub (k n)) u) atTop (𝓝 (orthantExponent T₀ u)) :=
    fun u hu => (hconv_sub u hu).comp hk_tend
  obtain ⟨T', hlevy', hexp'⟩ := exists_orthantPair_of_subseq_tendstoPunctured
    (T := Tsub) (k := k) hk hν₀ hνpunct hC₁_sub hh' hsphere' hconv_subsub
  have hT' : T' = T₀ := orthantPair_eq_of_orthantExponent_eq hexp'
  have hν₀eq : ν₀ = T₀.levy := by
    rw [← hlevy', hT']
  have hνpunct_T₀ : TendstoPunctured (fun m => (Tsub (k m)).levy) atTop T₀.levy := by
    simpa [hν₀eq] using hνpunct
  have hfin_T₀ : ∫⁻ x, min ‖x‖ₑ 1 ∂T₀.levy < ∞ := by
    simpa [hν₀eq] using hfin₀
  set ρ : ℝ := min h 1 with hρ_def
  have hρ_pos : 0 < ρ := lt_min hh zero_lt_one
  have hρ_le1 : ρ ≤ 1 := min_le_right _ _
  have hfirst_local : ∀ n,
      (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ ρ},
        ENNReal.ofReal (min ‖x‖ 1) ∂(Tsub (k n)).levy).toReal ≤ (C₁ : ℝ) :=
    fun n => node_ball_first_moment_le_of_global hρ_le1 (hC₁_sub n)
  have hrem_conv : ∀ u ∈ nonnegOrthant d,
      Tendsto (fun m => ∫ x, nodeRemainder h u x ∂(Tsub (k m)).levy) atTop
        (𝓝 (∫ x, nodeRemainder h u x ∂T₀.levy)) := by
    intro u hu
    exact node_tendsto_integral_remainder (ν := fun m => (Tsub (k m)).levy) (ν₀ := T₀.levy)
      hνpunct_T₀ (fun m => (Tsub (k m)).lintegral_lt_top) hfin_T₀ hh hsphere hu
      hρ_pos hρ_le1 C₁.coe_nonneg hfirst_local
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i => EuclideanSpace.single i 1
  have he_mem : ∀ i, e i ∈ nonnegOrthant d := by
    intro i j
    by_cases hji : j = i
    · subst hji; simp [e]
    · simp [e, hji]
  have he_coord : ∀ (i : Fin d) (v : EuclideanSpace ℝ (Fin d)), ⟪e i, v⟫ = v i := by
    intro i v
    change ⟪EuclideanSpace.single i (1 : ℝ), v⟫ = v i
    rw [EuclideanSpace.inner_single_left]
    simp
  have hcoord : ∀ i : Fin d,
      Tendsto (fun m => (Tsub (k m)).truncDrift h i) atTop (𝓝 ((T₀.truncDrift h) i)) := by
    intro i
    have hE := hconv_subsub (e i) (he_mem i)
    have hR := hrem_conv (e i) (he_mem i)
    have hsub := hE.sub hR
    have hdecomp_n : ∀ m : ℕ, orthantExponent (Tsub (k m)) (e i) =
        (Tsub (k m)).truncDrift h i + ∫ x, nodeRemainder h (e i) x ∂(Tsub (k m)).levy := by
      intro m
      have hdec := orthantExponent_eq_truncDrift_add_integral (Tsub (k m)) (h := h) (e i) (he_mem i)
      have hin : ⟪e i, (Tsub (k m)).truncDrift h⟫ = (Tsub (k m)).truncDrift h i := he_coord i _
      rwa [hin] at hdec
    have hdecomp_0 := orthantExponent_eq_truncDrift_add_integral T₀ (h := h) (e i) (he_mem i)
    have hin0 : ⟪e i, T₀.truncDrift h⟫ = (T₀.truncDrift h) i := he_coord i _
    rw [hin0] at hdecomp_0
    have hfun : (fun m => (Tsub (k m)).truncDrift h i) =
        fun m => orthantExponent (Tsub (k m)) (e i) -
          ∫ x, nodeRemainder h (e i) x ∂(Tsub (k m)).levy := by
      funext m
      rw [hdecomp_n m]
      ring
    have htarget : Tendsto (fun m => orthantExponent (Tsub (k m)) (e i) -
        ∫ x, nodeRemainder h (e i) x ∂(Tsub (k m)).levy) atTop
        (𝓝 ((T₀.truncDrift h) i)) := by
      have hlim : orthantExponent T₀ (e i) - ∫ x, nodeRemainder h (e i) x ∂T₀.levy =
          (T₀.truncDrift h) i := by
        rw [hdecomp_0]
        ring
      rw [← hlim]
      exact hsub
    rwa [hfun]
  have hB_sub : Tendsto (fun m => (Tsub (k m)).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) := by
    have hpi : Tendsto (fun m => (EuclideanSpace.equiv (Fin d) ℝ) ((Tsub (k m)).truncDrift h))
        atTop (𝓝 ((EuclideanSpace.equiv (Fin d) ℝ) (T₀.truncDrift h))) := by
      rw [tendsto_pi_nhds]
      intro i
      have hfun : (fun m => ((EuclideanSpace.equiv (Fin d) ℝ) ((Tsub (k m)).truncDrift h)) i) =
          fun m => (Tsub (k m)).truncDrift h i := rfl
      have hlim : ((EuclideanSpace.equiv (Fin d) ℝ) (T₀.truncDrift h)) i =
          (T₀.truncDrift h) i := by
        simp [EuclideanSpace.equiv]
      rw [hfun, hlim]
      exact hcoord i
    have hsymm := ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto _).comp hpi
    have hfun : (fun m => (EuclideanSpace.equiv (Fin d) ℝ).symm
        ((EuclideanSpace.equiv (Fin d) ℝ) ((Tsub (k m)).truncDrift h))) =
        fun m => (Tsub (k m)).truncDrift h := by
      funext m
      exact (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply _
    have hlim : (EuclideanSpace.equiv (Fin d) ℝ).symm
        ((EuclideanSpace.equiv (Fin d) ℝ) (T₀.truncDrift h)) = T₀.truncDrift h :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply _
    rw [← hfun, ← hlim]
    exact hsymm
  exact ⟨k, hk, hB_sub, hνpunct_T₀⟩

/-- [kallenberg2021], Theorem 7.7(iii), for the Euclidean norm: weak convergence of laws on the
nonnegative orthant with prescribed orthant exponents is equivalent to convergence of the truncated
drift at a sphere of zero limiting Lévy mass and punctured vague convergence of the Lévy measures.
-/
theorem tendsto_iff_of_orthantExponent {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → OrthantPair d} {T₀ : OrthantPair d}
    (hsupp : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ = 0)
    (hsupp₀ : (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (nonnegOrthant d)ᶜ = 0)
    (hT : ∀ n, ∀ u ∈ nonnegOrthant d,
      laplaceTransform (μ n : Measure (EuclideanSpace ℝ (Fin d))) u =
        Real.exp (-orthantExponent (T n) u))
    (hT₀ : ∀ u ∈ nonnegOrthant d,
      laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u =
        Real.exp (-orthantExponent T₀ u))
    {h : ℝ} (hh : 0 < h) (hsphere : T₀.levy {x | ‖x‖ = h} = 0) :
    Tendsto μ atTop (𝓝 μ₀) ↔
      Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
        TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy := by
  constructor
  · intro hμ
    have hconv : ∀ u ∈ nonnegOrthant d,
        Tendsto (fun n => orthantExponent (T n) u) atTop (𝓝 (orthantExponent T₀ u)) := by
      intro u hu
      have hlap : Tendsto (fun n => laplaceTransform (μ n : Measure (EuclideanSpace ℝ (Fin d))) u)
          atTop (𝓝 (laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u)) :=
        (Kallenberg.weak_convergence_iff_laplace μ μ₀
          (fun n => node_ae_mem_nonnegOrthant (hsupp n))
          (node_ae_mem_nonnegOrthant hsupp₀)).mp hμ u hu
      have hlap' : Tendsto (fun n => Real.exp (-orthantExponent (T n) u)) atTop
          (𝓝 (Real.exp (-orthantExponent T₀ u))) := by
        have hEqn : (fun n => Real.exp (-orthantExponent (T n) u)) =
            fun n => laplaceTransform (μ n : Measure (EuclideanSpace ℝ (Fin d))) u := by
          funext n
          exact (hT n u hu).symm
        have hEq₀ : Real.exp (-orthantExponent T₀ u) =
            laplaceTransform (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u := (hT₀ u hu).symm
        rw [hEqn, hEq₀]
        exact hlap
      have hlog := (Real.continuousAt_log (Real.exp_pos (-orthantExponent T₀ u)).ne').tendsto.comp hlap'
      have hneg : Tendsto (fun n => -orthantExponent (T n) u) atTop
          (𝓝 (-orthantExponent T₀ u)) := by
        simpa [Function.comp_def, Real.log_exp] using hlog
      simpa using hneg.neg
    have hE₀_ray := orthantExponent_tendsto_zero_along_ray hsupp₀ hT₀
    have hB : Tendsto (fun n => (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) := by
      refine tendsto_of_subseq_tendsto (x := fun n => (T n).truncDrift h) ?_
      intro ns hns
      obtain ⟨l, hl, hBl, -⟩ :=
        exists_subseq_truncDrift_punctured_of_orthantExponent_tendsto
          (T := T) (T₀ := T₀) hh hsphere hconv hE₀_ray hns
      exact ⟨l, hBl⟩
    have hν : TendstoPunctured (fun n => (T n).levy) atTop T₀.levy := by
      intro f hf
      refine tendsto_of_subseq_tendsto
        (x := fun n => ∫⁻ x, ENNReal.ofReal (f x) ∂(T n).levy) ?_
      intro ns hns
      obtain ⟨l, hl, -, hνl⟩ :=
        exists_subseq_truncDrift_punctured_of_orthantExponent_tendsto
          (T := T) (T₀ := T₀) hh hsphere hconv hE₀_ray hns
      exact ⟨l, hνl f hf⟩
    exact ⟨hB, hν⟩
  · rintro ⟨hB, hν⟩
    exact tendsto_orthant_of_truncDrift_punctured hsupp hsupp₀ hT hT₀ hh hsphere hB hν

end Kallenberg.Internal.InfinitelyDivisible
