/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.ClosedChain
public import Kallenberg.Internal.MalliavinCalculus.GaussianModels
public import Kallenberg.Internal.MalliavinCalculus.GaussianStein
public import Kallenberg.Internal.MalliavinCalculus.GradientDensity
public import Kallenberg.Internal.MalliavinCalculus.GraphLimits
public import Kallenberg.Internal.MalliavinCalculus.ScalarFactor
public import Kallenberg.Internal.MalliavinCalculus.SmoothCore
public import Kallenberg.Internal.MalliavinCalculus.SmoothDivergence
public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Auxiliary results: The cube has no bounded density

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

namespace Kallenberg.Internal.MalliavinCalculus

/-- The coordinate process on the real line generates the Borel σ-field. -/
private lemma borel_le_processMeasurableSpace :
    Real.measurableSpace ≤ processMeasurableSpace (fun h x : ℝ ↦ h * x) := by
  have h : MeasurableSpace.comap (fun x : ℝ ↦ (1 : ℝ) * x) Real.measurableSpace =
      Real.measurableSpace := by
    simp only [one_mul]
    exact MeasurableSpace.comap_id
  exact h.ge.trans
    (le_iSup (fun h : ℝ ↦ MeasurableSpace.comap (fun x : ℝ ↦ h * x) Real.measurableSpace) 1)

/-- On the standard Gaussian line, every continuous function in `L^p` belongs to the `L^p` space of
the coordinate process. -/
theorem CubicNormal.memGaussianLp_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {p : ℝ≥0∞}
    (hp : MemLp f p (gaussianReal 0 1)) :
    MemGaussianLp (fun h x : ℝ ↦ h * x) f p (gaussianReal 0 1) :=
  ⟨hp, (hf.measurable.mono borel_le_processMeasurableSpace le_rfl).stronglyMeasurable.aestronglyMeasurable⟩

/-- Every power is square integrable under the standard Gaussian measure. -/
theorem CubicNormal.memLp_pow (m : ℕ) : MemLp (fun x : ℝ ↦ x ^ m) 2 (gaussianReal 0 1) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (p := ((m * 2 : ℕ) : ℝ≥0∞))
    (hp := ENNReal.natCast_ne_top _)).integrable_norm_pow'
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [id_eq, Real.norm_eq_abs, pow_mul, ← abs_pow, abs_sq]

/-- On the standard Gaussian line, the power `x ^ m` has the Malliavin derivative `m * x ^ (m - 1)`
in `L²`. -/
theorem CubicNormal.hasMalliavinDerivative_pow (m : ℕ) :
    HasMalliavinDerivative (fun h x : ℝ ↦ h * x) (gaussianReal 0 1) 2
      (fun x ↦ x ^ m) (fun x ↦ (m : ℝ) * x ^ (m - 1)) := by
  obtain ⟨hζ, hζm⟩ := GaussianModels.standard
  obtain ⟨c, B, hB, hc⟩ := GaussianStein.cutoff
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hid : HasMalliavinDerivative (fun h x : ℝ ↦ h * x) (gaussianReal 0 1) 2
      (fun x ↦ x) (fun _ ↦ (1 : ℝ)) := by
    have h := hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (p := 2)
      (by norm_num) (isSmoothCylinderDerivative_coordinate (fun h x : ℝ ↦ h * x) 1)
    simpa only [one_mul] using h
  have hder (n : ℕ) (x : ℝ) :
      HasDerivAt (fun y ↦ c n y ^ m) ((m : ℝ) * c n x ^ (m - 1) * deriv (c n) x) x :=
    ((hc n).1.differentiable_one x).hasDerivAt.fun_pow m
  have hpowle (n k : ℕ) (x : ℝ) : |c n x ^ k| ≤ |x| ^ k := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hc n).2.2.1 x).1 k
  have hev (x : ℝ) : ∀ᶠ n in atTop, c n x = x ∧ deriv (c n) x = 1 := by
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact (hc n).2.2.2 x (by linarith)
  have habs (k : ℕ) : MemLp (fun x : ℝ ↦ |x| ^ k) 2 (gaussianReal 0 1) := by
    refine (CubicNormal.memLp_pow k).norm.congr_norm (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    simp
  have hseq (n : ℕ) : HasMalliavinDerivative (fun h x : ℝ ↦ h * x) (gaussianReal 0 1) 2
      (fun x ↦ c n x ^ m) (fun x ↦ (m : ℝ) * c n x ^ (m - 1) * deriv (c n) x) := by
    obtain ⟨M, hM⟩ := (hc n).2.1.exists_bound_of_continuous (hc n).1.continuous
    have hbound : ∃ C : ℝ, ∀ x, |deriv (fun y ↦ c n y ^ m) x| ≤ C := by
      refine ⟨(m : ℝ) * M ^ (m - 1) * B, fun x ↦ ?_⟩
      have hMx : |c n x| ≤ M := hM x
      have hM0 : 0 ≤ M := (abs_nonneg _).trans hMx
      rw [(hder n x).deriv, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      gcongr
      exact ((hc n).2.2.1 x).2
    have h := ClosedChain.unary hζ hζm (p := 2) (by norm_num) (by norm_num)
      (g := fun y ↦ c n y ^ m) ((hc n).1.pow m) hbound hid
    refine hasMalliavinDerivative_congr h (Eventually.of_forall fun x ↦ rfl)
      (Eventually.of_forall fun x ↦ ?_)
    simp only [(hder n x).deriv, smul_eq_mul, mul_one]
  refine SmoothCore.closed hζm (p := 2) (by norm_num) (by norm_num) _ _ _ _ hseq ?_ ?_
  · refine GraphLimits.dominated (by norm_num) (by norm_num) (B := fun x ↦ |x| ^ m)
      (fun n ↦ (hseq n).1.1.aestronglyMeasurable) (habs m)
      (fun n ↦ Eventually.of_forall fun x ↦ hpowle n m x) (Eventually.of_forall fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev x] with n hn
    rw [hn.1]
  · refine GraphLimits.dominated (by norm_num) (by norm_num)
      (B := fun x ↦ (m : ℝ) * B * |x| ^ (m - 1))
      (fun n ↦ (hseq n).2.1.1.aestronglyMeasurable) ((habs (m - 1)).const_mul _)
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast]
      calc
        (m : ℝ) * |c n x ^ (m - 1)| * |deriv (c n) x| ≤ (m : ℝ) * |x| ^ (m - 1) * B := by
          gcongr
          · exact hpowle n (m - 1) x
          · exact ((hc n).2.2.1 x).2
        _ = (m : ℝ) * B * |x| ^ (m - 1) := by ring
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x] with n hn
      rw [hn.1, hn.2, mul_one]

/-- On the standard Gaussian line, the divergence of `3 * x ^ 2` is `3 * x ^ 3 - 6 * x`. -/
theorem CubicNormal.hasDivergence_three_mul_sq :
    HasDivergence (fun h x : ℝ ↦ h * x) (gaussianReal 0 1)
      (fun x ↦ 3 * x ^ 2) (fun x ↦ 3 * x ^ 3 - 6 * x) := by
  obtain ⟨hζ, hζm⟩ := GaussianModels.standard
  have hone : HasDivergence (fun h x : ℝ ↦ h * x) (gaussianReal 0 1)
      (fun _ ↦ (1 : ℝ)) (fun x ↦ x) := by
    have hconst : IsSmoothCylinderDerivative (fun h x : ℝ ↦ h * x) (fun _ ↦ (1 : ℝ))
        (fun _ ↦ (0 : ℝ)) :=
      ⟨0, Fin.elim0, fun _ ↦ 1, contDiff_const, ⟨0, fun i ↦ Fin.elim0 i⟩, rfl, by simp⟩
    simpa using SmoothDivergence.single hζ hζm hconst (1 : ℝ)
  have hsq : HasMalliavinDerivative (fun h x : ℝ ↦ h * x) (gaussianReal 0 1) 2
      (fun x ↦ 3 * x ^ 2) (fun x ↦ 6 * x) := by
    have h2 := CubicNormal.hasMalliavinDerivative_pow 2
    have h := (ClosedChain.linear hζ hζm (p := 2) (by norm_num) (by norm_num)).2 3 0 _ _ _ _ h2 h2
    refine hasMalliavinDerivative_congr h (Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · simp
    · simp only [smul_eq_mul]
      norm_num
      ring
  have hY : MemLp (fun x : ℝ ↦ (3 * x ^ 2) • (1 : ℝ)) 2 (gaussianReal 0 1) := by
    simpa only [smul_eq_mul, mul_one] using (CubicNormal.memLp_pow 2).const_mul 3
  have hγ : MemLp (fun x : ℝ ↦ 3 * x ^ 2 * x - inner ℝ (6 * x) (1 : ℝ)) 2 (gaussianReal 0 1) := by
    have h := ((CubicNormal.memLp_pow 3).const_mul 3).sub ((CubicNormal.memLp_pow 1).const_mul 6)
    refine h.congr_norm (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    congr 1
    simp
    ring
  have h := hasDivergence_smul hζ hζm hsq hone
    (CubicNormal.memGaussianLp_of_continuous (by fun_prop) hY)
    (CubicNormal.memGaussianLp_of_continuous (by fun_prop) hγ)
  refine hasDivergence_congr h (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · simp
  · simp
    ring

/-- The law of the cube of a standard normal variable has no bounded density, continuous or not. -/
theorem CubicNormal.not_exists_bounded_density :
    ¬ ∃ g : ℝ → ℝ, (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧
      (gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 3) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  rintro ⟨g, ⟨C, hC⟩, hg⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  let c : ℝ := gaussianPDFReal 0 1 0 / 2
  have hpdf0 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hc0 : 0 < c := half_pos hpdf0
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), c < gaussianPDFReal 0 1 r :=
    hcont.continuousAt.eventually_const_lt (half_lt_self hpdf0)
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), C * r ^ 2 < c := by
    have h : ContinuousAt (fun r : ℝ ↦ C * r ^ 2) 0 := by fun_prop
    exact h.eventually_lt_const (by simpa using hc0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hnear (x : ℝ) (hx : x ∈ Set.Icc (-r) r) : c < gaussianPDFReal 0 1 x := by
    refine (hball ?_).1
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr hx).trans_lt (half_lt_self hε)
  have hCr : C * r ^ 2 < c := by
    refine (hball ?_).2
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]
    exact half_lt_self hε
  have hlower : ENNReal.ofReal c * ENNReal.ofReal (r - -r) ≤
      gaussianReal 0 1 (Set.Icc (-r) r) := by
    rw [gaussianReal_apply 0 one_ne_zero, ← Real.volume_Icc, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Icc fun x hx ↦
      ENNReal.ofReal_le_ofReal (hnear x hx).le
  have hsub : Set.Icc (-r) r ⊆ (fun x : ℝ ↦ x ^ 3) ⁻¹' Set.Icc (-r ^ 3) (r ^ 3) := by
    intro x hx
    have hmono : StrictMono fun x : ℝ ↦ x ^ 3 := Odd.strictMono_pow (by decide)
    refine ⟨?_, hmono.monotone hx.2⟩
    have h : (-r) ^ 3 ≤ x ^ 3 := hmono.monotone hx.1
    exact (show -r ^ 3 = (-r) ^ 3 by ring).le.trans h
  have hupper : (gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 3) (Set.Icc (-r ^ 3) (r ^ 3)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (r ^ 3 - -r ^ 3) := by
    rw [hg, withDensity_apply _ measurableSet_Icc, ← Real.volume_Icc, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Icc fun x _ ↦
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x))
  rw [Measure.map_apply (by fun_prop) measurableSet_Icc] at hupper
  have hmass := hlower.trans ((measure_mono hsub).trans hupper)
  rw [← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul hC0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 (by have := pow_pos hr 3; linarith))] at hmass
  have hlt := mul_lt_mul_of_pos_right hCr hr
  nlinarith

/-- A counterexample for [kallenberg2021], Theorem 21.31, without divergence of the normalized
gradient: the cube of a standard normal variable has an `L²` derivative which is almost surely
nonzero and belongs to the divergence domain, but its law has no bounded continuous density, and its
normalized gradient has no divergence. -/
theorem exists_hasDivergence_gradient_not_exists_bounded_continuous_density :
    let ζ : ℝ → ℝ → ℝ := fun h x ↦ h * x
    let ξ : ℝ → ℝ := fun x ↦ x ^ 3
    let U : ℝ → ℝ := fun x ↦ 3 * x ^ 2
    let P : Measure ℝ := gaussianReal 0 1
    ∃ γ : ℝ → ℝ,
      IsIsonormal ζ P ∧ (∀ h, Measurable (ζ h)) ∧ Measurable ξ ∧
      HasMalliavinDerivative ζ P 2 ξ U ∧ HasDivergence ζ P U γ ∧
      (∀ᵐ x ∂P, 0 < ‖U x‖) ∧
      (¬ ∃ η, HasDivergence ζ P (fun x ↦ (‖U x‖ ^ 2)⁻¹ • U x) η) ∧
      ¬ ∃ g : ℝ → ℝ, Continuous g ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧
        P.map ξ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  intro ζ ξ U P
  obtain ⟨hζ, hζm⟩ := GaussianModels.standard
  have hξm : Measurable ξ := measurable_id.pow_const 3
  have hξ : HasMalliavinDerivative ζ P 2 ξ U := by
    have h := CubicNormal.hasMalliavinDerivative_pow 3
    norm_num at h
    exact h
  have hU : ∀ᵐ x ∂P, 0 < ‖U x‖ := by
    have hnull : NullSingletonClass P := nullSingletonClass_gaussianReal one_ne_zero
    have hne : ∀ᵐ x ∂P, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hx
    exact norm_pos_iff.mpr (mul_ne_zero three_ne_zero (pow_ne_zero 2 hx))
  have hdens : ¬ ∃ g : ℝ → ℝ, Continuous g ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧
      P.map ξ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
    fun ⟨g, _, hb, hg⟩ ↦ CubicNormal.not_exists_bounded_density ⟨g, hb, hg⟩
  refine ⟨fun x ↦ 3 * x ^ 3 - 6 * x, hζ, hζm, hξm, hξ, CubicNormal.hasDivergence_three_mul_sq, hU,
    ?_, hdens⟩
  rintro ⟨η, hη⟩
  obtain ⟨hcont, -, hb, hg⟩ :=
    continuous_bounded_density_of_hasDivergence_normalized_gradient hζ hζm hξ hξm hU hη
  exact hdens ⟨_, hcont, hb, hg⟩

end Kallenberg.Internal.MalliavinCalculus
