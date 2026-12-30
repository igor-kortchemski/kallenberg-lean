/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.StochasticGeometry.ClockDensity
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.StochasticGeometry.ClockDensity
import Kallenberg.Internal.BrownianCalculus.IdentityPath
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.BrownianCalculus.BrownianIntegralRepresentation
import Kallenberg.Internal.Process.TailEvents
import Kallenberg.Internal.Exchangeability.RotationMatrixAction
import Kallenberg.StochasticCalculus.CovariationChecks
import Kallenberg.StochasticCalculus.QuadraticVariation
import Kallenberg.Internal.StochasticCalculus.TimeChangeCrossing
import Mathlib.Analysis.BoundedVariation

/-! # Auxiliary results: Trace clock and predictable factor

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`: the
matrix of the covariations of a vector of continuous local martingales has positive semidefinite
increments, and it is the integral of `σ σᵀ` with respect to its trace, for a predictable matrix
`σ`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix

universe u

namespace Kallenberg.Internal.Semimartingales.MatrixRoot

open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.StochasticGeometry

variable {d : ℕ}

/-! ### Positive semidefinite matrices -/

section Matrices

private lemma posSemidef_of_iff {m : Fin d → Fin d → ℝ} :
    (Matrix.of m).PosSemidef ↔ (∀ i j, m i j = m j i) ∧ ∀ x : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, x i * x j * m i j := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian.ext_iff]
  refine and_congr ⟨fun h i j ↦ by simpa using h j i, fun h i j ↦ by simpa using h j i⟩ (forall_congr' fun x ↦ ?_)
  have h : star x ⬝ᵥ Matrix.of m *ᵥ x = ∑ i, ∑ j, x i * x j * m i j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h]

/-- The entries of a positive semidefinite matrix are bounded by its trace. -/
private lemma abs_apply_le_trace {m : Fin d → Fin d → ℝ} (hm : (Matrix.of m).PosSemidef) (i j : Fin d) : |m i j| ≤ ∑ k, m k k := by
  have hdiag (k : Fin d) : 0 ≤ m k k := hm.diag_nonneg
  rcases eq_or_ne i j with rfl | hij
  · rw [abs_of_nonneg (hdiag i)]
    exact Finset.single_le_sum (f := fun k ↦ m k k) (fun k _ ↦ hdiag k) (Finset.mem_univ i)
  obtain ⟨hs, hq⟩ := posSemidef_of_iff.1 hm
  have h2 : m i i + m j j ≤ ∑ k, m k k := by
    rw [← Finset.sum_pair (f := fun k ↦ m k k) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hdiag k
  have key (ε : ℝ) : ∑ k, ∑ l, (Pi.single i 1 + Pi.single j ε : Fin d → ℝ) k * (Pi.single i 1 + Pi.single j ε : Fin d → ℝ) l * m k l =
      m i i + ε * m i j + ε * m j i + ε * ε * m j j := by
    simp only [Pi.add_apply, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have h3 := hq (Pi.single i 1 + Pi.single j 1)
  have h4 := hq (Pi.single i 1 + Pi.single j (-1))
  rw [key] at h3 h4
  rw [← hs i j] at h3 h4
  have h5 := hdiag i
  have h6 := hdiag j
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Matrices

/-! ### The increments of a covariation matrix -/

section Increments

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

private lemma isCovariation_mul_mul (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hV : IsCovariation 𝓕 P M N V) (a b : ℝ) :
    IsCovariation 𝓕 P (fun t ω ↦ a * M t ω) (fun t ω ↦ b * N t ω) fun t ω ↦ a * b * V t ω := by
  have h1 := Kallenberg.isCovariation_linear h𝓕 hM hM hN hV hV a 0
  simp only [zero_mul, add_zero] at h1
  have h2 := Kallenberg.isCovariation_linear h𝓕 hN hN (IsContinuousLocalMartingale.const_mul hM a) (Kallenberg.isCovariation_comm.1 h1) (Kallenberg.isCovariation_comm.1 h1) b 0
  simp only [zero_mul, add_zero] at h2
  have h3 := Kallenberg.isCovariation_comm.1 h2
  have h4 : (fun t ω ↦ a * b * V t ω) = fun t ω ↦ b * (a * V t ω) := by
    funext t ω
    ring
  rwa [h4]

variable {M : Fin d → ℝ≥0 → Ω → ℝ} {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}

/-- Almost surely, the quadratic form of the covariation matrix at a fixed vector is nondecreasing
in time. -/
private lemma ae_monotone_quadraticForm (h𝓕 : 𝓕.IsCompleteFor P) (hM : ∀ i, IsContinuousLocalMartingale 𝓕 P (M i))
    (hC : ∀ i j, IsCovariation 𝓕 P (M i) (M j) fun t ω ↦ C t ω i j) (x : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ ∑ i, ∑ j, x i * x j * C t ω i j := by
  have hM' (i : Fin d) : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ x i * M i t ω := IsContinuousLocalMartingale.const_mul (hM i) (x i)
  have h1 (i j : Fin d) := isCovariation_mul_mul h𝓕 (hM i) (hM j) (hC i j) (x i) (x j)
  have h0 := Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
  have hN := (Internal.BrownianCalculus.isCovariation_sum_left h𝓕 hM' h0.1
    (fun i ↦ Kallenberg.isCovariation_comm.1 (h0.2.2 _ (hM' i))) Finset.univ).1
  have h2 (i : Fin d) := (Internal.BrownianCalculus.isCovariation_sum_left h𝓕 hM' (hM' i)
    (fun j ↦ Kallenberg.isCovariation_comm.1 (h1 i j)) Finset.univ).2
  have h3 := (Internal.BrownianCalculus.isCovariation_sum_left h𝓕 hM' hN (fun i ↦ Kallenberg.isCovariation_comm.1 (h2 i)) Finset.univ).2
  exact (Kallenberg.isCovariation_self_monotone h𝓕 hN).1 _ h3

/-- Almost surely, the covariation matrix of a vector of continuous local martingales has positive
semidefinite increments, for all times together. -/
theorem ae_posSemidef_sub (h𝓕 : 𝓕.IsCompleteFor P) (hM : ∀ i, IsContinuousLocalMartingale 𝓕 P (M i))
    (hC : ∀ i j, IsCovariation 𝓕 P (M i) (M j) fun t ω ↦ C t ω i j) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t → (Matrix.of (C t ω) - Matrix.of (C s ω)).PosSemidef := by
  have hsymm : ∀ᵐ ω ∂P, ∀ i j t, C t ω i j = C t ω j i := ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
    Kallenberg.isCovariation_unique h𝓕 (hM i) (hM j) (hC i j) (Kallenberg.isCovariation_comm.1 (hC j i))
  have hmono : ∀ᵐ ω ∂P, ∀ q : Fin d → ℚ, Monotone fun t ↦ ∑ i, ∑ j, (q i : ℝ) * (q j : ℝ) * C t ω i j :=
    ae_all_iff.2 fun q ↦ ae_monotone_quadraticForm h𝓕 hM hC fun i ↦ (q i : ℝ)
  filter_upwards [hsymm, hmono] with ω h1 h2 s t hst
  change (Matrix.of fun i j ↦ C t ω i j - C s ω i j).PosSemidef
  refine posSemidef_of_iff.2 ⟨fun i j ↦ by rw [h1 i j t, h1 i j s], fun x ↦ ?_⟩
  have hd : DenseRange (Pi.map fun (_ : Fin d) (q : ℚ) ↦ (q : ℝ)) := DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  refine hd.induction_on (p := fun x : Fin d → ℝ ↦ 0 ≤ ∑ i, ∑ j, x i * x j * (C t ω i j - C s ω i j)) x
    (isClosed_le continuous_const (by fun_prop)) fun q ↦ ?_
  have h3 := h2 q hst
  simp only [Pi.map_apply, mul_sub, Finset.sum_sub_distrib]
  exact sub_nonneg.2 h3

end Increments

/-! ### Matrix-valued paths and the clock of the trace -/

section Paths

/-- The clock `t + tr c_t` of a matrix-valued path. -/
private noncomputable def traceClock (c : ℝ≥0 → Fin d → Fin d → ℝ) (t : ℝ≥0) : ℝ := (t : ℝ) + ∑ k, c t k k

/-- The matrix of the slope densities of a path with respect to the clock of its trace. -/
private noncomputable def slopeMatrix (c : ℝ≥0 → Fin d → Fin d → ℝ) (s : ℝ≥0) (i j : Fin d) : ℝ :=
  slopeDensity (fun t ↦ c t i j) (traceClock c) s

/-- The square root of the density of a matrix-valued path with respect to its trace. -/
private noncomputable def rootDensity (c : ℝ≥0 → Fin d → Fin d → ℝ) (s : ℝ≥0) (i j : Fin d) : ℝ :=
  Internal.Exchangeability.posSemidefSqrt d (Matrix.of fun i j ↦ slopeMatrix c s i j / ∑ k, slopeMatrix c s k k) i j

/-- The backward slopes of a path converge almost everywhere to its slope density, for a clock whose
increments bound those of the path. -/
private lemma ae_tendsto_slopeDensity {a c : ℝ≥0 → ℝ} (hc : Continuous c) (hm : StrictMono c) (h0 : c 0 = 0) (hle : ∀ t : ℝ≥0, (t : ℝ) ≤ c t)
    (hac : ∀ s t, s ≤ t → |a t - a s| ≤ c t - c s) :
    ∀ᵐ s ∂pathMeasure c, Tendsto (fun n ↦ PrimitiveTests.back a s n / PrimitiveTests.back c s n) atTop (𝓝 (slopeDensity a c s)) := by
  obtain ⟨e, he⟩ := exists_orderIso_clock hc hm h0 hle
  have hmap := map_pathMeasure_clock hc he
  have hem : Measurable e := e.monotone.measurable
  let b : ℝ → ℝ := fun x ↦ a (e.symm x.toNNReal)
  have hbc (s : ℝ≥0) : b (c s) = a s := by simp [b, ← he]
  have hb1 (x y : ℝ) (hxy : x ≤ y) : |b y - b x| ≤ |y - x| := by
    refine (hac _ _ (e.symm.monotone (Real.toNNReal_le_toNNReal hxy))).trans ?_
    rw [← he, ← he, e.apply_symm_apply, e.apply_symm_apply, Real.coe_toNNReal', Real.coe_toNNReal']
    exact (le_abs_self _).trans (abs_max_sub_max_le_abs _ _ _)
  have hb : LipschitzWith 1 b := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm x]
      exact hb1 x y h
    · exact hb1 y x h
  have hdiff : ∀ᵐ s ∂pathMeasure c, DifferentiableAt ℝ b (c s) := by
    have h1 := ae_restrict_of_ae (s := Set.Ici (0 : ℝ)) hb.ae_differentiableAt_real
    rw [← Internal.BrownianCalculus.lebesgueNNReal_map_coe, ← hmap] at h1
    have h2 := ae_of_ae_map hem.aemeasurable (ae_of_ae_map NNReal.continuous_coe.measurable.aemeasurable h1)
    simpa only [he] using h2
  have hne : ∀ᵐ s ∂pathMeasure c, s ≠ 0 := by
    rw [ae_iff]
    simpa using pathMeasure_singleton_zero_of_continuous hc 0
  filter_upwards [hdiff, hne] with s hs hs0
  have hlt (n : ℕ) : s - ((n : ℝ≥0) + 1)⁻¹ < s := tsub_lt_self (pos_iff_ne_zero.2 hs0) (by positivity)
  have ht : Tendsto (fun n : ℕ ↦ s - ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 s) := by
    have h := (tendsto_const_nhds (x := s)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    simpa only [one_div, tsub_zero] using h
  have hct : Tendsto (fun n : ℕ ↦ c (s - ((n : ℝ≥0) + 1)⁻¹)) atTop (𝓝[≠] (c s)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto s).comp ht, .of_forall fun n ↦ (hm (hlt n)).ne⟩
  have hlim : Tendsto (fun n ↦ PrimitiveTests.back a s n / PrimitiveTests.back c s n) atTop (𝓝 (deriv b (c s))) := by
    refine (hs.hasDerivAt.tendsto_slope.comp hct).congr fun n ↦ ?_
    have hd : (s : ℝ) - ((s - ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) ≠ 0 := (sub_pos.2 (NNReal.coe_lt_coe.2 (hlt n))).ne'
    rw [Function.comp_apply, slope_comm, slope_def_field, hbc, hbc]
    exact (div_div_div_cancel_right₀ hd _ _).symm
  have hbd := abs_le.1 (show |deriv b (c s)| ≤ 1 by simpa using norm_deriv_le_of_lipschitz (x₀ := c s) hb)
  rwa [slopeDensity, hlim.limUnder_eq, min_eq_right hbd.2, max_eq_right hbd.1]

/-- The slope density of a continuous path with respect to a continuous clock is measurable. -/
private lemma measurable_slopeDensity {a c : ℝ≥0 → ℝ} (ha : Continuous a) (hc : Continuous c) : Measurable (slopeDensity a c) := by
  have hb {x : ℝ≥0 → ℝ} (hx : Continuous x) (n : ℕ) : Measurable fun s ↦ PrimitiveTests.back x s n := by
    have h1 : Measurable fun s : ℝ≥0 ↦ x s - x (s - ((n : ℝ≥0) + 1)⁻¹) :=
      (hx.sub (hx.comp (continuous_id.sub continuous_const))).measurable
    have h2 : Measurable fun s : ℝ≥0 ↦ (s : ℝ) - ((s - ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) := by fun_prop
    exact h1.div h2
  exact measurable_const.max (measurable_const.min (measurable_limUnder_real fun n ↦ (hb ha n).div (hb hc n)))

variable {c : ℝ≥0 → Fin d → Fin d → ℝ}

/-- A continuous matrix-valued path with value `0` at time `0` and positive semidefinite increments
is the integral of `σ σᵀ` with respect to its trace, for the matrix `σ = rootDensity c`. -/
private lemma eq_pathIntegral_rootDensity (hc : Continuous c) (h0 : c 0 = 0) (hp : ∀ s t, s ≤ t → (Matrix.of (c t) - Matrix.of (c s)).PosSemidef)
    (t : ℝ≥0) (i j : Fin d) :
    c t i j = pathIntegral (fun s ↦ ∑ k, rootDensity c s i k * rootDensity c s j k) (fun s ↦ ∑ k, c s k k) t := by
  have hce (i j : Fin d) : Continuous fun s ↦ c s i j := (continuous_apply j).comp ((continuous_apply i).comp hc)
  have hinc (s t : ℝ≥0) (hst : s ≤ t) : (Matrix.of fun i j ↦ c t i j - c s i j).PosSemidef := hp s t hst
  have hrc : Continuous fun s ↦ ∑ k, c s k k := continuous_finsetSum _ fun k _ ↦ hce k k
  have hrm : Monotone fun s ↦ ∑ k, c s k k := fun s t hst ↦ Finset.sum_le_sum fun k _ ↦ sub_nonneg.1 (hinc s t hst).diag_nonneg
  -- the clock
  have hTc : Continuous (traceClock c) := NNReal.continuous_coe.add hrc
  have hTm : StrictMono (traceClock c) := fun s t hst ↦ add_lt_add_of_lt_of_le (NNReal.coe_lt_coe.2 hst) (hrm hst.le)
  have hT0 : traceClock c 0 = 0 := by simp [traceClock, h0]
  have hTle (s : ℝ≥0) : (s : ℝ) ≤ traceClock c s := by
    have h := hrm (zero_le (a := s))
    simp only [h0, Pi.zero_apply, Finset.sum_const_zero] at h
    exact le_add_of_nonneg_right h
  have hTinc (i j : Fin d) (s t : ℝ≥0) (hst : s ≤ t) : |c t i j - c s i j| ≤ traceClock c t - traceClock c s := by
    refine (abs_apply_le_trace (hinc s t hst) i j).trans ?_
    have h := NNReal.coe_le_coe.2 hst
    rw [Finset.sum_sub_distrib]
    simp only [traceClock]
    linarith
  set μ := pathMeasure (traceClock c) with hμ
  have hBm (i j : Fin d) : Measurable fun s ↦ slopeMatrix c s i j := measurable_slopeDensity (hce i j) hTc
  -- the density matrix is positive semidefinite
  have hB : ∀ᵐ s ∂μ, (Matrix.of (slopeMatrix c s)).PosSemidef := by
    have h1 : ∀ᵐ s ∂μ, ∀ i j, Tendsto (fun n ↦ PrimitiveTests.back (fun t ↦ c t i j) s n / PrimitiveTests.back (traceClock c) s n) atTop
        (𝓝 (slopeMatrix c s i j)) :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ae_tendsto_slopeDensity hTc hTm hT0 hTle (hTinc i j)
    filter_upwards [h1] with s hs
    let r : ℕ → ℝ≥0 := fun n ↦ s - ((n : ℝ≥0) + 1)⁻¹
    have hrs (n : ℕ) : r n ≤ s := tsub_le_self
    have hquot (n : ℕ) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ i j,
        PrimitiveTests.back (fun t ↦ c t i j) s n / PrimitiveTests.back (traceClock c) s n = κ * (c s i j - c (r n) i j) := by
      have h2 : (0 : ℝ) ≤ (s : ℝ) - (r n : ℝ) := sub_nonneg.2 (NNReal.coe_le_coe.2 (hrs n))
      have h3 : 0 ≤ PrimitiveTests.back (traceClock c) s n := div_nonneg (sub_nonneg.2 (hTm.monotone (hrs n))) h2
      refine ⟨((s : ℝ) - (r n : ℝ))⁻¹ * (PrimitiveTests.back (traceClock c) s n)⁻¹, mul_nonneg (inv_nonneg.2 h2) (inv_nonneg.2 h3), fun i j ↦ ?_⟩
      change (c s i j - c (r n) i j) / ((s : ℝ) - (r n : ℝ)) / _ = _
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    refine posSemidef_of_iff.2 ⟨fun i j ↦ ?_, fun x ↦ ?_⟩
    · refine tendsto_nhds_unique (hs i j) ((hs j i).congr fun n ↦ ?_)
      obtain ⟨κ, -, hκ⟩ := hquot n
      rw [hκ, hκ, (posSemidef_of_iff.1 (hinc _ _ (hrs n))).1 i j]
    · refine ge_of_tendsto' (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ (hs i j).const_mul (x i * x j)) fun n ↦ ?_
      obtain ⟨κ, hκ0, hκ⟩ := hquot n
      have h2 := mul_nonneg hκ0 ((posSemidef_of_iff.1 (hinc _ _ (hrs n))).2 x)
      simp only [Finset.mul_sum] at h2
      refine h2.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [hκ]
      ring
  -- the entries are integrals of the density matrix
  have hint (i j : Fin d) (t : ℝ≥0) : c t i j = ∫ s in Set.Ioc 0 t, slopeMatrix c s i j ∂μ := by
    have h := eq_pathIntegral_slopeDensity hTc hTm hT0 hTle (by simp [h0]) (hTinc i j) t
    rwa [((Kallenberg.pathIntegral_spec (locallyBoundedVariationOn_of_monotone hTm.monotone) hTc.isRightContinuous).2.2.2 hTm.monotone).2] at h
  have hfin (t : ℝ≥0) : μ (Set.Ioc 0 t) < ∞ := pathMeasure_lt_top hTm.monotone hTc.isRightContinuous t
  have hBi (i j : Fin d) (t : ℝ≥0) : IntegrableOn (fun s ↦ slopeMatrix c s i j) (Set.Ioc 0 t) μ :=
    Measure.integrableOn_of_bounded (M := 1) (hfin t).ne (hBm i j).aestronglyMeasurable
      (.of_forall fun s ↦ (Real.norm_eq_abs _).trans_le (abs_slopeDensity_le _ _ s))
  let β : ℝ≥0 → ℝ := fun s ↦ ∑ k, slopeMatrix c s k k
  have hβm : Measurable β := Finset.measurable_sum _ fun k _ ↦ hBm k k
  have hβ0 : ∀ᵐ s ∂μ, 0 ≤ β s := hB.mono fun s hs ↦ Finset.sum_nonneg fun k _ ↦ hs.diag_nonneg
  have hβi (t : ℝ≥0) : IntegrableOn β (Set.Ioc 0 t) μ := integrable_finsetSum _ fun k _ ↦ hBi k k t
  -- the measure of the trace
  have hν : pathMeasure (fun s ↦ ∑ k, c s k k) = μ.withDensity fun s ↦ ENNReal.ofReal (β s) := by
    refine Internal.BrownianCalculus.measure_eq_of_Ioc_zero (pathMeasure_singleton_zero_of_continuous hrc 0)
      (withDensity_absolutelyContinuous _ _ (pathMeasure_singleton_zero_of_continuous hTc 0))
      (fun t ↦ (pathMeasure_lt_top hrm hrc.isRightContinuous t).ne) fun t ↦ ?_
    rw [(Kallenberg.pathMeasure_spec hrm hrc.isRightContinuous).1, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (hβi t) (ae_restrict_of_ae hβ0)]
    congr 1
    simp only [h0, Pi.zero_apply, Finset.sum_const_zero, sub_zero, β]
    rw [integral_finsetSum _ fun k _ ↦ hBi k k t]
    exact Finset.sum_congr rfl fun k _ ↦ hint k k t
  rw [((Kallenberg.pathIntegral_spec (locallyBoundedVariationOn_of_monotone hrm) hrc.isRightContinuous).2.2.2 hrm).2, hν,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hβm.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioc, hint i j t]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hB, hβ0] with s hs hs0
  have hD : (Matrix.of fun i j ↦ slopeMatrix c s i j / β s).PosSemidef := by
    have h := posSemidef_of_iff.1 hs
    refine posSemidef_of_iff.2 ⟨fun i j ↦ by rw [h.1 i j], fun x ↦ ?_⟩
    refine (div_nonneg (h.2 x) hs0).trans_eq ?_
    simp only [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hroot : ∑ k, rootDensity c s i k * rootDensity c s j k = slopeMatrix c s i j / β s := by
    have h := congrFun (congrFun (Internal.Exchangeability.posSemidefSqrt_mul_transpose hD) i) j
    rw [Matrix.mul_apply] at h
    exact h
  rw [hroot, ENNReal.toReal_ofReal hs0, smul_eq_mul]
  rcases eq_or_ne (β s) 0 with h | h
  · have h1 : Matrix.of (slopeMatrix c s) = 0 := hs.trace_eq_zero_iff.1 h
    have h2 : slopeMatrix c s i j = 0 := congrFun (congrFun h1 i) j
    rw [h2, h, zero_mul]
  · rw [mul_div_cancel₀ _ h]

end Paths

/-! ### Predictability -/

section Predictable

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma stronglyMeasurable_of_entries {α : Type*} {mα : MeasurableSpace α} {f : α → Fin d → Fin d → ℝ}
    (hf : ∀ i j, StronglyMeasurable fun x ↦ f x i j) : StronglyMeasurable f :=
  (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ (hf i j).measurable).stronglyMeasurable

private lemma measurable_clipped_limUnder{α : Type*} {mα : MeasurableSpace α} {f g : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n))
    (hg : ∀ n, Measurable (g n)) : Measurable fun x ↦ max (-1) (min 1 (limUnder atTop fun n ↦ f n x / g n x)) :=
  measurable_const.max (measurable_const.min (measurable_limUnder_real fun n ↦ (hf n).div (hg n)))

private lemma measurable_root_div_trace {α : Type*} {mα : MeasurableSpace α} {B : α → Fin d → Fin d → ℝ} (hB : ∀ i j, Measurable fun x ↦ B x i j)
    (i j : Fin d) : Measurable fun x ↦ Internal.Exchangeability.posSemidefSqrt d (Matrix.of fun i j ↦ B x i j / ∑ k, B x k k) i j := by
  have h : Measurable fun x ↦ (Matrix.of fun i j ↦ B x i j / ∑ k, B x k k : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.measurable_iff.2 fun i j ↦ (hB i j).div (Finset.measurable_sum _ fun k _ ↦ hB k k)
  exact ((Internal.Exchangeability.measurable_posSemidefSqrt d).comp h).eval_matrix

/-- The backward difference quotients of a continuous adapted process are predictable. -/
private lemma measurable_predictable_back {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) (hc : ∀ ω, Continuous fun t ↦ X t ω) (n : ℕ) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ PrimitiveTests.back (fun t ↦ X t p.2) p.1 n := by
  have h1 : IsStronglyPredictable 𝓕 fun s ω ↦ X s ω - X (s - ((n : ℝ≥0) + 1)⁻¹) ω :=
    Kallenberg.isStronglyPredictable_of_isLeftContinuous (fun s ↦ (hX s).sub ((hX _).mono (𝓕.mono tsub_le_self)))
      fun ω t ↦ ((hc ω).sub ((hc ω).comp (continuous_id.sub continuous_const))).continuousWithinAt
  have h2 : IsStronglyPredictable 𝓕 fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ) - ((s - ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) :=
    Kallenberg.isStronglyPredictable_of_isLeftContinuous (fun s ↦ stronglyMeasurable_const)
      fun ω t ↦ (show Continuous fun s : ℝ≥0 ↦ (s : ℝ) - ((s - ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) by fun_prop).continuousWithinAt
  exact (StronglyMeasurable.measurable h1).div (StronglyMeasurable.measurable h2)

/-- The square root of the density of a continuous adapted matrix-valued process with respect to its
trace is predictable. -/
private lemma isStronglyPredictable_rootDensity {Y : ℝ≥0 → Ω → Fin d → Fin d → ℝ} (hY : ∀ i j, StronglyAdapted 𝓕 fun t ω ↦ Y t ω i j)
    (hc : ∀ ω, Continuous fun t ↦ Y t ω) (i j : Fin d) : IsStronglyPredictable 𝓕 fun t ω ↦ rootDensity (fun s ↦ Y s ω) t i j := by
  have hce (i j : Fin d) (ω : Ω) : Continuous fun s ↦ Y s ω i j := (continuous_apply j).comp ((continuous_apply i).comp (hc ω))
  have hT : StronglyAdapted 𝓕 fun t ω ↦ traceClock (fun s ↦ Y s ω) t := fun t ↦
    stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ hY k k t)
  have hTc (ω : Ω) : Continuous fun t ↦ traceClock (fun s ↦ Y s ω) t :=
    NNReal.continuous_coe.add (continuous_finsetSum _ fun k _ ↦ hce k k ω)
  have hB (i j : Fin d) : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ slopeMatrix (fun s ↦ Y s p.2) p.1 i j :=
    measurable_clipped_limUnder (mα := 𝓕.predictable) (fun n ↦ measurable_predictable_back (hY i j) (hce i j) n)
      fun n ↦ measurable_predictable_back hT hTc n
  exact (measurable_root_div_trace (mα := 𝓕.predictable) (B := fun p : ℝ≥0 × Ω ↦ slopeMatrix (fun s ↦ Y s p.2) p.1) hB i j).stronglyMeasurable

end Predictable

/-! ### The predictable factor -/

section Factor

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

variable {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
  {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- The covariation characteristic `C` of a semi-martingale in `ℝᵈ` has almost surely positive
semidefinite increments, for all times together, and there is a predictable matrix-valued process
`σ` with `C^{ij} = ∑_k ∫ σ^{ik} σ^{jk} d(tr C)`, almost surely for all times together. -/
theorem factor (hf : 𝓕.IsCompleteFor P) (hx : IsLocalCharacteristics 𝓕 P X ν C A) :
    (∀ᵐ ω ∂P, ∀ s t, s ≤ t → (Matrix.of (C t ω) - Matrix.of (C s ω)).PosSemidef) ∧
      ∃ σ : ℝ≥0 → Ω → Fin d → Fin d → ℝ, (∀ i j, IsStronglyPredictable 𝓕 fun t ω ↦ σ t ω i j) ∧
        ∀ᵐ ω ∂P, ∀ t i j, C t ω i j = finiteVariationIntegral (fun s a ↦ ∑ k, σ s a i k * σ s a j k) (fun s a ↦ ∑ k, C s a k k) t ω := by
  obtain ⟨M, hM, hC⟩ := hx.exists_isContinuousMartingalePart
  have hM' (i : Fin d) := (hM i).isContinuousLocalMartingale
  have hpos := ae_posSemidef_sub hf hM' hC
  refine ⟨hpos, ?_⟩
  have hCa (i j : Fin d) : StronglyAdapted 𝓕 fun t ω ↦ C t ω i j :=
    Kallenberg.stronglyAdapted_of_isCovariation (hM' i).stronglyAdapted (hM' j).stronglyAdapted (hC i j)
  have hCa' : StronglyAdapted 𝓕 C := fun t ↦
    stronglyMeasurable_of_entries fun i j ↦ hCa i j t
  have hCc : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (hC i j).continuous] with ω h
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ h i j
  have hC0 : ∀ᵐ ω ∂P, C 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (hC i j).zero] with ω h
    exact funext fun i ↦ funext fun j ↦ h i j
  obtain ⟨Y, hYa, hYp, hCY⟩ := exists_continuous_indistinguishable_of_ae hf hCa' hCc
    (p := fun c ↦ c 0 = 0 ∧ ∀ s t, s ≤ t → (Matrix.of (c t) - Matrix.of (c s)).PosSemidef)
    ⟨rfl, fun s t _ ↦ by simpa using Matrix.PosSemidef.zero⟩ (hC0.and hpos)
  refine ⟨fun t ω ↦ rootDensity (fun s ↦ Y s ω) t, isStronglyPredictable_rootDensity
    (fun i j t ↦ ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hYa t).measurable)).stronglyMeasurable) fun ω ↦ (hYp ω).1, ?_⟩
  filter_upwards [hCY] with ω hω t i j
  have h := eq_pathIntegral_rootDensity (hYp ω).1 (hYp ω).2.1 (hYp ω).2.2 t i j
  simp only [finiteVariationIntegral, hω]
  exact h

end Factor

end Kallenberg.Internal.Semimartingales.MatrixRoot
