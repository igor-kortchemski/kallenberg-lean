/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.KernelIntegrals
public import Kallenberg.MalliavinCalculus.MalliavinOperators
public import Kallenberg.MalliavinCalculus.GaussianConditioning
public import Kallenberg.Internal.MalliavinCalculus.AmbientProjection
public import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
public import Kallenberg.Internal.MalliavinCalculus.CreationPairing
import all Kallenberg.Internal.MalliavinCalculus.CreationPairing -- private `integral_tensorRight_pure`, `wick_reinsert`
public import Kallenberg.Internal.MalliavinCalculus.SupportTest
public import Kallenberg.Internal.MalliavinCalculus.TensorGradient
import all Kallenberg.Internal.MalliavinCalculus.TensorGradient -- private lemmas on classes
public import Kallenberg.Internal.MalliavinCalculus.WickGradient
public import Kallenberg.Internal.WienerChaos.PureSpan
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Auxiliary results: Characterize both graphs on homogeneous tests

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IntegralGradients`. The
graphs of the derivative and of the divergence are characterized by their pairings with multiple
integrals. The derivative of a variable is the sum of the derivatives of its chaos projections. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

namespace ChaosTests

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

/-- Multiplication of a scalar class by a fixed vector. -/
private noncomputable def smulVec (P : Measure Ω) (h : H) : Lp ℝ 2 P →L[ℝ] Lp H 2 P :=
  (ContinuousLinearMap.toSpanSingleton ℝ h).compLpL 2 P

private theorem coeFn_smulVec (h : H) (z : Lp ℝ 2 P) : smulVec P h z =ᵐ[P] fun ω ↦ z ω • h := by
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ h).coeFn_compLpL z] with ω hω
  rw [smulVec, hω, ContinuousLinearMap.toSpanSingleton_apply]

private theorem inner_smulVec (h : H) (U : Lp H 2 P) (z : Lp ℝ 2 P) :
    inner ℝ U (smulVec P h z) = inner ℝ ((innerSL ℝ h).compLpL 2 P U) z := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_smulVec h z, (innerSL ℝ h).coeFn_compLpL U] with ω h1 h2
  rw [h1, h2, innerSL_apply_apply, real_inner_smul_right, Real.inner_apply, real_inner_comm h, mul_comm]

/-- The tests of a pair of classes against homogeneous Wick products. -/
private def HasWickPairings (hζ : IsIsonormal ζ P) (x : Lp ℝ 2 P) (U : Lp H 2 P) : Prop :=
  ∀ (n : ℕ) (a : Fin n → H) (h : H), inner ℝ U (smulVec P h (hζ.multipleWienerItoIntegral n (pureTensor a))) =
    inner ℝ x (hζ.multipleWienerItoIntegral (n + 1) (tensorRight n h (pureTensor a)))

private theorem tests_iff (hζ : IsIsonormal ζ P) {x : Ω → ℝ} {U : Ω → H} (hx : MemLp x 2 P) (hU : MemLp U 2 P) :
    HasWickPairings hζ (hx.toLp x) (hU.toLp U) ↔ ∀ (n : ℕ) (a : Fin n → H) (h : H),
      (∫ ω, inner ℝ (U ω) h * wickProduct ζ a ω ∂P) =
        ∫ ω, x ω * hζ.multipleWienerItoIntegral (n + 1) (tensorRight n h (pureTensor a)) ω ∂P := by
  refine forall_congr' fun n ↦ forall_congr' fun a ↦ forall_congr' fun h ↦ ?_
  rw [← TensorGradient.integral_inner_eq, ← CreationPairing.integral_mul_eq_inner]
  refine Eq.congr_left (integral_congr_ae ?_)
  filter_upwards [coeFn_smulVec h (hζ.multipleWienerItoIntegral n (pureTensor a)),
    hζ.multipleWienerItoIntegral_pureTensor_wickProduct n a] with ω h1 h2
  rw [h1, h2, real_inner_smul_right, mul_comm]

/-- The tests hold on the derivative graph. -/
private theorem tests_of_derivative [CompleteSpace H] (hζ : IsIsonormal ζ P) {x : Lp ℝ 2 P} {U : Lp H 2 P}
    (h : HasMalliavinDerivative ζ P 2 x U) : HasWickPairings hζ x U := by
  intro n a k
  have hd := ((CreationPairing.create hζ (pureTensor a) k).congr
    (coeFn_smulVec k (hζ.multipleWienerItoIntegral n (pureTensor a))).symm (ae_eq_refl _)).2.2 _ _ h
  rwa [TensorGradient.integral_inner_eq h.2.1.1, CreationPairing.integral_mul_eq_inner h.1.1, Lp.toLp_coeFn,
    Lp.toLp_coeFn] at hd

/-- The tests extend from pure tensors to all tensors. -/
private theorem HasWickPairings.all {hζ : IsIsonormal ζ P} {x : Lp ℝ 2 P} {U : Lp H 2 P} (hT : HasWickPairings hζ x U) {n : ℕ}
    (f : HilbertTensorPower H n) (h : H) : inner ℝ U (smulVec P h (hζ.multipleWienerItoIntegral n f)) =
      inner ℝ x (hζ.multipleWienerItoIntegral (n + 1) (tensorRight n h f)) := by
  refine Kallenberg.Internal.WienerChaos.PureSpan.induction (C := fun f ↦
    inner ℝ U (smulVec P h (hζ.multipleWienerItoIntegral n f)) =
      inner ℝ x (hζ.multipleWienerItoIntegral (n + 1) (tensorRight n h f))) ?_ (fun a ↦ hT n a h) ?_ ?_ ?_ f
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [map_zero, inner_zero_right]
  · intro y z hy hz
    simp only [map_add, inner_add_right, hy, hz]
  · intro c y hy
    simp only [map_smul, real_inner_smul_right, hy]

/-- Two classes that are derivatives of the same class are equal. -/
private theorem derivative_unique [CompleteSpace H] (hζ : IsIsonormal ζ P) {x : Lp ℝ 2 P} {U V : Lp H 2 P}
    (hU : HasMalliavinDerivative ζ P 2 x U) (hV : HasMalliavinDerivative ζ P 2 x V) : U = V := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, hZ, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  exact Lp.ext (SupportTest.unique hZ hZm ((CoordinateVersions.derivative e).1 hU)
    ((CoordinateVersions.derivative e).1 hV) (ae_eq_refl _))

/-- The squared norm of the derivative of an integral of positive order. -/
private theorem norm_sq_derivative [CompleteSpace H] (hζ : IsIsonormal ζ P) {n : ℕ} {f : HilbertTensorPower H (n + 1)}
    {W : Lp H 2 P} (hW : HasMalliavinDerivative ζ P 2 (hζ.multipleWienerItoIntegral (n + 1) f) W) :
    ‖W‖ ^ 2 = ((n : ℝ) + 1) * ‖hζ.multipleWienerItoIntegral (n + 1) f‖ ^ 2 := by
  obtain ⟨V, hV⟩ := TensorGradient.good_exists hζ f
  rw [derivative_unique hζ hW hV.1, TensorGradient.good_norm hζ hV]

/-- A pair that satisfies the tests, paired with the derivative of the integral of a pure tensor. -/
private theorem HasWickPairings.gradient_pure [CompleteSpace H] {hζ : IsIsonormal ζ P} {x : Lp ℝ 2 P} {U : Lp H 2 P}
    (hT : HasWickPairings hζ x U) {n : ℕ} (a : Fin (n + 1) → H) {W : Lp H 2 P}
    (hW : HasMalliavinDerivative ζ P 2 (hζ.multipleWienerItoIntegral (n + 1) (pureTensor a)) W) :
    inner ℝ U W = ((n : ℝ) + 1) * inner ℝ x (hζ.multipleWienerItoIntegral (n + 1) (pureTensor a)) := by
  let R (i : Fin (n + 1)) : Lp H 2 P :=
    smulVec P (a i) (hζ.multipleWienerItoIntegral n (pureTensor (a ∘ i.succAbove)))
  have hR : (fun ω ↦ ∑ i, wickProduct ζ (a ∘ i.succAbove) ω • a i) =ᵐ[P] (∑ i, R i : Lp H 2 P) := by
    have hi : ∀ᵐ ω ∂P, ∀ i, R i ω = wickProduct ζ (a ∘ i.succAbove) ω • a i := by
      refine ae_all_iff.2 fun i ↦ ?_
      filter_upwards [coeFn_smulVec (a i) (hζ.multipleWienerItoIntegral n (pureTensor (a ∘ i.succAbove))),
        hζ.multipleWienerItoIntegral_pureTensor_wickProduct n (a ∘ i.succAbove)] with ω h1 h2
      rw [h1, h2]
    filter_upwards [hi, Lp.coeFn_fun_finsetSum (μ := P) (p := 2) Finset.univ R] with ω h1 h2
    rw [h2]
    exact Finset.sum_congr rfl fun i _ ↦ (h1 i).symm
  have hWR : W = ∑ i, R i := derivative_unique hζ hW
    ((WickGradient.gradient hζ a).congr (hζ.multipleWienerItoIntegral_pureTensor_wickProduct (n + 1) a).symm hR)
  have hI (i : Fin (n + 1)) :
      hζ.multipleWienerItoIntegral (n + 1) (tensorRight n (a i) (pureTensor (a ∘ i.succAbove))) =
        hζ.multipleWienerItoIntegral (n + 1) (pureTensor a) := by
    rw [CreationPairing.integral_tensorRight_pure]
    exact Lp.ext ((hζ.multipleWienerItoIntegral_pureTensor_wickProduct (n + 1) _).trans
      ((CreationPairing.wick_reinsert hζ a i).trans
        (hζ.multipleWienerItoIntegral_pureTensor_wickProduct (n + 1) a).symm))
  have hterm (i : Fin (n + 1)) : inner ℝ U (R i) =
      inner ℝ x (hζ.multipleWienerItoIntegral (n + 1) (pureTensor a)) := by
    rw [← hI i]
    exact hT n _ (a i)
  rw [hWR, inner_sum, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- A pair that satisfies the tests, paired with the derivative of any multiple integral. -/
private theorem HasWickPairings.gradient [CompleteSpace H] {hζ : IsIsonormal ζ P} {x : Lp ℝ 2 P} {U : Lp H 2 P}
    (hT : HasWickPairings hζ x U) {n : ℕ} (f : HilbertTensorPower H n) {W : Lp H 2 P}
    (hW : HasMalliavinDerivative ζ P 2 (hζ.multipleWienerItoIntegral n f) W) :
    inner ℝ U W = (n : ℝ) * inner ℝ x (hζ.multipleWienerItoIntegral n f) := by
  cases n with
  | zero =>
    have h0 : W = 0 := derivative_unique hζ hW
      ((TensorGradient.zero hζ f).1.congr (ae_eq_refl _) (Lp.coeFn_zero H 2 P).symm)
    rw [h0, inner_zero_right, Nat.cast_zero, zero_mul]
  | succ n =>
    let I := hζ.multipleWienerItoIntegral (n + 1)
    let C (f : HilbertTensorPower H (n + 1)) : Prop :=
      ∃ V : Lp H 2 P, HasMalliavinDerivative ζ P 2 (I f) V ∧ inner ℝ U V = ((n : ℝ) + 1) * inner ℝ x (I f)
    have hC : C f := by
      refine Kallenberg.Internal.WienerChaos.PureSpan.induction (C := C) ?_ ?_ ?_ ?_ ?_ f
      · rw [← isSeqClosed_iff_isClosed]
        intro y g hy hyg
        choose V hV hUV using hy
        obtain ⟨W, hW⟩ := TensorGradient.good_exists hζ g
        have hIg : Tendsto (fun k ↦ I (y k)) atTop (𝓝 (I g)) := (I.continuous.tendsto g).comp hyg
        have hdist (k : ℕ) : dist (V k) W = √((n : ℝ) + 1) * dist (I (y k)) (I g) := by
          have hd := TensorGradient.derivative_linear hζ 1 (-1) (hV k) hW.1
          have he : (1 : ℝ) • I (y k) + (-1 : ℝ) • I g = I (y k - g) := by
            rw [map_sub, one_smul, neg_one_smul, sub_eq_add_neg]
          have h := norm_sq_derivative hζ (f := y k - g) (he ▸ hd)
          rw [one_smul, neg_one_smul, ← sub_eq_add_neg, map_sub] at h
          rw [dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (V k - W)), h,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
        have hVW : Tendsto V atTop (𝓝 W) := by
          rw [tendsto_iff_dist_tendsto_zero]
          simp only [hdist]
          simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.1 hIg).const_mul (√((n : ℝ) + 1))
        refine ⟨W, hW.1, tendsto_nhds_unique (tendsto_const_nhds.inner hVW) ?_⟩
        exact ((tendsto_const_nhds.inner hIg).const_mul ((n : ℝ) + 1)).congr fun k ↦ (hUV k).symm
      · intro a
        obtain ⟨V, hV⟩ := TensorGradient.good_exists hζ (pureTensor a)
        exact ⟨V, hV.1, hT.gradient_pure a hV.1⟩
      · obtain ⟨V, hV⟩ := TensorGradient.good_exists hζ (0 : HilbertTensorPower H (n + 1))
        have h := TensorGradient.good_norm hζ hV
        rw [map_zero, norm_zero, zero_pow two_ne_zero, mul_zero, sq_eq_zero_iff, norm_eq_zero] at h
        exact ⟨V, hV.1, by rw [h, map_zero, inner_zero_right, inner_zero_right, mul_zero]⟩
      · rintro y z ⟨V, hV, h1⟩ ⟨V', hV', h2⟩
        refine ⟨(1 : ℝ) • V + (1 : ℝ) • V', ?_, ?_⟩
        · have hd := TensorGradient.derivative_linear hζ 1 1 hV hV'
          have he : (1 : ℝ) • I y + (1 : ℝ) • I z = I (y + z) := by rw [map_add, one_smul, one_smul]
          exact he ▸ hd
        · rw [one_smul, one_smul, map_add, inner_add_right, inner_add_right, h1, h2, mul_add]
      · rintro c y ⟨V, hV, h1⟩
        refine ⟨c • V + (0 : ℝ) • V, ?_, ?_⟩
        · have hd := TensorGradient.derivative_linear hζ c 0 hV hV
          have he : c • I y + (0 : ℝ) • I y = I (c • y) := by rw [map_smul, zero_smul, add_zero]
          exact he ▸ hd
        · rw [zero_smul, add_zero, map_smul, real_inner_smul_right, real_inner_smul_right, h1]
          ring
    obtain ⟨V, hV, h⟩ := hC
    rw [derivative_unique hζ hW hV, h, Nat.cast_add, Nat.cast_one]

/-- A chaos projection is a multiple integral of the same order. -/
private theorem exists_kernel (hζ : IsIsonormal ζ P) (n : ℕ) (x : Lp ℝ 2 P) :
    ∃ f : HilbertTensorPower H n, chaosProjection hζ n x = hζ.multipleWienerItoIntegral n f :=
  (AmbientProjection.range_iff hζ n _).1 (Submodule.starProjection_apply_mem _ x)

private theorem inner_chaosProjection (hζ : IsIsonormal ζ P) (n : ℕ) (x : Lp ℝ 2 P) :
    inner ℝ x (chaosProjection hζ n x) = ‖chaosProjection hζ n x‖ ^ 2 := by
  rw [← real_inner_comm]
  simpa only [chaosProjection, Submodule.starProjection_apply, Submodule.norm_coe, RCLike.re_to_real] using
    Submodule.re_inner_starProjection_eq_normSq (K := (homogeneousChaos hζ n).toSubmodule) x

/-- Every chaos projection has a derivative. -/
private theorem exists_derivative [CompleteSpace H] (hζ : IsIsonormal ζ P) (n : ℕ) (x : Lp ℝ 2 P) :
    ∃ V : Lp H 2 P, HasMalliavinDerivative ζ P 2 (chaosProjection hζ n x) V := by
  obtain ⟨f, hf⟩ := exists_kernel hζ n x
  rw [hf]
  cases n with
  | zero => exact ⟨0, (TensorGradient.zero hζ f).1.congr (ae_eq_refl _) (Lp.coeFn_zero H 2 P).symm⟩
  | succ n =>
    obtain ⟨V, hV⟩ := TensorGradient.good_exists hζ f
    exact ⟨V, hV.1⟩

/-- A class of `L²(ζ; H)` whose pairings with the integrals times fixed vectors are zero is zero. -/
private theorem eq_zero_of_tests [CompleteSpace H] (hζ : IsIsonormal ζ P) {R : Lp H 2 P}
    (hR : AEStronglyMeasurable[processMeasurableSpace ζ] R P)
    (h0 : ∀ (n : ℕ) (f : HilbertTensorPower H n) (h : H),
      inner ℝ R (smulVec P h (hζ.multipleWienerItoIntegral n f)) = 0) : R = 0 := by
  have hz (h : H) : (innerSL ℝ h).compLpL 2 P R = 0 := by
    let g := (innerSL ℝ h).compLpL 2 P R
    have hg : g ∈ lpMeas ℝ ℝ (processMeasurableSpace ζ) 2 P := by
      rw [mem_lpMeas_iff_aestronglyMeasurable]
      exact ((innerSL ℝ h).continuous.comp_aestronglyMeasurable hR).congr ((innerSL ℝ h).coeFn_compLpL R).symm
    have hs := (innerSL ℝ g).hasSum (AmbientProjection.series hζ ⟨g, hg⟩)
    have hs0 : (fun n ↦ innerSL ℝ g (chaosProjection hζ n g)) = fun _ ↦ 0 := by
      funext n
      obtain ⟨f, hf⟩ := exists_kernel hζ n g
      rw [hf, innerSL_apply_apply, ← inner_smulVec, h0]
    have hgg : innerSL ℝ g g = 0 := hs.unique (hs0 ▸ hasSum_zero)
    exact inner_self_eq_zero.1 hgg
  obtain ⟨t, ht, hRt⟩ := (Lp.aestronglyMeasurable R).isSeparable_ae_range
  refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero H 2 P).symm)
  refine ae_eq_zero_of_forall_dual_of_isSeparable ℝ ht (fun c ↦ ?_) hRt
  have h1 := (innerSL ℝ ((toDual ℝ H).symm c)).coeFn_compLpL (p := 2) (μ := P) R
  rw [hz] at h1
  filter_upwards [h1, Lp.coeFn_zero ℝ 2 P] with ω h2 h3
  rw [h3, innerSL_apply_apply, toDual_symm_apply] at h2
  exact h2.symm

/-- The tests imply the derivative relation, and the derivative is the sum of the derivatives of the
chaos projections. -/
private theorem HasWickPairings.hasSum [CompleteSpace H] {hζ : IsIsonormal ζ P} {x : Lp ℝ 2 P} {U : Lp H 2 P}
    (hT : HasWickPairings hζ x U) (hx : AEStronglyMeasurable[processMeasurableSpace ζ] x P)
    (hU : AEStronglyMeasurable[processMeasurableSpace ζ] U P) {V : ℕ → Lp H 2 P}
    (hV : ∀ n, HasMalliavinDerivative ζ P 2 (chaosProjection hζ n x) (V n)) :
    HasSum V U ∧ HasMalliavinDerivative ζ P 2 x U := by
  have hpair {y : Lp ℝ 2 P} {W : Lp H 2 P} (hW : HasWickPairings hζ y W) (n : ℕ) :
      inner ℝ W (V n) = (n : ℝ) * inner ℝ y (chaosProjection hζ n x) := by
    obtain ⟨f, hf⟩ := exists_kernel hζ n x
    have h := hV n
    rw [hf] at h ⊢
    exact hW.gradient f h
  have horth (j k : ℕ) (hjk : j ≠ k) : inner ℝ (V j) (V k) = 0 := by
    obtain ⟨f, hf⟩ := exists_kernel hζ j x
    obtain ⟨g, hg⟩ := exists_kernel hζ k x
    rw [hpair (tests_of_derivative hζ (hV j)) k, hf, hg, multipleWienerItoIntegral_orthogonal hζ f g hjk, mul_zero]
  have hself (n : ℕ) : inner ℝ U (V n) = ‖V n‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hpair hT, hpair (tests_of_derivative hζ (hV n)), inner_chaosProjection,
      real_inner_self_eq_norm_sq]
  have hbessel (s : Finset ℕ) : ∑ n ∈ s, ‖V n‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    have h1 : inner ℝ U (∑ n ∈ s, V n) = ∑ n ∈ s, ‖V n‖ ^ 2 := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun n _ ↦ hself n
    have h2 : ‖∑ n ∈ s, V n‖ ^ 2 = ∑ n ∈ s, ‖V n‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [inner_sum, Finset.sum_eq_single_of_mem j hj fun k _ hk ↦ horth j k hk.symm, real_inner_self_eq_norm_sq]
    have h3 := norm_sub_sq_real U (∑ n ∈ s, V n)
    rw [h1, h2] at h3
    nlinarith [sq_nonneg ‖U - ∑ n ∈ s, V n‖]
  have hfam : OrthogonalFamily ℝ (fun n ↦ Submodule.span ℝ {V n}) fun n ↦ (Submodule.span ℝ {V n}).subtypeₗᵢ := by
    rw [orthogonalFamily_iff_pairwise]
    intro j k hjk
    refine Submodule.isOrtho_span.2 ?_
    rintro _ rfl _ rfl
    exact horth j k hjk
  have hsum : Summable V :=
    (hfam.summable_iff_norm_sq_summable fun n ↦ ⟨V n, Submodule.mem_span_singleton_self _⟩).2
      (summable_of_sum_le (fun n ↦ sq_nonneg _) hbessel)
  obtain ⟨W, hW⟩ := hsum
  have hxs := AmbientProjection.series hζ ⟨x, mem_lpMeas_iff_aestronglyMeasurable.2 hx⟩
  have hpartial (N : ℕ) : HasMalliavinDerivative ζ P 2
      (∑ n ∈ Finset.range N, chaosProjection hζ n x : Lp ℝ 2 P) (∑ n ∈ Finset.range N, V n : Lp H 2 P) := by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      simpa only [zero_smul, add_zero] using TensorGradient.derivative_linear hζ 0 0 (hV 0) (hV 0)
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simpa only [one_smul] using TensorGradient.derivative_linear hζ 1 1 ih (hV N)
  have hxW : HasMalliavinDerivative ζ P 2 x W :=
    TensorGradient.derivative_closed hζ hpartial hxs.tendsto_sum_nat hW.tendsto_sum_nat
  have hUW : U - W = 0 := by
    refine eq_zero_of_tests hζ ((hU.sub hxW.2.1.2).congr (Lp.coeFn_sub U W).symm) fun n f h ↦ ?_
    rw [inner_sub_left, hT.all f h, (tests_of_derivative hζ hxW).all f h, sub_self]
  rw [sub_eq_zero.1 hUW]
  exact ⟨hW, hxW⟩

/-- A pair of `L²(ζ)` and `L²(ζ; H)` is in the graph of the derivative if and only if it satisfies
the duality with every Wick product times a fixed vector, whose divergence is a multiple integral of
the next order. -/
theorem derivative [CompleteSpace H] (hζ : IsIsonormal ζ P) {x : Ω → ℝ} {U : Ω → H}
    (hx : MemGaussianLp ζ x 2 P) (hu : MemGaussianLp ζ U 2 P) :
    HasMalliavinDerivative ζ P 2 x U ↔ ∀ (n : ℕ) (a : Fin n → H) (h : H),
      (∫ ω, inner ℝ (U ω) h * wickProduct ζ a ω ∂P) =
        ∫ ω, x ω * hζ.multipleWienerItoIntegral (n + 1) (tensorRight n h (pureTensor a)) ω ∂P := by
  rw [← tests_iff hζ hx.1 hu.1]
  have ex := hx.1.coeFn_toLp
  have eU := hu.1.coeFn_toLp
  refine ⟨fun h ↦ tests_of_derivative hζ (h.congr ex.symm eU.symm), fun h ↦ ?_⟩
  choose V hV using fun n ↦ exists_derivative hζ n (hx.1.toLp x)
  exact (h.hasSum (hx.2.congr ex.symm) (hu.2.congr eU.symm) hV).2.congr ex eU

/-- The derivative of a variable is the sum, in `L²(P; H)`, of the derivatives of its chaos
projections. -/
theorem sum [CompleteSpace H] (hζ : IsIsonormal ζ P) (x : Lp ℝ 2 P) (U : Lp H 2 P) (V : ℕ → Lp H 2 P)
    (hx : HasMalliavinDerivative ζ P 2 x U)
    (hv : ∀ n, HasMalliavinDerivative ζ P 2 (chaosProjection hζ n x) (V n)) : HasSum V U :=
  ((tests_of_derivative hζ hx).hasSum hx.1.2 hx.2.1.2 hv).1

/-- A pair of `L²(ζ; H)` and `L²(ζ)` is in the graph of the divergence if and only if it satisfies
the duality with the derivative of every multiple integral. -/
theorem divergence [CompleteSpace H] (hζ : IsIsonormal ζ P) {Y : Ω → H} {y : Ω → ℝ}
    (hY : MemGaussianLp ζ Y 2 P) (hy : MemGaussianLp ζ y 2 P) :
    HasDivergence ζ P Y y ↔ ∀ (n : ℕ) (f : HilbertTensorPower H n) (V : Ω → H),
      HasMalliavinDerivative ζ P 2 (hζ.multipleWienerItoIntegral n f) V →
        (∫ ω, inner ℝ (V ω) (Y ω) ∂P) = ∫ ω, hζ.multipleWienerItoIntegral n f ω * y ω ∂P := by
  refine ⟨fun h n f V hV ↦ h.2.2 _ _ hV, fun h ↦ ⟨hY, hy, fun ξ W hW ↦ ?_⟩⟩
  have eY := hY.1.coeFn_toLp
  have ey := hy.1.coeFn_toLp
  have hl {W : Ω → H} (hW : MemLp W 2 P) : ∫ ω, inner ℝ (W ω) (Y ω) ∂P = inner ℝ (hW.toLp W) (hY.1.toLp Y) := by
    rw [← TensorGradient.integral_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [eY] with ω hω
    rw [hω]
  have hr {z : Ω → ℝ} (hz : MemLp z 2 P) : ∫ ω, z ω * y ω ∂P = inner ℝ (hz.toLp z) (hy.1.toLp y) := by
    rw [← CreationPairing.integral_mul_eq_inner]
    refine integral_congr_ae ?_
    filter_upwards [ey] with ω hω
    rw [hω]
  rw [hl hW.2.1.1, hr hW.1.1]
  have hW' := hW.congr hW.1.1.coeFn_toLp.symm hW.2.1.1.coeFn_toLp.symm
  set X := hW.1.1.toLp ξ
  choose V hV using fun n ↦ exists_derivative hζ n X
  have hterm (n : ℕ) : inner ℝ (V n) (hY.1.toLp Y) = inner ℝ (chaosProjection hζ n X) (hy.1.toLp y) := by
    obtain ⟨f, hf⟩ := exists_kernel hζ n X
    have hVn := hV n
    rw [hf] at hVn ⊢
    have hd := h n f (V n) hVn
    rwa [hl hVn.2.1.1, hr hVn.1.1, Lp.toLp_coeFn, Lp.toLp_coeFn] at hd
  have h1 := (sum hζ X _ V hW' hV).mapL (innerSL ℝ (hY.1.toLp Y))
  have h2 := (AmbientProjection.series hζ ⟨X, mem_lpMeas_iff_aestronglyMeasurable.2 hW'.1.2⟩).mapL
    (innerSL ℝ (hy.1.toLp y))
  simp only [innerSL_apply_apply] at h1 h2
  rw [real_inner_comm, real_inner_comm (hy.1.toLp y)]
  refine h1.unique ?_
  convert h2 using 2 with n
  rw [real_inner_comm, hterm, real_inner_comm]

end ChaosTests

end Kallenberg.Internal.MalliavinCalculus
