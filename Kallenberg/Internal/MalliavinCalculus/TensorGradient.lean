/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.KernelIntegrals
public import Kallenberg.MalliavinCalculus.MalliavinOperators
public import Kallenberg.MalliavinCalculus.GaussianConditioning
public import Kallenberg.Internal.MalliavinCalculus.AdjointTests
public import Kallenberg.Internal.MalliavinCalculus.ClosedChain
public import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
public import Kallenberg.Internal.MalliavinCalculus.CreationPairing
import all Kallenberg.Internal.MalliavinCalculus.CreationPairing -- private `integral_mul_eq_inner`
public import Kallenberg.Internal.MalliavinCalculus.CylinderCutoff
public import Kallenberg.Internal.MalliavinCalculus.SmoothCore
public import Kallenberg.Internal.MalliavinCalculus.WickGradient
public import Kallenberg.Internal.WienerChaos.IntegralRecursion
public import Kallenberg.Internal.WienerChaos.PureSpan
public import Kallenberg.WienerChaos.ChaosExpansion

/-! # Auxiliary results: Extend the derivative from pure tensors

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IntegralGradients`. The
derivative of a multiple integral is known on pure tensors. It extends to linear combinations, and
then to all tensors, since the duality with the divergence gives its norm. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

namespace TensorGradient

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

/-- The pairing of a square-integrable function with a class is an inner product of classes. -/
private theorem integral_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : Ω → E}
    (hU : MemLp U 2 P) (V : Lp E 2 P) : ∫ ω, inner ℝ (U ω) (V ω) ∂P = inner ℝ (hU.toLp U) V := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hU.coeFn_toLp] with ω hω
  rw [hω]

/-- The derivative graph is stable under linear combinations of classes. -/
private theorem derivative_linear [CompleteSpace H] (hζ : IsIsonormal ζ P) (a b : ℝ) {X Y : Lp ℝ 2 P} {V W : Lp H 2 P}
    (hX : HasMalliavinDerivative ζ P 2 X V) (hY : HasMalliavinDerivative ζ P 2 Y W) :
    HasMalliavinDerivative ζ P 2 (a • X + b • Y : Lp ℝ 2 P) (a • V + b • W : Lp H 2 P) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, hZ, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  rw [CoordinateVersions.derivative e] at hX hY ⊢
  refine ((ClosedChain.linear hZ hZm (by norm_num) (by norm_num)).2 a b _ _ _ _ hX hY).congr ?_ ?_
  · filter_upwards [Lp.coeFn_add (a • X) (b • Y), Lp.coeFn_smul a X, Lp.coeFn_smul b Y] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  · filter_upwards [Lp.coeFn_add (a • V) (b • W), Lp.coeFn_smul a V, Lp.coeFn_smul b W] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply]

/-- The derivative graph is closed under limits of sequences of classes. -/
private theorem derivative_closed [CompleteSpace H] (hζ : IsIsonormal ζ P) {X : ℕ → Lp ℝ 2 P} {V : ℕ → Lp H 2 P}
    {x : Lp ℝ 2 P} {v : Lp H 2 P} (h : ∀ k, HasMalliavinDerivative ζ P 2 (X k) (V k))
    (hX : Tendsto X atTop (𝓝 x)) (hV : Tendsto V atTop (𝓝 v)) : HasMalliavinDerivative ζ P 2 x v := by
  obtain ⟨Z, -, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  rw [CoordinateVersions.derivative e]
  exact SmoothCore.closed hZm (by norm_num) (by norm_num) (fun k ↦ X k) (fun k ↦ V k) _ _
    (fun k ↦ (CoordinateVersions.derivative e).1 (h k))
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' X x).1 hX) ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' V v).1 hV)

/-- The class `V` is a derivative of the integral of `f`. It satisfies the directional formula, and
the duality which says that its divergence is `n + 1` times this integral. All identities are
between classes. -/
private def IsGradient (hζ : IsIsonormal ζ P) {n : ℕ} (f : HilbertTensorPower H (n + 1)) (V : Lp H 2 P) : Prop :=
  HasMalliavinDerivative ζ P 2 (hζ.multipleWienerItoIntegral (n + 1) f) V ∧
    (∀ h : H, (innerSL ℝ h).compLpL 2 P V =
      ((n : ℝ) + 1) • hζ.multipleWienerItoIntegral n (tensorContract n h (symmetrization f))) ∧
    ∀ (ξ : Ω → ℝ) (U : Ω → H) (hU : HasMalliavinDerivative ζ P 2 ξ U),
      inner ℝ (hU.2.1.1.toLp U) V =
        inner ℝ (hU.1.1.toLp ξ) (((n : ℝ) + 1) • hζ.multipleWienerItoIntegral (n + 1) f)

private theorem good_linear [CompleteSpace H] (hζ : IsIsonormal ζ P) {n : ℕ} (a b : ℝ)
    {f g : HilbertTensorPower H (n + 1)} {V W : Lp H 2 P} (hf : IsGradient hζ f V) (hg : IsGradient hζ g W) :
    IsGradient hζ (a • f + b • g) (a • V + b • W) := by
  refine ⟨?_, fun h ↦ ?_, fun ξ U hU ↦ ?_⟩
  · rw [map_add, map_smul, map_smul]
    exact derivative_linear hζ a b hf.1 hg.1
  · simp only [map_add, map_smul, hf.2.1 h, hg.2.1 h, smul_add]
    rw [smul_comm a, smul_comm b]
  · have h1 := hf.2.2 ξ U hU
    have h2 := hg.2.2 ξ U hU
    simp only [map_add, map_smul, inner_add_right, real_inner_smul_right] at h1 h2 ⊢
    rw [h1, h2]
    ring

/-- The duality, tested on the integral itself, gives the norm of the derivative. -/
private theorem good_norm (hζ : IsIsonormal ζ P) {n : ℕ} {f : HilbertTensorPower H (n + 1)} {V : Lp H 2 P}
    (hf : IsGradient hζ f V) : ‖V‖ ^ 2 = ((n : ℝ) + 1) * ‖hζ.multipleWienerItoIntegral (n + 1) f‖ ^ 2 := by
  have h := hf.2.2 _ _ hf.1
  rwa [Lp.toLp_coeFn, Lp.toLp_coeFn, real_inner_self_eq_norm_sq, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h

private theorem good_pure [CompleteSpace H] (hζ : IsIsonormal ζ P) {n : ℕ} (a : Fin (n + 1) → H) :
    ∃ V, IsGradient hζ (pureTensor a) V := by
  have hD := WickGradient.gradient hζ a
  have hV := hD.2.1.1.coeFn_toLp
  have hI := hζ.multipleWienerItoIntegral_pureTensor_wickProduct (n + 1) a
  refine ⟨hD.2.1.1.toLp _, hD.congr hI.symm hV.symm, fun h ↦ ?_, fun ξ U hU ↦ ?_⟩
  · have hc := Kallenberg.Internal.WienerChaos.IntegralRecursion.contract_pure hζ a h
    rw [Nat.cast_add, Nat.cast_one] at hc
    rw [hc]
    refine Lp.ext ?_
    have hw : ∀ᵐ ω ∂P, ∀ i : Fin (n + 1),
        (inner ℝ h (a i) • hζ.multipleWienerItoIntegral n (pureTensor (a ∘ i.succAbove)) : Lp ℝ 2 P) ω =
          inner ℝ h (a i) * wickProduct ζ (a ∘ i.succAbove) ω := by
      refine ae_all_iff.2 fun i ↦ ?_
      filter_upwards [Lp.coeFn_smul (inner ℝ h (a i))
          (hζ.multipleWienerItoIntegral n (pureTensor (a ∘ i.succAbove))),
        hζ.multipleWienerItoIntegral_pureTensor_wickProduct n (a ∘ i.succAbove)] with ω h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [(innerSL ℝ h).coeFn_compLpL (hD.2.1.1.toLp _), hV, hw,
      Lp.coeFn_fun_finsetSum (μ := P) (p := 2) Finset.univ fun i : Fin (n + 1) ↦
        inner ℝ h (a i) • hζ.multipleWienerItoIntegral n (pureTensor (a ∘ i.succAbove))] with ω h1 h2 h3 h4
    rw [h1, h2, h4, innerSL_apply_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h3 i, real_inner_smul_right, mul_comm]
  · rw [← integral_inner_eq, ← CreationPairing.integral_mul_eq_inner]
    refine ((CreationPairing.energy hζ a).congr hV.symm ?_).2.2 ξ U hU
    filter_upwards [hI, Lp.coeFn_smul ((n : ℝ) + 1) (hζ.multipleWienerItoIntegral (n + 1) (pureTensor a))]
      with ω h1 h2
    rw [h2, Pi.smul_apply, h1, smul_eq_mul]

private theorem good_isClosed [CompleteSpace H] (hζ : IsIsonormal ζ P) (n : ℕ) :
    IsClosed {f : HilbertTensorPower H (n + 1) | ∃ V, IsGradient hζ f V} := by
  rw [← isSeqClosed_iff_isClosed]
  intro x f hx hxf
  choose V hV using hx
  let I := hζ.multipleWienerItoIntegral (n + 1)
  have hI : Tendsto (fun k ↦ I (x k)) atTop (𝓝 (I f)) := (I.continuous.tendsto f).comp hxf
  have hdist (j k : ℕ) : dist (V j) (V k) = √((n : ℝ) + 1) * dist (I (x j)) (I (x k)) := by
    have h := good_norm hζ (good_linear hζ 1 (-1) (hV j) (hV k))
    simp only [one_smul, neg_smul, ← sub_eq_add_neg, map_sub] at h
    rw [dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (V j - V k)), h,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have hc : CauchySeq V := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp only [hdist]
    simpa only [mul_zero] using (cauchySeq_iff_tendsto_dist_atTop_0.1 hI.cauchySeq).const_mul (√((n : ℝ) + 1))
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, derivative_closed hζ (fun k ↦ (hV k).1) hI hv, fun h ↦ ?_, fun ξ U hU ↦ ?_⟩
  · refine tendsto_nhds_unique ((((innerSL ℝ h).compLpL 2 P).continuous.tendsto v).comp hv) ?_
    have hB : Continuous fun g : HilbertTensorPower H (n + 1) ↦
        ((n : ℝ) + 1) • hζ.multipleWienerItoIntegral n (tensorContract n h (symmetrization g)) := by
      fun_prop
    exact ((hB.tendsto f).comp hxf).congr fun k ↦ ((hV k).2.1 h).symm
  · refine tendsto_nhds_unique (tendsto_const_nhds.inner hv) ?_
    exact (tendsto_const_nhds.inner (hI.const_smul ((n : ℝ) + 1))).congr fun k ↦ ((hV k).2.2 ξ U hU).symm

private theorem good_exists [CompleteSpace H] (hζ : IsIsonormal ζ P) {n : ℕ} (f : HilbertTensorPower H (n + 1)) :
    ∃ V, IsGradient hζ f V := by
  refine Kallenberg.Internal.WienerChaos.PureSpan.induction (C := fun f ↦ ∃ V, IsGradient hζ f V) (good_isClosed hζ n)
    (good_pure hζ) ?_ ?_ ?_ f
  · obtain ⟨V, hV⟩ := good_pure hζ (n := n) 0
    exact ⟨_, by simpa only [zero_smul, add_zero] using good_linear hζ 0 0 hV hV⟩
  · rintro x y ⟨V, hV⟩ ⟨W, hW⟩
    exact ⟨_, by simpa only [one_smul] using good_linear hζ 1 1 hV hW⟩
  · rintro c x ⟨V, hV⟩
    exact ⟨_, by simpa only [zero_smul, add_zero] using good_linear hζ c 0 hV hV⟩

/-- An integral of order `n + 1` of any tensor has a derivative. This derivative satisfies the
directional formula and the two energy identities, and its divergence is `n + 1` times the integral.
-/
theorem exists_hasMalliavinDerivative_and_hasDivergence_multipleWienerItoIntegral [CompleteSpace H] (hζ : IsIsonormal ζ P) (n : ℕ) (f : HilbertTensorPower H (n + 1)) :
    ∃ U : Ω → H, HasMalliavinDerivative ζ P 2 (hζ.multipleWienerItoIntegral (n + 1) f) U ∧
      (∀ h : H, (fun ω ↦ inner ℝ (U ω) h) =ᵐ[P] fun ω ↦
        ((n : ℝ) + 1) * hζ.multipleWienerItoIntegral n (tensorContract n h (symmetrization f)) ω) ∧
      ∫ ω, ‖U ω‖ ^ 2 ∂P = ((n : ℝ) + 1) * ‖hζ.multipleWienerItoIntegral (n + 1) f‖ ^ 2 ∧
      ∫ ω, ‖U ω‖ ^ 2 ∂P = ((n : ℝ) + 1) * ((n + 1).factorial * ‖symmetrization f‖ ^ 2) ∧
      HasDivergence ζ P U (fun ω ↦ ((n : ℝ) + 1) * hζ.multipleWienerItoIntegral (n + 1) f ω) := by
  obtain ⟨V, hV⟩ := good_exists hζ f
  have he : ∫ ω, ‖V ω‖ ^ 2 ∂P = ((n : ℝ) + 1) * ‖hζ.multipleWienerItoIntegral (n + 1) f‖ ^ 2 := by
    rw [← good_norm hζ hV, ← real_inner_self_eq_norm_sq V, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hs := Lp.coeFn_smul ((n : ℝ) + 1) (hζ.multipleWienerItoIntegral (n + 1) f)
  refine ⟨V, hV.1, fun h ↦ ?_, he, ?_, hV.1.2.1, ⟨hV.1.1.1.const_mul _, hV.1.1.2.const_mul _⟩,
    fun ξ U hU ↦ ?_⟩
  · have h1 := (innerSL ℝ h).coeFn_compLpL V
    rw [hV.2.1 h] at h1
    filter_upwards [h1, Lp.coeFn_smul ((n : ℝ) + 1)
      (hζ.multipleWienerItoIntegral n (tensorContract n h (symmetrization f)))] with ω h2 h3
    rw [real_inner_comm, ← innerSL_apply_apply ℝ, ← h2, h3, Pi.smul_apply, smul_eq_mul]
  · rw [he, multipleWienerItoIntegral_norm_sq hζ]
  · rw [integral_inner_eq hU.2.1.1, hV.2.2 ξ U hU, ← CreationPairing.integral_mul_eq_inner]
    refine integral_congr_ae ?_
    filter_upwards [hs] with ω hω
    rw [hω, Pi.smul_apply, smul_eq_mul]

/-- An integral of order zero has derivative zero, and the divergence of this derivative is zero. -/
theorem zero (hζ : IsIsonormal ζ P) (f : HilbertTensorPower H 0) :
    HasMalliavinDerivative ζ P 2 (hζ.multipleWienerItoIntegral 0 f) (0 : Ω → H) ∧
      HasDivergence ζ P (0 : Ω → H) (0 : Ω → ℝ) :=
  ⟨Kallenberg.Internal.MalliavinCalculus.hasMalliavinDerivative_multipleWienerItoIntegral_zero hζ f,
    MeasureTheory.hasDivergence_zero ζ P⟩

end TensorGradient

section Target

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Theorem 21.7, for an isonormal process on any real Hilbert space and a tensor
`f` that need not be symmetric. The integral of order `n + 1` is differentiable. The inner product
of its derivative with `h` is `n + 1` times the integral of order `n` of the contraction with `h` of
the symmetrization of `f`. The mean squared norm of the derivative is `n + 1` times that of the
integral. -/
theorem exists_hasMalliavinDerivative_multipleWienerItoIntegral {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (n : ℕ)
    (f : HilbertTensorPower H (n + 1)) :
    ∃ U : Ω → H, HasMalliavinDerivative ζ P 2 (hζ.multipleWienerItoIntegral (n + 1) f) U ∧
      (∀ h : H, (fun ω ↦ inner ℝ (U ω) h) =ᵐ[P] fun ω ↦
        ((n : ℝ) + 1) * hζ.multipleWienerItoIntegral n (tensorContract n h (symmetrization f)) ω) ∧
      ∫ ω, ‖U ω‖ ^ 2 ∂P = ((n : ℝ) + 1) * ‖hζ.multipleWienerItoIntegral (n + 1) f‖ ^ 2 ∧
      ∫ ω, ‖U ω‖ ^ 2 ∂P = ((n : ℝ) + 1) * ((n + 1).factorial * ‖symmetrization f‖ ^ 2) := by
  obtain ⟨U, h1, h2, h3, h4, -⟩ := TensorGradient.exists_hasMalliavinDerivative_and_hasDivergence_multipleWienerItoIntegral hζ n f
  exact ⟨U, h1, h2, h3, h4⟩

end Target

end Kallenberg.Internal.MalliavinCalculus
