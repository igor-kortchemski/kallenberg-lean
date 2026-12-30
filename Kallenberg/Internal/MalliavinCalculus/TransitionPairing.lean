/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianDynamics
public import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
public import Kallenberg.Internal.MalliavinCalculus.FieldResidual
public import Kallenberg.Internal.MalliavinCalculus.GraphLimits
public import Kallenberg.Internal.MalliavinCalculus.SpectralPieces
public import Kallenberg.Internal.WienerChaos.PureSpan
public import Kallenberg.Internal.WienerChaos.WickMoments
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Kallenberg.Internal.Brownian.GaussianProcesses

/-! # Auxiliary results: Conditional expectation by mixed Wick moments

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianTransitions`.

The mixed moments of Wick products of an Ornstein--Uhlenbeck field at the times `t` and `0` are
those at time `0`, times `e^{-n t}`. By linearity and density this gives the inner product of
`f ∘ X_t` with every multiple integral of `X_0`, hence the conditional expectation of `f ∘ X_t`
given `X_0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Functions of processes with almost surely equal coordinates -/

/-- If two processes have almost surely equal coordinates, a measurable set of paths has almost
surely equal preimages. -/
private theorem preimage_path_ae_eq {I : Type*} {X Z : I → Ω → ℝ} (e : ∀ i, X i =ᵐ[P] Z i) {A : Set (I → ℝ)}
    (hA : MeasurableSet A) : ∀ᵐ ω ∂P, (fun i ↦ X i ω) ∈ A ↔ (fun i ↦ Z i ω) ∈ A := by
  have hgen : (MeasurableSpace.pi : MeasurableSpace (I → ℝ)) =
      MeasurableSpace.generateFrom {B | ∃ (i : I) (s : Set ℝ), MeasurableSet s ∧ (fun x : I → ℝ ↦ x i) ⁻¹' s = B} := by
    rw [MeasurableSpace.pi, ← MeasurableSpace.generateFrom_iUnion_measurableSet]
    congr 1
    ext B
    simp [MeasurableSpace.measurableSet_comap]
  rw [hgen] at hA
  induction A, hA using MeasurableSpace.generateFrom_induction with
  | hC B hB _ =>
    obtain ⟨i, s, -, rfl⟩ := hB
    filter_upwards [e i] with ω hω
    simp [hω]
  | empty => simp
  | compl B _ ih =>
    filter_upwards [ih] with ω hω
    simp [hω]
  | iUnion B _ ih =>
    filter_upwards [ae_all_iff.2 ih] with ω hω
    simp [hω]

/-- If two processes, with any index set, have almost surely equal coordinates, then every
measurable function of the path takes almost surely equal values at them. -/
theorem TransitionPairing.comp_path_ae_eq {I : Type*} {X Z : I → Ω → ℝ} (e : ∀ i, X i =ᵐ[P] Z i) {f : (I → ℝ) → ℝ}
    (hf : Measurable f) : (fun ω ↦ f (fun i ↦ X i ω)) =ᵐ[P] fun ω ↦ f (fun i ↦ Z i ω) := by
  have h : ∀ᵐ ω ∂P, ∀ q : ℚ, (fun i ↦ X i ω) ∈ f ⁻¹' Set.Iio (q : ℝ) ↔ (fun i ↦ Z i ω) ∈ f ⁻¹' Set.Iio (q : ℝ) :=
    ae_all_iff.2 fun q ↦ preimage_path_ae_eq e (hf measurableSet_Iio)
  filter_upwards [h] with ω hω
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact lt_asymm h2 ((hω q).2 h1)
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact lt_asymm h2 ((hω q).1 h1)

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Laws and Wick products -/

/-- Two isonormal processes with measurable coordinates have the same law on the space of paths. -/
theorem TransitionPairing.map_path_eq {ζ Z : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (hZ : IsIsonormal Z P)
    (hζm : ∀ h, Measurable (ζ h)) (hZm : ∀ h, Measurable (Z h)) :
    P.map (fun ω h ↦ Z h ω) = P.map (fun ω h ↦ ζ h ω) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  exact (Kallenberg.Internal.Brownian.identDistrib_of_covariance_eq hZm hζm hZ.isGaussianProcess hζ.isGaussianProcess
    (fun h ↦ by rw [hZ.integral_eval, hζ.integral_eval])
    fun h k ↦ by rw [hZ.covariance_eval, hζ.covariance_eval]).map_eq

/-- A Wick product depends only on the values of the coordinates and on the inner products of the
vectors. -/
private theorem wickProduct_congr {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {ζ : H → Ω → ℝ}
    {W : K → Ω → ℝ} {n : ℕ} {h : Fin n → H} {k : Fin n → K} {ω : Ω} (hv : ∀ i, W (k i) ω = ζ (h i) ω)
    (hi : ∀ i j, inner ℝ (k i) (k j) = inner ℝ (h i) (h j)) : wickProduct W k ω = wickProduct ζ h ω := by
  simp only [wickProduct, hv, hi]

/-- Mixed moments of the Wick products of an Ornstein--Uhlenbeck field at the times `t` and `0`:
they are the moments at time `0`, multiplied by `e^{-n t}`. Both sides are zero if the orders
differ. -/
theorem TransitionPairing.integral_wickProduct_mul {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {X : ℝ≥0 → H → Ω → ℝ}
    (hX : IsOrnsteinUhlenbeckField X P) (hX0 : ∀ h, X 0 h =ᵐ[P] ζ h) (t : ℝ≥0) {l n : ℕ} (h : Fin l → H)
    (k : Fin n → H) :
    ∫ ω, wickProduct (X t) h ω * wickProduct ζ k ω ∂P =
      Real.exp (-(n * t : ℝ)) * ∫ ω, wickProduct ζ h ω * wickProduct ζ k ω ∂P := by
  obtain ⟨W, hW, hW0, hWt⟩ := FieldResidual.pair hX t
  have hsq : Real.exp (-(t : ℝ)) * Real.exp (-(t : ℝ)) +
      √(1 - Real.exp (-(2 * t : ℝ))) * √(1 - Real.exp (-(2 * t : ℝ))) = 1 := by
    have h2 : Real.exp (-(2 * t : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by have := NNReal.coe_nonneg t; linarith)
    rw [Real.mul_self_sqrt (sub_nonneg.2 h2), ← Real.exp_add]
    ring_nf
  set a : ℝ := Real.exp (-(t : ℝ)) with ha
  set b : ℝ := √(1 - Real.exp (-(2 * t : ℝ))) with hb
  let A : Fin l → WithLp 2 (H × H) := fun i ↦ WithLp.toLp 2 (a • h i, b • h i)
  let B : Fin n → WithLp 2 (H × H) := fun i ↦ WithLp.toLp 2 (k i, 0)
  have hAA (i j) : inner ℝ (A i) (A j) = inner ℝ (h i) (h j) := by
    simp only [A, WithLp.prod_inner_apply, real_inner_smul_left, real_inner_smul_right]
    linear_combination (inner ℝ (h i) (h j)) * hsq
  have hBB (i j) : inner ℝ (B i) (B j) = inner ℝ (k i) (k j) := by
    simp [B, WithLp.prod_inner_apply]
  have hAB (i j) : inner ℝ (A i) (B j) = a * inner ℝ (h i) (k j) := by
    simp [A, B, WithLp.prod_inner_apply, real_inner_smul_left]
  have hint : ∫ ω, wickProduct (X t) h ω * wickProduct ζ k ω ∂P =
      ∫ ω, wickProduct W A ω * wickProduct W B ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i ↦ hWt (h i), ae_all_iff.2 fun i ↦ (hW0 (k i)).trans (hX0 (k i))] with ω h1 h2
    rw [wickProduct_congr (ζ := X t) (W := W) h1 hAA, wickProduct_congr (ζ := ζ) (W := W) h2 hBB]
  rw [hint]
  by_cases hln : l = n
  · subst hln
    rw [WienerChaos.WickMoments.integral_mul_eq_sum_perm hW, WienerChaos.WickMoments.integral_mul_eq_sum_perm hζ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hpow : Real.exp (-(l * t : ℝ)) = a ^ l := by
      rw [ha, ← Real.exp_nat_mul]
      ring_nf
    simp only [hAB, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow]
  · rw [WienerChaos.WickMoments.integral_mul_eq_zero_of_order_ne hW _ _ hln,
      WienerChaos.WickMoments.integral_mul_eq_zero_of_order_ne hζ _ _ hln, mul_zero]

/-! ### The inner products with the multiple integrals -/

/-- The inner product in `L²` of two classes with given representatives. -/
private theorem inner_eq_integral {x y : Lp ℝ 2 P} {f g : Ω → ℝ} (hx : x =ᵐ[P] f) (hy : y =ᵐ[P] g) :
    inner ℝ x y = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx, hy] with ω h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Let `ρ` be the common law of the paths of `ζ` and of a measurable version `Z` of `X t`. For each
`φ` in `L²(ρ)` for which `φ ∘ ζ` is in `L²(ζ)`, the inner products of `φ ∘ Z` with the multiple
integrals of `ζ` are those of `φ ∘ ζ`, times `e^{-n t}`. -/
private theorem inner_comp_path {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {X : ℝ≥0 → H → Ω → ℝ}
    (hX : IsOrnsteinUhlenbeckField X P) (hX0 : ∀ h, X 0 h =ᵐ[P] ζ h) (t : ℝ≥0) {Z : H → Ω → ℝ}
    (hZX : ∀ h, X t h =ᵐ[P] Z h) {ρ : Measure (H → ℝ)} (hρζ : MeasurePreserving (fun ω h ↦ ζ h ω) P ρ)
    (hρZ : MeasurePreserving (fun ω h ↦ Z h ω) P ρ) (φ : Lp ℝ 2 ρ)
    (hφ : Lp.compMeasurePreservingₗᵢ ℝ _ hρζ φ ∈ GaussianLp ζ ℝ 2 P) (n : ℕ) (g : HilbertTensorPower H n) :
    inner ℝ (Lp.compMeasurePreservingₗᵢ ℝ _ hρZ φ) (hζ.multipleWienerItoIntegral n g) =
      Real.exp (-(n * t : ℝ)) *
        inner ℝ (Lp.compMeasurePreservingₗᵢ ℝ _ hρζ φ) (hζ.multipleWienerItoIntegral n g) := by
  set A : Lp ℝ 2 ρ →ₗᵢ[ℝ] Lp ℝ 2 P := Lp.compMeasurePreservingₗᵢ ℝ _ hρζ with hA
  set B : Lp ℝ 2 ρ →ₗᵢ[ℝ] Lp ℝ 2 P := Lp.compMeasurePreservingₗᵢ ℝ _ hρZ with hB
  -- the closed subspace of the `φ` with the required property
  let S : Submodule ℝ (Lp ℝ 2 ρ) :=
    { carrier := {φ | ∀ (n : ℕ) (g : HilbertTensorPower H n), inner ℝ (B φ) (hζ.multipleWienerItoIntegral n g) =
        Real.exp (-(n * t : ℝ)) * inner ℝ (A φ) (hζ.multipleWienerItoIntegral n g)}
      add_mem' := fun {x y} hx hy n g ↦ by
        simp only [map_add, inner_add_left, hx n g, hy n g, mul_add]
      zero_mem' := fun n g ↦ by simp
      smul_mem' := fun c x hx n g ↦ by
        simp only [map_smul, real_inner_smul_left, hx n g]
        ring }
  have hSc : IsClosed (S : Set (Lp ℝ 2 ρ)) := by
    have : (S : Set (Lp ℝ 2 ρ)) = ⋂ (n : ℕ) (g : HilbertTensorPower H n),
        {φ | inner ℝ (B φ) (hζ.multipleWienerItoIntegral n g) =
          Real.exp (-(n * t : ℝ)) * inner ℝ (A φ) (hζ.multipleWienerItoIntegral n g)} := by
      ext φ
      simp only [Set.mem_iInter]
      rfl
    rw [this]
    refine isClosed_iInter fun n ↦ isClosed_iInter fun g ↦ isClosed_eq ?_ ?_
    · exact B.continuous.inner continuous_const
    · exact continuous_const.mul (A.continuous.inner continuous_const)
  let T : Submodule ℝ (Lp ℝ 2 P) := S.map A.toLinearMap
  have hTc : IsClosed (T : Set (Lp ℝ 2 P)) := A.isometry.isClosedEmbedding.isClosedMap _ hSc
  -- the multiple integrals of pure tensors
  have hpure (l : ℕ) (h : Fin l → H) : hζ.multipleWienerItoIntegral l (pureTensor h) ∈ T := by
    let w : (H → ℝ) → ℝ := wickProduct (fun (h : H) (x : H → ℝ) ↦ x h) h
    have hwm : Measurable w := by
      refine Finset.measurable_sum _ fun p _ ↦ ?_
      split_ifs
      · refine Finset.measurable_prod _ fun i _ ↦ ?_
        split_ifs <;> fun_prop
      · exact measurable_const
    have hw : MemLp w 2 ρ := by
      rw [← hρζ.map_eq]
      exact (memLp_map_measure_iff hwm.aestronglyMeasurable hρζ.measurable.aemeasurable).2
        (WienerChaos.WickMean.moments hζ h (by norm_num))
    have hAw : A hw.toLp =ᵐ[P] wickProduct ζ h :=
      (Lp.coeFn_compMeasurePreserving _ hρζ).trans (hρζ.quasiMeasurePreserving.ae_eq_comp hw.coeFn_toLp)
    have hBw : B hw.toLp =ᵐ[P] wickProduct (X t) h := by
      refine ((Lp.coeFn_compMeasurePreserving _ hρZ).trans
        (hρZ.quasiMeasurePreserving.ae_eq_comp hw.coeFn_toLp)).trans ?_
      filter_upwards [ae_all_iff.2 fun i ↦ hZX (h i)] with ω hω
      exact wickProduct_congr (ζ := X t) (W := Z) (fun i ↦ (hω i).symm) fun _ _ ↦ rfl
    refine ⟨hw.toLp, fun n g ↦ ?_, ?_⟩
    · refine WienerChaos.PureSpan.induction (C := fun g ↦ inner ℝ (B hw.toLp) (hζ.multipleWienerItoIntegral n g) =
        Real.exp (-(n * t : ℝ)) * inner ℝ (A hw.toLp) (hζ.multipleWienerItoIntegral n g)) ?_ ?_ ?_ ?_ ?_ g
      · exact isClosed_eq (by fun_prop) (by fun_prop)
      · intro k
        have hk := hζ.multipleWienerItoIntegral_pureTensor_wickProduct n k
        rw [inner_eq_integral hBw hk, inner_eq_integral hAw hk]
        exact TransitionPairing.integral_wickProduct_mul hζ hX hX0 t h k
      · simp
      · intro x y hx hy
        simp only [map_add, inner_add_right, hx, hy, mul_add]
      · intro c x hx
        simp only [map_smul, real_inner_smul_right, hx]
        ring
    · exact Lp.ext (hAw.trans (hζ.multipleWienerItoIntegral_pureTensor_wickProduct l h).symm)
  have hall (l : ℕ) (f : HilbertTensorPower H l) : hζ.multipleWienerItoIntegral l f ∈ T := by
    refine WienerChaos.PureSpan.induction (C := fun f ↦ hζ.multipleWienerItoIntegral l f ∈ T) ?_ (hpure l) ?_ ?_ ?_ f
    · exact hTc.preimage (hζ.multipleWienerItoIntegral l).continuous
    · simp only [map_zero, zero_mem]
    · intro x y hx hy
      simpa only [map_add] using add_mem hx hy
    · intro c x hx
      simpa only [map_smul] using T.smul_mem c hx
  -- the chaos expansion
  have hmem : A φ ∈ T := by
    obtain ⟨f, ⟨-, hf⟩, -⟩ := existsUnique_symmetric_kernels_hasSum_multipleWienerItoIntegral hζ ⟨A φ, hφ⟩
    exact hTc.mem_of_tendsto hf (Eventually.of_forall fun s ↦ sum_mem fun l _ ↦ hall l (f l))
  obtain ⟨ψ, hψ, hψφ⟩ := hmem
  obtain rfl : ψ = φ := A.injective hψφ
  exact hψ n g

/-- The inner product of `T_t ξ` with an element of the homogeneous chaos of order `n` is that of
`ξ`, times `e^{-n t}`. -/
private theorem inner_semigroup {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (t : ℝ≥0) (ξ : IsonormalL2 ζ P) {n : ℕ}
    {y : IsonormalL2 ζ P} (hy : y ∈ isonormalHomogeneousChaos hζ n) :
    inner ℝ y (ornsteinUhlenbeckSemigroup hζ t ξ) = Real.exp (-(n * t : ℝ)) * inner ℝ y ξ := by
  have hort (l : ℕ) (hl : l ≠ n) : inner ℝ y (isonormalChaosProjection hζ l ξ) = 0 :=
    hζ.orthogonalFamily_homogeneousChaos hl.symm ⟨y, hy⟩ ⟨_, (SpectralPieces.parts hζ ξ).1 l⟩
  have h1 := (innerSL ℝ y).hasSum (SpectralPieces.flow hζ t ξ)
  have h2 := (innerSL ℝ y).hasSum (SpectralPieces.parts hζ ξ).2
  have hsmul (l : ℕ) : inner ℝ y (Real.exp (-(l * t : ℝ)) • isonormalChaosProjection hζ l ξ) =
      Real.exp (-(l * t : ℝ)) * inner ℝ y (isonormalChaosProjection hζ l ξ) := by
    rw [Submodule.coe_inner, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right]
  simp only [innerSL_apply_apply] at h1 h2
  rw [h1.unique (hasSum_single n fun l hl ↦ by rw [hsmul, hort l hl, mul_zero]),
    h2.unique (hasSum_single n fun l hl ↦ hort l hl), hsmul]

/-! ### The conditional expectation -/

/-- If `f ∘ ζ` represents `ξ` in `L²(ζ)`, then `f ∘ X_t` is square integrable and its conditional
expectation given `ζ` is the value at `ξ` of the spectral semigroup. -/
theorem TransitionPairing.semigroup_ae_eq_condExp {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P) (hX0 : ∀ h, X 0 h =ᵐ[P] ζ h) (t : ℝ≥0)
    (ξ : IsonormalL2 ζ P) {f : (H → ℝ) → ℝ} (hf : Measurable f)
    (hξ : (ξ : Lp ℝ 2 P) =ᵐ[P] fun ω ↦ f (fun h ↦ ζ h ω)) :
    MemLp (fun ω ↦ f (fun h ↦ X t h ω)) 2 P ∧
      (ornsteinUhlenbeckSemigroup hζ t ξ : Lp ℝ 2 P) =ᵐ[P]
        P[fun ω ↦ f (fun h ↦ X t h ω) | processMeasurableSpace ζ] := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, hZ, hZm, hZX⟩ := CoordinateVersions.exists_measurable_version (FieldResidual.slice hX t)
  have hρζ : MeasurePreserving (fun ω h ↦ ζ h ω) P (P.map fun ω h ↦ ζ h ω) :=
    (Measurable.of_eval hζm).measurePreserving P
  have hρZ : MeasurePreserving (fun ω h ↦ Z h ω) P (P.map fun ω h ↦ ζ h ω) :=
    ⟨Measurable.of_eval hZm, TransitionPairing.map_path_eq hζ hZ hζm hZm⟩
  have hfρ : MemLp f 2 (P.map fun ω h ↦ ζ h ω) :=
    (memLp_map_measure_iff hf.aestronglyMeasurable hρζ.measurable.aemeasurable).2 ((Lp.memLp (ξ : Lp ℝ 2 P)).ae_eq hξ)
  have hXZ := TransitionPairing.comp_path_ae_eq hZX hf
  have hmem : MemLp (fun ω ↦ f (fun h ↦ X t h ω)) 2 P := (hfρ.comp_measurePreserving hρZ).ae_eq hXZ.symm
  refine ⟨hmem, ?_⟩
  have hA : Lp.compMeasurePreservingₗᵢ ℝ _ hρζ hfρ.toLp = (ξ : Lp ℝ 2 P) :=
    Lp.ext (((Lp.coeFn_compMeasurePreserving _ hρζ).trans
      (hρζ.quasiMeasurePreserving.ae_eq_comp hfρ.coeFn_toLp)).trans hξ.symm)
  have hB : Lp.compMeasurePreservingₗᵢ ℝ _ hρZ hfρ.toLp = hmem.toLp :=
    Lp.ext (((Lp.coeFn_compMeasurePreserving _ hρZ).trans
      (hρZ.quasiMeasurePreserving.ae_eq_comp hfρ.coeFn_toLp)).trans (hXZ.symm.trans hmem.coeFn_toLp.symm))
  have hm := processMeasurableSpace_le hζm
  refine EventuallyEq.trans ?_ (hmem.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm)
  suffices h : ornsteinUhlenbeckSemigroup hζ t ξ = condExpL2 ℝ ℝ hm hmem.toLp by rw [h]
  -- the inner products with the elements of one chaos
  have hchaos (n : ℕ) (y : IsonormalL2 ζ P) (hy : y ∈ isonormalHomogeneousChaos hζ n) :
      inner ℝ y (ornsteinUhlenbeckSemigroup hζ t ξ) = inner ℝ y (condExpL2 ℝ ℝ hm hmem.toLp) := by
    obtain ⟨g, hg⟩ := (mem_isonormalHomogeneousChaos_iff hζ n y).1 hy
    have h1 := inner_comp_path hζ hX hX0 t hZX hρζ hρZ hfρ.toLp (by rw [hA]; exact ξ.2) n g
    rw [hA, hB, ← hg] at h1
    have h2 := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hm hmem.toLp (y : Lp ℝ 2 P)
      (mem_lpMeas_iff_aestronglyMeasurable.1 y.2)
    rw [inner_semigroup hζ t ξ hy, Submodule.coe_inner, Submodule.coe_inner, real_inner_comm, ← h1, ← h2,
      real_inner_comm]
  refine ext_inner_left ℝ fun y ↦ ?_
  have hs := (SpectralPieces.parts hζ y).2
  have h1 := hs.mapL (innerSL ℝ (ornsteinUhlenbeckSemigroup hζ t ξ))
  have h2 := hs.mapL (innerSL ℝ (condExpL2 ℝ ℝ hm hmem.toLp : IsonormalL2 ζ P))
  simp only [innerSL_apply_apply] at h1 h2
  rw [real_inner_comm, real_inner_comm (condExpL2 ℝ ℝ hm hmem.toLp : IsonormalL2 ζ P) y]
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  rw [real_inner_comm, hchaos n _ ((SpectralPieces.parts hζ y).1 n), real_inner_comm]

/-- Every `ξ` in `L²(ζ)` is a measurable function `f` of the path of `ζ`. For each such `f`, the
variable `f ∘ X_t` is square integrable, and its conditional expectation given `ζ` is the sum in
`L²` of the series `∑ e^{-n t} J_n ξ`. -/
theorem TransitionPairing.series {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P) (hX0 : ∀ h, X 0 h =ᵐ[P] ζ h) (t : ℝ≥0)
    (ξ : IsonormalL2 ζ P) :
    (∃ f : (H → ℝ) → ℝ, Measurable f ∧ (ξ : Lp ℝ 2 P) =ᵐ[P] fun ω ↦ f (fun h ↦ ζ h ω)) ∧
      ∀ f : (H → ℝ) → ℝ, Measurable f → (ξ : Lp ℝ 2 P) =ᵐ[P] (fun ω ↦ f (fun h ↦ ζ h ω)) →
        MemLp (fun ω ↦ f (fun h ↦ X t h ω)) 2 P ∧
          ∃ η : IsonormalL2 ζ P,
            (η : Lp ℝ 2 P) =ᵐ[P] P[fun ω ↦ f (fun h ↦ X t h ω) | processMeasurableSpace ζ] ∧
            HasSum (fun n : ℕ ↦ Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n ξ) η := by
  refine ⟨?_, fun f hf hξ ↦ ?_⟩
  · obtain ⟨f, hf, -, h⟩ := GraphLimits.factor hζm (p := 2) (X := ((ξ : Lp ℝ 2 P) : Ω → ℝ))
      ⟨Lp.memLp _, mem_lpMeas_iff_aestronglyMeasurable.1 ξ.2⟩
    exact ⟨f, hf.measurable, h⟩
  · obtain ⟨h1, h2⟩ := TransitionPairing.semigroup_ae_eq_condExp hζ hζm hX hX0 t ξ hf hξ
    exact ⟨h1, _, h2, SpectralPieces.flow hζ t ξ⟩

/-- In the setting of [kallenberg2021], Theorem 21.23, let `ζ` be isonormal with measurable
coordinates, let `X` be an Ornstein--Uhlenbeck field with `X_0 h = ζ h` almost surely for each `h`,
and let `t ≥ 0`. Every `ξ` in `L²(ζ)` is represented almost surely by `f ∘ ζ` for a measurable `f`
on `ℝ^H`. For every such `f`, the variable `f ∘ X_t` is square integrable and its conditional
expectation given `ζ` is the `L²(ζ)` sum of `∑ e^{-n t} J_n ξ`. This sum is `T_t ξ` and does not
depend on the representative `f`. -/
theorem hasSum_condExp_ornsteinUhlenbeckField {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P) (hX0 : ∀ h, X 0 h =ᵐ[P] ζ h) (t : ℝ≥0)
    (ξ : IsonormalL2 ζ P) :
    (∃ f : (H → ℝ) → ℝ, Measurable f ∧ (ξ : Lp ℝ 2 P) =ᵐ[P] fun ω ↦ f (fun h ↦ ζ h ω)) ∧
      ∀ f : (H → ℝ) → ℝ, Measurable f → (ξ : Lp ℝ 2 P) =ᵐ[P] (fun ω ↦ f (fun h ↦ ζ h ω)) →
        MemLp (fun ω ↦ f (fun h ↦ X t h ω)) 2 P ∧
          ∃ η : IsonormalL2 ζ P,
            (η : Lp ℝ 2 P) =ᵐ[P] P[fun ω ↦ f (fun h ↦ X t h ω) | processMeasurableSpace ζ] ∧
            HasSum (fun n : ℕ ↦ Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n ξ) η :=
  TransitionPairing.series hζ hζm hX hX0 t ξ

end Kallenberg.Internal.MalliavinCalculus
