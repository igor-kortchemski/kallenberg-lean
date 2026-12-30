/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
import Kallenberg.Internal.BrownianCalculus.BrownianBridgeApproximation
import Kallenberg.Brownian.GaussianProcesses
import Kallenberg.Internal.WienerChaos.GramLift
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Auxiliary results: Centered Gaussian limits and realization on a dense span

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`.

The centered Gaussian variables form a closed subset of `L²`. Consequently, a centered Gaussian
process whose covariance is the Gram matrix of a family with a dense span is the restriction to this
family of an isonormal process on the same probability space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

universe u v w

namespace Kallenberg.Internal.WienerChaos.GaussianClosure

/-- The variance of a centered element of `L²` is the square of its norm. -/
private theorem variance_eq_norm_sq {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} (z : Lp ℝ 2 P)
    (hz : ∫ ω, z ω ∂P = 0) : Var[z; P] = ‖z‖ ^ 2 := by
  rw [variance_eq_integral (Lp.aestronglyMeasurable z).aemeasurable, hz, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp [sq]

/-- The centered Gaussian variables form a closed subset of `L²(P)`. -/
theorem closed {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] :
    IsClosed {z : Lp ℝ 2 P | HasGaussianLaw (fun ω ↦ z ω) P ∧ (∫ ω, z ω ∂P) = 0} := by
  refine isSeqClosed_iff_isClosed.1 fun x z hx hxz ↦ ?_
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hxz).exists_seq_tendsto_ae
  obtain ⟨C, hC⟩ := (hxz.norm.pow 2).bddAbove_range
  have hres := Kallenberg.Internal.BrownianCalculus.hasGaussianLaw_of_tendsto_ae_of_bounded_variance (P := P)
    (X := fun n ω ↦ x (ns n) ω) (Y := fun ω ↦ z ω) (fun n ↦ (hx (ns n)).1) (fun n ↦ (hx (ns n)).2) hns
    ⟨C, fun n ↦ (variance_eq_norm_sq (x (ns n)) (hx (ns n)).2).trans_le (hC ⟨ns n, rfl⟩)⟩
  exact ⟨hres.1, hres.2.1⟩

section Realization

variable {T : Type w} {Ω : Type u} {E : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : T → Ω → ℝ} {x : T → E}

/-- A family with a dense span whose Gram matrix is the covariance of a centered Gaussian process
extends to an isometry into `L²`. -/
private theorem exists_isometry (hX : IsGaussianProcess X P) (h0 : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hd : (Submodule.span ℝ (Set.range x)).topologicalClosure = ⊤)
    (hg : ∀ s t, cov[X s, X t; P] = inner ℝ (x s) (x t)) :
    ∃ J : E →ₗᵢ[ℝ] Lp ℝ 2 P, ∀ t, J (x t) =ᵐ[P] X t := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hL (t : T) : MemLp (X t) 2 P := (hX.hasGaussianLaw_eval t).memLp_two
  obtain ⟨J, hJ, hn⟩ := Kallenberg.Internal.WienerChaos.GramLift.extend x (fun t ↦ (hL t).toLp (X t))
    (ContinuousLinearMap.id ℝ E) 1 zero_le_one hd
    (fun s t ↦ by
      rw [one_mul, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, ← hg s t, covariance_eq_sub (hL s) (hL t),
        h0 s, zero_mul, sub_zero, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hL s).coeFn_toLp, (hL t).coeFn_toLp] with ω h1 h2
      simp [h1, h2, mul_comm])
  refine ⟨{ J.toLinearMap with
    norm_map' := fun z ↦ ?_ }, fun t ↦ ?_⟩
  · have hz := hn z
    rw [one_mul, ContinuousLinearMap.id_apply] at hz
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hz
  · change (J (x t) : Ω → ℝ) =ᵐ[P] X t
    rw [hJ t]
    exact (hL t).coeFn_toLp

/-- The isometry sends every element of the span to a centered Gaussian variable. -/
private theorem hasGaussianLaw_of_mem_span (hX : IsGaussianProcess X P) (h0 : ∀ t, ∫ ω, X t ω ∂P = 0)
    (J : E →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : ∀ t, J (x t) =ᵐ[P] X t) {z : E} (hz : z ∈ Submodule.span ℝ (Set.range x)) :
    HasGaussianLaw (fun ω ↦ J z ω) P ∧ ∫ ω, J z ω ∂P = 0 := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
  have h1 : J (c.sum fun i a ↦ a • x i) = ∑ i ∈ c.support, c i • J (x i) := by simp [Finsupp.sum]
  have h2 : ∀ᵐ ω ∂P, ∀ i ∈ c.support, (c i • J (x i) : Lp ℝ 2 P) ω = c i * X i ω := by
    refine (ae_ball_iff c.support.countable_toSet).2 fun i _ ↦ ?_
    filter_upwards [Lp.coeFn_smul (c i) (J (x i)), hJ i] with ω h3 h4
    rw [h3, Pi.smul_apply, h4, smul_eq_mul]
  have h5 : (fun ω ↦ ∑ i ∈ c.support, c i * X i ω) =ᵐ[P] fun ω ↦ J (c.sum fun i a ↦ a • x i) ω := by
    rw [h1]
    filter_upwards [Lp.coeFn_finsetSum c.support fun i ↦ c i • J (x i), h2] with ω h3 h4
    rw [h3, Finset.sum_apply]
    exact (Finset.sum_congr rfl h4).symm
  refine ⟨((hX.smul (⇑c)).hasGaussianLaw_fun_sum (I := c.support)).congr h5, ?_⟩
  rw [← integral_congr_ae h5, integral_finsetSum _ fun i _ ↦ (hX.hasGaussianLaw_eval i).integrable.const_mul (c i)]
  simp [integral_const_mul, h0]

/-- The isometry sends every element of the space to a centered Gaussian variable. -/
private theorem hasGaussianLaw_isometry (hX : IsGaussianProcess X P) (h0 : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hd : (Submodule.span ℝ (Set.range x)).topologicalClosure = ⊤)
    (J : E →ₗᵢ[ℝ] Lp ℝ 2 P) (hJ : ∀ t, J (x t) =ᵐ[P] X t) (z : E) :
    HasGaussianLaw (fun ω ↦ J z ω) P ∧ ∫ ω, J z ω ∂P = 0 := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hz : z ∈ closure (Submodule.span ℝ (Set.range x) : Set E) := by
    rw [← Submodule.topologicalClosure_coe, hd]
    exact Submodule.mem_top
  exact closure_minimal (fun y hy ↦ hasGaussianLaw_of_mem_span hX h0 J hJ hy) ((closed P).preimage J.continuous) hz

/-- An isometry into `L²` with centered Gaussian values defines an isonormal process. -/
private theorem isIsonormal_isometry [IsProbabilityMeasure P] (J : E →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : ∀ z, HasGaussianLaw (fun ω ↦ J z ω) P ∧ ∫ ω, J z ω ∂P = 0) : IsIsonormal (fun z ω ↦ J z ω) P where
  isGaussianProcess := by
    refine Kallenberg.isGaussianProcess_iff_linearCombination.2 fun n t c ↦ ?_
    refine (hJ (∑ i, c i • t i)).1.congr ?_
    have h1 : J (∑ i, c i • t i) = ∑ i, c i • J (t i) := by simp
    rw [h1]
    have h2 : ∀ᵐ ω ∂P, ∀ i, (c i • J (t i) : Lp ℝ 2 P) ω = c i * J (t i) ω :=
      ae_all_iff.2 fun i ↦ Lp.coeFn_smul (c i) (J (t i))
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ c i • J (t i), h2] with ω h3 h4
    rw [h3, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ h4 i
  integral_eval z := (hJ z).2
  covariance_eval y z := by
    change cov[J y, J z; P] = _
    rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), (hJ y).2, zero_mul, sub_zero, ← J.inner_map_map, L2.inner_def]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp [mul_comm]

/-- A centered Gaussian process whose covariance is the Gram matrix of a family `x` with a dense
span is, up to null sets for each index, the restriction to `x` of an isonormal process with
measurable coordinates, on the same probability space. -/
theorem realize {T : Type w} {Ω : Type u} {E : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) (x : T → E)
    (hd : (Submodule.span ℝ (Set.range x)).topologicalClosure = ⊤)
    (hg : ∀ s t, cov[X s, X t; P] = inner ℝ (x s) (x t)) :
    ∃ Z : E → Ω → ℝ, IsIsonormal Z P ∧ (∀ z, Measurable (Z z)) ∧ ∀ t, Z (x t) =ᵐ[P] X t := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨J, hJ⟩ := exists_isometry hX h0 hd hg
  exact ⟨fun z ω ↦ J z ω, isIsonormal_isometry J (hasGaussianLaw_isometry hX h0 hd J hJ),
    fun z ↦ (Lp.stronglyMeasurable (J z)).measurable, hJ⟩

end Realization

end Kallenberg.Internal.WienerChaos.GaussianClosure
