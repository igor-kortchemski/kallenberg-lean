/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianDynamics
public import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
public import Kallenberg.Internal.MalliavinCalculus.GeneratorDomain
import Kallenberg.BrownianCalculus.DefinitionChecks
import Kallenberg.Internal.BrownianCalculus.BrownianBridgeApproximation
import Kallenberg.Brownian.GaussianProcesses
import Kallenberg.Internal.WienerChaos.GramLift
import Kallenberg.Internal.WienerChaos.ProcessVersions
import Kallenberg.Internal.WienerChaos.PureSpan
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Auxiliary results: Completion of isonormal input and graph transport

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GeneratorCalculus`.

An isonormal process on a real inner product space extends to an isonormal process on the completion
of this space. The graph of the Ornstein--Uhlenbeck generator is the same for both processes, and
the graph of the Malliavin derivative is transported by the embedding into the completion. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace UniformSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

/-! ### The extended process -/

/-- The classes of the coordinates of an isonormal process extend to an isometry from the completion
into `L²`. -/
private theorem exists_isometry_completion (hζ : IsIsonormal ζ P) :
    ∃ J : Completion H →ₗᵢ[ℝ] Lp ℝ 2 P, ∀ h : H, J (h : Completion H) =ᵐ[P] ζ h := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hL (h : H) : MemLp (ζ h) 2 P := (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp_two
  obtain ⟨J, hJ, hn⟩ := Kallenberg.Internal.WienerChaos.GramLift.extend (fun h : H ↦ (h : Completion H))
    (fun h ↦ (hL h).toLp (ζ h)) (ContinuousLinearMap.id ℝ (Completion H)) 1 zero_le_one
    (by
      refine Submodule.dense_iff_topologicalClosure_eq_top.mp ?_
      exact Completion.denseRange_coe.mono Submodule.subset_span)
    (fun h k ↦ by
      rw [one_mul, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, Completion.inner_coe,
        ← hζ.covariance_eval h k, covariance_eq_sub (hL h) (hL k), hζ.integral_eval h, zero_mul, sub_zero, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hL h).coeFn_toLp, (hL k).coeFn_toLp] with ω h1 h2
      simp [h1, h2, mul_comm])
  refine ⟨{ J.toLinearMap with
    norm_map' := fun z ↦ ?_ }, fun h ↦ ?_⟩
  · have hz := hn z
    rw [one_mul, ContinuousLinearMap.id_apply] at hz
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hz
  · change (J (h : Completion H) : Ω → ℝ) =ᵐ[P] ζ h
    rw [hJ h]
    exact (hL h).coeFn_toLp

/-- Every element of the range of the extended isometry is centered Gaussian. -/
private theorem hasGaussianLaw_isometry (hζ : IsIsonormal ζ P) (J : Completion H →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : ∀ h : H, J (h : Completion H) =ᵐ[P] ζ h) (z : Completion H) :
    HasGaussianLaw (J z) P ∧ ∫ ω, J z ω ∂P = 0 := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨x, hx, hxz⟩ := mem_closure_iff_seq_limit.1 (Completion.denseRange_coe z)
  choose h hh using hx
  have hlim : Tendsto (fun n ↦ J (x n)) atTop (𝓝 (J z)) := (J.continuous.tendsto z).comp hxz
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hx' (n : ℕ) : J (x n) =ᵐ[P] ζ (h n) := by
    rw [← hh n]
    exact hJ (h n)
  have hvar (n : ℕ) : Var[J (x n); P] = ‖x n‖ ^ 2 := by
    rw [variance_congr (hx' n), ← covariance_self (hζ.isGaussianProcess.hasGaussianLaw_eval (h n)).aemeasurable,
      hζ.covariance_eval, real_inner_self_eq_norm_sq, ← hh n, Completion.norm_coe]
  obtain ⟨C, hC⟩ := (hxz.norm.pow 2).bddAbove_range
  have hres := Kallenberg.Internal.BrownianCalculus.hasGaussianLaw_of_tendsto_ae_of_bounded_variance (P := P)
    (X := fun n ↦ J (x (ns n))) (Y := J z)
    (fun n ↦ (hζ.isGaussianProcess.hasGaussianLaw_eval _).congr (hx' (ns n)).symm)
    (fun n ↦ (integral_congr_ae (hx' (ns n))).trans (hζ.integral_eval _)) hns
    ⟨C, fun n ↦ (hvar (ns n)).trans_le (hC ⟨ns n, rfl⟩)⟩
  exact ⟨hres.1, hres.2.1⟩

/-- The representatives of the range of the extended isometry form an isonormal process on the
completion. -/
private theorem isIsonormal_isometry (hζ : IsIsonormal ζ P) (J : Completion H →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : ∀ h : H, J (h : Completion H) =ᵐ[P] ζ h) : IsIsonormal (fun z ω ↦ J z ω) P where
  isGaussianProcess := by
    have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
    refine Kallenberg.isGaussianProcess_iff_linearCombination.2 fun n t c ↦ ?_
    refine (hasGaussianLaw_isometry hζ J hJ (∑ i, c i • t i)).1.congr ?_
    have h1 : J (∑ i, c i • t i) = ∑ i, c i • J (t i) := by simp
    rw [h1]
    have h2 : ∀ᵐ ω ∂P, ∀ i, (c i • J (t i) : Lp ℝ 2 P) ω = c i * J (t i) ω :=
      ae_all_iff.2 fun i ↦ Lp.coeFn_smul (c i) (J (t i))
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ c i • J (t i), h2] with ω h3 h4
    rw [h3, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ h4 i
  integral_eval z := (hasGaussianLaw_isometry hζ J hJ z).2
  covariance_eval y z := by
    have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
    change cov[J y, J z; P] = _
    rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), (hasGaussianLaw_isometry hζ J hJ y).2, zero_mul, sub_zero,
      ← J.inner_map_map, L2.inner_def]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp [mul_comm]

/-! ### The generated field -/

/-- Measurability up to null sets is the same for the σ-field of the process and for that of its
extension. -/
private theorem aestronglyMeasurable_extension_iff (J : Completion H →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : ∀ h : H, J (h : Completion H) =ᵐ[P] ζ h) {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : Ω → E} :
    AEStronglyMeasurable[processMeasurableSpace ζ] f P ↔
      AEStronglyMeasurable[processMeasurableSpace fun (z : Completion H) ω ↦ J z ω] f P := by
  constructor
  · intro hf
    have h1 := (CoordinateVersions.small (Z := fun (h : H) ω ↦ J (h : Completion H) ω) fun h ↦ (hJ h).symm).1 hf
    refine h1.mono ?_
    exact iSup_le fun h ↦ le_iSup (fun z : Completion H ↦ MeasurableSpace.comap (fun ω ↦ J z ω) inferInstance) (h : Completion H)
  · intro hf
    have hmem (z : Completion H) : J z ∈ lpMeas ℝ ℝ (processMeasurableSpace ζ) 2 P := by
      refine Completion.induction_on z ?_ fun h ↦ ?_
      · exact (Kallenberg.Internal.WienerChaos.ProcessVersions.closed (processMeasurableSpace ζ) P).preimage J.continuous
      · rw [mem_lpMeas_iff_aestronglyMeasurable]
        have hh : Measurable[processMeasurableSpace ζ] (ζ h) :=
          measurable_iff_comap_le.2 (le_iSup (fun k : H ↦ MeasurableSpace.comap (ζ k) inferInstance) h)
        exact (hh.stronglyMeasurable.aestronglyMeasurable).congr (hJ h).symm
    choose Y hY hYe using fun z ↦ mem_lpMeas_iff_aestronglyMeasurable.1 (hmem z)
    have h1 := (CoordinateVersions.small (Z := Y) hYe).1 hf
    exact h1.mono (iSup_le fun z ↦ (hY z).measurable.comap_le)

/-! ### The generator -/

section Generator

variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {Z : K → Ω → ℝ}

/-- If the multiple integrals of one process belong to the chaoses of the same order of another one,
the chaos projections agree on the variables generated by the first process. -/
private theorem chaosProjection_eq (hζ : IsIsonormal ζ P) (hz : IsIsonormal Z P)
    (hc : ∀ n (f : HilbertTensorPower H n), hζ.multipleWienerItoIntegral n f ∈ (homogeneousChaos hz n).toSubmodule)
    (n : ℕ) (x : IsonormalL2 ζ P) :
    chaosProjection hζ n (x : Lp ℝ 2 P) = chaosProjection hz n (x : Lp ℝ 2 P) := by
  have hterm (k : ℕ) : chaosProjection hz n (chaosProjection hζ k (x : Lp ℝ 2 P)) =
      if k = n then chaosProjection hζ k (x : Lp ℝ 2 P) else 0 := by
    have hmem : isonormalChaosProjection hζ k x ∈ isonormalHomogeneousChaos hζ k := (SpectralPieces.parts hζ x).1 k
    obtain ⟨f, hf⟩ := (Kallenberg.mem_isonormalHomogeneousChaos_iff hζ k _).1 hmem
    rw [SpectralPieces.coe] at hf
    obtain ⟨g, hg⟩ := (AmbientProjection.range_iff hz k _).1 (hc k f)
    rw [hf, hg]
    exact AmbientProjection.action hz n k g
  have h1 := (AmbientProjection.series hζ x).mapL (chaosProjection hz n)
  simp only [hterm] at h1
  have h2 := hasSum_single (f := fun k ↦ if k = n then chaosProjection hζ k (x : Lp ℝ 2 P) else 0) n
    fun k hk ↦ ite_eq_right hk
  simp only [ite_true] at h2
  exact h2.unique h1

/-- Transport of the graph of the generator between two processes with the same chaos projections.
-/
private theorem hasGenerator_of_chaosProjection_eq (hζ : IsIsonormal ζ P) (hz : IsIsonormal Z P)
    (hm : ∀ x : IsonormalL2 ζ P, (x : Lp ℝ 2 P) ∈ GaussianLp Z ℝ 2 P)
    (hp : ∀ n (x : IsonormalL2 ζ P), chaosProjection hζ n (x : Lp ℝ 2 P) = chaosProjection hz n (x : Lp ℝ 2 P))
    {x y : Ω → ℝ} (h : HasOrnsteinUhlenbeckGenerator hζ x y) : HasOrnsteinUhlenbeckGenerator hz x y := by
  obtain ⟨X, Y, hX, hY, hXY⟩ := h
  refine ⟨⟨X, hm X⟩, ⟨Y, hm Y⟩, hX, hY, (GeneratorDomain.graph hz _ _).2 fun n ↦ Subtype.ext ?_⟩
  have h1 := congrArg (Subtype.val) ((GeneratorDomain.graph hζ X Y).1 hXY n)
  rw [Submodule.coe_smul, SpectralPieces.coe, SpectralPieces.coe] at h1 ⊢
  rw [← hp n X, ← hp n Y]
  exact h1

end Generator

/-- The multiple integrals of a process are multiple integrals of the same order of every isonormal
extension to the completion. -/
private theorem multipleIntegral_mem_homogeneousChaos {Z : Completion H → Ω → ℝ} (hζ : IsIsonormal ζ P) (hz : IsIsonormal Z P)
    (hZ : ∀ h : H, Z h =ᵐ[P] ζ h) (n : ℕ) (f : HilbertTensorPower H n) :
    hζ.multipleWienerItoIntegral n f ∈ (homogeneousChaos hz n).toSubmodule := by
  refine Kallenberg.Internal.WienerChaos.PureSpan.induction
    (C := fun f ↦ hζ.multipleWienerItoIntegral n f ∈ (homogeneousChaos hz n).toSubmodule) ?_ ?_ ?_ ?_ ?_ f
  · exact (homogeneousChaos hz n).isClosed.preimage (hζ.multipleWienerItoIntegral n).continuous
  · intro h
    refine (AmbientProjection.range_iff hz n _).2 ⟨pureTensor fun i ↦ (h i : Completion H), Lp.ext ?_⟩
    filter_upwards [hζ.multipleWienerItoIntegral_pureTensor_wickProduct n h,
      hz.multipleWienerItoIntegral_pureTensor_wickProduct n fun i ↦ (h i : Completion H),
      ae_all_iff.2 fun i ↦ hZ (h i)] with ω h1 h2 h3
    rw [h1, h2]
    simp only [wickProduct, h3, Completion.inner_coe]
  · rw [map_zero]
    exact zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro c x hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-! ### The derivative -/

/-- A smooth cylinder of the process, with its derivative, is almost surely equal to a smooth
cylinder of the extension, with the embedded derivative. -/
private theorem exists_smoothCylinderDerivative_extension {Z : Completion H → Ω → ℝ} (hZ : ∀ h : H, Z h =ᵐ[P] ζ h)
    {x : Ω → ℝ} {U : Ω → H} (h : IsSmoothCylinderDerivative ζ x U) :
    ∃ (x' : Ω → ℝ) (U' : Ω → Completion H), IsSmoothCylinderDerivative Z x' U' ∧ x' =ᵐ[P] x ∧
      U' =ᵐ[P] fun ω ↦ (U ω : Completion H) := by
  obtain ⟨n, a, f, hf, hb, rfl, rfl⟩ := h
  have ha : ∀ᵐ ω ∂P, ∀ i, Z (a i) ω = ζ (a i) ω := ae_all_iff.2 fun i ↦ hZ (a i)
  refine ⟨_, _, ⟨n, fun i ↦ (a i : Completion H), f, hf, hb, rfl, rfl⟩, ?_, ?_⟩
  · filter_upwards [ha] with ω hω
    simp only [hω]
  · filter_upwards [ha] with ω hω
    simp only [hω]
    change _ = Completion.toComplₗᵢ (𝕜 := ℝ) (∑ i, partialDeriv i f (fun j ↦ ζ (a j) ω) • a i)
    simp only [map_sum, map_smul, Completion.coe_toComplₗᵢ]

omit [InnerProductSpace ℝ H] in
/-- The embedding into the completion preserves the `Lᵖ` seminorm, also for functions that are not
measurable. -/
private theorem eLpNorm_coe_completion (p : ℝ≥0∞) (V : Ω → H) :
    eLpNorm (fun ω ↦ (V ω : Completion H)) p P = eLpNorm V p P := by
  have hiff : AEStronglyMeasurable (fun ω ↦ (V ω : Completion H)) P ↔ AEStronglyMeasurable V P :=
    Completion.coe_isometry.isEmbedding.aestronglyMeasurable_comp_iff
  by_cases hV : AEStronglyMeasurable V P
  · exact eLpNorm_congr_norm_ae (hiff.2 hV) hV (.of_forall fun ω ↦ Completion.norm_coe (V ω))
  · rw [eLpNorm_of_not_aestronglyMeasurable hV, eLpNorm_of_not_aestronglyMeasurable (mt hiff.1 hV)]

/-- Transport of the graph of the Malliavin derivative to an extension with the same generated field
up to null sets. -/
private theorem hasMalliavinDerivative_extension {Z : Completion H → Ω → ℝ} (hZ : ∀ h : H, Z h =ᵐ[P] ζ h)
    (hm : ∀ {E : Type v} [NormedAddCommGroup E] [CompleteSpace E] {f : Ω → E},
      AEStronglyMeasurable[processMeasurableSpace ζ] f P → AEStronglyMeasurable[processMeasurableSpace Z] f P)
    (hm' : ∀ {f : Ω → ℝ},
      AEStronglyMeasurable[processMeasurableSpace ζ] f P → AEStronglyMeasurable[processMeasurableSpace Z] f P)
    {p : ℝ≥0∞} {x : Ω → ℝ} {U : Ω → H} (hx : HasMalliavinDerivative ζ P p x U) :
    HasMalliavinDerivative Z P p x (fun ω ↦ (U ω : Completion H)) := by
  obtain ⟨hxm, hUm, xs, Us, hs, hxs, hUs⟩ := hx
  choose ys Vs hys hy hV using fun n ↦ exists_smoothCylinderDerivative_extension (P := P) hZ (hs n)
  have hc : Continuous fun h : H ↦ (h : Completion H) := Completion.continuous_coe H
  refine ⟨⟨hxm.1, hm' hxm.2⟩, ⟨?_, hm (hc.comp_aestronglyMeasurable hUm.2)⟩, ys, Vs, hys, ?_, ?_⟩
  · exact (eLpNorm_coe_completion p U).trans_lt hUm.1
  · refine hxs.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [hy n] with ω hω
    rw [hω]
  · refine hUs.congr fun n ↦ (eLpNorm_coe_completion p _).symm.trans (eLpNorm_congr_ae ?_)
    filter_upwards [hV n] with ω hω
    rw [hω, Completion.coe_sub]

/-- An isonormal process on a real inner product space extends, up to null sets, to an isonormal
process with measurable coordinates on the completion of the space. Both processes have the same
Ornstein--Uhlenbeck generator, and the embedding into the completion sends the Malliavin derivatives
for the first process to Malliavin derivatives for the second one. -/
theorem HilbertCompletion.extend (hζ : IsIsonormal ζ P) :
    ∃ (Z : Completion H → Ω → ℝ) (hz : IsIsonormal Z P), (∀ k, Measurable (Z k)) ∧ (∀ h : H, Z h =ᵐ[P] ζ h) ∧
      (∀ x y : Ω → ℝ, HasOrnsteinUhlenbeckGenerator hζ x y ↔ HasOrnsteinUhlenbeckGenerator hz x y) ∧
      ∀ (p : ℝ≥0∞) (x : Ω → ℝ) (U : Ω → H), HasMalliavinDerivative ζ P p x U →
        HasMalliavinDerivative Z P p x (fun ω ↦ (U ω : Completion H)) := by
  obtain ⟨J, hJ⟩ := exists_isometry_completion hζ
  have hz := isIsonormal_isometry hζ J hJ
  have hc := multipleIntegral_mem_homogeneousChaos hζ hz hJ
  have hm (x : Lp ℝ 2 P) : x ∈ GaussianLp ζ ℝ 2 P ↔ x ∈ GaussianLp (fun (z : Completion H) ω ↦ J z ω) ℝ 2 P := by
    rw [mem_lpMeas_iff_aestronglyMeasurable, mem_lpMeas_iff_aestronglyMeasurable]
    exact aestronglyMeasurable_extension_iff J hJ
  refine ⟨fun z ω ↦ J z ω, hz, fun z ↦ (Lp.stronglyMeasurable (J z)).measurable, hJ, fun x y ↦ ⟨?_, ?_⟩, ?_⟩
  · exact hasGenerator_of_chaosProjection_eq hζ hz (fun x ↦ (hm x).1 x.2) (chaosProjection_eq hζ hz hc)
  · exact hasGenerator_of_chaosProjection_eq hz hζ (fun x ↦ (hm x).2 x.2)
      fun n x ↦ (chaosProjection_eq hζ hz hc n ⟨x, (hm x).2 x.2⟩).symm
  · intro p x U hx
    exact hasMalliavinDerivative_extension hJ (aestronglyMeasurable_extension_iff J hJ).1
      (aestronglyMeasurable_extension_iff J hJ).1 hx

end

end Kallenberg.Internal.MalliavinCalculus
