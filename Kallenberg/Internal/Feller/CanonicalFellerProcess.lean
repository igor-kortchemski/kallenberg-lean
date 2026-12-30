/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.CanonicalFellerLaws
public import Kallenberg.Internal.Feller.ResolventSupermartingale
public import Kallenberg.Internal.Feller.SemigroupContinuityEquations
public import Kallenberg.Internal.Feller.FellerPathChecks
public import Kallenberg.Internal.Feller.ConservativeKernelChecks

/-! # Auxiliary results

The canonical process is Feller for the right-continuous filtration; uniform killing.

Lemmas for the proofs of the statements of `Kallenberg.Feller.Regularization`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

section RightContinuous

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {X : ℝ≥0 → Ω → OnePoint S}

/-- For a Feller process with right-continuous paths, the formula
`E[f(X t); A] = E[T (t - s) f (X s); A]` holds for all events `A` of the right-continuous filtration
at time `s < t`. -/
theorem setIntegral_toOnePoint_rightCont (hX : IsFellerProcess T X 𝓕 P)
    (hr : ∀ ω, IsRightContinuous fun t ↦ X t ω) {s t : ℝ≥0} (hst : s < t) (f : C₀(S, ℝ)) {A : Set Ω}
    (hA : MeasurableSet[𝓕.rightCont s] A) :
    ∫ ω in A, f.toOnePoint (X t ω) ∂P = ∫ ω in A, (T (t - s) f).toOnePoint (X s ω) ∂P := by
  have hT := hX.isFellerSemigroup
  obtain ⟨μ, hμ, hk⟩ := hX.exists_kernels
  have hm (r : ℝ≥0) : Measurable (X r) := (hk.adapted r).mono (𝓕.le r) le_rfl
  have hne : (𝓝[>] s).NeBot := nhdsGT_neBot_of_exists_gt ⟨t, hst⟩
  have hA' (r : ℝ≥0) (hsr : s < r) : MeasurableSet[𝓕 r] A := by
    rw [Filtration.rightCont_eq] at hA
    exact (iInf₂_le r hsr : (⨅ j > s, 𝓕 j) ≤ 𝓕 r) A hA
  have hint : Integrable (fun ω ↦ f.toOnePoint (X t ω)) P :=
    Integrable.of_bound (f.toOnePoint.continuous.measurable.comp (hm t)).aestronglyMeasurable ‖f.toOnePoint‖
      (ae_of_all _ fun ω ↦ f.toOnePoint.norm_coe_le_norm (X t ω))
  have heq : ∀ᶠ r in 𝓝[>] s, ∫ ω in A, (T (t - r) f).toOnePoint (X r ω) ∂P = ∫ ω in A, f.toOnePoint (X t ω) ∂P := by
    filter_upwards [Ioo_mem_nhdsGT hst] with r hrs
    rw [← setIntegral_condExp (𝓕.le r) hint (hA' r hrs.1)]
    exact setIntegral_congr_ae (𝓕.le r A (hA' r hrs.1))
      ((condExp_toOnePoint_ae_eq hX hrs.2.le f).mono fun ω hω _ ↦ hω.symm)
  have hsem : Tendsto (fun r ↦ (T (t - r) f).toOnePoint) (𝓝[>] s) (𝓝 (T (t - s) f).toOnePoint) := by
    have h1 : Tendsto (fun r : ℝ≥0 ↦ t - r) (𝓝[>] s) (𝓝 (t - s)) :=
      ((continuous_const.sub continuous_id).tendsto s).mono_left nhdsWithin_le_nhds
    exact (isometry_toOnePoint.continuous.tendsto _).comp (tendsto_apply_of_tendsto hT h1 tendsto_const_nhds)
  have hlim : Tendsto (fun r ↦ ∫ ω in A, (T (t - r) f).toOnePoint (X r ω) ∂P) (𝓝[>] s)
      (𝓝 (∫ ω in A, (T (t - s) f).toOnePoint (X s ω) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖) (Eventually.of_forall fun r ↦ ?_)
      (Eventually.of_forall fun r ↦ ae_of_all _ fun ω ↦ ?_) (integrable_const _) (ae_of_all _ fun ω ↦ ?_)
    · exact ((T (t - r) f).toOnePoint.continuous.measurable.comp (hm r)).aestronglyMeasurable
    · induction X r ω using OnePoint.rec with
      | infty => simp
      | coe x => exact abs_semigroup_apply_le hT f (t - r) x
    · exact (continuous_eval.tendsto ((T (t - s) f).toOnePoint, X s ω)).comp (hsem.prodMk_nhds (hr ω s))
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)) hlim

/-- Step for `isFellerProcess_canonical`: a Feller process for a filtration, with right-continuous
paths, is a Feller process for the associated right-continuous filtration. -/
theorem isFellerProcess_rightCont (hX : IsFellerProcess T X 𝓕 P)
    (hr : ∀ ω, IsRightContinuous fun t ↦ X t ω) : IsFellerProcess T X 𝓕.rightCont P := by
  obtain ⟨μ, hμ, hk⟩ := hX.exists_kernels
  have hm (r : ℝ≥0) : Measurable (X r) := (hk.adapted r).mono (𝓕.le r) le_rfl
  have had (r : ℝ≥0) : Measurable[𝓕.rightCont r] (X r) := (hk.adapted r).mono (𝓕.le_rightCont r) le_rfl
  refine ⟨hX.isFellerSemigroup, μ, hμ, had, hk.isMarkovKernel, fun s t hst ↦ ?_⟩
  have hM : IsMarkovKernel (μ (t - s)) := hk.isMarkovKernel hst
  refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (𝓕.rightCont.le s) (had s) (hm t) (μ (t - s))).2 fun A hA ↦ ?_
  rcases hst.eq_or_lt with rfl | hlt
  · rw [tsub_self, hμ.isTransitionSemigroup.zero, Measure.id_comp]
  refine ext_of_forall_integral_toOnePoint_of_isFiniteMeasure ?_ fun f ↦ ?_
  · rw [Measure.comp_apply_univ, Measure.map_apply (hm t) .univ, Measure.map_apply (hm s) .univ, Set.preimage_univ,
      Set.preimage_univ]
  have hint : Integrable f.toOnePoint
      ((μ (t - s) ∘ₖ Kernel.const Unit ((P.restrict A).map (X s))) ()) := by
    have hfin : IsFiniteMeasure ((μ (t - s) ∘ₖ Kernel.const Unit ((P.restrict A).map (X s))) ()) := by
      change IsFiniteMeasure (μ (t - s) ∘ₘ (P.restrict A).map (X s))
      infer_instance
    exact Integrable.of_bound f.toOnePoint.continuous.measurable.aestronglyMeasurable ‖f.toOnePoint‖
      (ae_of_all _ f.toOnePoint.norm_coe_le_norm)
  have hcomp : ∫ y, f.toOnePoint y ∂(μ (t - s) ∘ₘ (P.restrict A).map (X s)) =
      ∫ z, ∫ y, f.toOnePoint y ∂μ (t - s) z ∂(P.restrict A).map (X s) := by
    simpa only [Kernel.comp_apply, Kernel.const_apply] using Kernel.integral_comp hint
  rw [hcomp, integral_map (hm t).aemeasurable f.toOnePoint.continuous.measurable.aestronglyMeasurable,
    setIntegral_toOnePoint_rightCont hX hr hlt f hA]
  simp only [← toOnePoint_apply_eq_integral hμ]
  exact (integral_map (hm s).aemeasurable (T (t - s) f).toOnePoint.continuous.measurable.aestronglyMeasurable).symm

end RightContinuous

/-- The evaluations are measurable on the canonical space. -/
theorem measurable_fellerPath_eval {S : Type*} [TopologicalSpace S] [MeasurableSpace (OnePoint S)] (t : ℝ≥0) :
    Measurable fun x : FellerPath S ↦ x.1 t :=
  (measurable_pi_apply t).comp measurable_subtype_coe

/-- [kallenberg2021], after Theorem 17.15: for every initial law `ν` on `S ∪ {∞}`, `P_ν` is a
probability measure, and under `P_ν` the canonical process has initial law `ν` and is a Feller
process with semigroup `T`. The Markov property holds for the right-continuous filtration, hence
also for the one generated by the process. -/
theorem isFellerProcess_canonical (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.bind Q) ∧ (ν.bind Q).map (fun x ↦ x.1 0) = ν ∧
      IsFellerProcess T (fun t (x : FellerPath S) ↦ x.1 t) (fellerFiltration S) (ν.bind Q) := by
  obtain ⟨μ, hμ, -⟩ := hQ.exists_kernels
  have hlaw := isPathLaw_bind_map_val hQ hμ ν
  have hP : IsProbabilityMeasure (ν.bind Q) := by
    have h := hlaw.isProbabilityMeasure
    exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1 h
  refine ⟨hP, ?_, ?_⟩
  · have h := hlaw.map_bot
    rw [Measure.map_map (measurable_pi_apply ⊥) measurable_subtype_coe] at h
    exact h
  · have hk := Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map (P := ν.bind Q)
      (X := fun t (x : FellerPath S) ↦ x.1 t) measurable_fellerPath_eval hlaw.hasTransitionKernels
    exact isFellerProcess_rightCont ⟨hQ.isFellerSemigroup, μ, hμ, hk⟩ fun x ↦ x.2.isCadlag.isRightContinuous

/-- Under the canonical law `P_x`, the law of the process at time `t` is `μ_t(x, ·)`, for any
kernels representing the semigroup. -/
theorem map_eval_eq_kernel (hQ : IsFellerFamily T Q) {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} (hμ : HasFellerKernels T μ)
    (x : OnePoint S) (t : ℝ≥0) : (Q x).map (fun y ↦ y.1 t) = μ t x := by
  have hlaw := isPathLaw_map_val hQ hμ x
  have hprob := hlaw.isProbabilityMeasure
  have hk := hlaw.hasTransitionKernels
  have hM : IsMarkovKernel (μ (t - 0)) := hk.isMarkovKernel zero_le
  have h := (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (Filtration.piLE.le 0) (hk.adapted 0)
    (measurable_pi_apply t) (μ (t - 0))).1 (hk.condProb zero_le) Set.univ MeasurableSet.univ
  have h0 : ((Q x).map Subtype.val).map (fun w : ℝ≥0 → OnePoint S ↦ w 0) = Measure.dirac x := hlaw.map_bot
  rw [Measure.restrict_univ, h0, Measure.dirac_bind (μ (t - 0)).measurable, tsub_zero,
    Measure.map_map (measurable_pi_apply t) measurable_subtype_coe] at h
  exact h

/-- Check of `IsFellerFamily`: for uniform killing at rate `c`, the process started from `x ∈ S`
stays at `x`, and is killed at an exponential time of rate `c`. -/
theorem isFellerFamily_uniformKilling {c : ℝ≥0} (hQ : IsFellerFamily (uniformKilling S c) Q) (x : S) (t : ℝ≥0) :
    (∀ᵐ y ∂Q x, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < terminalTime y.1 → y.1 s = (x : OnePoint S)) ∧
      Q x {y | (t : WithTop ℝ≥0) < terminalTime y.1} = ENNReal.ofReal (Real.exp (-(c * t))) := by
  obtain ⟨μ, hμ, -⟩ := hQ.exists_kernels
  have hform := ((hasFellerKernels_uniformKilling_iff c).2 μ).1 hμ
  have hinf : MeasurableSet ({OnePoint.infty}ᶜ : Set (OnePoint S)) := (measurableSet_singleton _).compl
  constructor
  · obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    let F : Set (OnePoint S) := {(x : OnePoint S), OnePoint.infty}
    have hF : IsClosed F := (Set.toFinite F).isClosed
    have h1 (s : ℝ≥0) : ∀ᵐ y ∂Q x, y.1 s ∈ F := by
      refine ae_of_ae_map (measurable_fellerPath_eval s).aemeasurable (p := fun z ↦ z ∈ F) ?_
      rw [map_eval_eq_kernel hQ hμ x s, hform, ae_iff]
      change (_ : Measure (OnePoint S)) Fᶜ = 0
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hF.measurableSet.compl,
        Measure.dirac_apply' _ hF.measurableSet.compl]
      simp [F]
    filter_upwards [(ae_ball_iff hDc).2 fun s _ ↦ h1 s] with y hy s hs
    have hfreq : ∃ᶠ r in 𝓝[>] s, y.1 r ∈ F := by
      refine frequently_iff.2 fun {U} hU ↦ ?_
      obtain ⟨u, hu, hUu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one s)).1 hU
      obtain ⟨r, hrD, hr⟩ := hDd.exists_between hu
      exact ⟨r, hUu hr, hy r hrD⟩
    have hmem : y.1 s ∈ F := hF.mem_of_frequently_of_tendsto hfreq (y.2.isCadlag.isRightContinuous s)
    exact hmem.resolve_right fun h ↦ not_le_of_gt hs ((eq_infty_iff_terminalTime_le y s).1.1 h)
  · have hset : {y : FellerPath S | (t : WithTop ℝ≥0) < terminalTime y.1} =
        (fun y : FellerPath S ↦ y.1 t) ⁻¹' {OnePoint.infty}ᶜ := by
      ext y
      exact not_le.symm.trans (not_congr (eq_infty_iff_terminalTime_le y t).1.symm)
    rw [hset, ← Measure.map_apply (measurable_fellerPath_eval t) hinf, map_eval_eq_kernel hQ hμ x t, hform]
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hinf, Measure.dirac_apply' _ hinf]
    simp

end Kallenberg.Internal.Feller
