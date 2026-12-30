/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Internal.FunctionalConvergence.CanonicalPaths
import Kallenberg.LimitTheorems.StrongLaws
import Kallenberg.Internal.LimitTheorems.WeakConvergence
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.Feller.Generator
import Kallenberg.Internal.Feller.GoodPath
import Kallenberg.Internal.Feller.CanonicalFellerProcess
import Kallenberg.Internal.Feller.ZeroAtInfty
import Kallenberg.Feller.QuasiLeft
import Kallenberg.Feller.Regularization
import Kallenberg.FunctionalConvergence.PathSpaceChecks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Auxiliary results: Varying times and deterministic starting points

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.FellerProcessLimits`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v w

namespace Kallenberg.Internal.FunctionalConvergence

/-- The left limit of a càdlàg path at a fixed time is measurable. -/
private lemma measurable_leftLim_path {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    Measurable fun x : CadlagMap ℝ≥0 E ↦ Function.leftLim x t := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h : (fun x : CadlagMap ℝ≥0 E ↦ Function.leftLim x 0) = fun x ↦ x 0 := by
      funext x
      exact leftLim_eq_of_isBot (f := (x : ℝ≥0 → E)) (a := (0 : ℝ≥0)) fun _ ↦ bot_le
    rw [h]
    exact Kallenberg.measurable_cadlagMap_iff.1 measurable_id 0
  · obtain ⟨s, -, hs, hlim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 ht)
    refine measurable_of_tendsto_metrizable (fun n ↦ Kallenberg.measurable_cadlagMap_iff.1 measurable_id (s n)) (tendsto_pi_nhds.2 fun x ↦ ?_)
    exact (x.isCadlag.tendsto_nhdsLT_leftLim t).comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n ↦ (hs n).2⟩)

/-- If increasing bijections converge to the identity, their inverses at times `r n → t` converge to
`t`. -/
private lemma tendsto_symm_apply {φ : ℕ → ℝ≥0 ≃o ℝ≥0} (hφ : ∀ s, Tendsto (fun n ↦ φ n s) atTop (𝓝 s)) {r : ℕ → ℝ≥0}
    {t : ℝ≥0} (hr : Tendsto r atTop (𝓝 t)) : Tendsto (fun n ↦ (φ n).symm (r n)) atTop (𝓝 t) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [(hφ a).eventually_lt hr ha] with n hn
    exact (φ n).lt_symm_apply.2 hn
  · filter_upwards [hr.eventually_lt (hφ a) ha] with n hn
    exact (φ n).symm_apply_lt.2 hn

/-- Evaluation at varying times `r n → t` is continuous along Skorohod convergence to a path without
a jump at `t`. -/
private lemma tendsto_eval_path {E : Type*} [MetricSpace E] {x : ℕ → CadlagMap ℝ≥0 E} {y : CadlagMap ℝ≥0 E}
    (hx : Tendsto x atTop (𝓝 y)) {r : ℕ → ℝ≥0} {t : ℝ≥0} (hr : Tendsto r atTop (𝓝 t))
    (hy : Function.leftLim y t = y t) : Tendsto (fun n ↦ x n (r n)) atTop (𝓝 (y t)) := by
  obtain ⟨φ, hφ, hxφ⟩ := Kallenberg.tendsto_cadlagMap_iff_exists_orderIso.1 hx
  have hφ' : ∀ s, Tendsto (fun n ↦ φ n s) atTop (𝓝 s) := fun s ↦
    hφ.tendsto_comp continuousAt_id tendsto_const_nhds
  have h := hxφ.tendsto_comp (Kallenberg.Internal.Feller.continuousAt_of_isCadlag_leftLim_eq y.isCadlag hy)
    (tendsto_symm_apply hφ' hr)
  simpa only [OrderIso.apply_symm_apply] using h

section Processes

variable {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- A canonical Feller path started from a fixed point has almost surely no jump at a fixed time. -/
private lemma ae_leftLim_eq {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}
    (hq : IsFellerFamily T Q) (z : OnePoint S) (t : ℝ≥0) : ∀ᵐ x ∂Q z, Function.leftLim x.1 t = x.1 t := by
  have hb : (Measure.dirac z).bind Q = Q z := Measure.dirac_bind Q.measurable z
  have hs := isStoppingTime_const (completedFellerFiltration ((Measure.dirac z).bind Q)) t
  have h := ((Kallenberg.isPredictableTime_tfae_leftLim_eq hq (Measure.dirac z) hs).out 1 3).1
    (Kallenberg.isPredictableTime_const _ _ (t : WithTop ℝ≥0))
  rw [hb] at h
  filter_upwards [h] with x hx
  exact hx t rfl

/-- The mean of `f` at time `t` under the canonical law started from `z` is `T t f` at `z`, also for
`z = ∞`. -/
private lemma integral_eval_eq {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}
    (hq : IsFellerFamily T Q) (z : OnePoint S) (t : ℝ≥0) (f : C₀(S, ℝ)) :
    ∫ x, f.toOnePoint (x.1 t) ∂Q z = (T t f).toOnePoint z := by
  obtain ⟨μ, hμ, -⟩ := hq.exists_kernels
  have hm : Measurable fun x : FellerPath S ↦ x.1 t := (measurable_pi_apply t).comp measurable_subtype_coe
  have h : ∫ y, f.toOnePoint y ∂μ t z = ∫ x, f.toOnePoint (x.1 t) ∂Q z := by
    rw [← Kallenberg.Internal.Feller.map_eval_eq_kernel hq hμ z t]
    exact integral_map hm.aemeasurable f.toOnePoint.continuous.measurable.aestronglyMeasurable
  rw [← h]
  induction z using OnePoint.rec with
  | infty => rw [hμ.absorbing_infty, integral_dirac, ZeroAtInftyContinuousMap.toOnePoint_infty,
      ZeroAtInftyContinuousMap.toOnePoint_infty]
  | coe x => rw [ZeroAtInftyContinuousMap.toOnePoint_coe, hμ.apply_eq]

/-- If the paths `X n` converge in distribution, for the Skorohod topology, to the canonical Feller
process with semigroup `T` started from `z ∈ S ∪ {∞}`, and if `r n → t`, then
`E f(X n (r n)) → T t f (z)` for every `f ∈ C₀(S)`, where `f(∞) = 0`. -/
theorem MovingStarts.test {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)} [IsMarkovKernel Q]
    (hq : IsFellerFamily T Q) (z : OnePoint S) {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → CadlagMap ℝ≥0 (OnePoint S)} (hm : ∀ n, Measurable (X n))
    (hc : TendstoInDistribution X atTop
      (fun x : FellerPath S ↦ (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint S))) P (Q z))
    {r : ℕ → ℝ≥0} {t : ℝ≥0} (hr : Tendsto r atTop (𝓝 t)) (f : C₀(S, ℝ)) :
    Tendsto (fun n ↦ ∫ w, f.toOnePoint (X n w (r n)) ∂P n) atTop (𝓝 ((T t f).toOnePoint z)) := by
  let stateMetric : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  let pathMetric : MetricSpace (CadlagMap ℝ≥0 (OnePoint S)) :=
    TopologicalSpace.metrizableSpaceMetric (CadlagMap ℝ≥0 (OnePoint S))
  have hZ : Measurable fun x : FellerPath S ↦ (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint S)) :=
    CanonicalPaths.measurable_fellerPathToCadlag
  have h := Kallenberg.continuousMapping_varying X _ hm hZ (fun n x ↦ x (r n)) (fun x ↦ x t)
    (fun n ↦ Kallenberg.measurable_cadlagMap_iff.1 measurable_id (r n)) (Kallenberg.measurable_cadlagMap_iff.1 measurable_id t) {x | Function.leftLim x t = x t}
    (measurableSet_eq_fun (measurable_leftLim_path t) (Kallenberg.measurable_cadlagMap_iff.1 measurable_id t))
    (fun s y hy hs ↦ tendsto_eval_path hs hr hy) hc (ae_leftLim_eq hq z t)
  have h' := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    h.aemeasurable_limit).1 h (BoundedContinuousFunction.mkOfCompact f.toOnePoint)
  rw [← integral_eval_eq hq z t f]
  exact h'

/-- If the paths of the Feller processes with semigroups `Tn n` converge to those of the process
with semigroup `T`, for initial laws carried by `A`, then `Tn n (r n) f (x n) → T t f (z)` for all
`x n → z` in `A`, `r n → t` and `f ∈ C₀(S)`, where the functions are `0` at `∞`. -/
theorem MovingStarts.diagonal {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hn : ∀ n, IsFellerSemigroup (Tn n)) (ht : IsFellerSemigroup T) {A : Set (OnePoint S)} (ha : MeasurableSet A)
    (h : FellerPathsTendstoFrom.{u, v, w} A Tn T) {x : ℕ → OnePoint S} {z : OnePoint S} (hx : Tendsto x atTop (𝓝 z))
    (ha' : ∀ n, x n ∈ A) (hz : z ∈ A) {r : ℕ → ℝ≥0} {t : ℝ≥0} (hr : Tendsto r atTop (𝓝 t)) (f : C₀(S, ℝ)) :
    Tendsto (fun n ↦ (Tn n (r n) f).toOnePoint (x n)) atTop (𝓝 ((T t f).toOnePoint z)) := by
  choose Qn hQn using fun n ↦ (Kallenberg.existsUnique_isFellerFamily (hn n)).exists
  obtain ⟨Q, hQ⟩ := (Kallenberg.existsUnique_isFellerFamily ht).exists
  have markovQn : ∀ n, IsMarkovKernel (Qn n) := fun n ↦ (Kallenberg.isMarkovKernel_of_isFellerFamily (hQn n)).1
  have markovQ : IsMarkovKernel Q := (Kallenberg.isMarkovKernel_of_isFellerFamily hQ).1
  have h0 : TendstoInDistribution (fun (_ : ℕ) (y : OnePoint S) ↦ y) atTop (fun y ↦ y) (fun n ↦ Measure.dirac (x n))
      (Measure.dirac z) := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun _ ↦ aemeasurable_id) aemeasurable_id).2
      fun g ↦ ?_
    simp only [integral_dirac]
    exact (g.continuous.tendsto z).comp hx
  have h1 := (Kallenberg.Internal.FunctionalConvergence.fellerPathsTendstoFrom_iff_canonical hQn hQ ha).1 h (fun n ↦ Measure.dirac (x n))
    (Measure.dirac z) (fun n ↦ (ae_dirac_iff ha).2 (ha' n)) ((ae_dirac_iff ha).2 hz) h0
  have hb : ∀ n, (Measure.dirac (x n)).bind (Qn n) = Qn n (x n) := fun n ↦
    Measure.dirac_bind (Qn n).measurable (x n)
  have hb' : (Measure.dirac z).bind Q = Q z := Measure.dirac_bind Q.measurable z
  simp only [hb, hb'] at h1
  have hZ : Measurable fun x : FellerPath S ↦ (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint S)) :=
    CanonicalPaths.measurable_fellerPathToCadlag
  exact (MovingStarts.test hQ z (fun _ ↦ hZ) h1 hr f).congr fun n ↦ integral_eval_eq (hQn n) (x n) (r n) f

end Processes

/-- [kallenberg2021], Theorem 17.25, what remains of (iv) ⇒ (iii) for the condition (iv) with
processes started in `S`, when `S` is not compact: for every `f ∈ C₀(S)`, `Tn n t f (x) → T t f (x)`
uniformly for `(t, x)` in compact sets of `ℝ₊ × S`. -/
theorem tendstoLocallyUniformly_of_fellerPathsTendstoFrom {S : Type u} [TopologicalSpace S] [SecondCountableTopology S]
    [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} [LocallyCompactSpace S] (hTn : ∀ n, IsFellerSemigroup (Tn n))
    (hT : IsFellerSemigroup T)
    (h : FellerPathsTendstoFrom.{u, v, w} (Set.range ((↑) : S → OnePoint S)) Tn T) (f : C₀(S, ℝ)) :
    TendstoLocallyUniformly (fun n (p : ℝ≥0 × S) ↦ Tn n p.1 f p.2) (fun p ↦ T p.1 f p.2) atTop := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.2 fun p ↦ ?_
  have h1 : Tendsto (fun q : ℕ × (ℝ≥0 × S) ↦ Tn q.1 q.2.1 f q.2.2) (atTop ×ˢ 𝓝 p) (𝓝 (T p.1 f p.2)) := by
    refine Kallenberg.Internal.LimitTheorems.tendsto_uncurry_of_diagonal (fun n (q : ℝ≥0 × S) ↦ Tn n q.1 f q.2) p _
      fun s hs ↦ ?_
    exact MovingStarts.diagonal hTn hT OnePoint.isOpen_range_coe.measurableSet h
      (x := fun n ↦ ((s n).2 : OnePoint S)) (z := (p.2 : OnePoint S))
      ((OnePoint.continuous_coe.tendsto p.2).comp ((continuous_snd.tendsto p).comp hs)) (fun n ↦ ⟨_, rfl⟩) ⟨_, rfl⟩
      ((continuous_fst.tendsto p).comp hs) f
  have hcont : Continuous fun q : ℝ≥0 × S ↦ T q.1 f q.2 :=
    Kallenberg.Internal.Feller.continuous_eval_zeroAtInfty.comp
      ((((Kallenberg.continuous_and_sub_eq_integral hT).1 f).comp continuous_fst).prodMk continuous_snd)
  exact (((hcont.tendsto p).comp tendsto_snd).prodMk_nhds h1).mono_right (nhds_le_uniformity _)

end Kallenberg.Internal.FunctionalConvergence
