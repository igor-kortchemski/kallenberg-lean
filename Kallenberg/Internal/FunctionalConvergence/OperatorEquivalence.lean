/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
import Kallenberg.Internal.FunctionalConvergence.MeshFlow
import Kallenberg.Internal.FunctionalConvergence.PoissonClock
import Kallenberg.Internal.FunctionalConvergence.ChainPaths
import Kallenberg.Internal.FunctionalConvergence.ChainStarts
import Kallenberg.Feller.Operators
import Kallenberg.Feller.Core
import Kallenberg.Feller.Generator
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-! # Auxiliary results: Chain operators on continuous functions vanishing at infinity

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.MarkovChainLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v w

namespace Kallenberg.Internal.FunctionalConvergence

namespace OperatorEquivalence

/-- An operator whose action is the transition operator of a Markov kernel is a positive
contraction. -/
private lemma transitionOp_positive_and_norm_le_one {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hU : ∀ f x, U f x = κ.transitionOp f x) :
    (∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) ∧ ‖U‖ ≤ 1 := by
  have hIcc : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ x, 0 ≤ U f x ∧ U f x ≤ 1 := by
    intro f hf x
    have h := (Kallenberg.transitionOp_measurable_and_mem_Icc κ f.continuous.measurable).2 hf x
    simpa [hU] using h
  exact (Kallenberg.positive_contraction_iff U).mpr hIcc

/-- The approximation condition on `D` for the whole-space operators `(h n)⁻¹ (U n - I)` is the
existence of continuous approximants in `C₀(S)`. -/
private lemma approximatedOn_top_iff {S : Type u} [TopologicalSpace S]
    {U : ℕ → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {h : ℕ → ℝ≥0}
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {D : Submodule ℝ C₀(S, ℝ)} :
    LinearPMap.ApproximatedOn (fun n ↦ (((h n : ℝ)⁻¹ • (U n - ContinuousLinearMap.id ℝ C₀(S, ℝ)) :
        C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤) (semigroupGenerator T) D ↔
      ∀ f : (semigroupGenerator T).domain, (f : C₀(S, ℝ)) ∈ D →
        ∃ g : ℕ → C₀(S, ℝ), Tendsto g atTop (𝓝 f) ∧
          Tendsto (fun n ↦ (h n : ℝ)⁻¹ • (U n (g n) - g n)) atTop
            (𝓝 (semigroupGenerator T f)) := by
  let A : ℕ → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
    fun n ↦ (h n : ℝ)⁻¹ • (U n - ContinuousLinearMap.id ℝ C₀(S, ℝ))
  let Ap : ℕ → C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ) :=
    fun n ↦ ((A n : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤)
  have hAp : (fun n ↦ (((h n : ℝ)⁻¹ • (U n - ContinuousLinearMap.id ℝ C₀(S, ℝ)) :
        C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤) = Ap := rfl
  rw [hAp]
  constructor
  · intro H f hfD
    obtain ⟨u, hu1, hu2⟩ := H f hfD
    refine ⟨fun n ↦ (u n : C₀(S, ℝ)), hu1, ?_⟩
    refine hu2.congr fun n => ?_
    change (A n) (u n : C₀(S, ℝ)) = (h n : ℝ)⁻¹ • (U n (u n : C₀(S, ℝ)) - (u n : C₀(S, ℝ)))
    simp [A]
  · intro H f hfD
    obtain ⟨g, hg1, hg2⟩ := H f hfD
    refine ⟨fun n ↦ ⟨g n, ?_⟩, hg1, ?_⟩
    · change g n ∈ (Ap n).domain
      rw [show (Ap n).domain = ⊤ from LinearMap.toPMap_domain _ _]
      exact Submodule.mem_top
    · refine hg2.congr fun n => ?_
      change (h n : ℝ)⁻¹ • (U n (g n) - g n) = (A n) (g n : C₀(S, ℝ))
      simp [A]

/-- Convergence in the norm of `C₀(S)` of the powers of `U` is uniform convergence of the
transition powers of `κ`. -/
private lemma tendsto_iff_tendstoUniformly_kernel {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] {κ : ℕ → Kernel S S} [∀ n, IsMarkovKernel (κ n)]
    {U : ℕ → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hU : ∀ n f x, U n f x = (κ n).transitionOp f x)
    {h : ℕ → ℝ≥0} {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (t : ℝ≥0) (f : C₀(S, ℝ)) :
    Tendsto (fun n ↦ (U n ^ ⌊t / h n⌋₊) f) atTop (𝓝 (T t f)) ↔
      TendstoUniformly (fun n ↦ (κ n ^ ⌊t / h n⌋₊).transitionOp f) (T t f) atTop := by
  rw [ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly]
  refine tendstoUniformly_congr (Eventually.of_forall fun n => ?_)
  funext x
  exact congrFun (PoissonClock.pow_apply_eq_transitionOp_pow (hU n) (⌊t / h n⌋₊) f) x

/-- For a compact space, convergence of the path laws for all initial laws in `S ∪ {∞}` follows
from convergence for limit processes started in `S`. -/
private lemma markovChainPathsTendstoFrom_univ_of_range
    {S : Type u} [TopologicalSpace S] [CompactSpace S] [SecondCountableTopology S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {κ : ℕ → Kernel S S} {h : ℕ → ℝ≥0} {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hc : MarkovChainPathsTendstoFrom.{u, v, w} (Set.range ((↑) : S → OnePoint S)) κ h T) :
    MarkovChainPathsTendstoFrom.{u, v, w} Set.univ κ h T := by
  intro Ω m P Ω' m' P' hP hP' 𝓕 𝓕' Y X Z hY hX hZ _ h0
  let C : Set (OnePoint S) := Set.range ((↑) : S → OnePoint S)
  have hC_closed : IsClosed C := by
    rw [show C = ((↑) : S → OnePoint S) '' Set.univ by simp [C]]
    exact OnePoint.isClosed_image_coe.2 ⟨isClosed_univ, isCompact_univ⟩
  have hC_meas : MeasurableSet C := hC_closed.measurableSet
  have hmeasY : ∀ n, Measurable (fun ω => (Y n 0 ω : OnePoint S)) := by
    intro n
    exact OnePoint.continuous_coe.measurable.comp
      (((hY n).adapted 0).mono ((𝓕 n).le 0) le_rfl)
  let μs : ℕ → ProbabilityMeasure (OnePoint S) := fun n =>
    ⟨(P n).map (fun ω => (Y n 0 ω : OnePoint S)), inferInstance⟩
  let μ : ProbabilityMeasure (OnePoint S) :=
    ⟨P'.map (fun ω => Z ω 0), inferInstance⟩
  have hlim : Tendsto μs atTop (𝓝 μ) := h0.tendsto
  have hμsC : ∀ n, (μs n : Measure (OnePoint S)) C = 1 := by
    intro n
    change ((P n).map (fun ω => (Y n 0 ω : OnePoint S))) C = 1
    rw [Measure.map_apply (hmeasY n) hC_meas]
    have hpre : (fun ω => (Y n 0 ω : OnePoint S)) ⁻¹' C = Set.univ := by
      ext ω
      simp [C]
    rw [hpre, measure_univ]
  have hlimsup_le : atTop.limsup (fun n => (μs n : Measure (OnePoint S)) C) ≤
      (μ : Measure (OnePoint S)) C :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hC_closed
  have hlimsup_eq : atTop.limsup (fun n => (μs n : Measure (OnePoint S)) C) = 1 := by
    have hfun : (fun n => (μs n : Measure (OnePoint S)) C) = fun _ => 1 := funext hμsC
    rw [hfun]
    exact limsup_const 1
  have hμC_ge : (1 : ℝ≥0∞) ≤ (μ : Measure (OnePoint S)) C := by
    rw [← hlimsup_eq]
    exact hlimsup_le
  have hμC_le : (μ : Measure (OnePoint S)) C ≤ 1 := by
    calc (μ : Measure (OnePoint S)) C ≤ (μ : Measure (OnePoint S)) Set.univ :=
          measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hμC : (μ : Measure (OnePoint S)) C = 1 := le_antisymm hμC_le hμC_ge
  have hpreC : P' ((fun ω => Z ω 0) ⁻¹' C) = 1 := by
    change (P'.map (fun ω => Z ω 0)) C = 1 at hμC
    rw [← hμC, Measure.map_apply_of_aemeasurable h0.aemeasurable_limit hC_meas]
  have hpreC_meas : NullMeasurableSet ((fun ω => Z ω 0) ⁻¹' C) P' :=
    h0.aemeasurable_limit.nullMeasurableSet_preimage hC_meas
  refine hc Ω m P Ω' m' P' 𝓕 𝓕' Y X Z hY hX hZ ?_ h0
  exact (mem_ae_iff_prob_eq_one₀ hpreC_meas).2 hpreC

end OperatorEquivalence

section MarkovChains

variable {S : Type u} [TopologicalSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {κ : ℕ → Kernel S S} {h : ℕ → ℝ≥0}
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- For [kallenberg2021], Theorem 17.28, let `κ n` be probability kernels on a locally compact space
`S` whose transition operators act on `C₀(S)` as bounded operators `U n`. Let `h n > 0` with
`h n → 0`, let `T` be a Feller semigroup with generator `A`, and let `D` be a core for `A`. Write
`A_n = (h n)⁻¹ (U n - I)` on `C₀(S)`. The following four conditions are equivalent. (i) For every
`f ∈ D` there are `f_n ∈ C₀(S)` with `f_n → f` and `A_n f_n → A f` in norm. (ii) For every
`f ∈ C₀(S)` and `t > 0`, `(U n)^⌊t / h n⌋ f → T t f` in norm. (iii) For every `f ∈ C₀(S)`, the same
norm convergence holds uniformly for `t` in bounded intervals of `ℝ≥0`. (iv) For all Markov chains
`Y n` in `S` with one-step kernels `κ n` and all Feller processes `Z` with semigroup `T` and càdlàg
paths in `S ∪ {∞}`, if `Y n 0 → Z 0` in distribution in `S ∪ {∞}`, then `t ↦ Y n ⌊t / h n⌋`
converges to `Z` in distribution for the Skorohod topology. For bounded measurable approximants, see
`tfae_tendsto_markovChain_of_kernel`. For counterexamples involving continuous approximants without
preservation of `C₀(S)` or restricting the limiting initial law to `S`, see
`exists_tendsto_markovChain_and_not_approximated` and
`exists_markovChainPathsTendstoFrom_range_and_not_tendsto`, respectively. -/
theorem tfae_tendsto_markovChain [LocallyCompactSpace S] [∀ n, IsMarkovKernel (κ n)] {U : ℕ → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hU : ∀ n f x, U n f x = (κ n).transitionOp f x) (hpos : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (hT : IsFellerSemigroup T)
    {D : Submodule ℝ C₀(S, ℝ)} (hD : (semigroupGenerator T).HasCore D) :
    [LinearPMap.ApproximatedOn (fun n ↦ (((h n : ℝ)⁻¹ • (U n - ContinuousLinearMap.id ℝ C₀(S, ℝ)) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) :
        C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤) (semigroupGenerator T) D,
      ∀ t, 0 < t → ∀ f, Tendsto (fun n ↦ (U n ^ ⌊t / h n⌋₊) f) atTop (𝓝 (T t f)),
      ∀ f u, TendstoUniformlyOn (fun n t ↦ (U n ^ ⌊t / h n⌋₊) f) (fun t ↦ T t f) atTop (Set.Iic u),
      MarkovChainPathsTendstoFrom.{u, v, w} Set.univ κ h T].TFAE := by
  have hn : ∀ n, (∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U n f x) ∧ ‖U n‖ ≤ 1 :=
    fun n => OperatorEquivalence.transitionOp_positive_and_norm_le_one (hU n)
  have hUnorm : ∀ n, ‖U n‖ ≤ 1 := fun n => (hn n).2
  let A1 : Prop := ∀ f : (semigroupGenerator T).domain, (f : C₀(S, ℝ)) ∈ D →
    ∃ g : ℕ → C₀(S, ℝ), Tendsto g atTop (𝓝 f) ∧
      Tendsto (fun n ↦ (h n : ℝ)⁻¹ • (U n (g n) - g n)) atTop
        (𝓝 (semigroupGenerator T f))
  let A2 : Prop := ∀ t, 0 < t → ∀ f, Tendsto (fun n ↦ (U n ^ ⌊t / h n⌋₊) f) atTop (𝓝 (T t f))
  let A3 : Prop := ∀ f u, TendstoUniformlyOn (fun n t ↦ (U n ^ ⌊t / h n⌋₊) f) (fun t ↦ T t f) atTop (Set.Iic u)
  let A4 : Prop := MarkovChainPathsTendstoFrom.{u, v, w} Set.univ κ h T
  let P2 : Prop := ∀ t, 0 < t → ∀ f : C₀(S, ℝ),
    TendstoUniformly (fun n ↦ (κ n ^ ⌊t / h n⌋₊).transitionOp f) (T t f) atTop
  have hAn : [A1, A2, A3].TFAE := by
    simpa [A1, A2, A3] using
      (MeshFlow.tfae_approximatedOn (S := S) (T := T) hT (ContinuousLinearMap.id ℝ C₀(S, ℝ)) (U := U)
        hUnorm hpos hh hD)
  have h12 : A1 ↔ A2 := hAn.out 1 2
  have h23 : A2 ↔ A3 := hAn.out 2 3
  have hC1A1 : LinearPMap.ApproximatedOn (fun n ↦ (((h n : ℝ)⁻¹ • (U n - ContinuousLinearMap.id ℝ C₀(S, ℝ)) :
        C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤) (semigroupGenerator T) D ↔ A1 :=
    OperatorEquivalence.approximatedOn_top_iff
  have hA2P2 : A2 ↔ P2 := by
    refine forall_congr' fun t => forall_congr' fun _ => forall_congr' fun f => ?_
    exact OperatorEquivalence.tendsto_iff_tendstoUniformly_kernel hU t f
  have hP2A4 : P2 ↔ A4 := by
    constructor
    · intro hc
      exact markovChainPathsTendstoFrom_of_tendstoUniformly hpos hh hc Set.univ
    · intro hc t _ f
      exact ChainStarts.tendstoUniformly_transitionOp_pow hT hc t f
  have hA2A4 : A2 ↔ A4 := hA2P2.trans hP2A4
  change [LinearPMap.ApproximatedOn (fun n ↦ (((h n : ℝ)⁻¹ • (U n - ContinuousLinearMap.id ℝ C₀(S, ℝ)) :
        C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤) (semigroupGenerator T) D,
      A2, A3, A4].TFAE
  tfae_have 1 ↔ 2 := hC1A1.trans h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h23.symm.trans hA2A4
  tfae_finish

/-- For [kallenberg2021], Theorem 17.28, suppose `S` is compact and the transition operators of the
probability kernels `κ n` map `C(S)` into itself. Under the step-size, semigroup and core hypotheses
of `tfae_tendsto_markovChain`, its four conditions are equivalent to the path convergence condition
for limits started almost surely in `S`. Thus either this condition or the one allowing limiting
initial laws on `S ∪ {∞}` can be used in the equivalence. -/
theorem tfae_tendsto_markovChain_of_compactSpace [CompactSpace S] [∀ n, IsMarkovKernel (κ n)] {U : ℕ → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hU : ∀ n f x, U n f x = (κ n).transitionOp f x) (hpos : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (hT : IsFellerSemigroup T)
    {D : Submodule ℝ C₀(S, ℝ)} (hD : (semigroupGenerator T).HasCore D) :
    [LinearPMap.ApproximatedOn (fun n ↦ (((h n : ℝ)⁻¹ • (U n - ContinuousLinearMap.id ℝ C₀(S, ℝ)) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) :
        C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤) (semigroupGenerator T) D,
      ∀ t, 0 < t → ∀ f, Tendsto (fun n ↦ (U n ^ ⌊t / h n⌋₊) f) atTop (𝓝 (T t f)),
      ∀ f u, TendstoUniformlyOn (fun n t ↦ (U n ^ ⌊t / h n⌋₊) f) (fun t ↦ T t f) atTop (Set.Iic u),
      MarkovChainPathsTendstoFrom.{u, v, w} (Set.range ((↑) : S → OnePoint S)) κ h T,
      MarkovChainPathsTendstoFrom.{u, v, w} Set.univ κ h T].TFAE := by
  let P1 : Prop := LinearPMap.ApproximatedOn (fun n ↦ (((h n : ℝ)⁻¹ • (U n - ContinuousLinearMap.id ℝ C₀(S, ℝ)) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) :
        C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤) (semigroupGenerator T) D
  let P2 : Prop := ∀ t, 0 < t → ∀ f, Tendsto (fun n ↦ (U n ^ ⌊t / h n⌋₊) f) atTop (𝓝 (T t f))
  let P3 : Prop := ∀ f u, TendstoUniformlyOn (fun n t ↦ (U n ^ ⌊t / h n⌋₊) f) (fun t ↦ T t f) atTop (Set.Iic u)
  let P4 : Prop := MarkovChainPathsTendstoFrom.{u, v, w} (Set.range ((↑) : S → OnePoint S)) κ h T
  let P5 : Prop := MarkovChainPathsTendstoFrom.{u, v, w} Set.univ κ h T
  have h4 : [P1, P2, P3, P5].TFAE := tfae_tendsto_markovChain hU hpos hh hT hD
  have h45 : P4 ↔ P5 := by
    exact ⟨OperatorEquivalence.markovChainPathsTendstoFrom_univ_of_range, fun h => by
      intro Ω m P Ω' m' P' hP hP' 𝓕 𝓕' Y X Z hY hX hZ _ h0
      exact h Ω m P Ω' m' P' 𝓕 𝓕' Y X Z hY hX hZ (Eventually.of_forall fun _ => trivial) h0⟩
  change [P1, P2, P3, P4, P5].TFAE
  tfae_have 1 ↔ 2 := h4.out 1 2
  tfae_have 2 ↔ 3 := h4.out 2 3
  tfae_have 3 ↔ 4 := (h4.out 3 4).trans h45.symm
  tfae_have 4 ↔ 5 := h45
  tfae_finish

end MarkovChains

end Kallenberg.Internal.FunctionalConvergence
