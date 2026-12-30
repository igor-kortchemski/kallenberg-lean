/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.Internal.StochasticGeometry.StoppedTests
public import Kallenberg.Internal.StochasticGeometry.TestClosure
public import Kallenberg.Internal.StochasticGeometry.SmallRealization
public import Kallenberg.Internal.StochasticGeometry.LawReduction
-- `import all` for the private `integrableOn_op`
import all Kallenberg.Internal.StochasticGeometry.TestClosure
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks

/-! # Auxiliary results: Global manifold problem as countable path tests

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RateProblemLaws`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty CompactlySupported

universe u w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

open StoppedTests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-! ### Extending the test functions and densities by zero -/

omit [T2Space S] [SecondCountableTopology S] in
/-- The extension by zero at `∞` of a measurable real function on `S`. -/
private lemma measurable_elim {g : S → ℝ} (hg : Measurable g) :
    Measurable fun y : OnePoint S => y.elim 0 g := by
  refine Measurable.of_union_range_cover (mα := inferInstance) (mα₁ := inferInstance) (mα₂ := inferInstance)
    (f := fun y => y.elim 0 g) (i₁ := fun x : S => (x : OnePoint S))
    (i₂ := fun _ : Unit => (OnePoint.infty : OnePoint S)) ?_ ?_ ?_ ?_ ?_
  · exact OnePoint.isOpenEmbedding_coe.measurableEmbedding
  · refine ⟨?_, ?_, ?_⟩
    · intro x y _
      exact Subsingleton.elim x y
    · exact measurable_const
    · intro s _
      by_cases h : s.Nonempty
      · obtain ⟨u, hu⟩ := h
        have hs' : s = Set.univ := by
          ext v
          exact ⟨fun _ => Set.mem_univ v, fun _ => by simpa [Subsingleton.elim v u] using hu⟩
        rw [hs', Set.image_univ, Set.range_const]
        exact OnePoint.isClosed_infty.measurableSet
      · rw [Set.not_nonempty_iff_eq_empty.1 h, Set.image_empty]
        exact MeasurableSet.empty
  · intro y _
    by_cases hy : y = OnePoint.infty
    · exact Or.inr ⟨(), by simp [hy]⟩
    · obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 hy
      exact Or.inl ⟨x, hx⟩
  · convert hg using 1
    ext x
    rfl
  · convert measurable_const using 1
    ext u
    rfl

/-- The extension by zero at `∞` of the test functions of the countable problem. -/
private noncomputable def extTest (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (i : ℕ) : C(OnePoint S, ℝ) :=
  (((⟨⟨TestClosure.tests D a c i, (TestClosure.tests D a c i).contMDiff.continuous⟩,
    TestClosure.hasCompactSupport_tests D a c i⟩ : C_c(S, ℝ)) : C₀(S, ℝ)).toOnePoint)

/-- The extension by zero at `∞` of the densities of the countable problem. -/
private noncomputable def extDensity (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (ha : IsMeasurableVectorField I a) (hc : IsMeasurableTensorField I c) (i : ℕ) : OnePoint S → ℝ :=
  fun y => y.elim 0 ((TestClosure.spec D a c ha hc).g i)

/-- The extension by zero at `∞` of the probes of the countable problem. -/
private noncomputable def extProbe (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (i : ℕ) : OnePoint S → ℝ :=
  fun y => y.elim 0 (TestClosure.probe D a c i)

private lemma measurable_extDensity (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (ha : IsMeasurableVectorField I a) (hc : IsMeasurableTensorField I c) (i : ℕ) :
    Measurable (extDensity D a c ha hc i) :=
  measurable_elim ((TestClosure.spec D a c ha hc).mg' i)

private lemma measurable_extProbe (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (ha : IsMeasurableVectorField I a) (hc : IsMeasurableTensorField I c) (i : ℕ) :
    Measurable (extProbe D a c i) :=
  measurable_elim (TestClosure.measurable_probe ha hc i)

/-- The paths that are constantly `∞`. -/
private def constInf : Set C(ℝ≥0, OnePoint S) :=
  {p | ∀ t : ℝ≥0, p t = OnePoint.infty}

/-- The paths that avoid `∞` on every integer time interval. -/
private def avoid : Set C(ℝ≥0, OnePoint S) :=
  {p | ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ≥0) (k : ℝ≥0), p t ≠ OnePoint.infty}

/-- The integrability condition of the countable problem, extended by zero at `∞`. -/
private def goodCond (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) : Set C(ℝ≥0, OnePoint S) :=
  {p | ∀ i k : ℕ, ∫⁻ r in Set.Ioc 0 (k : ℝ≥0), ‖extProbe D a c i (p r)‖ₑ ∂lebesgueNNReal < ⊤}

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma isClosed_constInf : IsClosed (constInf (S := S)) := by
  have h : constInf (S := S) = ⋂ t : ℝ≥0, {p : C(ℝ≥0, OnePoint S) | p t = OnePoint.infty} := by
    ext p
    simp only [constInf, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  exact isClosed_iInter fun t => OnePoint.isClosed_infty.preimage (continuous_eval_const t)

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma measurableSet_avoid : MeasurableSet (avoid (S := S)) := by
  have h : avoid (S := S) =
      ⋂ k : ℕ, {p : C(ℝ≥0, OnePoint S) | Set.MapsTo p (Set.Icc (0 : ℝ≥0) (k : ℝ≥0)) {OnePoint.infty}ᶜ} := by
    ext p
    simp only [avoid, Set.mem_ofPred_eq, Set.mem_iInter, Set.MapsTo, Set.mem_compl_iff,
      Set.mem_singleton_iff]
  rw [h]
  exact MeasurableSet.iInter fun k =>
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_Icc) (OnePoint.isClosed_infty.isOpen_compl)).measurableSet

private lemma measurableSet_goodCond (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (ha : IsMeasurableVectorField I a) (hc : IsMeasurableTensorField I c) :
    MeasurableSet (goodCond D a c) := by
  let _ : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  let _ : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  simp only [goodCond, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => measurableSet_lt ?_ measurable_const
  have h1 : IsProgressive (ContinuousMap.evalFiltration (OnePoint S)) fun (t : ℝ≥0) (p : C(ℝ≥0, OnePoint S)) =>
      ‖extProbe D a c i (p t)‖ₑ := fun t =>
    measurable_enorm.comp ((measurable_extProbe D a c ha hc i).comp (isStronglyProgressive_eval t).measurable)
  exact ((Kallenberg.Internal.StochasticEquations.isProgressive_lintegral_Ioc h1).adapted k).mono
    ((ContinuousMap.evalFiltration (OnePoint S)).le _) le_rfl

/-- The countable problem on `S ∪ {∞}` obtained by extending the tests and densities of the
countable problem on `S` by zero at `∞`. Its admissible paths are the constant `∞` path and the
paths that avoid `∞` everywhere and satisfy the integrability condition of the original problem. -/
private noncomputable def problem (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (ha : IsMeasurableVectorField I a) (hc : IsMeasurableTensorField I c) : Spec (OnePoint S) where
  good := (constInf ∪ avoid) ∩ goodCond D a c
  mg := ((isClosed_constInf.measurableSet).union measurableSet_avoid).inter (measurableSet_goodCond D a c ha hc)
  f := extTest D a c
  g := extDensity D a c ha hc
  mg' := measurable_extDensity D a c ha hc

private lemma mem_good_iff (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (ha : IsMeasurableVectorField I a) (hc : IsMeasurableTensorField I c) {p : C(ℝ≥0, OnePoint S)} :
    p ∈ (problem D a c ha hc).good ↔
      ((∀ t : ℝ≥0, p t = OnePoint.infty) ∨ (∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ≥0) (k : ℝ≥0), p t ≠ OnePoint.infty)) ∧
        ∀ i k : ℕ, ∫⁻ r in Set.Ioc 0 (k : ℝ≥0), ‖extProbe D a c i (p r)‖ₑ ∂lebesgueNNReal < ⊤ :=
  Iff.rfl

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
open TestClosure in
/-- A path that avoids `∞` on every integer time interval avoids `∞` everywhere. -/
private lemma avoid_apply {p : C(ℝ≥0, OnePoint S)}
    (hp : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ≥0) (k : ℝ≥0), p t ≠ OnePoint.infty) (t : ℝ≥0) :
    p t ≠ OnePoint.infty := by
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact hp k t ⟨zero_le, hk⟩

open TestClosure in
/-- An admissible path of the countable problem on `S ∪ {∞}` is a Feller path. -/
private lemma isFellerPath_of_mem_good {D : HessianConnection I S} {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {ha : IsMeasurableVectorField I a} {hc : IsMeasurableTensorField I c} {p : C(ℝ≥0, OnePoint S)}
    (hp : p ∈ (problem D a c ha hc).good) : IsFellerPath p := by
  let _ : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  let _ : T2Space (OnePoint S) := inferInstance
  rw [mem_good_iff] at hp
  rcases hp.1 with hconst | havoid
  · have hp_const : p = ContinuousMap.const ℝ≥0 OnePoint.infty := by
      ext t
      exact hconst t
    rw [hp_const]
    exact ⟨IsCadlag.const, fun t _ u _ => rfl⟩
  · refine ⟨p.continuous.isCadlag, ?_⟩
    intro t ht
    exfalso
    rcases ht with ht | ht
    · exact avoid_apply havoid t ht
    · rw [p.continuous.continuousWithinAt.leftLim_eq] at ht
      exact avoid_apply havoid t ht

open TestClosure in
/-- An admissible path of the countable problem on `S ∪ {∞}` that starts in `S` avoids `∞`. -/
private lemma avoid_of_mem_good {D : HessianConnection I S} {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {ha : IsMeasurableVectorField I a} {hc : IsMeasurableTensorField I c} {p : C(ℝ≥0, OnePoint S)}
    (hp : p ∈ (problem D a c ha hc).good) (h0 : p 0 ≠ OnePoint.infty) :
    ∀ t : ℝ≥0, p t ≠ OnePoint.infty := by
  rw [mem_good_iff] at hp
  rcases hp.1 with hconst | havoid
  · exact absurd (hconst 0) h0
  · exact avoid_apply havoid

open TestClosure in
/-- The admissible paths of the countable problem on `S ∪ {∞}` are stable by translation in time. -/
private lemma shift_mem_good {D : HessianConnection I S} {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {ha : IsMeasurableVectorField I a} {hc : IsMeasurableTensorField I c} {p : C(ℝ≥0, OnePoint S)}
    (hp : p ∈ (problem D a c ha hc).good) (t : ℝ≥0) :
    (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, OnePoint S)) ∈ (problem D a c ha hc).good := by
  rw [mem_good_iff] at hp ⊢
  constructor
  · rcases hp.1 with hconst | havoid
    · left
      intro s
      exact hconst (s + t)
    · right
      intro k s hs
      obtain ⟨N, hN⟩ := exists_nat_ge (s + t)
      exact havoid N (s + t) ⟨zero_le, hN⟩
  · intro i k
    obtain ⟨N, hN⟩ := exists_nat_ge (t + k)
    have h := Kallenberg.Internal.StochasticEquations.lintegral_lebesgueNNReal_Ioc_add (fun r ↦ ‖extProbe D a c i (p r)‖ₑ) t 0 k
    simp only [ContinuousMap.coe_mk, add_comm _ t]
    rw [← h]
    exact (lintegral_mono_set (Set.Ioc_subset_Ioc zero_le hN)).trans_lt (hp.2 i N)

/-- The test process of the countable problem on `S ∪ {∞}` agrees with the test process of the
countable problem on `S` along a path that stays in `S`. -/
private lemma val_problem_eq (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (ha : IsMeasurableVectorField I a) (hc : IsMeasurableTensorField I c) (i : ℕ) (t : ℝ≥0)
    (X : C(ℝ≥0, S)) :
    val (problem D a c ha hc) i t (⟨fun s ↦ (X s : OnePoint S), by fun_prop⟩ : C(ℝ≥0, OnePoint S)) =
      val (TestClosure.spec D a c ha hc) i t X := by
  simp [val, problem, extTest, extDensity, TestClosure.spec]

/-- A solution of the local martingale problem with autonomous measurable rates, seen in
`S ∪ {∞}`, solves the countable problem obtained by extending the tests and densities by zero. -/
private theorem runs_lift_of_solution {D : HessianConnection I S} {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {ha : IsMeasurableVectorField I a} {hc : IsMeasurableTensorField I c}
    {hs : ∀ x (b b' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
      (∀ u v, b' u v = b v u) → c x b' = c x b}
    {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : Ω → C(ℝ≥0, S)}
    (h : IsRateMartingaleProblemSolution D 𝓕 P (fun t ω ↦ X ω t) (fun t ω ↦ a (X ω t))
      (fun t ω ↦ c (X ω t))) :
    IsRuns (problem D a c ha hc) 𝓕 P (fun ω ↦ ⟨fun t ↦ (X ω t : OnePoint S), by fun_prop⟩) := by
  have hRunsS : IsRuns (TestClosure.spec D a c ha hc) 𝓕 P X :=
    ((TestClosure.characterize D a c ha hc).2.2 Ω m P 𝓕 h𝓕 X (fun t ω b b' hb => hs (X ω t) b b' hb)).2 h
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact OnePoint.continuous_coe.measurable.comp (hRunsS.1 t)
  · filter_upwards [hRunsS.2.1] with ω hω
    constructor
    · rw [mem_good_iff]
      constructor
      · right
        intro k t _
        exact OnePoint.coe_ne_infty (X ω t)
      · intro i k
        have hgood := (TestClosure.mem_good_iff (D := D) (a := a) (c := c) (ha := ha) (hc := hc)).1 hω.1 i k
        simpa [extProbe] using (hasFiniteIntegral_iff_enorm.1 hgood.2)
    · intro i t
      simpa [extDensity, problem] using hω.2 i t
  · intro i
    convert hRunsS.2.2 i using 1
    funext t ω
    exact val_problem_eq D a c ha hc i t (X ω)

set_option linter.unusedSectionVars false in

/-- The measurable left inverse of the coercion `S → OnePoint S`, with default value `x₀` at `∞`. -/
private noncomputable def pointDec (x₀ : S) (y : OnePoint S) : S := y.elim x₀ id

omit [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma pointDec_coe (x₀ : S) (x : S) : pointDec x₀ (x : OnePoint S) = x := rfl

omit [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma coe_pointDec (x₀ : S) {y : OnePoint S} (hy : y ≠ OnePoint.infty) :
    ((pointDec x₀ y : S) : OnePoint S) = y := by
  obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hy
  exact congrArg (fun z : S => (z : OnePoint S)) (pointDec_coe x₀ x)

omit [T2Space S] [SecondCountableTopology S] in
private lemma measurable_pointDec (x₀ : S) : Measurable (pointDec x₀ : OnePoint S → S) := by
  refine Measurable.of_union_range_cover (mα := inferInstance) (mα₁ := inferInstance) (mα₂ := inferInstance)
    (f := (pointDec x₀ : OnePoint S → S)) (i₁ := fun x : S => (x : OnePoint S))
    (i₂ := fun _ : Unit => (OnePoint.infty : OnePoint S)) ?_ ?_ ?_ ?_ ?_
  · exact OnePoint.isOpenEmbedding_coe.measurableEmbedding
  · refine ⟨?_, ?_, ?_⟩
    · intro x y _
      exact Subsingleton.elim x y
    · exact measurable_const
    · intro s _
      by_cases h : s.Nonempty
      · obtain ⟨u, hu⟩ := h
        have hs' : s = Set.univ := by
          ext v
          exact ⟨fun _ => Set.mem_univ v, fun _ => by simpa [Subsingleton.elim v u] using hu⟩
        rw [hs', Set.image_univ, Set.range_const]
        exact OnePoint.isClosed_infty.measurableSet
      · rw [Set.not_nonempty_iff_eq_empty.1 h, Set.image_empty]
        exact MeasurableSet.empty
  · intro y _
    by_cases hy : y = OnePoint.infty
    · exact Or.inr ⟨(), by simp [hy]⟩
    · obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 hy
      exact Or.inl ⟨x, hx⟩
  · convert measurable_id using 1
    ext x
    rfl
  · convert measurable_const using 1
    ext u
    rfl

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma continuous_pointDec_comp (x₀ : S) {p : C(ℝ≥0, OnePoint S)}
    (hp : ∀ t : ℝ≥0, p t ≠ OnePoint.infty) :
    Continuous fun t : ℝ≥0 => pointDec x₀ (p t) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (hp t)
  have hcont : ContinuousAt (fun y : OnePoint S => pointDec x₀ y) (p t) := by
    rw [← hx]
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  exact hcont.comp p.continuous.continuousAt

/-- A solution of the countable problem on `S`, seen in `S ∪ {∞}`, solves the countable problem
obtained by extending the tests and densities by zero. -/
private theorem runs_lift_of_runs {D : HessianConnection I S} {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {ha : IsMeasurableVectorField I a} {hc : IsMeasurableTensorField I c}
    {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m}
    {Y : Ω → C(ℝ≥0, S)} (hY : IsRuns (TestClosure.spec D a c ha hc) 𝓕 P Y) :
    IsRuns (problem D a c ha hc) 𝓕 P (fun ω ↦ ⟨fun t ↦ (Y ω t : OnePoint S), by fun_prop⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact OnePoint.continuous_coe.measurable.comp (hY.1 t)
  · filter_upwards [hY.2.1] with ω hω
    constructor
    · rw [mem_good_iff]
      constructor
      · right
        intro k t _
        exact OnePoint.coe_ne_infty (Y ω t)
      · intro i k
        have hgood := (TestClosure.mem_good_iff (D := D) (a := a) (c := c) (ha := ha) (hc := hc)).1 hω.1 i k
        simpa [extProbe] using (hasFiniteIntegral_iff_enorm.1 hgood.2)
    · intro i t
      simpa [extDensity, problem] using hω.2 i t
  · intro i
    convert hY.2.2 i using 1
    funext t ω
    exact val_problem_eq D a c ha hc i t (Y ω)

/-- A law of a solution of the local martingale problem with autonomous measurable rates is the
pushforward of a law of the countable problem on `S ∪ {∞}` that avoids `∞`. -/
private theorem exists_lift_law_of_rateProblemLaw
    {D : HessianConnection I S} {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {ha : IsMeasurableVectorField I a} {hc : IsMeasurableTensorField I c}
    {Q : Measure (ℝ≥0 → S)} (hQ : IsRateProblemLaw D a c Q) :
    ∃ R : Measure C(ℝ≥0, OnePoint S), IsLaw (problem D a c ha hc) R ∧
      (∀ᵐ p ∂R, p 0 ≠ OnePoint.infty) ∧
      R.map (fun p t ↦ p t) = Q.map (fun y t ↦ (y t : OnePoint S)) ∧ IsProbabilityMeasure Q := by
  classical
  obtain ⟨Ω, m, P, 𝓕, X, hP, hrc, hcomp, hsol, hmeas, hmap⟩ := hQ
  let _ : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  let _ : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  let _ : RegularSpace (OnePoint S) := inferInstance
  have : IsProbabilityMeasure P := hP
  have : 𝓕.IsRightContinuous := hrc
  let G : Set Ω := {ω | Continuous fun t ↦ X t ω}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by
    simpa [G] using hsol.isManifoldSemimartingale.continuous
  have hG_m (t : ℝ≥0) : MeasurableSet[𝓕 t] G := by
    have h0 : MeasurableSet[𝓕 t] Gᶜ := hcomp.measurableSet_of_null t Gᶜ (ae_iff.1 hG_ae)
    simpa using h0.compl
  let Y : Ω → C(ℝ≥0, S) := fun ω ↦
    if hω : ω ∈ G then ⟨fun t ↦ X t ω, hω⟩ else ⟨fun _ ↦ X 0 ω, continuous_const⟩
  have hY_val (t : ℝ≥0) (ω : Ω) : Y ω t = if ω ∈ G then X t ω else X 0 ω := by
    by_cases hω : ω ∈ G
    · have hYω : Y ω = ⟨fun t ↦ X t ω, hω⟩ := by
        dsimp only [Y]
        exact dite_eq_left hω
      rw [hYω]
      change X t ω = if ω ∈ G then X t ω else X 0 ω
      rw [ite_eq_left hω]
    · have hYω : Y ω = ⟨fun _ ↦ X 0 ω, continuous_const⟩ := by
        dsimp only [Y]
        exact dite_eq_right hω
      rw [hYω]
      change X 0 ω = if ω ∈ G then X t ω else X 0 ω
      rw [ite_eq_right hω]
  have hY_eq (ω : Ω) (hω : ω ∈ G) : Y ω = ⟨fun t ↦ X t ω, hω⟩ := by
    dsimp only [Y]
    exact dite_eq_left hω
  have hY_adapted : Adapted 𝓕 fun t ω ↦ Y ω t := by
    intro t
    have h1 : Measurable[𝓕 t] fun ω ↦ X t ω :=
      IsManifoldSemimartingale_adapted hsol.isManifoldSemimartingale t
    have h0 : Measurable[𝓕 t] fun ω ↦ X 0 ω :=
      (IsManifoldSemimartingale_adapted hsol.isManifoldSemimartingale 0).mono (𝓕.mono zero_le) le_rfl
    convert Measurable.ite (hG_m t) h1 h0 using 1
    ext ω
    exact hY_val t ω
  have hOK_Y : ∀ᵐ ω ∂P, IsOK (TestClosure.spec D a c ha hc) (Y ω) := by
    filter_upwards [hG_ae, ae_all_iff.2 fun i ↦ hsol.lintegral_drift_lt_top (TestClosure.tests D a c i),
      ae_all_iff.2 fun i ↦ hsol.lintegral_diffusion_lt_top (TestClosure.forms D a c i)] with ω hGω h1 h2
    have hcontX : Continuous fun t ↦ X t ω := hGω
    have hgood : Y ω ∈ (TestClosure.spec D a c ha hc).good := by
      refine TestClosure.mem_good_iff.2 fun i t ↦ ?_
      have h3 : IntegrableOn (fun r ↦ mvfderiv I (TestClosure.tests D a c i) (Y ω r) (a (Y ω r)))
          (Set.Ioc 0 t) lebesgueNNReal := by
        rw [hY_eq ω hGω]
        exact Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top ((ha _).comp hcontX.measurable) (h1 i t)
      have h4 : IntegrableOn (fun r ↦ c (Y ω r) (TestClosure.forms D a c i (Y ω r)))
          (Set.Ioc 0 t) lebesgueNNReal := by
        rw [hY_eq ω hGω]
        exact Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top ((hc _).comp hcontX.measurable) (h2 i t)
      exact h3.abs.add h4.abs
    exact ⟨hgood, fun i t ↦ by
      simpa [TestClosure.spec] using TestClosure.integrableOn_op hgood (TestClosure.tests D a c i) t⟩
  have hM_i (i : ℕ) : IsContinuousLocalMartingale 𝓕 P fun t ω ↦
      val (TestClosure.spec D a c ha hc) i t (Y ω) := by
    have hraw : IsLocalMartingale 𝓕 P fun t ω ↦
        TestClosure.tests D a c i (Y ω t) -
          ∫ s in Set.Ioc 0 t, DenseJets.op D a c (TestClosure.tests D a c i) (Y ω s) ∂lebesgueNNReal := by
      have hind : Indistinguishable P
          (fun t ω ↦ TestClosure.tests D a c i (Y ω t) -
            ∫ s in Set.Ioc 0 t, DenseJets.op D a c (TestClosure.tests D a c i) (Y ω s) ∂lebesgueNNReal)
          (fun t ω ↦ TestClosure.tests D a c i (X t ω) -
            ∫ s in Set.Ioc 0 t, DenseJets.op D a c (TestClosure.tests D a c i) (X s ω) ∂lebesgueNNReal) := by
        filter_upwards [hG_ae] with ω hGω t
        simp only [DenseJets.op]
        rw [hY_eq ω hGω]
        rfl
      exact Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.congr_indistinguishable hcomp
        (hsol.isContinuousLocalMartingale (TestClosure.tests D a c i)).toIsLocalMartingale hind.symm
    have hval : IsLocalMartingale 𝓕 P fun t ω ↦ val (TestClosure.spec D a c ha hc) i t (Y ω) := by
      convert Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.sub_initial hraw using 1
      funext t ω
      have h0 : ∫ s in Set.Ioc (0 : ℝ≥0) 0,
          DenseJets.op D a c (TestClosure.tests D a c i) (Y ω s) ∂lebesgueNNReal = 0 := by simp
      simp only [TestClosure.spec, val]
      rw [h0, sub_zero, sub_right_comm]
      rfl
    refine ⟨hval, ?_⟩
    filter_upwards [hOK_Y] with ω hω
    exact StoppedTests.continuous_val hω i
  have hRunsY : IsRuns (TestClosure.spec D a c ha hc) 𝓕 P Y :=
    ⟨hY_adapted, hOK_Y, hM_i⟩
  let Y₁ : Ω → C(ℝ≥0, OnePoint S) := fun ω ↦ ⟨fun t ↦ (Y ω t : OnePoint S), by fun_prop⟩
  have hRunsY₁ : IsRuns (problem D a c ha hc) 𝓕 P Y₁ := runs_lift_of_runs hRunsY
  let R : Measure C(ℝ≥0, OnePoint S) := P.map Y₁
  have hY₁_meas : Measurable Y₁ :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (hRunsY₁.1 t).mono (𝓕.le t) le_rfl
  have hLawR : IsLaw (problem D a c ha hc) R := StoppedTests.map hcomp hRunsY₁
  have hRavoid : ∀ᵐ p ∂R, p 0 ≠ OnePoint.infty := by
    rw [ae_iff]
    have hset : {p : C(ℝ≥0, OnePoint S) | ¬ p 0 ≠ OnePoint.infty} = {p | p 0 = OnePoint.infty} := by
      ext p; simp
    rw [hset, show R {p : C(ℝ≥0, OnePoint S) | p 0 = OnePoint.infty} =
        P (Y₁ ⁻¹' {p : C(ℝ≥0, OnePoint S) | p 0 = OnePoint.infty}) from Measure.map_apply hY₁_meas
          ((ContinuousMap.measurable_eval 0) (measurableSet_singleton _))]
    have hpre : Y₁ ⁻¹' {p : C(ℝ≥0, OnePoint S) | p 0 = OnePoint.infty} = ∅ := by
      ext ω
      simp [Y₁]
    rw [hpre, measure_empty]
  have hRmap : R.map (fun p t ↦ p t) = Q.map (fun y t ↦ (y t : OnePoint S)) := by
    have hpath_meas : Measurable fun p : C(ℝ≥0, OnePoint S) ↦ (fun t : ℝ≥0 ↦ p t) :=
      measurable_pi_iff.2 fun t ↦ ContinuousMap.measurable_eval t
    have hcoef_meas : Measurable fun y : ℝ≥0 → S ↦ (fun t : ℝ≥0 ↦ (y t : OnePoint S)) :=
      measurable_pi_iff.2 fun t ↦ OnePoint.continuous_coe.measurable.comp (measurable_pi_apply t)
    have hY₁_val : ∀ᵐ ω ∂P, (fun t : ℝ≥0 ↦ (Y₁ ω t)) = (fun t : ℝ≥0 ↦ (X t ω : OnePoint S)) := by
      filter_upwards [hG_ae] with ω hGω
      funext t
      simp [Y₁, hY_eq ω hGω]
    calc
      R.map (fun p t ↦ p t) = (P.map Y₁).map (fun p t ↦ p t) := rfl
      _ = P.map ((fun p t ↦ p t) ∘ Y₁) := by rw [Measure.map_map hpath_meas hY₁_meas]
      _ = P.map (fun ω t ↦ (Y₁ ω t)) := rfl
      _ = P.map (fun ω t ↦ (X t ω : OnePoint S)) := Measure.map_congr hY₁_val
      _ = (P.map (fun ω t ↦ X t ω)).map (fun y t ↦ (y t : OnePoint S)) := by
        rw [Measure.map_map hcoef_meas hmeas]
        rfl
      _ = Q.map (fun y t ↦ (y t : OnePoint S)) := by rw [hmap]
  have hQprob : IsProbabilityMeasure Q := by
    rw [← hmap]
    exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 hP
  exact ⟨R, hLawR, hRavoid, hRmap, hQprob⟩

private lemma integrableOn_extProbe_of_mem_good {D : HessianConnection I S} {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {ha : IsMeasurableVectorField I a} {hc : IsMeasurableTensorField I c}
    {p : C(ℝ≥0, OnePoint S)} (hp : p ∈ (problem D a c ha hc).good) (i : ℕ) (t : ℝ≥0) :
    IntegrableOn (fun r => extProbe D a c i (p r)) (Set.Ioc 0 t) lebesgueNNReal := by
  rw [mem_good_iff] at hp
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top
    ((measurable_extProbe D a c ha hc i).comp p.continuous.measurable)
    ((lintegral_mono_set (Set.Ioc_subset_Ioc_right hk)).trans_lt (hp.2 i k))

set_option maxHeartbeats 400000 in
-- Decoding paths in the one-point compactification unfolds the countable problem and its tests.
/-- A law of the countable problem on `S ∪ {∞}` that avoids `∞` yields a law of the local
martingale problem with autonomous measurable rates. -/
private theorem isRateProblemLaw_of_lift_law
    {D : HessianConnection I S} {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {ha : IsMeasurableVectorField I a} {hc : IsMeasurableTensorField I c}
    {hs : ∀ x (b b' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
      (∀ u v, b' u v = b v u) → c x b' = c x b}
    [Nonempty S] {Q : Measure (ℝ≥0 → S)} {R : Measure C(ℝ≥0, OnePoint S)}
    (hR : IsLaw (problem D a c ha hc) R) (hRavoid : ∀ᵐ p ∂R, p 0 ≠ OnePoint.infty)
    (hRmap : R.map (fun p t ↦ p t) = Q.map (fun y t ↦ (y t : OnePoint S))) :
    IsRateProblemLaw D a c Q := by
  classical
  let x₀ : S := Classical.choice ‹Nonempty S›
  let _ : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  let _ : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  obtain ⟨Ω, m, P, 𝓕, X, hP, hrc, hcomp, hRuns, hmapX⟩ :=
    SmallRealization.realize.{0, u} (problem D a c ha hc) R hR
  have : IsProbabilityMeasure P := hP
  have : 𝓕.IsRightContinuous := hrc
  have hX_meas : Measurable X :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (hRuns.1 t).mono (𝓕.le t) le_rfl
  let A : Set Ω := {ω | ∀ t : ℝ≥0, X ω t ≠ OnePoint.infty}
  have hset0 : MeasurableSet {p : C(ℝ≥0, OnePoint S) | p 0 ≠ OnePoint.infty} :=
    ((ContinuousMap.measurable_eval 0) (measurableSet_singleton _)).compl
  have hX0 : ∀ᵐ ω ∂P, X ω 0 ≠ OnePoint.infty := by
    rw [← hmapX] at hRavoid
    exact (ae_map_iff hX_meas.aemeasurable hset0).1 hRavoid
  have hA_ae : ∀ᵐ ω ∂P, ω ∈ A := by
    filter_upwards [hRuns.2.1, hX0] with ω hOK h0
    exact avoid_of_mem_good hOK.1 h0
  have hA_m (t : ℝ≥0) : MeasurableSet[𝓕 t] A := by
    have h0 : MeasurableSet[𝓕 t] Aᶜ := hcomp.measurableSet_of_null t Aᶜ (ae_iff.1 hA_ae)
    simpa using h0.compl
  let Y : Ω → C(ℝ≥0, S) := fun ω ↦
    if hω : ω ∈ A then ⟨fun t ↦ pointDec x₀ (X ω t), continuous_pointDec_comp x₀ hω⟩
    else ⟨fun _ ↦ x₀, continuous_const⟩
  have hY_val (t : ℝ≥0) (ω : Ω) :
      Y ω t = if ω ∈ A then pointDec x₀ (X ω t) else x₀ := by
    by_cases hω : ω ∈ A
    · have hYω : Y ω = ⟨fun t ↦ pointDec x₀ (X ω t), continuous_pointDec_comp x₀ hω⟩ := by
        dsimp only [Y]
        exact dite_eq_left hω
      rw [hYω]
      change pointDec x₀ (X ω t) = if ω ∈ A then pointDec x₀ (X ω t) else x₀
      rw [ite_eq_left hω]
    · have hYω : Y ω = ⟨fun _ ↦ x₀, continuous_const⟩ := by
        dsimp only [Y]
        exact dite_eq_right hω
      rw [hYω]
      change x₀ = if ω ∈ A then pointDec x₀ (X ω t) else x₀
      rw [ite_eq_right hω]
  have hY_eq (ω : Ω) (hω : ω ∈ A) :
      Y ω = ⟨fun t ↦ pointDec x₀ (X ω t), continuous_pointDec_comp x₀ hω⟩ := by
    dsimp only [Y]
    exact dite_eq_left hω
  have hY_adapted : Adapted 𝓕 fun t ω ↦ Y ω t := by
    intro t
    have h1 : Measurable[𝓕 t] fun ω ↦ pointDec x₀ (X ω t) :=
      (measurable_pointDec x₀).comp (hRuns.1 t)
    convert Measurable.ite (hA_m t) h1 (measurable_const : Measurable[𝓕 t] fun _ : Ω ↦ x₀) using 1
    ext ω
    exact hY_val t ω
  have hOK_Y : ∀ᵐ ω ∂P, IsOK (TestClosure.spec D a c ha hc) (Y ω) := by
    filter_upwards [hA_ae, hRuns.2.1] with ω hAω hOK
    have hcoe (t : ℝ≥0) : (Y ω t : OnePoint S) = X ω t := by
      rw [hY_val, ite_eq_left hAω]
      exact coe_pointDec x₀ (hAω t)
    have hgood : Y ω ∈ (TestClosure.spec D a c ha hc).good := by
      refine TestClosure.mem_good_iff.2 fun i t ↦ ?_
      have hprobe : (fun r : ℝ≥0 ↦ TestClosure.probe D a c i (Y ω r)) =
          fun r : ℝ≥0 ↦ extProbe D a c i (X ω r) := by
        funext r
        rw [← hcoe r]
        rfl
      rw [hprobe]
      exact integrableOn_extProbe_of_mem_good hOK.1 i t
    exact ⟨hgood, fun i t ↦ by
      have hdens : (fun r : ℝ≥0 ↦ (TestClosure.spec D a c ha hc).g i (Y ω r)) =
          fun r : ℝ≥0 ↦ (problem D a c ha hc).g i (X ω r) := by
        funext r
        rw [← hcoe r]
        rfl
      rw [hdens]
      exact hOK.2 i t⟩
  have hM_i (i : ℕ) : IsContinuousLocalMartingale 𝓕 P fun t ω ↦
      val (TestClosure.spec D a c ha hc) i t (Y ω) := by
    have hind : Indistinguishable P
        (fun t ω ↦ val (problem D a c ha hc) i t (X ω))
        (fun t ω ↦ val (TestClosure.spec D a c ha hc) i t (Y ω)) := by
      filter_upwards [hA_ae] with ω hAω t
      have hcoe (s : ℝ≥0) : (Y ω s : OnePoint S) = X ω s := by
        rw [hY_val, ite_eq_left hAω]
        exact coe_pointDec x₀ (hAω s)
      have hXeq : X ω = ⟨fun s ↦ (Y ω s : OnePoint S), by fun_prop⟩ := by
        ext s
        exact (hcoe s).symm
      rw [hXeq]
      exact (val_problem_eq D a c ha hc i t (Y ω)).symm
    have hval : IsLocalMartingale 𝓕 P fun t ω ↦
        val (TestClosure.spec D a c ha hc) i t (Y ω) :=
      Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.congr_indistinguishable hcomp
        (hRuns.2.2 i).toIsLocalMartingale hind
    refine ⟨hval, ?_⟩
    filter_upwards [hOK_Y] with ω hω
    exact StoppedTests.continuous_val hω i
  have hRunsY : IsRuns (TestClosure.spec D a c ha hc) 𝓕 P Y :=
    ⟨hY_adapted, hOK_Y, hM_i⟩
  have hYsol : IsRateMartingaleProblemSolution D 𝓕 P (fun t ω ↦ Y ω t)
      (fun t ω ↦ a (Y ω t)) (fun t ω ↦ c (Y ω t)) :=
    ((TestClosure.characterize D a c ha hc).2.2 Ω m P 𝓕 hcomp Y
      (fun t ω b b' hb ↦ hs (Y ω t) b b' hb)).1 hRunsY
  have hLawQ : IsRateProblemLaw D a c (P.map fun ω t ↦ Y ω t) :=
    IsRateMartingaleProblemSolution_isRateProblemLaw_map hcomp ha hc hYsol
  have hY_meas : Measurable fun ω ↦ (fun t : ℝ≥0 ↦ Y ω t) := by
    rw [measurable_pi_iff]
    intro t
    exact (hY_adapted t).mono (𝓕.le t) le_rfl
  have hY₁_meas : Measurable Y :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (hY_adapted t).mono (𝓕.le t) le_rfl
  have hcoef_meas : Measurable fun y : ℝ≥0 → S ↦ (fun t : ℝ≥0 ↦ (y t : OnePoint S)) :=
    measurable_pi_iff.2 fun t ↦ OnePoint.continuous_coe.measurable.comp (measurable_pi_apply t)
  have hpath_meas : Measurable fun p : C(ℝ≥0, OnePoint S) ↦ (fun t : ℝ≥0 ↦ p t) :=
    measurable_pi_iff.2 fun t ↦ ContinuousMap.measurable_eval t
  have hmap_coe : (P.map fun ω t ↦ Y ω t).map (fun y t ↦ (y t : OnePoint S)) =
      Q.map (fun y t ↦ (y t : OnePoint S)) := by
    calc
      (P.map fun ω t ↦ Y ω t).map (fun y t ↦ (y t : OnePoint S))
          = P.map ((fun y t ↦ (y t : OnePoint S)) ∘ (fun ω t ↦ Y ω t)) := by
            rw [Measure.map_map hcoef_meas hY_meas]
      _ = P.map (fun ω t ↦ (Y ω t : OnePoint S)) := rfl
      _ = P.map (fun ω t ↦ X ω t) := by
        refine Measure.map_congr ?_
        filter_upwards [hA_ae] with ω hAω
        funext t
        rw [hY_val, ite_eq_left hAω]
        exact coe_pointDec x₀ (hAω t)
      _ = (P.map X).map (fun p t ↦ p t) := by
        rw [Measure.map_map hpath_meas hX_meas]
        rfl
      _ = R.map (fun p t ↦ p t) := by rw [hmapX]
      _ = Q.map (fun y t ↦ (y t : OnePoint S)) := hRmap
  let invPath : (ℝ≥0 → OnePoint S) → (ℝ≥0 → S) := fun z t ↦ pointDec x₀ (z t)
  have hinvPath_meas : Measurable invPath :=
    measurable_pi_iff.2 fun t ↦ (measurable_pointDec x₀).comp (measurable_pi_apply t)
  have hinvPath_coe : invPath ∘ (fun y : ℝ≥0 → S ↦ fun t : ℝ≥0 ↦ (y t : OnePoint S)) = id := by
    funext y t
    exact pointDec_coe x₀ (y t)
  have hQeq : P.map (fun ω t ↦ Y ω t) = Q := by
    calc
      P.map (fun ω t ↦ Y ω t)
          = (P.map (fun ω t ↦ Y ω t)).map (invPath ∘ (fun y t ↦ (y t : OnePoint S))) := by
            rw [hinvPath_coe, Measure.map_id]
      _ = ((P.map (fun ω t ↦ Y ω t)).map (fun y t ↦ (y t : OnePoint S))).map invPath := by
            rw [Measure.map_map hinvPath_meas hcoef_meas]
      _ = (Q.map (fun y t ↦ (y t : OnePoint S))).map invPath := by rw [hmap_coe]
      _ = Q.map (invPath ∘ (fun y t ↦ (y t : OnePoint S))) := by
            rw [Measure.map_map hinvPath_meas hcoef_meas]
      _ = Q := by rw [hinvPath_coe, Measure.map_id]
  rwa [← hQeq]

/-- [kallenberg2021], Corollary 35.18: the local martingale problem on a manifold with measurable
rates, which has one identity for every smooth function, is equivalent to a local martingale problem
on the one-point compactification with countably many tests. -/
theorem MeasurableProblem.lift (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (ha : IsMeasurableVectorField I a) (hc : IsMeasurableTensorField I c)
    (hs : ∀ x (b b' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
      (∀ u v, b' u v = b v u) → c x b' = c x b) :
    ∃ d : Spec (OnePoint S),
      (∀ p ∈ d.good, IsFellerPath p ∧ (p 0 ≠ OnePoint.infty → ∀ t, p t ≠ OnePoint.infty) ∧
        ∀ t : ℝ≥0, (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, OnePoint S)) ∈ d.good) ∧
      IsLaw d (Measure.dirac (ContinuousMap.const ℝ≥0 OnePoint.infty)) ∧
      (∀ Q, IsRateProblemLaw D a c Q ↔
        ∃ R, IsLaw d R ∧ (∀ᵐ p ∂R, p 0 ≠ OnePoint.infty) ∧
          R.map (fun p t ↦ p t) = Q.map (fun y t ↦ (y t : OnePoint S)) ∧ IsProbabilityMeasure Q) ∧
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
        (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
        ∀ X : Ω → C(ℝ≥0, S),
          IsRateMartingaleProblemSolution D 𝓕 P (fun t ω ↦ X ω t) (fun t ω ↦ a (X ω t)) (fun t ω ↦ c (X ω t)) →
            IsRuns d 𝓕 P (fun ω ↦ ⟨fun t ↦ (X ω t : OnePoint S), by fun_prop⟩) := by
  let _ : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  let _ : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  refine ⟨problem D a c ha hc, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨isFellerPath_of_mem_good hp, fun h0 => avoid_of_mem_good hp h0, fun t => shift_mem_good hp t⟩
  · refine (StoppedTests.bounded (problem D a c ha hc)
      (Measure.dirac (ContinuousMap.const ℝ≥0 OnePoint.infty)) ?_).2 ?_
    · rw [ae_dirac_iff (StoppedTests.measurableSet_ok (problem D a c ha hc))]
      constructor
      · rw [mem_good_iff]
        constructor
        · left
          intro t
          rfl
        · intro i k
          have hzero : (fun r : ℝ≥0 => ‖extProbe D a c i ((ContinuousMap.const ℝ≥0 OnePoint.infty) r)‖ₑ) =
              fun _ => 0 := by
            funext r
            simp [extProbe]
          rw [hzero]
          simp
      · intro i t
        have hzero : (fun r : ℝ≥0 => (problem D a c ha hc).g i ((ContinuousMap.const ℝ≥0 OnePoint.infty) r)) =
            fun _ => 0 := by
          funext r
          simp [problem, extDensity]
        rw [hzero]
        exact integrableOn_zero
    · intro i n
      refine Martingale.congr
        (martingale_zero (E := ℝ) (evalFiltration (OnePoint S)) (Measure.dirac (ContinuousMap.const ℝ≥0 OnePoint.infty)))
        (StoppedTests.stronglyAdapted_stoppedProcess (problem D a c ha hc) i n) ?_
      intro t
      have h := ae_eq_dirac (a := ContinuousMap.const ℝ≥0 OnePoint.infty)
        (fun p : C(ℝ≥0, OnePoint S) =>
          stoppedProcess (val (problem D a c ha hc) i) (hit (problem D a c ha hc) i n) t p)
      have h0 : stoppedProcess (val (problem D a c ha hc) i) (hit (problem D a c ha hc) i n) t
          (ContinuousMap.const ℝ≥0 OnePoint.infty) = 0 := by
        simp [stoppedProcess, val, problem, extTest, extDensity]
      simpa [h0] using h.symm
  · intro Q
    by_cases hS : Nonempty S
    · constructor
      · intro hQ
        exact exists_lift_law_of_rateProblemLaw (Q := Q) hQ
      · rintro ⟨R, hR, hRavoid, hRmap, hQprob⟩
        exact isRateProblemLaw_of_lift_law (hs := hs) (Q := Q) hR hRavoid hRmap
    · have : IsEmpty S := not_nonempty_iff.mp hS
      constructor
      · intro hQ
        exfalso
        obtain ⟨Ω, m, P, 𝓕, X, hP, hrc, hcomp, hsol, hmeas, hmap⟩ := hQ
        have : IsProbabilityMeasure P := hP
        have hΩ : IsEmpty Ω := ⟨fun ω => isEmptyElim (X 0 ω)⟩
        have huniv : (Set.univ : Set Ω) = ∅ := by
          ext ω
          exact ⟨fun _ => isEmptyElim ω, fun h => absurd h (Set.notMem_empty ω)⟩
        have h1 : P Set.univ = 1 := measure_univ
        rw [huniv, measure_empty] at h1
        exact zero_ne_one h1
      · rintro ⟨R, hR, hRavoid, hRmap, hQprob⟩
        exfalso
        have : IsProbabilityMeasure R := hR.1
        have hinfty : ∀ y : OnePoint S, y = OnePoint.infty := fun y => by
          induction y using OnePoint.rec with
          | infty => rfl
          | coe x => exact isEmptyElim x
        have hset : {p : C(ℝ≥0, OnePoint S) | ¬ p 0 ≠ OnePoint.infty} = Set.univ := by
          ext p
          simp [hinfty (p 0)]
        rw [ae_iff] at hRavoid
        rw [hset] at hRavoid
        have h1 : R Set.univ = 1 := measure_univ
        rw [hRavoid] at h1
        exact zero_ne_one h1
  · intro Ω m P _ 𝓕 _ h𝓕 X h
    exact runs_lift_of_solution (hs := hs) h𝓕 h

end Kallenberg.Internal.StochasticGeometry
