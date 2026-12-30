/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.CompactOperator
public import Kallenberg.Internal.StochasticGeometry.StoppedTests
import Mathlib.Topology.CompactOpen
import Kallenberg.Internal.BrownianCalculus.DensityMartingales

/-! # Auxiliary results: Compact tests on absorbed paths

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`.

The local martingale problem of the operator `f ↦ ½ c(∇f) + df(a)` with smooth `a` and `c` is stated
with countably many compactly supported smooth tests, extended by `0` at `∞`. Their pairs
`(f, op f)` are dense in the image of all compactly supported smooth pairs in the space of
continuous functions on the one-point compactification. -/

@[expose] public section

open Filter Function Manifold MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.KilledTests

open CompactOperator DenseJets StoppedTests

section MeasurableSetFeller

/-- The continuous paths in `S ∪ {∞}` that absorb at `∞` form a Borel set. -/
theorem measurableSet_isFellerPath
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] :
    MeasurableSet {p : C(ℝ≥0, OnePoint S) | IsFellerPath p} := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hT2 : T2Space (OnePoint S) := inferInstance
  let absorbed : Set C(ℝ≥0, OnePoint S) :=
    {p | ∀ t, p t = OnePoint.infty → ∀ u, t ≤ u → p u = OnePoint.infty}
  have hisFeller : {p : C(ℝ≥0, OnePoint S) | IsFellerPath p} = absorbed := by
    ext p
    refine ⟨fun h t ht ↦ h.absorbing t (.inl ht), fun h ↦ ⟨p.continuous.isCadlag, fun t ht ↦ h t ?_⟩⟩
    rwa [(p.continuous.continuousWithinAt (s := Set.Iic t)).leftLim_eq, or_self] at ht
  rw [hisFeller]
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have h : absorbed = ⋂ u ∈ D, ({p : C(ℝ≥0, OnePoint S) | Set.MapsTo p (Set.Icc 0 u) {OnePoint.infty}ᶜ} ∪ {p | p u = OnePoint.infty}) := by
    ext p
    simp only [Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun hp u _ ↦ ?_, fun hp t ht u hu ↦ ?_⟩
    · by_cases hu : p u = OnePoint.infty
      · exact .inr hu
      · exact .inl fun t ht h1 ↦ hu (hp t h1 u ht.2)
    · by_contra hne
      have htu : t < u := lt_of_le_of_ne hu fun h ↦ hne (h ▸ ht)
      obtain ⟨d, hd, hdD⟩ := hD.exists_mem_open
        ((isOpen_compl_singleton (x := (OnePoint.infty : OnePoint S))).preimage p.continuous |>.inter (isOpen_Ioi (a := t))) ⟨u, hne, htu⟩
      rcases hp d hd with h1 | h1
      · exact h1 ⟨zero_le, (Set.mem_Ioi.1 hdD.2).le⟩ ht
      · exact hdD.1 h1
  rw [h]
  exact .biInter hDc fun u _ ↦ (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_compl_singleton).measurableSet.union
    ((ContinuousMap.measurable_eval u) (measurableSet_singleton _))

end MeasurableSetFeller

section Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- The pair `(f, op f)` of continuous functions on `OnePoint S`, extended by `0` at `∞`. -/
noncomputable def pair (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (f : {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport f}) : C(OnePoint S, ℝ) × C(OnePoint S, ℝ) :=
  (⟨fun p => p.elim 0 f.1, continuous_elim f.1.contMDiff.continuous f.2⟩,
   ⟨fun p => p.elim 0 (op D a c f.1), continuous_elim_op D a c hc f.1 f.2⟩)

/-- The image in `C(OnePoint S, ℝ) × C(OnePoint S, ℝ)` of the pairs `(f, op f)` for compactly
supported smooth functions. -/
noncomputable def pairSet (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c) :
    Set (C(OnePoint S, ℝ) × C(OnePoint S, ℝ)) :=
  Set.range (pair D a c hc)

omit [BoundarylessManifold I S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The set of pairs is nonempty, as it contains the pair of the zero function. -/
lemma nonempty_pairSet (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c) :
    Nonempty (pairSet D a c hc) :=
  ⟨⟨pair D a c hc ⟨0, HasCompactSupport.zero⟩, ⟨⟨0, HasCompactSupport.zero⟩, rfl⟩⟩⟩

/-- A fixed dense sequence in the image of the pairs `(f, op f)` for compactly supported smooth
functions. -/
noncomputable def pairSeq (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c) :
    ℕ → ↥(pairSet D a c hc) := by
  haveI : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  haveI : SecondCountableTopology (OnePoint S) := Kallenberg.Internal.Measure.secondCountableTopology_onePoint S
  haveI : Nonempty (pairSet D a c hc) := nonempty_pairSet D a c hc
  exact TopologicalSpace.denseSeq (pairSet D a c hc)

/-- The specification of the local martingale problem with compactly supported tests, for the
operator `f ↦ ½ c(∇f) + df(a)` with smooth compactly supported `a` and smooth `c`. -/
noncomputable def spec (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c) :
    Spec (OnePoint S) where
  good := {p : C(ℝ≥0, OnePoint S) | IsFellerPath p}
  mg := measurableSet_isFellerPath I
  f := fun i => (pairSeq D a c hc i).1.1
  g := fun i => (pairSeq D a c hc i).1.2
  mg' := fun i => (pairSeq D a c hc i).1.2.continuous.measurable

omit [BoundarylessManifold I S] [MeasurableSpace S] [BorelSpace S] in
/-- The admissible paths of `spec` are the continuous Feller paths. -/
theorem good (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c) :
    (spec D a c hc).good = {p : C(ℝ≥0, OnePoint S) | IsFellerPath p} := rfl

/-- The compactly supported smooth function associated with a probe of `spec`. -/
private noncomputable def testFun (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c) (i : ℕ) :
    {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport f} :=
  Classical.choose (pairSeq D a c hc i).property

omit [BoundarylessManifold I S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma pair_testFun (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c) (i : ℕ) :
    pair D a c hc (testFun D a c hc i) = (pairSeq D a c hc i).1 :=
  Classical.choose_spec (pairSeq D a c hc i).property

omit [BoundarylessManifold I S] [MeasurableSpace S] [BorelSpace S] in
private lemma val_spec_eq_inc (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (i : ℕ) (t : ℝ≥0) (p : C(ℝ≥0, OnePoint S)) :
    val (spec D a c hc) i t p = inc (testFun D a c hc i).1 (op D a c (testFun D a c hc i).1) t p := by
  have h := pair_testFun D a c hc i
  have hF : (spec D a c hc).f i = (pair D a c hc (testFun D a c hc i)).1 := by
    change (pairSeq D a c hc i).1.1 = _
    rw [← h]
  have hG : (spec D a c hc).g i = ⇑(pair D a c hc (testFun D a c hc i)).2 := by
    change ⇑(pairSeq D a c hc i).1.2 = _
    rw [← h]
  simp only [val, inc, hF, hG, pair]
  rfl

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- A deterministic bound for a continuous function with a continuous density on `OnePoint S`,
integrated along a path. -/
private lemma abs_sub_integral_le_norm (F G : C(OnePoint S, ℝ)) (t : ℝ≥0) (p : C(ℝ≥0, OnePoint S)) :
    |F (p t) - F (p 0) - ∫ r in Set.Ioc 0 t, G (p r) ∂lebesgueNNReal| ≤ 2 * ‖F‖ + (t : ℝ) * ‖G‖ := by
  have hfin : lebesgueNNReal (Set.Ioc 0 t) < (⊤ : ℝ≥0∞) := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hGcont : Continuous fun r : ℝ≥0 => G (p r) := G.continuous.comp p.continuous
  have hGint : IntegrableOn (fun r : ℝ≥0 => G (p r)) (Set.Ioc 0 t) lebesgueNNReal := by
    refine IntegrableOn.of_bound hfin hGcont.aestronglyMeasurable ‖G‖ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm G (p r)
  have hconstint : IntegrableOn (fun _ : ℝ≥0 => ‖G‖) (Set.Ioc 0 t) lebesgueNNReal :=
    integrableOn_const hfin.ne
  have hmono : (∫ r in Set.Ioc 0 t, |G (p r)| ∂lebesgueNNReal) ≤ ∫ r in Set.Ioc 0 t, ‖G‖ ∂lebesgueNNReal := by
    refine setIntegral_mono_on hGint.abs hconstint measurableSet_Ioc ?_
    intro r _
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm G (p r)
  have hconstval : (∫ r in Set.Ioc 0 t, (‖G‖ : ℝ) ∂lebesgueNNReal) = ‖G‖ * (t : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp [mul_comm]
  have hint : |∫ r in Set.Ioc 0 t, G (p r) ∂lebesgueNNReal| ≤ ‖G‖ * (t : ℝ) := by
    calc
      |∫ r in Set.Ioc 0 t, G (p r) ∂lebesgueNNReal|
          ≤ ∫ r in Set.Ioc 0 t, |G (p r)| ∂lebesgueNNReal := abs_integral_le_integral_abs
      _ ≤ ∫ r in Set.Ioc 0 t, ‖G‖ ∂lebesgueNNReal := hmono
      _ = ‖G‖ * (t : ℝ) := hconstval
  have h1 : |F (p t)| ≤ ‖F‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm F (p t)
  have h2 : |F (p 0)| ≤ ‖F‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm F (p 0)
  have h3 : |F (p t) - F (p 0) - ∫ r in Set.Ioc 0 t, G (p r) ∂lebesgueNNReal|
      ≤ |F (p t)| + |F (p 0)| + |∫ r in Set.Ioc 0 t, G (p r) ∂lebesgueNNReal| := by
    have ha := abs_sub (F (p t) - F (p 0)) (∫ r in Set.Ioc 0 t, G (p r) ∂lebesgueNNReal)
    have hb := abs_sub (F (p t)) (F (p 0))
    linarith [abs_nonneg (F (p t)), abs_nonneg (F (p 0)), abs_nonneg (∫ r in Set.Ioc 0 t, G (p r) ∂lebesgueNNReal)]
  calc
    |F (p t) - F (p 0) - ∫ r in Set.Ioc 0 t, G (p r) ∂lebesgueNNReal|
        ≤ |F (p t)| + |F (p 0)| + |∫ r in Set.Ioc 0 t, G (p r) ∂lebesgueNNReal| := h3
    _ ≤ ‖F‖ + ‖F‖ + ‖G‖ * (t : ℝ) := by linarith
    _ = 2 * ‖F‖ + (t : ℝ) * ‖G‖ := by ring

omit [BoundarylessManifold I S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- A deterministic bound for the increment of a compactly supported pair `(f, op f)`. -/
private lemma abs_inc_le_norm (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (f : {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport f}) (t : ℝ≥0) (p : C(ℝ≥0, OnePoint S)) :
    |inc f.1 (op D a c f.1) t p| ≤ 2 * ‖(pair D a c hc f).1‖ + (t : ℝ) * ‖(pair D a c hc f).2‖ := by
  have h : inc f.1 (op D a c f.1) t p =
      (pair D a c hc f).1 (p t) - (pair D a c hc f).1 (p 0) -
        ∫ r in Set.Ioc 0 t, (pair D a c hc f).2 (p r) ∂lebesgueNNReal := rfl
  rw [h]
  exact abs_sub_integral_le_norm _ _ _ _

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- Integrability of a continuous function composed with a continuous path on a bounded interval. -/
private lemma integrableOn_comp (G : C(OnePoint S, ℝ)) (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) :
    IntegrableOn (fun r : ℝ≥0 => G (p r)) (Set.Ioc 0 t) lebesgueNNReal := by
  have hfin : lebesgueNNReal (Set.Ioc 0 t) < (⊤ : ℝ≥0∞) := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  refine IntegrableOn.of_bound hfin (G.continuous.comp p.continuous).aestronglyMeasurable ‖G‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
  simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm G (p r)

omit [BoundarylessManifold I S] [MeasurableSpace S] [BorelSpace S] in
/-- A deterministic bound for a test process of `spec`. -/
private lemma abs_val_spec_le_norm (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (i : ℕ) (t : ℝ≥0) (p : C(ℝ≥0, OnePoint S)) :
    |val (spec D a c hc) i t p| ≤ 2 * ‖(pairSeq D a c hc i).1.1‖ + (t : ℝ) * ‖(pairSeq D a c hc i).1.2‖ := by
  have h : val (spec D a c hc) i t p =
      (pairSeq D a c hc i).1.1 (p t) - (pairSeq D a c hc i).1.1 (p 0) -
        ∫ r in Set.Ioc 0 t, (pairSeq D a c hc i).1.2 (p r) ∂lebesgueNNReal := rfl
  rw [h]
  exact abs_sub_integral_le_norm _ _ _ _

omit [BoundarylessManifold I S] [MeasurableSpace S] [BorelSpace S] in
private lemma exists_approx (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (f : C^∞⟮I, S; ℝ⟯) (hf : HasCompactSupport f) :
    ∃ i : ℕ → ℕ, ∀ k : ℕ, ∀ p : OnePoint S,
      |(spec D a c hc).f (i k) p - p.elim 0 f| < 1 / (k + 1 : ℝ) ∧
      |(spec D a c hc).g (i k) p - p.elim 0 (op D a c f)| < 1 / (k + 1 : ℝ) := by
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have : SecondCountableTopology (OnePoint S) := Kallenberg.Internal.Measure.secondCountableTopology_onePoint S
  have : Nonempty (pairSet D a c hc) := nonempty_pairSet D a c hc
  let x : ↥(pairSet D a c hc) := ⟨pair D a c hc ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩⟩
  have hdense : DenseRange (pairSeq D a c hc) := TopologicalSpace.denseRange_denseSeq _
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hex : ∀ k : ℕ, ∃ n : ℕ, dist x (pairSeq D a c hc n) < 1 / ((k : ℝ) + 1) :=
    fun k => hdense.exists_dist_lt x (hpos k)
  choose i hi using hex
  refine ⟨i, fun k p => ?_⟩
  have hdist : dist (pair D a c hc ⟨f, hf⟩).1 (pairSeq D a c hc (i k)).1.1 < 1 / ((k : ℝ) + 1) := by
    have h := hi k
    rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff] at h
    exact h.1
  have hdist2 : dist (pair D a c hc ⟨f, hf⟩).2 (pairSeq D a c hc (i k)).1.2 < 1 / ((k : ℝ) + 1) := by
    have h := hi k
    rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff] at h
    exact h.2
  constructor
  · rw [show (spec D a c hc).f (i k) = (pairSeq D a c hc (i k)).1.1 from rfl]
    rw [abs_sub_comm]
    exact (ContinuousMap.dist_lt_iff (hpos k)).1 hdist p
  · rw [show (spec D a c hc).g (i k) = (pairSeq D a c hc (i k)).1.2 from rfl]
    rw [abs_sub_comm]
    exact (ContinuousMap.dist_lt_iff (hpos k)).1 hdist2 p

omit [BoundarylessManifold I S] [MeasurableSpace S] [BorelSpace S] in
/-- The difference between a probe of `spec` and a compactly supported smooth pair is controlled by
the pair error. -/
private lemma diff_val_inc_le (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (f : {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport f}) (i k : ℕ)
    (hF : ∀ q : OnePoint S, |(spec D a c hc).f i q - q.elim 0 f.1| < 1 / (k + 1 : ℝ))
    (hG : ∀ q : OnePoint S, |(spec D a c hc).g i q - q.elim 0 (op D a c f.1)| < 1 / (k + 1 : ℝ))
    (t H : ℝ≥0) (ht : t ≤ H) (p : C(ℝ≥0, OnePoint S)) :
    |val (spec D a c hc) i t p - inc f.1 (op D a c f.1) t p| ≤ (2 + (H : ℝ)) * (1 / ((k : ℝ) + 1)) := by
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hFq : ∀ q : OnePoint S, |(spec D a c hc).f i q - q.elim 0 f.1| ≤ ε := fun q => (hF q).le
  have hGq : ∀ q : OnePoint S, |(spec D a c hc).g i q - q.elim 0 (op D a c f.1)| ≤ ε := fun q => (hG q).le
  have hGi : (spec D a c hc).g i = ⇑(pairSeq D a c hc i).1.2 := rfl
  have hint1 : IntegrableOn (fun r : ℝ≥0 => (spec D a c hc).g i (p r)) (Set.Ioc 0 t) lebesgueNNReal := by
    rw [hGi]; exact integrableOn_comp _ _ _
  have hint2 : IntegrableOn (fun r : ℝ≥0 => (p r).elim 0 (op D a c f.1)) (Set.Ioc 0 t) lebesgueNNReal := by
    have h1 := integrableOn_comp (pair D a c hc f).2 p t
    have h2 : (fun r : ℝ≥0 => (pair D a c hc f).2 (p r)) = fun r : ℝ≥0 => (p r).elim 0 (op D a c f.1) := by
      funext r
      rfl
    rwa [h2] at h1
  have hsub : val (spec D a c hc) i t p - inc f.1 (op D a c f.1) t p =
      ((spec D a c hc).f i (p t) - (p t).elim 0 f.1) -
        ((spec D a c hc).f i (p 0) - (p 0).elim 0 f.1) -
        ∫ r in Set.Ioc 0 t, ((spec D a c hc).g i (p r) - (p r).elim 0 (op D a c f.1)) ∂lebesgueNNReal := by
    simp only [val, inc]
    rw [integral_sub hint1 hint2]
    ring
  rw [hsub]
  have hconstint : IntegrableOn (fun _ : ℝ≥0 => ε) (Set.Ioc 0 t) lebesgueNNReal := by
    have hfin : lebesgueNNReal (Set.Ioc 0 t) < (⊤ : ℝ≥0∞) := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
    exact integrableOn_const hfin.ne
  have hdiffint : IntegrableOn (fun r : ℝ≥0 => |(spec D a c hc).g i (p r) - (p r).elim 0 (op D a c f.1)|)
      (Set.Ioc 0 t) lebesgueNNReal := (hint1.sub hint2).abs
  have hmono : (∫ r in Set.Ioc 0 t, |(spec D a c hc).g i (p r) - (p r).elim 0 (op D a c f.1)| ∂lebesgueNNReal)
      ≤ ∫ r in Set.Ioc 0 t, ε ∂lebesgueNNReal := by
    refine setIntegral_mono_on hdiffint hconstint measurableSet_Ioc ?_
    intro r _
    exact hGq (p r)
  have hconstval : (∫ r in Set.Ioc 0 t, ε ∂lebesgueNNReal) = ε * (t : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp [mul_comm]
  have hint : |∫ r in Set.Ioc 0 t, ((spec D a c hc).g i (p r) - (p r).elim 0 (op D a c f.1)) ∂lebesgueNNReal|
      ≤ ε * (t : ℝ) := by
    calc
      |∫ r in Set.Ioc 0 t, ((spec D a c hc).g i (p r) - (p r).elim 0 (op D a c f.1)) ∂lebesgueNNReal|
          ≤ ∫ r in Set.Ioc 0 t, |(spec D a c hc).g i (p r) - (p r).elim 0 (op D a c f.1)| ∂lebesgueNNReal :=
            abs_integral_le_integral_abs
      _ ≤ ∫ r in Set.Ioc 0 t, ε ∂lebesgueNNReal := hmono
      _ = ε * (t : ℝ) := hconstval
  have h3 : |((spec D a c hc).f i (p t) - (p t).elim 0 f.1) -
        ((spec D a c hc).f i (p 0) - (p 0).elim 0 f.1) -
        ∫ r in Set.Ioc 0 t, ((spec D a c hc).g i (p r) - (p r).elim 0 (op D a c f.1)) ∂lebesgueNNReal|
      ≤ |(spec D a c hc).f i (p t) - (p t).elim 0 f.1| +
        |(spec D a c hc).f i (p 0) - (p 0).elim 0 f.1| +
        |∫ r in Set.Ioc 0 t, ((spec D a c hc).g i (p r) - (p r).elim 0 (op D a c f.1)) ∂lebesgueNNReal| := by
    have ha := abs_sub (((spec D a c hc).f i (p t) - (p t).elim 0 f.1))
      (((spec D a c hc).f i (p 0) - (p 0).elim 0 f.1))
    have hb := abs_sub (((spec D a c hc).f i (p t) - (p t).elim 0 f.1) - ((spec D a c hc).f i (p 0) - (p 0).elim 0 f.1))
      (∫ r in Set.Ioc 0 t, ((spec D a c hc).g i (p r) - (p r).elim 0 (op D a c f.1)) ∂lebesgueNNReal)
    linarith [abs_nonneg (((spec D a c hc).f i (p t) - (p t).elim 0 f.1)),
      abs_nonneg (((spec D a c hc).f i (p 0) - (p 0).elim 0 f.1)),
      abs_nonneg (∫ r in Set.Ioc 0 t, ((spec D a c hc).g i (p r) - (p r).elim 0 (op D a c f.1)) ∂lebesgueNNReal)]
  have htε : (t : ℝ) * ε ≤ (H : ℝ) * ε := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hε0
  calc
    |((spec D a c hc).f i (p t) - (p t).elim 0 f.1) -
        ((spec D a c hc).f i (p 0) - (p 0).elim 0 f.1) -
        ∫ r in Set.Ioc 0 t, ((spec D a c hc).g i (p r) - (p r).elim 0 (op D a c f.1)) ∂lebesgueNNReal|
        ≤ |(spec D a c hc).f i (p t) - (p t).elim 0 f.1| +
          |(spec D a c hc).f i (p 0) - (p 0).elim 0 f.1| +
          |∫ r in Set.Ioc 0 t, ((spec D a c hc).g i (p r) - (p r).elim 0 (op D a c f.1)) ∂lebesgueNNReal| := h3
    _ ≤ ε + ε + ε * (t : ℝ) := by linarith [hFq (p t), hFq (p 0), hint]
    _ = (2 + (t : ℝ)) * ε := by ring
    _ ≤ (2 + (H : ℝ)) * ε := by linarith [htε]

omit [BoundarylessManifold I S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- A process bounded on a bounded time interval has its process stopped at the right endpoint
bounded by the same constant. -/
private lemma stoppedProcess_const_le {Ω : Type*} {M : ℝ≥0 → Ω → ℝ} {H : ℝ≥0} {C : ℝ}
    (hM : ∀ (v : ℝ≥0), v ≤ H → ∀ ω, |M v ω| ≤ C) :
    ∀ (ω : Ω) (u : ℝ≥0), |stoppedProcess M (fun _ => H) u ω| ≤ C := by
  intro ω u
  have hne : min (u : WithTop ℝ≥0) (H : WithTop ℝ≥0) ≠ ⊤ :=
    ne_of_lt ((min_le_right _ _).trans_lt (WithTop.coe_lt_top H))
  have hle : (min (u : WithTop ℝ≥0) (H : WithTop ℝ≥0)).untopA ≤ H := by
    rw [WithTop.untopA_eq_untop hne]
    exact (WithTop.untop_le_iff hne).2 (min_le_right _ _)
  simpa only [stoppedProcess] using hM _ hle ω

omit [BoundarylessManifold I S] [MeasurableSpace S] [BorelSpace S] in
/-- The compact tests of `spec` and the operator's martingale problem agree on absorbed paths. -/
theorem iff_full (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (Y : Ω → C(ℝ≥0, OnePoint S)) :
    IsRuns (spec D a c hc) 𝓕 P Y ↔ Full D a c 𝓕 P Y := by
  constructor
  · intro h
    refine ⟨h.1, ?_, fun f hf => ?_⟩
    · refine h.2.1.mono fun ω hω => ?_
      simpa [good D a c hc] using hω.1
    · obtain ⟨i, hi⟩ := exists_approx D a c hc f hf
      let M : ℝ≥0 → Ω → ℝ := fun t ω => inc f (op D a c f) t (Y ω)
      let Mseq : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω => val (spec D a c hc) (i k) t (Y ω)
      have hMseq_strong : ∀ k, StronglyAdapted 𝓕 (Mseq k) := fun k =>
        (h.2.2 (i k)).toIsLocalMartingale.stronglyAdapted
      have hMseq_diff : ∀ (k : ℕ) (u H : ℝ≥0), u ≤ H → ∀ ω,
          |Mseq k u ω - M u ω| ≤ (2 + (H : ℝ)) * (1 / ((k : ℝ) + 1)) := by
        intro k u H hu ω
        dsimp [Mseq, M]
        exact diff_val_inc_le D a c hc ⟨f, hf⟩ (i k) k (fun q => (hi k q).1) (fun q => (hi k q).2) u H hu (Y ω)
      have hM_bound : ∀ (u : ℝ≥0) (ω : Ω),
          |M u ω| ≤ 2 * ‖(pair D a c hc ⟨f, hf⟩).1‖ + (u : ℝ) * ‖(pair D a c hc ⟨f, hf⟩).2‖ := by
        intro u ω
        dsimp [M]
        exact abs_inc_le_norm D a c hc ⟨f, hf⟩ u (Y ω)
      have hzero : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hM_strong : StronglyAdapted 𝓕 M := by
        intro s
        refine Kallenberg.Internal.StochasticCalculus.stronglyMeasurable_of_tendsto_ae h𝓕 (fun k => hMseq_strong k s) ?_
        filter_upwards with ω
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (g := fun k : ℕ => (2 + (s : ℝ)) * (1 / ((k : ℝ) + 1))) (fun k => dist_nonneg) (fun k => ?_) ?_
        · rw [Real.dist_eq]
          exact hMseq_diff k s s le_rfl ω
        · have h2 := hzero.const_mul (2 + (s : ℝ))
          simpa [mul_comm, div_eq_mul_inv] using h2
      have hM_int : ∀ u, Integrable (M u) P := by
        intro u
        let C : ℝ := 2 * ‖(pair D a c hc ⟨f, hf⟩).1‖ + (u : ℝ) * ‖(pair D a c hc ⟨f, hf⟩).2‖
        refine Integrable.of_bound ((hM_strong u).mono (𝓕.le u)).aestronglyMeasurable C ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        exact hM_bound u ω
      have hM_setint : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[𝓕 s] A →
          ∫ ω in A, M s ω ∂P = ∫ ω in A, M t ω ∂P := by
        intro s t hst A hA
        have hseq_eq : ∀ k, ∫ ω in A, Mseq k s ω ∂P = ∫ ω in A, Mseq k t ω ∂P := by
          intro k
          let Fk : C(OnePoint S, ℝ) := (pairSeq D a c hc (i k)).1.1
          let Gk : C(OnePoint S, ℝ) := (pairSeq D a c hc (i k)).1.2
          let Ck : ℝ := 2 * ‖Fk‖ + (t : ℝ) * ‖Gk‖
          have hloc : IsLocalMartingale 𝓕 P (Mseq k) := (h.2.2 (i k)).toIsLocalMartingale
          have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun u => Mseq k u ω :=
            (h.2.2 (i k)).continuous.mono fun ω hω _ => hω.continuousWithinAt
          have hstop_loc : IsLocalMartingale 𝓕 P (stoppedProcess (Mseq k) (fun _ => t)) :=
            isLocalMartingale_stoppedProcess h𝓕 hloc hrc (isStoppingTime_const 𝓕 t)
          have hMk_bound : ∀ (v : ℝ≥0), v ≤ t → ∀ ω, |Mseq k v ω| ≤ Ck := by
            intro v hv ω
            have h1 := abs_val_spec_le_norm D a c hc (i k) v (Y ω)
            have h2 : (v : ℝ) * ‖Gk‖ ≤ (t : ℝ) * ‖Gk‖ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (norm_nonneg _)
            have h3 : Mseq k v ω = val (spec D a c hc) (i k) v (Y ω) := rfl
            rw [h3]
            dsimp [Ck]
            linarith
          have hstop_bdd : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, |stoppedProcess (Mseq k) (fun _ => t) u ω| ≤ Ck :=
            Eventually.of_forall fun ω => stoppedProcess_const_le (M := Mseq k) (H := t) (C := Ck) hMk_bound ω
          have hstop_mart : Martingale (stoppedProcess (Mseq k) (fun _ => t)) 𝓕 P :=
            martingale_of_isLocalMartingale_of_bounded hstop_loc hstop_bdd
          have hstep := hstop_mart.setIntegral_eq hst hA
          have hst' : (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.2 hst
          have hfun_s : (fun ω : Ω => stoppedProcess (Mseq k) (fun _ : Ω => (t : WithTop ℝ≥0)) s ω) = Mseq k s := by
            funext ω
            exact stoppedProcess_eq_of_le (u := Mseq k) (τ := fun _ : Ω => (t : WithTop ℝ≥0)) (i := s) hst'
          have hfun_t : (fun ω : Ω => stoppedProcess (Mseq k) (fun _ : Ω => (t : WithTop ℝ≥0)) t ω) = Mseq k t := by
            funext ω
            exact stoppedProcess_eq_of_le (u := Mseq k) (τ := fun _ : Ω => (t : WithTop ℝ≥0)) (i := t) le_rfl
          simpa only [hfun_s, hfun_t] using hstep
        have hconv (u : ℝ≥0) (hu : u ≤ t) :
            Tendsto (fun k => ∫ ω in A, Mseq k u ω ∂P) atTop (𝓝 (∫ ω in A, M u ω ∂P)) := by
          let C : ℝ := 2 * ‖(pair D a c hc ⟨f, hf⟩).1‖ + (u : ℝ) * ‖(pair D a c hc ⟨f, hf⟩).2‖
          have hB : Integrable (fun _ : Ω => C + (2 + (u : ℝ))) (P.restrict A) := integrable_const _
          have hbound : ∀ k, ∀ᵐ ω ∂(P.restrict A), ‖Mseq k u ω‖ ≤ C + (2 + (u : ℝ)) := by
            intro k
            filter_upwards with ω
            rw [Real.norm_eq_abs]
            have h1 := hMseq_diff k u u le_rfl ω
            have h2 := hM_bound u ω
            have h3 : |Mseq k u ω| ≤ |M u ω| + |Mseq k u ω - M u ω| := by
              have h := abs_add_le (M u ω) (Mseq k u ω - M u ω)
              simpa [add_sub_cancel] using h
            have h4 : (1 / ((k : ℝ) + 1)) ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
            have h5 : (2 + (u : ℝ)) * (1 / ((k : ℝ) + 1)) ≤ (2 + (u : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
            dsimp [C]
            linarith
          have hlim : ∀ᵐ ω ∂(P.restrict A), Tendsto (fun k => Mseq k u ω) atTop (𝓝 (M u ω)) := by
            filter_upwards with ω
            rw [tendsto_iff_dist_tendsto_zero]
            refine squeeze_zero (g := fun k : ℕ => (2 + (u : ℝ)) * (1 / ((k : ℝ) + 1))) (fun k => dist_nonneg) (fun k => ?_) ?_
            · rw [Real.dist_eq]
              exact hMseq_diff k u u le_rfl ω
            · have h2 := hzero.const_mul (2 + (u : ℝ))
              simpa [mul_comm, div_eq_mul_inv] using h2
          exact tendsto_integral_of_dominated_convergence (fun _ : Ω => C + (2 + (u : ℝ)))
            (fun k => ((hMseq_strong k u).mono (𝓕.le u)).aestronglyMeasurable)
            hB hbound hlim
        have hconv_s := hconv s hst
        have hconv_t := hconv t le_rfl
        have hfun : (fun k => ∫ ω in A, Mseq k s ω ∂P) = fun k => ∫ ω in A, Mseq k t ω ∂P := funext hseq_eq
        have hconv_s' : Tendsto (fun k => ∫ ω in A, Mseq k t ω ∂P) atTop (𝓝 (∫ ω in A, M s ω ∂P)) := by
          simpa only [hfun] using hconv_s
        exact tendsto_nhds_unique hconv_s' hconv_t
      exact (Kallenberg.Internal.BrownianCalculus.martingale_iff_setIntegral_eq hM_strong hM_int).2 hM_setint
  · intro h
    refine ⟨h.1, ?_, fun i => ?_⟩
    · refine h.2.1.mono fun ω hω => ?_
      have hgood : Y ω ∈ (spec D a c hc).good := by
        rw [good D a c hc]
        exact hω
      refine ⟨hgood, fun i t => ?_⟩
      have hG : (spec D a c hc).g i = ⇑(pairSeq D a c hc i).1.2 := rfl
      rw [hG]
      exact integrableOn_comp _ (Y ω) t
    · let g : {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport f} := testFun D a c hc i
      have hval : (fun t ω => val (spec D a c hc) i t (Y ω)) =
          fun t ω => inc g.1 (op D a c g.1) t (Y ω) := by
        funext t ω
        exact val_spec_eq_inc D a c hc i t (Y ω)
      rw [hval]
      have hmart : Martingale (fun t ω => inc g.1 (op D a c g.1) t (Y ω)) 𝓕 P := h.2.2 g.1 g.2
      refine ⟨Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale hmart, ?_⟩
      filter_upwards with ω
      let F : C(OnePoint S, ℝ) := (pair D a c hc g).1
      let G : C(OnePoint S, ℝ) := (pair D a c hc g).2
      have hinc : (fun t : ℝ≥0 => inc g.1 (op D a c g.1) t (Y ω)) =
          fun t : ℝ≥0 => F ((Y ω) t) - F ((Y ω) 0) -
            ∫ r in Set.Ioc 0 t, G ((Y ω) r) ∂lebesgueNNReal := rfl
      rw [hinc]
      have hFcont : Continuous fun t : ℝ≥0 => F ((Y ω) t) := F.continuous.comp (Y ω).continuous
      have hGint : ∀ t : ℝ≥0, IntegrableOn (fun r : ℝ≥0 => G ((Y ω) r)) (Set.Ioc 0 t) lebesgueNNReal :=
        fun t => integrableOn_comp G (Y ω) t
      have hIntcont : Continuous fun t : ℝ≥0 => ∫ r in Set.Ioc 0 t, G ((Y ω) r) ∂lebesgueNNReal :=
        Kallenberg.Internal.StochasticEquations.continuous_integral_Ioc hGint
      exact (hFcont.sub continuous_const).sub hIntcont

end Spec

end Kallenberg.Internal.StochasticGeometry.KilledTests
