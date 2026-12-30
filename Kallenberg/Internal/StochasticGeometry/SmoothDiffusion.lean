/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.CompactRecovery
public import Kallenberg.Internal.StochasticGeometry.GeneratorEstimate
public import Kallenberg.Internal.StochasticGeometry.KilledContinuity
public import Kallenberg.Internal.StochasticGeometry.KilledTests
public import Kallenberg.Internal.StochasticGeometry.MarkovTransfer
public import Kallenberg.Internal.StochasticGeometry.MinimalTransition
public import Kallenberg.Internal.StochasticGeometry.SmallRealization
-- opened for the private lemma `measurable_elim`
import all Kallenberg.Internal.StochasticGeometry.CompactRecovery
-- opened for the private lemmas `eq_of_map_coe_eq` and `measurable_coe_path`
import all Kallenberg.Internal.StochasticGeometry.MarkovTransfer
-- opened for the private lemmas `exists_J` and `exists_law`
import all Kallenberg.Internal.StochasticGeometry.MinimalTransition
-- `import all` for the private `isDiffusion_congr_ae`
import all Kallenberg.Internal.StochasticGeometry.MeasurableDiffusion
import Kallenberg.Internal.Markov.PathLaws
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
import Kallenberg.Internal.StochasticGeometry.SpliceMartingale

/-! # Auxiliary results: Family for smooth coefficients

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`.

For smooth rates, the martingale problem of the smooth functions with compact support, on the
continuous paths in `S ∪ {∞}` absorbed at `∞`, has exactly one solution from every point. These
solutions form a kernel, and they are the laws of a diffusion. The maximal solutions of the local
martingale problem in `S`, sent to `∞` from their lifetime on, are the solutions of this problem
that start in `S`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace SmoothDiffusion

open CompactOperator DenseJets SpliceMartingale StochasticEquations StoppedTests

/-! ### General facts -/

section General

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace (OnePoint S)]

/-- A process whose paths are almost surely those of a diffusion is a diffusion, for a complete
filtration. -/
theorem isDiffusion_congr {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P)
    {κ : Kernel (OnePoint S) (FellerPath S)} {Y Y' : ℝ≥0 → Ω → OnePoint S} (h : IsDiffusion κ 𝓕 P Y) (hY : ∀ᵐ ω ∂P, ∀ t, Y t ω = Y' t ω) :
    IsDiffusion κ 𝓕 P Y' :=
  isDiffusion_congr_ae h𝓕 h hY

/-- A law on the paths that start almost surely from `z` has the initial law `δ_z`. -/
private lemma map_zero_eq_dirac {P : Measure C(ℝ≥0, OnePoint S)} [IsProbabilityMeasure P] {z : OnePoint S} (h : ∀ᵐ p ∂P, p 0 = z) :
    P.map (fun p ↦ p 0) = Measure.dirac z := by
  rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

variable [BorelSpace (OnePoint S)]

/-- A law on the paths with the initial law `δ_z` is carried by the paths that start from `z`. -/
private lemma ae_eq_of_map_zero [T1Space (OnePoint S)] {P : Measure C(ℝ≥0, OnePoint S)} {z : OnePoint S}
    (h : P.map (fun p ↦ p 0) = Measure.dirac z) : ∀ᵐ p ∂P, p 0 = z := by
  have h1 : ∀ᵐ y ∂P.map fun p ↦ p 0, y = z := by
    rw [h]
    exact (ae_dirac_iff (measurableSet_singleton z)).2 rfl
  exact ae_of_ae_map (measurable_eval 0).aemeasurable h1

/-- The integral of a bounded continuous function on `S`, extended by `0` at `∞`, at the time `t`.
-/
private lemma integral_elim_eval [T1Space S] (μ : Measure (FellerPath S)) (t : ℝ≥0) (f : BoundedContinuousFunction S ℝ) :
    ∫ z, z.elim 0 f ∂μ.map (fun y ↦ y.1 t) = ∫ y, (y.1 t).elim 0 f ∂μ :=
  integral_map ((measurable_pi_apply t).comp measurable_subtype_coe).aemeasurable (CompactRecovery.measurable_elim 0 f.continuous).aestronglyMeasurable

end General

/-! ### The solutions on the space of paths -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

omit [BoundarylessManifold I S] [MeasurableSpace S] [BorelSpace S] in
/-- A probability measure on the continuous paths in `S ∪ {∞}` solves the problem with the countably
many tests `KilledTests.spec` if and only if it solves the martingale problem of all smooth
functions with compact support, for the raw filtration of the evaluations. -/
theorem law_iff_full (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c) (Q : Measure C(ℝ≥0, OnePoint S))
    [IsProbabilityMeasure Q] : IsLaw (KilledTests.spec D a c hc) Q ↔ Full D a c (evalFiltration (OnePoint S)) Q id := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := Kallenberg.augmentation_isLeast (evalFiltration (OnePoint S)) Q
  have hQ : IsProbabilityMeasure Q.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion Q
  have hiff := KilledTests.iff_full (Ω := NullMeasurableSpace C(ℝ≥0, OnePoint S) Q) (P := Q.completion)
    (𝓕 := (evalFiltration (OnePoint S)).augmentation Q) D a c hc h2 id
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨inferInstance, hiff.2 ?_⟩⟩
  · obtain ⟨-, h5, h6⟩ := hiff.1 h.2
    refine ⟨fun t ↦ measurable_iff_comap_le.2 (comap_eval_le t), h5, fun f hf ↦ ?_⟩
    obtain ⟨F, G, -, -, hFG⟩ := MinimalTransition.exists_J D a hc f hf
    refine martingale_of_martingale_augmentation (h6 f hf) h3 ?_
    change StronglyAdapted _ (inc f (op D a c f))
    rw [hFG]
    exact stronglyAdapted_J F G
  · refine ⟨fun t ↦ (h.1 t).mono (h3 t) le_rfl, h.2.1, fun f hf ↦ ?_⟩
    obtain ⟨F, G, -, -, hFG⟩ := MinimalTransition.exists_J D a hc f hf
    refine martingale_augmentation_of_continuous (m := (inferInstance : MeasurableSpace C(ℝ≥0, OnePoint S))) (P := Q)
      (𝓕 := evalFiltration (OnePoint S)) (h.2.2 f hf) (.of_forall fun p ↦ ?_)
    change Continuous fun t ↦ inc f (op D a c f) t p
    rw [hFG]
    exact continuous_J F G p

/-- For smooth rates the martingale problem on the continuous paths in `S ∪ {∞}` has exactly one
solution from every point. -/
theorem existsUnique_law (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) (z : OnePoint S) :
    ∃! Q, IsLaw (KilledTests.spec D a c hc) Q ∧ Q.map (fun p ↦ p 0) = Measure.dirac z := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  obtain ⟨P, hP, hPf, h0⟩ := MinimalTransition.exists_law D a hc hn z
  obtain ⟨k, hk, -⟩ := MinimalTransition.transitions D a c hc hn
  refine ⟨P, ⟨(law_iff_full D a c hc P).2 hPf, map_zero_eq_dirac h0⟩, fun Q hQ ↦ ?_⟩
  have hQp : IsProbabilityMeasure Q := hQ.1.1
  refine eq_of_map_coe_eq (Kallenberg.Internal.Markov.map_path_eq_of_hasTransitionKernels (hk Q hQp ((law_iff_full D a c hc Q).1 hQ.1)) (hk P hP hPf) ?_)
  change Q.map (fun p ↦ p 0) = P.map fun p ↦ p 0
  rw [hQ.2, map_zero_eq_dirac h0]

/-- The laws of the diffusion with smooth rates, on the continuous paths and on the canonical space:
`k z` is the solution of the martingale problem from `z`, the mixtures of `k` are the only
solutions, `κ` is a diffusion family with the same laws of paths as `k`, and every solution on a
filtered probability space is a diffusion with the laws `κ`. -/
theorem kernels (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) :
    ∃ (k : Kernel (OnePoint S) C(ℝ≥0, OnePoint S)) (κ : Kernel (OnePoint S) (FellerPath S)), IsMarkovKernel k ∧
      (∀ z, Full D a c (evalFiltration (OnePoint S)) (k z) id ∧ ∀ᵐ p ∂k z, p 0 = z) ∧
      (∀ μ : Measure (OnePoint S), IsProbabilityMeasure μ → ∀ Q : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure Q →
        ((Full D a c (evalFiltration (OnePoint S)) Q id ∧ Q.map (fun p ↦ p 0) = μ) ↔ Q = μ.bind k)) ∧
      (∀ z, (k z).map (fun p t ↦ p t) = (κ z).map Subtype.val) ∧ IsDiffusionFamily κ ∧
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ Y : Ω → C(ℝ≥0, OnePoint S), Full D a c 𝓕 P Y → IsDiffusion κ 𝓕 P fun t ω ↦ Y ω t := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  have hex := existsUnique_law D a c hc hn
  obtain ⟨k, hkm, hk, hk'⟩ := LawSelection.select (KilledTests.spec D a c hc) hex
  obtain ⟨κ, hκ, hκ', hd⟩ := MarkovTransfer.family.{w} (KilledTests.spec D a c hc) (fun p hp t ↦ IsFellerPath.shiftPath hp t) (fun p hp ↦ hp) hex
  refine ⟨k, κ, hkm, fun z ↦ ⟨(law_iff_full D a c hc (k z)).1 (hk z).1, ae_eq_of_map_zero (hk z).2⟩, fun μ hμ Q hQ ↦ ?_, fun z ↦ ?_, hκ,
    fun Ω m P _ 𝓕 _ h𝓕 Y hY ↦ hd Ω m P 𝓕 h𝓕 Y ((KilledTests.iff_full D a c hc h𝓕 Y).2 hY)⟩
  · rw [← law_iff_full D a c hc Q]
    exact hk' μ hμ Q
  · have h := ((hκ' (Measure.dirac z) inferInstance (k z)).1 (hk z)).2
    rwa [Measure.dirac_bind κ.measurable] at h

/-- The solutions of the martingale problem on the continuous paths in `S ∪ {∞}`, one from every
point, form a Markov kernel. -/
theorem canonical (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) :
    ∃ k : Kernel (OnePoint S) C(ℝ≥0, OnePoint S), IsMarkovKernel k ∧
      ∀ z, Full D a c (evalFiltration (OnePoint S)) (k z) id ∧ ∀ᵐ p ∂k z, p 0 = z := by
  obtain ⟨k, -, hkm, hk, -⟩ := kernels.{0} D a c hc hn
  exact ⟨k, hkm, hk⟩

/-! ### The maximal solutions -/

/-- For smooth rates and every initial law on `S` there is a maximal solution of the local
martingale problem. -/
theorem exists_maximal (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) (ν : Measure S) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsMaximalRateSolution D a c 𝓕 P ζ X ∧ P.map (X 0) = ν := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  have hcoe : MeasurableEmbedding ((↑) : S → OnePoint S) := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  obtain ⟨k, hkm, -, hk'⟩ := LawSelection.select (KilledTests.spec D a c hc) (existsUnique_law D a c hc hn)
  have hν : IsProbabilityMeasure (ν.map ((↑) : S → OnePoint S)) := (Measure.isProbabilityMeasure_map_iff hcoe.measurable.aemeasurable).2 inferInstance
  obtain ⟨hL, hL0⟩ := (hk' _ hν _).2 rfl
  obtain ⟨Ω, m, P, 𝓕, Y, hP, hr, h𝓕, hY, hPY⟩ := SmallRealization.realize.{w} (KilledTests.spec D a c hc) _ hL
  have hYm : Measurable Y := ContinuousMap.measurable_iff_eval.2 fun t ↦ (hY.1 t).mono (𝓕.le t) le_rfl
  have hY0 : P.map (fun ω ↦ Y ω 0) = ν.map ((↑) : S → OnePoint S) := by
    rw [← hL0, ← hPY, Measure.map_map (measurable_eval 0) hYm]
    rfl
  have h0 : ∀ᵐ ω ∂P, Y ω 0 ≠ OnePoint.infty := by
    refine ae_of_ae_map ((measurable_eval 0).comp hYm).aemeasurable (p := fun y ↦ y ≠ OnePoint.infty) ?_
    change ∀ᵐ y ∂P.map (fun ω ↦ Y ω 0), y ≠ OnePoint.infty
    rw [hY0]
    exact (ae_map_iff hcoe.measurable.aemeasurable (measurableSet_singleton _).compl).2 (.of_forall fun x ↦ OnePoint.coe_ne_infty x)
  obtain ⟨ζ, X, hX, hYX⟩ := CompactRecovery.recover h𝓕 D a c hc hn Y ((KilledTests.iff_full D a c hc h𝓕 Y).1 hY) h0
  refine ⟨Ω, m, P, 𝓕, ζ, X, hP, hr, h𝓕, hX, hcoe.map_injective ?_⟩
  have h1 : (fun ω ↦ Y ω 0) =ᵐ[P] ((↑) : S → OnePoint S) ∘ X 0 := by
    filter_upwards [hYX, hX.pos] with ω h2 h3
    rw [h2, killedProcess, ite_eq_left (show ((0 : ℝ≥0) : WithTop ℝ≥0) < ζ ω from h3)]
    rfl
  have h2 : AEMeasurable (X 0) P := hcoe.aemeasurable_comp_iff.1 (((measurable_eval 0).comp hYm).aemeasurable.congr h1)
  rw [AEMeasurable.map_map_of_aemeasurable hcoe.measurable.aemeasurable h2, ← Measure.map_congr h1, hY0]

/-! ### The diffusion -/

/-- The diffusion with smooth rates, together with the kernel `k` of its laws on the continuous
paths in `S ∪ {∞}`. The laws `κ` form a diffusion family with the generator `f ↦ ½ c(∇f) + df(a)`,
all maximal solutions of the local martingale problem, sent to `∞` from their lifetime on, are
diffusions with the laws `κ`, and without explosion the transition operators preserve the bounded
continuous functions on `S`. -/
theorem family (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) :
    ∃ (k : Kernel (OnePoint S) C(ℝ≥0, OnePoint S)) (κ : Kernel (OnePoint S) (FellerPath S)), IsMarkovKernel k ∧
      (∀ z, Full D a c (evalFiltration (OnePoint S)) (k z) id ∧ ∀ᵐ p ∂k z, p 0 = z) ∧
      (∀ z, (k z).map (fun p t ↦ p t) = (κ z).map Subtype.val) ∧ IsDiffusionFamily κ ∧ HasSmoothGenerator I κ (op D a c) ∧
      (∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S), IsMaximalRateSolution D a c 𝓕 P ζ X →
          IsDiffusion κ 𝓕 P (killedProcess ζ X)) ∧
      ∀ t : ℝ≥0, (∀ x : S, ∀ᵐ y ∂κ x, y.1 t ≠ OnePoint.infty) →
        ∀ f : BoundedContinuousFunction S ℝ, Continuous fun x : S ↦ ∫ y, (y.1 t).elim 0 f ∂κ x := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  obtain ⟨k, κ, hkm, hk, -, hkκ, hκ, hd⟩ := kernels.{w} D a c hc hn
  refine ⟨k, κ, hkm, hk, hkκ, hκ, GeneratorEstimate.generator D a c hc κ fun x ↦ ⟨k x, inferInstance, (hk x).1, (hk x).2, hkκ x⟩,
    fun Ω m P _ 𝓕 _ h𝓕 ζ X hX ↦ ?_, fun t ht f ↦ ?_⟩
  · obtain ⟨Y, hY, hYX⟩ := KilledContinuity.extend h𝓕 D a c hc hX
    exact isDiffusion_congr h𝓕 (hd Ω m P 𝓕 h𝓕 Y hY) hYX
  · obtain ⟨q, hq, hqc⟩ := MinimalTransition.transitions D a c hc hn
    have hev : Measurable fun y : FellerPath S ↦ y.1 t := (measurable_pi_apply t).comp measurable_subtype_coe
    have hqκ (x : S) : q t x = (κ x).map fun y ↦ y.1 t := by
      have h1 : (k x).map (fun p ↦ p t) = ((k x).map fun p ↦ p 0).bind (q t) :=
        Kallenberg.Internal.Markov.map_eq_bind_initial (hq (k x) inferInstance (hk x).1) t
      rw [map_zero_eq_dirac (hk x).2, Measure.dirac_bind (q t).measurable] at h1
      have h2 : ((k x).map fun (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) ↦ p t).map (fun p ↦ p t) = ((κ x).map Subtype.val).map fun p ↦ p t := by
        rw [hkκ x]
      rw [Measure.map_map (measurable_pi_apply t) measurable_coe_path, Measure.map_map (measurable_pi_apply t) measurable_subtype_coe] at h2
      exact h1.symm.trans h2
    refine (hqc t (fun x ↦ ?_) f).congr fun x ↦ ?_
    · rw [hqκ, Measure.map_apply hev (measurableSet_singleton _)]
      exact measure_eq_zero_iff_ae_notMem.2 (ht x)
    · rw [hqκ]
      exact integral_elim_eval (κ x) t f

end Main

end SmoothDiffusion

section Autonomous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- For the maximal solutions in [kallenberg2021], Corollary 35.18 (ii), let `a` be a smooth vector
field and `c` a smooth field of nonnegative tensors. The local martingale problem with autonomous
rates `a` and `c` has a maximal solution for every initial law. There is a common diffusion family
in `S ∪ {∞}` for all maximal solutions sent to `∞` from their lifetime on, with generator
`f ↦ ½ ⟨c, ∇f⟩ + df(a)` on smooth functions with compact support. If the family is almost surely
nonexplosive from every starting point in `S`, its transition operators preserve bounded continuous
functions. -/
theorem exists_isDiffusionFamily_of_smooth_rates [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsSmoothTensorField I c) (hcn : ∀ x, ∀ b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u, 0 ≤ b u u) → 0 ≤ c x b) :
    ∃ κ : Kernel (OnePoint S) (FellerPath S), IsDiffusionFamily κ ∧
      HasSmoothGenerator I κ (fun f x ↦ 1 / 2 * c x (D.hessian f x) + mvfderiv I f x (a x)) ∧
        (∀ ν : Measure S, IsProbabilityMeasure ν → ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (ζ : Ω → WithTop ℝ≥0)
          (X : ℝ≥0 → Ω → S), IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsMaximalRateSolution D a c 𝓕 P ζ X ∧ P.map (X 0) = ν) ∧
          (∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
            ∀ (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S), IsMaximalRateSolution D a c 𝓕 P ζ X → IsDiffusion κ 𝓕 P (killedProcess ζ X)) ∧
            ((∀ x : S, ∀ᵐ y ∂κ x, ∀ t, y.1 t ≠ OnePoint.infty) →
              ∀ (t : ℝ≥0) (f : BoundedContinuousFunction S ℝ), Continuous fun x : S ↦ ∫ y, (y.1 t).elim 0 f ∂κ x) := by
  obtain ⟨-, κ, -, -, -, hκ, hG, hd, hcont⟩ := SmoothDiffusion.family.{w} D a c hc hcn
  exact ⟨κ, hκ, hG, fun ν _ ↦ SmoothDiffusion.exists_maximal.{0} D a c hc hcn ν, hd,
    fun h t f ↦ hcont t (fun x ↦ (h x).mono fun y hy ↦ hy t) f⟩

end Autonomous

end Kallenberg.Internal.StochasticGeometry
