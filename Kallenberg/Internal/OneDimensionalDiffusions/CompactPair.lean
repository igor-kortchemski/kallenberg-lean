/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.InducedPair
import Kallenberg.Feller.Compactification
import Kallenberg.Internal.Measure.Groups
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Auxiliary results: Permanent coordinates on the compactification

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Products`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace CompactPair

/-- The collapsing map of two compactified components, applied to points in the range of the
inclusion, is the usual inclusion of the product. -/
private lemma prodMk_coe_coe {S S' : Type*} (x : OnePoint S) (y : OnePoint S') :
    ((x : OnePoint (OnePoint S))).prodMk ((y : OnePoint (OnePoint S'))) =
      ((x, y) : OnePoint (OnePoint S × OnePoint S')) := rfl

section Lift

variable {S : Type*} [TopologicalSpace S]

/-- The continuous retraction from the second one-point compactification of `OnePoint S` onto
`OnePoint S` which sends the new point at infinity to the old cemetery point. -/
private def outerRetract : OnePoint (OnePoint S) → OnePoint S :=
  fun z ↦ z.elim OnePoint.infty id

/-- The retraction to `OnePoint S` is continuous when `OnePoint S` is compact. -/
private lemma outerRetract_continuous [CompactSpace (OnePoint S)] :
    Continuous (outerRetract (S := S)) := by
  rw [continuous_def]
  intro s hs
  rw [OnePoint.isOpen_def]
  have hpre : ((↑) : OnePoint S → OnePoint (OnePoint S)) ⁻¹' (outerRetract ⁻¹' s) = s := by
    ext y
    simp [outerRetract]
  constructor
  · intro _
    rw [hpre]
    exact hs.isClosed_compl.isCompact
  · rw [hpre]
    exact hs

variable [MeasurableSpace (OnePoint S)] [MeasurableSpace (OnePoint (OnePoint S))]

/-- The compactified transition kernel on `OnePoint S`: at an ordinary point it is the image of
the original kernel under the inclusion into the outer compactification, and the new infinity is
absorbing. -/
private noncomputable def outerKernel [BorelSpace (OnePoint S)]
    [BorelSpace (OnePoint (OnePoint S))]
    (μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)) (t : ℝ≥0) :
    Kernel (OnePoint (OnePoint S)) (OnePoint (OnePoint S)) := by
  classical
  let κ₀ : Kernel (OnePoint S) (OnePoint (OnePoint S)) :=
    (μ t).map (OnePoint.some : OnePoint S → OnePoint (OnePoint S))
  exact Kernel.piecewise (s := Set.range (OnePoint.some : OnePoint S → OnePoint (OnePoint S)))
    OnePoint.isOpen_range_coe.measurableSet
    (Kernel.comap κ₀ outerRetract (outerRetract_continuous.measurable))
    (Kernel.const (OnePoint (OnePoint S)) (Measure.dirac OnePoint.infty))

/-- At an ordinary point, the compactified transition kernel is the pushforward of the original
kernel along the inclusion. -/
private lemma outerKernel_apply_coe [BorelSpace (OnePoint S)]
    [BorelSpace (OnePoint (OnePoint S))]
    (μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)) (t : ℝ≥0) (x : OnePoint S) :
    outerKernel μ t (x : OnePoint (OnePoint S)) =
      (μ t x).map (OnePoint.some : OnePoint S → OnePoint (OnePoint S)) := by
  classical
  simp only [outerKernel, Kernel.piecewise_apply]
  have hx : (x : OnePoint (OnePoint S)) ∈
      Set.range (OnePoint.some : OnePoint S → OnePoint (OnePoint S)) := ⟨x, rfl⟩
  simp only [hx, ite_true]
  rw [Kernel.comap_apply]
  simp only [outerRetract, OnePoint.elim_some, id_eq]
  rw [Kernel.map_apply (μ t) OnePoint.continuous_coe.measurable x]

/-- At the new point at infinity, the compactified transition kernel is Dirac at that point. -/
private lemma outerKernel_apply_infty [BorelSpace (OnePoint S)]
    [BorelSpace (OnePoint (OnePoint S))]
    (μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)) (t : ℝ≥0) :
    outerKernel μ t (OnePoint.infty : OnePoint (OnePoint S)) = Measure.dirac OnePoint.infty := by
  classical
  simp only [outerKernel, Kernel.piecewise_apply]
  have hx : (OnePoint.infty : OnePoint (OnePoint S)) ∉
      Set.range (OnePoint.some : OnePoint S → OnePoint (OnePoint S)) :=
    OnePoint.infty_notMem_range_coe
  simp only [hx, ite_false]
  rfl

/-- The compactified transition kernel is a Markov kernel when the original kernels are. -/
private lemma isMarkovKernel_outerKernel [BorelSpace (OnePoint S)]
    [BorelSpace (OnePoint (OnePoint S))]
    {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} (hμ : ∀ t, IsMarkovKernel (μ t)) (t : ℝ≥0) :
    IsMarkovKernel (outerKernel μ t) := by
  classical
  have hμt : IsMarkovKernel (μ t) := hμ t
  have hmap : IsMarkovKernel
      ((μ t).map (OnePoint.some : OnePoint S → OnePoint (OnePoint S))) :=
    Kernel.IsMarkovKernel.map (μ t) OnePoint.continuous_coe.measurable
  have hcomap : IsMarkovKernel
      (Kernel.comap ((μ t).map (OnePoint.some : OnePoint S → OnePoint (OnePoint S)))
        outerRetract outerRetract_continuous.measurable) :=
    Kernel.IsMarkovKernel.comap _ outerRetract_continuous.measurable
  have hconst : IsMarkovKernel
      (Kernel.const (OnePoint (OnePoint S))
        (Measure.dirac (OnePoint.infty : OnePoint (OnePoint S)))) := inferInstance
  unfold outerKernel
  exact Kernel.IsMarkovKernel.piecewise

/-- The compactified transition kernels form a transition semigroup. -/
private lemma isTransitionSemigroup_outerKernel [BorelSpace (OnePoint S)]
    [BorelSpace (OnePoint (OnePoint S))]
    {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} (hμ : Kernel.IsTransitionSemigroup μ) :
    Kernel.IsTransitionSemigroup (outerKernel μ) := by
  refine ⟨fun t ↦ isMarkovKernel_outerKernel hμ.isMarkovKernel t, ?_, ?_⟩
  · apply Kernel.ext
    intro z
    induction z using OnePoint.rec with
    | infty =>
        rw [outerKernel_apply_infty]
        rfl
    | coe x =>
        rw [outerKernel_apply_coe, hμ.zero, Kernel.id_apply]
        rw [Measure.map_dirac' OnePoint.continuous_coe.measurable, Kernel.id_apply]
  · intro s t
    apply Kernel.ext
    intro z
    induction z using OnePoint.rec with
    | infty =>
        rw [outerKernel_apply_infty, Kernel.comp_apply, outerKernel_apply_infty,
          Measure.dirac_bind (outerKernel μ t).measurable, outerKernel_apply_infty]
    | coe x =>
        rw [outerKernel_apply_coe, Kernel.comp_apply, outerKernel_apply_coe,
          hμ.add s t, Kernel.comp_apply]
        rw [Measure.map_bind (μ t).measurable.aemeasurable
          OnePoint.continuous_coe.measurable.aemeasurable]
        rw [Measure.bind_map OnePoint.continuous_coe.measurable.aemeasurable
          (outerKernel μ t).measurable.aemeasurable]
        exact congrArg _ (funext fun y ↦ (outerKernel_apply_coe μ t y).symm)

/-- The compactified transitions are the Feller kernels of the compactified semigroup. -/
private lemma hasFellerKernels_outerKernel [LocallyCompactSpace S] [T2Space S] [BorelSpace (OnePoint S)]
    [BorelSpace (OnePoint (OnePoint S))]
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} (hμ : HasFellerKernels T μ) :
    HasFellerKernels (compactifiedSemigroup T) (outerKernel μ) := by
  refine ⟨isTransitionSemigroup_outerKernel hμ.isTransitionSemigroup, ?_, ?_⟩
  · intro t f x
    have hcoe : Measurable (OnePoint.some : OnePoint S → OnePoint (OnePoint S)) :=
      OnePoint.continuous_coe.measurable
    rw [Kallenberg.Internal.Feller.compactifiedSemigroup_eq_transitionOp hμ t f x]
    simp only [Kernel.transitionOp]
    rw [outerKernel_apply_coe,
      integral_map hcoe.aemeasurable f.toOnePoint.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun y ↦
      (ZeroAtInftyContinuousMap.toOnePoint_coe f y).symm)
  · intro t
    exact outerKernel_apply_infty μ t

end Lift

section Pushforward

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace (OnePoint S)]
  [MeasurableSpace (OnePoint (OnePoint S))]

omit [TopologicalSpace S] in
/-- Pushing transition kernels forward along the inclusion into the second one-point
compactification preserves transition kernels. -/
private lemma hasTransitionKernels_onePoint_coe {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → OnePoint S}
    {k : ℝ≥0 → ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    {k' : ℝ≥0 → ℝ≥0 → Kernel (OnePoint (OnePoint S)) (OnePoint (OnePoint S))}
    (hcoe : Measurable (OnePoint.some : OnePoint S → OnePoint (OnePoint S)))
    (hk : HasTransitionKernels X F k P)
    (hmap : ∀ s t, s ≤ t → ∀ x : OnePoint S,
      k' s t (x : OnePoint (OnePoint S)) =
        (k s t x).map (OnePoint.some : OnePoint S → OnePoint (OnePoint S)))
    (hmarkov : ∀ s t, s ≤ t → IsMarkovKernel (k' s t)) :
    HasTransitionKernels (fun t ω ↦ ((X t ω : OnePoint S) : OnePoint (OnePoint S))) F k' P := by
  refine ⟨?_, hmarkov, ?_⟩
  · intro t
    exact hcoe.comp (hk.adapted t)
  · intro s t hst B hB
    have hpre : MeasurableSet ((OnePoint.some : OnePoint S → OnePoint (OnePoint S)) ⁻¹' B) :=
      hcoe hB
    have hcond := hk.condProb hst hpre
    have hpre_eq : (fun ω ↦ ((X t ω : OnePoint S) : OnePoint (OnePoint S))) ⁻¹' B =
        X t ⁻¹' ((OnePoint.some : OnePoint S → OnePoint (OnePoint S)) ⁻¹' B) := rfl
    rw [hpre_eq]
    refine hcond.trans ?_
    filter_upwards with ω
    rw [hmap s t hst (X s ω)]
    simp only [Measure.real_def, Measure.map_apply hcoe hB]

end Pushforward

section FiltrationEquality

variable {Ω S : Type*} {m : MeasurableSpace Ω} [TopologicalSpace S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] [MeasurableSpace (OnePoint (OnePoint S))]
  [BorelSpace (OnePoint (OnePoint S))]

/-- The filtration induced by a process in `OnePoint S` equals the filtration induced by its
inclusion into `OnePoint (OnePoint S)`. -/
private lemma induced_onePoint_coe_filtration (X : ℝ≥0 → Ω → OnePoint S)
    (hX : ∀ t, Measurable (X t))
    (hX' : ∀ t, Measurable (fun ω ↦ ((X t ω : OnePoint S) : OnePoint (OnePoint S)))) :
    Filtration.induced (fun t ω ↦ ((X t ω : OnePoint S) : OnePoint (OnePoint S))) hX' =
      Filtration.induced X hX := by
  apply Filtration.ext
  funext t
  change (⨆ s ≤ t, MeasurableSpace.comap
      (fun ω ↦ ((X s ω : OnePoint S) : OnePoint (OnePoint S))) inferInstance) =
    (⨆ s ≤ t, MeasurableSpace.comap (X s) inferInstance)
  have hcomap : ∀ s, MeasurableSpace.comap
      (fun ω ↦ ((X s ω : OnePoint S) : OnePoint (OnePoint S))) inferInstance =
      MeasurableSpace.comap (X s) inferInstance := by
    intro s
    have hcoe : MeasurableEmbedding
        (OnePoint.some : OnePoint S → OnePoint (OnePoint S)) :=
      OnePoint.isOpenEmbedding_coe.measurableEmbedding
    calc
      MeasurableSpace.comap (fun ω ↦ ((X s ω : OnePoint S) : OnePoint (OnePoint S))) inferInstance
          = MeasurableSpace.comap
              ((OnePoint.some : OnePoint S → OnePoint (OnePoint S)) ∘ X s) inferInstance := rfl
      _ = (MeasurableSpace.comap (OnePoint.some : OnePoint S → OnePoint (OnePoint S))
            inferInstance).comap (X s) := MeasurableSpace.comap_comp.symm
      _ = (inferInstance : MeasurableSpace (OnePoint S)).comap (X s) := by
            rw [hcoe.comap_eq]
      _ = MeasurableSpace.comap (X s) inferInstance := rfl
  simp_rw [hcomap]

end FiltrationEquality

section LiftProcess

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  [MeasurableSpace (OnePoint (OnePoint S))] [BorelSpace (OnePoint (OnePoint S))]

/-- A Feller process in `OnePoint S` is a Feller process in `OnePoint (OnePoint S)` for the
compactified semigroup and the same filtration. -/
private lemma isFellerProcess_onePoint_coe {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → OnePoint S} (hX : IsFellerProcess T X 𝓕 P) :
    IsFellerProcess (compactifiedSemigroup T)
      (fun t ω ↦ ((X t ω : OnePoint S) : OnePoint (OnePoint S))) 𝓕 P := by
  obtain ⟨μ, hμ, hkX⟩ := hX.exists_kernels
  have hcoe : Measurable (OnePoint.some : OnePoint S → OnePoint (OnePoint S)) :=
    OnePoint.continuous_coe.measurable
  have hμ' : HasFellerKernels (compactifiedSemigroup T) (outerKernel μ) :=
    hasFellerKernels_outerKernel hμ
  have hkX' : HasTransitionKernels
      (fun t ω ↦ ((X t ω : OnePoint S) : OnePoint (OnePoint S))) 𝓕
      (fun s t ↦ outerKernel μ (t - s)) P := by
    refine hasTransitionKernels_onePoint_coe hcoe hkX ?_ ?_
    · intro s t _ x
      exact outerKernel_apply_coe μ (t - s) x
    · intro s t _
      exact hμ'.isTransitionSemigroup.isMarkovKernel (t - s)
  exact ⟨(Kallenberg.isFellerSemigroup_compactifiedSemigroup hX.isFellerSemigroup).1,
    ⟨outerKernel μ, hμ', hkX'⟩⟩

end LiftProcess

end CompactPair

section Target

variable {S S' : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [TopologicalSpace S'] [LocallyCompactSpace S'] [SecondCountableTopology S'] [T2Space S']
  {T₁ : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {T₂ : ℝ≥0 → C₀(S', ℝ) →L[ℝ] C₀(S', ℝ)}

/-- [kallenberg2021], Lemma 33.16, for the pair itself: let `X` and `Y` be independent Feller
processes with semigroups `T₁` and `T₂`. Then `(X, Y)`, with values in `(S ∪ {∞}) × (S' ∪ {∞})`, is
a Feller process, for the filtration generated by the two processes, and its semigroup is the
product `T` of the conservative extensions of `T₁` and `T₂` to the compactifications. So one
component goes on after the other is killed. -/
theorem isFellerProcess_coe_prod_induced [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] [MeasurableSpace (OnePoint S')]
    [BorelSpace (OnePoint S')] [MeasurableSpace (OnePoint (OnePoint S × OnePoint S'))] [BorelSpace (OnePoint (OnePoint S × OnePoint S'))]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 𝓖 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → OnePoint S}
    {Y : ℝ≥0 → Ω → OnePoint S'} (hX : IsFellerProcess T₁ X 𝓕 P) (hY : IsFellerProcess T₂ Y 𝓖 P) (hXm : ∀ t, Measurable (X t))
    (hYm : ∀ t, Measurable (Y t)) (hind : IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P)
    {T : ℝ≥0 → C₀(OnePoint S × OnePoint S', ℝ) →L[ℝ] C₀(OnePoint S × OnePoint S', ℝ)}
    (hT : IsProductSemigroup (compactifiedSemigroup T₁) (compactifiedSemigroup T₂) T) :
    IsFellerProcess T (fun t ω ↦ ((X t ω, Y t ω) : OnePoint S × OnePoint S')) (Filtration.induced X hXm ⊔ Filtration.induced Y hYm) P := by
  have hscS : SecondCountableTopology (OnePoint S) :=
    Kallenberg.Internal.Measure.secondCountableTopology_onePoint S
  have hscS' : SecondCountableTopology (OnePoint S') :=
    Kallenberg.Internal.Measure.secondCountableTopology_onePoint S'
  let compactPairMeasurableSpaceOnePointS : MeasurableSpace (OnePoint (OnePoint S)) :=
    borel (OnePoint (OnePoint S))
  have compactPairBorelSpaceOnePointS : BorelSpace (OnePoint (OnePoint S)) := ⟨rfl⟩
  let compactPairMeasurableSpaceOnePointS' : MeasurableSpace (OnePoint (OnePoint S')) :=
    borel (OnePoint (OnePoint S'))
  have compactPairBorelSpaceOnePointS' : BorelSpace (OnePoint (OnePoint S')) := ⟨rfl⟩
  have hXc : IsFellerProcess (compactifiedSemigroup T₁)
      (fun t ω ↦ ((X t ω : OnePoint S) : OnePoint (OnePoint S))) 𝓕 P :=
    CompactPair.isFellerProcess_onePoint_coe hX
  have hYc : IsFellerProcess (compactifiedSemigroup T₂)
      (fun t ω ↦ ((Y t ω : OnePoint S') : OnePoint (OnePoint S'))) 𝓖 P :=
    CompactPair.isFellerProcess_onePoint_coe hY
  have hcoe : Measurable (OnePoint.some : OnePoint S → OnePoint (OnePoint S)) :=
    OnePoint.continuous_coe.measurable
  have hcoe' : Measurable (OnePoint.some : OnePoint S' → OnePoint (OnePoint S')) :=
    OnePoint.continuous_coe.measurable
  have hXcm : ∀ t, Measurable (fun ω ↦ ((X t ω : OnePoint S) : OnePoint (OnePoint S))) :=
    fun t ↦ hcoe.comp (hXm t)
  have hYcm : ∀ t, Measurable (fun ω ↦ ((Y t ω : OnePoint S') : OnePoint (OnePoint S'))) :=
    fun t ↦ hcoe'.comp (hYm t)
  have hind' : IndepFun
      (fun ω t ↦ ((X t ω : OnePoint S) : OnePoint (OnePoint S)))
      (fun ω t ↦ ((Y t ω : OnePoint S') : OnePoint (OnePoint S'))) P := by
    have hφ : Measurable (fun x : ℝ≥0 → OnePoint S =>
        fun s : ℝ≥0 ↦ ((x s : OnePoint S) : OnePoint (OnePoint S))) := by
      apply Measurable.of_eval
      intro s
      exact hcoe.comp (measurable_pi_apply s)
    have hψ : Measurable (fun y : ℝ≥0 → OnePoint S' =>
        fun s : ℝ≥0 ↦ ((y s : OnePoint S') : OnePoint (OnePoint S'))) := by
      apply Measurable.of_eval
      intro s
      exact hcoe'.comp (measurable_pi_apply s)
    simpa [Function.comp_def] using hind.comp hφ hψ
  have hpair := isFellerProcess_prodMk_induced (S := OnePoint S) (S' := OnePoint S')
    hXc hYc hXcm hYcm hind' hT
  rw [CompactPair.induced_onePoint_coe_filtration X hXm hXcm,
    CompactPair.induced_onePoint_coe_filtration Y hYm hYcm] at hpair
  have hproc : (fun t ω ↦
      (((X t ω : OnePoint S) : OnePoint (OnePoint S))).prodMk
        (((Y t ω : OnePoint S') : OnePoint (OnePoint S')))) =
      (fun t ω ↦ ((↑(X t ω, Y t ω)) : OnePoint (OnePoint S × OnePoint S'))) := by
    funext t ω
    exact CompactPair.prodMk_coe_coe (X t ω) (Y t ω)
  rw [hproc] at hpair
  exact hpair

end Target

end Kallenberg.Internal.OneDimensionalDiffusions
