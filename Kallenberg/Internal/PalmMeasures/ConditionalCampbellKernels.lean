/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmKernelBasic
public import Kallenberg.Internal.PalmMeasures.StandardBorelMeasureSpace
public import Kallenberg.Internal.PalmMeasures.PalmKernelExistence
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Existence of conditional intensities and of iterated Palm kernels

Proof of Theorem 31.12 (i) of [kallenberg2021] and of the existence of the kernels in this theorem,
stated in `Kallenberg.PalmMeasures.PalmCriteria`. A conditional law `μ'` of the pair `(ξ, ζ)` given
`η` has a conditional intensity (`conditionalIntensityKernel μ'`) and a conditional Campbell measure
(`conditionalCampbellKernel μ'`), and both disintegrate Campbell measures of `ξ`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω S T U : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [MeasurableSpace U]

/-- The conditional intensity obtained by integrating the first coordinate of a conditional law on
`BoundedlyFiniteMeasure S × U`. -/
noncomputable def conditionalIntensityKernel (μ' : Kernel T (BoundedlyFiniteMeasure S × U)) : Kernel T S :=
  (BoundedlyFiniteMeasure.evalKernel (S := S)) ∘ₖ μ'.fst

omit [LocalizedSpace S] in
/-- Evaluating the conditional-intensity kernel is binding the first-coordinate evaluation. -/
theorem conditionalIntensityKernel_apply (μ' : Kernel T (BoundedlyFiniteMeasure S × U)) (t : T) :
    conditionalIntensityKernel μ' t = (μ' t).bind fun z ↦ (z.1 : Measure S) := by
  change (μ'.fst t).bind (BoundedlyFiniteMeasure.evalKernel (S := S)) = _
  rw [Kernel.fst_apply]
  exact Measure.bind_map measurable_fst.aemeasurable (Kernel.aemeasurable _)

/-- The conditional-intensity kernel is s-finite. -/
theorem isSFiniteKernel_conditionalIntensityKernel (μ' : Kernel T (BoundedlyFiniteMeasure S × U)) [IsMarkovKernel μ'] :
    IsSFiniteKernel (conditionalIntensityKernel μ') := by
  let _ : IsSFiniteKernel (BoundedlyFiniteMeasure.evalKernel (S := S)) :=
    BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
  unfold conditionalIntensityKernel
  infer_instance

/-- The Campbell kernel of the first coordinate, marked by the second coordinate. -/
noncomputable def markedCampbellKernel : Kernel (BoundedlyFiniteMeasure S × U) (S × U) :=
  ((BoundedlyFiniteMeasure.evalKernel (S := S)).comap Prod.fst measurable_fst) ⊗ₖ
    Kernel.deterministic (fun q : (BoundedlyFiniteMeasure S × U) × S ↦ q.1.2) measurable_fst.snd

private theorem markedCampbellKernel_apply (z : BoundedlyFiniteMeasure S × U) :
    markedCampbellKernel (S := S) z = (z.1 : Measure S).map fun s ↦ (s, z.2) := by
  have hEval : IsSFiniteKernel (BoundedlyFiniteMeasure.evalKernel (S := S)) :=
    BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
  have hEvalFst : IsSFiniteKernel
      ((BoundedlyFiniteMeasure.evalKernel (S := S)).comap
        (Prod.fst : BoundedlyFiniteMeasure S × U → BoundedlyFiniteMeasure S)
          (@measurable_fst (BoundedlyFiniteMeasure S) U inferInstance inferInstance)) :=
    Kernel.IsSFiniteKernel.comap
      (κ := BoundedlyFiniteMeasure.evalKernel (S := S)) (g := (Prod.fst : BoundedlyFiniteMeasure S × U → BoundedlyFiniteMeasure S))
      (@measurable_fst (BoundedlyFiniteMeasure S) U inferInstance inferInstance)
  refine (Measure.ext_iff_lintegral _).2 fun f hf ↦ ?_
  rw [markedCampbellKernel, Kernel.lintegral_compProd _ _ _ hf]
  have hsmap : Measurable (fun s : S ↦ (s, z.2)) := measurable_id.prodMk measurable_const
  conv_rhs => rw [lintegral_map hf hsmap]
  refine lintegral_congr fun s ↦ ?_
  rw [Kernel.deterministic_apply measurable_fst.snd]
  exact lintegral_dirac' _ (hf.comp measurable_prodMk_left)

/-- The conditional Campbell kernel of the first coordinate, marked by the second coordinate. -/
noncomputable def conditionalCampbellKernel (μ' : Kernel T (BoundedlyFiniteMeasure S × U)) :
    Kernel T (S × U) := markedCampbellKernel ∘ₖ μ'

omit [LocalizedSpace S] in
/-- The conditional Campbell kernel is s-finite. -/
theorem isSFiniteKernel_conditionalCampbellKernel (μ' : Kernel T (BoundedlyFiniteMeasure S × U)) [IsMarkovKernel μ'] :
    IsSFiniteKernel (conditionalCampbellKernel μ') := by
  let _ : IsSFiniteKernel (markedCampbellKernel (S := S) (U := U)) := by
    unfold markedCampbellKernel
    infer_instance
  unfold conditionalCampbellKernel
  infer_instance

/-- Evaluating the conditional Campbell kernel gives the fibre-wise Campbell measure. -/
theorem conditionalCampbellKernel_apply (μ' : Kernel T (BoundedlyFiniteMeasure S × U)) (t : T) :
    conditionalCampbellKernel μ' t =
      campbellMeasure (fun z : BoundedlyFiniteMeasure S × U ↦ (z.1 : Measure S)) Prod.snd (μ' t) := by
  rw [conditionalCampbellKernel, Kernel.comp_apply, campbellMeasure]
  congr 1
  funext z
  exact markedCampbellKernel_apply z

/-- Step for Theorem 31.12 of [kallenberg2021]: the conditional intensity of a conditional law of
`(ξ, ζ)` given `η`, with the law of `η`, disintegrates the Campbell measure of `(ξ, η)`. -/
theorem map_swap_campbellMeasure_eq_compProd_conditionalIntensityKernel
    [IsProbabilityMeasure P] {ξ : Ω → Measure S} {η : Ω → T} {ζ : Ω → U}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    {μ' : Kernel T (BoundedlyFiniteMeasure S × U)} [IsMarkovKernel μ']
    (hμ' : HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P) :
    (campbellMeasure ξ η P).map Prod.swap = P.map η ⊗ₘ conditionalIntensityKernel μ' := by
  let X : Ω → BoundedlyFiniteMeasure S × U := fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)
  have hX : Measurable X :=
    (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable).prodMk hζ
  have hρ : IsSFiniteKernel (conditionalIntensityKernel μ') :=
    isSFiniteKernel_conditionalIntensityKernel μ'
  refine (Measure.ext_iff_lintegral _).2 fun f hf ↦ ?_
  let F : T × (BoundedlyFiniteMeasure S × U) → ℝ≥0∞ := fun q ↦
    ∫⁻ s, f (q.1, s) ∂(q.2.1 : Measure S)
  have hF : Measurable F := by
    let K : Kernel (T × (BoundedlyFiniteMeasure S × U)) S :=
      (BoundedlyFiniteMeasure.evalKernel (S := S)).comap (fun q ↦ q.2.1)
        (measurable_fst.comp measurable_snd)
    have hK : IsSFiniteKernel K := by
      have hEval : IsSFiniteKernel (BoundedlyFiniteMeasure.evalKernel (S := S)) :=
        BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
      exact Kernel.IsSFiniteKernel.comap
        (κ := BoundedlyFiniteMeasure.evalKernel (S := S)) (g := fun q : T × (BoundedlyFiniteMeasure S × U) ↦ q.2.1)
        (measurable_fst.comp measurable_snd)
    have hG : Measurable (fun r : (T × (BoundedlyFiniteMeasure S × U)) × S ↦ f (r.1.1, r.2)) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact hG.lintegral_kernel_prod_right' (κ := K)
  calc
    ∫⁻ z : T × S, f z ∂((campbellMeasure ξ η P).map Prod.swap)
        = ∫⁻ z : S × T, f (Prod.swap z) ∂(campbellMeasure ξ η P) :=
          lintegral_map hf measurable_swap
    _ = ∫⁻ ω, ∫⁻ s, f (η ω, s) ∂(ξ ω) ∂P :=
          lintegral_campbellMeasure hξ hη (hf.comp measurable_swap)
    _ = ∫⁻ ω, F (η ω, X ω) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
          change (∫⁻ s, f (η ω, s) ∂(ξ ω)) =
            ∫⁻ s, f (η ω, s) ∂((ξ ω).boundedlyFiniteVersion : Measure S)
          rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω]
    _ = ∫⁻ q, F q ∂(P.map fun ω ↦ (η ω, X ω)) := (lintegral_map hF (hη.prodMk hX)).symm
    _ = ∫⁻ q, F q ∂(P.map η ⊗ₘ μ') := by rw [hμ'.map_eq]
    _ = ∫⁻ t, ∫⁻ z, F (t, z) ∂(μ' t) ∂(P.map η) := Measure.lintegral_compProd hF
    _ = ∫⁻ t, ∫⁻ s, f (t, s) ∂(conditionalIntensityKernel μ' t) ∂(P.map η) := by
          refine lintegral_congr fun t ↦ ?_
          rw [conditionalIntensityKernel_apply]
          symm
          exact Measure.lintegral_bind
            ((BoundedlyFiniteMeasure.measurableEmbedding_val (S := S)).measurable.comp
              measurable_fst).aemeasurable (hf.comp measurable_prodMk_left).aemeasurable
    _ = ∫⁻ z : T × S, f z ∂(P.map η ⊗ₘ conditionalIntensityKernel μ') :=
          (Measure.lintegral_compProd hf).symm

/-- Step for Theorem 31.12 of [kallenberg2021]: the conditional Campbell measure of a conditional
law of `(ξ, ζ)` given `η`, with the law of `η`, disintegrates the Campbell measure of `ξ` and of the
pair `(η, ζ)`. -/
theorem compProd_conditionalCampbellKernel_eq_map
    [IsProbabilityMeasure P] {ξ : Ω → Measure S} {η : Ω → T} {ζ : Ω → U}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    {μ' : Kernel T (BoundedlyFiniteMeasure S × U)} [IsMarkovKernel μ']
    (hμ' : HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P) :
    P.map η ⊗ₘ conditionalCampbellKernel μ' =
      (campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P).map
        (fun z : S × (T × U) ↦ (z.2.1, (z.1, z.2.2))) := by
  let X : Ω → BoundedlyFiniteMeasure S × U := fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)
  have hX : Measurable X :=
    (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable).prodMk hζ
  have hR : IsSFiniteKernel (conditionalCampbellKernel μ') :=
    isSFiniteKernel_conditionalCampbellKernel μ'
  have hRand (t : T) : IsRandomMeasure
      (fun z : BoundedlyFiniteMeasure S × U ↦ (z.1 : Measure S)) (μ' t) := by
    refine ⟨(BoundedlyFiniteMeasure.measurableEmbedding_val (S := S)).measurable.comp measurable_fst,
      Eventually.of_forall fun z ↦ z.1.2⟩
  refine (Measure.ext_iff_lintegral _).2 fun f hf ↦ ?_
  let F : T × (BoundedlyFiniteMeasure S × U) → ℝ≥0∞ := fun q ↦
    ∫⁻ s, f (q.1, (s, q.2.2)) ∂(q.2.1 : Measure S)
  have hF : Measurable F := by
    let K : Kernel (T × (BoundedlyFiniteMeasure S × U)) S :=
      (BoundedlyFiniteMeasure.evalKernel (S := S)).comap (fun q ↦ q.2.1)
        (measurable_fst.comp measurable_snd)
    have hK : IsSFiniteKernel K := by
      have hEval : IsSFiniteKernel (BoundedlyFiniteMeasure.evalKernel (S := S)) :=
        BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
      exact Kernel.IsSFiniteKernel.comap
        (κ := BoundedlyFiniteMeasure.evalKernel (S := S))
        (g := fun q : T × (BoundedlyFiniteMeasure S × U) ↦ q.2.1)
        (measurable_fst.comp measurable_snd)
    have hG : Measurable (fun r : (T × (BoundedlyFiniteMeasure S × U)) × S ↦
        f (r.1.1, (r.2, r.1.2.2))) := by
      exact hf.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    exact hG.lintegral_kernel_prod_right' (κ := K)
  have hrearr : Measurable (fun z : S × (T × U) ↦ (z.2.1, (z.1, z.2.2))) :=
    measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  calc
    ∫⁻ y, f y ∂(P.map η ⊗ₘ conditionalCampbellKernel μ')
        = ∫⁻ t, ∫⁻ y, f (t, y) ∂(conditionalCampbellKernel μ' t) ∂(P.map η) :=
          Measure.lintegral_compProd hf
    _ = ∫⁻ t, ∫⁻ z, F (t, z) ∂(μ' t) ∂(P.map η) := by
          refine lintegral_congr fun t ↦ ?_
          rw [conditionalCampbellKernel_apply]
          exact lintegral_campbellMeasure (hRand t) measurable_snd (hf.comp measurable_prodMk_left)
    _ = ∫⁻ q, F q ∂(P.map η ⊗ₘ μ') := (Measure.lintegral_compProd hF).symm
    _ = ∫⁻ q, F q ∂(P.map fun ω ↦ (η ω, X ω)) := by rw [hμ'.map_eq]
    _ = ∫⁻ ω, F (η ω, X ω) ∂P := lintegral_map hF (hη.prodMk hX)
    _ = ∫⁻ ω, ∫⁻ s, f (η ω, (s, ζ ω)) ∂(ξ ω) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
          change (∫⁻ s, f (η ω, (s, ζ ω)) ∂((ξ ω).boundedlyFiniteVersion : Measure S)) =
            ∫⁻ s, f (η ω, (s, ζ ω)) ∂(ξ ω)
          rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω]
    _ = ∫⁻ z : S × (T × U), f (z.2.1, (z.1, z.2.2)) ∂
          (campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P) :=
          (lintegral_campbellMeasure hξ (hη.prodMk hζ) (hf.comp hrearr)).symm
    _ = ∫⁻ y, f y ∂((campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P).map
          (fun z : S × (T × U) ↦ (z.2.1, (z.1, z.2.2)))) :=
          (lintegral_map hf hrearr).symm

/-- The disintegration of the joint Campbell measure also factors through the conditional
intensity and the index-swapped conditional mark kernel. -/
theorem compProd_conditionalIntensityKernel_swap_eq_map_campbellMeasure
    [IsProbabilityMeasure P] {ξ : Ω → Measure S} {η : Ω → T} {ζ : Ω → U}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    [SigmaFinite (campbellMeasure ξ η P)]
    {μ' : Kernel T (BoundedlyFiniteMeasure S × U)} [IsMarkovKernel μ']
    (hμ' : HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P)
    {α : Kernel (S × T) U} [IsMarkovKernel α]
    (hα : campbellMeasure ξ η P ⊗ₘ α =
      (campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P).map MeasurableEquiv.prodAssoc.symm) :
    P.map η ⊗ₘ (conditionalIntensityKernel μ' ⊗ₖ α.comap Prod.swap measurable_swap) =
      (campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P).map
        (fun z : S × (T × U) ↦ (z.2.1, (z.1, z.2.2))) := by
  let β := α.comap Prod.swap measurable_swap
  let q : (S × T) × U → T × (S × U) := fun z ↦ (z.1.2, (z.1.1, z.2))
  have hρ : IsSFiniteKernel (conditionalIntensityKernel μ') :=
    isSFiniteKernel_conditionalIntensityKernel μ'
  have hq : Measurable q := measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
  have hD : (campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P).map
      (fun z : S × (T × U) ↦ (z.2.1, (z.1, z.2.2))) =
      (campbellMeasure ξ η P ⊗ₘ α).map q := by
    rw [hα, Measure.map_map hq (MeasurableEquiv.measurable _)]
    rfl
  rw [hD]
  refine (Measure.ext_iff_lintegral _).2 fun f hf ↦ ?_
  let F : (S × T) × U → ℝ≥0∞ := fun z ↦ f (q z)
  have hF : Measurable F := hf.comp hq
  let G : T × S → ℝ≥0∞ := fun z ↦ ∫⁻ u, f (z.1, (z.2, u)) ∂(β z)
  have hG : Measurable G := by
    let H : (T × S) × U → ℝ≥0∞ := fun z ↦ f (z.1.1, (z.1.2, z.2))
    have hH : Measurable H := hf.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd))
    exact hH.lintegral_kernel_prod_right' (κ := β)
  calc
    ∫⁻ y, f y ∂(P.map η ⊗ₘ (conditionalIntensityKernel μ' ⊗ₖ β))
        = ∫⁻ t, ∫⁻ y, f (t, y) ∂((conditionalIntensityKernel μ' ⊗ₖ β) t) ∂(P.map η) :=
          Measure.lintegral_compProd hf
    _ = ∫⁻ t, ∫⁻ s, ∫⁻ u, f (t, (s, u)) ∂(β (t, s))
          ∂(conditionalIntensityKernel μ' t) ∂(P.map η) := by
          refine lintegral_congr fun t ↦ ?_
          exact Kernel.lintegral_compProd _ _ _ (hf.comp measurable_prodMk_left)
    _ = ∫⁻ z : T × S, G z ∂(P.map η ⊗ₘ conditionalIntensityKernel μ') :=
          (Measure.lintegral_compProd hG).symm
    _ = ∫⁻ z : T × S, G z ∂((campbellMeasure ξ η P).map Prod.swap) := by
          rw [map_swap_campbellMeasure_eq_compProd_conditionalIntensityKernel hξ hη hζ hμ']
    _ = ∫⁻ z : S × T, G (Prod.swap z) ∂(campbellMeasure ξ η P) :=
          lintegral_map hG measurable_swap
    _ = ∫⁻ z : S × T, ∫⁻ u, F (z, u) ∂(α z) ∂(campbellMeasure ξ η P) := by
          simp [G, F, q, β, Kernel.comap_apply]
    _ = ∫⁻ z, F z ∂(campbellMeasure ξ η P ⊗ₘ α) := (Measure.lintegral_compProd hF).symm
    _ = ∫⁻ y, f y ∂((campbellMeasure ξ η P ⊗ₘ α).map q) := (lintegral_map hf hq).symm

/-- Uniqueness of s-finite disintegration identifies the conditional Campbell kernel with the
conditional intensity product of the index-swapped mark kernel, almost everywhere. -/
theorem ae_conditionalCampbellKernel_eq_compProd_swap
    [IsProbabilityMeasure P] [StandardBorelSpace S] [StandardBorelSpace U]
    {ξ : Ω → Measure S} {η : Ω → T} {ζ : Ω → U}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    [SigmaFinite (campbellMeasure ξ η P)]
    {μ' : Kernel T (BoundedlyFiniteMeasure S × U)} [IsMarkovKernel μ']
    (hμ' : HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P)
    {α : Kernel (S × T) U} [IsMarkovKernel α]
    (hα : campbellMeasure ξ η P ⊗ₘ α =
      (campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P).map MeasurableEquiv.prodAssoc.symm) :
    ∀ᵐ t ∂(P.map η), conditionalCampbellKernel μ' t =
      (conditionalIntensityKernel μ' ⊗ₖ α.comap Prod.swap measurable_swap) t := by
  have hR : IsSFiniteKernel (conditionalCampbellKernel μ') :=
    isSFiniteKernel_conditionalCampbellKernel μ'
  have hρ : IsSFiniteKernel (conditionalIntensityKernel μ') :=
    isSFiniteKernel_conditionalIntensityKernel μ'
  apply Kallenberg.Internal.Measure.ae_eq_of_compProd_eq_of_isSFiniteKernel
  rw [compProd_conditionalCampbellKernel_eq_map hξ hη hζ hμ',
    compProd_conditionalIntensityKernel_swap_eq_map_campbellMeasure hξ hη hζ hμ' hα]

/-- Step for Theorem 31.12 (i) of [kallenberg2021]: for almost every value of the condition, the
conditional intensity is σ-finite. -/
theorem ae_sigmaFinite_conditionalIntensityKernel
    [IsProbabilityMeasure P] {ξ : Ω → Measure S} {η : Ω → T} {ζ : Ω → U}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    [SigmaFinite (campbellMeasure ξ η P)] {μ' : Kernel T (BoundedlyFiniteMeasure S × U)} [IsMarkovKernel μ']
    (hμ' : HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P) :
    ∀ᵐ t ∂(P.map η), SigmaFinite (conditionalIntensityKernel μ' t) := by
  let ρ := conditionalIntensityKernel μ'
  have hρ : IsSFiniteKernel ρ := isSFiniteKernel_conditionalIntensityKernel μ'
  obtain ⟨w, hwpos, hwm, hwint⟩ :=
    exists_pos_lintegral_lt_of_sigmaFinite (campbellMeasure ξ η P) one_ne_zero
  let f : T × S → ℝ≥0∞ := fun z ↦ (w (z.2, z.1) : ℝ≥0∞)
  have hf : Measurable f := measurable_coe_nnreal_ennreal.comp (hwm.comp measurable_swap)
  have hInt : ∫⁻ t, ∫⁻ s, f (t, s) ∂(ρ t) ∂(P.map η) < ∞ := by
    rw [← Measure.lintegral_compProd hf,
      ← map_swap_campbellMeasure_eq_compProd_conditionalIntensityKernel hξ hη hζ hμ']
    rw [lintegral_map hf measurable_swap]
    exact hwint.trans_le le_top
  have hIntMeas : Measurable fun t ↦ ∫⁻ s, f (t, s) ∂(ρ t) := hf.lintegral_kernel_prod_right'
  have hAe : ∀ᵐ t ∂(P.map η), ∫⁻ s, f (t, s) ∂(ρ t) < ∞ := ae_lt_top hIntMeas hInt.ne
  filter_upwards [hAe] with t ht
  exact sigmaFinite_of_exists_pos_lintegral_lt_top (ρ t) (fun s ↦ f (t, s))
    (hf.comp measurable_prodMk_left) (fun s ↦ by
      change 0 < (w (s, t) : ℝ≥0∞)
      exact_mod_cast hwpos (s, t)) ht

/-- [kallenberg2021], Theorem 31.12 (i): the conditional intensity associated with a conditional
law of the random measure and an auxiliary mark is almost surely σ-finite. -/
theorem ae_sigmaFinite_bind_condDistrib
    [IsProbabilityMeasure P] [StandardBorelSpace S] [StandardBorelSpace T] [StandardBorelSpace U]
    {ξ : Ω → Measure S} {η : Ω → T} {ζ : Ω → U}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    [SigmaFinite (campbellMeasure ξ η P)] {μ' : Kernel T (BoundedlyFiniteMeasure S × U)} [IsMarkovKernel μ']
    (hμ' : HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P) :
    ∀ᵐ ω ∂P, SigmaFinite ((μ' (η ω)).bind fun z ↦ (z.1 : Measure S)) := by
  filter_upwards [ae_of_ae_map hη.aemeasurable
    (ae_sigmaFinite_conditionalIntensityKernel hξ hη hζ hμ')] with ω hω
  rw [← conditionalIntensityKernel_apply]
  exact hω

/-- [kallenberg2021], before Theorem 31.12: the outer Palm kernel, its conditional mark kernel,
a conditional law of the random measure and mark, and the iterated inner Palm kernels exist. -/
theorem exists_iterated_palmKernels
    [IsProbabilityMeasure P] [StandardBorelSpace S] [StandardBorelSpace T] [StandardBorelSpace U]
    {ξ : Ω → Measure S} {η : Ω → T} {ζ : Ω → U}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    [SigmaFinite (campbellMeasure ξ η P)] {ν : Measure S} (hν : IsSupportingMeasure ν ξ P) :
    ∃ (κ : Kernel S (T × U)) (α : Kernel (S × T) U)
      (μ' : Kernel T (BoundedlyFiniteMeasure S × U)) (β : Kernel (T × S) U),
      IsMarkovKernel α ∧ IsMarkovKernel μ' ∧ IsMarkovKernel β ∧
      IsPalmKernel κ ν ξ (fun ω ↦ (η ω, ζ ω)) P ∧
      (∀ᵐ s ∂ν, κ s = (κ.fst ⊗ₖ α) s) ∧
      HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P ∧
      ∀ᵐ t ∂(P.map η), IsPalmKernel (β.comap (Prod.mk t) measurable_prodMk_left)
        ((μ' t).bind fun z ↦ (z.1 : Measure S))
        (fun z : BoundedlyFiniteMeasure S × U ↦ (z.1 : Measure S)) Prod.snd (μ' t) := by
  let D := campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P
  have hDmap : D.map (fun z : S × (T × U) ↦ (z.1, z.2.1)) = campbellMeasure ξ η P := by
    simpa [D, Function.comp_def] using
      (map_campbellMeasure_prodMk hξ (hη.prodMk hζ) (g := Prod.fst) measurable_fst)
  have hForget : Measurable (fun z : S × (T × U) ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  let _ : SigmaFinite D := SigmaFinite.of_map D hForget.aemeasurable (by
    rw [hDmap]
    infer_instance)
  let E := D.map MeasurableEquiv.prodAssoc.symm
  let _ : SigmaFinite E := by
    dsimp [E]
    exact MeasurableEquiv.sigmaFinite_map MeasurableEquiv.prodAssoc.symm
  have hEfst : E.fst = campbellMeasure ξ η P := by
    change (D.map MeasurableEquiv.prodAssoc.symm).fst = campbellMeasure ξ η P
    rw [Measure.fst, Measure.map_map measurable_fst (MeasurableEquiv.measurable _)]
    exact hDmap
  let _ : SigmaFinite E.fst := by
    rw [hEfst]
    infer_instance
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let _ : Nonempty U := ⟨ζ (Classical.choice hΩ)⟩
  obtain ⟨α, hαMarkov, hαE⟩ :=
    Measure.exists_isMarkovKernel_fst_compProd_eq E (Or.inl inferInstance)
  let _ : IsMarkovKernel α := hαMarkov
  have hα : campbellMeasure ξ η P ⊗ₘ α = D.map MeasurableEquiv.prodAssoc.symm := by
    change campbellMeasure ξ η P ⊗ₘ α = E
    rw [← hEfst]
    exact hαE
  have hαJoint := isJointlySigmaFinite_of_isMarkovKernel α
  let _ : SigmaFinite ν := hν.sigmaFinite
  obtain ⟨δ, hδ⟩ :=
    exists_isPalmKernel_of_absolutelyContinuous hξ hη ν hν.absolutelyContinuous_intensity
  let _ : IsSFiniteKernel δ := hδ.isSFiniteKernel
  let κ : Kernel S (T × U) := δ ⊗ₖ α
  have hκJoint : Kernel.IsJointlySigmaFinite κ := hδ.isJointlySigmaFinite.compProd δ α hαJoint
  have hκCamp : D = ν ⊗ₘ κ := by
    apply MeasurableEquiv.prodAssoc.symm.map_measurableEquiv_injective
    change D.map MeasurableEquiv.prodAssoc.symm =
      (ν ⊗ₘ (δ ⊗ₖ α)).map MeasurableEquiv.prodAssoc.symm
    rw [Measure.compProd_assoc, ← hδ.campbellMeasure_eq]
    exact hα.symm
  have hκ : IsPalmKernel κ ν ξ (fun ω ↦ (η ω, ζ ω)) P := by
    refine ⟨hν.sigmaFinite, ?_, hκJoint, hκCamp⟩
    dsimp [κ]
    infer_instance
  have hκfst : κ.fst = δ := by
    dsimp [κ]
    exact Kernel.fst_compProd δ α
  have hκself : ∀ᵐ s ∂ν, κ s = (κ.fst ⊗ₖ α) s := by
    filter_upwards [] with s
    rw [hκfst]
  let _ : StandardBorelSpace (BoundedlyFiniteMeasure S) :=
    standardBorelSpace_boundedlyFiniteMeasure
  let _ : Nonempty (BoundedlyFiniteMeasure S × U) :=
    ⟨⟨⟨0, inferInstance⟩, Classical.choice (inferInstance : Nonempty U)⟩⟩
  let X : Ω → BoundedlyFiniteMeasure S × U := fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)
  have hX : Measurable X :=
    (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable).prodMk hζ
  let μ' : Kernel T (BoundedlyFiniteMeasure S × U) := condDistrib X η P
  let _ : IsMarkovKernel μ' := by
    dsimp [μ']
    infer_instance
  have hμ' : HasCondDistrib X η μ' P := by
    refine ⟨(hη.prodMk hX).aemeasurable, ?_⟩
    exact (compProd_map_condDistrib hη.aemeasurable hX.aemeasurable).symm
  let β : Kernel (T × S) U := α.comap Prod.swap measurable_swap
  let _ : IsMarkovKernel β := by
    dsimp [β]
    infer_instance
  have hβeq : ∀ᵐ t ∂(P.map η), conditionalCampbellKernel μ' t =
      (conditionalIntensityKernel μ' ⊗ₖ β) t := by
    exact ae_conditionalCampbellKernel_eq_compProd_swap hξ hη hζ hμ' hα
  have hρσ : ∀ᵐ t ∂(P.map η), SigmaFinite (conditionalIntensityKernel μ' t) :=
    ae_sigmaFinite_conditionalIntensityKernel hξ hη hζ hμ'
  have hρfin : IsSFiniteKernel (conditionalIntensityKernel μ') :=
    isSFiniteKernel_conditionalIntensityKernel μ'
  have hInner : ∀ᵐ t ∂(P.map η), IsPalmKernel (β.comap (Prod.mk t) measurable_prodMk_left)
      ((μ' t).bind fun z ↦ (z.1 : Measure S))
      (fun z : BoundedlyFiniteMeasure S × U ↦ (z.1 : Measure S)) Prod.snd (μ' t) := by
    filter_upwards [hβeq, hρσ] with t ht hσt
    rw [← conditionalIntensityKernel_apply]
    refine ⟨hσt, inferInstance, isJointlySigmaFinite_of_isMarkovKernel _, ?_⟩
    · rw [← conditionalCampbellKernel_apply, ht, Kernel.compProd_apply_eq_compProd_sectR]
      rfl
  exact ⟨κ, α, μ', β, hαMarkov, inferInstance, inferInstance, hκ, hκself, hμ', hInner⟩

end Kallenberg.Internal.PalmMeasures
