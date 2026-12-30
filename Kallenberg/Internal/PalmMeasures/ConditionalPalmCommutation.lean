/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.ConditionalCampbellKernels

/-! # Auxiliary results: Conditioning and Palm measures commute

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmCriteria`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω S T U : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace U] [StandardBorelSpace U]
  {ξ : Ω → Measure S} {η : Ω → T} {ζ : Ω → U}

omit [IsProbabilityMeasure P] [StandardBorelSpace S] [StandardBorelSpace T]
  [StandardBorelSpace U] in
/-- The first marginal of a joint Palm kernel disintegrates the Campbell measure of the first
mark. -/
private theorem campbellMeasure_eq_compProd_fst {ν : Measure S} {κ : Kernel S (T × U)}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    (hκ : IsPalmKernel κ ν ξ (fun ω ↦ (η ω, ζ ω)) P) :
    campbellMeasure ξ η P = ν ⊗ₘ κ.fst := by
  let _ : SigmaFinite ν := hκ.sigmaFinite
  let _ : IsSFiniteKernel κ := hκ.isSFiniteKernel
  have hDmap : (campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P).map
      (fun z : S × (T × U) ↦ (z.1, z.2.1)) = campbellMeasure ξ η P := by
    simpa [Function.comp_def] using
      (map_campbellMeasure_prodMk hξ (hη.prodMk hζ) (g := Prod.fst) measurable_fst)
  rw [← hDmap, hκ.campbellMeasure_eq]
  exact Kallenberg.Internal.Measure.compProd_map_fst ν κ

omit [IsProbabilityMeasure P] [StandardBorelSpace S] [StandardBorelSpace T]
  [StandardBorelSpace U] in
/-- An almost-everywhere iterated factorization of a joint Palm kernel gives a factorization of
its reassociated joint Campbell measure. -/
private theorem compProd_eq_map_prodAssoc_of_ae {ν : Measure S} {κ : Kernel S (T × U)}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    (hκ : IsPalmKernel κ ν ξ (fun ω ↦ (η ω, ζ ω)) P)
    {α : Kernel (S × T) U} [IsMarkovKernel α]
    (hα : ∀ᵐ s ∂ν, κ s = (κ.fst ⊗ₖ α) s) :
    campbellMeasure ξ η P ⊗ₘ α =
      (campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P).map MeasurableEquiv.prodAssoc.symm := by
  let _ : SigmaFinite ν := hκ.sigmaFinite
  let _ : IsSFiniteKernel κ := hκ.isSFiniteKernel
  have hC : campbellMeasure ξ η P = ν ⊗ₘ κ.fst :=
    campbellMeasure_eq_compProd_fst hξ hη hζ hκ
  calc
    campbellMeasure ξ η P ⊗ₘ α = (ν ⊗ₘ κ.fst) ⊗ₘ α := by rw [← hC]
    _ = (ν ⊗ₘ (κ.fst ⊗ₖ α)).map MeasurableEquiv.prodAssoc.symm :=
      Measure.compProd_assoc.symm
    _ = (ν ⊗ₘ κ).map MeasurableEquiv.prodAssoc.symm := by
      rw [Kallenberg.Internal.Measure.compProd_congr_of_ae hα]
    _ = (campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P).map MeasurableEquiv.prodAssoc.symm := by
      rw [← hκ.campbellMeasure_eq]

omit [IsProbabilityMeasure P] [StandardBorelSpace S] [StandardBorelSpace T]
  [StandardBorelSpace U] in
/-- The inner Palm identity is an almost-everywhere factorization of the conditional Campbell
kernel by the conditional intensity and the index-swapped mark kernel. -/
private theorem ae_conditionalCampbellKernel_eq_compProd_comap_swap
    {μ' : Kernel T (BoundedlyFiniteMeasure S × U)} [IsMarkovKernel μ']
    {β : Kernel (T × S) U} [IsMarkovKernel β]
    (hβ : ∀ᵐ t ∂(P.map η), IsPalmKernel (β.comap (Prod.mk t) measurable_prodMk_left)
      ((μ' t).bind fun z ↦ (z.1 : Measure S))
      (fun z : BoundedlyFiniteMeasure S × U ↦ (z.1 : Measure S)) Prod.snd (μ' t)) :
    ∀ᵐ t ∂(P.map η), conditionalCampbellKernel μ' t =
      (conditionalIntensityKernel μ' ⊗ₖ β) t := by
  let _ : IsSFiniteKernel (conditionalIntensityKernel μ') :=
    isSFiniteKernel_conditionalIntensityKernel μ'
  filter_upwards [hβ] with t ht
  rw [conditionalCampbellKernel_apply, Kernel.compProd_apply_eq_compProd_sectR,
    conditionalIntensityKernel_apply, ht.campbellMeasure_eq]
  rfl

omit [StandardBorelSpace S] [StandardBorelSpace T] [StandardBorelSpace U] in
/-- The conditional Palm factorization, transported to the original coordinate order, is a
second disintegration of the reassociated joint Campbell measure. -/
private theorem compProd_comap_swap_eq_map_prodAssoc
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    [SigmaFinite (campbellMeasure ξ η P)]
    {μ' : Kernel T (BoundedlyFiniteMeasure S × U)} [IsMarkovKernel μ']
    (hμ' : HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P)
    {β : Kernel (T × S) U} [IsMarkovKernel β]
    (hβ : ∀ᵐ t ∂(P.map η), IsPalmKernel (β.comap (Prod.mk t) measurable_prodMk_left)
      ((μ' t).bind fun z ↦ (z.1 : Measure S))
      (fun z : BoundedlyFiniteMeasure S × U ↦ (z.1 : Measure S)) Prod.snd (μ' t)) :
    campbellMeasure ξ η P ⊗ₘ β.comap (Prod.swap : S × T → T × S) measurable_swap =
      (campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P).map MeasurableEquiv.prodAssoc.symm := by
  let _ : IsSFiniteKernel (conditionalIntensityKernel μ') :=
    isSFiniteKernel_conditionalIntensityKernel μ'
  let _ : IsSFiniteKernel (conditionalCampbellKernel μ') :=
    isSFiniteKernel_conditionalCampbellKernel μ'
  have hIter := ae_conditionalCampbellKernel_eq_compProd_comap_swap hβ
  have h12 : (campbellMeasure ξ η P).map Prod.swap =
      P.map η ⊗ₘ conditionalIntensityKernel μ' :=
    map_swap_campbellMeasure_eq_compProd_conditionalIntensityKernel hξ hη hζ hμ'
  have h132 : (P.map η ⊗ₘ conditionalCampbellKernel μ').map
      (fun z : T × (S × U) ↦ ((z.2.1, z.1), z.2.2)) =
      (campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P).map MeasurableEquiv.prodAssoc.symm := by
    rw [compProd_conditionalCampbellKernel_eq_map hξ hη hζ hμ',
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [← h132, Kallenberg.Internal.Measure.compProd_congr_of_ae hIter,
    ← Measure.compProd_assoc', Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _),
    ← h12, ← Kallenberg.Internal.Measure.compProd_comap_swap_map]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  let F : (S × T) × U → (S × T) × U :=
    (fun z : T × (S × U) ↦ ((z.2.1, z.1), z.2.2)) ∘
      (MeasurableEquiv.prodAssoc : (T × S) × U ≃ᵐ T × (S × U)) ∘
        (fun x : (S × T) × U ↦ ((x.1.2, x.1.1), x.2))
  change _ = Measure.map F _
  have hF : F = id := by
    funext x
    rcases x with ⟨⟨s, t⟩, u⟩
    rfl
  rw [hF, Measure.map_id]

omit [StandardBorelSpace S] [StandardBorelSpace T] in
/-- The outer and inner conditional mark kernels agree after swapping their indices, almost
everywhere for the Campbell measure of the first mark. -/
private theorem ae_comap_swap_eq_of_disintegrations {ν : Measure S} {κ : Kernel S (T × U)}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    [SigmaFinite (campbellMeasure ξ η P)]
    (hκ : IsPalmKernel κ ν ξ (fun ω ↦ (η ω, ζ ω)) P)
    {α : Kernel (S × T) U} [IsMarkovKernel α]
    (hα : ∀ᵐ s ∂ν, κ s = (κ.fst ⊗ₖ α) s)
    {μ' : Kernel T (BoundedlyFiniteMeasure S × U)} [IsMarkovKernel μ']
    (hμ' : HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P)
    {β : Kernel (T × S) U} [IsMarkovKernel β]
    (hβ : ∀ᵐ t ∂(P.map η), IsPalmKernel (β.comap (Prod.mk t) measurable_prodMk_left)
      ((μ' t).bind fun z ↦ (z.1 : Measure S))
      (fun z : BoundedlyFiniteMeasure S × U ↦ (z.1 : Measure S)) Prod.snd (μ' t)) :
    ∀ᵐ z ∂(campbellMeasure ξ η P), β (z.2, z.1) = α z := by
  let _ : SigmaFinite ν := hκ.sigmaFinite
  let _ : IsSFiniteKernel κ := hκ.isSFiniteKernel
  have hA := compProd_eq_map_prodAssoc_of_ae hξ hη hζ hκ hα
  have hB := compProd_comap_swap_eq_map_prodAssoc hξ hη hζ hμ' hβ
  have hEq : campbellMeasure ξ η P ⊗ₘ α =
      campbellMeasure ξ η P ⊗ₘ β.comap (Prod.swap : S × T → T × S) measurable_swap :=
    hA.trans hB.symm
  have hUniq := Kallenberg.Internal.Measure.ae_eq_of_compProd_eq_of_isSFiniteKernel hEq
  filter_upwards [hUniq] with z hz
  rcases z with ⟨s, t⟩
  exact hz.symm

omit [StandardBorelSpace S] [StandardBorelSpace T] in
/-- The second marginal of the joint Palm kernel is the mean of the inner Palm kernels over the
first Palm kernel. -/
private theorem ae_snd_eq_bind_of_disintegrations {ν : Measure S} {κ : Kernel S (T × U)}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    [SigmaFinite (campbellMeasure ξ η P)]
    (hκ : IsPalmKernel κ ν ξ (fun ω ↦ (η ω, ζ ω)) P)
    {α : Kernel (S × T) U} [IsMarkovKernel α]
    (hα : ∀ᵐ s ∂ν, κ s = (κ.fst ⊗ₖ α) s)
    {μ' : Kernel T (BoundedlyFiniteMeasure S × U)} [IsMarkovKernel μ']
    (hμ' : HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P)
    {β : Kernel (T × S) U} [IsMarkovKernel β]
    (hβ : ∀ᵐ t ∂(P.map η), IsPalmKernel (β.comap (Prod.mk t) measurable_prodMk_left)
      ((μ' t).bind fun z ↦ (z.1 : Measure S))
      (fun z : BoundedlyFiniteMeasure S × U ↦ (z.1 : Measure S)) Prod.snd (μ' t)) :
    ∀ᵐ s ∂ν, κ.snd s = (κ.fst s).bind fun t ↦ β (t, s) := by
  let _ : SigmaFinite ν := hκ.sigmaFinite
  let _ : IsSFiniteKernel κ := hκ.isSFiniteKernel
  have hC : campbellMeasure ξ η P = ν ⊗ₘ κ.fst :=
    campbellMeasure_eq_compProd_fst hξ hη hζ hκ
  have hFirst := ae_comap_swap_eq_of_disintegrations hξ hη hζ hκ hα hμ' hβ
  rw [hC] at hFirst
  have hSections : ∀ᵐ s ∂ν, ∀ᵐ t ∂(κ.fst s), β (t, s) = α (s, t) :=
    Measure.ae_ae_of_ae_compProd hFirst
  filter_upwards [hα, hSections] with s hαs hst
  calc
    κ.snd s = ((κ.fst ⊗ₖ α).snd) s := by
      rw [Kernel.snd_apply, Kernel.snd_apply, hαs]
    _ = (κ.fst s).bind fun t ↦ α (s, t) := by
      rw [Kernel.snd_apply, Kernel.compProd_apply_eq_compProd_sectR]
      change (κ.fst s ⊗ₘ Kernel.sectR α s).snd = _
      rw [Measure.snd_compProd]
      rfl
    _ = (κ.fst s).bind fun t ↦ β (t, s) :=
      Measure.bind_congr_right (hst.mono fun _ ht ↦ ht.symm)

omit [IsProbabilityMeasure P] [StandardBorelSpace S] [StandardBorelSpace T]
  [StandardBorelSpace U] in
/-- The second marginal of a joint Palm kernel disintegrates the Campbell measure of the second
mark. -/
private theorem campbellMeasure_eq_compProd_snd {ν : Measure S} {κ : Kernel S (T × U)}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    (hκ : IsPalmKernel κ ν ξ (fun ω ↦ (η ω, ζ ω)) P) :
    campbellMeasure ξ ζ P = ν ⊗ₘ κ.snd := by
  let _ : SigmaFinite ν := hκ.sigmaFinite
  let _ : IsSFiniteKernel κ := hκ.isSFiniteKernel
  have hDmap : (campbellMeasure ξ (fun ω ↦ (η ω, ζ ω)) P).map
      (fun z : S × (T × U) ↦ (z.1, z.2.2)) = campbellMeasure ξ ζ P := by
    simpa [Function.comp_def] using
      (map_campbellMeasure_prodMk hξ (hη.prodMk hζ) (g := Prod.snd) measurable_snd)
  rw [← hDmap, hκ.campbellMeasure_eq]
  exact Kallenberg.Internal.Measure.compProd_map_snd ν κ

omit [StandardBorelSpace S] in
/-- [kallenberg2021], Theorem 31.12 (ii) and (iii): conditioning and Palm disintegration commute,
and the Palm kernel of the second mark is the mean of the inner Palm kernels. -/
theorem ae_palmKernel_eq_bind_iterated (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hζ : Measurable ζ) [SigmaFinite (campbellMeasure ξ η P)] {ν : Measure S}
    {κ : Kernel S (T × U)} (hκ : IsPalmKernel κ ν ξ (fun ω ↦ (η ω, ζ ω)) P)
    {α : Kernel (S × T) U} [IsMarkovKernel α] (hα : ∀ᵐ s ∂ν, κ s = (κ.fst ⊗ₖ α) s)
    {μ' : Kernel T (BoundedlyFiniteMeasure S × U)} [IsMarkovKernel μ']
    (hμ' : HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P)
    {β : Kernel (T × S) U} [IsMarkovKernel β]
    (hβ : ∀ᵐ t ∂(P.map η), IsPalmKernel (β.comap (Prod.mk t) measurable_prodMk_left)
      ((μ' t).bind fun z ↦ (z.1 : Measure S))
      (fun z : BoundedlyFiniteMeasure S × U ↦ (z.1 : Measure S)) Prod.snd (μ' t)) :
    (∀ᵐ z ∂(campbellMeasure ξ η P), β (z.2, z.1) = α z) ∧
      (∀ᵐ s ∂ν, κ.snd s = (κ.fst s).bind fun t ↦ β (t, s)) ∧
      ∀ (δ : Kernel S T) (γ : Kernel S U), IsPalmKernel δ ν ξ η P →
        IsPalmKernel γ ν ξ ζ P → ∀ᵐ s ∂ν, γ s = (δ s).bind fun t ↦ β (t, s) := by
  refine ⟨ae_comap_swap_eq_of_disintegrations hξ hη hζ hκ hα hμ' hβ,
    ae_snd_eq_bind_of_disintegrations hξ hη hζ hκ hα hμ' hβ, ?_⟩
  intro δ γ hδ hγ
  let _ : SigmaFinite ν := hκ.sigmaFinite
  let _ : IsSFiniteKernel κ := hκ.isSFiniteKernel
  let _ : IsSFiniteKernel δ := hδ.isSFiniteKernel
  let _ : IsSFiniteKernel γ := hγ.isSFiniteKernel
  have hC : campbellMeasure ξ η P = ν ⊗ₘ κ.fst :=
    campbellMeasure_eq_compProd_fst hξ hη hζ hκ
  have hCζ : campbellMeasure ξ ζ P = ν ⊗ₘ κ.snd :=
    campbellMeasure_eq_compProd_snd hξ hη hζ hκ
  have hδcomp : ν ⊗ₘ δ = ν ⊗ₘ κ.fst := hδ.campbellMeasure_eq.symm.trans hC
  have hγcomp : ν ⊗ₘ γ = ν ⊗ₘ κ.snd := hγ.campbellMeasure_eq.symm.trans hCζ
  have hδeq : ∀ᵐ s ∂ν, δ s = κ.fst s :=
    Kallenberg.Internal.Measure.ae_eq_of_compProd_eq_of_isSFiniteKernel hδcomp
  have hγeq : ∀ᵐ s ∂ν, γ s = κ.snd s :=
    Kallenberg.Internal.Measure.ae_eq_of_compProd_eq_of_isSFiniteKernel hγcomp
  have hSecond := ae_snd_eq_bind_of_disintegrations hξ hη hζ hκ hα hμ' hβ
  filter_upwards [hδeq, hγeq, hSecond] with s hδs hγs hSeconds
  calc
    γ s = κ.snd s := hγs
    _ = (κ.fst s).bind fun t ↦ β (t, s) := hSeconds
    _ = (δ s).bind fun t ↦ β (t, s) := by rw [hδs]

end Kallenberg.Internal.PalmMeasures
