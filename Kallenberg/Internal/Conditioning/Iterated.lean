/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Conditioning.IteratedDefinitions

/-! # Iterated conditional laws: Theorem 8.15 -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.Conditioning.Iterated

variable {Ω S T U : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSpace U] {P : Measure Ω} [IsProbabilityMeasure P]
  [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace T] [Nonempty T] [StandardBorelSpace U]
  [Nonempty U] {ξ : Ω → S} {η : Ω → T} {ζ : Ω → U}

omit [StandardBorelSpace S] [Nonempty S] in
/-- [kallenberg2021], before Theorem 8.15: the iterated conditional law exists. -/
theorem exists_isIteratedCondDistrib (hξ : Measurable ξ) (hη : Measurable η) (hζ : Measurable ζ) :
    ∃ (ν : Kernel (S × T) U) (_ : IsMarkovKernel ν), IsIteratedCondDistrib ν ξ η ζ P := by
  have _hξ := hξ
  have _hη := hη
  have _hζ := hζ
  let κ := condDistrib (fun ω ↦ (η ω, ζ ω)) ξ P
  let ν := Kernel.condKernel κ
  refine ⟨ν, inferInstance, ?_⟩
  filter_upwards [] with s
  have h := congrArg (fun ρ : Kernel S (T × U) ↦ ρ s) (Kernel.disintegrate κ ν)
  rw [Kernel.compProd_apply_eq_compProd_sectR] at h
  exact h.symm

omit [StandardBorelSpace S] [Nonempty S] in
/-- An iterated conditional law disintegrates the joint law of the triple. -/
private lemma condDistrib_ae_eq_of_isIteratedCondDistrib (hξ : Measurable ξ) (hη : Measurable η)
    (hζ : Measurable ζ) {ν : Kernel (S × T) U} [IsMarkovKernel ν]
    (hν : IsIteratedCondDistrib ν ξ η ζ P) :
    condDistrib ζ (fun ω ↦ (ξ ω, η ω)) P =ᵐ[P.map (fun ω ↦ (ξ ω, η ω))] ν := by
  let κ := condDistrib (fun ω ↦ (η ω, ζ ω)) ξ P
  have hkernel : κ =ᵐ[P.map ξ] κ.fst ⊗ₖ ν := by
    filter_upwards [hν] with s hs
    have hcomp := Kernel.compProd_apply_eq_compProd_sectR κ.fst ν s
    exact hs.trans hcomp.symm
  have hjoint : P.map (fun ω ↦ (ξ ω, (η ω, ζ ω))) = P.map ξ ⊗ₘ (κ.fst ⊗ₖ ν) := by
    rw [← compProd_map_condDistrib hξ.aemeasurable (hη.prodMk hζ).aemeasurable]
    exact Measure.compProd_congr hkernel
  have hfst : P.map (fun ω ↦ (ξ ω, η ω)) = P.map ξ ⊗ₘ κ.fst := by
    calc
      P.map (fun ω ↦ (ξ ω, η ω)) =
          (P.map (fun ω ↦ (ξ ω, (η ω, ζ ω)))).map (Prod.map id Prod.fst) := by
        rw [Measure.map_map (by fun_prop) (hξ.prodMk (hη.prodMk hζ))]
        rfl
      _ = (P.map ξ ⊗ₘ κ).map (Prod.map id Prod.fst) := by
        rw [compProd_map_condDistrib hξ.aemeasurable (hη.prodMk hζ).aemeasurable]
      _ = P.map ξ ⊗ₘ κ.fst := by
        rw [← Measure.compProd_map measurable_fst, Kernel.fst_eq]
  refine condDistrib_ae_eq_of_measure_eq_compProd (hξ.prodMk hη).aemeasurable hζ.aemeasurable ?_
  calc
    P.map (fun ω ↦ ((ξ ω, η ω), ζ ω)) =
        (P.map (fun ω ↦ (ξ ω, (η ω, ζ ω)))).map MeasurableEquiv.prodAssoc.symm := by
      rw [Measure.map_map (by fun_prop) (hξ.prodMk (hη.prodMk hζ))]
      rfl
    _ = (P.map ξ ⊗ₘ (κ.fst ⊗ₖ ν)).map MeasurableEquiv.prodAssoc.symm := by rw [hjoint]
    _ = P.map ξ ⊗ₘ κ.fst ⊗ₘ ν := Measure.compProd_assoc
    _ = P.map (fun ω ↦ (ξ ω, η ω)) ⊗ₘ ν := by rw [hfst]

/-- Swapping the first two coordinates of a composition-product also swaps the kernel's input. -/
private lemma map_compProd_swap {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure (A × B)) [SFinite μ] (ν : Kernel (A × B) C)
    [IsSFiniteKernel ν] :
    (μ ⊗ₘ ν).map (Prod.map Prod.swap id) =
      (μ.map Prod.swap) ⊗ₘ ν.comap Prod.swap measurable_swap := by
  ext E hE
  rw [Measure.map_apply (by fun_prop) hE, Measure.compProd_apply (hE.preimage (by fun_prop)),
    Measure.compProd_apply hE,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hE) measurable_swap]
  rfl

/-- [kallenberg2021], Theorem 8.15(i), on the value spaces: iterating in either order gives the
conditional law of `ζ` given `(ξ, η)`. -/
theorem IsIteratedCondDistrib.ae_eq_condDistrib (hξ : Measurable ξ) (hη : Measurable η)
    (hζ : Measurable ζ) {ν : Kernel (S × T) U} {ν' : Kernel (T × S) U} [IsMarkovKernel ν]
    [IsMarkovKernel ν'] (hν : IsIteratedCondDistrib ν ξ η ζ P)
    (hν' : IsIteratedCondDistrib ν' η ξ ζ P) :
    (∀ᵐ ω ∂P, ν (ξ ω, η ω) = condDistrib ζ (fun ω ↦ (ξ ω, η ω)) P (ξ ω, η ω)) ∧
      ∀ᵐ ω ∂P, ν' (η ω, ξ ω) = condDistrib ζ (fun ω ↦ (ξ ω, η ω)) P (ξ ω, η ω) := by
  have hmain := condDistrib_ae_eq_of_isIteratedCondDistrib hξ hη hζ hν
  have hswap := condDistrib_ae_eq_of_isIteratedCondDistrib (ξ := η) (η := ξ) hη hξ hζ hν'
  have hcomp' : P.map (fun ω ↦ ((η ω, ξ ω), ζ ω)) =
      P.map (fun ω ↦ (η ω, ξ ω)) ⊗ₘ ν' :=
    (condDistrib_ae_eq_iff_measure_eq_compProd (hη.prodMk hξ).aemeasurable hζ.aemeasurable ν').mp
      hswap
  let ν'' : Kernel (S × T) U := ν'.comap Prod.swap measurable_swap
  have hmain' : condDistrib ζ (fun ω ↦ (ξ ω, η ω)) P =ᵐ[P.map (fun ω ↦ (ξ ω, η ω))] ν'' := by
    refine condDistrib_ae_eq_of_measure_eq_compProd (hξ.prodMk hη).aemeasurable hζ.aemeasurable ?_
    calc
      P.map (fun ω ↦ ((ξ ω, η ω), ζ ω)) =
          (P.map (fun ω ↦ ((η ω, ξ ω), ζ ω))).map (Prod.map Prod.swap id) := by
        rw [Measure.map_map (by fun_prop) ((hη.prodMk hξ).prodMk hζ)]
        rfl
      _ = (P.map (fun ω ↦ (η ω, ξ ω)) ⊗ₘ ν').map (Prod.map Prod.swap id) := by rw [hcomp']
      _ = (P.map (fun ω ↦ (η ω, ξ ω))).map Prod.swap ⊗ₘ ν'' := map_compProd_swap _ _
      _ = P.map (fun ω ↦ (ξ ω, η ω)) ⊗ₘ ν'' := by
        rw [Measure.map_map measurable_swap (hη.prodMk hξ)]
        rfl
  refine ⟨ae_of_ae_map (hξ.prodMk hη).aemeasurable hmain.symm, ?_⟩
  have h := ae_of_ae_map (hξ.prodMk hη).aemeasurable hmain'.symm
  simpa [ν'', Kernel.comap_apply] using h

omit [StandardBorelSpace S] [Nonempty S] in
/-- [kallenberg2021], Theorem 8.15(ii), on the value spaces. -/
theorem IsIteratedCondDistrib.condDistrib_ae_eq_snd_compProd (hξ : Measurable ξ)
    (hη : Measurable η) (hζ : Measurable ζ) {ν : Kernel (S × T) U} [IsMarkovKernel ν]
    (hν : IsIteratedCondDistrib ν ξ η ζ P) :
    condDistrib ζ ξ P =ᵐ[P.map ξ] (condDistrib η ξ P ⊗ₖ ν).snd := by
  let κ := condDistrib (fun ω ↦ (η ω, ζ ω)) ξ P
  let κη := condDistrib η ξ P
  have hkernel : κ =ᵐ[P.map ξ] κ.fst ⊗ₖ ν := by
    filter_upwards [hν] with s hs
    have hcomp := Kernel.compProd_apply_eq_compProd_sectR κ.fst ν s
    exact hs.trans hcomp.symm
  have hfst : P.map (fun ω ↦ (ξ ω, η ω)) = P.map ξ ⊗ₘ κ.fst := by
    calc
      P.map (fun ω ↦ (ξ ω, η ω)) =
          (P.map (fun ω ↦ (ξ ω, (η ω, ζ ω)))).map (Prod.map id Prod.fst) := by
        rw [Measure.map_map (by fun_prop) (hξ.prodMk (hη.prodMk hζ))]
        rfl
      _ = (P.map ξ ⊗ₘ κ).map (Prod.map id Prod.fst) := by
        rw [compProd_map_condDistrib hξ.aemeasurable (hη.prodMk hζ).aemeasurable]
      _ = P.map ξ ⊗ₘ κ.fst := by
        rw [← Measure.compProd_map measurable_fst, Kernel.fst_eq]
  have hfstKernel : κ.fst =ᵐ[P.map ξ] κη :=
    (condDistrib_ae_eq_of_measure_eq_compProd hξ.aemeasurable hη.aemeasurable hfst).symm
  have hsnd : κ.snd =ᵐ[P.map ξ] (κη ⊗ₖ ν).snd := by
    filter_upwards [hkernel, hfstKernel] with s hs hfs
    have hcomp : (κ.fst ⊗ₖ ν) s = (κη ⊗ₖ ν) s := by
      rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.compProd_apply_eq_compProd_sectR, hfs]
    have h₁ := congrArg (fun ρ : Measure (T × U) ↦ ρ.map Prod.snd) hs
    have h₂ := congrArg (fun ρ : Measure (T × U) ↦ ρ.map Prod.snd) hcomp
    simpa only [Kernel.snd_apply] using h₁.trans h₂
  refine condDistrib_ae_eq_of_measure_eq_compProd hξ.aemeasurable hζ.aemeasurable ?_
  calc
    P.map (fun ω ↦ (ξ ω, ζ ω)) =
        (P.map (fun ω ↦ (ξ ω, (η ω, ζ ω)))).map (Prod.map id Prod.snd) := by
      rw [Measure.map_map (by fun_prop) (hξ.prodMk (hη.prodMk hζ))]
      rfl
    _ = (P.map ξ ⊗ₘ κ).map (Prod.map id Prod.snd) := by
      rw [compProd_map_condDistrib hξ.aemeasurable (hη.prodMk hζ).aemeasurable]
    _ = P.map ξ ⊗ₘ κ.snd := by
      rw [← Measure.compProd_map measurable_snd, Kernel.snd_eq]
    _ = P.map ξ ⊗ₘ (κη ⊗ₖ ν).snd := Measure.compProd_congr hsnd

/-- [kallenberg2021], Theorem 8.15, for each event `H = ζ⁻¹ B`: with `𝓕 = σ(ξ)` and `𝓖 = σ(η)`,
iterating the conditioning in either order gives `P(H | 𝓕 ∨ 𝓖)` almost surely, and taking the
conditional expectation given `𝓕` of either iterated version gives `P(H | 𝓕)` almost surely. The
exceptional null sets may depend on `B`. -/
theorem IsIteratedCondDistrib.ae_eq_condProb (hξ : Measurable ξ) (hη : Measurable η)
    (hζ : Measurable ζ) {ν : Kernel (S × T) U} {ν' : Kernel (T × S) U} [IsMarkovKernel ν]
    [IsMarkovKernel ν'] (hν : IsIteratedCondDistrib ν ξ η ζ P)
    (hν' : IsIteratedCondDistrib ν' η ξ ζ P) {B : Set U} (hB : MeasurableSet B) :
    ((fun ω ↦ (ν (ξ ω, η ω)).real B) =ᵐ[P]
        P⟦ζ ⁻¹' B | MeasurableSpace.comap ξ inferInstance ⊔ MeasurableSpace.comap η inferInstance⟧) ∧
      ((fun ω ↦ (ν' (η ω, ξ ω)).real B) =ᵐ[P]
        P⟦ζ ⁻¹' B | MeasurableSpace.comap ξ inferInstance ⊔ MeasurableSpace.comap η inferInstance⟧) ∧
      (P[fun ω ↦ (ν (ξ ω, η ω)).real B | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
        P⟦ζ ⁻¹' B | MeasurableSpace.comap ξ inferInstance⟧) ∧
      (P[fun ω ↦ (ν' (η ω, ξ ω)).real B | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
        P⟦ζ ⁻¹' B | MeasurableSpace.comap ξ inferInstance⟧) := by
  obtain ⟨hκ, hκ'⟩ := IsIteratedCondDistrib.ae_eq_condDistrib hξ hη hζ hν hν'
  have hcond := condDistrib_ae_eq_condExp (μ := P) (hξ.prodMk hη) hζ hB
  have hcomap : MeasurableSpace.comap (fun ω ↦ (ξ ω, η ω))
      (inferInstance : MeasurableSpace (S × T)) =
      MeasurableSpace.comap ξ inferInstance ⊔ MeasurableSpace.comap η inferInstance :=
    MeasurableSpace.comap_prodMk ξ η
  rw [hcomap] at hcond
  have hκB : (fun ω ↦ (ν (ξ ω, η ω)).real B) =ᵐ[P]
      (fun ω ↦ (condDistrib ζ (fun ω ↦ (ξ ω, η ω)) P (ξ ω, η ω)).real B) := by
    filter_upwards [hκ] with ω hω
    rw [hω]
  have hκ'B : (fun ω ↦ (ν' (η ω, ξ ω)).real B) =ᵐ[P]
      (fun ω ↦ (condDistrib ζ (fun ω ↦ (ξ ω, η ω)) P (ξ ω, η ω)).real B) := by
    filter_upwards [hκ'] with ω hω
    rw [hω]
  have hfirst := hκB.trans hcond
  have hsecond := hκ'B.trans hcond
  have hm₂ : MeasurableSpace.comap ξ inferInstance ⊔ MeasurableSpace.comap η inferInstance ≤ mΩ :=
    sup_le hξ.comap_le hη.comap_le
  refine ⟨hfirst, hsecond, ?_, ?_⟩
  · exact (condExp_congr_ae hfirst).trans (condExp_condExp_of_le le_sup_left hm₂)
  · exact (condExp_congr_ae hsecond).trans (condExp_condExp_of_le le_sup_left hm₂)

end Kallenberg.Internal.Conditioning.Iterated
