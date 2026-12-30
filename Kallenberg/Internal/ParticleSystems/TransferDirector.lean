/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DissipativeTransforms
import Kallenberg.Conditioning.Disintegration
import Kallenberg.PalmMeasures.CampbellMeasures
import Kallenberg.VagueConvergence.VagueTopology

/-! # Auxiliary results: Realizing a directing measure on an extension

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.CoxThinnings`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.ParticleSystems.TransferDirector

/-- Given a Cox process `Y` directed by `D`, a measurable random measure `X` with the same law as
`Y`, there is a measure-preserving surjective extension of the probability space on which `X` is a
Cox process directed by a random measure with the law of `D`. -/
theorem extend {S : Type v} {Ω : Type u} {W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] [StandardBorelSpace S] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Measure W} [IsProbabilityMeasure Q] {X : Ω → Measure S}
    {Y D : W → Measure S} (hx : Measurable X) (hy : IsCoxProcess Y D Q)
    (hid : IdentDistrib X Y P Q) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
      IsCoxProcess (fun ω ↦ X (π ω)) Z P' ∧ IdentDistrib Z D P' Q := by
  classical
  have : StandardBorelSpace (BoundedlyFiniteMeasure S) :=
    Kallenberg.standardBorelSpace_boundedlyFiniteMeasure
  let V : W → BoundedlyFiniteMeasure S := fun w ↦ (D w).boundedlyFiniteVersion
  have hV : Measurable V := by
    simpa [V, Function.comp_def] using
      (Kallenberg.measurable_boundedlyFiniteVersion_and_coe_eq.1).comp hy.directing.measurable
  obtain ⟨Ω₁, m₁, P₁, π₁, η', hP₁, hπ₁, hsurj₁, hη', hpair, -⟩ :=
    Kallenberg.exists_extension_transfer (P := P) (P₀ := Q) (Ω₀ := W)
      (S := Measure S) (T := BoundedlyFiniteMeasure S) (U := Unit)
      (ξ := Y) (η := V) (ξ' := X) (ζ := fun _ : Ω ↦ ())
      hy.measurable hV hx measurable_const hid
  -- Swap the pair and coerce the version of `D` back to a measure.
  have hswap : IdentDistrib (fun ω : Ω₁ ↦ (η' ω, X (π₁ ω)))
      (fun w : W ↦ (V w, Y w)) P₁ Q := by
    simpa only [Function.comp_def, Prod.swap_prod_mk] using hpair.comp measurable_swap
  have hcoerce : IdentDistrib (fun ω : Ω₁ ↦ ((η' ω : Measure S), X (π₁ ω)))
      (fun w : W ↦ ((V w : Measure S), Y w)) P₁ Q := by
    have hc : Measurable
        (fun p : BoundedlyFiniteMeasure S × Measure S ↦ ((p.1 : Measure S), p.2)) :=
      (BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp measurable_fst).prodMk
        measurable_snd
    simpa only [Function.comp_def] using hswap.comp hc
  -- Remove the version on the image side using bounded finiteness of `D`.
  have hiteq : ∀ᵐ w ∂Q, ((V w : Measure S), Y w) = (D w, Y w) := by
    filter_upwards [hy.directing.ae_isBoundedlyFinite] with w hw
    have hcoe : ((V w : Measure S)) = D w :=
      Kallenberg.measurable_boundedlyFiniteVersion_and_coe_eq.2 (D w) hw
    exact Prod.ext hcoe rfl
  have hbeq : IdentDistrib (fun w : W ↦ ((V w : Measure S), Y w))
      (fun w : W ↦ (D w, Y w)) Q Q :=
    IdentDistrib.of_ae_eq hcoerce.aemeasurable_snd hiteq
  have hjoint : IdentDistrib (fun ω : Ω₁ ↦ ((η' ω : Measure S), X (π₁ ω)))
      (fun w : W ↦ (D w, Y w)) P₁ Q := hcoerce.trans hbeq
  -- The director and the conditional law.
  have hDmeas : Measurable (fun ω : Ω₁ ↦ (η' ω : Measure S)) :=
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp hη'
  have hDir : IdentDistrib (fun ω : Ω₁ ↦ (η' ω : Measure S)) D P₁ Q := by
    simpa only [Function.comp_def] using hjoint.comp measurable_fst
  have hHasCond : HasCondDistrib (fun ω : Ω₁ ↦ X (π₁ ω))
      (fun ω : Ω₁ ↦ (η' ω : Measure S)) (poissonKernel S) P₁ := by
    refine ⟨?_, ?_⟩
    · exact (hDmeas.prodMk (hx.comp hπ₁.measurable)).aemeasurable
    · calc Measure.map (fun ω : Ω₁ ↦ ((η' ω : Measure S), X (π₁ ω))) P₁
        = Measure.map (fun w : W ↦ (D w, Y w)) Q := hjoint.map_eq
      _ = (Measure.map D Q) ⊗ₘ poissonKernel S := hy.hasCondDistrib.map_eq
      _ = (Measure.map (fun ω : Ω₁ ↦ (η' ω : Measure S)) P₁) ⊗ₘ poissonKernel S := by
            rw [hDir.map_eq]
  have hCox₁ : IsCoxProcess (fun ω : Ω₁ ↦ X (π₁ ω))
      (fun ω : Ω₁ ↦ (η' ω : Measure S)) P₁ :=
    { directing :=
        { measurable := hDmeas
          ae_isBoundedlyFinite := Filter.Eventually.of_forall fun ω ↦ (η' ω).2 }
      measurable := hx.comp hπ₁.measurable
      hasCondDistrib := hHasCond }
  -- Add a dummy `Measure S` coordinate to reach universe `max u v`.
  let δ₀ : Measure (Measure S) := Measure.dirac (0 : Measure S)
  let P' : Measure (Ω₁ × Measure S) := P₁.prod δ₀
  let π : Ω₁ × Measure S → Ω := fun p ↦ π₁ p.1
  let Z : Ω₁ × Measure S → Measure S := fun p ↦ (η' p.1 : Measure S)
  have hP' : IsProbabilityMeasure P' := inferInstance
  have hfst : MeasurePreserving (Prod.fst : Ω₁ × Measure S → Ω₁) P' P₁ :=
    measurePreserving_fst (μ := P₁) (ν := δ₀)
  have hπ : MeasurePreserving π P' P := hπ₁.comp hfst
  have hsurj : Function.Surjective π := by
    intro ω
    obtain ⟨x, hx⟩ := hsurj₁ ω
    exact ⟨(x, (0 : Measure S)), hx⟩
  have hCox : IsCoxProcess (fun ω ↦ X (π ω)) Z P' := by
    simpa only [Function.comp_def, π, Z] using
      Kallenberg.Internal.PointProcesses.isCoxProcess_comp_measurePreserving hCox₁ hfst
  have hZmeas : Measurable Z := hDmeas.comp measurable_fst
  have hZmap : Measure.map Z P' = Measure.map D Q := by
    calc Measure.map Z P'
        = Measure.map ((fun ω : Ω₁ ↦ (η' ω : Measure S)) ∘ Prod.fst) P' := rfl
      _ = Measure.map (fun ω : Ω₁ ↦ (η' ω : Measure S)) (Measure.map Prod.fst P') := by
            rw [Measure.map_map hDmeas measurable_fst]
      _ = Measure.map (fun ω : Ω₁ ↦ (η' ω : Measure S)) P₁ := by rw [hfst.map_eq]
      _ = Measure.map D Q := hDir.map_eq
  have hZdist : IdentDistrib Z D P' Q :=
    { aemeasurable_fst := hZmeas.aemeasurable
      aemeasurable_snd := hy.directing.measurable.aemeasurable
      map_eq := hZmap }
  exact ⟨Ω₁ × Measure S, inferInstance, P', π, Z, hP', hπ, hsurj, hCox, hZdist⟩

end Kallenberg.Internal.ParticleSystems.TransferDirector
