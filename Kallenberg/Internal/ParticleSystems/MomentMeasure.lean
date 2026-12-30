/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsScattering
import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results: Product kernels and bounded second moments

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.MotionLaws`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {η : Ω → Measure S}

/-- The pullback of the identity kernel of locally finite measures along the bounded-finiteness
version of a random measure. -/
private noncomputable def momentKernel (hηm : Measurable η) : Kernel Ω S :=
  (MeasureTheory.BoundedlyFiniteMeasure.evalKernel (S := S)).comap
    (fun ω ↦ (η ω).boundedlyFiniteVersion)
    (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hηm)

/-- The moment kernel at `ω` is the bounded-finiteness version of `η ω`. -/
private lemma momentKernel_apply (hηm : Measurable η) (ω : Ω) :
    momentKernel (S := S) (η := η) hηm ω = ((η ω).boundedlyFiniteVersion : Measure S) := by
  rw [momentKernel, Kernel.comap_apply]
  rfl

/-- The moment kernel agrees almost surely with the random measure. -/
private lemma momentKernel_ae_eq (hη : IsRandomMeasure η P) :
    ∀ᵐ ω ∂P, momentKernel (S := S) (η := η) hη.measurable ω = η ω := by
  filter_upwards [hη.ae_isBoundedlyFinite] with ω hω
  rw [momentKernel_apply]
  exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω

/-- The second moment measure is the bind of the product of the moment kernel with itself. -/
private lemma bind_secondMomentMeasure_eq (hη : IsRandomMeasure η P) :
    secondMomentMeasure η P =
      P.bind (momentKernel (S := S) (η := η) hη.measurable ×ₖ
        momentKernel (S := S) (η := η) hη.measurable) := by
  have hsfeval : IsSFiniteKernel (MeasureTheory.BoundedlyFiniteMeasure.evalKernel (S := S)) :=
    MeasureTheory.BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
  have hsf : IsSFiniteKernel (momentKernel (S := S) (η := η) hη.measurable) :=
    Kernel.IsSFiniteKernel.comap
      (MeasureTheory.BoundedlyFiniteMeasure.evalKernel (S := S))
      (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hη.measurable)
  unfold secondMomentMeasure
  refine Measure.bind_congr_right ?_
  filter_upwards [momentKernel_ae_eq hη] with ω hω
  rw [Kernel.prod_apply, hω]

/-- The second moment measure of a random measure on a measurable rectangle is the expectation
of the product of the two masses. -/
theorem MomentMeasure.rectangle (hη : IsRandomMeasure η P) {A B : Set S}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    secondMomentMeasure η P (A ×ˢ B) = ∫⁻ ω, η ω A * η ω B ∂P := by
  have hsfeval : IsSFiniteKernel (MeasureTheory.BoundedlyFiniteMeasure.evalKernel (S := S)) :=
    MeasureTheory.BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
  have hsf : IsSFiniteKernel (momentKernel (S := S) (η := η) hη.measurable) :=
    Kernel.IsSFiniteKernel.comap
      (MeasureTheory.BoundedlyFiniteMeasure.evalKernel (S := S))
      (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hη.measurable)
  rw [bind_secondMomentMeasure_eq hη]
  rw [Measure.bind_apply (ha.prod hb)
    (Kernel.measurable (momentKernel (S := S) (η := η) hη.measurable ×ₖ
      momentKernel (S := S) (η := η) hη.measurable)).aemeasurable]
  calc ∫⁻ ω, (momentKernel (S := S) (η := η) hη.measurable ×ₖ
        momentKernel (S := S) (η := η) hη.measurable) ω (A ×ˢ B) ∂P
      = ∫⁻ ω, (momentKernel (S := S) (η := η) hη.measurable ω A) *
          (momentKernel (S := S) (η := η) hη.measurable ω B) ∂P := by
        simp_rw [Kernel.prod_apply_prod]
    _ = ∫⁻ ω, η ω A * η ω B ∂P := by
        apply MeasureTheory.lintegral_congr_ae
        filter_upwards [momentKernel_ae_eq hη] with ω hω
        rw [hω]

/-- Check of `secondMomentMeasure`: `E η² f = E ∫∫ f(x, y) η(dx) η(dy)`. -/
theorem lintegral_secondMomentMeasure (hη : IsRandomMeasure η P) {f : S × S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p, f p ∂(secondMomentMeasure η P) = ∫⁻ ω, ∫⁻ x, ∫⁻ y, f (x, y) ∂η ω ∂η ω ∂P := by
  have hsfeval : IsSFiniteKernel (MeasureTheory.BoundedlyFiniteMeasure.evalKernel (S := S)) :=
    MeasureTheory.BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
  have hsf : IsSFiniteKernel (momentKernel (S := S) (η := η) hη.measurable) :=
    Kernel.IsSFiniteKernel.comap
      (MeasureTheory.BoundedlyFiniteMeasure.evalKernel (S := S))
      (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hη.measurable)
  rw [bind_secondMomentMeasure_eq hη]
  calc ∫⁻ p, f p ∂(P.bind (momentKernel (S := S) (η := η) hη.measurable ×ₖ
        momentKernel (S := S) (η := η) hη.measurable))
      = ∫⁻ ω, ∫⁻ p, f p ∂(momentKernel (S := S) (η := η) hη.measurable ×ₖ
          momentKernel (S := S) (η := η) hη.measurable) ω ∂P := by
        rw [Measure.lintegral_bind
          (Kernel.measurable (momentKernel (S := S) (η := η) hη.measurable ×ₖ
            momentKernel (S := S) (η := η) hη.measurable)).aemeasurable hf.aemeasurable]
    _ = ∫⁻ ω, ∫⁻ x, ∫⁻ y, f (x, y) ∂η ω ∂η ω ∂P := by
        apply MeasureTheory.lintegral_congr_ae
        filter_upwards [momentKernel_ae_eq hη] with ω hω
        rw [Kernel.lintegral_prod _ _ ω hf, hω]

/-- Check of `secondMomentMeasure`: `E η²` is finite on bounded sets iff `E (η B)² < ∞` for every
bounded measurable set `B`. -/
theorem isBoundedlyFinite_secondMomentMeasure_iff (hη : IsRandomMeasure η P) :
    (secondMomentMeasure η P).IsBoundedlyFinite ↔
      ∀ B, MeasurableSet B → Bornology.IsBounded B → ∫⁻ ω, η ω B ^ 2 ∂P < ∞ := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  constructor
  · intro h B hB hb
    have hBB : secondMomentMeasure η P (B ×ˢ B) < ∞ :=
      h (B ×ˢ B) (hB.prod hB) (Bornology.isBounded_prod_self.mpr hb)
    rw [MomentMeasure.rectangle hη hB hB] at hBB
    simpa only [sq] using hBB
  · intro h B hB hb
    have h1 : Bornology.IsBounded (Prod.fst '' B) := hb.image_fst
    have h2 : Bornology.IsBounded (Prod.snd '' B) := hb.image_snd
    have hunion : Bornology.IsBounded (Prod.fst '' B ∪ Prod.snd '' B) := h1.union h2
    obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hunion
    let C : Set S := LocalizedSpace.seq S n
    have hCmeas : MeasurableSet C := LocalizedSpace.measurableSet_seq n
    have hCbdd : Bornology.IsBounded C := LocalizedSpace.isBounded_seq n
    have hBC : B ⊆ C ×ˢ C := by
      intro p hp
      exact ⟨hn (Set.mem_union_left _ ⟨p, hp, rfl⟩), hn (Set.mem_union_right _ ⟨p, hp, rfl⟩)⟩
    have hfin : secondMomentMeasure η P (C ×ˢ C) < ∞ := by
      rw [MomentMeasure.rectangle hη hCmeas hCmeas]
      simpa only [sq] using h C hCmeas hCbdd
    exact (measure_mono hBC).trans_lt hfin

end Kallenberg.Internal.ParticleSystems
