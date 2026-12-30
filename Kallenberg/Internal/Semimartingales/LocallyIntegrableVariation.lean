/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory

/-! # Processes of locally integrable variation

The variation of a stopped adapted process is measurable, and the processes of locally integrable
variation are stable under sums and under modification on a null set. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- An adapted process with right-continuous paths has a.e. measurable total variation after
stopping. -/
theorem aemeasurable_eVariationOn_stoppedProcess_of_adapted [IsProbabilityMeasure P] (h𝓕 : 𝓕.IsCompleteFor P)
    {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A) (hAcad : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    AEMeasurable (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess A τ t ω) Set.univ) P := by
  obtain ⟨⟨Y, hYad, hYrc, hAY⟩, -⟩ := exists_isRightContinuous_indistinguishable h𝓕 hA hAcad
  have hYstopAd : Adapted 𝓕 (stoppedProcess Y τ) :=
    (stronglyAdapted_stoppedProcess_of_rc h𝓕 (fun t ↦ (hYad t).stronglyMeasurable)
      (.of_forall hYrc) hτ).adapted
  have hYrcStop : ∀ ω, IsRightContinuous fun t ↦ stoppedProcess Y τ t ω :=
    fun ω ↦ isRightContinuous_stoppedProcess (hYrc ω) τ
  have hYmeas : Measurable fun ω ↦ eVariationOn (fun t ↦ stoppedProcess Y τ t ω) Set.univ := by
    have heq : (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess Y τ t ω) Set.univ) =
        fun ω ↦ ⨆ n : ℕ, eVariationOn (fun t ↦ stoppedProcess Y τ t ω) (Set.Icc 0 (n : ℝ≥0)) := by
      funext ω
      exact eVariationOn_univ_eq_iSup_Icc_natCast _
    rw [heq]
    exact Measurable.iSup fun n ↦ (measurable_eVariationOn_Icc hYstopAd hYrcStop (n : ℝ≥0)).mono (𝓕.le (n : ℝ≥0)) le_rfl
  have hAe : (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess A τ t ω) Set.univ) =ᵐ[P]
      fun ω ↦ eVariationOn (fun t ↦ stoppedProcess Y τ t ω) Set.univ := by
    filter_upwards [indistinguishable_stoppedProcess hAY τ] with ω hω
    exact eVariationOn.congr fun t _ ↦ hω t
  exact hYmeas.aemeasurable.congr hAe.symm

/-- Local integrable variation is preserved under changing the process on a null set of paths. -/
theorem hasLocallyIntegrableVariation_congr {A A' : ℝ≥0 → Ω → ℝ}
    (hA : HasLocallyIntegrableVariation 𝓕 P A) (hAA' : Indistinguishable P A A') :
    HasLocallyIntegrableVariation 𝓕 P A' := by
  constructor
  · filter_upwards [hA.hasLocallyFiniteVariation, hAA'] with ω h1 h2
    have hfun : (fun t ↦ A' t ω) = fun t ↦ A t ω := funext fun t ↦ (h2 t).symm
    rwa [hfun]
  · obtain ⟨τ, hτ, hint⟩ := hA.exists_localizing
    refine ⟨τ, hτ, fun n ↦ ?_⟩
    have hlin : (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess A' (τ n) t ω) Set.univ) =ᵐ[P]
        (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ) := by
      filter_upwards [hAA'] with ω hω
      have hfun : (fun t ↦ stoppedProcess A' (τ n) t ω) = fun t ↦ stoppedProcess A (τ n) t ω := by
        funext t
        exact (hω _).symm
      rw [hfun]
    rw [lintegral_congr_ae hlin]
    exact hint n

/-- The sum of two processes of locally integrable variation, the first adapted with almost surely
right-continuous paths, has locally integrable variation. -/
theorem hasLocallyIntegrableVariation_add_of_adapted [IsProbabilityMeasure P] (h𝓕 : 𝓕.IsCompleteFor P)
    {A B : ℝ≥0 → Ω → ℝ} (hAad : Adapted 𝓕 A) (hAcad : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω)
    (hAvar : HasLocallyIntegrableVariation 𝓕 P A) (hBvar : HasLocallyIntegrableVariation 𝓕 P B) :
    HasLocallyIntegrableVariation 𝓕 P fun t ω ↦ A t ω + B t ω := by
  constructor
  · exact hasLocallyFiniteVariation_add hAvar.hasLocallyFiniteVariation hBvar.hasLocallyFiniteVariation
  · obtain ⟨σ, hσ, hσint⟩ := hAvar.exists_localizing
    obtain ⟨τ, hτ, hτint⟩ := hBvar.exists_localizing
    refine ⟨σ ⊓ τ, hσ.min hτ, fun n ↦ ?_⟩
    have hAmeas : AEMeasurable
        (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess A (σ n) t ω) Set.univ) P :=
      aemeasurable_eVariationOn_stoppedProcess_of_adapted h𝓕 hAad hAcad (hσ.isStoppingTime n)
    have hpoint : ∀ ω,
        eVariationOn (fun t ↦ stoppedProcess (fun t ω ↦ A t ω + B t ω) ((σ ⊓ τ) n) t ω) Set.univ ≤
          eVariationOn (fun t ↦ stoppedProcess A (σ n) t ω) Set.univ +
            eVariationOn (fun t ↦ stoppedProcess B (τ n) t ω) Set.univ := by
      intro ω
      have hstop : (fun t ↦ stoppedProcess (fun t ω ↦ A t ω + B t ω) ((σ ⊓ τ) n) t ω) =
          fun t ↦ stoppedProcess A ((σ ⊓ τ) n) t ω + stoppedProcess B ((σ ⊓ τ) n) t ω := by
        funext t
        rfl
      calc eVariationOn (fun t ↦ stoppedProcess (fun t ω ↦ A t ω + B t ω) ((σ ⊓ τ) n) t ω) Set.univ
          = eVariationOn (fun t ↦ stoppedProcess A ((σ ⊓ τ) n) t ω +
              stoppedProcess B ((σ ⊓ τ) n) t ω) Set.univ := by rw [hstop]
        _ ≤ eVariationOn (fun t ↦ stoppedProcess A ((σ ⊓ τ) n) t ω) Set.univ +
              eVariationOn (fun t ↦ stoppedProcess B ((σ ⊓ τ) n) t ω) Set.univ :=
              eVariationOn_add_le _ _ _
        _ ≤ eVariationOn (fun t ↦ stoppedProcess A (σ n) t ω) Set.univ +
              eVariationOn (fun t ↦ stoppedProcess B (τ n) t ω) Set.univ :=
              add_le_add (eVariationOn_stoppedProcess_mono (min_le_left _ _))
                (eVariationOn_stoppedProcess_mono (min_le_right _ _))
    have hlin : (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess A (σ n) t ω) Set.univ +
        eVariationOn (fun t ↦ stoppedProcess B (τ n) t ω) Set.univ) =
        (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess A (σ n) t ω) Set.univ) +
          (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess B (τ n) t ω) Set.univ) := rfl
    calc ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess (fun t ω ↦ A t ω + B t ω) ((σ ⊓ τ) n) t ω) Set.univ ∂P
        ≤ ∫⁻ ω, (eVariationOn (fun t ↦ stoppedProcess A (σ n) t ω) Set.univ +
            eVariationOn (fun t ↦ stoppedProcess B (τ n) t ω) Set.univ) ∂P :=
          lintegral_mono hpoint
      _ = ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (σ n) t ω) Set.univ ∂P +
            ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess B (τ n) t ω) Set.univ ∂P := by
          rw [hlin]; exact lintegral_add_left' hAmeas _
      _ < ∞ := ENNReal.add_lt_top.2 ⟨hσint n, hτint n⟩

end Kallenberg.Internal.Semimartingales
