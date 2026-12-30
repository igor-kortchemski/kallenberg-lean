/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Kallenberg.Internal.MalliavinCalculus.StationaryLift
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.MalliavinCalculus.StationaryLift

/-! # Auxiliary results: Time-zero noise and product lifts

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`. -/

@[expose] public section

open UniformSpace MeasureTheory ProbabilityTheory
open Kallenberg.Internal.MalliavinCalculus
open scoped ENNReal

universe u v w z

namespace Kallenberg.Internal.WienerChaos.CompletionNoise

/-- There exists a probability measure `ρ` on `(ℝ × Completion H) → ℝ` such that the evaluation
of paths at time zero, `w ↦ w (0, h)`, is an isonormal Gaussian process on the completion
`Completion H` of `H`. -/
theorem noise (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∃ ρ : Measure ((ℝ × Completion H) → ℝ), IsProbabilityMeasure ρ ∧
      IsIsonormal (fun (h : Completion H) (w : (ℝ × Completion H) → ℝ) ↦ w (0,h)) ρ := by
  classical
  obtain ⟨ρ, hρprob, hlim⟩ := exists_stationaryMeasure (H := Completion H)
  refine ⟨ρ, hρprob, ?_⟩
  have hG : IsGaussianProcess (evalProcess (H := Completion H)) ρ :=
    isGaussianProcess_evalProcess (H := Completion H) hlim
  refine ⟨?_, ?_, ?_⟩
  · let f : Completion H → ℝ × Completion H := fun h => (0, h)
    have hG' : IsGaussianProcess (evalProcess (H := Completion H) ∘ f) ρ :=
      hG.comp_right f
    convert hG' using 2
    ext h
    rfl
  · intro h
    have h' := integral_evalProcess (H := Completion H) hlim (0, h)
    change ∫ (w : (ℝ × Completion H) → ℝ), w (0, h) ∂ρ = 0 at h'
    exact h'
  · intro h k
    have h' := covariance_evalProcess (H := Completion H) hlim (0, h) (0, k)
    change cov[fun (w : (ℝ × Completion H) → ℝ) => w (0, h),
      fun (w : (ℝ × Completion H) → ℝ) => w (0, k); ρ] =
      stationaryCov (H := Completion H) (0, h) (0, k) at h'
    rw [h']
    simp [stationaryCov]

/-- If `A` is an isonormal process on `H` under `P` and `B` is an isonormal process on `K` under
`Q`, then their coordinatewise lifts to the product `Ω × Δ` are isonormal under the product
measure `P.prod Q`. -/
theorem lift
    {Ω : Type u} {Δ : Type v} {H : Type w} {K : Type z} {m : MeasurableSpace Ω} {n : MeasurableSpace Δ}
    {P : Measure Ω} {Q : Measure Δ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {A : H → Ω → ℝ} {B : K → Δ → ℝ}
    (hA : IsIsonormal A P) (hB : IsIsonormal B Q) :
    IsIsonormal (fun h (z : Ω × Δ) ↦ A h z.1) (P.prod Q) ∧
    IsIsonormal (fun k (z : Ω × Δ) ↦ B k z.2) (P.prod Q) := by
  have hP : IsProbabilityMeasure P := hA.isGaussianProcess.isProbabilityMeasure
  have hQ : IsProbabilityMeasure Q := hB.isGaussianProcess.isProbabilityMeasure
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun I => ?_⟩
      have hI : HasGaussianLaw (fun ω : Ω => I.restrict (A · ω)) P :=
        hA.isGaussianProcess.hasGaussianLaw I
      have hcomp := hasGaussianLaw_comp_fst (ρ := Q) hI
      simpa [Finset.restrict_def] using hcomp
    · intro h
      rw [MeasureTheory.integral_fun_fst (f := A h)]
      simp [hA.integral_eval h]
    · intro h k
      have hA_mem (h : H) : MemLp (A h) 2 P :=
        (hA.isGaussianProcess.hasGaussianLaw_eval h).memLp_two
      have hcomp := covariance_comp_fst_prod (P := P) (ν := Q)
        (f := A h) (g := A k) (hA_mem h) (hA_mem k)
      rw [hcomp, hA.covariance_eval h k]
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun I => ?_⟩
      have hI : HasGaussianLaw (fun ω : Δ => I.restrict (B · ω)) Q :=
        hB.isGaussianProcess.hasGaussianLaw I
      have hcomp := hasGaussianLaw_comp_snd (ρ := Q) (P := P) hI
      simpa [Finset.restrict_def] using hcomp
    · intro k
      rw [MeasureTheory.integral_fun_snd (f := B k)]
      simp [hB.integral_eval k]
    · intro k l
      have hB_mem (k : K) : MemLp (B k) 2 Q :=
        (hB.isGaussianProcess.hasGaussianLaw_eval k).memLp_two
      have hcomp := covariance_comp_snd_prod (P := P) (ν := Q)
        (f := B k) (g := B l) (hB_mem k) (hB_mem l)
      rw [hcomp, hB.covariance_eval k l]

end Kallenberg.Internal.WienerChaos.CompletionNoise
