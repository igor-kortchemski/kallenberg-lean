/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.StationaryProcess
public import Kallenberg.Internal.ErgodicTheory.AbstractMeanErgodicTheorem

/-! # Auxiliary results: The mean ergodic theorem for processes and for flows

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConvexAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- The almost invariant σ-field of the shift of paths is contained in the product σ-field. -/
private theorem measurableJointAEInvariants_le_shift {E : Type*} [Add E] (Q : Measure (E → ℝ)) :
    MeasurableSpace.measurableJointAEInvariants (fun s : E ↦ shiftPath (S := ℝ) s) Q ≤
      (inferInstance : MeasurableSpace (E → ℝ)) :=
  inf_le_left

section MeanErgodic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μ n)]

/-- [kallenberg2021], Corollary 25.18, for processes: let `X` be a stationary, jointly measurable
real process on `ℝ^d` with `X_0` in `L^p`, `1 ≤ p < ∞`, and let the probability measures `μ_n` be
asymptotically invariant. Then `∫ X_s μ_n(ds) → E(X_t | 𝓘_X)` in `L^p`, for every `t`. Here `𝓘_X` is
given by the sets of paths that are invariant up to null events, `processInvariants`. -/
theorem tendsto_eLpNorm_integral_sub_condExp_processInvariants {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hX : Measurable fun q : EuclideanSpace ℝ (Fin d) × Ω ↦ X q.1 q.2) (hst : IsStationaryProcess X P) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hXp : MemLp (X 0) p P) (hμ : Measure.IsAsymptoticallyInvariant μ atTop) (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∫ s, X s ω ∂μ n - P[X t | processInvariants X P] ω) p P) atTop (𝓝 0) := by
  let path : Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun ω s ↦ X s ω
  let Q : Measure (EuclideanSpace ℝ (Fin d) → ℝ) := P.map path
  have hpath : Measurable path := by
    refine measurable_pi_iff.2 fun s ↦ ?_
    exact hX.comp (measurable_const.prodMk measurable_id)
  have hpath_mp : MeasurePreserving path P Q := hpath.measurePreserving P
  have hVQ (s : EuclideanSpace ℝ (Fin d)) : MeasurePreserving (shiftPath (S := ℝ) s) Q Q := by
    have hmeas : Measurable (shiftPath (S := ℝ) s) := measurable_shiftPath s
    refine ⟨hmeas, ?_⟩
    change (P.map path).map (shiftPath (S := ℝ) s) = P.map path
    rw [Measure.map_map hmeas hpath]
    simpa [path, Function.comp_def] using (hst s).map_eq
  have hadd (s t' : EuclideanSpace ℝ (Fin d)) :
      shiftPath (S := ℝ) (s + t') = shiftPath (S := ℝ) s ∘ shiftPath (S := ℝ) t' := by
    funext x r
    simp only [shiftPath, Function.comp_apply]
    rw [add_assoc]
  have hVX : Measurable fun q : EuclideanSpace ℝ (Fin d) × Ω ↦
      shiftPath (S := ℝ) q.1 (path q.2) := by
    refine measurable_pi_iff.2 fun r ↦ ?_
    exact hX.comp (((measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin d) × Ω ↦ r).add
      measurable_fst).prodMk measurable_snd)
  have hev : MemLp (fun x : EuclideanSpace ℝ (Fin d) → ℝ ↦ x 0) p Q := by
    have hiff := memLp_map_measure_iff (p := p) (μ := P) (f := path)
      (g := fun x : EuclideanSpace ℝ (Fin d) → ℝ ↦ x 0)
      (measurable_pi_apply 0).aestronglyMeasurable hpath.aemeasurable
    exact hiff.2 (by simpa [path, Function.comp_def] using hXp)
  have hev_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) → ℝ ↦ x 0) Q := hev.integrable hp
  have hgt_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) → ℝ ↦ x t) Q := by
    simpa [shiftPath, Function.comp_def, zero_add] using
      (hVQ t).integrable_comp_of_integrable (g := fun x : EuclideanSpace ℝ (Fin d) → ℝ ↦ x 0) hev_int
  have hcomp_t := condExp_comp_measurePreserving (P := Q) (P' := P) (π := path)
    (m₁ := MeasurableSpace.measurableJointAEInvariants
      (fun s : EuclideanSpace ℝ (Fin d) ↦ shiftPath (S := ℝ) s) Q)
    (measurableJointAEInvariants_le_shift Q) hpath_mp hgt_int
  have hJae :
      Q[(fun x : EuclideanSpace ℝ (Fin d) → ℝ ↦ x t) |
          MeasurableSpace.measurableJointAEInvariants
            (fun s : EuclideanSpace ℝ (Fin d) ↦ shiftPath (S := ℝ) s) Q] =ᵐ[Q]
        Q[(fun x : EuclideanSpace ℝ (Fin d) → ℝ ↦ x 0) |
          MeasurableSpace.measurableJointAEInvariants
            (fun s : EuclideanSpace ℝ (Fin d) ↦ shiftPath (S := ℝ) s) Q] := by
    have h := condExp_comp_measurableJointAEInvariants
      (V := fun s : EuclideanSpace ℝ (Fin d) ↦ shiftPath (S := ℝ) s) hVQ t hev_int
    simpa [Function.comp_def, shiftPath, zero_add] using h
  have hJae_P :
      (Q[(fun x : EuclideanSpace ℝ (Fin d) → ℝ ↦ x t) |
          MeasurableSpace.measurableJointAEInvariants
            (fun s : EuclideanSpace ℝ (Fin d) ↦ shiftPath (S := ℝ) s) Q]) ∘ path =ᵐ[P]
        (Q[(fun x : EuclideanSpace ℝ (Fin d) → ℝ ↦ x 0) |
          MeasurableSpace.measurableJointAEInvariants
            (fun s : EuclideanSpace ℝ (Fin d) ↦ shiftPath (S := ℝ) s) Q]) ∘ path :=
    hpath_mp.quasiMeasurePreserving.ae_eq_comp hJae
  have hcond_t : P[X t | processInvariants X P] =ᵐ[P]
      (Q[(fun x : EuclideanSpace ℝ (Fin d) → ℝ ↦ x 0) |
          MeasurableSpace.measurableJointAEInvariants
            (fun s : EuclideanSpace ℝ (Fin d) ↦ shiftPath (S := ℝ) s) Q]) ∘ path := by
    simpa [processInvariants, path, Function.comp_def] using hcomp_t.trans hJae_P
  have hMET := tendsto_eLpNorm_integral_sub_condExp_measurableJointAEInvariants
    (V := fun s : EuclideanSpace ℝ (Fin d) ↦ shiftPath (S := ℝ) s)
    (X := path) (Q := Q) (P := P) (f := fun x : EuclideanSpace ℝ (Fin d) → ℝ ↦ x 0)
    hadd hVX hVQ hpath_mp hμ hp hp' hev
  refine hMET.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hcond_t] with ω hω
  simp only [Function.comp_apply] at hω
  rw [← hω]
  have hint : (∫ s, (fun x : EuclideanSpace ℝ (Fin d) → ℝ ↦ x 0) (shiftPath (S := ℝ) s (path ω)) ∂μ n) =
      ∫ s, X s ω ∂μ n := by
    apply integral_congr_ae
    filter_upwards with s
    simp [shiftPath, path, zero_add]
  rw [hint]

/-- [kallenberg2021], Corollary 25.18, for a measurable flow `(T_s)`, `s ∈ ℝ^d`, that preserves the
law of `ξ`, and `X_s = f(T_s ξ)`: then `∫ X_s μ_n(ds) → E(f(ξ) | 𝓘_ξ)` in `L^p`, with the exactly
invariant σ-field of the flow. -/
theorem tendsto_eLpNorm_integral_flow_sub_condExp_jointInvariants {S : Type*} [MeasurableSpace S] {ξ : Ω → S} (hξ : Measurable ξ)
    {T : EuclideanSpace ℝ (Fin d) → S → S} (hT : IsMeasurableFlow T) (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : S → ℝ} (hf : MemLp f p (P.map ξ)) (hμ : Measure.IsAsymptoticallyInvariant μ atTop) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∫ s, f (T s (ξ ω)) ∂μ n -
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω) p P) atTop (𝓝 0) := by
  have hξmp : MeasurePreserving ξ P (P.map ξ) := hξ.measurePreserving P
  have hMET := tendsto_eLpNorm_integral_sub_condExp_jointInvariants
    (Q := P.map ξ) hT hTξ hξmp hμ hp hp' hf
  have hf_int : Integrable f (P.map ξ) := hf.integrable hp
  have hcomp := condExp_comp_measurePreserving (m₁ := MeasurableSpace.jointInvariants T)
    (jointInvariants_le T) hξmp hf_int
  refine hMET.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hcomp] with ω hω
  simp only [Function.comp_apply] at hω
  change (∫ s, f (T s (ξ ω)) ∂μ n - (P.map ξ)[f | MeasurableSpace.jointInvariants T] (ξ ω)) =
    (∫ s, f (T s (ξ ω)) ∂μ n - P[f ∘ ξ | (MeasurableSpace.jointInvariants T).comap ξ] ω)
  rw [hω]

end MeanErgodic

end Kallenberg.Internal.ErgodicTheory
