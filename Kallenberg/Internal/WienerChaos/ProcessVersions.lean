/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.GaussianProcessLp
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! # Auxiliary results: Closedness of measurable versions

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.GaussianProcessCompleteness`. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.WienerChaos

/-- The subspace of `L²` classes having a version measurable for an arbitrary σ-field is closed,
even when that σ-field is not contained in the ambient one. -/
theorem ProcessVersions.closed {Ω : Type*} [m : MeasurableSpace Ω]
    (G : MeasurableSpace Ω) (P : @Measure Ω m) :
    IsClosed (@lpMeas Ω ℝ ℝ _ _ _ G m 2 P : Set (@Lp Ω ℝ m _ 2 P)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro ξn ξ hξn hlim
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hmeas := tendstoInMeasure_of_tendsto_Lp (μ := P) (p := 2) (E := ℝ) hlim
  obtain ⟨ns, -, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hηmeas : ∀ k, AEStronglyMeasurable[G] (ξn (ns k) : Ω → ℝ) P := fun k ↦
    mem_lpMeas_iff_aestronglyMeasurable.mp (hξn (ns k))
  let η : ℕ → Ω → ℝ := fun k ↦ (hηmeas k).mk (ξn (ns k) : Ω → ℝ)
  have hη_strong : ∀ k, StronglyMeasurable[G] (η k) := fun k ↦
    (hηmeas k).stronglyMeasurable_mk
  have hη_ae : ∀ k, (ξn (ns k) : Ω → ℝ) =ᵐ[P] η k := fun k ↦ (hηmeas k).ae_eq_mk
  let ηlim : Ω → ℝ := fun ω ↦ limUnder atTop (fun k ↦ η k ω)
  have hηlim_strong : StronglyMeasurable[G] ηlim := by
    simpa [ηlim] using StronglyMeasurable.limUnder (f := η) (l := atTop) hη_strong
  have hη_all : ∀ᵐ ω ∂P, ∀ k, η k ω = (ξn (ns k) : Ω → ℝ) ω := by
    rw [ae_all_iff]
    exact fun k ↦ (hη_ae k).symm
  have hηlim_ae : ηlim =ᵐ[P] (ξ : Ω → ℝ) := by
    filter_upwards [hη_all, hns_ae] with ω hω hconv
    have hconvη : Tendsto (fun k ↦ η k ω) atTop (𝓝 ((ξ : Ω → ℝ) ω)) :=
      hconv.congr fun k ↦ (hω k).symm
    exact hconvη.limUnder_eq
  change ξ ∈ @lpMeas Ω ℝ ℝ _ _ _ G m 2 P
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  exact hηlim_strong.aestronglyMeasurable.congr hηlim_ae

variable {Ω ι : Type*} {m : MeasurableSpace Ω}

/-- Membership in `MemGaussianLp` is membership of the associated `L²` class in `GaussianLp`. -/
theorem memGaussianLp_iff_toLp_mem {ζ : ι → Ω → ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Ω → F}
    {p : ℝ≥0∞} {P : Measure Ω} (hf : MemLp f p P) :
    ProbabilityTheory.MemGaussianLp ζ f p P ↔ hf.toLp f ∈ ProbabilityTheory.GaussianLp ζ F p P := by
  rw [ProbabilityTheory.MemGaussianLp, ProbabilityTheory.GaussianLp,
    mem_lpMeas_iff_aestronglyMeasurable]
  constructor
  · rintro ⟨-, hmeas⟩
    exact hmeas.congr (MemLp.coeFn_toLp hf).symm
  · intro hmeas
    exact ⟨hf, hmeas.congr (MemLp.coeFn_toLp hf)⟩

/-- The space `L²(ζ)` is complete, including when the generated σ-field is not below the ambient
one. -/
theorem completeSpace_isonormalL2 (ζ : ι → Ω → ℝ) (P : Measure Ω) :
    CompleteSpace (ProbabilityTheory.IsonormalL2 ζ P) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  change CompleteSpace {x : Lp ℝ 2 P | x ∈ lpMeas ℝ ℝ (ProbabilityTheory.processMeasurableSpace ζ) 2 P}
  rw [completeSpace_coe_iff_isComplete]
  exact (ProcessVersions.closed (ProbabilityTheory.processMeasurableSpace ζ) P).isComplete

end Kallenberg.Internal.WienerChaos
