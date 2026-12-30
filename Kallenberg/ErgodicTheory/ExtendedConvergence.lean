/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.ExtendedValueConvergenceChecks
public import Kallenberg.Internal.ErgodicTheory.VagueConvergenceSubsequences

/-! # Convergence in probability and vague convergence

[kallenberg2021], 30.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions: convergence in `[0, ∞]`, weight functions, vague convergence in probability
-/

section ChecksConvergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Check of `TendstoInMeasureENNReal`: a sequence converges in probability iff every subsequence
has a further subsequence that converges almost surely, for the topology of `[0, ∞]`. -/
theorem tendstoInMeasureENNReal_iff_forall_exists_subseq {X : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞} (hX : ∀ n, AEMeasurable (X n) P)
    (hZ : AEMeasurable Z P) :
    TendstoInMeasureENNReal X atTop Z P ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (φ (ψ n)) ω) atTop (𝓝 (Z ω)) := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInMeasureENNReal_iff_forall_exists_subseq hX hZ

/-- Check of `TendstoInMeasureENNReal`: for almost surely finite variables it is the usual
convergence in probability. -/
theorem tendstoInMeasureENNReal_iff_toReal {ι : Type*} {l : Filter ι} {X : ι → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P)
    (hX' : ∀ i, ∀ᵐ ω ∂P, X i ω < ∞) (hZ' : ∀ᵐ ω ∂P, Z ω < ∞) :
    TendstoInMeasureENNReal X l Z P ↔ TendstoInMeasure P (fun i ω ↦ (X i ω).toReal) l fun ω ↦ (Z ω).toReal := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInMeasureENNReal_iff_toReal hZ hX' hZ'

omit [IsProbabilityMeasure P] in
/-- Check of `TendstoInLpENNReal`: it is the usual convergence in `L^p` of real variables, together
with the almost sure finiteness. -/
theorem tendstoInLpENNReal_iff_toReal {ι : Type*} {l : Filter ι} {X : ι → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞} {p : ℝ≥0∞} (hp : p ≠ 0) :
    TendstoInLpENNReal X l Z p P ↔ (∀ i, ∀ᵐ ω ∂P, X i ω < ∞) ∧ (∀ᵐ ω ∂P, Z ω < ∞) ∧ (∀ i, MemLp (fun ω ↦ (X i ω).toReal) p P) ∧
      MemLp (fun ω ↦ (Z ω).toReal) p P ∧ Tendsto (fun i ↦ eLpNorm (fun ω ↦ (X i ω).toReal - (Z ω).toReal) p P) l (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInLpENNReal_iff_toReal hp

/-- Check of `TendstoInMeasureVague`: for a sequence of random measures on a separable metric space,
it says that every subsequence has a further subsequence that converges almost surely for the vague
topology. -/
theorem tendstoInMeasureVague_iff_forall_exists_subseq {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] {η : ℕ → Ω → Measure S} {θ : Ω → Measure S} (hη : ∀ n, IsRandomMeasure (η n) P)
    (hθ : IsRandomMeasure θ P) :
    TendstoInMeasureVague η atTop θ P ↔ ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (η (φ (ψ n)) ω).boundedlyFiniteVersion) atTop (𝓝 (θ ω).boundedlyFiniteVersion) := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInMeasureVague_iff_forall_exists_subseq hη hθ

omit [IsProbabilityMeasure P] in
/-- Check of `TendstoInMeasureVague`: local convergence in total variation, in probability, implies
vague convergence in probability. -/
theorem tendstoInMeasureVague_of_tendstoInMeasureLocalTotalVariation {ι S : Type*} {l : Filter ι} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [Bornology S] {η : ι → Ω → Measure S} {θ : Ω → Measure S}
    (h : TendstoInMeasureLocalTotalVariation η l θ P) : TendstoInMeasureVague η l θ P := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInMeasureVague_of_tendstoInMeasureLocalTotalVariation h

variable {d : ℕ}

end ChecksConvergence

end Kallenberg

