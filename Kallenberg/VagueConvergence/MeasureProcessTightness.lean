/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.VagueConvergence.JointOscillation
public import Kallenberg.Internal.VagueConvergence.MassContainment
public import Kallenberg.Internal.VagueConvergence.ProjectionTightness
public import Kallenberg.Internal.VagueConvergence.TriplePartition
public import Kallenberg.Internal.VagueConvergence.VagueCoordinates
public import Kallenberg.Internal.VagueConvergence.VaguePathCompactness
public import Kallenberg.VagueConvergence.VagueCadlagPaths

/-! # Compactness and tightness of measure-valued càdlàg paths

[kallenberg2021], 23.23, A5.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section LocallyCompact

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  [Bornology S]

/-! ### A5.7: compactness for measure-valued paths -/

/-- [kallenberg2021], Theorem A5.7: on a locally compact, second countable Hausdorff space `S`,
there is a sequence `f_0, f_1, …` in `Ĉ_S` such that, for every set `A` of càdlàg paths in `𝓜_S`,
the set `A` is relatively compact for the Skorohod topology iff for every `j` the set of the real
paths `t ↦ x_t f_j`, `x ∈ A`, is relatively compact. The sequence does not depend on `A`. -/
theorem exists_seq_forall_isCompact_closure_cadlagMap_iff_testIntegral (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B)) :
    ∃ (f : ℕ → S → ℝ≥0) (hf : ∀ j, IsVagueTestFunction (f j)), ∀ A : Set (CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S)),
      IsCompact (closure A) ↔ ∀ j, IsCompact (closure (CadlagMap.postcomp (BoundedlyFiniteMeasure.testIntegral (hf j)) '' A)) := by
  exact Kallenberg.Internal.VagueConvergence.exists_seq_forall_isCompact_closure_cadlagMap_iff_testIntegral hb

/-- [kallenberg2021], Theorem A5.7, with all the test functions: a set `A` of càdlàg paths in `𝓜_S`
is relatively compact for the Skorohod topology iff for every `f` in `Ĉ_S` the set of the real paths
`t ↦ x_t f`, `x ∈ A`, is relatively compact. -/
theorem isCompact_closure_cadlagMap_iff_forall_testIntegral (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    {A : Set (CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S))} :
    IsCompact (closure A) ↔ ∀ (f : S → ℝ≥0) (hf : IsVagueTestFunction f),
      IsCompact (closure (CadlagMap.postcomp (BoundedlyFiniteMeasure.testIntegral hf) '' A)) := by
  exact Kallenberg.Internal.VagueConvergence.isCompact_closure_cadlagMap_iff_forall_testIntegral hb

/-! ### 23.23: tightness of measure-valued processes -/

/-- For [kallenberg2021], Theorem 23.23, let `S` be locally compact, second countable and Hausdorff,
with bounded sets exactly those whose closures are compact. Let `X_i` be any family of almost
everywhere measurable maps into the space of càdlàg paths in `𝓜_S`, the boundedly finite measures on
`S`. The maps may be defined on different measure spaces, and it is not needed that the measures
`P i` be finite. The family of their pushforward measures is tight for the Skorohod topology if and
only if for every `f` in `Ĉ_S` the family of pushforwards under the scalar paths `t ↦ X_i t f` in
`[0, ∞)` is tight. -/
theorem isTightMeasureSet_cadlagMap_iff_forall_testIntegral (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B)) {ι : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S)}
    (hX : ∀ i, AEMeasurable (X i) (P i)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) ↔ ∀ (f : S → ℝ≥0) (hf : IsVagueTestFunction f),
      IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ (X i ω).postcomp (BoundedlyFiniteMeasure.testIntegral hf)) := by
  exact Kallenberg.Internal.VagueConvergence.isTightMeasureSet_cadlagMap_iff_forall_testIntegral hb hX

/-- A countable-test strengthening of [kallenberg2021], Theorem 23.23: on a locally compact, second
countable Hausdorff space `S`, there is one sequence `f_0, f_1, …` in `Ĉ_S` such that every set `M`
of measures on the space of càdlàg paths in `𝓜_S` is tight for the Skorohod topology iff for every
`j` its pushforwards under the scalar path projection `x ↦ (t ↦ x_t f_j)` into `[0, ∞)` are tight.
The sequence does not depend on `M`, and the measures in `M` need not be finite. -/
theorem exists_seq_forall_isTightMeasureSet_cadlagMap_iff_testIntegral (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B)) :
    ∃ (f : ℕ → S → ℝ≥0) (hf : ∀ j, IsVagueTestFunction (f j)), ∀ M : Set (Measure (CadlagMap ℝ≥0 (BoundedlyFiniteMeasure S))),
      IsTightMeasureSet M ↔
        ∀ j, IsTightMeasureSet ((fun μ ↦ μ.map (CadlagMap.postcomp (BoundedlyFiniteMeasure.testIntegral (hf j)))) '' M) := by
  exact Kallenberg.Internal.VagueConvergence.exists_seq_forall_isTightMeasureSet_cadlagMap_iff_testIntegral hb

end LocallyCompact

end Kallenberg
