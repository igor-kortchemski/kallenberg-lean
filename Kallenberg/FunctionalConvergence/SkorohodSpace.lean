/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.BallBasis
public import Kallenberg.Internal.FunctionalConvergence.ClockChoice
public import Kallenberg.Internal.FunctionalConvergence.ClockFit
public import Kallenberg.Internal.FunctionalConvergence.ClockLimit
public import Kallenberg.Internal.FunctionalConvergence.DenseSteps
public import Kallenberg.Internal.FunctionalConvergence.EvaluationBorel
public import Kallenberg.Internal.FunctionalConvergence.HorizonLimit
public import Kallenberg.Internal.FunctionalConvergence.LogWindows
public import Kallenberg.Internal.FunctionalConvergence.MovingJump
public import Kallenberg.Internal.FunctionalConvergence.PathVersions
public import Kallenberg.Internal.FunctionalConvergence.SmallCuts
public import Kallenberg.Internal.FunctionalConvergence.StepSampler

/-! # The space of càdlàg paths with the Skorohod topology

[kallenberg2021], A5.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

/-! ### A5.3: properties of the Skorohod topology -/

namespace Kallenberg

section Topology

variable {T E : Type*} [UniformSpace T] [LinearOrder T] [OrderTopology T] [UniformSpace E]

/-- [kallenberg2021], Lemma A5.3: for every uniform structure on `E`, the basic neighbourhoods of a
path `x` for the Skorohod topology are the sets of the paths `y` such that, for some increasing
bijection `φ`, `φ t` is uniformly close to `t` and `y (φ t)` uniformly close to `x t`, for `t` in a
compact set. So the topology that a metric of `E` defines in this way depends only on the topology
of `E`. The time set is any ordered space with the order topology, such as `ℝ≥0` or `[0, 1]`; it
need not be locally compact. -/
theorem hasBasis_nhds_cadlagMap (x : CadlagMap T E) :
    (𝓝 x).HasBasis (fun p : Set T × Set (T × T) × Set (E × E) ↦ IsCompact p.1 ∧ p.2.1 ∈ 𝓤 T ∧ p.2.2 ∈ 𝓤 E)
      fun p ↦ x.skorohodBall p.1 p.2.1 p.2.2 := by
  exact Kallenberg.Internal.FunctionalConvergence.hasBasis_nhds_cadlagMap x

/-- For [kallenberg2021], Lemma A5.3 (i) and formula (2) of Appendix 5, `x_i → y` for the Skorohod
topology if and only if there are increasing bijections `φ_i` of the time set `T` such that
`φ_i → id` and `x_i ∘ φ_i → y`, both locally uniformly. The convergence is along any filter,
including the filters for nets. The time set `T` is locally compact and σ-compact, and the
uniformities of `T` and the value space `E` have countable bases. The time set can be `ℝ≥0`, as in
the book, or `[0, 1]`. -/
theorem tendsto_cadlagMap_iff_exists_orderIso [LocallyCompactSpace T] [SigmaCompactSpace T] [(𝓤 T).IsCountablyGenerated]
    [(𝓤 E).IsCountablyGenerated] {ι : Type*} {l : Filter ι} {x : ι → CadlagMap T E} {y : CadlagMap T E} :
    Tendsto x l (𝓝 y) ↔ ∃ φ : ι → T ≃o T, TendstoLocallyUniformly (fun i t ↦ φ i t) id l ∧
      TendstoLocallyUniformly (fun i t ↦ x i (φ i t)) y l := by
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_cadlagMap_iff_exists_orderIso

end Topology

/-- [kallenberg2021], after formula (2) of Appendix 5: locally uniform convergence implies Skorohod
convergence, that is, the locally uniform topology is finer than the Skorohod topology. -/
theorem locallyUniformTopology_le_skorohodTopology {T E : Type*} [TopologicalSpace T] [LinearOrder T] [UniformSpace E] :
    CadlagMap.locallyUniformTopology T E ≤ (CadlagMap.skorohodTopology : TopologicalSpace (CadlagMap T E)) := by
  exact Kallenberg.Internal.FunctionalConvergence.locallyUniformTopology_le_skorohodTopology

/-- [kallenberg2021], after formula (2) of Appendix 5: Skorohod convergence does not imply locally
uniform convergence, for real paths on `ℝ≥0` and on `[0, 1]`. -/
theorem not_skorohodTopology_le_locallyUniformTopology :
    ¬ (CadlagMap.skorohodTopology : TopologicalSpace (CadlagMap ℝ≥0 ℝ)) ≤ CadlagMap.locallyUniformTopology ℝ≥0 ℝ ∧
      ¬ (CadlagMap.skorohodTopology : TopologicalSpace (CadlagMap unitInterval ℝ)) ≤ CadlagMap.locallyUniformTopology unitInterval ℝ := by
  exact Kallenberg.Internal.FunctionalConvergence.not_skorohodTopology_le_locallyUniformTopology

end Kallenberg

namespace CadlagMap

/-- [kallenberg2021], Lemma A5.3 (ii): for a Polish space `S`, the space of càdlàg paths on `ℝ≥0` is
Polish for the Skorohod topology. -/
instance polishSpace_nnreal {S : Type*} [TopologicalSpace S] [PolishSpace S] : PolishSpace (CadlagMap ℝ≥0 S) := by
  exact Kallenberg.Internal.FunctionalConvergence.polishSpace_nnreal

/-- [kallenberg2021], Lemma A5.3 (ii), for the time set `[0, 1]`: for a Polish space `S`, the space
of càdlàg paths on `[0, 1]` is Polish for the Skorohod topology. -/
instance polishSpace_unitInterval {S : Type*} [TopologicalSpace S] [PolishSpace S] : PolishSpace (CadlagMap unitInterval S) := by
  exact Kallenberg.Internal.FunctionalConvergence.polishSpace_unitInterval

/-- [kallenberg2021], Lemma A5.3 (iii): the Borel σ-field of the Skorohod topology on the paths on
`ℝ≥0` is generated by the evaluations `x ↦ x t`. The space `S` is separable and metrizable; it need
not be complete. -/
instance borelSpace_nnreal {S : Type*} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] : BorelSpace (CadlagMap ℝ≥0 S) := by
  exact Kallenberg.Internal.FunctionalConvergence.borelSpace_nnreal

/-- [kallenberg2021], Lemma A5.3 (iii), for the time set `[0, 1]`: the Borel σ-field of the Skorohod
topology on the paths on `[0, 1]` is generated by the evaluations `x ↦ x t`. -/
instance borelSpace_unitInterval {S : Type*} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] : BorelSpace (CadlagMap unitInterval S) := by
  exact Kallenberg.Internal.FunctionalConvergence.borelSpace_unitInterval

end CadlagMap

namespace Kallenberg

/-! ### Checks of the path space and of the modified modulus -/

/-- [kallenberg2021], before Theorem 23.8: random elements of the space of càdlàg paths are the
càdlàg processes. Let `S` be pseudometrizable, with its Borel σ-field. If the variables `Y t` are
measurable up to null sets, and almost every path of `Y` is càdlàg, then `Y` is almost surely equal,
at all times together, to a measurable map into the space of càdlàg paths. -/
theorem exists_measurable_cadlagMap_of_ae_isCadlag {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [TopologicalSpace S]
    [TopologicalSpace.PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S] {Y : ℝ≥0 → Ω → S} (hY : ∀ t, AEMeasurable (Y t) P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) :
    ∃ X : Ω → CadlagMap ℝ≥0 S, Measurable X ∧ ∀ᵐ ω ∂P, ∀ t, X ω t = Y t ω := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_measurable_cadlagMap_of_ae_isCadlag hY hcadlag

/-- Check of `CadlagMap.inducedFiltration`: a càdlàg process is adapted to the filtration it
induces, and this filtration is the smallest one with this property. -/
theorem adapted_inducedFiltration_and_le {Ω S : Type*} {m : MeasurableSpace Ω} [TopologicalSpace S] [MeasurableSpace S]
    {X : Ω → CadlagMap ℝ≥0 S} (hX : Measurable X) :
    Adapted (CadlagMap.inducedFiltration X hX) (fun t ω ↦ X ω t) ∧
      ∀ 𝓕 : Filtration ℝ≥0 m, Adapted 𝓕 (fun t ω ↦ X ω t) → CadlagMap.inducedFiltration X hX ≤ 𝓕 := by
  exact Kallenberg.Internal.FunctionalConvergence.adapted_inducedFiltration_and_le hX

end Kallenberg
