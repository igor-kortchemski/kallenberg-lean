/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.FunctionalConvergence.ContinuousLaw
public import Kallenberg.Internal.FunctionalConvergence.ContinuousTransfer
public import Kallenberg.Internal.FunctionalConvergence.FixedJumps
public import Kallenberg.Internal.FunctionalConvergence.GridSeparation
public import Kallenberg.Internal.FunctionalConvergence.TightPaths
public import Kallenberg.Internal.FunctionalConvergence.TightValues
public import Kallenberg.Internal.FunctionalConvergence.WeakPaths
public import Kallenberg.Internal.FunctionalConvergence.WeakTests
public import Kallenberg.FunctionalConvergence.PathCompactness

/-! # Tightness and convergence in distribution of càdlàg processes

[kallenberg2021], 23.8, 23.9. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

/-! ### A5.3: properties of the Skorohod topology -/

namespace Kallenberg

/-! ### 23.8: tightness for the Skorohod topology -/

/-- [kallenberg2021], Theorem 23.8: let `X i` be càdlàg processes on `ℝ≥0` with values in a
separable, complete metric space `S`, and `A` dense in `ℝ≥0`. The family is tight in the space of
càdlàg paths, for the Skorohod topology, iff (i) the variables `X i t` are tight in `S`, for every
`t ∈ A`, and (ii) `sup_i E (w̃_t (X i, h) ∧ 1) → 0` as `h → 0`, for every `t > 0`. -/
theorem isTightMeasureSet_cadlagMap_iff {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {A : Set ℝ≥0} (hA : Dense A) {X : ∀ i, Ω i → CadlagMap ℝ≥0 S}
    (hX : ∀ i, AEMeasurable (X i) (P i)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) ↔
      (∀ t ∈ A, IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ X i ω t)) ∧
        ∀ t : ℝ≥0, 0 < t →
          Tendsto (fun h ↦ ⨆ i, ∫⁻ ω, min (modifiedModulus (X i ω) t h) 1 ∂P i) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_cadlagMap_iff hA hX

/-- [kallenberg2021], Theorem 23.8 (iii): if the càdlàg processes `X i` are tight for the Skorohod
topology, then for every `t` the variables `X i s`, for all `i` and all `s ≤ t` together, are tight
in `S`. -/
theorem isTightMeasureSet_biUnion_eval_cadlagMap {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    {X : ∀ i, Ω i → CadlagMap ℝ≥0 S} (hX : ∀ i, AEMeasurable (X i) (P i))
    (h : IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i))) (t : ℝ≥0) :
    IsTightMeasureSet (⋃ s ∈ Set.Iic t, Set.range fun i ↦ (P i).map fun ω ↦ X i ω s) := by
  exact Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_biUnion_eval_cadlagMap hX h t

/-! ### 23.9: convergence in distribution of càdlàg processes -/

/-- [kallenberg2021], Theorem 23.9 (i): a càdlàg process `Z` is almost surely continuous at every
fixed time outside a countable set. So the times with `Z t = Z (t-)` almost surely form a dense set,
and the sets `A` of `tendstoInDistribution_cadlagMap_iff` exist. -/
theorem countable_setOf_not_ae_continuousAt {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] [TopologicalSpace S]
    [TopologicalSpace.MetrizableSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {Z : Ω → CadlagMap ℝ≥0 S}
    (hZ : AEMeasurable Z P) : {t : ℝ≥0 | ¬ ∀ᵐ ω ∂P, ContinuousAt (Z ω) t}.Countable := by
  exact Kallenberg.Internal.FunctionalConvergence.countable_setOf_not_ae_continuousAt hZ

section ConvergenceInDistribution

variable {Ω' S : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] [MetricSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] {Z : Ω' → CadlagMap ℝ≥0 S}

/-- [kallenberg2021], Theorem 23.9 (i) (Skorohod): let `Z, X 0, X 1, …` be càdlàg processes on `ℝ≥0`
with values in a separable, complete metric space `S`, and let `A` be a dense set of times `t` with
`Z t = Z (t-)` almost surely. Then `X n → Z` in distribution for the Skorohod topology iff the
finite-dimensional distributions converge for times in `A`, and `limsup_n E (w̃_t (X n, h) ∧ 1) → 0`
as `h → 0`, for every `t > 0`. The set `A` can be the set of all times with this property, see
`countable_setOf_not_ae_continuousAt`. -/
theorem tendstoInDistribution_cadlagMap_iff [CompleteSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} {A : Set ℝ≥0} (hA : Dense A)
    (hAZ : ∀ t ∈ A, ∀ᵐ ω ∂P', ContinuousAt (Z ω) t) (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z P P' ↔
      TendstoInFiniteDimDistribution (fun n t ω ↦ X n ω t) atTop (fun t ω ↦ Z ω t) A P P' ∧
        ∀ t : ℝ≥0, 0 < t →
          Tendsto (fun h ↦ limsup (fun n ↦ ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_cadlagMap_iff hA hAZ hX hZ

/-- [kallenberg2021], Theorem 23.9 (ii): let `A` be dense in `ℝ≥0`. Then `X n → Z` in distribution
for the locally uniform topology, with `Z` almost surely continuous, iff the finite-dimensional
distributions converge for times in `A`, and `limsup_n E (w_t (X n, h) ∧ 1) → 0` as `h → 0`, for
every `t > 0`, where `w_t` is the ordinary modulus on `[0, t]`. The continuity of `Z` is a part of
the conclusion in the second implication. -/
theorem tendstoLocallyUniformlyInDistribution_and_ae_continuous_iff [CompleteSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} {A : Set ℝ≥0} (hA : Dense A)
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P') :
    (TendstoLocallyUniformlyInDistribution X atTop Z P P' ∧ ∀ᵐ ω ∂P', Continuous (Z ω)) ↔
      TendstoInFiniteDimDistribution (fun n t ω ↦ X n ω t) atTop (fun t ω ↦ Z ω t) A P P' ∧
        ∀ t : ℝ≥0, 0 < t →
          Tendsto (fun h ↦ limsup (fun n ↦ ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (X n ω) h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoLocallyUniformlyInDistribution_and_ae_continuous_iff hA hX hZ

/-- [kallenberg2021], Theorem 23.9 (iii): if the limit `Z` is almost surely continuous, then
convergence in distribution for the Skorohod topology and for the locally uniform topology are the
same. The space `S` need not be complete, and the convergence is along any filter. -/
theorem tendstoInDistribution_cadlagMap_iff_tendstoLocallyUniformlyInDistribution {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {X : ∀ i, Ω i → CadlagMap ℝ≥0 S}
    (hZ : ∀ᵐ ω ∂P', Continuous (Z ω)) :
    TendstoInDistribution X l Z P P' ↔ TendstoLocallyUniformlyInDistribution X l Z P P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_cadlagMap_iff_tendstoLocallyUniformlyInDistribution hZ

end ConvergenceInDistribution

end Kallenberg
