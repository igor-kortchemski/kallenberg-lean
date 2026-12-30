/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.ContinuousPathConvergence
public import Kallenberg.Internal.FunctionalConvergence.ProhorovTightness
public import Kallenberg.Internal.FunctionalConvergence.ContinuousPathTightnessCriterion
public import Kallenberg.Internal.FunctionalConvergence.ContinuousProcessDistribution

/-! # Tightness and convergence of continuous processes

[kallenberg2021], 23.1 to 23.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

/-- The càdlàg paths on `ℝ≥0` of this file and those of the earlier chapters form the same
measurable space. -/
noncomputable example (E : Type*) [TopologicalSpace E] [MeasurableSpace E] : CadlagMap ℝ≥0 E ≃ᵐ CadlagPath E :=
  CadlagMap.measurableEquivSubtype ℝ≥0 E

/-- The continuous paths on `ℝ≥0` of this file and those of the earlier chapters form the same
measurable space. -/
noncomputable example (E : Type*) [TopologicalSpace E] [SecondCountableTopology E] [RegularSpace E] [MeasurableSpace E] [BorelSpace E] :
    C(ℝ≥0, E) ≃ᵐ ContinuousPath E := MeasurableEquiv.continuousMapToFun ℝ≥0 E

/-- Continuity at a point for a named topology `t` on the source. -/
local notation "ContinuousAt[" t "]" => @ContinuousAt _ _ t _

namespace Kallenberg

/-! ### 23.1: convergence in `C(T, S)` -/

/-- [kallenberg2021], Lemma 23.1: let `T` be locally compact and `A` dense in `T`. Then `x_i → y` in
`C(T, S)`, locally uniformly, iff (i) `x_i t → y t` for every `t ∈ A`, and (ii)
`limsup_i w_K (x_i, h) → 0` as `h → 0`, for every compact `K`. The book has sequences, and separable
and complete spaces; neither is needed. -/
theorem tendsto_continuousMap_iff_modulusOfContinuityOn {ι T S : Type*} [PseudoMetricSpace T] [LocallyCompactSpace T]
    [PseudoMetricSpace S] {l : Filter ι} {A : Set T} (hA : Dense A) {x : ι → C(T, S)} {y : C(T, S)} :
    Tendsto x l (𝓝 y) ↔ (∀ t ∈ A, Tendsto (fun i ↦ x i t) l (𝓝 (y t))) ∧
      ∀ K : Set T, IsCompact K → Tendsto (fun h ↦ limsup (fun i ↦ modulusOfContinuityOn K (x i) h) l) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_continuousMap_iff_modulusOfContinuityOn hA

/-! ### 23.2 and 23.3: tightness and relative compactness -/

section Tightness

variable {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)]

/-- [kallenberg2021], Theorem 23.2 (Prohorov), (i) ⇒ (ii): in a metric space, which need not be
separable, a tight family of random elements is relatively compact in distribution. -/
theorem isRelativelyCompactInDistribution_of_isTightMeasureSet [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S] {ξ : ∀ i, Ω i → S} (hξ : ∀ i, AEMeasurable (ξ i) (P i))
    (h : IsTightMeasureSet (Set.range fun i ↦ (P i).map (ξ i))) : IsRelativelyCompactInDistribution ξ P := by
  exact Kallenberg.Internal.FunctionalConvergence.isRelativelyCompactInDistribution_of_isTightMeasureSet hξ h

/-- [kallenberg2021], Theorem 23.2 (Prohorov): in a separable and complete metric space, a family of
random elements is tight iff it is relatively compact in distribution. -/
theorem isTightMeasureSet_iff_isRelativelyCompactInDistribution [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S]
    [BorelSpace S] {ξ : ∀ i, Ω i → S} (hξ : ∀ i, AEMeasurable (ξ i) (P i)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (ξ i)) ↔ IsRelativelyCompactInDistribution ξ P := by
  exact Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_iff_isRelativelyCompactInDistribution hξ

/-- [kallenberg2021], after Theorem 23.2: in a separable and complete metric space every single
random element is tight, and for a sequence the supremum in the definition of tightness may be
replaced by an upper limit. -/
theorem isTightMeasureSet_singleton_map_and_range_iff_limsup [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S]
    [BorelSpace S] :
    (∀ {Ω₀ : Type*} {_ : MeasurableSpace Ω₀} (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (ξ : Ω₀ → S), AEMeasurable ξ P₀ →
      ⨅ (K : Set S) (_ : IsCompact K), P₀ {ω | ξ ω ∉ K} = 0) ∧
      ∀ {Ω : ℕ → Type*} {_ : ∀ n, MeasurableSpace (Ω n)} (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
        (ξ : ∀ n, Ω n → S), (∀ n, AEMeasurable (ξ n) (P n)) →
          (IsTightMeasureSet (Set.range fun n ↦ (P n).map (ξ n)) ↔
            ⨅ (K : Set S) (_ : IsCompact K), limsup (fun n ↦ P n {ω | ξ n ω ∉ K}) atTop = 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_singleton_map_and_range_iff_limsup

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- [kallenberg2021], Lemma 23.3: tightness is preserved by continuous maps. -/
theorem isTightMeasureSet_range_map_comp {S' : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [TopologicalSpace S'] [T2Space S'] [MeasurableSpace S'] [BorelSpace S'] {ξ : ∀ i, Ω i → S}
    (hξ : ∀ i, AEMeasurable (ξ i) (P i)) {f : S → S'} (hf : Continuous f)
    (h : IsTightMeasureSet (Set.range fun i ↦ (P i).map (ξ i))) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ f (ξ i ω)) := by
  exact Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_range_map_comp hξ hf h

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- [kallenberg2021], Lemma 23.3, last assertion: a family of random elements of a subset `A` of `S`
that is tight in `A` is tight in `S`. The set `A` need not be measurable. -/
theorem isTightMeasureSet_range_map_subtype_val [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S] {A : Set S}
    {ξ : ∀ i, Ω i → A} (hξ : ∀ i, AEMeasurable (ξ i) (P i)) (h : IsTightMeasureSet (Set.range fun i ↦ (P i).map (ξ i))) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ (ξ i ω : S)) := by
  exact Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_range_map_subtype_val hξ h

/-! ### 23.4: tightness in `C(T, S)` -/

variable {T : Type*} [MetricSpace T] [LocallyCompactSpace T] [SecondCountableTopology T] [MetricSpace S] [CompleteSpace S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

omit [SecondCountableTopology S] in
/-- [kallenberg2021], Theorem 23.4 (Prohorov): let `X i` be continuous processes on `T` with values
in `S`, and `A` dense in `T`. The family is tight in `C(T, S)` iff (i) the variables `X i t` are
tight in `S`, for every `t ∈ A`, and (ii) `sup_i E (w_K (X i, h) ∧ 1) → 0` as `h → 0`, for every
compact `K`. The space `T` need not be complete. -/
theorem isTightMeasureSet_continuousMap_iff {A : Set T} (hA : Dense A) {X : ∀ i, Ω i → C(T, S)}
    (hX : ∀ i, AEMeasurable (X i) (P i)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) ↔
      (∀ t ∈ A, IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ X i ω t)) ∧
        ∀ K : Set T, IsCompact K →
          Tendsto (fun h ↦ ⨆ i, ∫⁻ ω, min (modulusOfContinuityOn K (X i ω) h) 1 ∂P i) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_continuousMap_iff hA hX

omit [∀ i, IsProbabilityMeasure (P i)] [LocallyCompactSpace T] [SecondCountableTopology T] [CompleteSpace S]
  [SecondCountableTopology S] in
/-- [kallenberg2021], Theorem 23.4 (iii): if the continuous processes `X i` are tight in `C(T, S)`,
then for every compact `K` the variables `X i t`, for all `i` and all `t ∈ K` together, are tight in
`S`. -/
theorem isTightMeasureSet_biUnion_eval_of_isTightMeasureSet {X : ∀ i, Ω i → C(T, S)} (hX : ∀ i, AEMeasurable (X i) (P i))
    (h : IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i))) {K : Set T} (hK : IsCompact K) :
    IsTightMeasureSet (⋃ t ∈ K, Set.range fun i ↦ (P i).map fun ω ↦ X i ω t) := by
  exact Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_biUnion_eval_of_isTightMeasureSet hX h hK

end Tightness

/-! ### 23.5: convergence of continuous processes -/

/-- [kallenberg2021], Corollary 23.5 (Prohorov): let `Z, X 0, X 1, …` be continuous processes on `T`
with values in `S`, and `A` dense in `T`. Then `X n → Z` in distribution in `C(T, S)`, for the
locally uniform topology, iff (i) the finite-dimensional distributions converge for times in `A`,
and (ii) `limsup_n E (w_K (X n, h) ∧ 1) → 0` as `h → 0`, for every compact `K`. The space `T` need
not be complete. -/
theorem tendstoInDistribution_continuousMap_iff {Ω : ℕ → Type*} {Ω' T S : Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {m' : MeasurableSpace Ω'} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MetricSpace T] [LocallyCompactSpace T] [SecondCountableTopology T] [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {A : Set T} (hA : Dense A) {X : ∀ n, Ω n → C(T, S)} {Z : Ω' → C(T, S)}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z P P' ↔
      TendstoInFiniteDimDistribution (fun n t ω ↦ X n ω t) atTop (fun t ω ↦ Z ω t) A P P' ∧
        ∀ K : Set T, IsCompact K →
          Tendsto (fun h ↦ limsup (fun n ↦ ∫⁻ ω, min (modulusOfContinuityOn K (X n ω) h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_continuousMap_iff hA hX hZ

end Kallenberg

