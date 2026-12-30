/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
public import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel
public import Kallenberg.Internal.FunctionalConvergence.EvaluationSigmaField
public import Kallenberg.Internal.FunctionalConvergence.ModulusContinuityChecks
public import Kallenberg.Internal.FunctionalConvergence.DistributionTightnessChecks
public import Kallenberg.Internal.FunctionalConvergence.LocallyUniformDistributionChecks

/-! # Path spaces and locally uniform convergence in distribution

[kallenberg2021], 22.9. -/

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

/-! ### Checks of the definitions -/

section PathChecks

/-- Check of the σ-field on `CadlagMap T E`: a map into the space of càdlàg paths is measurable iff
all its coordinates are. So the random elements of this space are the processes with càdlàg paths.
-/
theorem measurable_cadlagMap_iff {T E Z : Type*} [TopologicalSpace T] [Preorder T] [TopologicalSpace E] [MeasurableSpace E]
    [MeasurableSpace Z] {g : Z → CadlagMap T E} : Measurable g ↔ ∀ t, Measurable fun z ↦ g z t := by
  exact Kallenberg.Internal.FunctionalConvergence.measurable_cadlagMap_iff

/-- Check of `CadlagMap`: for a Polish space `E`, the càdlàg paths on `[0, 1]` and on `ℝ≥0`, with
the σ-field of the evaluations, form standard Borel spaces. -/
theorem standardBorelSpace_cadlagMap (E : Type*) [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] :
    StandardBorelSpace (CadlagMap I E) ∧ StandardBorelSpace (CadlagMap ℝ≥0 E) := by
  exact Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_cadlagMap E

/-- Check of `CadlagMap.locallyUniformTopology` on `[0, 1]`: continuity at a path `x` is continuity
for the uniform distance. -/
theorem continuousAt_locallyUniformTopology_iff {E : Type*} [PseudoMetricSpace E] {f : CadlagMap I E → ℝ} {x : CadlagMap I E} :
    ContinuousAt[CadlagMap.locallyUniformTopology I E] f x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : CadlagMap I E, (∀ t, dist (y t) (x t) < δ) → |f y - f x| < ε := by
  exact Kallenberg.Internal.FunctionalConvergence.continuousAt_locallyUniformTopology_iff

/-- Check of `CadlagMap.locallyUniformTopology` on `ℝ≥0`: convergence is uniform convergence on
compact sets. -/
theorem tendsto_locallyUniformTopology_iff {ι E : Type*} [UniformSpace E] {l : Filter ι} {x : ι → CadlagMap ℝ≥0 E}
    {y : CadlagMap ℝ≥0 E} :
    Tendsto x l (@nhds _ (CadlagMap.locallyUniformTopology ℝ≥0 E) y) ↔
      ∀ K : Set ℝ≥0, IsCompact K → TendstoUniformlyOn (fun i t ↦ x i t) y l K := by
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_locallyUniformTopology_iff

/-- [kallenberg2021], before Theorem 22.9: the uniform distance is measurable for the evaluations,
and so are the open balls. -/
theorem measurable_iSup_edist_and_measurableSet_iSup_edist_lt {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] :
    (Measurable fun p : CadlagMap I E × CadlagMap I E ↦ ⨆ t, edist (p.1 t) (p.2 t)) ∧
      ∀ (x : CadlagMap I E) (r : ℝ≥0∞), MeasurableSet {y : CadlagMap I E | ⨆ t, edist (x t) (y t) < r} := by
  exact Kallenberg.Internal.FunctionalConvergence.measurable_iSup_edist_and_measurableSet_iSup_edist_lt

/-- [kallenberg2021], footnote before Theorem 22.9: the σ-field of the evaluations is strictly
smaller than the Borel σ-field of the uniform norm. This is why the topology is not an instance. -/
theorem measurableSpace_cadlagMap_lt_borel :
    (inferInstance : MeasurableSpace (CadlagMap I ℝ)) < @borel _ (CadlagMap.locallyUniformTopology I ℝ) := by
  exact Kallenberg.Internal.FunctionalConvergence.measurableSpace_cadlagMap_lt_borel

/-- [kallenberg2021], after Lemma 22.10: the value at time `1` and the uniform norm are measurable
and continuous functionals, to which Theorem 22.9 applies. -/
theorem measurable_and_continuous_eval_one_and_iSup_abs :
    ((Measurable fun x : CadlagMap I ℝ ↦ x 1) ∧
      Continuous[CadlagMap.locallyUniformTopology I ℝ, inferInstance] fun x : CadlagMap I ℝ ↦ x 1) ∧
      (Measurable fun x : CadlagMap I ℝ ↦ ⨆ t, |x t|) ∧
        Continuous[CadlagMap.locallyUniformTopology I ℝ, inferInstance] fun x : CadlagMap I ℝ ↦ ⨆ t, |x t| := by
  exact Kallenberg.Internal.FunctionalConvergence.measurable_and_continuous_eval_one_and_iSup_abs

end PathChecks

section ConvergenceChecks

variable {ι : Type*} {Ω : ι → Type*} {Ω' S T : Type*} {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {P' : Measure Ω'} [IsProbabilityMeasure P'] {l : Filter ι}

/-- [kallenberg2021], formula (1) of Chapter 23: convergence in `C(T, S)` for the compact-open
topology is locally uniform convergence, `sup {ρ (x_i t, y t) ; t ∈ K} → 0` for every compact `K`.
-/
theorem tendsto_continuousMap_iff_iSup_edist [TopologicalSpace T] [PseudoMetricSpace S] {x : ι → C(T, S)} {y : C(T, S)} :
    Tendsto x l (𝓝 y) ↔ ∀ K : Set T, IsCompact K → Tendsto (fun i ↦ ⨆ t ∈ K, edist (x i t) (y t)) l (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_continuousMap_iff_iSup_edist

/-- Check of `modulusOfContinuityOn`: for a function that is continuous on a compact set, the
modulus tends to `0` with `h`. -/
theorem tendsto_modulusOfContinuityOn [PseudoMetricSpace T] [PseudoMetricSpace S] {K : Set T} (hK : IsCompact K) {x : T → S}
    (hx : ContinuousOn x K) : Tendsto (modulusOfContinuityOn K x) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_modulusOfContinuityOn hK hx

/-- [kallenberg2021], before Theorem 23.4: for a compact `K` and a fixed `h`, the modulus of
continuity is a continuous function of the path `x` in `C(T, S)`, hence a measurable one. -/
theorem continuous_modulusOfContinuityOn [PseudoMetricSpace T] [PseudoMetricSpace S] {K : Set T} (hK : IsCompact K) (h : ℝ) :
    Continuous fun x : C(T, S) ↦ modulusOfContinuityOn K x h := by
  exact Kallenberg.Internal.FunctionalConvergence.continuous_modulusOfContinuityOn hK h

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- [kallenberg2021], formula (4) of Chapter 23: a family of random elements of a metric space is
tight, that is, the set of its laws is tight in the sense of Mathlib, iff
`inf_K sup_i P (ξ i ∉ K) = 0`, where `K` runs through the compact sets. -/
theorem isTightMeasureSet_range_map_iff [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S] {ξ : ∀ i, Ω i → S}
    (hξ : ∀ i, AEMeasurable (ξ i) (P i)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (ξ i)) ↔
      ⨅ (K : Set S) (_ : IsCompact K), ⨆ i, P i {ω | ξ i ω ∉ K} = 0 := by
  exact Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_range_map_iff hξ

/-- Check of `IsRelativelyCompactInDistribution`: in a separable metric space it says that the set
of the laws has a compact closure for the weak topology. -/
theorem isRelativelyCompactInDistribution_iff_isCompact_closure [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {ξ : ∀ i, Ω i → S} (hξ : ∀ i, AEMeasurable (ξ i) (P i)) :
    IsRelativelyCompactInDistribution ξ P ↔
      IsCompact (X := ProbabilityMeasure S) (closure (Set.range fun i ↦ ⟨(P i).map (ξ i), inferInstance⟩)) := by
  exact Kallenberg.Internal.FunctionalConvergence.isRelativelyCompactInDistribution_iff_isCompact_closure hξ

/-- Check of `TendstoInFiniteDimDistribution`: for a finite set of times `Fin n`, it is the
convergence in distribution of the vectors. -/
theorem tendstoInFiniteDimDistribution_fin_iff [TopologicalSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {n : ℕ} {X : ∀ i, Fin n → Ω i → S} {Z : Fin n → Ω' → S} :
    TendstoInFiniteDimDistribution X l Z Set.univ P P' ↔ TendstoInDistribution (fun i ω j ↦ X i j ω) l (fun ω j ↦ Z j ω) P P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInFiniteDimDistribution_fin_iff

/-- Check of `TendstoLocallyUniformlyInDistribution`: for processes with continuous paths it is the
convergence in distribution in `C(ℝ≥0, S)`, so that the notation of the book has the same meaning in
23.5 and in 23.9. -/
theorem tendstoLocallyUniformlyInDistribution_toCadlagMap_iff [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] {X : ∀ i, Ω i → C(ℝ≥0, S)} {Z : Ω' → C(ℝ≥0, S)} :
    TendstoLocallyUniformlyInDistribution (fun i ω ↦ (X i ω).toCadlagMap) l (fun ω ↦ (Z ω).toCadlagMap) P P' ↔
      TendstoInDistribution X l Z P P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoLocallyUniformlyInDistribution_toCadlagMap_iff

/-- Check of `TendstoLocallyUniformlyInDistribution` on `[0, 1]`, for a limit with almost surely
continuous paths: it is equivalent to the convergence in distribution of the real variables
`f (X i)` to `f Z`, for every measurable functional `f`, bounded or not, that is almost surely
continuous at `Z` for the uniform norm. This is the form of Theorem 22.9. -/
theorem tendstoLocallyUniformlyInDistribution_iff_forall_comp [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] {X : ∀ i, Ω i → CadlagMap I S} {Z : Ω' → CadlagMap I S} (hX : ∀ i, AEMeasurable (X i) (P i))
    (hZ : AEMeasurable Z P') (hcont : ∀ᵐ ω ∂P', Continuous (Z ω)) :
    TendstoLocallyUniformlyInDistribution X l Z P P' ↔
      ∀ f : CadlagMap I S → ℝ, Measurable f → (∀ᵐ ω ∂P', ContinuousAt[CadlagMap.locallyUniformTopology I S] f (Z ω)) →
        TendstoInDistribution (fun i ω ↦ f (X i ω)) l (fun ω ↦ f (Z ω)) P P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoLocallyUniformlyInDistribution_iff_forall_comp hX hZ hcont

end ConvergenceChecks

end Kallenberg

