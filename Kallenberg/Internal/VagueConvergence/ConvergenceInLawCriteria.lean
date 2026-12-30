/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Kallenberg.PointProcesses.LaplaceTransforms
public import Kallenberg.Internal.PointProcesses.RandomMeasureBasics
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.VagueConvergence.LaplaceFunctional
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results: convergence in law by tightness and identification of the limit

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueConvergenceInLaw`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.VagueConvergence

section General

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {l : Filter ι}

/-- `TendstoInLaw` only depends on the limit through its law. -/
theorem tendstoInLaw_of_map_eq {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ∀ i, Ω i → E} {Z : Ω' → E} {Ω'' : Type*} {m'' : MeasurableSpace Ω''} {P'' : Measure Ω''}
    {W : Ω'' → E} (hZ : AEMeasurable Z P') (hW : AEMeasurable W P'')
    (hlaw : P'.map Z = P''.map W) :
    TendstoInLaw X l Z P P' ↔ TendstoInLaw X l W P P'' := by
  have h : ∀ F : E →ᵇ ℝ, ∫ ω, F (Z ω) ∂P' = ∫ ω, F (W ω) ∂P'' := by
    intro F
    have hF1 : AEStronglyMeasurable (fun x : E => F x) (P'.map Z) :=
      F.continuous.measurable.aestronglyMeasurable
    have hF2 : AEStronglyMeasurable (fun x : E => F x) (P''.map W) :=
      F.continuous.measurable.aestronglyMeasurable
    calc ∫ ω, F (Z ω) ∂P' = ∫ x, F x ∂(P'.map Z) := (integral_map hZ hF1).symm
      _ = ∫ x, F x ∂(P''.map W) := by rw [hlaw]
      _ = ∫ ω, F (W ω) ∂P'' := integral_map hW hF2
  simp only [TendstoInLaw, h]

/-- Two limits with the same law give the same `TendstoInLaw` statement. -/
theorem tendstoInLaw_of_identDistrib {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ∀ i, Ω i → E} {Z : Ω' → E} {Ω'' : Type*} {m'' : MeasurableSpace Ω''} {P'' : Measure Ω''}
    {W : Ω'' → E} (h : IdentDistrib Z W P' P'') :
    TendstoInLaw X l Z P P' ↔ TendstoInLaw X l W P P'' := by
  exact tendstoInLaw_of_map_eq h.aemeasurable_fst h.aemeasurable_snd h.map_eq

/-- `TendstoInLaw` is invariant under almost sure equality of the variables and the limit. -/
theorem tendstoInLaw_congr_ae {E : Type*} [TopologicalSpace E]
    {X Y : ∀ i, Ω i → E} {Z W : Ω' → E}
    (hX : ∀ i, X i =ᵐ[P i] Y i) (hZ : Z =ᵐ[P'] W) :
    TendstoInLaw X l Z P P' ↔ TendstoInLaw Y l W P P' := by
  have hZ' : ∀ F : E →ᵇ ℝ, ∫ ω, F (Z ω) ∂P' = ∫ ω, F (W ω) ∂P' := by
    intro F
    exact integral_congr_ae (hZ.mono fun ω h => by simp [h])
  have hX' : ∀ (F : E →ᵇ ℝ) (i), ∫ ω, F (X i ω) ∂P i = ∫ ω, F (Y i ω) ∂P i := by
    intro F i
    exact integral_congr_ae (hX i |>.mono fun ω h => by simp [h])
  simp only [TendstoInLaw]
  constructor
  · intro h F
    simpa only [hZ' F, hX' F] using h F
  · intro h F
    simpa only [hZ' F, hX' F] using h F

/-- Composition of `TendstoInLaw` with a continuous map. -/
theorem tendstoInLaw_comp {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {g : E → F} (hg : Continuous g) {X : ∀ i, Ω i → E} {Z : Ω' → E}
    (h : TendstoInLaw X l Z P P') :
    TendstoInLaw (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (Z ω)) P P' := by
  intro F
  have hcomp := h (F.compContinuous ⟨g, hg⟩)
  simpa [BoundedContinuousFunction.compContinuous_apply] using hcomp

end General

section ConvergenceInLawProb

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {l : Filter ι}

/-- Check of `TendstoInLaw`: where the open sets are measurable, it is Mathlib's convergence in
distribution. -/
theorem tendstoInLaw_iff_tendstoInDistribution {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ∀ i, Ω i → E} {Z : Ω' → E} (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : AEMeasurable Z P') :
    TendstoInLaw X l Z P P' ↔ TendstoInDistribution X l Z P P' := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX hZ]
  rfl

end ConvergenceInLawProb

section Uniqueness

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {l : Filter ι}

/-- Uniqueness of the limit in law along a non-bottom filter. -/
theorem tendstoInLaw_unique {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [HasOuterApproxClosed E]
    [BorelSpace E] [l.NeBot] {X : ∀ i, Ω i → E} {Z : Ω' → E} {Ω'' : Type*} {m'' : MeasurableSpace Ω''}
    {P'' : Measure Ω''} [IsProbabilityMeasure P''] {W : Ω'' → E}
    (hZ : AEMeasurable Z P') (hW : AEMeasurable W P'')
    (h1 : TendstoInLaw X l Z P P') (h2 : TendstoInLaw X l W P P'') :
    P'.map Z = P''.map W := by
  have hZint : ∀ F : E →ᵇ ℝ, ∫ ω, F (Z ω) ∂P' = ∫ x, F x ∂(P'.map Z) := by
    intro F
    have hF : AEStronglyMeasurable (fun x : E => F x) (P'.map Z) :=
      F.continuous.measurable.aestronglyMeasurable
    exact (integral_map hZ hF).symm
  have hWint : ∀ F : E →ᵇ ℝ, ∫ ω, F (W ω) ∂P'' = ∫ x, F x ∂(P''.map W) := by
    intro F
    have hF : AEStronglyMeasurable (fun x : E => F x) (P''.map W) :=
      F.continuous.measurable.aestronglyMeasurable
    exact (integral_map hW hF).symm
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  have heq : ∫ ω, F (Z ω) ∂P' = ∫ ω, F (W ω) ∂P'' := tendsto_nhds_unique (h1 F) (h2 F)
  rw [← hZint F, ← hWint F]
  exact heq

/-- Outside a bottom filter, two limits in law of the same variables have the same law. -/
theorem identDistrib_of_tendstoInLaw_of_neBot {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [HasOuterApproxClosed E] [BorelSpace E] [l.NeBot] {X : ∀ i, Ω i → E} {Z : Ω' → E} {Ω'' : Type*}
    {m'' : MeasurableSpace Ω''} {P'' : Measure Ω''} [IsProbabilityMeasure P''] {W : Ω'' → E}
    (hZ : AEMeasurable Z P') (hW : AEMeasurable W P'')
    (h1 : TendstoInLaw X l Z P P') (h2 : TendstoInLaw X l W P P'') :
    IdentDistrib Z W P' P'' :=
  ⟨hZ, hW, tendstoInLaw_unique hZ hW h1 h2⟩

end Uniqueness

section TightnessMeasures

/-- A tight sequence of probability measures has a convergent subsequence. -/
theorem exists_tendsto_subseq_probabilityMeasure_of_isTightMeasureSet {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [T2Space E] [TopologicalSpace.PseudoMetrizableSpace E]
    [TopologicalSpace.SeparableSpace E]
    {μ : ℕ → ProbabilityMeasure E}
    (htight : IsTightMeasureSet (Set.range fun n ↦ ((μ n : ProbabilityMeasure E) : Measure E))) :
    ∃ (Q : ProbabilityMeasure E) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 Q) := by
  let S : Set (ProbabilityMeasure E) := {ν | (ν : Measure E) ∈ Set.range fun n ↦ (μ n : Measure E)}
  have hconv : {x : Measure E | ∃ ν ∈ S, (ν : Measure E) = x} =
      Set.range fun n ↦ (μ n : Measure E) := by
    ext x
    constructor
    · rintro ⟨ν, hν, rfl⟩
      exact hν
    · rintro ⟨n, rfl⟩
      exact ⟨μ n, ⟨n, rfl⟩, rfl⟩
  have hcompact : IsCompact (closure S) :=
    isCompact_closure_of_isTightMeasureSet (S := S) (by rw [hconv]; exact htight)
  have hmem : ∀ n, μ n ∈ closure S := fun n =>
    subset_closure (by
      show (μ n : Measure E) ∈ Set.range fun k ↦ (μ k : Measure E)
      exact ⟨n, rfl⟩)
  obtain ⟨Q, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq hmem
  exact ⟨Q, φ, hφ, hlim⟩

/-- If a sequence of probability measures is tight and all its convergent subsequences share the
limit `ν`, then it converges to `ν`. -/
theorem tendsto_probabilityMeasure_of_isTightMeasureSet_of_subseq {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [T2Space E] [TopologicalSpace.PseudoMetrizableSpace E]
    [TopologicalSpace.SeparableSpace E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (htight : IsTightMeasureSet (Set.range fun n ↦ ((μ n : ProbabilityMeasure E) : Measure E)))
    (huniq : ∀ (Q : ProbabilityMeasure E) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      Tendsto (μ ∘ φ) atTop (𝓝 Q) → Q = ν) :
    Tendsto μ atTop (𝓝 ν) := by
  refine Filter.tendsto_of_subseq_tendsto (fun ns hns => ?_)
  have hsub : IsTightMeasureSet
      (Set.range fun n ↦ (((μ ∘ ns) n : ProbabilityMeasure E) : Measure E)) := by
    refine htight.subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨ns n, rfl⟩
  obtain ⟨Q, ms, hms, hlim⟩ :=
    exists_tendsto_subseq_probabilityMeasure_of_isTightMeasureSet (μ := μ ∘ ns) hsub
  refine ⟨ms, ?_⟩
  have hQν : Q = ν := huniq Q (ns ∘ ms) (hns.comp hms.tendsto_atTop) hlim
  change Tendsto ((μ ∘ ns) ∘ ms) atTop (𝓝 ν)
  rw [← hQν]
  exact hlim

end TightnessMeasures

section TightnessLaws

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]

/-- The laws of a tight sequence of random variables have a convergent subsequence. -/
theorem exists_tendsto_subseq_law_of_isTightMeasureSet {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [T2Space E] [TopologicalSpace.PseudoMetrizableSpace E] [TopologicalSpace.SeparableSpace E]
    {X : ∀ n, Ω n → E}
    (htight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n))) :
    ∃ (Q : ProbabilityMeasure E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (β := ProbabilityMeasure E)
        (fun k ↦ (⟨(P (φ k)).map (X (φ k)), inferInstance⟩ : ProbabilityMeasure E)) atTop (𝓝 Q) := by
  let μ : ℕ → ProbabilityMeasure E := fun n => ⟨(P n).map (X n), inferInstance⟩
  have hμ : (Set.range fun n ↦ ((μ n : ProbabilityMeasure E) : Measure E)) =
      Set.range fun n ↦ (P n).map (X n) := by
    ext ν
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, rfl⟩
  obtain ⟨Q, φ, hφ, hlim⟩ :=
    exists_tendsto_subseq_probabilityMeasure_of_isTightMeasureSet (μ := μ) (by rw [hμ]; exact htight)
  exact ⟨Q, φ, hφ, hlim⟩

end TightnessLaws

section TightnessInLaw

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- If the laws of a tight sequence of random variables have every subsequential limit equal to
the law of `Z`, then `X n → Z` in law. -/
theorem tendstoInLaw_of_tight_of_subseq_unique {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [T2Space E] [TopologicalSpace.PseudoMetrizableSpace E] [TopologicalSpace.SeparableSpace E]
    {X : ∀ n, Ω n → E} {Z : Ω' → E} (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P')
    (htight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)))
    (huniq : ∀ (Q : ProbabilityMeasure E) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      Tendsto (β := ProbabilityMeasure E)
        (fun k ↦ (⟨(P (φ k)).map (X (φ k)), inferInstance⟩ : ProbabilityMeasure E)) atTop (𝓝 Q) →
      Q = ⟨P'.map Z, inferInstance⟩) :
    TendstoInLaw X atTop Z P P' := by
  let μ : ℕ → ProbabilityMeasure E := fun n => ⟨(P n).map (X n), inferInstance⟩
  let ν : ProbabilityMeasure E := ⟨P'.map Z, inferInstance⟩
  have htight' : IsTightMeasureSet (Set.range fun n ↦ ((μ n : ProbabilityMeasure E) : Measure E)) := by
    simpa only [μ, ProbabilityMeasure.coe_mk] using htight
  have hμ : Tendsto μ atTop (𝓝 ν) := by
    refine tendsto_probabilityMeasure_of_isTightMeasureSet_of_subseq (μ := μ) htight' huniq
  rw [tendstoInLaw_iff_tendstoInDistribution hX hZ]
  exact ⟨hX, hZ, hμ⟩

end TightnessInLaw

section Version

variable {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

omit [LocalizedSpace S] in
/-- The version of a random measure agrees with it almost surely. -/
theorem ae_coe_boundedlyFiniteVersion_eq {ξ : Ω → Measure S} {P : Measure Ω}
    (hξ : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) :
    ∀ᵐ ω ∂P, ((ξ ω).boundedlyFiniteVersion : Measure S) = ξ ω :=
  hξ.mono fun _ h => coe_boundedlyFiniteVersion_of_isBoundedlyFinite h

omit [LocalizedSpace S] in
/-- The version of a random measure agrees with it almost surely (from `IsRandomMeasure`). -/
theorem ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure {ξ : Ω → Measure S} {P : Measure Ω}
    (hξ : IsRandomMeasure ξ P) :
    ∀ᵐ ω ∂P, ((ξ ω).boundedlyFiniteVersion : Measure S) = ξ ω :=
  ae_coe_boundedlyFiniteVersion_eq hξ.ae_isBoundedlyFinite

/-- The law of a random measure and that of its version determine each other. -/
theorem identDistrib_boundedlyFiniteVersion_iff {P : Measure Ω} {P' : Measure Ω'}
    {ξ : Ω → Measure S} {η : Ω' → Measure S}
    (hξ : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) (hη : ∀ᵐ ω' ∂P', (η ω').IsBoundedlyFinite) :
    IdentDistrib (fun ω ↦ (ξ ω).boundedlyFiniteVersion) (fun ω' ↦ (η ω').boundedlyFiniteVersion) P P' ↔
      IdentDistrib ξ η P P' := by
  constructor
  · intro h
    have h' : IdentDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion : Measure S))
        (fun ω' ↦ ((η ω').boundedlyFiniteVersion : Measure S)) P P' :=
      h.comp BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
    have hξeq : P.map (fun ω ↦ ((ξ ω).boundedlyFiniteVersion : Measure S)) = P.map ξ :=
      Measure.map_congr (ae_coe_boundedlyFiniteVersion_eq hξ)
    have hηeq : P'.map (fun ω' ↦ ((η ω').boundedlyFiniteVersion : Measure S)) = P'.map η :=
      Measure.map_congr (ae_coe_boundedlyFiniteVersion_eq hη)
    refine ⟨h'.aemeasurable_fst.congr (ae_coe_boundedlyFiniteVersion_eq hξ), ?_, ?_⟩
    · exact h'.aemeasurable_snd.congr (ae_coe_boundedlyFiniteVersion_eq hη)
    · rw [← hξeq, ← hηeq]
      exact h'.map_eq
  · intro h
    exact h.comp measurable_boundedlyFiniteVersion

/-- The law of a random measure and that of its version determine each other. -/
theorem identDistrib_boundedlyFiniteVersion_iff_of_isRandomMeasure {P : Measure Ω} {P' : Measure Ω'}
    {ξ : Ω → Measure S} {η : Ω' → Measure S} (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P') :
    IdentDistrib (fun ω ↦ (ξ ω).boundedlyFiniteVersion) (fun ω' ↦ (η ω').boundedlyFiniteVersion) P P' ↔
      IdentDistrib ξ η P P' :=
  identDistrib_boundedlyFiniteVersion_iff hξ.ae_isBoundedlyFinite hη.ae_isBoundedlyFinite

end Version

section VagueCongruence

/-- `TendstoInLawVague` is invariant under almost sure equality of the random measures. -/
theorem tendstoInLawVague_congr_ae {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [Bornology S]
    {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {l : Filter ι}
    {ξ ξ' : ∀ i, Ω i → Measure S} {ζ ζ' : Ω' → Measure S}
    (hξ : ∀ i, ξ i =ᵐ[P i] ξ' i) (hζ : ζ =ᵐ[P'] ζ') :
    TendstoInLawVague ξ l ζ P P' ↔ TendstoInLawVague ξ' l ζ' P P' := by
  refine tendstoInLaw_congr_ae (P := P) (P' := P')
    (X := fun i ω => (ξ i ω).boundedlyFiniteVersion)
    (Y := fun i ω => (ξ' i ω).boundedlyFiniteVersion)
    (Z := fun ω => (ζ ω).boundedlyFiniteVersion)
    (W := fun ω => (ζ' ω).boundedlyFiniteVersion) (fun i => ?_) ?_
  · exact (hξ i).mono fun ω h => by simp [h]
  · exact hζ.mono fun ω h => by simp [h]

/-- `TendstoInLawVague` depends on the limit only through its law. -/
theorem tendstoInLawVague_congr_identDistrib {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] [OpensMeasurableSpace (BoundedlyFiniteMeasure S)]
    {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {l : Filter ι}
    {Ω'' : Type*} {m'' : MeasurableSpace Ω''} {P'' : Measure Ω''} {ξ : ∀ i, Ω i → Measure S}
    {ζ : Ω' → Measure S} {θ : Ω'' → Measure S} (hζ : IsRandomMeasure ζ P') (hθ : IsRandomMeasure θ P'')
    (h : IdentDistrib ζ θ P' P'') :
    TendstoInLawVague ξ l ζ P P' ↔ TendstoInLawVague ξ l θ P P'' := by
  have hver : IdentDistrib (fun ω => (ζ ω).boundedlyFiniteVersion)
      (fun ω' => (θ ω').boundedlyFiniteVersion) P' P'' :=
    (identDistrib_boundedlyFiniteVersion_iff_of_isRandomMeasure hζ hθ).mpr h
  exact tendstoInLaw_of_identDistrib hver

end VagueCongruence

section ScalarTail

private lemma oneSubExpNeg_ofReal_two_ge_half :
    (1 / 2 : ℝ≥0∞) ≤ ENNReal.oneSubExpNeg (ENNReal.ofReal 2) := by
  rw [Kallenberg.Internal.PointProcesses.oneSubExpNeg_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : Real.exp (-2) ≤ 1 / 2 := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    rw [Real.exp_neg]
    have h : (Real.exp 2)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    have h13 : (3 : ℝ)⁻¹ ≤ 1 / 2 := by norm_num
    linarith
  have hpos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have h : (1 / 2 : ℝ) ≤ 1 - Real.exp (-2) := by linarith
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by simp
  rw [hhalf]
  exact ENNReal.ofReal_le_ofReal h

/-- For a measurable nonnegative function, the mass of `{X > r}` times `1 - e^{-tr}` is bounded
by `E(1 - e^{-tX})`. -/
private theorem measure_mul_oneSubExpNeg_le_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : Measurable X) {t : ℝ} {r : ℝ≥0∞} :
    P {ω | r < X ω} * ENNReal.oneSubExpNeg (ENNReal.ofReal t * r) ≤
      ∫⁻ ω, ENNReal.oneSubExpNeg (ENNReal.ofReal t * X ω) ∂P := by
  let A := {ω | r < X ω}
  have hA : MeasurableSet A := hX measurableSet_Ioi
  calc P A * ENNReal.oneSubExpNeg (ENNReal.ofReal t * r)
      = ∫⁻ ω in A, ENNReal.oneSubExpNeg (ENNReal.ofReal t * r) ∂P := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ = ∫⁻ ω, A.indicator (fun _ => ENNReal.oneSubExpNeg (ENNReal.ofReal t * r)) ω ∂P :=
          (lintegral_indicator hA _).symm
      _ ≤ ∫⁻ ω, A.indicator
            (fun ω => ENNReal.oneSubExpNeg (ENNReal.ofReal t * X ω)) ω ∂P := by
          apply lintegral_mono
          intro ω
          by_cases hω : ω ∈ A
          · simp only [Set.indicator_of_mem hω]
            exact Kallenberg.Internal.PointProcesses.oneSubExpNeg_mono
              (mul_le_mul_right (le_of_lt hω) (ENNReal.ofReal t))
          · simp only [Set.indicator_of_notMem hω]
            exact le_rfl
      _ = ∫⁻ ω in A, ENNReal.oneSubExpNeg (ENNReal.ofReal t * X ω) ∂P :=
          lintegral_indicator hA _
      _ ≤ ∫⁻ ω, ENNReal.oneSubExpNeg (ENNReal.ofReal t * X ω) ∂P := by
          simpa using lintegral_mono_set (μ := P)
            (f := fun ω => ENNReal.oneSubExpNeg (ENNReal.ofReal t * X ω))
            (s := A) (t := Set.univ) (Set.subset_univ A)

/-- The tail of a finite nonnegative random variable tends to `0`. -/
private theorem tendsto_measure_gt_of_ae_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X) (hfin : ∀ᵐ ω ∂P, X ω ≠ ∞) :
    Tendsto (fun n : ℕ => P {ω | (n : ℝ≥0∞) < X ω}) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, NullMeasurableSet {ω | (n : ℝ≥0∞) < X ω} P :=
    fun n => (hX measurableSet_Ioi).nullMeasurableSet
  have hanti : Antitone (fun n : ℕ => {ω | (n : ℝ≥0∞) < X ω}) := by
    intro m n hmn ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact lt_of_le_of_lt (by exact_mod_cast hmn) hω
  have hinter : (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < X ω}) = {ω | X ω = ∞} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
      exact not_lt_of_ge (le_of_lt (h n)) hn
    · intro h n
      simp [h]
  have hfin_zero : P {ω | X ω = ∞} = 0 := by
    simpa using ae_iff.mp hfin
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (s := fun n : ℕ => {ω | (n : ℝ≥0∞) < X ω}) hmeas hanti ⟨0, measure_ne_top P _⟩
  rw [hinter, hfin_zero] at hlim
  exact hlim

/-- Scalar compactness lemma: if for every `ε > 0` there is `t > 0` with
`limsup_n E(1 - e^{-t X_n}) < ε`, then `P(X_n > R)` is uniformly small for large `R`. -/
theorem exists_forall_measure_gt_le_of_limsup_oneSubExpNeg {Ω : ℕ → Type*}
    {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → ℝ≥0∞} (hX : ∀ n, Measurable (X n))
    (hfin : ∀ n, ∀ᵐ ω ∂P n, X n ω ≠ ∞)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧
      limsup (fun n ↦ ∫⁻ ω, ENNReal.oneSubExpNeg (ENNReal.ofReal t * X n ω) ∂P n) atTop
        < ENNReal.ofReal ε) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ≥0∞, R ≠ ∞ ∧ ∀ n, P n {ω | R < X n ω} ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨t, ht, hlim⟩ := h (ε / 4) (by positivity)
  have hev : ∀ᶠ n in atTop,
      ∫⁻ ω, ENNReal.oneSubExpNeg (ENNReal.ofReal t * X n ω) ∂P n < ENNReal.ofReal (ε / 4) :=
    eventually_lt_of_limsup_lt hlim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  have htail : ∀ n, ∃ R : ℝ≥0∞, R ≠ ∞ ∧ P n {ω | R < X n ω} ≤ ENNReal.ofReal ε := by
    intro n
    have h0 := tendsto_measure_gt_of_ae_ne_top (P := P n) (X := X n) (hX n) (hfin n)
    have hlt : ∀ᶠ r : ℕ in atTop,
        P n {ω | (r : ℝ≥0∞) < X n ω} < ENNReal.ofReal ε :=
      (tendsto_order.1 h0).2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
    exact ⟨(N : ℝ≥0∞), ENNReal.natCast_ne_top N, le_of_lt (hN N le_rfl)⟩
  choose Rn hRn_top hRn_le using htail
  let Rfin : ℝ≥0∞ := (Finset.range N₀).sup Rn
  have hRfin_top : Rfin ≠ ∞ := by
    have hlt : Rfin < ∞ :=
      (Finset.sup_lt_iff (show (⊥ : ℝ≥0∞) < ⊤ by simp)).2
        (fun n _ => lt_top_iff_ne_top.2 (hRn_top n))
    exact ne_of_lt hlt
  let Rbase : ℝ≥0∞ := ENNReal.ofReal (2 / t)
  have hRbase_top : Rbase ≠ ∞ := ENNReal.ofReal_ne_top
  have hmax_top : max Rbase Rfin ≠ ∞ := by
    have hlt : max Rbase Rfin < ∞ :=
      max_lt (lt_top_iff_ne_top.2 hRbase_top) (lt_top_iff_ne_top.2 hRfin_top)
    exact ne_of_lt hlt
  refine ⟨max Rbase Rfin, hmax_top, ?_⟩
  intro n
  by_cases hn : n < N₀
  · have hle : Rn n ≤ max Rbase Rfin :=
      le_trans (Finset.le_sup (s := Finset.range N₀) (f := Rn) (Finset.mem_range.2 hn))
        (le_max_right _ _)
    have hsub : {ω | max Rbase Rfin < X n ω} ⊆ {ω | Rn n < X n ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact lt_of_le_of_lt hle hω
    exact (measure_mono hsub).trans (hRn_le n)
  · have hn' : N₀ ≤ n := Nat.le_of_not_lt hn
    have hA_sub : {ω | max Rbase Rfin < X n ω} ⊆ {ω | Rbase < X n ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact lt_of_le_of_lt (le_max_left _ _) hω
    have htR : ENNReal.ofReal t * Rbase = ENNReal.ofReal 2 := by
      dsimp [Rbase]
      rw [← ENNReal.ofReal_mul (le_of_lt ht)]
      congr 1
      field_simp [ht.ne']
    have hc : (1 / 2 : ℝ≥0∞) ≤ ENNReal.oneSubExpNeg (ENNReal.ofReal t * Rbase) := by
      rw [htR]
      exact oneSubExpNeg_ofReal_two_ge_half
    have h1 : P n {ω | max Rbase Rfin < X n ω} * (1 / 2 : ℝ≥0∞) ≤
        P n {ω | max Rbase Rfin < X n ω} *
          ENNReal.oneSubExpNeg (ENNReal.ofReal t * Rbase) :=
      mul_le_mul_right hc _
    have h2 : P n {ω | max Rbase Rfin < X n ω} *
          ENNReal.oneSubExpNeg (ENNReal.ofReal t * Rbase) ≤
        P n {ω | Rbase < X n ω} * ENNReal.oneSubExpNeg (ENNReal.ofReal t * Rbase) :=
      mul_le_mul' (measure_mono hA_sub) le_rfl
    have h3 := measure_mul_oneSubExpNeg_le_lintegral (P := P n) (X := X n) (hX n) (t := t) (r := Rbase)
    have h4 : ∫⁻ ω, ENNReal.oneSubExpNeg (ENNReal.ofReal t * X n ω) ∂P n < ENNReal.ofReal (ε / 4) :=
      hN₀ n hn'
    have hstrict : P n {ω | max Rbase Rfin < X n ω} * (1 / 2 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) :=
      lt_of_le_of_lt (h1.trans (h2.trans h3)) h4
    have hle : P n {ω | max Rbase Rfin < X n ω} * (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal (ε / 4) :=
      le_of_lt hstrict
    have hhalf2 : (1 / 2 : ℝ≥0∞) * 2 = 1 :=
      ENNReal.div_mul_cancel (by norm_num) (by norm_num)
    have hleft : (P n {ω | max Rbase Rfin < X n ω} * (1 / 2 : ℝ≥0∞)) * 2 =
        P n {ω | max Rbase Rfin < X n ω} := by
      rw [mul_assoc, hhalf2, mul_one]
    have h2eq : ENNReal.ofReal (ε / 4) * 2 = ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    calc P n {ω | max Rbase Rfin < X n ω}
        = (P n {ω | max Rbase Rfin < X n ω} * (1 / 2 : ℝ≥0∞)) * 2 := hleft.symm
      _ ≤ ENNReal.ofReal (ε / 4) * 2 := mul_le_mul_left hle 2
      _ = ENNReal.ofReal (ε / 2) := h2eq
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

end ScalarTail

section LaplaceTightness

private lemma lintegral_nnreal_mul_eq_lintegral_smul {S : Type*} [MeasurableSpace S]
    {c : ℝ≥0} {g : S → ℝ≥0} (hg : Measurable g) (μ : Measure S) :
    ∫⁻ s, ((c * g s : ℝ≥0) : ℝ≥0∞) ∂μ =
      ∫⁻ s, (g s : ℝ≥0∞) ∂((c : ℝ≥0∞) • μ) := by
  have hpoint : (fun s => ((c * g s : ℝ≥0) : ℝ≥0∞)) =
      fun s => (c : ℝ≥0∞) * (g s : ℝ≥0∞) := by
    funext s
    exact ENNReal.coe_mul c (g s)
  rw [hpoint]
  calc ∫⁻ s, (c : ℝ≥0∞) * (g s : ℝ≥0∞) ∂μ
      = (c : ℝ≥0∞) * ∫⁻ s, (g s : ℝ≥0∞) ∂μ :=
          lintegral_const_mul (c : ℝ≥0∞) (f := fun s => (g s : ℝ≥0∞))
            (measurable_coe_nnreal_ennreal.comp hg)
    _ = ∫⁻ s, (g s : ℝ≥0∞) ∂((c : ℝ≥0∞) • μ) := by
          rw [lintegral_smul_measure, smul_eq_mul]

private lemma exists_open_isBounded_superset_of_metric {S : Type*} [MetricSpace S]
    {B : Set S} (hB : Bornology.IsBounded B) :
    ∃ G : Set S, IsOpen G ∧ Bornology.IsBounded G ∧ B ⊆ G := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨∅, isOpen_empty, Bornology.isBounded_empty, fun x _ => (hS.false x).elim⟩
  · let x₀ : S := hS.some
    obtain ⟨r, hr⟩ := hB.subset_ball x₀
    exact ⟨Metric.ball x₀ r, Metric.isOpen_ball, Metric.isBounded_ball, hr⟩

/-- Laplace-transform criterion for vague convergence of random measures under vague tightness:
if `E e^{-ξ_n f} → E e^{-ζ f}` for every test function `f ≤ c`, with `c > 0`, and the sequence
is vaguely tight, then `ξ_n → ζ` in law for the vague topology. -/
theorem tendstoInLawVague_of_laplace_of_tight {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace.MetrizableSpace (BoundedlyFiniteMeasure S)] [SecondCountableTopology (BoundedlyFiniteMeasure S)]
    [BorelSpace (BoundedlyFiniteMeasure S)]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}
    (hξ : ∀ n, IsRandomMeasure (ξ n) (P n)) (hζ : IsRandomMeasure ζ P')
    (c : ℝ≥0) (hc : 0 < c) (htight : IsVaguelyTight ξ P)
    (h : ∀ f : S → ℝ≥0, IsVagueTestFunction f → (∀ s, f s ≤ c) →
      Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω) ∂P n) atTop
        (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P'))) :
    TendstoInLawVague ξ atTop ζ P P' := by
  let M := BoundedlyFiniteMeasure S
  let μ : ℕ → ProbabilityMeasure M := fun n =>
    ⟨(P n).map (fun ω => (ξ n ω).boundedlyFiniteVersion), inferInstance⟩
  have hX_meas : ∀ n, AEMeasurable (fun ω => (ξ n ω).boundedlyFiniteVersion) (P n) :=
    fun n => (measurable_boundedlyFiniteVersion.comp (hξ n).measurable).aemeasurable
  have hZ_meas : AEMeasurable (fun ω => (ζ ω).boundedlyFiniteVersion) P' :=
    (measurable_boundedlyFiniteVersion.comp hζ.measurable).aemeasurable
  change TendstoInLaw (fun n ω => (ξ n ω).boundedlyFiniteVersion) atTop
    (fun ω => (ζ ω).boundedlyFiniteVersion) P P'
  refine tendstoInLaw_of_tight_of_subseq_unique (E := M) hX_meas hZ_meas htight ?_
  intro Q φ hφ hconv
  have h_laplace_Q : ∀ f : S → ℝ≥0, IsVagueTestFunction f → (∀ s, f s ≤ c) →
      ∫ x : M, ENNReal.expNeg (∫⁻ s, f s ∂(x : Measure S)) ∂(Q : Measure M) =
        ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P' := by
    intro f hf hfc
    let Ff : M →ᵇ ℝ := laplaceFunctional hf
    have hFf_apply : ∀ x : M, Ff x = ENNReal.expNeg (∫⁻ s, f s ∂(x : Measure S)) := fun _ => rfl
    have h_tendsto_F : Tendsto
        (fun k => ∫ x, Ff x ∂((μ (φ k) : ProbabilityMeasure M) : Measure M)) atTop
        (𝓝 (∫ x, Ff x ∂(Q : Measure M))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto (Ω := M) ℝ).mp hconv Ff
    have h_int_eq : ∀ k, ∫ x, Ff x ∂((μ (φ k) : ProbabilityMeasure M) : Measure M) =
        ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ (φ k) ω) ∂P (φ k) := by
      intro k
      change ∫ x, Ff x ∂((P (φ k)).map (fun ω => (ξ (φ k) ω).boundedlyFiniteVersion)) = _
      rw [integral_map (hX_meas (φ k)) (Ff.continuous.measurable.aestronglyMeasurable)]
      refine integral_congr_ae ?_
      filter_upwards [ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure (hξ (φ k))] with ω hω
      change Ff ((ξ (φ k) ω).boundedlyFiniteVersion) = _
      rw [hFf_apply, hω]
    have h_lim : Tendsto
        (fun k => ∫ x, Ff x ∂((μ (φ k) : ProbabilityMeasure M) : Measure M)) atTop
        (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P')) := by
      simpa only [Function.comp_def, h_int_eq] using (h f hf hfc).comp hφ
    have hQ_eq := tendsto_nhds_unique h_tendsto_F h_lim
    simpa only [hFf_apply] using hQ_eq
  have h_smul_lap : ∀ g : S → ℝ≥0, Continuous g → Bornology.IsBounded (Function.support g) →
      (∀ s, g s ≤ 1) →
      ∫ x : M, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((c : ℝ≥0∞) • (x : Measure S))) ∂(Q : Measure M) =
        ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((c : ℝ≥0∞) • ζ ω)) ∂P' := by
    intro g hg hgsupp hg1
    let f : S → ℝ≥0 := fun s => c * g s
    have hf_cont : Continuous f := continuous_const.mul hg
    have hf_bound : ∃ C : ℝ≥0, ∀ s, f s ≤ C :=
      ⟨c, fun s => by
        dsimp [f]
        calc c * g s ≤ c * 1 := mul_le_mul_right (hg1 s) c
          _ = c := mul_one c⟩
    have hf_supp : Bornology.IsBounded (Function.support f) := by
      refine hgsupp.subset ?_
      intro s hs
      simp only [Function.mem_support] at hs ⊢
      intro hgs
      exact hs (by simp [f, hgs])
    have hf_le : ∀ s, f s ≤ c := fun s => by
      dsimp [f]
      simpa only [mul_one] using mul_le_mul_right (hg1 s) c
    have hf : IsVagueTestFunction f := ⟨hf_cont, hf_bound, hf_supp⟩
    have hQeq := h_laplace_Q f hf hf_le
    have hg_meas : Measurable g := hg.measurable
    have hζ_eq : ∀ ω, ∫⁻ s, ((c * g s : ℝ≥0) : ℝ≥0∞) ∂ζ ω =
        ∫⁻ s, (g s : ℝ≥0∞) ∂((c : ℝ≥0∞) • ζ ω) :=
      fun ω => lintegral_nnreal_mul_eq_lintegral_smul hg_meas (ζ ω)
    calc ∫ x : M, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((c : ℝ≥0∞) • (x : Measure S))) ∂(Q : Measure M)
        = ∫ x : M, ENNReal.expNeg (∫⁻ s, ((c * g s : ℝ≥0) : ℝ≥0∞) ∂(x : Measure S)) ∂(Q : Measure M) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            change ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((c : ℝ≥0∞) • (x : Measure S))) =
              ENNReal.expNeg (∫⁻ s, ((c * g s : ℝ≥0) : ℝ≥0∞) ∂(x : Measure S))
            exact congrArg ENNReal.expNeg (lintegral_nnreal_mul_eq_lintegral_smul hg_meas (x : Measure S)).symm
      _ = ∫ x : M, ENNReal.expNeg (∫⁻ s, f s ∂(x : Measure S)) ∂(Q : Measure M) := rfl
      _ = ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P' := hQeq
      _ = ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((c : ℝ≥0∞) • ζ ω)) ∂P' := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
            change ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) =
              ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂((c : ℝ≥0∞) • ζ ω))
            dsimp [f]
            exact congrArg ENNReal.expNeg (hζ_eq ω)
  let η : M → Measure S := fun x => (x : Measure S)
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  have hct : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hη_random : IsRandomMeasure (fun x : M => (c : ℝ≥0∞) • η x) (Q : Measure M) :=
    ⟨(Kallenberg.Internal.PointProcesses.measurable_smul_measure (c : ℝ≥0∞)).comp
        BoundedlyFiniteMeasure.measurableEmbedding_val.measurable,
      Filter.Eventually.of_forall fun x =>
        Kallenberg.Internal.PointProcesses.isBoundedlyFinite_smul (c : ℝ≥0∞) hct x.2⟩
  have hζ_smul_random : IsRandomMeasure (fun ω => (c : ℝ≥0∞) • ζ ω) P' :=
    ⟨(Kallenberg.Internal.PointProcesses.measurable_smul_measure (c : ℝ≥0∞)).comp hζ.measurable,
      hζ.ae_isBoundedlyFinite.mono fun _ h =>
        Kallenberg.Internal.PointProcesses.isBoundedlyFinite_smul (c : ℝ≥0∞) hct h⟩
  have hId_smul : IdentDistrib (fun x : M => (c : ℝ≥0∞) • η x)
      (fun ω => (c : ℝ≥0∞) • ζ ω) (Q : Measure M) P' := by
    refine Kallenberg.identDistrib_of_integral_expNeg_eq_continuous ?_ hη_random hζ_smul_random ?_
    · intro B hB
      exact exists_open_isBounded_superset_of_metric hB
    · intro g hgcont hgsupp hg1
      exact h_smul_lap g hgcont hgsupp hg1
  have hId : IdentDistrib η ζ (Q : Measure M) P' :=
    (Kallenberg.Internal.PointProcesses.identDistrib_smul_measure_iff (c := (c : ℝ≥0∞)) hc0 hct).1 hId_smul
  have hQm_eq : (Q : Measure M) = P'.map (fun ω => (ζ ω).boundedlyFiniteVersion) := by
    refine BoundedlyFiniteMeasure.measurableEmbedding_val.map_injective ?_
    have hleft : (Q : Measure M).map (fun x : M => (x : Measure S)) = P'.map ζ := hId.map_eq
    have hright : (P'.map (fun ω => (ζ ω).boundedlyFiniteVersion)).map
          (fun x : M => (x : Measure S)) = P'.map ζ := by
      calc (P'.map (fun ω => (ζ ω).boundedlyFiniteVersion)).map (fun x : M => (x : Measure S))
          = P'.map ((fun x : M => (x : Measure S)) ∘ fun ω => (ζ ω).boundedlyFiniteVersion) :=
              Measure.map_map BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
                (measurable_boundedlyFiniteVersion.comp hζ.measurable)
        _ = P'.map ζ := Measure.map_congr (ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure hζ)
    exact hleft.trans hright.symm
  exact Subtype.ext hQm_eq

end LaplaceTightness

end Kallenberg.Internal.VagueConvergence
