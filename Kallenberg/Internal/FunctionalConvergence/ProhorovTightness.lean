/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.DistributionTightnessChecks
public import Mathlib.Topology.MetricSpace.Polish

/-! # Auxiliary results: Prohorov's theorem, tightness of single variables, tightness under maps

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.ContinuousPathTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- In a Polish space, the infimum over compact sets of the probability that a single random element
lies outside is zero. -/
private lemma iInf_measure_compl_eq_zero_of_polish {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] (ξ : Ω₀ → S) (hξ : AEMeasurable ξ P₀) :
    ⨅ (K : Set S) (_ : IsCompact K), P₀ {ω | ξ ω ∉ K} = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hsing : IsTightMeasureSet {P₀.map ξ} := isTightMeasureSet_singleton (μ := P₀.map ξ)
  obtain ⟨K, hK, hKle⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hsing) (ε : ℝ≥0∞)
      (ENNReal.coe_pos.mpr hε)
  have hle : (P₀.map ξ) Kᶜ ≤ (ε : ℝ≥0∞) := hKle (P₀.map ξ) (by simp)
  have hmeas : MeasurableSet (Kᶜ : Set S) := hK.isClosed.measurableSet.compl
  have hmap : (P₀.map ξ) Kᶜ = P₀ {ω | ξ ω ∉ K} := by
    rw [Measure.map_apply_of_aemeasurable hξ hmeas]
    rfl
  calc ⨅ (K : Set S) (_ : IsCompact K), P₀ {ω | ξ ω ∉ K}
      ≤ P₀ {ω | ξ ω ∉ K} := iInf₂_le K hK
    _ = (P₀.map ξ) Kᶜ := hmap.symm
    _ ≤ (ε : ℝ≥0∞) := hle
    _ = 0 + (ε : ℝ≥0∞) := by simp

/-- [kallenberg2021], Theorem 23.2 (Prohorov), (i) ⇒ (ii): in a metric space, which need not be
separable, a tight family of random elements is relatively compact in distribution. -/
theorem isRelativelyCompactInDistribution_of_isTightMeasureSet {ι : Type*} {Ω : ι → Type*} {S : Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    {ξ : ∀ i, Ω i → S} (hξ : ∀ i, AEMeasurable (ξ i) (P i))
    (h : IsTightMeasureSet (Set.range fun i ↦ (P i).map (ξ i))) :
    IsRelativelyCompactInDistribution ξ P := by
  classical
  let _ : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  have hcover : ∀ n : ℕ, ∃ K : Set S, IsCompact K ∧
      ∀ i, (P i).map (ξ i) Kᶜ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro n
    obtain ⟨K, hK, hKle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h
      (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1)))
    exact ⟨K, hK, fun i => hKle _ ⟨i, rfl⟩⟩
  choose K hK hKbound using hcover
  let A : Set S := ⋃ n, K n
  have hAmeas : MeasurableSet A := MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet
  have hcompl0 : ∀ i, P i {ω | ξ i ω ∉ A} = 0 := by
    intro i
    have hmap : (P i).map (ξ i) Aᶜ = P i {ω | ξ i ω ∉ A} := by
      rw [Measure.map_apply_of_aemeasurable (hξ i) hAmeas.compl]
      rfl
    rw [← hmap]
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (ENNReal.coe_pos.mpr hε)).exists
    have hle : (P i).map (ξ i) Aᶜ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      refine le_trans (measure_mono ?_) (hKbound n i)
      intro x hx hxn
      exact hx (Set.mem_iUnion.mpr ⟨n, hxn⟩)
    calc (P i).map (ξ i) Aᶜ
        ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := hle
      _ ≤ (ε : ℝ≥0∞) := le_of_lt hn
      _ = 0 + (ε : ℝ≥0∞) := by simp
  by_cases hι : IsEmpty ι
  · intro u
    exact isEmptyElim (u 0)
  · let _ : Nonempty ι := not_isEmpty_iff.mp hι
    let i₀ : ι := Classical.arbitrary ι
    have hnonempty : {ω | ξ i₀ ω ∈ A}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hzero := hcompl0 i₀
      have hnotin : ∀ ω, ξ i₀ ω ∉ A := by
        intro ω
        simpa using Set.eq_empty_iff_forall_notMem.mp hne ω
      have huniv : {ω | ξ i₀ ω ∉ A} = Set.univ := by
        ext ω
        simp [hnotin ω]
      rw [huniv, measure_univ] at hzero
      exact one_ne_zero hzero
    let a₀ : A := ⟨ξ i₀ hnonempty.some, hnonempty.some_mem⟩
    let ξA : ∀ i, Ω i → A := fun i ω =>
      if h : ξ i ω ∈ A then ⟨ξ i ω, h⟩ else a₀
    have haeeq : ∀ i, (fun ω => (ξA i ω : S)) =ᵐ[P i] ξ i := by
      intro i
      filter_upwards [compl_mem_ae_iff.mpr (hcompl0 i)] with ω hω
      have hmem : ξ i ω ∈ A := by simpa using hω
      simp [ξA, hmem]
    have hξA : ∀ i, AEMeasurable (ξA i) (P i) := by
      intro i
      have hη : AEMeasurable (fun ω => (ξA i ω : S)) (P i) :=
        (hξ i).congr (haeeq i).symm
      have hsub := hη.subtype_mk (s := A) (hfs := fun ω => (ξA i ω).property)
      have hfun : Set.codRestrict (fun ω => (ξA i ω : S)) A (fun ω => (ξA i ω).property) = ξA i := by
        funext ω
        exact Subtype.eta _ _
      rwa [hfun] at hsub
    have htightA : IsTightMeasureSet (Set.range fun i => (P i).map (ξA i)) := by
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε hε
      have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
      have hKsub : K n ⊆ Set.range (Subtype.val : A → S) := by
        rw [Subtype.range_coe]
        exact fun x hx => Set.mem_iUnion.mpr ⟨n, hx⟩
      have hKcA : IsCompact (Subtype.val ⁻¹' K n : Set A) :=
        Topology.IsInducing.subtypeVal.isCompact_preimage' (hK n) hKsub
      refine ⟨Subtype.val ⁻¹' K n, hKcA, ?_⟩
      rintro μ ⟨i, rfl⟩
      have hpre_meas : MeasurableSet (Subtype.val ⁻¹' (K n) : Set A) :=
        (hK n).isClosed.measurableSet.preimage measurable_subtype_coe
      rw [Measure.map_apply_of_aemeasurable (hξA i) hpre_meas.compl]
      have hcomp_meas : AEMeasurable (fun ω => (ξA i ω : S)) (P i) :=
        measurable_subtype_coe.comp_aemeasurable (hξA i)
      calc P i ((ξA i) ⁻¹' (Subtype.val ⁻¹' K n)ᶜ)
          = P i ((fun ω => (ξA i ω : S)) ⁻¹' (K n)ᶜ) := rfl
        _ = (P i).map (fun ω => (ξA i ω : S)) (K n)ᶜ :=
              (Measure.map_apply_of_aemeasurable hcomp_meas (hK n).isClosed.measurableSet.compl).symm
        _ = (P i).map (ξ i) (K n)ᶜ := by rw [Measure.map_congr (haeeq i)]
        _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := hKbound n i
        _ ≤ (ε : ℝ≥0∞) := le_of_lt hn
    have hAsigma : IsSigmaCompact A := by
      change IsSigmaCompact (⋃ n, K n)
      exact isSigmaCompact_iUnion_of_isCompact K hK
    let _ : SigmaCompactSpace A := isSigmaCompact_iff_sigmaCompactSpace.mp hAsigma
    let _ : SecondCountableTopology A := EMetric.secondCountable_of_sigmaCompact A
    have htightProb : IsTightMeasureSet {((μ : ProbabilityMeasure A) : Measure A) |
        μ ∈ Set.range fun i => (⟨(P i).map (ξA i), inferInstance⟩ : ProbabilityMeasure A)} := by
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htightA ⊢
      intro ε hε
      obtain ⟨Kset, hKset, hKsetle⟩ := htightA ε hε
      refine ⟨Kset, hKset, ?_⟩
      rintro ν ⟨μ, ⟨i, rfl⟩, rfl⟩
      exact hKsetle _ ⟨i, rfl⟩
    have hcompact : IsCompact (X := ProbabilityMeasure A) (closure (Set.range fun i =>
        (⟨(P i).map (ξA i), inferInstance⟩ : ProbabilityMeasure A))) :=
      isCompact_closure_of_isTightMeasureSet htightProb
    have hrelA : IsRelativelyCompactInDistribution ξA P :=
      (isRelativelyCompactInDistribution_iff_isCompact_closure (ξ := ξA) (P := P) hξA).mpr hcompact
    intro u
    obtain ⟨φ, hφ, ν, hν, hconvA⟩ := hrelA u
    let νS : Measure S := ν.map Subtype.val
    have hprobS : IsProbabilityMeasure νS := inferInstance
    refine ⟨φ, hφ, νS, hprobS, ?_⟩
    have hcomp := hconvA.continuous_comp (g := (Subtype.val : A → S)) continuous_subtype_val
    refine ⟨fun n => hξ (u (φ n)), aemeasurable_id, ?_⟩
    have hsrc : (fun n =>
        (⟨(P (u (φ n))).map (fun ω => ξ (u (φ n)) ω), inferInstance⟩ : ProbabilityMeasure S))
        = (fun n =>
        (⟨(P (u (φ n))).map (fun ω => (ξA (u (φ n)) ω : S)), inferInstance⟩ : ProbabilityMeasure S)) := by
      funext n
      exact Subtype.ext ((Measure.map_congr (haeeq (u (φ n)))).symm)
    rw [hsrc]
    simpa [νS, Measure.map_id, Function.comp_def] using hcomp.tendsto

/-- [kallenberg2021], Theorem 23.2 (Prohorov): in a separable and complete metric space, a family of
random elements is tight iff it is relatively compact in distribution. -/
theorem isTightMeasureSet_iff_isRelativelyCompactInDistribution {ι : Type*} {Ω : ι → Type*} {S : Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ξ : ∀ i, Ω i → S} (hξ : ∀ i, AEMeasurable (ξ i) (P i)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (ξ i)) ↔ IsRelativelyCompactInDistribution ξ P := by
  constructor
  · exact isRelativelyCompactInDistribution_of_isTightMeasureSet hξ
  · intro hrel
    let _ : TopologicalSpace.UpgradedIsCompletelyMetrizableSpace S :=
      TopologicalSpace.upgradeIsCompletelyMetrizable S
    have hcompact : IsCompact (X := ProbabilityMeasure S) (closure (Set.range fun i =>
        (⟨(P i).map (ξ i), inferInstance⟩ : ProbabilityMeasure S))) :=
      (isRelativelyCompactInDistribution_iff_isCompact_closure (ξ := ξ) (P := P) hξ).mp hrel
    have htightProb := isTightMeasureSet_of_isCompact_closure (𝓧 := S) hcompact
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htightProb ⊢
    intro ε hε
    obtain ⟨K, hK, hKle⟩ := htightProb ε hε
    refine ⟨K, hK, ?_⟩
    rintro ν ⟨i, rfl⟩
    exact hKle _ ⟨⟨(P i).map (ξ i), inferInstance⟩, ⟨i, rfl⟩, rfl⟩

/-- [kallenberg2021], after Theorem 23.2: in a separable and complete metric space every single
random element is tight, and for a sequence the supremum in the definition of tightness may be
replaced by an upper limit. -/
theorem isTightMeasureSet_singleton_map_and_range_iff_limsup {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    (∀ {Ω₀ : Type*} {_m₀ : MeasurableSpace Ω₀} (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (ξ : Ω₀ → S), AEMeasurable ξ P₀ →
      ⨅ (K : Set S) (_ : IsCompact K), P₀ {ω | ξ ω ∉ K} = 0) ∧
      ∀ {Ω : ℕ → Type*} {_m : ∀ n, MeasurableSpace (Ω n)} (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
        (ξ : ∀ n, Ω n → S), (∀ n, AEMeasurable (ξ n) (P n)) →
          (IsTightMeasureSet (Set.range fun n ↦ (P n).map (ξ n)) ↔
            ⨅ (K : Set S) (_ : IsCompact K), limsup (fun n ↦ P n {ω | ξ n ω ∉ K}) atTop = 0) := by
  constructor
  · intro Ω₀ m₀ P₀ _ ξ hξ
    exact iInf_measure_compl_eq_zero_of_polish P₀ ξ hξ
  · intro Ω m P _ ξ hξ
    have hsingle : ∀ n, ⨅ (K : Set S) (_ : IsCompact K), P n {ω | ξ n ω ∉ K} = 0 :=
      fun n => iInf_measure_compl_eq_zero_of_polish (P n) (ξ n) (hξ n)
    rw [isTightMeasureSet_range_map_iff hξ]
    constructor
    · intro htight
      refine le_antisymm ?_ zero_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hlt : (⨅ (K : Set S) (_ : IsCompact K), ⨆ n, P n {ω | ξ n ω ∉ K}) < (ε : ℝ≥0∞) := by
        rw [htight]
        exact ENNReal.coe_pos.mpr hε
      rw [iInf_lt_iff] at hlt
      obtain ⟨K, hKlt⟩ := hlt
      rw [iInf_lt_iff] at hKlt
      obtain ⟨hK, hKle⟩ := hKlt
      calc ⨅ (K : Set S) (_ : IsCompact K), limsup (fun n ↦ P n {ω | ξ n ω ∉ K}) atTop
          ≤ limsup (fun n ↦ P n {ω | ξ n ω ∉ K}) atTop := iInf₂_le K hK
        _ ≤ ⨆ n, P n {ω | ξ n ω ∉ K} := limsup_le_iSup
        _ ≤ (ε : ℝ≥0∞) := le_of_lt hKle
        _ = 0 + (ε : ℝ≥0∞) := by simp
    · intro hlim
      refine le_antisymm ?_ zero_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hlt : (⨅ (K : Set S) (_ : IsCompact K),
          limsup (fun n ↦ P n {ω | ξ n ω ∉ K}) atTop) < (ε : ℝ≥0∞) := by
        rw [hlim]
        exact ENNReal.coe_pos.mpr hε
      rw [iInf_lt_iff] at hlt
      obtain ⟨K, hKlt⟩ := hlt
      rw [iInf_lt_iff] at hKlt
      obtain ⟨hK, hKle⟩ := hKlt
      have hbdd : IsBoundedUnder (· ≤ ·) (atTop : Filter ℕ) (fun n : ℕ => P n {ω | ξ n ω ∉ K}) := by
        refine isBoundedUnder_of ⟨1, fun n => ?_⟩
        calc P n {ω | ξ n ω ∉ K} ≤ P n Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have hev : ∀ᶠ n in atTop, P n {ω | ξ n ω ∉ K} < (ε : ℝ≥0∞) :=
        eventually_lt_of_limsup_lt hKle hbdd
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      have hsmall : ∀ n : Fin N, ∃ K : Set S, IsCompact K ∧ P n {ω | ξ n ω ∉ K} < (ε : ℝ≥0∞) := by
        intro n
        have hlt' : (⨅ (K : Set S) (_ : IsCompact K), P n {ω | ξ n ω ∉ K}) < (ε : ℝ≥0∞) := by
          rw [hsingle n]
          exact ENNReal.coe_pos.mpr hε
        rw [iInf_lt_iff] at hlt'
        obtain ⟨K, hlt''⟩ := hlt'
        rw [iInf_lt_iff] at hlt''
        obtain ⟨hK, hlt3⟩ := hlt''
        exact ⟨K, hK, hlt3⟩
      choose Ks hKs hKs_bound using hsmall
      let Kbig : Set S := K ∪ ⋃ n : Fin N, Ks n
      have hKbig_compact : IsCompact Kbig :=
        hK.union (isCompact_iUnion fun n => hKs n)
      have hbound : ∀ n, P n {ω | ξ n ω ∉ Kbig} ≤ (ε : ℝ≥0∞) := by
        intro n
        by_cases hn : n < N
        · let j : Fin N := ⟨n, hn⟩
          have hsub : {ω | ξ n ω ∉ Kbig} ⊆ {ω | ξ n ω ∉ Ks j} := by
            intro ω hω hmem
            exact hω (Or.inr (Set.mem_iUnion.mpr ⟨j, hmem⟩))
          exact (measure_mono hsub).trans (le_of_lt (hKs_bound j))
        · have hn' : N ≤ n := Nat.le_of_not_gt hn
          have hsub : {ω | ξ n ω ∉ Kbig} ⊆ {ω | ξ n ω ∉ K} := by
            intro ω hω hmem
            exact hω (Or.inl hmem)
          exact (measure_mono hsub).trans (le_of_lt (hN n hn'))
      calc ⨅ (K : Set S) (_ : IsCompact K), ⨆ n, P n {ω | ξ n ω ∉ K}
          ≤ ⨆ n, P n {ω | ξ n ω ∉ Kbig} := iInf₂_le Kbig hKbig_compact
        _ ≤ (ε : ℝ≥0∞) := iSup_le hbound
        _ = 0 + (ε : ℝ≥0∞) := by simp

/-- [kallenberg2021], Lemma 23.3: tightness is preserved by continuous maps. -/
theorem isTightMeasureSet_range_map_comp {ι : Type*} {Ω : ι → Type*} {S : Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} {S' : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [TopologicalSpace S'] [T2Space S'] [MeasurableSpace S'] [BorelSpace S'] {ξ : ∀ i, Ω i → S}
    (hξ : ∀ i, AEMeasurable (ξ i) (P i)) {f : S → S'} (hf : Continuous f)
    (h : IsTightMeasureSet (Set.range fun i ↦ (P i).map (ξ i))) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ f (ξ i ω)) := by
  have hmap_range : Measure.map f '' (Set.range fun i => (P i).map (ξ i))
      = Set.range fun i => (P i).map fun ω => f (ξ i ω) := by
    ext ν
    constructor
    · rintro ⟨μ, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      exact (AEMeasurable.map_map_of_aemeasurable hf.measurable.aemeasurable (hξ i)).symm
    · rintro ⟨i, rfl⟩
      refine ⟨(P i).map (ξ i), ⟨i, rfl⟩, ?_⟩
      exact AEMeasurable.map_map_of_aemeasurable hf.measurable.aemeasurable (hξ i)
  have h' : IsTightMeasureSet (Measure.map f '' (Set.range fun i => (P i).map (ξ i))) :=
    h.map hf
  rwa [hmap_range] at h'

/-- [kallenberg2021], Lemma 23.3, last assertion: a family of random elements of a subset `A` of `S`
that is tight in `A` is tight in `S`. The set `A` need not be measurable. -/
theorem isTightMeasureSet_range_map_subtype_val {ι : Type*} {Ω : ι → Type*} {S : Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S] {A : Set S}
    {ξ : ∀ i, Ω i → A} (hξ : ∀ i, AEMeasurable (ξ i) (P i))
    (h : IsTightMeasureSet (Set.range fun i ↦ (P i).map (ξ i))) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ (ξ i ω : S)) := by
  exact isTightMeasureSet_range_map_comp (S' := S) hξ continuous_subtype_val h

end Kallenberg.Internal.FunctionalConvergence
