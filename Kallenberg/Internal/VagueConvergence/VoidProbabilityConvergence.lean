/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.SimplePointProcess
public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.LaplaceSemiringCriterion
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Auxiliary results: convergence of point processes to a simple one, by void probabilities

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.PointProcessConvergence`.

The convergence of the void probabilities on a ring gives the joint convergence of the occupancy
indicators of finitely many sets of the ring
(`tendsto_integral_min_one_of_tendsto_measure_eq_zero`). A finite family of sets of a dissecting
semiring has a finite refinement such that, with high probability, no part contains two points of a
given simple point process (`exists_finset_refinement_measureReal_one_lt_le`). No coupling is used.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

/-! ### Joint convergence of the occupancy indicators -/

section Occupancy

variable {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- For a random finite set `O`, the probability of `O = T` is that of `O ⊆ T`, minus those of
`O = T'` for the strict subsets `T'` of `T`. -/
private lemma measureReal_finset_eq {Ω₀ ι : Type*} {m₀ : MeasurableSpace Ω₀} {Q : Measure Ω₀} [IsProbabilityMeasure Q] [DecidableEq ι]
    {O : Ω₀ → Finset ι} (hO : ∀ T, MeasurableSet {ω | O ω = T}) (T : Finset ι) :
    Q.real {ω | O ω = T} = Q.real {ω | O ω ⊆ T} - ∑ T' ∈ T.ssubsets, Q.real {ω | O ω = T'} := by
  have h1 : {ω | O ω ⊆ T} = ⋃ T' ∈ T.powerset, {ω | O ω = T'} := by
    ext ω
    simp
  have h2 : Q.real {ω | O ω ⊆ T} = ∑ T' ∈ T.powerset, Q.real {ω | O ω = T'} := by
    rw [h1]
    refine measureReal_biUnion_finset (fun T₁ _ T₂ _ h12 ↦ Set.disjoint_left.2 fun ω h h' ↦ h12 ?_) fun T' _ ↦ hO T'
    exact Eq.trans (Eq.symm h) h'
  have h3 : T.powerset = insert T T.ssubsets := by
    rw [Finset.ssubsets, Finset.insert_erase (Finset.mem_powerset_self T)]
  rw [h2, h3, Finset.sum_insert (by simp [Finset.ssubsets])]
  ring

/-- If the avoidance probabilities of the random subsets `O_n` of a finite set converge, then their
laws converge. -/
private lemma tendsto_measureReal_finset_eq {ι : Type*} [Fintype ι] {O : ∀ n, Ω n → Finset ι} {O' : Ω' → Finset ι}
    (hO : ∀ n T, MeasurableSet {ω | O n ω = T}) (hO' : ∀ T, MeasurableSet {ω | O' ω = T})
    (h : ∀ K : Finset ι, Tendsto (fun n ↦ (P n).real {ω | Disjoint (O n ω) K}) atTop (𝓝 (P'.real {ω | Disjoint (O' ω) K})))
    (T : Finset ι) : Tendsto (fun n ↦ (P n).real {ω | O n ω = T}) atTop (𝓝 (P'.real {ω | O' ω = T})) := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    have h1 := h Tᶜ
    simp_rw [← Finset.subset_compl_iff_disjoint_right, compl_compl] at h1
    simp_rw [measureReal_finset_eq (hO _) T]
    rw [measureReal_finset_eq hO' T]
    exact h1.sub (tendsto_finsetSum _ fun T' hT' ↦ ih T' (Finset.mem_ssubsets.1 hT'))

/-- The expectation of a function of a random subset of a finite set. -/
private lemma integral_comp_finset {Ω₀ ι : Type*} {m₀ : MeasurableSpace Ω₀} {Q : Measure Ω₀} [IsProbabilityMeasure Q] [Fintype ι]
    {O : Ω₀ → Finset ι} (hO : ∀ T, MeasurableSet {ω | O ω = T}) (Ψ : Finset ι → ℝ) :
    Measurable (fun ω ↦ Ψ (O ω)) ∧ ∫ ω, Ψ (O ω) ∂Q = ∑ T, Q.real {ω | O ω = T} * Ψ T := by
  let _ : MeasurableSpace (Finset ι) := ⊤
  have : MeasurableSingletonClass (Finset ι) := ⟨fun _ ↦ trivial⟩
  have hm : Measurable O := measurable_to_countable' hO
  have hΨ : Measurable Ψ := measurable_from_top
  refine ⟨hΨ.comp hm, ?_⟩
  rw [← integral_map hm.aemeasurable hΨ.aestronglyMeasurable, integral_fintype (.of_finite)]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [map_measureReal_apply hm (measurableSet_singleton T), smul_eq_mul]
  rfl

variable {S : Type*} [MeasurableSpace S] {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}

open Classical in
/-- The indices `i` such that the measure `μ` charges `U i`. -/
private noncomputable def charged {ι : Type*} [Fintype ι] (U : ι → Set S) (μ : Measure S) : Finset ι :=
  Finset.univ.filter fun i ↦ μ (U i) ≠ 0

private lemma mem_charged {ι : Type*} [Fintype ι] {U : ι → Set S} {μ : Measure S} {i : ι} : i ∈ charged U μ ↔ μ (U i) ≠ 0 := by
  simp [charged]

private lemma disjoint_charged {ι : Type*} [Fintype ι] {U : ι → Set S} {μ : Measure S} {K : Finset ι} :
    Disjoint (charged U μ) K ↔ μ (⋃ i ∈ K, U i) = 0 := by
  rw [show (⋃ i ∈ K, U i) = ⋃ i ∈ (K : Set ι), U i by simp, measure_biUnion_null_iff K.countable_toSet, Finset.disjoint_right]
  simp [mem_charged]

private lemma measurableSet_charged_eq {Ω₀ ι : Type*} {m₀ : MeasurableSpace Ω₀} [Fintype ι] {η : Ω₀ → Measure S} (hη : Measurable η)
    {U : ι → Set S} (hU : ∀ i, MeasurableSet (U i)) (T : Finset ι) : MeasurableSet {ω | charged U (η ω) = T} := by
  have h1 : {ω | charged U (η ω) = T} = ⋂ i, {ω | η ω (U i) ≠ 0 ↔ i ∈ T} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, mem_charged]
  rw [h1]
  refine MeasurableSet.iInter fun i ↦ ?_
  have h0 : MeasurableSet {ω | η ω (U i) = 0} := ((Measure.measurable_coe (hU i)).comp hη) (measurableSet_singleton 0)
  by_cases hi : i ∈ T
  · have h2 : {ω | η ω (U i) ≠ 0 ↔ i ∈ T} = {ω | η ω (U i) = 0}ᶜ := by
      ext ω
      simp [hi]
    rw [h2]
    exact h0.compl
  · have h2 : {ω | η ω (U i) ≠ 0 ↔ i ∈ T} = {ω | η ω (U i) = 0} := by
      ext ω
      simp [hi]
    rw [h2]
    exact h0

private lemma measurableSet_charged {Ω₀ ι : Type*} {m₀ : MeasurableSpace Ω₀} [Fintype ι] {η : Ω₀ → Measure S} (hη : Measurable η)
    {U : ι → Set S} (hU : ∀ i, MeasurableSet (U i)) (p : Finset ι → Prop) : MeasurableSet {ω | p (charged U (η ω))} := by
  classical
  have h1 : {ω | p (charged U (η ω))} = ⋃ T ∈ Finset.univ.filter p, {ω | charged U (η ω) = T} := by
    ext ω
    simp
  rw [h1]
  exact Finset.measurableSet_biUnion _ fun T _ ↦ measurableSet_charged_eq hη hU T

/-- The joint convergence of the sets of the charged indices. -/
private lemma tendsto_integral_charged (hξ : ∀ n, Measurable (ξ n)) (hζ : Measurable ζ) {𝒰 : Set (Set S)} (h𝒰 : IsSetRing 𝒰)
    (h𝒰m : ∀ U ∈ 𝒰, MeasurableSet U)
    (h : ∀ U ∈ 𝒰, Tendsto (fun n ↦ P n {ω | ξ n ω U = 0}) atTop (𝓝 (P' {ω | ζ ω U = 0}))) {ι : Type*} [Fintype ι]
    {U : ι → Set S} (hU : ∀ i, U i ∈ 𝒰) (Ψ : Finset ι → ℝ) :
    Tendsto (fun n ↦ ∫ ω, Ψ (charged U (ξ n ω)) ∂P n) atTop (𝓝 (∫ ω, Ψ (charged U (ζ ω)) ∂P')) := by
  have hO := fun n ↦ measurableSet_charged_eq (hξ n) fun i ↦ h𝒰m _ (hU i)
  have hO' := measurableSet_charged_eq hζ fun i ↦ h𝒰m _ (hU i)
  simp_rw [(integral_comp_finset (hO _) Ψ).2]
  rw [(integral_comp_finset hO' Ψ).2]
  refine tendsto_finsetSum _ fun T _ ↦ (tendsto_measureReal_finset_eq hO hO' (fun K ↦ ?_) T).mul_const _
  simp_rw [disjoint_charged]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (h _ (h𝒰.biUnion_mem K fun i _ ↦ hU i))

/-- The convergence of the probabilities of the events that depend only on the set of the charged
indices. -/
private lemma tendsto_measureReal_charged (hξ : ∀ n, Measurable (ξ n)) (hζ : Measurable ζ) {𝒰 : Set (Set S)} (h𝒰 : IsSetRing 𝒰)
    (h𝒰m : ∀ U ∈ 𝒰, MeasurableSet U)
    (h : ∀ U ∈ 𝒰, Tendsto (fun n ↦ P n {ω | ξ n ω U = 0}) atTop (𝓝 (P' {ω | ζ ω U = 0}))) {ι : Type*} [Fintype ι]
    {U : ι → Set S} (hU : ∀ i, U i ∈ 𝒰) (p : Finset ι → Prop) :
    Tendsto (fun n ↦ (P n).real {ω | p (charged U (ξ n ω))}) atTop (𝓝 (P'.real {ω | p (charged U (ζ ω))})) := by
  classical
  have h1 := tendsto_integral_charged hξ hζ h𝒰 h𝒰m h hU ({T | p T}.indicator 1)
  have h3 : ∫ ω, ({T | p T}.indicator 1 (charged U (ζ ω)) : ℝ) ∂P' = P'.real {ω | p (charged U (ζ ω))} :=
    integral_indicator_one (measurableSet_charged hζ (fun i ↦ h𝒰m _ (hU i)) p)
  rw [h3] at h1
  refine h1.congr fun n ↦ ?_
  exact integral_indicator_one (measurableSet_charged (hξ n) (fun i ↦ h𝒰m _ (hU i)) p)

/-- For point processes `ξ_n` and `ζ`, the convergence `P {ξ_n U = 0} → P {ζ U = 0}` for the sets
`U` of a ring `𝒰` of bounded measurable sets implies the joint convergence of the occupancy
indicators `ξ_n U_i ∧ 1`, for finitely many `U_i` in `𝒰`: the expectation of every function of them
converges. The sets `U_i` need not be disjoint, and `ζ` need not be simple. -/
theorem tendsto_integral_min_one_of_tendsto_measure_eq_zero [Bornology S] (hξ : ∀ n, IsPointProcess (ξ n) (P n))
    (hζ : IsPointProcess ζ P') {𝒰 : Set (Set S)} (h𝒰 : IsSetRing 𝒰) (h𝒰b : ∀ U ∈ 𝒰, MeasurableSet U ∧ Bornology.IsBounded U)
    (h : ∀ U ∈ 𝒰, Tendsto (fun n ↦ P n {ω | ξ n ω U = 0}) atTop (𝓝 (P' {ω | ζ ω U = 0}))) {ι : Type*} [Finite ι]
    {U : ι → Set S} (hU : ∀ i, U i ∈ 𝒰) (Ψ : (ι → ℝ≥0∞) → ℝ) :
    Tendsto (fun n ↦ ∫ ω, Ψ (fun i ↦ min (ξ n ω (U i)) 1) ∂P n) atTop (𝓝 (∫ ω, Ψ (fun i ↦ min (ζ ω (U i)) 1) ∂P')) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ μ : Measure S, μ.IsPointMeasure →
      Ψ (fun i ↦ min (μ (U i)) 1) = Ψ (fun i ↦ if i ∈ charged U μ then 1 else 0) := by
    intro μ hμ
    congr 1
    funext i
    obtain ⟨k, hk⟩ := hμ (U i) (h𝒰b _ (hU i)).1 (h𝒰b _ (hU i)).2
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [mem_charged, hk]
    · have h1 : (1 : ℝ≥0∞) ≤ k := by exact_mod_cast hk0
      simp [mem_charged, hk, h1, hk0.ne']
  have h1 := tendsto_integral_charged (fun n ↦ (hξ n).measurable) hζ.measurable h𝒰 (fun U hU ↦ (h𝒰b U hU).1) h hU
    fun T ↦ Ψ fun i ↦ if i ∈ T then 1 else 0
  rw [integral_congr_ae (hζ.ae_isPointMeasure.mono fun ω hω ↦ key _ hω)]
  exact h1.congr fun n ↦ (integral_congr_ae ((hξ n).ae_isPointMeasure.mono fun ω hω ↦ key _ hω)).symm

end Occupancy

/-! ### Finite refinements in a semiring -/

section Refinement

/-- A finite family `F` of sets of a semiring `C` has a finite refinement: finitely many disjoint
sets of `C`, with the same union, each of which is contained in or disjoint from each set of `F`. -/
theorem exists_finset_refinement {S : Type*} {C : Set (Set S)} (hC : IsSetSemiring C) {F : Finset (Set S)}
    (hF : (↑F : Set (Set S)) ⊆ C) :
    ∃ G : Finset (Set S), (↑G : Set (Set S)) ⊆ C ∧ (↑G : Set (Set S)).PairwiseDisjoint id ∧
      (∀ J ∈ G, ∀ B ∈ F, J ⊆ B ∨ Disjoint J B) ∧ ⋃₀ (↑G : Set (Set S)) = ⋃₀ (↑F : Set (Set S)) := by
  classical
  have hR := hC.isSetRing_supClosure
  let A : Finset (Set S) → Set S := fun T ↦ {x | F.filter (fun B ↦ x ∈ B) = T}
  have hA : ∀ T : Finset (Set S), T ⊆ F → T.Nonempty → A T ∈ supClosure C := by
    intro T hTF hT
    have h1 : A T = (⋂ B ∈ T, B) \ ⋃ B ∈ F \ T, B := by
      ext x
      simp only [A, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion,
        Finset.mem_sdiff, not_exists]
      constructor
      · exact fun h ↦ ⟨fun B hB ↦ ((h B).2 hB).2, fun B hB hx ↦ hB.2 ((h B).1 ⟨hB.1, hx⟩)⟩
      · rintro ⟨h2, h3⟩ B
        exact ⟨fun h ↦ by_contra fun hB ↦ h3 B ⟨h.1, hB⟩ h.2, fun h ↦ ⟨hTF h, h2 B h⟩⟩
    rw [h1]
    exact hR.sdiff_mem (hR.biInter_mem T hT fun B hB ↦ subset_supClosure (hF (hTF hB)))
      (hR.biUnion_mem _ fun B hB ↦ subset_supClosure (hF (Finset.mem_sdiff.1 hB).1))
  have hQ : ∀ T : Finset (Set S), ∃ Q : Finset (Set S), T ⊆ F → T.Nonempty →
      (↑Q : Set (Set S)) ⊆ C ∧ (↑Q : Set (Set S)).PairwiseDisjoint id ∧ ⋃₀ (↑Q : Set (Set S)) = A T := by
    intro T
    by_cases h : T ⊆ F ∧ T.Nonempty
    · obtain ⟨Q, hQ⟩ := hC.mem_supClosure_iff.1 (hA T h.1 h.2)
      exact ⟨Q.parts, fun _ _ ↦ ⟨hQ, Q.supIndep.pairwiseDisjoint, (Finset.sup_id_set_eq_sUnion Q.parts).symm.trans Q.sup_parts⟩⟩
    · exact ⟨∅, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose Q hQ using hQ
  let G : Finset (Set S) := (F.powerset.filter fun T ↦ T.Nonempty).biUnion Q
  have hG : ∀ J, J ∈ G ↔ ∃ T, (T ⊆ F ∧ T.Nonempty) ∧ J ∈ Q T := by
    intro J
    simp [G]
  have hsub : ∀ T, T ⊆ F → T.Nonempty → ∀ J ∈ Q T, J ⊆ A T := fun T h1 h2 J hJ ↦
    (hQ T h1 h2).2.2 ▸ Set.subset_sUnion_of_mem (Finset.mem_coe.2 hJ)
  refine ⟨G, fun J hJ ↦ ?_, fun J hJ J' hJ' hne ↦ ?_, fun J hJ B hB ↦ ?_, Set.Subset.antisymm ?_ ?_⟩
  · obtain ⟨T, hT, hJT⟩ := (hG J).1 hJ
    exact (hQ T hT.1 hT.2).1 hJT
  · obtain ⟨T, hT, hJT⟩ := (hG J).1 hJ
    obtain ⟨T', hT', hJT'⟩ := (hG J').1 hJ'
    by_cases h : T = T'
    · subst h
      exact (hQ T hT.1 hT.2).2.1 hJT hJT' hne
    · refine Set.disjoint_left.2 fun x hx hx' ↦ h ?_
      have h1 : F.filter (fun B ↦ x ∈ B) = T := hsub T hT.1 hT.2 J hJT hx
      have h2 : F.filter (fun B ↦ x ∈ B) = T' := hsub T' hT'.1 hT'.2 J' hJT' hx'
      exact h1.symm.trans h2
  · obtain ⟨T, hT, hJT⟩ := (hG J).1 hJ
    by_cases h : B ∈ T
    · left
      intro x hx
      have h1 : F.filter (fun B ↦ x ∈ B) = T := hsub T hT.1 hT.2 J hJT hx
      rw [← h1] at h
      exact (Finset.mem_filter.1 h).2
    · right
      refine Set.disjoint_left.2 fun x hx hxB ↦ h ?_
      have h1 : F.filter (fun B ↦ x ∈ B) = T := hsub T hT.1 hT.2 J hJT hx
      rw [← h1]
      exact Finset.mem_filter.2 ⟨hB, hxB⟩
  · rintro x ⟨J, hJ, hx⟩
    obtain ⟨T, hT, hJT⟩ := (hG J).1 hJ
    obtain ⟨B, hB⟩ := hT.2
    have h1 : F.filter (fun B ↦ x ∈ B) = T := hsub T hT.1 hT.2 J hJT hx
    rw [← h1] at hB
    exact ⟨B, (Finset.mem_filter.1 hB).1, (Finset.mem_filter.1 hB).2⟩
  · rintro x ⟨B, hB, hx⟩
    have hT : F.filter (fun B ↦ x ∈ B) ⊆ F ∧ (F.filter (fun B ↦ x ∈ B)).Nonempty :=
      ⟨Finset.filter_subset _ _, B, Finset.mem_filter.2 ⟨hB, hx⟩⟩
    have hxA : x ∈ A (F.filter fun B ↦ x ∈ B) := rfl
    rw [← (hQ _ hT.1 hT.2).2.2] at hxA
    obtain ⟨J, hJ, hxJ⟩ := hxA
    exact ⟨J, (hG J).2 ⟨_, hT, hJ⟩, hxJ⟩

end Refinement

/-! ### Refinements that separate the points of a simple point process -/

section Separation

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- For a simple point measure that is finite on bounded sets, and a bounded measurable set `U`, the
measurable subsets of `U` of small diameter have mass at most `1`. -/
private lemma exists_forall_measure_inter_le_one {μ : Measure S} (hμ : μ.IsBoundedlyFinite) (hs : μ.IsSimplePointMeasure) {U : Set S}
    (hU : MeasurableSet U) (hUb : Bornology.IsBounded U) :
    ∃ δ > 0, ∀ D : Set S, MeasurableSet D → (∀ a ∈ D, ∀ b ∈ D, dist a b < δ) → μ (U ∩ D) ≤ 1 := by
  classical
  obtain ⟨k, hk⟩ := hs.1 U hU hUb
  obtain ⟨x, hx, hsum⟩ := Kallenberg.Internal.PointProcesses.exists_fin_sum_dirac_of_isSimplePointMeasure (ρ := μ.restrict U) (k := k)
    inferInstance (Kallenberg.Internal.PointProcesses.isSimplePointMeasure_restrict hU hs) (by rw [Measure.restrict_apply_univ, hk])
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → δ < dist (x i) (x j) := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (dist_pos.2 fun h ↦ hij (hx h)))] with δ hδ _ using hδ
  obtain ⟨δ, hδ, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ0, fun D hD hdiam ↦ ?_⟩
  rw [Set.inter_comm, ← Measure.restrict_apply hD, hsum, Measure.finsetSum_apply]
  by_cases h : ∃ i, x i ∈ D
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact prob_le_one
    · intro j _ hji
      rw [Measure.dirac_apply' _ hD, Set.indicator_of_notMem]
      exact fun hj ↦ lt_asymm (hδ j i hji) (hdiam _ hj _ hi)
  · rw [Finset.sum_eq_zero]
    · exact zero_le
    · intro i _
      rw [Measure.dirac_apply' _ hD, Set.indicator_of_notMem fun hi ↦ h ⟨i, hi⟩]

variable {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ζ : Ω' → Measure S}

/-- The partition lemma: let `ζ` be a random measure, almost surely a simple point measure, and `C`
a topologically dissecting semiring. For every finite family `F` of sets of `C` and every `ε > 0`
there is a finite refinement of `F` by disjoint sets of `C`, with the same union, such that the
probability that some part `J` has `ζ J > 1` is at most `ε`. For `F = {I}` this is a partition of
`I`. -/
theorem exists_finset_refinement_measureReal_one_lt_le (hζ : IsRandomMeasure ζ P') (hζs : ∀ᵐ ω ∂P', (ζ ω).IsSimplePointMeasure)
    {C : Set (Set S)} (hC : IsSetSemiring C) (hdis : IsTopologicallyDissecting C) {F : Finset (Set S)} (hF : (↑F : Set (Set S)) ⊆ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Finset (Set S), (↑G : Set (Set S)) ⊆ C ∧ (↑G : Set (Set S)).PairwiseDisjoint id ∧
      (∀ J ∈ G, ∀ B ∈ F, J ⊆ B ∨ Disjoint J B) ∧ ⋃₀ (↑G : Set (Set S)) = ⋃₀ (↑F : Set (Set S)) ∧
      P'.real {ω | ∃ J ∈ G, 1 < ζ ω J} ≤ ε := by
  classical
  have hCm := fun B hB ↦ (hdis.measurableSet_and_isBounded B hB).1
  let U : Set S := ⋃₀ (↑F : Set (Set S))
  have hU : MeasurableSet U := MeasurableSet.sUnion F.countable_toSet fun B hB ↦ hCm B (hF hB)
  have hUb : Bornology.IsBounded U :=
    (Bornology.isBounded_sUnion F.finite_toSet).2 fun B hB ↦ (hdis.measurableSet_and_isBounded B (hF hB)).2
  choose D hDC hDcov hDball using fun k : ℕ ↦
    exists_seq_cover_of_isTopologicallyDissecting hC hdis (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
  have hDd : ∀ k l, ∀ a ∈ D k l, ∀ b ∈ D k l, dist a b < 2 * (1 / ((k : ℝ) + 1)) := by
    intro k l a ha b hb
    obtain ⟨t, ht, hsub⟩ := hDball k l
    obtain ⟨x, hx, hax⟩ := Set.mem_iUnion₂.1 (hsub ha)
    obtain ⟨y, hy, hby⟩ := Set.mem_iUnion₂.1 (hsub hb)
    rw [← ht hx hy] at hby
    linarith [dist_triangle_right a b x, Metric.mem_ball.1 hax, Metric.mem_ball.1 hby]
  have hζm : ∀ B, MeasurableSet B → MeasurableSet {ω | 1 < ζ ω B} := fun B hB ↦
    measurableSet_lt measurable_const ((Measure.measurable_coe hB).comp hζ.measurable)
  -- a cover by small sets
  let A : ℕ → Set Ω' := fun k ↦ {ω | ∃ l, 1 < ζ ω (U ∩ D k l)}
  have hA : ∀ k, MeasurableSet (A k) := by
    intro k
    have h1 : A k = ⋃ l, {ω | 1 < ζ ω (U ∩ D k l)} := by
      ext ω
      simp [A]
    rw [h1]
    exact MeasurableSet.iUnion fun l ↦ hζm _ (hU.inter (hCm _ (hDC k l)))
  have hAlim : Tendsto (fun k ↦ P'.real (A k)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P') atTop MeasurableSet.empty hA (by
      filter_upwards [hζ.ae_isBoundedlyFinite, hζs] with ω hω hωs
      obtain ⟨δ, hδ, h⟩ := exists_forall_measure_inter_le_one hω hωs hU hUb
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (half_pos hδ)
      filter_upwards [eventually_ge_atTop k₀] with k hk
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨l, hl⟩
      refine hl.not_ge (h _ (hCm _ (hDC k l)) fun a ha b hb ↦ (hDd k l a ha b hb).trans ?_)
      have := Nat.one_div_le_one_div (α := ℝ) hk
      linarith)
    simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal (measure_ne_top P' ∅)).comp h1
  obtain ⟨k, hk⟩ := (hAlim.eventually (gt_mem_nhds (half_pos hε))).exists
  -- a finite part of the cover
  let V : ℕ → Set S := fun j ↦ U \ ⋃ l ≤ j, D k l
  have hV : ∀ j, MeasurableSet (V j) := fun j ↦
    hU.diff (MeasurableSet.iUnion fun l ↦ MeasurableSet.iUnion fun _ ↦ hCm _ (hDC k l))
  have hVanti : Antitone (V) := fun j j' hjj ↦
    Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left fun l hl ↦ le_trans (α := ℕ) hl hjj)
  have hVinter : ⋂ j, V j = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun s hs ↦ ?_
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 ((hDcov k).symm.subset (Set.mem_univ s))
    exact (Set.mem_iInter.1 hs l).2 (Set.mem_iUnion₂.2 ⟨l, le_rfl, hl⟩)
  have hVlim : Tendsto (fun j ↦ P'.real {ω | 1 < ζ ω (V j)}) atTop (𝓝 0) := by
    have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P') atTop MeasurableSet.empty
      (fun j ↦ hζm _ (hV j)) (by
        filter_upwards [hζ.ae_isBoundedlyFinite] with ω hω
        have h2 := tendsto_measure_iInter_atTop (μ := ζ ω) (s := V) (fun j ↦ (hV j).nullMeasurableSet) hVanti
          ⟨0, (hω.measure_lt_top_of_isBounded (hUb.subset Set.sdiff_subset)).ne⟩
        rw [hVinter, measure_empty] at h2
        filter_upwards [h2.eventually (gt_mem_nhds one_pos)] with j hj
        simpa using hj.le)
    simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal (measure_ne_top P' ∅)).comp h1
  obtain ⟨j, hj⟩ := (hVlim.eventually (gt_mem_nhds (half_pos hε))).exists
  -- the refinement
  have hF' : (↑(F ∪ (Finset.range (j + 1)).image (D k)) : Set (Set S)) ⊆ C := by
    intro B hB
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hB) with h | h
    · exact hF h
    · obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 h
      exact hDC k l
  obtain ⟨G, hGC, hGd, hGF, hGU⟩ := exists_finset_refinement hC hF'
  refine ⟨G.filter fun J ↦ ∃ B ∈ F, J ⊆ B, fun J hJ ↦ hGC (Finset.mem_filter.1 hJ).1,
    hGd.subset fun J hJ ↦ (Finset.mem_filter.1 hJ).1,
    fun J hJ B hB ↦ hGF J (Finset.mem_filter.1 hJ).1 B (Finset.mem_union_left _ hB), Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro x ⟨J, hJ, hx⟩
    obtain ⟨_, B, hB, hJB⟩ := Finset.mem_filter.1 hJ
    exact ⟨B, hB, hJB hx⟩
  · rintro x ⟨B, hB, hx⟩
    have hx' : x ∈ ⋃₀ (↑G : Set (Set S)) := hGU ▸ ⟨B, Finset.mem_union_left _ hB, hx⟩
    obtain ⟨J, hJ, hxJ⟩ := hx'
    refine ⟨J, Finset.mem_filter.2 ⟨hJ, B, hB, ?_⟩, hxJ⟩
    exact (hGF J hJ B (Finset.mem_union_left _ hB)).resolve_right fun h ↦ Set.disjoint_left.1 h hxJ hx
  · have hsub : {ω | ∃ J ∈ G.filter fun J ↦ ∃ B ∈ F, J ⊆ B, 1 < ζ ω J} ⊆ A k ∪ {ω | 1 < ζ ω (V j)} := by
      rintro ω ⟨J, hJ, hω⟩
      obtain ⟨hJG, B, hB, hJB⟩ := Finset.mem_filter.1 hJ
      have hJU : J ⊆ U := hJB.trans (Set.subset_sUnion_of_mem (Finset.mem_coe.2 hB))
      by_cases h : ∃ l ≤ j, J ⊆ D k l
      · obtain ⟨l, _, hl⟩ := h
        exact Or.inl ⟨l, hω.trans_le (measure_mono (Set.subset_inter hJU hl))⟩
      · refine Or.inr (hω.trans_le (measure_mono fun x hx ↦ ⟨hJU hx, fun hx' ↦ ?_⟩))
        obtain ⟨l, hl, hxl⟩ := Set.mem_iUnion₂.1 hx'
        have hmem : D k l ∈ F ∪ (Finset.range (j + 1)).image (D k) :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
        rcases hGF J hJG _ hmem with h1 | h1
        · exact h ⟨l, hl, h1⟩
        · exact Set.disjoint_left.1 h1 hx hxl
    calc _ ≤ P'.real (A k ∪ {ω | 1 < ζ ω (V j)}) := measureReal_mono hsub
      _ ≤ P'.real (A k) + P'.real {ω | 1 < ζ ω (V j)} := measureReal_union_le _ _
      _ ≤ ε := by linarith

end Separation

/-! ### Counts and occupancy for point measures -/

section PointMeasures

variable {S : Type*} [MeasurableSpace S] [Bornology S] {μ : Measure S}

/-- If a point measure charges two disjoint subsets of `J`, then `μ J > 1`. -/
private lemma one_lt_measure_of_charged (hμ : μ.IsPointMeasure) {L : Finset (Set S)}
    (hL : ∀ I ∈ L, MeasurableSet I ∧ Bornology.IsBounded I) (hLd : (↑L : Set (Set S)).PairwiseDisjoint id) {J : Set S}
    (h : ∃ i ∈ charged (Subtype.val : ↥L → Set S) μ, ∃ j ∈ charged (Subtype.val : ↥L → Set S) μ,
      i ≠ j ∧ (i : Set S) ⊆ J ∧ (j : Set S) ⊆ J) : 1 < μ J := by
  obtain ⟨i, hi, j, hj, hij, hiJ, hjJ⟩ := h
  have hone : ∀ i ∈ charged (Subtype.val : ↥L → Set S) μ, 1 ≤ μ i := by
    intro i hi
    obtain ⟨k, hk⟩ := hμ i (hL _ i.2).1 (hL _ i.2).2
    have h0 := mem_charged.1 hi
    rw [hk] at h0 ⊢
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast h0)
  have hd : Disjoint (i : Set S) (j : Set S) := hLd i.2 j.2 fun h ↦ hij (Subtype.ext h)
  calc (1 : ℝ≥0∞) < 1 + 1 := by norm_num
    _ ≤ μ i + μ j := add_le_add (hone i hi) (hone j hj)
    _ = μ (i ∪ j) := (measure_union hd (hL _ j.2).1).symm
    _ ≤ μ J := measure_mono (Set.union_subset hiJ hjJ)

omit [Bornology S] in
/-- If `J` is a union of sets of `L`, `μ J > 1`, and `μ` does not charge two parts of `J`, then some
part has mass `> 1`. -/
private lemma exists_one_lt_measure_of_not_charged {L : Finset (Set S)} {J : Set S} (hJ : J ⊆ ⋃₀ (↑L : Set (Set S)))
    (hLJ : ∀ I ∈ L, I ⊆ J ∨ Disjoint I J) (h1 : 1 < μ J)
    (h : ¬ ∃ i ∈ charged (Subtype.val : ↥L → Set S) μ, ∃ j ∈ charged (Subtype.val : ↥L → Set S) μ,
      i ≠ j ∧ (i : Set S) ⊆ J ∧ (j : Set S) ⊆ J) : ∃ I ∈ L, 1 < μ I := by
  classical
  have hle : μ J ≤ ∑ I ∈ L.filter (· ⊆ J), μ I := by
    refine (measure_mono (t := ⋃ I ∈ L.filter (· ⊆ J), I) fun x hx ↦ ?_).trans (measure_biUnion_finset_le _ _)
    obtain ⟨I, hI, hxI⟩ := hJ hx
    refine Set.mem_iUnion₂.2 ⟨I, Finset.mem_filter.2 ⟨hI, ?_⟩, hxI⟩
    exact (hLJ I hI).resolve_right fun hd ↦ Set.disjoint_left.1 hd hxI hx
  obtain ⟨I, hI, hI0⟩ : ∃ I ∈ L.filter (· ⊆ J), μ I ≠ 0 := by
    by_contra hnot
    push Not at hnot
    rw [Finset.sum_eq_zero hnot] at hle
    exact absurd (h1.trans_le hle) (by simp)
  obtain ⟨hIL, hIJ⟩ := Finset.mem_filter.1 hI
  refine ⟨I, hIL, h1.trans_le (hle.trans_eq (Finset.sum_eq_single_of_mem I hI fun I' hI' hne ↦ ?_))⟩
  obtain ⟨hIL', hIJ'⟩ := Finset.mem_filter.1 hI'
  by_contra h0
  exact h ⟨⟨I, hIL⟩, mem_charged.2 hI0, ⟨I', hIL'⟩, mem_charged.2 h0, fun h ↦ hne (congrArg Subtype.val h).symm, hIJ, hIJ'⟩

open Classical in
/-- The integral of a simple function over a point measure with mass at most `1` on each part of a
refinement. -/
private lemma lintegral_eq_sum_charged (hμ : μ.IsPointMeasure) {F G : Finset (Set S)} (c : Set S → ℝ≥0)
    (hF : ∀ B ∈ F, MeasurableSet B) (hG : ∀ J ∈ G, MeasurableSet J ∧ Bornology.IsBounded J)
    (hGd : (↑G : Set (Set S)).PairwiseDisjoint id) (hGF : ∀ J ∈ G, ∀ B ∈ F, J ⊆ B ∨ Disjoint J B)
    (hGU : ⋃₀ (↑G : Set (Set S)) = ⋃₀ (↑F : Set (Set S))) (h : ¬ ∃ J ∈ G, 1 < μ J) :
    ∫⁻ s, ((∑ B ∈ F, B.indicator (fun _ ↦ c B) s : ℝ≥0) : ℝ≥0∞) ∂μ =
      ∑ i ∈ charged (Subtype.val : ↥G → Set S) μ, ∑ B ∈ F.filter fun B ↦ (i : Set S) ⊆ B, (c B : ℝ≥0∞) := by
  have hone : ∀ i : ↥G, μ i = if i ∈ charged (Subtype.val : ↥G → Set S) μ then 1 else 0 := by
    intro i
    obtain ⟨k, hk⟩ := hμ i (hG _ i.2).1 (hG _ i.2).2
    have h1 : μ i ≤ 1 := not_lt.1 fun h1 ↦ h ⟨i, i.2, h1⟩
    rw [hk] at h1
    have hk1 : k ≤ 1 := by exact_mod_cast h1
    split_ifs with hi
    · have h0 := mem_charged.1 hi
      rw [hk] at h0 ⊢
      have hk0 : k ≠ 0 := by exact_mod_cast h0
      exact_mod_cast (by omega : k = 1)
    · by_contra h0
      exact hi (mem_charged.2 h0)
  have hB : ∀ B ∈ F, μ B = ∑ i : ↥G, if (i : Set S) ⊆ B then μ i else 0 := by
    intro B hB
    have h1 : B = ⋃ i ∈ Finset.univ.filter fun i : ↥G ↦ (i : Set S) ⊆ B, (i : Set S) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      constructor
      · intro hx
        obtain ⟨J, hJ, hxJ⟩ := hGU.symm.subset ⟨B, hB, hx⟩
        exact ⟨⟨J, hJ⟩, (hGF J hJ B hB).resolve_right fun hd ↦ Set.disjoint_left.1 hd hxJ hx, hxJ⟩
      · rintro ⟨i, hi, hx⟩
        exact hi hx
    conv_lhs => rw [h1]
    rw [measure_biUnion_finset (f := fun i : ↥G ↦ (i : Set S)) (fun i _ j _ hij ↦ hGd i.2 j.2 fun h ↦ hij (Subtype.ext h))
      fun i _ ↦ (hG _ i.2).1, Finset.sum_filter]
  have h2 : ∀ s, ((∑ B ∈ F, B.indicator (fun _ ↦ c B) s : ℝ≥0) : ℝ≥0∞) = ∑ B ∈ F, B.indicator (fun _ ↦ (c B : ℝ≥0∞)) s := by
    intro s
    push_cast
    rfl
  simp_rw [h2]
  rw [lintegral_finsetSum _ fun B hB ↦ measurable_const.indicator (hF B hB)]
  calc ∑ B ∈ F, ∫⁻ s, B.indicator (fun _ ↦ (c B : ℝ≥0∞)) s ∂μ
      = ∑ B ∈ F, ∑ i : ↥G, if (i : Set S) ⊆ B then (if i ∈ charged (Subtype.val : ↥G → Set S) μ then (c B : ℝ≥0∞) else 0) else 0 := by
        refine Finset.sum_congr rfl fun B hB' ↦ ?_
        rw [lintegral_indicator_const (hF B hB'), hB B hB', Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hone i]
        split_ifs <;> simp
    _ = ∑ i : ↥G, if i ∈ charged (Subtype.val : ↥G → Set S) μ then ∑ B ∈ F.filter fun B ↦ (i : Set S) ⊆ B, (c B : ℝ≥0∞) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ charged (Subtype.val : ↥G → Set S) μ
        · simp [hi, Finset.sum_filter]
        · simp [hi]
    _ = _ := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

end PointMeasures

/-! ### The convergence criterion -/

section Criterion

/-- Two random variables with values in `[0, 1]` that agree outside of `E` have expectations at
distance at most the probability of `E`. -/
private lemma abs_integral_sub_integral_le {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {Q : Measure Ω₀} [IsProbabilityMeasure Q]
    {a b : Ω₀ → ℝ} (ha : Measurable a) (hb : Measurable b) (ha1 : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1) (hb1 : ∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) {E : Set Ω₀}
    (hE : MeasurableSet E) (h : ∀ᵐ ω ∂Q, ω ∉ E → a ω = b ω) : |∫ ω, a ω ∂Q - ∫ ω, b ω ∂Q| ≤ Q.real E := by
  have hia : Integrable a Q := Integrable.of_bound ha.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (ha1 ω).1]
    exact (ha1 ω).2)
  have hib : Integrable b Q := Integrable.of_bound hb.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hb1 ω).1]
    exact (hb1 ω).2)
  rw [← integral_sub hia hib, ← integral_indicator_one hE, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hia.sub hib).norm ((integrable_const (1 : ℝ)).indicator hE) ?_)
  filter_upwards [h] with ω hω
  by_cases hωE : ω ∈ E
  · rw [Set.indicator_of_mem hωE, Pi.one_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(ha1 ω).1, (ha1 ω).2, (hb1 ω).1, (hb1 ω).2]
  · rw [Set.indicator_of_notMem hωE, hω hωE, sub_self, norm_zero]

private lemma measurableSet_exists_one_lt {S Ω₀ : Type*} [MeasurableSpace S] {m₀ : MeasurableSpace Ω₀} {η : Ω₀ → Measure S}
    (hη : Measurable η) {G : Finset (Set S)} (hG : ∀ J ∈ G, MeasurableSet J) : MeasurableSet {ω | ∃ J ∈ G, 1 < η ω J} := by
  have h1 : {ω | ∃ J ∈ G, 1 < η ω J} = ⋃ J ∈ G, {ω | 1 < η ω J} := by
    ext ω
    simp
  rw [h1]
  exact Finset.measurableSet_biUnion _ fun J hJ ↦ measurableSet_lt measurable_const ((Measure.measurable_coe (hG J hJ)).comp hη)

open Classical in
/-- The Laplace transform of a simple function is close to a function of the occupancy of the parts
of a refinement. -/
private lemma abs_integral_expNeg_sub_le {S Ω₀ : Type*} [MeasurableSpace S] [Bornology S] {m₀ : MeasurableSpace Ω₀} {Q : Measure Ω₀}
    [IsProbabilityMeasure Q] {η : Ω₀ → Measure S} (hη : IsPointProcess η Q) {F G : Finset (Set S)} (c : Set S → ℝ≥0)
    (hF : ∀ B ∈ F, MeasurableSet B) (hG : ∀ J ∈ G, MeasurableSet J ∧ Bornology.IsBounded J)
    (hGd : (↑G : Set (Set S)).PairwiseDisjoint id) (hGF : ∀ J ∈ G, ∀ B ∈ F, J ⊆ B ∨ Disjoint J B)
    (hGU : ⋃₀ (↑G : Set (Set S)) = ⋃₀ (↑F : Set (Set S))) :
    |∫ ω, ENNReal.expNeg (∫⁻ s, ((∑ B ∈ F, B.indicator (fun _ ↦ c B) s : ℝ≥0) : ℝ≥0∞) ∂η ω) ∂Q -
      ∫ ω, ENNReal.expNeg (∑ i ∈ charged (Subtype.val : ↥G → Set S) (η ω), ∑ B ∈ F.filter fun B ↦ (i : Set S) ⊆ B, (c B : ℝ≥0∞)) ∂Q| ≤
      Q.real {ω | ∃ J ∈ G, 1 < η ω J} := by
  have hfm : Measurable fun s ↦ ((∑ B ∈ F, B.indicator (fun _ ↦ c B) s : ℝ≥0) : ℝ≥0∞) :=
    (Finset.measurable_sum F fun B hB ↦ measurable_const.indicator (hF B hB)).coe_nnreal_ennreal
  refine abs_integral_sub_integral_le
    (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp ((Measure.measurable_lintegral hfm).comp hη.measurable))
    (integral_comp_finset (Q := Q) (measurableSet_charged_eq hη.measurable fun i : ↥G ↦ (hG i i.2).1)
      fun T ↦ ENNReal.expNeg (∑ i ∈ T, ∑ B ∈ F.filter fun B ↦ (i : Set S) ⊆ B, (c B : ℝ≥0∞))).1
    (fun ω ↦ ⟨Kallenberg.Internal.PointProcesses.expNeg_nonneg _, Kallenberg.Internal.PointProcesses.expNeg_le_one _⟩)
    (fun ω ↦ ⟨Kallenberg.Internal.PointProcesses.expNeg_nonneg _, Kallenberg.Internal.PointProcesses.expNeg_le_one _⟩)
    (measurableSet_exists_one_lt hη.measurable fun J hJ ↦ (hG J hJ).1) ?_
  filter_upwards [hη.ae_isPointMeasure] with ω hω h
  simp only [Function.comp_apply]
  rw [lintegral_eq_sum_charged hω c hF hG hGd hGF hGU h]

/-- Convergence in distribution in `[0, ∞]` and sets whose boundary is null for the limit. -/
private lemma tendsto_measure_of_tendstoInDistribution {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, Ω n → ℝ≥0∞} {Y : Ω' → ℝ≥0∞} (h : TendstoInDistribution X atTop Y P P') {E : Set ℝ≥0∞} (hE : MeasurableSet E)
    (hY : ∀ᵐ ω ∂P', Y ω ∉ frontier E) : Tendsto (fun n ↦ P n {ω | X n ω ∈ E}) atTop (𝓝 (P' {ω | Y ω ∈ E})) := by
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto (E := E) (by
    simp only [ProbabilityMeasure.coe_mk]
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit isClosed_frontier.measurableSet]
    exact measure_eq_zero_iff_ae_notMem.2 hY)
  simp only [ProbabilityMeasure.coe_mk] at h1
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hE] at h1
  exact h1.congr fun n ↦ Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hE

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}

/-- The main estimate: if a finite family `G` of sets of `C` has a part `J` with `ζ J > 1` with
probability at most `ε`, then the probability that some `J` in `G` has `ξ_n J > 1` is at most `5 ε`
for all large `n`. -/
private lemma eventually_measureReal_exists_one_lt_le (hξ : ∀ n, IsPointProcess (ξ n) (P n)) (hζ : IsPointProcess ζ P')
    (hζs : ∀ᵐ ω ∂P', (ζ ω).IsSimplePointMeasure) {𝒰 C : Set (Set S)} (h𝒰 : IsSetRing 𝒰)
    (h𝒰b : ∀ U ∈ 𝒰, MeasurableSet U ∧ Bornology.IsBounded U) (hC : IsSetSemiring C) (hCdis : IsTopologicallyDissecting C)
    (hC𝒰 : C ⊆ 𝒰) (h1 : ∀ U ∈ 𝒰, Tendsto (fun n ↦ P n {ω | ξ n ω U = 0}) atTop (𝓝 (P' {ω | ζ ω U = 0})))
    (h2 : ∀ J ∈ C, limsup (fun n ↦ P n {ω | 1 < ξ n ω J}) atTop ≤ P' {ω | 1 < ζ ω J}) {G : Finset (Set S)}
    (hG : (↑G : Set (Set S)) ⊆ C) {ε : ℝ} (hε : 0 < ε) (hGε : P'.real {ω | ∃ J ∈ G, 1 < ζ ω J} ≤ ε) :
    ∀ᶠ n in atTop, (P n).real {ω | ∃ J ∈ G, 1 < ξ n ω J} ≤ 5 * ε := by
  classical
  let δ : ℝ := ε / (G.card + 1)
  have hδ : 0 < δ := by positivity
  have hcard : G.card * (3 * δ) ≤ 3 * ε := by
    have h3 : (G.card + 1) * δ = ε := by
      simp only [δ]
      field_simp
    nlinarith
  obtain ⟨L, hLC, hLd, hLG, hLU, hLδ⟩ := exists_finset_refinement_measureReal_one_lt_le hζ.toIsRandomMeasure hζs hC hCdis hG hδ
  have hLb : ∀ I ∈ L, MeasurableSet I ∧ Bornology.IsBounded I := fun I hI ↦ h𝒰b I (hC𝒰 (hLC hI))
  have hGm : ∀ J ∈ G, MeasurableSet J := fun J hJ ↦ (h𝒰b J (hC𝒰 (hG hJ))).1
  have hLm : ∀ i : ↥L, MeasurableSet (i : Set S) := fun i ↦ (hLb i i.2).1
  let q : Set S → Finset ↥L → Prop := fun J T ↦ ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ (i : Set S) ⊆ J ∧ (j : Set S) ⊆ J
  have hlim := fun p : Finset ↥L → Prop ↦ tendsto_measureReal_charged (fun n ↦ (hξ n).measurable) hζ.measurable h𝒰
    (fun U hU ↦ (h𝒰b U hU).1) h1 (U := (Subtype.val : ↥L → Set S)) (fun i ↦ hC𝒰 (hLC i.2)) p
  -- two occupied parts in one set of `G`
  have hall : P'.real {ω | ∃ J ∈ G, q J (charged Subtype.val (ζ ω))} ≤ ε := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hGε
    filter_upwards [hζ.ae_isPointMeasure] with ω hω
    rintro ⟨J, hJ, hq⟩
    exact ⟨J, hJ, one_lt_measure_of_charged hω hLb hLd hq⟩
  -- the limit has few multiple points in one part
  have hζJ : ∀ J ∈ G, P'.real {ω | 1 < ζ ω J} ≤ P'.real {ω | q J (charged Subtype.val (ζ ω))} + δ := by
    intro J hJ
    have hsub : {ω | 1 < ζ ω J} ⊆ {ω | q J (charged Subtype.val (ζ ω))} ∪ {ω | ∃ I ∈ L, 1 < ζ ω I} := by
      intro ω hω
      by_cases hq : q J (charged Subtype.val (ζ ω))
      · exact Or.inl hq
      · refine Or.inr (exists_one_lt_measure_of_not_charged ?_ (fun I hI ↦ hLG I hI J hJ) hω hq)
        rw [hLU]
        exact Set.subset_sUnion_of_mem (Finset.mem_coe.2 hJ)
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by gcongr))
  have hev1 : ∀ᶠ n in atTop, ∀ J ∈ G, (P n).real {ω | 1 < ξ n ω J} < P'.real {ω | 1 < ζ ω J} + δ := by
    refine (Finset.eventually_all G).2 fun J hJ ↦ ?_
    have h3 : limsup (fun n ↦ P n {ω | 1 < ξ n ω J}) atTop < P' {ω | 1 < ζ ω J} + ENNReal.ofReal δ :=
      (h2 J (hG hJ)).trans_lt (ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hδ).ne')
    filter_upwards [eventually_lt_of_limsup_lt h3] with n hn
    have h4 := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness)).2 hn
    rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at h4
  have hev2 : ∀ᶠ n in atTop, ∀ J ∈ G,
      P'.real {ω | q J (charged Subtype.val (ζ ω))} - δ < (P n).real {ω | q J (charged Subtype.val (ξ n ω))} :=
    (Finset.eventually_all G).2 fun J _ ↦ (hlim (q J)).eventually (lt_mem_nhds (by linarith))
  have hev3 := (hlim fun T ↦ ∃ J ∈ G, q J T).eventually (gt_mem_nhds (show _ < 2 * ε by linarith))
  filter_upwards [hev1, hev2, hev3] with n hn1 hn2 hn3
  have hterm : ∀ J ∈ G, (P n).real ({ω | 1 < ξ n ω J} \ {ω | q J (charged Subtype.val (ξ n ω))}) ≤ 3 * δ := by
    intro J hJ
    have h3 := measureReal_inter_add_sdiff (μ := P n) (s := {ω | 1 < ξ n ω J})
      (measurableSet_charged (hξ n).measurable hLm (q J))
    have h4 : (P n).real {ω | q J (charged Subtype.val (ξ n ω))} ≤
        (P n).real ({ω | 1 < ξ n ω J} ∩ {ω | q J (charged Subtype.val (ξ n ω))}) := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [(hξ n).ae_isPointMeasure] with ω hω hq
      exact ⟨one_lt_measure_of_charged hω hLb hLd hq, hq⟩
    linarith [hn1 J hJ, hn2 J hJ, hζJ J hJ]
  have hsub : {ω | ∃ J ∈ G, 1 < ξ n ω J} ⊆ {ω | ∃ J ∈ G, q J (charged Subtype.val (ξ n ω))} ∪
      ⋃ J ∈ G, ({ω | 1 < ξ n ω J} \ {ω | q J (charged Subtype.val (ξ n ω))}) := by
    rintro ω ⟨J, hJ, hω⟩
    by_cases hq : q J (charged Subtype.val (ξ n ω))
    · exact Or.inl ⟨J, hJ, hq⟩
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨J, hJ, hω, hq⟩)
  have hsum : ∑ J ∈ G, (P n).real ({ω | 1 < ξ n ω J} \ {ω | q J (charged Subtype.val (ξ n ω))}) ≤ 3 * ε :=
    (Finset.sum_le_card_nsmul G _ _ hterm).trans (by rwa [nsmul_eq_mul])
  linarith [(measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _),
    measureReal_biUnion_finset_le (μ := P n) G fun J ↦ {ω | 1 < ξ n ω J} \ {ω | q J (charged Subtype.val (ξ n ω))}]

/-- The convergence of the Laplace transforms of the simple functions over `C`, from the void
probabilities and the condition on the multiple points. -/
private lemma tendsto_integral_expNeg_of_tendsto_measure_eq_zero (hξ : ∀ n, IsPointProcess (ξ n) (P n)) (hζ : IsPointProcess ζ P')
    (hζs : ∀ᵐ ω ∂P', (ζ ω).IsSimplePointMeasure) {𝒰 C : Set (Set S)} (h𝒰 : IsSetRing 𝒰)
    (h𝒰b : ∀ U ∈ 𝒰, MeasurableSet U ∧ Bornology.IsBounded U) (hC : IsSetSemiring C) (hCdis : IsTopologicallyDissecting C)
    (hC𝒰 : C ⊆ 𝒰) (h1 : ∀ U ∈ 𝒰, Tendsto (fun n ↦ P n {ω | ξ n ω U = 0}) atTop (𝓝 (P' {ω | ζ ω U = 0})))
    (h2 : ∀ J ∈ C, limsup (fun n ↦ P n {ω | 1 < ξ n ω J}) atTop ≤ P' {ω | 1 < ζ ω J}) {f : S → ℝ≥0} (hf : IsSimpleOver C f) :
    Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω) ∂P n) atTop (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P')) := by
  classical
  obtain ⟨F, c, hF, rfl⟩ := hf
  refine Metric.tendsto_atTop'.2 fun η hη ↦ ?_
  obtain ⟨G, hGC, hGd, hGF, hGU, hGε⟩ :=
    exists_finset_refinement_measureReal_one_lt_le hζ.toIsRandomMeasure hζs hC hCdis hF (show 0 < η / 8 by positivity)
  have hGb : ∀ J ∈ G, MeasurableSet J ∧ Bornology.IsBounded J := fun J hJ ↦ h𝒰b J (hC𝒰 (hGC hJ))
  have hFm : ∀ B ∈ F, MeasurableSet B := fun B hB ↦ (h𝒰b B (hC𝒰 (hF hB))).1
  have hlim := tendsto_integral_charged (fun n ↦ (hξ n).measurable) hζ.measurable h𝒰 (fun U hU ↦ (h𝒰b U hU).1) h1
    (U := (Subtype.val : ↥G → Set S)) (fun i ↦ hC𝒰 (hGC i.2))
    fun T ↦ ENNReal.expNeg (∑ i ∈ T, ∑ B ∈ F.filter fun B ↦ (i : Set S) ⊆ B, (c B : ℝ≥0∞))
  have hev := eventually_measureReal_exists_one_lt_le hξ hζ hζs h𝒰 h𝒰b hC hCdis hC𝒰 h1 h2 hGC (show 0 < η / 8 by positivity) hGε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (Metric.tendsto_nhds.1 hlim (η / 8) (by positivity)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hn2⟩ := hN n hn.le
  have hn3 := abs_integral_expNeg_sub_le (hξ n) c hFm hGb hGd hGF hGU
  have hn4 := abs_integral_expNeg_sub_le hζ c hFm hGb hGd hGF hGU
  rw [Real.dist_eq] at hn2 ⊢
  rw [abs_le] at hn3 hn4
  rw [abs_lt] at hn2 ⊢
  constructor <;> linarith [hn2.1, hn2.2, hn3.1, hn3.2, hn4.1, hn4.2]

/-- [kallenberg2021], Theorem 23.25, for a dissecting semiring: let `ζ, ξ_1, ξ_2, …` be point
processes on a separable, complete metric space, with `ζ` almost surely simple. Let `𝒰` be a
dissecting ring of bounded measurable sets `U` with `ζ ∂U = 0` almost surely, and `C ⊆ 𝒰` a
dissecting semiring. Then `ξ_n → ζ` in distribution for the vague topology iff
`P {ξ_n U = 0} → P {ζ U = 0}` for all `U` in `𝒰` and `limsup P {ξ_n J > 1} ≤ P {ζ J > 1}` for all
`J` in `C`. -/
theorem tendstoInLawVague_iff_tendsto_measure_eq_zero_and_limsup_le {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S} (hξ : ∀ n, IsPointProcess (ξ n) (P n)) (hζ : IsPointProcess ζ P')
    (hζs : ∀ᵐ ω ∂P', (ζ ω).IsSimplePointMeasure) {𝒰 C : Set (Set S)} (h𝒰 : IsSetRing 𝒰) (h𝒰dis : IsTopologicallyDissecting 𝒰)
    (h𝒰ζ : 𝒰 ⊆ boundedContinuitySets ζ P') (hC : IsSetSemiring C) (hCdis : IsTopologicallyDissecting C) (hC𝒰 : C ⊆ 𝒰) :
    TendstoInLawVague ξ atTop ζ P P' ↔
      (∀ U ∈ 𝒰, Tendsto (fun n ↦ P n {ω | ξ n ω U = 0}) atTop (𝓝 (P' {ω | ζ ω U = 0}))) ∧
        ∀ J ∈ C, limsup (fun n ↦ P n {ω | 1 < ξ n ω J}) atTop ≤ P' {ω | 1 < ζ ω J} := by
  have h𝒰b := h𝒰dis.measurableSet_and_isBounded
  constructor
  · intro h
    have hdist : ∀ U ∈ 𝒰, TendstoInDistribution (fun n ω ↦ ξ n ω U) atTop (fun ω ↦ ζ ω U) P P' := by
      intro U hU
      have h1 := tendstoInDistribution_lintegral_of_isSimpleOver (fun n ↦ (hξ n).toIsRandomMeasure) hζ.toIsRandomMeasure h h𝒰ζ
        (f := U.indicator fun _ ↦ 1) ⟨{U}, fun _ ↦ 1, by simpa using hU, by simp⟩
      have h2 : ∀ μ : Measure S, ∫⁻ s, (U.indicator (fun _ ↦ 1) s : ℝ≥0) ∂μ = μ U := by
        intro μ
        simp_rw [ENNReal.coe_indicator]
        simpa using lintegral_indicator_const (h𝒰b U hU).1 (1 : ℝ≥0∞)
      simpa only [h2] using h1
    -- the integers `0` and `1` are separated from the others by the points `1/2` and `3/2`
    have hhalf : ∀ k : ℕ, (k : ℝ≥0∞) ≠ ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧ (k : ℝ≥0∞) ≠ ((3 / 2 : ℝ≥0) : ℝ≥0∞) ∧
        ((k : ℝ≥0∞) = 0 ↔ (k : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞)) ∧ (1 < (k : ℝ≥0∞) ↔ ((3 / 2 : ℝ≥0) : ℝ≥0∞) < k) := by
      intro k
      have hk : (k : ℝ≥0∞) = ((k : ℝ≥0) : ℝ≥0∞) := by simp
      rw [hk, Ne, Ne, ENNReal.coe_inj, ENNReal.coe_inj, ENNReal.coe_eq_zero, ENNReal.coe_lt_coe, ENNReal.coe_lt_coe,
        ← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_inj, ← NNReal.coe_inj, ← NNReal.coe_inj, ← NNReal.coe_lt_coe,
        ← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      push_cast
      rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | h2
      · norm_num
      · norm_num
      · have h3 : (2 : ℝ) ≤ k := by exact_mod_cast h2
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
          ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
    refine ⟨fun U hU ↦ ?_, fun J hJ ↦ ?_⟩
    · have h1 := tendsto_measure_of_tendstoInDistribution (hdist U hU) (E := Set.Iio ((1 / 2 : ℝ≥0) : ℝ≥0∞)) measurableSet_Iio (by
        filter_upwards [hζ.ae_isPointMeasure] with ω hω hmem
        obtain ⟨k, hk⟩ := hω U (h𝒰b U hU).1 (h𝒰b U hU).2
        rw [hk] at hmem
        rw [frontier_Iio' ⟨0, by simp⟩] at hmem
        exact (hhalf k).1 hmem)
      have h2 : ∀ {μ : Measure S}, μ.IsPointMeasure → (μ U ∈ Set.Iio ((1 / 2 : ℝ≥0) : ℝ≥0∞) ↔ μ U = 0) := by
        intro μ hμ
        obtain ⟨k, hk⟩ := hμ U (h𝒰b U hU).1 (h𝒰b U hU).2
        rw [hk]
        exact (hhalf k).2.2.1.symm
      have h3 : P' {ω | ζ ω U = 0} = P' {ω | ζ ω U ∈ Set.Iio ((1 / 2 : ℝ≥0) : ℝ≥0∞)} :=
        measure_congr (hζ.ae_isPointMeasure.mono fun ω hω ↦ propext (h2 hω).symm)
      rw [h3]
      exact h1.congr fun n ↦ measure_congr ((hξ n).ae_isPointMeasure.mono fun ω hω ↦ propext (h2 hω))
    · have hJb := h𝒰b J (hC𝒰 hJ)
      have h1 := tendsto_measure_of_tendstoInDistribution (hdist J (hC𝒰 hJ)) (E := Set.Ioi ((3 / 2 : ℝ≥0) : ℝ≥0∞)) measurableSet_Ioi (by
        filter_upwards [hζ.ae_isPointMeasure] with ω hω hmem
        obtain ⟨k, hk⟩ := hω J hJb.1 hJb.2
        rw [hk] at hmem
        rw [frontier_Ioi' ⟨∞, ENNReal.coe_lt_top⟩] at hmem
        exact (hhalf k).2.1 hmem)
      have h2 : ∀ {μ : Measure S}, μ.IsPointMeasure → (μ J ∈ Set.Ioi ((3 / 2 : ℝ≥0) : ℝ≥0∞) ↔ 1 < μ J) := by
        intro μ hμ
        obtain ⟨k, hk⟩ := hμ J hJb.1 hJb.2
        rw [hk]
        exact (hhalf k).2.2.2.symm
      have h3 : P' {ω | 1 < ζ ω J} = P' {ω | ζ ω J ∈ Set.Ioi ((3 / 2 : ℝ≥0) : ℝ≥0∞)} :=
        measure_congr (hζ.ae_isPointMeasure.mono fun ω hω ↦ propext (h2 hω).symm)
      rw [h3]
      exact (h1.congr fun n ↦ measure_congr ((hξ n).ae_isPointMeasure.mono fun ω hω ↦ propext (h2 hω))).limsup_eq.le
  · rintro ⟨h1, h2⟩
    exact tendstoInLawVague_of_laplace_isSimpleOver (fun n ↦ (hξ n).toIsRandomMeasure) hζ.toIsRandomMeasure hC hCdis (hC𝒰.trans h𝒰ζ)
      fun f hf _ ↦ tendsto_integral_expNeg_of_tendsto_measure_eq_zero hξ hζ hζs h𝒰 h𝒰b hC hCdis hC𝒰 h1 h2 hf

end Criterion

end Kallenberg.Internal.VagueConvergence
