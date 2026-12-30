/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.Process.Independence
public import Kallenberg.Internal.LimitTheorems.LindebergFeller
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonProcess
public import Kallenberg.Internal.PointProcesses.MarkedSymmetryChecks
public import Kallenberg.Internal.PointProcesses.PoissonProcessCharacterization

/-! # Auxiliary results ([kallenberg2021], 15.10)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-! ### Independence: monotone limits and grouping -/

/-- Independence passes to the limit along increasing sequences of σ-fields. -/
private lemma iIndep_iSup_nat_of_monotone {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m : ι → ℕ → MeasurableSpace Ω} (hmono : ∀ i, Monotone (m i)) (hle : ∀ i n, m i n ≤ mΩ)
    (h : ∀ n, iIndep (fun i ↦ m i n) P) : iIndep (fun i ↦ ⨆ n, m i n) P := by
  classical
  refine iIndepSets.iIndep (fun i ↦ iSup_le (hle i))
    (fun i ↦ ⋃ n, {s | MeasurableSet[m i n] s}) (fun i ↦ ?_) (fun i ↦ ?_) ?_
  · exact isPiSystem_iUnion_of_monotone _ (fun n ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (m i n))
      fun a b hab s hs ↦ hmono i hab s hs
  · exact (MeasurableSpace.generateFrom_iUnion_measurableSet (m i)).symm
  · rw [iIndepSets_iff]
    intro s f hf
    have hf' : ∀ i, ∃ n, i ∈ s → MeasurableSet[m i n] (f i) := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hf i hi)
        exact ⟨n, fun _ ↦ hn⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
    choose n hn using hf'
    exact (h (s.sup n)).meas_biInter fun i hi ↦ hmono i (Finset.le_sup hi) _ (hn i hi)

/-- `Measurable.of_eval` for a σ-field that is not an instance. -/
private lemma measurable_of_eval {Ω K : Type*} {β : K → Type*} {m : MeasurableSpace Ω}
    [∀ k, MeasurableSpace (β k)] {f : Ω → ∀ k, β k} (h : ∀ k, Measurable fun ω ↦ f ω k) :
    Measurable f := .of_eval h

/-- Measurability of a countable supremum, for a σ-field that is not an instance. -/
private lemma measurable_iSup_ennreal {Ω : Type*} {m : MeasurableSpace Ω} {f : ℕ → Ω → ℝ≥0∞}
    (h : ∀ k, Measurable (f k)) : Measurable fun ω ↦ ⨆ k, f k ω := Measurable.iSup h

/-- Measurability of a countable sum, for a σ-field that is not an instance. -/
private lemma measurable_tsum_ennreal {Ω ι : Type*} [Countable ι] {m : MeasurableSpace Ω}
    {f : ι → Ω → ℝ≥0∞} (h : ∀ k, Measurable (f k)) : Measurable fun ω ↦ ∑' k, f k ω :=
  Measurable.tsum h

/-- Grouping of independent variables: functions of disjoint groups of variables are independent. -/
private lemma iIndepFun_group {Ω I K β : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace β] {γ : I → Type*} [∀ i, MeasurableSpace (γ i)]
    {Z : I → K → Ω → β} (hZ : iIndepFun (fun p : I × K ↦ Z p.1 p.2) P)
    (hm : ∀ i k, Measurable (Z i k)) {Y : ∀ i, Ω → γ i}
    (hY : ∀ i, Measurable[MeasurableSpace.comap (fun ω k ↦ Z i k ω) MeasurableSpace.pi] (Y i)) :
    iIndepFun Y P := by
  rw [iIndepFun_iff_iIndep] at hZ ⊢
  have h := hZ.biSup_of_pairwiseDisjoint (fun p ↦ (hm p.1 p.2).comap_le)
    (fun i ↦ {p : I × K | p.1 = i}) (fun i j hij ↦ Set.disjoint_left.2
      fun p (hp : p.1 = i) (hq : p.1 = j) ↦ hij (hp.symm.trans hq))
  refine iIndep_of_iIndep_of_le h fun i ↦ ?_
  refine (hY i).comap_le.trans ?_
  rw [← measurable_iff_comap_le]
  refine measurable_of_eval fun k ↦ ?_
  rw [measurable_iff_comap_le]
  exact le_iSup₂_of_le (f := fun (t : I × K) (_ : t ∈ {p : I × K | p.1 = i}) ↦
    MeasurableSpace.comap (Z t.1 t.2) inferInstance) (i, k) rfl le_rfl

/-! ### Independent increments: from the masses to the restrictions -/

/-- Independence of increments, for families with an arbitrary finite index set. -/
private lemma iIndepFun_marksOver_of_fintype {Ω S T κ : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [MeasurableSpace T] [Finite κ] {ξ : Ω → Measure (S × T)}
    (h : ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) →
      Pairwise (Function.onFun Disjoint B) → iIndepFun (fun i ω ↦ (ξ ω).marksOver (B i)) P)
    {B : κ → Set S} (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun i ω ↦ (ξ ω).marksOver (B i)) P := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have h1 := (h n (fun i ↦ B (e.symm i)) (fun i ↦ hB _)
    fun i j hij ↦ hd (e.symm.injective.ne hij)).precomp (g := e) e.injective
  simpa using h1

/-- For a finite random measure with independent increments, the restrictions to disjoint sets
`B_i × T` are independent. -/
private lemma iIndepFun_restrict_of_isFiniteMeasure {Ω S T ι : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] [MeasurableSpace T] [Finite ι]
    {ξ : Ω → Measure (S × T)} (hξ : Measurable ξ) (hfin : ∀ ω, IsFiniteMeasure (ξ ω))
    (h : ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) →
      Pairwise (Function.onFun Disjoint B) → iIndepFun (fun i ω ↦ (ξ ω).marksOver (B i)) P)
    {B : ι → Set S} (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun i ω ↦ (ξ ω).restrict (B i ×ˢ Set.univ)) P := by
  classical
  let Q : ℕ → Set (Set S) := MeasurableSpace.countablePartition S
  let Z : ∀ n, ι → Q n → Ω → Measure T := fun n i p ω ↦ (ξ ω).marksOver (p.1 ∩ B i)
  have hQm : ∀ n (p : Q n), MeasurableSet p.1 := fun n p ↦
    MeasurableSpace.measurableSet_countablePartition n p.2
  have hZm : ∀ n i p, Measurable (Z n i p) := by
    intro n i p
    refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
    simp only [Z, marksOver_apply _ ((hQm n p).inter (hB i)) hC]
    exact (Measure.measurable_coe (((hQm n p).inter (hB i)).prod hC)).comp hξ
  let G : ι → ℕ → MeasurableSpace Ω := fun i n ↦
    MeasurableSpace.comap (fun ω p ↦ Z n i p ω) MeasurableSpace.pi
  have hGle : ∀ i n, G i n ≤ m := fun i n ↦ (measurable_pi_iff.2 fun p ↦ hZm n i p).comap_le
  have hGZ : ∀ i n p, Measurable[G i n] (Z n i p) := fun i n p ↦
    (measurable_pi_apply p).comp (comap_measurable (fun ω p ↦ Z n i p ω))
  -- the mass of a union of cells is measurable
  have hcell : ∀ i n (A : Set S), MeasurableSet[MeasurableSpace.generateFrom (Q n)] A →
      ∀ C : Set T, MeasurableSet C → Measurable[G i n] fun ω ↦ ξ ω ((A ∩ B i) ×ˢ C) := by
    intro i n A hA C hC
    obtain ⟨F, hF, rfl⟩ := (MeasurableSpace.measurableSet_generateFrom_countablePartition_iff n A).1 hA
    have hU : ((⋃₀ (F : Set (Set S))) ∩ B i) ×ˢ C = ⋃ p ∈ F, (p ∩ B i) ×ˢ C := by
      ext x
      simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_sUnion, Finset.mem_coe, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨⟨p, hp, hx⟩, hxB⟩, hxC⟩
        exact ⟨p, hp, ⟨hx, hxB⟩, hxC⟩
      · rintro ⟨p, hp, ⟨hx, hxB⟩, hxC⟩
        exact ⟨⟨⟨p, hp, hx⟩, hxB⟩, hxC⟩
    have hsum : (fun ω ↦ ξ ω (((⋃₀ (F : Set (Set S))) ∩ B i) ×ˢ C)) =
        fun ω ↦ ∑ p ∈ F, ξ ω ((p ∩ B i) ×ˢ C) := by
      funext ω
      rw [hU, measure_biUnion_finset]
      · intro p hp q hq hpq
        refine Set.Disjoint.set_prod_left ?_ _ _
        exact (MeasurableSpace.disjoint_countablePartition (hF hp) (hF hq) hpq).mono
          Set.inter_subset_left Set.inter_subset_left
      · intro p hp
        exact ((MeasurableSpace.measurableSet_countablePartition n (hF hp)).inter (hB i)).prod hC
    rw [hsum]
    refine @Finset.measurable_sum _ _ _ _ _ _ (G i n) _ _ fun p hp ↦ ?_
    have h1 : (fun ω ↦ ξ ω ((p ∩ B i) ×ˢ C)) = fun ω ↦ Z n i ⟨p, hF hp⟩ ω C := by
      funext ω
      exact (marksOver_apply _ ((hQm n ⟨p, hF hp⟩).inter (hB i)) hC).symm
    rw [h1]
    exact (Measure.measurable_coe hC).comp (hGZ i n ⟨p, hF hp⟩)
  have hGmono : ∀ i, Monotone (G i) := by
    intro i
    refine monotone_nat_of_le_succ fun n ↦ ?_
    have : @Measurable _ _ (G i (n + 1)) _ (fun ω (p : Q n) ↦ Z n i p ω) := by
      refine measurable_of_eval fun p ↦ ?_
      refine @Measure.measurable_of_measurable_coe _ _ _ (G i (n + 1)) _ fun C hC ↦ ?_
      have h1 : (fun ω ↦ Z n i p ω C) = fun ω ↦ ξ ω ((p.1 ∩ B i) ×ˢ C) := by
        funext ω
        exact marksOver_apply _ ((hQm n p).inter (hB i)) hC
      rw [h1]
      exact hcell i (n + 1) p.1 (MeasurableSpace.measurableSet_succ_countablePartition n p.2) C hC
    exact this.comap_le
  have hGind : ∀ n, iIndep (fun i ↦ G i n) P := by
    intro n
    have hZind : iIndepFun (fun q : ι × Q n ↦ Z n q.1 q.2) P := by
      refine iIndepFun_marksOver_of_fintype h (B := fun q : ι × Q n ↦ q.2.1 ∩ B q.1)
        (fun q ↦ (hQm n q.2).inter (hB q.1)) fun q r hqr ↦ ?_
      by_cases h1 : q.1 = r.1
      · have h2 : q.2.1 ≠ r.2.1 := fun h2 ↦ hqr (Prod.ext h1 (Subtype.ext h2))
        exact (MeasurableSpace.disjoint_countablePartition q.2.2 r.2.2 h2).mono
          Set.inter_subset_left Set.inter_subset_left
      · exact (hd h1).mono Set.inter_subset_right Set.inter_subset_right
    have := iIndepFun_group hZind (hZm n) (Y := fun i ω p ↦ Z n i p ω)
      fun i ↦ comap_measurable _
    rwa [iIndepFun_iff_iIndep] at this
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le (iIndep_iSup_nat_of_monotone hGmono hGle hGind) fun i ↦ ?_
  rw [← measurable_iff_comap_le]
  let 𝒜 : Set (Set S) := ⋃ n, {A | MeasurableSet[MeasurableSpace.generateFrom (Q n)] A}
  have h𝒜pi : IsPiSystem 𝒜 := by
    refine isPiSystem_iUnion_of_monotone _
      (fun n ↦ @MeasurableSpace.isPiSystem_measurableSet S (MeasurableSpace.generateFrom (Q n))) ?_
    refine monotone_nat_of_le_succ fun n A hA ↦ ?_
    exact MeasurableSpace.generateFrom_countablePartition_le_succ S n A hA
  have h𝒜gen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace S› := by
    refine le_antisymm (MeasurableSpace.generateFrom_le fun A hA ↦ ?_) ?_
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hA
      exact MeasurableSpace.generateFrom_countablePartition_le S n A hn
    · conv_lhs => rw [← MeasurableSpace.generateFrom_iUnion_countablePartition S]
      refine MeasurableSpace.generateFrom_mono (Set.iUnion_mono fun n A hA ↦ ?_)
      exact MeasurableSpace.measurableSet_generateFrom hA
  have h𝒜univ : Set.univ ∈ 𝒜 := Set.mem_iUnion.2 ⟨0, @MeasurableSet.univ S (MeasurableSpace.generateFrom (Q 0))⟩
  have hbase : ∀ A ∈ 𝒜, ∀ C : Set T, MeasurableSet C →
      Measurable[⨆ n, G i n] fun ω ↦ (ξ ω).restrict (B i ×ˢ Set.univ) (A ×ˢ C) := by
    intro A hA C hC
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hA
    have hAm : MeasurableSet A := MeasurableSpace.generateFrom_countablePartition_le S n A hn
    have h1 : (fun ω ↦ (ξ ω).restrict (B i ×ˢ Set.univ) (A ×ˢ C)) =
        fun ω ↦ ξ ω ((A ∩ B i) ×ˢ C) := by
      funext ω
      rw [Measure.restrict_apply (hAm.prod hC), Set.prod_inter_prod, Set.inter_univ]
    rw [h1]
    exact (hcell i n A hn C hC).mono (le_iSup (G i) n) le_rfl
  refine @Measurable.measure_of_isPiSystem _ _ (⨆ n, G i n) _ _ (fun ω ↦ inferInstance)
    (Set.image2 (· ×ˢ ·) 𝒜 {C : Set T | MeasurableSet C}) ?_ ?_ ?_ ?_
  · exact (generateFrom_eq_prod h𝒜gen MeasurableSpace.generateFrom_measurableSet
      ⟨fun _ ↦ Set.univ, fun _ ↦ h𝒜univ, Set.iUnion_const _⟩ isCountablySpanning_measurableSet).symm
  · exact h𝒜pi.prod MeasurableSpace.isPiSystem_measurableSet
  · rintro _ ⟨A, hA, C, hC, rfl⟩
    exact hbase A hA C hC
  · have := hbase Set.univ h𝒜univ Set.univ MeasurableSet.univ
    rwa [Set.univ_prod_univ] at this

/-- For a random measure on `S × T` with independent `S`-increments, the restrictions to the sets
`B_i × T` are independent, for every family of disjoint measurable sets `B_i`, bounded or not. The
family may be infinite. -/
theorem iIndepFun_restrict_of_hasIndepMarkedMasses {Ω S T ι : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
    [Bornology T] [LocalizedSpace T] {ξ : Ω → Measure (S × T)} (hξ : IsRandomMeasure ξ P)
    (h : HasIndepMarkedMasses ξ P) {B : ι → Set S} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun i ω ↦ (ξ ω).restrict (B i ×ˢ Set.univ)) P := by
  classical
  rw [iIndepFun_iff_finset]
  intro s
  let B' : s → Set S := fun i ↦ B i
  have hB' : ∀ i, MeasurableSet (B' i) := fun i ↦ hB i
  have hd' : Pairwise (Function.onFun Disjoint B') := fun i j hij ↦ hd (Subtype.coe_injective.ne hij)
  change iIndepFun (fun (i : s) ω ↦ (ξ ω).restrict (B' i ×ˢ Set.univ)) P
  -- a version that is finite on bounded sets everywhere
  let N : Set (Measure (S × T)) := {μ | μ.IsBoundedlyFinite}
  have hN : MeasurableSet N := BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
  let ζ : Ω → Measure (S × T) := fun ω ↦ if ξ ω ∈ N then ξ ω else 0
  have hζm : Measurable ζ := Measurable.ite (hξ.measurable hN) hξ.measurable measurable_const
  have hζbf : ∀ ω, (ζ ω).IsBoundedlyFinite := by
    intro ω
    by_cases hω : ξ ω ∈ N
    · simp only [ζ, hω, ite_true]
      exact hω
    · simp only [ζ, hω, ite_false]
      infer_instance
  have hζξ : ζ =ᵐ[P] ξ := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    exact ite_eq_left hω
  refine (iIndepFun_congr (f := fun (i : s) ω ↦ (ζ ω).restrict (B' i ×ˢ Set.univ)) fun i ↦ ?_).1 ?_
  · filter_upwards [hζξ] with ω hω
    rw [hω]
  let R : ℕ → Set (S × T) := fun k ↦ LocalizedSpace.seq S k ×ˢ LocalizedSpace.seq T k
  have hRm : ∀ k, MeasurableSet (R k) := fun k ↦
    (LocalizedSpace.measurableSet_seq k).prod (LocalizedSpace.measurableSet_seq k)
  have hRb : ∀ k, Bornology.IsBounded (R k) := fun k ↦
    (LocalizedSpace.isBounded_seq k).prod (LocalizedSpace.isBounded_seq k)
  have hRmono : Monotone R := fun a b hab ↦
    Set.prod_mono (LocalizedSpace.monotone_seq hab) (LocalizedSpace.monotone_seq hab)
  have hRU : ⋃ k, R k = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (LocalizedSpace.iUnion_seq (S := S) ▸ Set.mem_univ x.1)
    obtain ⟨b, hb⟩ := Set.mem_iUnion.1 (LocalizedSpace.iUnion_seq (S := T) ▸ Set.mem_univ x.2)
    exact Set.mem_iUnion.2 ⟨max a b, LocalizedSpace.monotone_seq (le_max_left _ _) ha,
      LocalizedSpace.monotone_seq (le_max_right _ _) hb⟩
  let X : s → ℕ → Ω → Measure (S × T) := fun i k ω ↦ ((ζ ω).restrict (R k)).restrict (B' i ×ˢ Set.univ)
  have hXapp : ∀ i k ω (E : Set (S × T)), MeasurableSet E →
      X i k ω E = ζ ω (E ∩ (B' i ×ˢ Set.univ) ∩ R k) := by
    intro i k ω E hE
    have hBi : MeasurableSet (B' i ×ˢ (Set.univ : Set T)) := (hB' i).prod MeasurableSet.univ
    simp only [X]
    rw [Measure.restrict_apply hE, Measure.restrict_apply (hE.inter hBi)]
  have hXm : ∀ i k, Measurable (X i k) := fun i k ↦
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure ((hB' i).prod MeasurableSet.univ)).comp
      ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hRm k)).comp hζm)
  let G : s → ℕ → MeasurableSpace Ω := fun i k ↦ MeasurableSpace.comap (X i k) inferInstance
  have hGmono : ∀ i, Monotone (G i) := by
    intro i a b hab
    have h1 : X i a = (fun μ : Measure (S × T) ↦ μ.restrict (R a)) ∘ X i b := by
      funext ω
      refine Measure.ext fun E hE ↦ ?_
      change X i a ω E = (X i b ω).restrict (R a) E
      rw [hXapp i a ω E hE, Measure.restrict_apply (μ := X i b ω) hE,
        hXapp i b ω _ (hE.inter (hRm a))]
      congr 1
      ext x
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨⟨h1, h3⟩, h2⟩, hRmono hab h3⟩
      · rintro ⟨⟨⟨h1, h3⟩, h2⟩, _⟩
        exact ⟨⟨h1, h2⟩, h3⟩
    have h2 : Measurable[G i b] (X i a) := by
      rw [h1]
      exact (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hRm a)).comp (comap_measurable _)
    exact h2.comap_le
  have hGind : ∀ k, iIndep (fun i ↦ G i k) P := by
    intro k
    have : iIndepFun (fun i ω ↦ X i k ω) P := by
      refine iIndepFun_restrict_of_isFiniteMeasure
        ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hRm k)).comp hζm) (fun ω ↦ ⟨?_⟩) ?_ hB' hd'
      · simp only [Function.comp]
        rw [Measure.restrict_apply_univ]
        exact (hζbf ω).measure_lt_top_of_isBounded (hRb k)
      · intro n A hA hAd
        have h1 := h n (fun i ↦ A i ∩ LocalizedSpace.seq S k)
          (fun i ↦ (hA i).inter (LocalizedSpace.measurableSet_seq k))
          (fun i ↦ (LocalizedSpace.isBounded_seq k).subset Set.inter_subset_right)
          (fun i j hij ↦ (hAd hij).mono Set.inter_subset_left Set.inter_subset_left)
        have h2 := h1.comp (fun _ (ν : Measure T) ↦ ν.restrict (LocalizedSpace.seq T k))
          (fun _ ↦ Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (LocalizedSpace.measurableSet_seq k))
        refine (iIndepFun_congr fun i ↦ ?_).1 h2
        filter_upwards [hζξ] with ω hω
        refine Measure.ext fun C hC ↦ ?_
        simp only [Function.comp]
        rw [hω, Measure.restrict_apply hC, marksOver_apply _
          ((hA i).inter (LocalizedSpace.measurableSet_seq k))
          (hC.inter (LocalizedSpace.measurableSet_seq k)), marksOver_apply _ (hA i) hC,
          Measure.restrict_apply ((hA i).prod hC), Set.prod_inter_prod]
    rwa [iIndepFun_iff_iIndep] at this
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le
    (iIndep_iSup_nat_of_monotone hGmono (fun i k ↦ (hXm i k).comap_le) hGind) fun i ↦ ?_
  rw [← measurable_iff_comap_le]
  refine @Measure.measurable_of_measurable_coe _ _ _ (⨆ k, G i k) _ fun E hE ↦ ?_
  have h1 : (fun ω ↦ (ζ ω).restrict (B' i ×ˢ Set.univ) E) = fun ω ↦ ⨆ k, X i k ω E := by
    funext ω
    simp only [hXapp _ _ _ _ hE]
    rw [Measure.restrict_apply hE, ← Monotone.measure_iUnion, ← Set.inter_iUnion, hRU, Set.inter_univ]
    exact fun a b hab ↦ Set.inter_subset_inter_right _ (hRmono hab)
  rw [h1]
  refine measurable_iSup_ennreal fun k ↦ ?_
  have h2 : Measurable[⨆ k, G i k] (X i k) :=
    (comap_measurable (X i k)).mono (le_iSup (G i) k) le_rfl
  exact (Measure.measurable_coe hE).comp h2

/-! ### Simple point processes with independent masses and without fixed atoms -/

section IndepMasses

private lemma expNeg_injective : Function.Injective ENNReal.expNeg := fun x y h ↦ by
  rw [← negLog_expNeg_and_expNeg_negLog.1 x, h, negLog_expNeg_and_expNeg_negLog.1 y]

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] {ξ : Ω → Measure S}

private lemma tendsto_integral_expNeg_iUnion (hξ : Measurable ξ) {A : ℕ → Set S}
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) :
    Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (ξ ω (A n)) ∂P) atTop
      (𝓝 (∫ ω, ENNReal.expNeg (ξ ω (⋃ n, A n)) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_) (integrable_const 1)
    (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · exact (continuous_expNeg.measurable.comp
      ((Measure.measurable_coe (hA n)).comp hξ)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  · exact (continuous_expNeg.tendsto _).comp (tendsto_measure_iUnion_atTop hmono)

private lemma integral_expNeg_mem_Icc (hξ : Measurable ξ) {A : Set S} (hA : MeasurableSet A) :
    ∫ ω, ENNReal.expNeg (ξ ω A) ∂P ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun ω ↦ expNeg_nonneg _, ?_⟩
  calc ∫ ω, ENNReal.expNeg (ξ ω A) ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
        integral_mono (integrable_expNeg_comp ((Measure.measurable_coe hA).comp hξ))
          (integrable_const 1) fun ω ↦ expNeg_le_one _
    _ = 1 := by simp

private lemma integral_expNeg_ne_zero (hξ : Measurable ξ) {A : Set S} (hA : MeasurableSet A)
    (hfin : ∀ᵐ ω ∂P, ξ ω A < ∞) : ∫ ω, ENNReal.expNeg (ξ ω A) ∂P ≠ 0 := by
  intro h
  have hint : Integrable (fun ω ↦ ENNReal.expNeg (ξ ω A)) P :=
    integrable_expNeg_comp ((Measure.measurable_coe hA).comp hξ)
  rw [integral_eq_zero_iff_of_nonneg (fun ω ↦ expNeg_nonneg _) hint] at h
  have h2 : ∀ᵐ ω ∂P, False := by
    filter_upwards [h, hfin] with ω hω hf
    exact hf.ne (expNeg_injective (hω.trans ENNReal.expNeg_top.symm))
  exact h2.exists.choose_spec

/-- With independent masses, `E e^{-ξ B}` is multiplicative on disjoint sets, bounded or not. -/
private lemma integral_expNeg_union [Bornology S] [LocalizedSpace S] (hξ : Measurable ξ)
    (h : HasIndepMasses ξ P) {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) : ∫ ω, ENNReal.expNeg (ξ ω (A ∪ B)) ∂P =
      (∫ ω, ENNReal.expNeg (ξ ω A) ∂P) * ∫ ω, ENNReal.expNeg (ξ ω B) ∂P := by
  let K : ℕ → Set S := LocalizedSpace.seq S
  have hK : ∀ k, MeasurableSet (K k) := LocalizedSpace.measurableSet_seq
  have hKb : ∀ k, Bornology.IsBounded (K k) := LocalizedSpace.isBounded_seq
  have hKmono : ∀ C : Set S, Monotone fun k ↦ C ∩ K k := fun C a b hab ↦
    Set.inter_subset_inter_right _ (LocalizedSpace.monotone_seq hab)
  have hKU : ∀ C : Set S, ⋃ k, C ∩ K k = C := fun C ↦ by
    rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
  have hlim : ∀ C : Set S, MeasurableSet C → Tendsto (fun k ↦ ∫ ω, ENNReal.expNeg (ξ ω (C ∩ K k)) ∂P)
      atTop (𝓝 (∫ ω, ENNReal.expNeg (ξ ω C) ∂P)) := fun C hC ↦ by
    have := tendsto_integral_expNeg_iUnion (P := P) hξ (fun k ↦ hC.inter (hK k)) (hKmono C)
    rwa [hKU C] at this
  have hk : ∀ k, ∫ ω, ENNReal.expNeg (ξ ω ((A ∪ B) ∩ K k)) ∂P =
      (∫ ω, ENNReal.expNeg (ξ ω (A ∩ K k)) ∂P) * ∫ ω, ENNReal.expNeg (ξ ω (B ∩ K k)) ∂P := by
    intro k
    have hd : Disjoint (A ∩ K k) (B ∩ K k) := hAB.mono Set.inter_subset_left Set.inter_subset_left
    have hind := h 2 ![A ∩ K k, B ∩ K k]
      (by intro i; fin_cases i; exacts [hA.inter (hK k), hB.inter (hK k)])
      (by intro i; fin_cases i
          exacts [(hKb k).subset Set.inter_subset_right, (hKb k).subset Set.inter_subset_right])
      (by intro i j hij
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hd
          · exact hd.symm
          · exact absurd rfl hij)
    have h01 := hind.indepFun (i := 0) (j := 1) (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    rw [← h01.integral_fun_comp_mul_comp
      ((Measure.measurable_coe (hA.inter (hK k))).comp hξ).aemeasurable
      ((Measure.measurable_coe (hB.inter (hK k))).comp hξ).aemeasurable
      continuous_expNeg.measurable.aestronglyMeasurable
      continuous_expNeg.measurable.aestronglyMeasurable]
    congr with ω
    rw [Set.union_inter_distrib_right, measure_union hd (hB.inter (hK k)), ENNReal.expNeg_add]
  refine tendsto_nhds_unique (hlim _ (hA.union hB)) ?_
  simp only [hk]
  exact (hlim A hA).mul (hlim B hB)

/-- With independent masses, there is a measure `ρ` with `e^{-ρ B} = E e^{-ξ B}` for all measurable
sets `B`. -/
private lemma exists_measure_expNeg_eq [Bornology S] [LocalizedSpace S] (hξ : Measurable ξ)
    (h : HasIndepMasses ξ P) : ∃ ρ : Measure S, ∀ B, MeasurableSet B →
      ENNReal.expNeg (ρ B) = ∫ ω, ENNReal.expNeg (ξ ω B) ∂P := by
  let φ : Set S → ℝ := fun B ↦ ∫ ω, ENNReal.expNeg (ξ ω B) ∂P
  have hφ : ∀ B, MeasurableSet B → ENNReal.expNeg (ENNReal.negLog (φ B)) = φ B := fun B hB ↦
    negLog_expNeg_and_expNeg_negLog.2 _ (integral_expNeg_mem_Icc hξ hB)
  have h0 : φ ∅ = 1 := by simp [φ, expNeg_zero]
  have hneg0 : ENNReal.negLog (φ ∅) = 0 :=
    expNeg_injective ((hφ ∅ MeasurableSet.empty).trans (h0.trans expNeg_zero.symm))
  refine ⟨Measure.ofMeasurable (fun B _ ↦ ENNReal.negLog (φ B)) hneg0 fun f hf hd ↦ ?_, fun B hB ↦ ?_⟩
  · apply expNeg_injective
    rw [hφ _ (MeasurableSet.iUnion hf)]
    let U : ℕ → Set S := fun n ↦ ⋃ i ∈ Finset.range n, f i
    have hUm : ∀ n, MeasurableSet (U n) := fun n ↦ Finset.measurableSet_biUnion _ fun i _ ↦ hf i
    have hUmono : Monotone U := fun a b hab ↦
      Set.biUnion_subset_biUnion_left fun i hi ↦ Finset.range_mono hab hi
    have hUU : ⋃ n, U n = ⋃ i, f i := by
      ext x
      simp only [U, Set.mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨_, i, _, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hx⟩⟩
    have hφU : ∀ n, φ (U n) = ENNReal.expNeg (∑ i ∈ Finset.range n, ENNReal.negLog (φ (f i))) := by
      intro n
      induction n with
      | zero => simpa [U, expNeg_zero] using h0
      | succ n ih =>
        have h1 : U (n + 1) = U n ∪ f n := by
          simp only [U, Finset.range_add_one, Finset.set_biUnion_insert]
          exact Set.union_comm _ _
        have h2 : Disjoint (U n) (f n) := by
          simp only [U, Set.disjoint_iUnion_left]
          exact fun i hi ↦ hd (Finset.mem_range.1 hi).ne
        rw [Finset.sum_range_succ, ENNReal.expNeg_add, hφ _ (hf n), ← ih, h1]
        exact integral_expNeg_union hξ h (hUm n) (hf n) h2
    have hl1 : Tendsto (fun n ↦ φ (U n)) atTop (𝓝 (φ (⋃ i, f i))) := by
      rw [← hUU]
      exact tendsto_integral_expNeg_iUnion hξ hUm hUmono
    have hl2 : Tendsto (fun n ↦ φ (U n)) atTop
        (𝓝 (ENNReal.expNeg (∑' i, ENNReal.negLog (φ (f i))))) := by
      simp only [hφU]
      exact (continuous_expNeg.tendsto _).comp ENNReal.summable.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique hl1 hl2
  · rw [Measure.ofMeasurable_apply _ hB]
    exact hφ B hB

/-- The Laplace transform at `1` of the mass of a set, for a Poisson process. -/
private lemma integral_expNeg_of_isPoissonProcess {μ : Measure S} (hξ : IsPoissonProcess ξ μ P)
    {B : Set S} (hB : MeasurableSet B) : ∫ ω, ENNReal.expNeg (ξ ω B) ∂P =
      ENNReal.expNeg (ENNReal.oneSubExpNeg 1 * μ B) := by
  have hf : Measurable (B.indicator fun _ ↦ (1 : ℝ≥0∞)) := measurable_const.indicator hB
  have h := lintegral_oneSubExpNeg_poisson hξ hf
  have h1 : ∀ s, ENNReal.oneSubExpNeg (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) s) =
      B.indicator (fun _ ↦ ENNReal.oneSubExpNeg 1) s := by
    intro s
    by_cases hs : s ∈ B
    · simp [hs]
    · simp [hs, oneSubExpNeg_eq_ofReal, expNeg_zero]
  simp only [h1, lintegral_indicator_const hB, one_mul, oneSubExpNeg_eq_ofReal (_ : ℝ≥0∞)] at h
  have hint : Integrable (fun ω ↦ ENNReal.expNeg (ξ ω B)) P :=
    integrable_expNeg_comp ((Measure.measurable_coe hB).comp hξ.measurable)
  have hint' : Integrable (fun ω ↦ 1 - ENNReal.expNeg (ξ ω B)) P := (integrable_const 1).sub hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint'
    (ae_of_all _ fun ω ↦ sub_nonneg.2 (expNeg_le_one _)), integral_sub (integrable_const 1) hint,
    ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.2 (by simpa using
      (integral_expNeg_mem_Icc (P := P) hξ.measurable hB).2)) (sub_nonneg.2 (expNeg_le_one _))] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  rw [oneSubExpNeg_eq_ofReal 1]
  linarith

/-- Step for `hasIndepMarkedMasses_iff_isExtendedPoissonProcess`: an almost surely simple point
process with independent masses and without fixed atoms is a Poisson process. The intensity is
`E ξ`, and it is finite on bounded sets. -/
theorem isPoissonProcess_of_hasIndepMasses [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    (hξ : IsPointProcess ξ P) (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (h : HasIndepMasses ξ P)
    (h0 : ∀ s, P.bind ξ {s} = 0) :
    (P.bind ξ).IsBoundedlyFinite ∧ IsPoissonProcess ξ (P.bind ξ) P := by
  obtain ⟨ρ, hρ⟩ := exists_measure_expNeg_eq hξ.measurable h
  have hC := (isDissectingRing_isBounded_and_supClosure (S := S)).1
  let c : ℝ≥0∞ := ENNReal.oneSubExpNeg 1
  have hc : c = ENNReal.ofReal (1 - Real.exp (-1)) := by
    have := oneSubExpNeg_spec.1 1
    simpa [c] using this
  have hcpos : c ≠ 0 := by
    rw [hc]
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hctop : c ≠ ∞ := hc ▸ ENNReal.ofReal_ne_top
  have hρbf : ρ.IsBoundedlyFinite := by
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro B hB hBb
    rw [lt_top_iff_ne_top]
    intro htop
    have h1 := hρ B hB
    rw [htop, ENNReal.expNeg_top] at h1
    refine integral_expNeg_ne_zero hξ.measurable hB ?_ h1.symm
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hbf
    exact hbf.measure_lt_top_of_isBounded hBb
  let μ : Measure S := c⁻¹ • ρ
  have hμapp : ∀ B, μ B = c⁻¹ * ρ B := fun B ↦ by simp [μ]
  have hμbf : μ.IsBoundedlyFinite := ⟨fun B hB ↦ by
    rw [hμapp]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hcpos))
      (hρbf.measure_lt_top_of_isBounded hB)⟩
  have hμ0 : NullSingletonClass μ := ⟨fun s ↦ by
    have h1 : ∀ᵐ ω ∂P, ξ ω {s} = 0 := by
      have h2 := h0 s
      rw [Measure.bind_apply (measurableSet_singleton s) hξ.measurable.aemeasurable] at h2
      exact (lintegral_eq_zero_iff (f := fun ω ↦ ξ ω {s})
        ((Measure.measurable_coe (measurableSet_singleton s)).comp hξ.measurable)).1 h2
    have h3 : ENNReal.expNeg (ρ {s}) = ENNReal.expNeg 0 := by
      rw [hρ _ (measurableSet_singleton s), integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (by
        filter_upwards [h1] with ω hω
        rw [hω, expNeg_zero]), expNeg_zero]
      simp
    rw [hμapp, expNeg_injective h3, mul_zero]⟩
  have hPK := (isPoissonKernel_poissonKernel (S := S)).1
  let Q : Measure (Measure S) := poissonKernel S μ
  have hQ : IsProbabilityMeasure Q := hPK.isMarkovKernel.isProbabilityMeasure μ
  have hη : IsPoissonProcess (fun ν : Measure S ↦ ν) μ Q := hPK.isPoissonProcess μ hμbf
  have hηs : ∀ᵐ ν ∂Q, ν.IsSimplePointMeasure := by
    rw [ae_isSimplePointMeasure_iff_of_isCoxProcess (P := Q) (isCoxProcess_const_iff.2 hη)]
    exact Eventually.of_forall fun _ ↦ hμ0
  have hid : IdentDistrib ξ (fun ν : Measure S ↦ ν) P Q := by
    refine (identDistrib_iff_integral_expNeg_of_simple hC hξ hs
      (isPointProcess_of_isPoissonProcess hη) hηs one_pos).2 fun U hU ↦ ?_
    have hUm : MeasurableSet U := hU.1
    simp only [ENNReal.coe_one, one_mul]
    rw [integral_expNeg_of_isPoissonProcess hη hUm, ← hρ U hUm, hμapp, ← mul_assoc,
      ENNReal.mul_inv_cancel hcpos hctop, one_mul]
  have hP : IsPoissonProcess ξ μ P :=
    Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib hξ.measurable hid hη
  have h12 := (isPoissonProcess_tfae_hasPoissonLaw hξ.toIsRandomMeasure h0 hC).out 1 2
  exact h12.1 ⟨μ, hμbf, hP⟩

end IndepMasses

/-! ### Marked point processes: from independent increments to extended Poisson processes -/

section Marked

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
  {ξ : Ω → Measure (S × T)}

/-- Step for `hasIndepMarkedMasses_iff_isExtendedPoissonProcess`: a marked point process on `S × T`
with independent `S`-increments and without fixed sites is a Poisson process. The intensity is
`E ξ`, and it is finite on bounded sets. -/
theorem isPoissonProcess_of_hasIndepMarkedMasses (hξ : IsMarkedPointProcess ξ P)
    (h : HasIndepMarkedMasses ξ P) (h0 : ∀ s, P.bind ξ ({s} ×ˢ Set.univ) = 0) :
    (P.bind ξ).IsBoundedlyFinite ∧ IsPoissonProcess ξ (P.bind ξ) P := by
  have hC := (isDissectingRing_isBounded_and_supClosure (S := S × T)).1
  have h0' : ∀ x, P.bind ξ {x} = 0 := fun x ↦
    measure_mono_null (t := {x.1} ×ˢ Set.univ) (by simp) (h0 x.1)
  have h23 := (isPoissonProcess_tfae_hasPoissonLaw hξ.toIsRandomMeasure h0' hC).out 2 3
  refine h23.2 fun U hU ↦ ?_
  have hUm : MeasurableSet U := hU.1
  have hUb : Bornology.IsBounded U := hU.2
  let η : Ω → Measure S := fun ω ↦ ((ξ ω).restrict U).map Prod.fst
  have hcyl : ∀ A : Set S, MeasurableSet A → MeasurableSet (A ×ˢ (Set.univ : Set T)) := fun A hA ↦
    hA.prod MeasurableSet.univ
  have hηapp : ∀ ω A, MeasurableSet A → η ω A = ξ ω (U ∩ A ×ˢ Set.univ) := by
    intro ω A hA
    simp only [η]
    rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA), Set.inter_comm]
    congr 2
    ext x
    simp
  have hηm : Measurable η := (Measure.measurable_map _ measurable_fst).comp
    ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hUm).comp hξ.measurable)
  have hηpt : ∀ᵐ ω ∂P, ∀ A, MeasurableSet A → ∃ n : ℕ, η ω A = n := by
    filter_upwards [hξ.ae_isPointMeasure] with ω hω A hA
    rw [hηapp ω A hA]
    exact hω _ (hUm.inter (hcyl A hA)) (hUb.subset Set.inter_subset_left)
  have hη : IsPointProcess η P :=
    { measurable := hηm
      ae_isBoundedlyFinite := by
        filter_upwards [hηpt] with ω hω
        obtain ⟨n, hn⟩ := hω Set.univ MeasurableSet.univ
        exact ⟨fun B _ ↦ (measure_mono (Set.subset_univ B)).trans_lt
          (hn ▸ ENNReal.natCast_lt_top n)⟩
      ae_isPointMeasure := by
        filter_upwards [hηpt] with ω hω
        exact fun A hA _ ↦ hω A hA }
  have hηs : ∀ᵐ ω ∂P, (η ω).IsSimplePointMeasure := by
    filter_upwards [hηpt, hξ.ae_le_one] with ω hω h1
    refine ⟨fun A hA _ ↦ hω A hA, fun s ↦ ?_⟩
    obtain ⟨n, hn⟩ := hω {s} (measurableSet_singleton s)
    have hle : (n : ℝ≥0∞) ≤ 1 := by
      rw [← hn, hηapp ω _ (measurableSet_singleton s)]
      exact (measure_mono Set.inter_subset_right).trans (h1 s)
    have hn1 : n ≤ 1 := by exact_mod_cast hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn1 with h2 | h2
    · exact Or.inl (by simp [hn, h2])
    · exact Or.inr (by simp [hn, h2])
  have hηind : HasIndepMasses η P := by
    intro n B hB _ hd
    have h1 := (iIndepFun_restrict_of_hasIndepMarkedMasses hξ.toIsRandomMeasure h hB hd).comp
      (fun _ (ν : Measure (S × T)) ↦ ν U) (fun _ ↦ Measure.measurable_coe hUm)
    refine (iIndepFun_congr fun i ↦ ae_of_all _ fun ω ↦ ?_).1 h1
    simp only [Function.comp]
    rw [Measure.restrict_apply hUm, hηapp ω _ (hB i)]
  have hη0 : ∀ s, P.bind η {s} = 0 := by
    intro s
    have hs := measurableSet_singleton s
    have h1 := h0 s
    rw [Measure.bind_apply (hcyl _ hs) hξ.measurable.aemeasurable] at h1
    rw [Measure.bind_apply hs hηm.aemeasurable]
    refine le_antisymm (le_trans (lintegral_mono fun ω ↦ ?_) h1.le) bot_le
    rw [hηapp ω _ hs]
    exact measure_mono Set.inter_subset_right
  obtain ⟨hbf, hP⟩ := isPoissonProcess_of_hasIndepMasses hη hηs hηind hη0
  obtain ⟨k, hk⟩ := LocalizedSpace.exists_subset_seq hUb.image_fst
  have hKm := LocalizedSpace.measurableSet_seq (S := S) k
  refine ⟨(P.bind η (LocalizedSpace.seq S k)).toNNReal, ?_⟩
  have hlaw := hP.hasLaw_apply _ hKm
    (hbf.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq k)).ne
  have h1 : (fun ω ↦ ξ ω U) = fun ω ↦ η ω (LocalizedSpace.seq S k) := by
    funext ω
    have hsub : U ⊆ LocalizedSpace.seq S k ×ˢ (Set.univ : Set T) := fun x hx ↦
      ⟨hk ⟨x, hx, rfl⟩, trivial⟩
    rw [hηapp ω _ hKm, Set.inter_eq_left.2 hsub]
  rw [h1]
  exact hlaw

omit [IsProbabilityMeasure P] [StandardBorelSpace S] [LocalizedSpace S] [StandardBorelSpace T]
  [LocalizedSpace T] in
/-- The restriction of a marked point process to a measurable set of sites is a marked point
process. -/
private lemma isMarkedPointProcess_restrict (hξ : IsMarkedPointProcess ξ P) {A : Set S}
    (hA : MeasurableSet A) : IsMarkedPointProcess (fun ω ↦ (ξ ω).restrict (A ×ˢ Set.univ)) P where
  measurable := (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hA.prod MeasurableSet.univ)).comp hξ.measurable
  ae_isBoundedlyFinite := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    infer_instance
  ae_isPointMeasure := by
    filter_upwards [hξ.ae_isPointMeasure] with ω hω B hB hBb
    rw [Measure.restrict_apply hB]
    exact hω _ (hB.inter (hA.prod MeasurableSet.univ)) (hBb.subset Set.inter_subset_left)
  ae_le_one := by
    filter_upwards [hξ.ae_le_one] with ω hω s
    exact (Measure.restrict_le_self _).trans (hω s)

omit [IsProbabilityMeasure P] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  [StandardBorelSpace T] [Bornology T] [LocalizedSpace T] in
/-- The marks over `B` of the restriction to `A × T` are the marks over `B ∩ A`. -/
lemma marksOver_restrict_prod_univ (μ : Measure (S × T)) {A B : Set S} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    (μ.restrict (A ×ˢ Set.univ)).marksOver B = μ.marksOver (B ∩ A) := by
  refine Measure.ext fun C hC ↦ ?_
  rw [marksOver_apply _ hB hC, marksOver_apply _ (hB.inter hA) hC, Measure.restrict_apply (hB.prod hC),
    Set.prod_inter_prod, Set.inter_univ]

omit [Bornology S] [LocalizedSpace S] in
/-- The complement of a countable set `D` and the points of `D` are measurable. -/
private lemma measurableSet_part {D : Set S} (hD : D.Countable) (o : Option D) :
    MeasurableSet (o.elim Dᶜ fun s ↦ {s.1}) := by
  cases o with
  | none => exact hD.measurableSet.compl
  | some s => exact measurableSet_singleton _

omit [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] in
private lemma pairwise_disjoint_part (D : Set S) :
    Pairwise (Function.onFun Disjoint fun o : Option D ↦ o.elim Dᶜ fun s ↦ {s.1}) := by
  intro a b hab
  cases a with
  | none => cases b with
    | none => exact absurd rfl hab
    | some t => exact Set.disjoint_singleton_right.2 fun h ↦ h t.2
  | some s => cases b with
    | none => exact Set.disjoint_singleton_left.2 fun h ↦ h s.2
    | some t => exact Set.disjoint_singleton.2 fun h ↦ hab (congrArg some (Subtype.ext h))

/-- Step for `hasIndepMarkedMasses_iff_isExtendedPoissonProcess`: the direct part. -/
private lemma isExtendedPoissonProcess_of_hasIndepMarkedMasses (hξ : IsMarkedPointProcess ξ P)
    (h : HasIndepMarkedMasses ξ P) : IsExtendedPoissonProcess ξ P := by
  have hD : (P.bind ξ).fixedSites.Countable := countable_fixedSites hξ.toIsRandomMeasure
  have hDc : MeasurableSet (P.bind ξ).fixedSitesᶜ := hD.measurableSet.compl
  refine ⟨hξ, ?_, ?_⟩
  · rw [restrict_bind_eq_bind_restrict hξ.measurable (hDc.prod MeasurableSet.univ)]
    refine (isPoissonProcess_of_hasIndepMarkedMasses (isMarkedPointProcess_restrict hξ hDc) ?_ ?_).2
    · intro n B hB hBb hd
      simp only [marksOver_restrict_prod_univ _ hDc (hB _)]
      exact h n (fun i ↦ B i ∩ (P.bind ξ).fixedSitesᶜ) (fun i ↦ (hB i).inter hDc)
        (fun i ↦ (hBb i).subset Set.inter_subset_left)
        fun i j hij ↦ (hd hij).mono Set.inter_subset_left Set.inter_subset_left
    · intro s
      rw [← restrict_bind_eq_bind_restrict hξ.measurable (hDc.prod MeasurableSet.univ),
        Measure.restrict_apply ((measurableSet_singleton s).prod MeasurableSet.univ)]
      by_cases hs : s ∈ (P.bind ξ).fixedSites
      · have h1 : ({s} ×ˢ Set.univ ∩ (P.bind ξ).fixedSitesᶜ ×ˢ Set.univ : Set (S × T)) = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
            Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
          exact fun hx ↦ hx ▸ hs
        rw [h1, measure_empty]
      · have h1 : P.bind ξ ({s} ×ˢ Set.univ) = 0 := by
          by_contra hne
          exact hs (pos_iff_ne_zero.2 hne)
        exact measure_mono_null Set.inter_subset_left h1
  · exact iIndepFun_restrict_of_hasIndepMarkedMasses hξ.toIsRandomMeasure h (measurableSet_part hD)
      (pairwise_disjoint_part _)

/-! ### From extended Poisson processes to independent increments -/

omit [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] in
/-- Variables of which all but at most one are constant are independent. -/
private lemma iIndepFun_of_forall_ne_const {ι β : Type*} [MeasurableSpace β] {f : ι → Ω → β}
    (hf : ∀ i j, i ≠ j → (∃ c, f i = fun _ ↦ c) ∨ ∃ c, f j = fun _ ↦ c) : iIndepFun f P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s A _
  have htriv : ∀ i, (∃ c, f i = fun _ ↦ c) → f i ⁻¹' A i = ∅ ∨ f i ⁻¹' A i = Set.univ := by
    rintro i ⟨c, hc⟩
    by_cases hcA : c ∈ A i
    · exact Or.inr (by rw [hc, Set.preimage_const_of_mem hcA])
    · exact Or.inl (by rw [hc, Set.preimage_const_of_notMem hcA])
  by_cases he : ∃ i ∈ s, f i ⁻¹' A i = ∅
  · obtain ⟨i, hi, hiA⟩ := he
    rw [Finset.prod_eq_zero hi (by rw [hiA, measure_empty])]
    exact measure_mono_null (Set.biInter_subset_of_mem hi) (by rw [hiA, measure_empty])
  · by_cases hu : ∀ i ∈ s, f i ⁻¹' A i = Set.univ
    · rw [Set.iInter₂_congr hu, Finset.prod_congr rfl fun i hi ↦ by rw [hu i hi]]
      simp
    · push Not at hu
      obtain ⟨i, hi, hiA⟩ := hu
      have hother : ∀ j ∈ s, j ≠ i → f j ⁻¹' A j = Set.univ := by
        intro j hj hji
        rcases hf i j hji.symm with h1 | h1
        · rcases htriv i h1 with h2 | h2
          · exact absurd ⟨i, hi, h2⟩ he
          · exact absurd h2 hiA
        · rcases htriv j h1 with h2 | h2
          · exact absurd ⟨j, hj, h2⟩ he
          · exact h2
      rw [Finset.prod_eq_single_of_mem i hi fun j hj hji ↦ by rw [hother j hj hji, measure_univ]]
      congr 1
      refine Set.Subset.antisymm (Set.biInter_subset_of_mem hi) (Set.subset_iInter₂ fun j hj ↦ ?_)
      by_cases hji : j = i
      · rw [hji]
      · rw [hother j hj hji]
        exact Set.subset_univ _

omit [IsProbabilityMeasure P] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  [StandardBorelSpace T] [Bornology T] [LocalizedSpace T] in
/-- The map that takes a measure on `S × T` to its marks over a measurable set is measurable. -/
lemma measurable_marksOver_of_measurableSet {B : Set S} (hB : MeasurableSet B) :
    Measurable fun μ : Measure (S × T) ↦ μ.marksOver B := by
  refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
  simp only [marksOver_apply _ hB hC]
  exact Measure.measurable_coe (hB.prod hC)

omit [StandardBorelSpace T] in
/-- Step for `hasIndepMarkedMasses_iff_isExtendedPoissonProcess`: the converse part. -/
private lemma hasIndepMarkedMasses_of_isExtendedPoissonProcess (hξ : IsExtendedPoissonProcess ξ P) :
    HasIndepMarkedMasses ξ P := by
  classical
  intro n B hB hBb hd
  have hξm : Measurable ξ := hξ.isMarkedPointProcess.measurable
  let D : Set S := (P.bind ξ).fixedSites
  have hD : D.Countable := countable_fixedSites hξ.isMarkedPointProcess.toIsRandomMeasure
  have hDcount : Countable D := hD.to_subtype
  let A : Option D → Set S := fun o ↦ o.elim Dᶜ fun s ↦ {s.1}
  have hA : ∀ o, MeasurableSet (A o) := measurableSet_part hD
  have hAd : Pairwise (Function.onFun Disjoint A) := pairwise_disjoint_part D
  have hAU : ∀ s, ∃ o, s ∈ A o := by
    intro s
    by_cases hs : s ∈ D
    · exact ⟨some ⟨s, hs⟩, rfl⟩
    · exact ⟨none, hs⟩
  let X : Option D → Ω → Measure (S × T) := fun o ω ↦ (ξ ω).restrict (A o ×ˢ Set.univ)
  have hX : iIndepFun X P := hξ.iIndepFun_parts
  have hXm : ∀ o, Measurable (X o) := fun o ↦
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure ((hA o).prod MeasurableSet.univ)).comp hξm
  let Z : Option D → Fin n → Ω → Measure T := fun o i ω ↦ (X o ω).marksOver (B i)
  have hZm : ∀ o i, Measurable (Z o i) := fun o i ↦
    (measurable_marksOver_of_measurableSet (hB i)).comp (hXm o)
  have hZ1 : iIndepFun (fun o ω ↦ (Z o · ω)) P :=
    hX.comp (fun _ (μ : Measure (S × T)) (i : Fin n) ↦ μ.marksOver (B i))
      fun _ ↦ measurable_pi_iff.2 fun i ↦ measurable_marksOver_of_measurableSet (hB i)
  have hZ2 : ∀ o, iIndepFun (Z o) P := by
    intro o
    cases o with
    | none =>
      have hP := hξ.isPoissonProcess_compl
      have hbf := isBoundedlyFinite_of_isPoissonProcess_of_ae_isBoundedlyFinite hP
        (isMarkedPointProcess_restrict hξ.isMarkedPointProcess (hA none)).ae_isBoundedlyFinite
      exact hasIndepMarkedMasses_of_isPoissonProcess hP n B hB hBb hd
    | some s =>
      have hzero : ∀ i, s.1 ∉ B i → ∃ c, Z (some s) i = fun _ ↦ c := by
        intro i hi
        refine ⟨0, funext fun ω ↦ ?_⟩
        have h1 : B i ∩ A (some s) = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          rintro hx (rfl : x = s.1)
          exact hi hx
        change ((ξ ω).restrict (A (some s) ×ˢ Set.univ)).marksOver (B i) = 0
        rw [marksOver_restrict_prod_univ _ (hA (some s)) (hB i), h1]
        simp [Measure.marksOver]
      refine iIndepFun_of_forall_ne_const fun i j hij ↦ ?_
      by_cases hi : s.1 ∈ B i
      · exact Or.inr (hzero j fun hj ↦ Set.disjoint_left.1 (hd hij) hi hj)
      · exact Or.inl (hzero i hi)
  have hZ : iIndepFun (fun p : Fin n × Option D ↦ Z p.2 p.1) P :=
    (iIndepFun_uncurry' hZm hZ1 hZ2).precomp (g := Prod.swap) Prod.swap_injective
  refine iIndepFun_group (Z := fun i o ↦ Z o i) hZ (fun i o ↦ hZm o i) fun i ↦ ?_
  let G : MeasurableSpace Ω := MeasurableSpace.comap (fun ω o ↦ Z o i ω) MeasurableSpace.pi
  have hGZ : ∀ o, Measurable[G] (Z o i) := fun o ↦
    (measurable_pi_apply o).comp (comap_measurable (fun ω o ↦ Z o i ω))
  refine @Measure.measurable_of_measurable_coe _ _ _ G _ fun C hC ↦ ?_
  have h1 : (fun ω ↦ (ξ ω).marksOver (B i) C) = fun ω ↦ ∑' o, Z o i ω C := by
    funext ω
    have h2 : ∀ o, Z o i ω C = ξ ω ((B i ∩ A o) ×ˢ C) := by
      intro o
      change ((ξ ω).restrict (A o ×ˢ Set.univ)).marksOver (B i) C = _
      rw [marksOver_restrict_prod_univ _ (hA o) (hB i), marksOver_apply _ ((hB i).inter (hA o)) hC]
    simp only [h2]
    rw [marksOver_apply _ (hB i) hC, ← measure_iUnion]
    · congr 1
      ext x
      simp only [Set.mem_prod, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨o, ho⟩ := hAU x.1
        exact ⟨o, ⟨h3, ho⟩, h4⟩
      · rintro ⟨o, ⟨h3, _⟩, h4⟩
        exact ⟨h3, h4⟩
    · exact fun o o' hoo ↦ Set.Disjoint.set_prod_left
        ((hAd hoo).mono Set.inter_subset_right Set.inter_subset_right) _ _
    · exact fun o ↦ ((hB i).inter (hA o)).prod hC
  rw [h1]
  exact measurable_tsum_ennreal fun o ↦ (Measure.measurable_coe hC).comp (hGZ o)

/-- [kallenberg2021], Theorem 15.10 (Bateman, Copeland and Regan, Itô, Kingman): a `T`-marked point
process on `S` has independent `S`-increments iff it is an extended Poisson process on `S × T`. -/
theorem hasIndepMarkedMasses_iff_isExtendedPoissonProcess {Ω S T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    [LocalizedSpace S] [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {ξ : Ω → Measure (S × T)} (hξ : IsMarkedPointProcess ξ P) :
    HasIndepMarkedMasses ξ P ↔ IsExtendedPoissonProcess ξ P :=
  ⟨isExtendedPoissonProcess_of_hasIndepMarkedMasses hξ,
    hasIndepMarkedMasses_of_isExtendedPoissonProcess⟩

end Marked

end Kallenberg.Internal.PointProcesses
