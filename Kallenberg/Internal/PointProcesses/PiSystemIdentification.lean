/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.DissectingRing
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.LaplaceUniqueness
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.VoidProbabilityUniqueness
public import Kallenberg.Internal.PointProcesses.SimplePointMeasureVersion
public import Kallenberg.Internal.PointProcesses.KernelTransformExistence
public import Kallenberg.Internal.PointProcesses.CoxProcessExtensions
public import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms
public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness
public import Kallenberg.Internal.PointProcesses.CoxProcessIntegrability
public import Kallenberg.Internal.PointProcesses.CoxThinningUniqueness
public import Kallenberg.Internal.PointProcesses.KernelTransformChecks
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Kallenberg.Internal.PointProcesses.CoxCountCharacterization
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.Internal.PointProcesses.RandomMeasureBasics

/-! Point measures on a dissecting ring are determined by their values on countable pi-systems,
yielding a criterion for identity in distribution of simple point processes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

private lemma exists_nat_tsum_natCast {k : ℕ → ℕ}
    (h : (∑' i, ((k i : ℕ) : ℝ≥0∞)) ≠ ∞) :
    ∃ n : ℕ, (∑' i, ((k i : ℕ) : ℝ≥0∞)) = n := by
  have hfin : {i : ℕ | 1 ≤ ((k i : ℕ) : ℝ≥0∞)}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top h one_ne_zero
  refine ⟨∑ i ∈ hfin.toFinset, k i, ?_⟩
  have hzero : ∀ i ∉ hfin.toFinset, ((k i : ℕ) : ℝ≥0∞) = 0 := by
    intro i hi
    have hnot : ¬ (1 ≤ ((k i : ℕ) : ℝ≥0∞)) := by
      have := (hfin.mem_toFinset.not).mp hi
      exact this
    have hk0 : k i = 0 := by
      by_contra hk
      exact hnot (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
    simp [hk0]
  rw [tsum_eq_sum hzero]
  norm_cast

private lemma isPointMeasure_of_piSystem_int
    {S : Type*} [MeasurableSpace S] [Bornology S]
    {T : ℕ → Set S} (hpi : IsPiSystem (Set.range T))
    (hgen : MeasurableSpace.generateFrom (Set.range T) = ‹MeasurableSpace S›)
    (hmeas : ∀ n, MeasurableSet (T n)) (hbdd : ∀ n, Bornology.IsBounded (T n))
    (hcover : ∀ B, MeasurableSet B → Bornology.IsBounded B → ∃ n, B ⊆ T n)
    {μ : Measure S} (hbf : μ.IsBoundedlyFinite)
    (hint : ∀ n, ∃ k : ℕ, μ (T n) = k) :
    μ.IsPointMeasure := by
  intro B hBm hBb
  obtain ⟨n0, hBsub⟩ := hcover B hBm hBb
  let U : Set S := T n0
  have hUmem : U ∈ Set.range T := ⟨n0, rfl⟩
  have hUm : MeasurableSet U := hmeas n0
  have hUb : Bornology.IsBounded U := hbdd n0
  have hUfin : μ U < ∞ := hbf.measure_lt_top_of_isBounded hUb
  obtain ⟨M, hMU⟩ := hint n0
  have hint_range : ∀ C ∈ Set.range T, ∃ k : ℕ, μ C = k := by
    rintro C ⟨n, rfl⟩
    exact hint n
  let trace : Set (Set U) := {A | ∃ C ∈ Set.range T, Subtype.val ⁻¹' C = A}
  have hpiTrace : IsPiSystem trace := by
    rintro A ⟨C, hC, rfl⟩ B' ⟨C', hC', rfl⟩ hne
    have hne' : (C ∩ C').Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x.1, hx.1, hx.2⟩
    refine ⟨C ∩ C', hpi C hC C' hC' hne', ?_⟩
    rw [Set.preimage_inter]
  have hgenTrace : (inferInstance : MeasurableSpace U) =
      MeasurableSpace.generateFrom trace := by
    change MeasurableSpace.comap (Subtype.val : U → S) (inferInstance : MeasurableSpace S) = _
    rw [← hgen, MeasurableSpace.comap_generateFrom]
    rfl
  have hInd : ∀ A : Set U, MeasurableSet A → ∃ k : ℕ, μ (Subtype.val '' A) = k := by
    refine MeasurableSpace.induction_on_inter (m := (inferInstance : MeasurableSpace U))
      (C := fun A _ => ∃ k : ℕ, μ (Subtype.val '' A) = k) hgenTrace hpiTrace ?_ ?_ ?_ ?_
    · exact ⟨0, by simp⟩
    · intro t ht
      rcases ht with ⟨C, hC, rfl⟩
      have himg : (Subtype.val : U → S) '' (Subtype.val ⁻¹' C) = C ∩ U := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨hx, x.property⟩
        · rintro ⟨hyC, hyU⟩
          exact ⟨⟨y, hyU⟩, hyC, rfl⟩
      rw [himg]
      by_cases hne : (C ∩ U).Nonempty
      · have hmem : C ∩ U ∈ Set.range T := hpi C hC U hUmem hne
        exact hint_range (C ∩ U) hmem
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
        exact ⟨0, by simp⟩
    · intro t htm ih
      rcases ih with ⟨k, hk⟩
      have himg : (Subtype.val : U → S) '' tᶜ = U \ (Subtype.val '' t) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x.property, ?_⟩
          rintro ⟨x', hx', hxx'⟩
          have hxx : x' = x := Subtype.val_injective hxx'
          subst hxx
          exact hx hx'
        · rintro ⟨hyU, hy⟩
          refine ⟨⟨y, hyU⟩, ?_, rfl⟩
          intro hy'
          exact hy ⟨⟨y, hyU⟩, hy', rfl⟩
      have hsub : Subtype.val '' t ⊆ U := by
        rintro y ⟨x, _, rfl⟩
        exact x.property
      have hmeas_img_t : MeasurableSet ((Subtype.val : U → S) '' t) :=
        hUm.subtype_image htm
      have hdiff : μ (U \ (Subtype.val '' t)) = μ U - μ (Subtype.val '' t) :=
        measure_sdiff hsub hmeas_img_t.nullMeasurableSet
          (by rw [hk]; exact ENNReal.natCast_ne_top _)
      refine ⟨M - k, ?_⟩
      rw [himg, hdiff, hMU, hk, ENNReal.natCast_sub]
    · intro f hfd hfm ihf
      choose k hk using ihf
      have himg : (Subtype.val : U → S) '' (⋃ i, f i) = ⋃ i, (Subtype.val : U → S) '' f i :=
        Set.image_iUnion
      have hdisj : Pairwise (Function.onFun Disjoint
          (fun i => (Subtype.val : U → S) '' f i)) := by
        intro i j hij
        rw [Function.onFun, Set.disjoint_left]
        rintro y ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
        have hxx : x' = x := Subtype.val_injective hxx'
        subst hxx
        exact Set.disjoint_left.mp (hfd hij) hx hx'
      have hmeas_img : ∀ i, MeasurableSet ((Subtype.val : U → S) '' f i) :=
        fun i => hUm.subtype_image (hfm i)
      have hunion_eq : μ ((Subtype.val : U → S) '' (⋃ i, f i)) =
          ∑' i, ((k i : ℕ) : ℝ≥0∞) := by
        rw [himg, measure_iUnion hdisj hmeas_img]
        exact tsum_congr fun i => hk i
      have hsum_ne : (∑' i, ((k i : ℕ) : ℝ≥0∞)) ≠ ∞ := by
        intro htop
        have hle : (∑' i, ((k i : ℕ) : ℝ≥0∞)) ≤ μ U := by
          rw [← hunion_eq]
          exact measure_mono (by
            rintro y ⟨x, _, rfl⟩
            exact x.property)
        rw [htop] at hle
        exact (lt_irrefl ∞) (lt_of_le_of_lt hle hUfin)
      obtain ⟨n, hn⟩ := exists_nat_tsum_natCast hsum_ne
      exact ⟨n, by rw [hunion_eq, hn]⟩
  have hBmeasU : MeasurableSet ((Subtype.val : U → S) ⁻¹' B) :=
    hBm.preimage measurable_subtype_coe
  obtain ⟨k, hk⟩ := hInd _ hBmeasU
  have himgB : (Subtype.val : U → S) '' ((Subtype.val : U → S) ⁻¹' B) = B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y, hBsub hy⟩, hy, rfl⟩
  rw [himgB] at hk
  exact ⟨k, hk⟩

private lemma exists_countable_piSystem_of_dissectingRing {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {C : Set (Set S)} (hC : IsDissectingRing C) :
    ∃ T : ℕ → Set S,
      (∀ n, T n ∈ C) ∧
      IsPiSystem (Set.range T) ∧
      MeasurableSpace.generateFrom (Set.range T) = ‹MeasurableSpace S› ∧
      (∀ B, MeasurableSet B → Bornology.IsBounded B → ∃ n, B ⊆ T n) ∧
      ∃ W : ℕ → Set S, Monotone W ∧ (∀ n, W n ∈ Set.range T) ∧ (⋃ n, W n) = Set.univ := by
  classical
  obtain ⟨T0, hT0, hgen0⟩ := exists_seq_generateFrom_of_isDissectingRing hC
  choose J hJsub hJcov using fun n =>
    hC.isDissectingSemiring.finiteCover (LocalizedSpace.seq S n)
      (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)
  let V : ℕ → Set S := fun n => (J n).sup id
  have hVc : ∀ n, V n ∈ C := by
    intro n
    refine hC.isSetRing.finsetSup_mem (s := id) (t := J n) ?_
    intro A hA
    exact hJsub n (by simpa using hA)
  have hVcov : ∀ n, LocalizedSpace.seq S n ⊆ V n := by
    intro n
    have hUeq : V n = ⋃₀ (↑(J n) : Set (Set S)) := by
      ext x
      simp [V]
    rw [hUeq]
    exact hJcov n
  let W : ℕ → Set S := fun n => ⋃ k ∈ Finset.range (n + 1), V k
  have hWc : ∀ n, W n ∈ C := fun n =>
    hC.isSetRing.biUnion_mem _ (fun k _ => hVc k)
  have hWmono : Monotone W := by
    intro m n hmn x hx
    simp only [W, Set.mem_iUnion, Finset.mem_range] at hx ⊢
    obtain ⟨k, hk, hxk⟩ := hx
    exact ⟨k, lt_of_lt_of_le hk (by omega), hxk⟩
  have hWcov : ∀ n, LocalizedSpace.seq S n ⊆ W n := by
    intro n
    refine (hVcov n).trans ?_
    intro x hx
    simp only [W, Set.mem_iUnion, Finset.mem_range]
    exact ⟨n, Nat.lt_succ_self n, hx⟩
  have hWunion : (⋃ n, W n) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← LocalizedSpace.iUnion_seq]
    exact Set.iUnion_mono hWcov
  let F : Set (Set S) :=
    {A | ∃ (G H : Finset ℕ), (G.Nonempty ∨ H.Nonempty) ∧
      A = (⋂ n ∈ G, T0 n) ∩ (⋂ n ∈ H, W n)}
  have hF_count : F.Countable := by
    let φ : Finset ℕ × Finset ℕ → Set S := fun p =>
      (⋂ n ∈ p.1, T0 n) ∩ (⋂ n ∈ p.2, W n)
    have hsub : F ⊆ Set.range φ := by
      rintro A ⟨G, H, -, rfl⟩
      exact ⟨(G, H), rfl⟩
    exact (Set.countable_range φ).mono hsub
  have hF_ne : F.Nonempty := by
    refine ⟨T0 0, {0}, ∅, Or.inl ?_, ?_⟩
    · simp
    · simp
  have hF_mem_C : ∀ A ∈ F, A ∈ C := by
    rintro A ⟨G, H, hGH, rfl⟩
    by_cases hG : G.Nonempty
    · have hTG : (⋂ n ∈ G, T0 n) ∈ C := hC.isSetRing.biInter_mem G hG (fun n _ => hT0 n)
      by_cases hH : H.Nonempty
      · have hWH : (⋂ n ∈ H, W n) ∈ C := hC.isSetRing.biInter_mem H hH (fun n _ => hWc n)
        exact hC.isSetRing.inter_mem hTG hWH
      · have hH0 : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
        subst hH0
        simpa using hTG
    · have hG0 : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
      subst hG0
      have hH : H.Nonempty := by
        rcases hGH with h | h
        · exact absurd h (by simp)
        · exact h
      have hWH : (⋂ n ∈ H, W n) ∈ C := hC.isSetRing.biInter_mem H hH (fun n _ => hWc n)
      simpa using hWH
  have hF_pi : IsPiSystem F := by
    rintro A ⟨G, H, hGH, rfl⟩ B ⟨G', H', hG'H', rfl⟩ _
    refine ⟨G ∪ G', H ∪ H', ?_, ?_⟩
    · rcases hGH with h | h
      · exact Or.inl (h.mono Finset.subset_union_left)
      · exact Or.inr (h.mono Finset.subset_union_left)
    · have h1 : (⋂ n ∈ G ∪ G', T0 n) = (⋂ n ∈ G, T0 n) ∩ (⋂ n ∈ G', T0 n) := by
        rw [← Finset.set_biInter_coe, Finset.coe_union, Set.biInter_union,
          Finset.set_biInter_coe, Finset.set_biInter_coe]
      have h2 : (⋂ n ∈ H ∪ H', W n) = (⋂ n ∈ H, W n) ∩ (⋂ n ∈ H', W n) := by
        rw [← Finset.set_biInter_coe, Finset.coe_union, Set.biInter_union,
          Finset.set_biInter_coe, Finset.set_biInter_coe]
      rw [h1, h2]
      ext x
      simp only [Set.mem_inter_iff]
      tauto
  have hT0_mem_F : ∀ n, T0 n ∈ F := by
    intro n
    refine ⟨{n}, ∅, Or.inl ?_, ?_⟩
    · simp
    · simp
  have hW_mem_F : ∀ n, W n ∈ F := by
    intro n
    refine ⟨∅, {n}, Or.inr ?_, ?_⟩
    · simp
    · simp
  obtain ⟨T, hT⟩ := hF_count.exists_eq_range hF_ne
  have hTC : ∀ n, T n ∈ C := by
    intro n
    have hmem : T n ∈ F := by
      have := Set.mem_range_self n (f := T)
      rwa [← hT] at this
    exact hF_mem_C (T n) hmem
  have hTpi : IsPiSystem (Set.range T) := by
    rw [← hT]
    exact hF_pi
  have hTgen : MeasurableSpace.generateFrom (Set.range T) = ‹MeasurableSpace S› := by
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le fun A hA => ?_
      rw [← hT] at hA
      exact (hC.isDissectingSemiring.measurableAndBounded A (hF_mem_C A hA)).1
    · rw [← hgen0]
      apply MeasurableSpace.generateFrom_mono
      intro A hA
      rw [← hT]
      rcases hA with ⟨n, rfl⟩
      exact hT0_mem_F n
  have hTcover : ∀ B, MeasurableSet B → Bornology.IsBounded B → ∃ n, B ⊆ T n := by
    intro B _ hBb
    obtain ⟨m, hm⟩ := LocalizedSpace.exists_subset_seq hBb
    have hmemW : W m ∈ Set.range T := by
      rw [← hT]
      exact hW_mem_F m
    obtain ⟨n, hn⟩ := hmemW
    refine ⟨n, hm.trans ?_⟩
    rw [hn]
    exact hWcov m
  have hWmemT : ∀ n, W n ∈ Set.range T := by
    intro n
    rw [← hT]
    exact hW_mem_F n
  exact ⟨T, hTC, hTpi, hTgen, hTcover, W, hWmono, hWmemT, hWunion⟩

private lemma simpleVersion_apply_le {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {μ : Measure S} (hbf : μ.IsBoundedlyFinite)
    (hpt : μ.IsPointMeasure) {U : Set S} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U) :
    μ.simpleVersion U ≤ μ U := by
  have hfinU : μ U ≠ ∞ := (hbf.measure_lt_top_of_isBounded hUb).ne
  have hatom_fin : (U ∩ Measure.atoms μ).Finite := by
    refine Kallenberg.Internal.Measure.finite_inter_of_one_le μ hfinU ?_
    intro s hs
    obtain ⟨n, hn⟩ := hpt {s} (measurableSet_singleton s) Bornology.isBounded_singleton
    have hpos : 0 < μ {s} := hs
    rw [hn] at hpos ⊢
    exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hpos)
  rw [(simpleVersion_spec hpt).1, Measure.restrict_apply hU,
    Measure.count_apply_finite _ hatom_fin]
  have hsubset : (hatom_fin.toFinset : Set S) ⊆ U := by
    intro s hs
    exact (hatom_fin.mem_toFinset.mp hs).1
  calc ((hatom_fin.toFinset.card : ℕ) : ℝ≥0∞)
      = ∑ _s ∈ hatom_fin.toFinset, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ s ∈ hatom_fin.toFinset, μ {s} := by
        refine Finset.sum_le_sum fun s hs => ?_
        obtain ⟨n, hn⟩ := hpt {s} (measurableSet_singleton s) Bornology.isBounded_singleton
        have hpos : 0 < μ {s} := (hatom_fin.mem_toFinset.mp hs).2
        rw [hn] at hpos ⊢
        exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hpos)
    _ = μ (hatom_fin.toFinset : Set S) := by
        rw [sum_measure_singleton]
    _ ≤ μ U := measure_mono hsubset

private lemma measure_eq_of_ae_apply_eq_on_piSystem {Ω S : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [Bornology S]
    {μ ν : Ω → Measure S} (hμ : ∀ᵐ ω ∂P, (μ ω).IsBoundedlyFinite)
    {T : ℕ → Set S} (hpi : IsPiSystem (Set.range T))
    (hgen : MeasurableSpace.generateFrom (Set.range T) = ‹MeasurableSpace S›)
    (W : ℕ → Set S) (hWmem : ∀ n, W n ∈ Set.range T)
    (hWunion : (⋃ n, W n) = Set.univ) (hWbdd : ∀ n, Bornology.IsBounded (W n))
    (happly : ∀ᵐ ω ∂P, ∀ n, μ ω (T n) = ν ω (T n)) :
    ∀ᵐ ω ∂P, μ ω = ν ω := by
  filter_upwards [hμ, happly] with ω hbfμ hT
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range T) W hgen.symm hpi hWunion
    (fun n => hWmem n) (fun n => (hbfμ.measure_lt_top_of_isBounded (hWbdd n)).ne) ?_
  intro s hs
  rcases hs with ⟨n, rfl⟩
  exact hT n

/-- Simple point processes have the same law if the distributions of their values on a dissecting
ring agree. -/
lemma identDistrib_of_identDistrib_apply_of_simple
    {Ω Ω' S : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {η : Ω' → Measure S} {C : Set (Set S)}
    (hC : IsDissectingRing C) (hξ : IsRandomMeasure ξ P)
    (hξs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hη : IsRandomMeasure η P')
    (h : ∀ U ∈ C, IdentDistrib (fun ω ↦ ξ ω U) (fun ω ↦ η ω U) P P') :
    IdentDistrib ξ η P P' := by
  classical
  obtain ⟨T, hTC, hTpi, hTgen, hTcover, W, hWmono, hWmem, hWunion⟩ :=
    exists_countable_piSystem_of_dissectingRing hC
  have hTmeas : ∀ n, MeasurableSet (T n) := fun n =>
    (hC.isDissectingSemiring.measurableAndBounded _ (hTC n)).1
  have hTbdd : ∀ n, Bornology.IsBounded (T n) := fun n =>
    (hC.isDissectingSemiring.measurableAndBounded _ (hTC n)).2
  have hWbdd : ∀ n, Bornology.IsBounded (W n) := by
    intro n
    rcases hWmem n with ⟨k, hk⟩
    rw [← hk]
    exact hTbdd k
  have hξpt : IsPointProcess ξ P :=
    { toIsRandomMeasure := hξ
      ae_isPointMeasure := hξs.mono fun ω hω => hω.1 }
  have hηpt : IsPointProcess η P' := by
    have hrange_meas : MeasurableSet (Set.range ((↑) : ℕ → ℝ≥0∞)) :=
      (Set.countable_range _).measurableSet
    have hξint : ∀ k, ∀ᵐ ω ∂P, ξ ω (T k) ∈ Set.range ((↑) : ℕ → ℝ≥0∞) := by
      intro k
      filter_upwards [hξs] with ω hω
      obtain ⟨n, hn⟩ := hω.1 (T k) (hTmeas k) (hTbdd k)
      exact ⟨n, hn.symm⟩
    have hηint : ∀ᵐ ω ∂P', ∀ k, ∃ n : ℕ, η ω (T k) = n := by
      rw [ae_all_iff]
      intro k
      have hk := (h (T k) (hTC k)).ae_snd hrange_meas (hξint k)
      filter_upwards [hk] with ω hω
      rcases hω with ⟨n, hn⟩
      exact ⟨n, hn.symm⟩
    have hpt_ae : ∀ᵐ ω ∂P', (η ω).IsPointMeasure := by
      filter_upwards [hηint, hη.ae_isBoundedlyFinite] with ω hint hbf
      exact isPointMeasure_of_piSystem_int hTpi hTgen hTmeas hTbdd hTcover hbf hint
    exact { toIsRandomMeasure := hη, ae_isPointMeasure := hpt_ae }
  have hvoid : ∀ U ∈ C, P {ω | ξ ω U = 0} = P' {ω | η ω U = 0} := by
    intro U hU
    have := (h U hU).measure_mem_eq (measurableSet_singleton (0 : ℝ≥0∞))
    simpa [Set.preimage, Set.mem_singleton_iff] using this
  have hIdSimple := (identDistrib_simpleVersion_iff hC hξpt hηpt).2 hvoid
  have hmeasSV_P : Measurable (Measure.simpleVersion : Measure S → Measure S) :=
    (isPointProcess_simpleVersion (S := S) (P := P)).1
  have hmeasSV_P' : Measurable (Measure.simpleVersion : Measure S → Measure S) :=
    (isPointProcess_simpleVersion (S := S) (P := P')).1
  have hsvξ : (fun ω => (ξ ω).simpleVersion) =ᵐ[P] ξ := by
    filter_upwards [hξpt.ae_isPointMeasure, hξs] with ω hpt hsimple
    exact (simpleVersion_spec hpt).2.2.2 hsimple
  have h1 : IdentDistrib (fun ω => (ξ ω).simpleVersion) ξ P P :=
    IdentDistrib.of_ae_eq ((hmeasSV_P.comp hξ.measurable).aemeasurable) hsvξ
  have hIdξηstar : IdentDistrib ξ (fun ω => (η ω).simpleVersion) P P' :=
    h1.symm.trans hIdSimple
  have hηstar_pt : IsPointProcess (fun ω => (η ω).simpleVersion) P' :=
    (isPointProcess_simpleVersion (S := S) (P := P')).2 (fun ω => η ω) hηpt
  have heq_each : ∀ k, ∀ᵐ ω ∂P', (η ω).simpleVersion (T k) = η ω (T k) := by
    intro k
    have hUmeas := hTmeas k
    have hUb := hTbdd k
    have hIdU := h (T k) (hTC k)
    have hIdStar : IdentDistrib (fun ω => ξ ω (T k))
        (fun ω => (η ω).simpleVersion (T k)) P P' := by
      simpa [Function.comp_def] using hIdξηstar.comp (Measure.measurable_coe hUmeas)
    have hIdStar' : IdentDistrib (fun ω => (η ω).simpleVersion (T k))
        (fun ω => η ω (T k)) P' P' := hIdStar.symm.trans hIdU
    have hle : ∀ᵐ ω ∂P', (η ω).simpleVersion (T k) ≤ η ω (T k) := by
      filter_upwards [hη.ae_isBoundedlyFinite, hηpt.ae_isPointMeasure] with ω hbf hpt
      exact simpleVersion_apply_le hbf hpt hUmeas hUb
    exact ae_eq_of_identDistrib_of_le hIdStar' hle
  have heq_all : ∀ᵐ ω ∂P', ∀ k, (η ω).simpleVersion (T k) = η ω (T k) :=
    ae_all_iff.2 heq_each
  have hηstar_eq : ∀ᵐ ω ∂P', (η ω).simpleVersion = η ω := by
    refine measure_eq_of_ae_apply_eq_on_piSystem hηstar_pt.ae_isBoundedlyFinite
      hTpi hTgen W hWmem hWunion hWbdd heq_all
  have h2 : IdentDistrib (fun ω => (η ω).simpleVersion) η P' P' :=
    IdentDistrib.of_ae_eq ((hmeasSV_P'.comp hη.measurable).aemeasurable) hηstar_eq
  exact hIdξηstar.trans h2

end Kallenberg.Internal.PointProcesses
