/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.PoissonProductTailBound
public import Kallenberg.Internal.PointProcesses.PoissonProductDecoupling
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.PiSystem
public import Kallenberg.Internal.PointProcesses.TruncMarginalEstimate

/-! Integer-valuedness and reduction to `min f 1` for Poisson integrals, and measurability of
truncated marginals. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-! ### Integer-valuedness and reduction to `min f 1` -/

private lemma ae_exists_enat_of_hasLaw_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} {r : ℝ≥0}
    (h : HasLaw X ((poissonMeasure r).map fun n : ℕ => (n : ℝ≥0∞)) P) :
    ∀ᵐ ω ∂P, ∃ k : ℕ∞, X ω = (k : ℝ≥0∞) := by
  have hset : MeasurableSet (Set.range fun k : ℕ∞ => (k : ℝ≥0∞)) := by
    have heq : (Set.range fun k : ℕ∞ => (k : ℝ≥0∞)) =
        {∞} ∪ ⋃ n : ℕ, {((n : ℕ) : ℝ≥0∞)} := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        induction k using ENat.recTopCoe with
        | top => left; rfl
        | coe n => right; exact Set.mem_iUnion.2 ⟨n, rfl⟩
      · rintro (rfl | hx)
        · exact ⟨⊤, rfl⟩
        · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hx
          obtain ⟨n, rfl⟩ := hx
          exact ⟨n, rfl⟩
    rw [heq]
    exact (measurableSet_singleton ∞).union
      (MeasurableSet.iUnion fun n => measurableSet_singleton _)
  have hmem_map : ∀ᵐ x ∂((poissonMeasure r).map fun n : ℕ => (n : ℝ≥0∞)),
      x ∈ Set.range fun k : ℕ∞ => (k : ℝ≥0∞) := by
    rw [ae_map_iff (f := fun n : ℕ => (n : ℝ≥0∞)) measurable_from_nat.aemeasurable
      (p := fun x : ℝ≥0∞ => x ∈ Set.range fun k : ℕ∞ => (k : ℝ≥0∞)) hset]
    exact Filter.Eventually.of_forall fun n => ⟨(n : ℕ∞), by simp⟩
  have hmem : ∀ᵐ ω ∂P, X ω ∈ Set.range fun k : ℕ∞ => (k : ℝ≥0∞) := by
    rw [h.ae_iff (p := fun x => x ∈ Set.range fun k : ℕ∞ => (k : ℝ≥0∞))
      (by simpa using measurableSet_setOfPred.mp hset)]
    exact hmem_map
  filter_upwards [hmem] with ω hω
  obtain ⟨k, hk⟩ := hω
  exact ⟨k, hk.symm⟩

private lemma ae_measure_mem_enat {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} {η : Ω → Measure T} {ν : Measure T} (hη : IsPoissonProcess η ν P)
    (B : Set T) (hB : MeasurableSet B) (hνB : ν B < ∞) (C : Set T) (hC : MeasurableSet C) :
    ∀ᵐ ω ∂P, ∃ k : ℕ∞, η ω (C ∩ B) = (k : ℝ≥0∞) := by
  classical
  have hBmem : ∀ᵐ ω ∂P, ∃ m : ℕ∞, η ω B = (m : ℝ≥0∞) := by
    exact ae_exists_enat_of_hasLaw_poisson (hη.hasLaw_apply B hB hνB.ne)
  have hBfin : ∀ᵐ ω ∂P, η ω B < ∞ :=
    ae_apply_lt_top_of_isPoissonProcess hη hB hνB.ne
  have hind : ∀ (C : Set T), MeasurableSet C →
      ∀ᵐ ω ∂P, ∃ k : ℕ∞, η ω (C ∩ B) = (k : ℝ≥0∞) := by
    refine MeasurableSpace.induction_on_inter
      (C := fun C _ => ∀ᵐ ω ∂P, ∃ k : ℕ∞, η ω (C ∩ B) = (k : ℝ≥0∞))
      MeasurableSpace.generateFrom_measurableSet.symm
      MeasurableSpace.isPiSystem_measurableSet ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun ω => ⟨0, by simp⟩
    · intro C hC
      have hCB : MeasurableSet (C ∩ B) := hC.inter hB
      have hfin : ν (C ∩ B) ≠ ∞ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hνB)
      exact ae_exists_enat_of_hasLaw_poisson (hη.hasLaw_apply (C ∩ B) hCB hfin)
    · intro C hCm ih
      filter_upwards [ih, hBmem, hBfin] with ω hih hBm hBf
      obtain ⟨k, hk⟩ := hih
      obtain ⟨m, hm⟩ := hBm
      have hsub : C ∩ B ⊆ B := Set.inter_subset_right
      have hsub' : Cᶜ ∩ B = B \ (C ∩ B) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
        tauto
      have hmeas_int : MeasurableSet (C ∩ B) := hCm.inter hB
      have hkfin : η ω (C ∩ B) ≠ ∞ := ne_top_of_le_ne_top hBf.ne (measure_mono hsub)
      rw [hsub', measure_sdiff hsub hmeas_int.nullMeasurableSet hkfin, hk, hm]
      exact ⟨m - k, (ENat.toENNReal_sub m k).symm⟩
    · intro f hfdisj hfm ihf
      have hall : ∀ᵐ ω ∂P, ∀ i, ∃ k : ℕ∞, η ω (f i ∩ B) = (k : ℝ≥0∞) :=
        ae_all_iff.2 ihf
      filter_upwards [hall] with ω hω
      let k : ℕ → ℕ∞ := fun i => Classical.choose (hω i)
      have hk : ∀ i, η ω (f i ∩ B) = (k i : ℝ≥0∞) := fun i => Classical.choose_spec (hω i)
      have hset : (⋃ i, f i) ∩ B = ⋃ i, f i ∩ B := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨⟨i, hi⟩, hxB⟩
          exact ⟨i, hi, hxB⟩
        · rintro ⟨i, hi, hxB⟩
          exact ⟨⟨i, hi⟩, hxB⟩
      rw [hset]
      have hdisj' : Pairwise (Function.onFun Disjoint fun i => f i ∩ B) := by
        intro i j hij
        exact (hfdisj hij).mono Set.inter_subset_left Set.inter_subset_left
      have hmeas' : ∀ i, MeasurableSet (f i ∩ B) := fun i => (hfm i).inter hB
      rw [measure_iUnion hdisj' hmeas']
      simp_rw [hk]
      rw [ENNReal.tsum_eq_iSup_nat]
      have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (k i : ℝ≥0∞) =
          ((∑ i ∈ Finset.range n, k i : ℕ∞) : ℝ≥0∞) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
            norm_cast
      simp_rw [hsum]
      exact ⟨⨆ n : ℕ, ∑ i ∈ Finset.range n, k i, (ENat.toENNReal_iSup _).symm⟩
  exact hind C hC
private lemma ae_prod_measure_mem_enat {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T]
    {P : Measure Ω} {ξ : Ω → Measure S} {η : Ω → Measure T} {μ : Measure S} {ν : Measure T}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P)
    (A : Set S) (B : Set T) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A < ∞) (hνB : ν B < ∞) (C : Set (S × T)) (hC : MeasurableSet C) :
    ∀ᵐ ω ∂P, ∃ k : ℕ∞, ((ξ ω).prod (η ω)) (C ∩ (A ×ˢ B)) = (k : ℝ≥0∞) := by
  classical
  have hAmem : ∀ᵐ ω ∂P, ∃ k : ℕ∞, ξ ω A = (k : ℝ≥0∞) :=
    ae_exists_enat_of_hasLaw_poisson (hξ.hasLaw_apply A hA hμA.ne)
  have hBmem : ∀ᵐ ω ∂P, ∃ k : ℕ∞, η ω B = (k : ℝ≥0∞) :=
    ae_exists_enat_of_hasLaw_poisson (hη.hasLaw_apply B hB hνB.ne)
  have hAfin : ∀ᵐ ω ∂P, ξ ω A < ∞ := ae_apply_lt_top_of_isPoissonProcess hξ hA hμA.ne
  have hBfin : ∀ᵐ ω ∂P, η ω B < ∞ := ae_apply_lt_top_of_isPoissonProcess hη hB hνB.ne
  have hηsf : ∀ᵐ ω ∂P, SigmaFinite (η ω) := ae_sigmaFinite_of_isPoissonProcess hη
  have hDmem : ∀ᵐ ω ∂P, ∃ k : ℕ∞, ((ξ ω).prod (η ω)) (A ×ˢ B) = (k : ℝ≥0∞) := by
    filter_upwards [hAmem, hBmem, hηsf] with ω hAω hBω hηω
    let _ := hηω
    obtain ⟨k, hk⟩ := hAω
    obtain ⟨m, hm⟩ := hBω
    refine ⟨k * m, ?_⟩
    rw [Measure.prod_prod, hk, hm]
    norm_cast
  have hDfin : ∀ᵐ ω ∂P, ((ξ ω).prod (η ω)) (A ×ˢ B) < ∞ := by
    filter_upwards [hAfin, hBfin, hηsf] with ω hAω hBω hηω
    let _ := hηω
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hAω hBω
  have hind : ∀ (C : Set (S × T)), MeasurableSet C →
      ∀ᵐ ω ∂P, ∃ k : ℕ∞,
        ((ξ ω).prod (η ω)) (C ∩ (A ×ˢ B)) = (k : ℝ≥0∞) := by
    refine MeasurableSpace.induction_on_inter
      (C := fun C _ => ∀ᵐ ω ∂P, ∃ k : ℕ∞,
        ((ξ ω).prod (η ω)) (C ∩ (A ×ˢ B)) = (k : ℝ≥0∞))
      generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun ω => ⟨0, by simp⟩
    · intro C hC
      obtain ⟨U, hU, V, hV, rfl⟩ := hC
      have hmem1 : ∀ᵐ ω ∂P, ∃ k : ℕ∞, ξ ω (U ∩ A) = (k : ℝ≥0∞) :=
        ae_measure_mem_enat hξ A hA hμA U hU
      have hmem2 : ∀ᵐ ω ∂P, ∃ k : ℕ∞, η ω (V ∩ B) = (k : ℝ≥0∞) :=
        ae_measure_mem_enat hη B hB hνB V hV
      filter_upwards [hmem1, hmem2, hηsf] with ω h1 h2 hηω
      let _ := hηω
      obtain ⟨k, hk⟩ := h1
      obtain ⟨m, hm⟩ := h2
      refine ⟨k * m, ?_⟩
      have hset : (U ×ˢ V) ∩ (A ×ˢ B) = (U ∩ A) ×ˢ (V ∩ B) := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_prod]
        constructor
        · rintro ⟨⟨hu, hv⟩, ⟨ha, hb⟩⟩
          exact ⟨⟨hu, ha⟩, ⟨hv, hb⟩⟩
        · rintro ⟨⟨hu, ha⟩, ⟨hv, hb⟩⟩
          exact ⟨⟨hu, hv⟩, ⟨ha, hb⟩⟩
      rw [hset, Measure.prod_prod, hk, hm]
      norm_cast
    · intro C hCm ih
      filter_upwards [ih, hDmem, hDfin] with ω hih hDm hDf
      obtain ⟨k, hk⟩ := hih
      obtain ⟨m, hm⟩ := hDm
      have hDmeas : MeasurableSet (A ×ˢ B) := hA.prod hB
      have hsub : C ∩ (A ×ˢ B) ⊆ A ×ˢ B := Set.inter_subset_right
      have hsub' : Cᶜ ∩ (A ×ˢ B) = (A ×ˢ B) \ (C ∩ (A ×ˢ B)) := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
        tauto
      have hmeas_int : MeasurableSet (C ∩ (A ×ˢ B)) := hCm.inter hDmeas
      have hkfin : ((ξ ω).prod (η ω)) (C ∩ (A ×ˢ B)) ≠ ∞ :=
        ne_top_of_le_ne_top hDf.ne (measure_mono hsub)
      rw [hsub', measure_sdiff hsub hmeas_int.nullMeasurableSet hkfin, hk, hm]
      exact ⟨m - k, (ENat.toENNReal_sub m k).symm⟩
    · intro f hfdisj hfm ihf
      have hall : ∀ᵐ ω ∂P, ∀ i, ∃ k : ℕ∞,
          ((ξ ω).prod (η ω)) (f i ∩ (A ×ˢ B)) = (k : ℝ≥0∞) :=
        ae_all_iff.2 ihf
      filter_upwards [hall] with ω hω
      let k : ℕ → ℕ∞ := fun i => Classical.choose (hω i)
      have hk : ∀ i, ((ξ ω).prod (η ω)) (f i ∩ (A ×ˢ B)) = (k i : ℝ≥0∞) :=
        fun i => Classical.choose_spec (hω i)
      have hset : (⋃ i, f i) ∩ (A ×ˢ B) = ⋃ i, f i ∩ (A ×ˢ B) := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨⟨i, hi⟩, hz⟩
          exact ⟨i, hi, hz⟩
        · rintro ⟨i, hi, hz⟩
          exact ⟨⟨i, hi⟩, hz⟩
      rw [hset]
      have hdisj' : Pairwise (Function.onFun Disjoint fun i => f i ∩ (A ×ˢ B)) := by
        intro i j hij
        exact (hfdisj hij).mono Set.inter_subset_left Set.inter_subset_left
      have hmeas' : ∀ i, MeasurableSet (f i ∩ (A ×ˢ B)) :=
        fun i => (hfm i).inter (hA.prod hB)
      rw [measure_iUnion hdisj' hmeas']
      simp_rw [hk]
      rw [ENNReal.tsum_eq_iSup_nat]
      have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (k i : ℝ≥0∞) =
          ((∑ i ∈ Finset.range n, k i : ℕ∞) : ℝ≥0∞) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
            norm_cast
      simp_rw [hsum]
      exact ⟨⨆ n : ℕ, ∑ i ∈ Finset.range n, k i, (ENat.toENNReal_iSup _).symm⟩
  exact hind C hC

/-- For independent Poisson processes, the product integral of `f` is a.s. finite iff that of
`min f 1` is a.s. finite. -/
lemma ae_lintegral_prod_lt_top_iff_min {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} {ξ : Ω → Measure S} {η : Ω → Measure T}
    {μ : Measure S} {ν : Measure T}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P)
    {f : S × T → ℝ≥0} (hf : Measurable f) :
    (∀ᵐ ω ∂P, ∫⁻ z, (f z : ℝ≥0∞) ∂(ξ ω).prod (η ω) < ∞) ↔
      (∀ᵐ ω ∂P, ∫⁻ z, min (f z : ℝ≥0∞) 1 ∂(ξ ω).prod (η ω) < ∞) := by
  classical
  have : SigmaFinite μ := hξ.sigmaFinite
  have : SigmaFinite ν := hη.sigmaFinite
  constructor
  · intro h
    filter_upwards [h] with ω hω
    exact lt_of_le_of_lt (lintegral_mono fun z => min_le_left _ _) hω
  · intro hmin
    let A : ℕ → Set S := spanningSets μ
    let B : ℕ → Set T := spanningSets ν
    let C : ℕ → Set (S × T) := fun k => {z | (k : ℝ≥0) < f z}
    have hAmeas : ∀ j, MeasurableSet (A j) := fun j => measurableSet_spanningSets μ j
    have hBmeas : ∀ j, MeasurableSet (B j) := fun j => measurableSet_spanningSets ν j
    have hAfin : ∀ j, μ (A j) < ∞ := fun j => measure_spanningSets_lt_top μ j
    have hBfin : ∀ j, ν (B j) < ∞ := fun j => measure_spanningSets_lt_top ν j
    have hC : ∀ k, MeasurableSet (C k) := fun k =>
      (isOpen_Ioi : IsOpen (Set.Ioi (k : ℝ≥0))).measurableSet.preimage hf
    have hmem_all : ∀ᵐ ω ∂P, ∀ (k j : ℕ), ∃ q : ℕ∞,
        ((ξ ω).prod (η ω)) (C k ∩ (A j ×ˢ B j)) = (q : ℝ≥0∞) := by
      rw [ae_all_iff]
      intro k
      rw [ae_all_iff]
      intro j
      exact ae_prod_measure_mem_enat hξ hη (A j) (B j) (hAmeas j) (hBmeas j)
        (hAfin j) (hBfin j) (C k) (hC k)
    have hηsf : ∀ᵐ ω ∂P, SigmaFinite (η ω) := ae_sigmaFinite_of_isPoissonProcess hη
    have hDfin_all : ∀ᵐ ω ∂P, ∀ j : ℕ, ((ξ ω).prod (η ω)) (A j ×ˢ B j) < ∞ := by
      rw [ae_all_iff]
      intro j
      filter_upwards [ae_apply_lt_top_of_isPoissonProcess hξ (hAmeas j) (hAfin j).ne,
        ae_apply_lt_top_of_isPoissonProcess hη (hBmeas j) (hBfin j).ne, hηsf]
        with ω h1 h2 hsf
      let _ := hsf
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top h1 h2
    filter_upwards [hmin, hmem_all, hDfin_all, ae_sigmaFinite_of_isPoissonProcess hξ, hηsf]
      with ω hω_min hω_mem hω_Dfin hξsf hηsf
    let _ := hξsf
    let _ := hηsf
    let ρ : Measure (S × T) := (ξ ω).prod (η ω)
    have hD_union : ∀ k : ℕ, C k = ⋃ j : ℕ, C k ∩ (A j ×ˢ B j) := by
      intro k
      ext z
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod]
      constructor
      · intro hz
        have h1 : z.1 ∈ ⋃ j, A j := by
          rw [show (⋃ j, A j) = Set.univ from iUnion_spanningSets μ]; trivial
        have h2 : z.2 ∈ ⋃ j, B j := by
          rw [show (⋃ j, B j) = Set.univ from iUnion_spanningSets ν]; trivial
        obtain ⟨j1, hj1⟩ := Set.mem_iUnion.mp h1
        obtain ⟨j2, hj2⟩ := Set.mem_iUnion.mp h2
        refine ⟨max j1 j2, hz, ?_⟩
        exact ⟨monotone_spanningSets μ (le_max_left j1 j2) hj1,
          monotone_spanningSets ν (le_max_right j1 j2) hj2⟩
      · rintro ⟨j, hz, _⟩
        exact hz
    have hCmem : ∀ k : ℕ, ∃ q : ℕ∞, ρ (C k) = (q : ℝ≥0∞) := by
      intro k
      let q : ℕ → ℕ∞ := fun j => Classical.choose (hω_mem k j)
      have hq : ∀ j, ρ (C k ∩ (A j ×ˢ B j)) = (q j : ℝ≥0∞) :=
        fun j => Classical.choose_spec (hω_mem k j)
      have hmono : Monotone (fun j : ℕ => C k ∩ (A j ×ˢ B j)) := by
        intro i j hij
        exact Set.inter_subset_inter_right _
          (Set.prod_mono (monotone_spanningSets μ hij) (monotone_spanningSets ν hij))
      refine ⟨⨆ j : ℕ, q j, ?_⟩
      calc
        ρ (C k) = ρ (⋃ j : ℕ, C k ∩ (A j ×ˢ B j)) := congrArg ρ (hD_union k)
        _ = ⨆ j : ℕ, ρ (C k ∩ (A j ×ˢ B j)) := hmono.measure_iUnion
        _ = ⨆ j : ℕ, (q j : ℝ≥0∞) := iSup_congr hq
        _ = ((⨆ j : ℕ, q j : ℕ∞) : ℝ≥0∞) := (ENat.toENNReal_iSup q).symm
    have hg_meas : Measurable (fun z : S × T => (f z : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp hf
    have hC1_le : ρ (C 1) ≤ ∫⁻ z, min (f z : ℝ≥0∞) 1 ∂ρ := by
      have hpoint : (fun z : S × T => (C 1).indicator (fun _ => (1 : ℝ≥0∞)) z) ≤
          fun z => min (f z : ℝ≥0∞) 1 := by
        intro z
        change (C 1).indicator (fun _ => (1 : ℝ≥0∞)) z ≤ min (f z : ℝ≥0∞) 1
        by_cases hz : z ∈ C 1
        · rw [Set.indicator_of_mem hz]
          change ((1 : ℕ) : ℝ≥0) < f z at hz
          refine le_min ?_ le_rfl
          have hz' : (1 : ℝ≥0) < f z := by simpa using hz
          exact ENNReal.coe_le_coe.mpr (le_of_lt hz')
        · rw [Set.indicator_of_notMem hz]
          exact zero_le
      have h := lintegral_mono (μ := ρ) hpoint
      have hind_eq : ∫⁻ z : S × T, (C 1).indicator (fun _ => (1 : ℝ≥0∞)) z ∂ρ = ρ (C 1) := by
        rw [lintegral_indicator (hC 1), lintegral_const, Measure.restrict_apply_univ]
        simp
      rwa [hind_eq] at h
    have hC1fin : ρ (C 1) < ∞ := lt_of_le_of_lt hC1_le hω_min
    have hCnat : ∀ k : ℕ, ∃ q : ℕ, ρ (C (k + 1)) = (q : ℝ≥0∞) := by
      intro k
      obtain ⟨q, hq⟩ := hCmem (k + 1)
      have hle : ρ (C (k + 1)) ≤ ρ (C 1) := by
        apply measure_mono
        intro z hz
        change ((k + 1 : ℕ) : ℝ≥0) < f z at hz
        have h1lt : (1 : ℝ≥0) < f z := by
          have hle : (1 : ℝ≥0) ≤ ((k + 1 : ℕ) : ℝ≥0) := by
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
          exact lt_of_le_of_lt hle hz
        simpa [C] using h1lt
      have hfin : ρ (C (k + 1)) < ∞ := lt_of_le_of_lt hle hC1fin
      have hqne : q ≠ ⊤ := by
        intro htop
        rw [htop, ENat.toENNReal_top] at hq
        exact hfin.ne hq
      refine ⟨q.toNat, ?_⟩
      rw [hq, ← ENat.toENNReal_coe q.toNat, ENat.natCast_toNat hqne]
    have hanti : Antitone (fun k : ℕ => C (k + 1)) := by
      intro i j hij z hz
      change ((j + 1 : ℕ) : ℝ≥0) < f z at hz
      change ((i + 1 : ℕ) : ℝ≥0) < f z
      exact lt_of_le_of_lt (by exact_mod_cast Nat.add_le_add_right hij 1) hz
    have hInter : (⋂ k : ℕ, C (k + 1)) = ∅ := by
      ext z
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro h
      have hN := h ⌈f z⌉₊
      change ((⌈f z⌉₊ + 1 : ℕ) : ℝ≥0) < f z at hN
      have hle : f z ≤ (⌈f z⌉₊ : ℝ≥0) := Nat.le_ceil (f z)
      have hcast : ((⌈f z⌉₊ + 1 : ℕ) : ℝ≥0) = (⌈f z⌉₊ : ℝ≥0) + 1 := by
        push_cast; ring
      rw [hcast] at hN
      have hlt : (⌈f z⌉₊ : ℝ≥0) + 1 < (⌈f z⌉₊ : ℝ≥0) := lt_of_lt_of_le hN hle
      exact (not_lt_of_ge (by simp)) hlt
    have htend : Tendsto (fun k : ℕ => ρ (C (k + 1))) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := ρ) (s := fun k : ℕ => C (k + 1))
        (fun k => (hC (k + 1)).nullMeasurableSet) hanti ⟨0, ne_of_lt hC1fin⟩
      rw [hInter, measure_empty] at h
      exact h
    have hevzero : ∀ᶠ k : ℕ in atTop, ρ (C (k + 1)) = 0 := by
      have hlt : ∀ᶠ k : ℕ in atTop, ρ (C (k + 1)) < 1 :=
        htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
      filter_upwards [hlt] with k hk
      obtain ⟨q, hq⟩ := hCnat k
      rw [hq] at hk ⊢
      have hq0 : q = 0 := by
        by_contra hq0
        have hqpos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
        have hqcast : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hqpos
        exact (not_lt_of_ge hqcast) hk
      rw [hq0]
      simp
    have hsum_fin : ∑' k : ℕ, ρ (C (k + 1)) < ∞ := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevzero
      rw [tsum_eq_sum (s := Finset.range N)
        (f := fun k : ℕ => ρ (C (k + 1))) ?_]
      · apply ENNReal.sum_lt_top.mpr
        intro k _
        obtain ⟨q, hq⟩ := hCnat k
        rw [hq]
        exact ENNReal.natCast_lt_top q
      · intro k hk
        rw [Finset.mem_range, not_lt] at hk
        exact hN k hk
    have hbound : ∀ z : S × T, (f z : ℝ≥0∞) ≤ min (f z : ℝ≥0∞) 1 +
        ∑' k : ℕ, (C (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) z := by
      intro z
      by_cases h1 : f z ≤ 1
      · have hmin_eq : min (f z : ℝ≥0∞) 1 = (f z : ℝ≥0∞) := by
          exact min_eq_left (by exact_mod_cast h1)
        rw [hmin_eq]
        have hzero : ∀ k : ℕ, (C (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) z = 0 := by
          intro k
          rw [Set.indicator_of_notMem]
          intro hz
          change ((k + 1 : ℕ) : ℝ≥0) < f z at hz
          have hle1 : (1 : ℝ≥0) ≤ ((k + 1 : ℕ) : ℝ≥0) := by
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
          exact (not_lt_of_ge (le_trans h1 hle1)) hz
        simp [hzero]
      · have hgt : (1 : ℝ≥0) < f z := lt_of_not_ge h1
        have hmin_eq : min (f z : ℝ≥0∞) 1 = 1 := by
          exact min_eq_right (by exact_mod_cast le_of_lt hgt)
        rw [hmin_eq]
        have hNpos : 1 ≤ ⌈f z⌉₊ := by
          have hpos : ⌈(1 : ℝ≥0)⌉₊ ≤ ⌈f z⌉₊ := Nat.ceil_mono hgt.le
          simpa using hpos
        have hsum_ge : ((⌈f z⌉₊ - 1 : ℕ) : ℝ≥0∞) ≤
            ∑' k : ℕ, (C (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) z := by
          have hterm : ∀ k ∈ Finset.range (⌈f z⌉₊ - 1),
              (C (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) z = 1 := by
            intro k hk
            rw [Set.indicator_of_mem]
            change ((k + 1 : ℕ) : ℝ≥0) < f z
            rw [← Nat.add_one_le_ceil_iff]
            have hk' : k < ⌈f z⌉₊ - 1 := Finset.mem_range.mp hk
            omega
          have hsum_eq : ((⌈f z⌉₊ - 1 : ℕ) : ℝ≥0∞) =
              ∑ k ∈ Finset.range (⌈f z⌉₊ - 1),
                (C (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) z := by
            rw [Finset.sum_congr rfl hterm]
            simp
          rw [hsum_eq]
          exact ENNReal.sum_le_tsum _
        have hceil := Nat.le_ceil (f z)
        have hNcast : ((⌈f z⌉₊ : ℝ≥0∞)) = 1 + ((⌈f z⌉₊ - 1 : ℕ) : ℝ≥0∞) := by
          calc
            ((⌈f z⌉₊ : ℕ) : ℝ≥0∞) = (((⌈f z⌉₊ - 1) + 1 : ℕ) : ℝ≥0∞) := by
              rw [Nat.sub_add_cancel hNpos]
            _ = 1 + ((⌈f z⌉₊ - 1 : ℕ) : ℝ≥0∞) := by
              rw [Nat.cast_add, Nat.cast_one, add_comm]
        have hfz_le : (f z : ℝ≥0∞) ≤ ((⌈f z⌉₊ : ℕ) : ℝ≥0∞) := by
          exact ENNReal.coe_le_coe.mpr hceil
        rw [hNcast] at hfz_le
        exact hfz_le.trans (add_le_add le_rfl hsum_ge)
    have hle : ∫⁻ z, (f z : ℝ≥0∞) ∂ρ ≤ ∫⁻ z, min (f z : ℝ≥0∞) 1 ∂ρ +
        ∑' k : ℕ, ρ (C (k + 1)) := by
      calc
        ∫⁻ z, (f z : ℝ≥0∞) ∂ρ ≤ ∫⁻ z, (min (f z : ℝ≥0∞) 1 +
            ∑' k : ℕ, (C (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) z) ∂ρ :=
          lintegral_mono hbound
        _ = ∫⁻ z, min (f z : ℝ≥0∞) 1 ∂ρ +
            ∫⁻ z, ∑' k : ℕ, (C (k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) z ∂ρ := by
          rw [lintegral_add_left (hg_meas.min measurable_const)]
        _ = ∫⁻ z, min (f z : ℝ≥0∞) 1 ∂ρ + ∑' k : ℕ, ρ (C (k + 1)) := by
          congr 1
          rw [lintegral_tsum (fun k : ℕ =>
            (measurable_const.indicator (hC (k + 1))).aemeasurable)]
          congr with k
          rw [lintegral_indicator (hC (k + 1)), lintegral_const,
            Measure.restrict_apply_univ]
          simp
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hω_min, hsum_fin⟩)

/-! ### Measurability and expectation helpers -/

/-- The truncated marginal `truncMarginalFst` of a measurable function is measurable. -/
lemma measurable_truncMarginalFst {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {ν : Measure T} [SFinite ν] {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    Measurable (truncMarginalFst ν f) := by
  unfold truncMarginalFst
  refine Measurable.lintegral_prod_right (f := fun (s : S) (t : T) => min (f (s, t)) 1) ?_
  exact (hf.comp (measurable_fst.prodMk measurable_snd)).min measurable_const

/-- The truncated marginal `truncMarginalSnd` of a measurable function is measurable. -/
lemma measurable_truncMarginalSnd {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure S} [SFinite μ] {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    Measurable (truncMarginalSnd μ f) := by
  unfold truncMarginalSnd
  refine Measurable.lintegral_prod_left (f := fun (s : S) (t : T) => min (f (s, t)) 1) ?_
  exact (hf.comp (measurable_fst.prodMk measurable_snd)).min measurable_const

end Kallenberg.Internal.PointProcesses
