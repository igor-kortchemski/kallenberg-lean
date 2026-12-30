/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.DissectionPartitions
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Probability.Martingale.Convergence

/-! # Auxiliary results

Differentiation along a dissection system, and hitting probabilities of small cells.

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.LocalPalmApproximation`.

* `ae_tendsto_measure_div_rnDeriv` is the differentiation of measures along a dissection system. It
  is a case of the convergence of martingales.
* `crowdedSet I k μ` is the union of the cells `B` of level `k` with `μ B ≠ 1`. For a simple point
  measure `μ`, its mass in a cell of finite mass tends to `0`.
* `ae_tendsto_measure_apply_div_intensity_of_absolutelyContinuous` is the main result, for a second
  measure `Q ≪ P` on `Ω`. With `Q = P` it gives `ae_tendsto_measure_apply_div_intensity`, and with
  `Q = η P` the weighted version `ae_tendsto_setLIntegral_div_intensity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### Cells of a dissection system -/

section Cells

variable {S : Type*} [MeasurableSpace S] [Bornology S] {I : ℕ → ℕ → Set S}

private lemma dissectionCellIndex_preimage (hI : IsDissectionSystem I) (n : ℕ) (T : Set ℕ) : dissectionCellIndex hI n ⁻¹' T = ⋃ j ∈ T, I n j := by
  ext s
  simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
  refine ⟨fun h ↦ ⟨_, h, mem_dissectionCellIndex hI n s⟩, ?_⟩
  rintro ⟨j, hj, hs⟩
  rwa [dissectionCellIndex_eq_of_mem hI hs]

private lemma dissectionCellIndex_preimage_singleton (hI : IsDissectionSystem I) (n j : ℕ) : dissectionCellIndex hI n ⁻¹' {j} = I n j := by
  simp [dissectionCellIndex_preimage]

private lemma measurable_dissectionCellIndex (hI : IsDissectionSystem I) (n : ℕ) : Measurable (dissectionCellIndex hI n) := by
  intro T _
  rw [dissectionCellIndex_preimage]
  exact MeasurableSet.biUnion T.to_countable fun j _ ↦ hI.measurableSet n j

/-- The filtration of the partitions of a dissection system. -/
private noncomputable def cellFiltration (hI : IsDissectionSystem I) : Filtration ℕ ‹MeasurableSpace S› where
  seq n := MeasurableSpace.comap (dissectionCellIndex hI n) ⊤
  mono' := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    choose φ hφ using hI.nested n
    have h : dissectionCellIndex hI n = φ ∘ dissectionCellIndex hI (n + 1) := by
      funext s
      exact dissectionCellIndex_eq_of_mem hI (hφ _ (mem_dissectionCellIndex hI (n + 1) s))
    rintro _ ⟨T, _, rfl⟩
    exact ⟨φ ⁻¹' T, trivial, by rw [h, Set.preimage_comp]⟩
  le' n := (measurable_dissectionCellIndex hI n).comap_le

private lemma iSup_cellFiltration (hI : IsDissectionSystem I) : ⨆ n, cellFiltration hI n = ‹MeasurableSpace S› := by
  refine le_antisymm (iSup_le fun n ↦ (cellFiltration hI).le n) ?_
  conv_lhs => rw [← hI.generateFrom_eq]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨n, j, rfl⟩
  exact le_iSup (fun n ↦ cellFiltration hI n) n _ ⟨{j}, trivial, dissectionCellIndex_preimage_singleton hI n j⟩

omit [Bornology S] in
/-- For any measure, almost every point is outside all the cells of mass `0`. -/
theorem ae_forall_dissectionSystem_measure_ne_zero (I : ℕ → ℕ → Set S) (μ : Measure S) : ∀ᵐ s ∂μ, ∀ n j, s ∈ I n j → μ (I n j) ≠ 0 := by
  rw [ae_all_iff]
  intro n
  rw [ae_all_iff]
  intro j
  by_cases h : μ (I n j) = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with s hs hs' using absurd hs' hs
  · exact ae_of_all _ fun _ _ ↦ h

/-- A measure is σ-finite if almost every point is in a cell of finite mass. The measure `μ` that
decides what is almost sure can be larger. -/
theorem sigmaFinite_of_ae_mem_dissectionSystem (hI : IsDissectionSystem I) {μ ρ : Measure S} (hρ : ρ ≪ μ)
    (h : ∀ᵐ s ∂μ, ∃ n j, s ∈ I n j ∧ ρ (I n j) ≠ ∞) : SigmaFinite ρ := by
  let F : Set (Set S) := {A | ∃ p : ℕ × ℕ, A = I p.1 p.2 ∧ ρ (I p.1 p.2) ≠ ∞}
  have hF : F.Countable := by
    refine (Set.countable_range fun p : ℕ × ℕ ↦ I p.1 p.2).mono ?_
    rintro _ ⟨p, rfl, -⟩
    exact ⟨p, rfl⟩
  have hFm : MeasurableSet (⋃₀ F) := by
    refine MeasurableSet.sUnion hF ?_
    rintro _ ⟨p, rfl, -⟩
    exact hI.measurableSet _ _
  have h0 : ρ (⋃₀ F)ᶜ = 0 := by
    refine hρ ?_
    rw [← mem_ae_iff]
    filter_upwards [h] with s hs
    obtain ⟨n, j, hs, hfin⟩ := hs
    exact Set.mem_sUnion.2 ⟨_, ⟨(n, j), rfl, hfin⟩, hs⟩
  refine Measure.sigmaFinite_of_countable (S := insert (⋃₀ F)ᶜ F) (hF.insert _) ?_ ?_
  · rintro A (rfl | ⟨p, rfl, hp⟩)
    · simp [h0]
    · exact hp.lt_top
  · rw [Set.sUnion_insert, Set.compl_union_self]

end Cells

/-! ### Differentiation along a dissection system -/

section Differentiation

variable {S : Type*} [MeasurableSpace S] [Bornology S] {I : ℕ → ℕ → Set S}

/-- The averages of an integrable function on the cells that contain `s` tend to its value at `s`,
for almost every `s`. -/
private lemma ae_tendsto_setLIntegral_div (hI : IsDissectionSystem I) {μ : Measure S} {f : S → ℝ≥0∞} (hf : Measurable f) {m i : ℕ}
    (hμ : μ (I m i) ≠ ∞) (hfi : ∫⁻ x in I m i, f x ∂μ ≠ ∞) :
    ∀ᵐ s ∂(μ.restrict (I m i)), ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) →
      Tendsto (fun n ↦ (∫⁻ x in I n (j n), f x ∂μ) / μ (I n (j n))) atTop (𝓝 (f s)) := by
  have : IsFiniteMeasure (μ.restrict (I m i)) := ⟨by rw [Measure.restrict_apply_univ]; exact hμ.lt_top⟩
  set ν := μ.restrict (I m i) with hν
  set g : S → ℝ := fun x ↦ (f x).toReal
  have hg : Integrable g ν := integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfi
  have h1 := hg.tendsto_ae_condExp (ℱ := cellFiltration hI)
    (by rw [iSup_cellFiltration hI]; exact hf.ennreal_toReal.stronglyMeasurable)
  filter_upwards [h1, ae_forall_dissectionSystem_measure_ne_zero I ν, ae_lt_top hf hfi, ae_restrict_mem (hI.measurableSet m i)]
    with s h1 h2 h3 h4 j hj
  have key : ∀ n, m ≤ n → ENNReal.ofReal ((ν[g | cellFiltration hI n]) s) = (∫⁻ x in I n (j n), f x ∂μ) / μ (I n (j n)) := by
    intro n hn
    have hsub : I n (j n) ⊆ I m i := dissectionSystem_subset_of_le hI hn (hj n) h4
    have hr : ν.restrict (I n (j n)) = μ.restrict (I n (j n)) := Measure.restrict_restrict_of_subset hsub
    have hνI : ν (I n (j n)) = μ (I n (j n)) := Measure.restrict_eq_self _ hsub
    have h0 : μ (I n (j n)) ≠ 0 := hνI ▸ h2 n _ (hj n)
    have htop : μ (I n (j n)) ≠ ∞ := measure_ne_top_of_subset hsub hμ
    have hftop : ∫⁻ x in I n (j n), f x ∂μ ≠ ∞ := ne_top_of_le_ne_top hfi (lintegral_mono_set hsub)
    obtain ⟨h, -, hh⟩ := (stronglyMeasurable_condExp (μ := ν) (m := cellFiltration hI n) (f := g)).exists_eq_measurable_comp
    have hhs : (ν[g | cellFiltration hI n]) s = h (j n) := by rw [hh, Function.comp_apply, dissectionCellIndex_eq_of_mem hI (hj n)]
    have hint : ∫ x in I n (j n), (ν[g | cellFiltration hI n]) x ∂ν = ∫ x in I n (j n), g x ∂ν :=
      setIntegral_condExp ((cellFiltration hI).le n) hg ⟨{j n}, trivial, dissectionCellIndex_preimage_singleton hI n (j n)⟩
    have hL : ∫ x in I n (j n), (ν[g | cellFiltration hI n]) x ∂ν = (μ (I n (j n))).toReal * h (j n) := by
      rw [setIntegral_congr_fun (g := fun _ ↦ h (j n)) (hI.measurableSet n (j n))
        (fun x hx ↦ by simp only [hh, Function.comp_apply, dissectionCellIndex_eq_of_mem hI hx]), setIntegral_const, smul_eq_mul, measureReal_def, hνI]
    have hR : ∫ x in I n (j n), g x ∂ν = (∫⁻ x in I n (j n), f x ∂μ).toReal := by
      rw [hr]
      exact integral_toReal hf.aemeasurable (ae_lt_top hf hftop)
    have hpos : 0 < (μ (I n (j n))).toReal := ENNReal.toReal_pos h0 htop
    have hq : h (j n) = ((∫⁻ x in I n (j n), f x ∂μ) / μ (I n (j n))).toReal := by
      rw [ENNReal.toReal_div, eq_div_iff hpos.ne', mul_comm, ← hL, hint, hR]
    rw [hhs, hq, ENNReal.ofReal_toReal (ENNReal.div_ne_top hftop h0)]
  have h5 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_toReal h3.ne] at h5
  exact h5.congr' ((eventually_ge_atTop m).mono key)

/-- [kallenberg2021], used for Theorem 31.9: differentiation along a dissection system, in one cell.
If `ρ ≪ μ` are finite on the cell `I m i`, then, for almost every `s` in this cell, the ratios
`ρ B / μ B` tend to `(dρ/dμ)(s)`, as `B` runs through the cells that contain `s`. -/
theorem ae_restrict_tendsto_measure_div_rnDeriv (hI : IsDissectionSystem I) {μ ρ : Measure S} [SigmaFinite μ] [SFinite ρ] (hρ : ρ ≪ μ)
    {m i : ℕ} (hμi : μ (I m i) ≠ ∞) (hρi : ρ (I m i) ≠ ∞) :
    ∀ᵐ s ∂(μ.restrict (I m i)), ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) →
      Tendsto (fun n ↦ ρ (I n (j n)) / μ (I n (j n))) atTop (𝓝 (ρ.rnDeriv μ s)) := by
  have h := ae_tendsto_setLIntegral_div hI (Measure.measurable_rnDeriv ρ μ) hμi (by rwa [Measure.setLIntegral_rnDeriv hρ])
  simpa only [Measure.setLIntegral_rnDeriv hρ] using h

/-- A property that holds almost everywhere in each cell of a countable family holds almost
everywhere on their union. -/
theorem ae_of_forall_ae_restrict_dissectionSystem (hI : IsDissectionSystem I) {μ : Measure S} {p : S → Prop} {q : ℕ → ℕ → Prop}
    (hq : ∀ᵐ s ∂μ, ∃ n j, s ∈ I n j ∧ q n j) (h : ∀ n j, q n j → ∀ᵐ s ∂(μ.restrict (I n j)), p s) : ∀ᵐ s ∂μ, p s := by
  have h' : ∀ᵐ s ∂μ, ∀ n j, q n j → s ∈ I n j → p s := by
    simp only [ae_all_iff]
    exact fun n j hnj ↦ (ae_restrict_iff' (hI.measurableSet n j)).1 (h n j hnj)
  filter_upwards [hq, h'] with s ⟨n, j, hs, hnj⟩ h'
  exact h' n j hnj hs

/-- If almost every point is in a cell where `μ` is finite, and in one where `ρ` is finite, then
almost every point is in a cell where both are finite. -/
theorem ae_exists_mem_dissectionSystem_ne_top_and_ne_top (hI : IsDissectionSystem I) {μ ρ : Measure S}
    (hμ : ∀ᵐ s ∂μ, ∃ n j, s ∈ I n j ∧ μ (I n j) ≠ ∞) (hρ : ∀ᵐ s ∂μ, ∃ n j, s ∈ I n j ∧ ρ (I n j) ≠ ∞) :
    ∀ᵐ s ∂μ, ∃ n j, s ∈ I n j ∧ μ (I n j) ≠ ∞ ∧ ρ (I n j) ≠ ∞ := by
  filter_upwards [hμ, hρ] with s ⟨n, j, hs, hn⟩ ⟨n', j', hs', hn'⟩
  rcases le_total n n' with h | h
  · exact ⟨n', j', hs', measure_ne_top_of_subset (dissectionSystem_subset_of_le hI h hs' hs) hn, hn'⟩
  · exact ⟨n, j, hs, hn, measure_ne_top_of_subset (dissectionSystem_subset_of_le hI h hs hs') hn'⟩

/-- [kallenberg2021], used for Theorem 31.9: differentiation along a dissection system. If `ρ ≪ μ`,
and if almost every point is in a cell where `μ` is finite, and in one where `ρ` is finite, then,
for almost every `s`, the ratios `ρ B / μ B` tend to `(dρ/dμ)(s)`, as `B` runs through the cells
that contain `s`. -/
theorem ae_tendsto_measure_div_rnDeriv (hI : IsDissectionSystem I) {μ ρ : Measure S} (hρμ : ρ ≪ μ)
    (hμ : ∀ᵐ s ∂μ, ∃ n j, s ∈ I n j ∧ μ (I n j) ≠ ∞) (hρ : ∀ᵐ s ∂μ, ∃ n j, s ∈ I n j ∧ ρ (I n j) ≠ ∞) :
    ∀ᵐ s ∂μ, ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) → Tendsto (fun n ↦ ρ (I n (j n)) / μ (I n (j n))) atTop (𝓝 (ρ.rnDeriv μ s)) := by
  have : SigmaFinite μ := sigmaFinite_of_ae_mem_dissectionSystem hI Measure.AbsolutelyContinuous.rfl hμ
  have : SigmaFinite ρ := sigmaFinite_of_ae_mem_dissectionSystem hI hρμ hρ
  exact ae_of_forall_ae_restrict_dissectionSystem hI (ae_exists_mem_dissectionSystem_ne_top_and_ne_top hI hμ hρ)
    fun n j h ↦ ae_restrict_tendsto_measure_div_rnDeriv hI hρμ h.1 h.2

end Differentiation

/-! ### The points that are not alone in their cell -/

section Crowded

variable {S : Type*} [MeasurableSpace S] [Bornology S] {I : ℕ → ℕ → Set S}

/-- The union of the cells `B` of level `k` with `μ B ≠ 1`. For a point measure `μ`, the points of
`μ` in this set are those that are not alone in their cell. -/
def crowdedSet (I : ℕ → ℕ → Set S) (k : ℕ) (μ : Measure S) : Set S := ⋃ j ∈ {j | μ (I k j) ≠ 1}, I k j

/-- A point is in `crowdedSet I k μ` if and only if its cell of level `k` has a mass different from
`1`. -/
theorem mem_crowdedSet_iff (hI : IsDissectionSystem I) {k j : ℕ} {μ : Measure S} {s : S} (hs : s ∈ I k j) :
    s ∈ crowdedSet I k μ ↔ μ (I k j) ≠ 1 := by
  simp only [crowdedSet, Set.mem_iUnion, exists_prop]
  refine ⟨?_, fun h ↦ ⟨j, h, hs⟩⟩
  rintro ⟨i, hi, hsi⟩
  rwa [dissectionSystem_index_unique hI hs hsi]

/-- The set `crowdedSet I k μ` is measurable. -/
theorem measurableSet_crowdedSet (hI : IsDissectionSystem I) (k : ℕ) (μ : Measure S) : MeasurableSet (crowdedSet I k μ) :=
  MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hI.measurableSet k j

/-- The map `μ ↦ 1_U μ`, where `U = crowdedSet I k μ`, is measurable. -/
theorem measurable_restrict_crowdedSet (hI : IsDissectionSystem I) (k : ℕ) :
    Measurable fun μ : Measure S ↦ μ.restrict (crowdedSet I k μ) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have h : (fun μ : Measure S ↦ μ.restrict (crowdedSet I k μ) A) = fun μ ↦ ∑' j, if μ (I k j) = 1 then 0 else μ (A ∩ I k j) := by
    funext μ
    have hU : A ∩ crowdedSet I k μ = ⋃ j, if μ (I k j) = 1 then ∅ else A ∩ I k j := by
      ext s
      obtain ⟨j, hj⟩ := exists_mem_dissectionSystem hI k s
      rw [Set.mem_inter_iff, mem_crowdedSet_iff hI hj, Set.mem_iUnion]
      refine ⟨fun h ↦ ⟨j, by simp [h.1, h.2, hj]⟩, ?_⟩
      rintro ⟨i, hi⟩
      split_ifs at hi with h1
      · exact hi.elim
      · exact ⟨hi.1, by rwa [dissectionSystem_index_unique hI hj hi.2]⟩
    rw [Measure.restrict_apply hA, hU, measure_iUnion]
    · refine tsum_congr fun j ↦ ?_
      split_ifs <;> simp
    · intro i j hij
      refine (hI.pairwise_disjoint k hij).mono ?_ ?_ <;> dsimp only <;> split_ifs <;> simp
    · intro j
      split_ifs
      exacts [MeasurableSet.empty, hA.inter (hI.measurableSet k j)]
  rw [h]
  refine Measurable.tsum fun j ↦ Measurable.ite ?_ measurable_const (Measure.measurable_coe (hA.inter (hI.measurableSet k j)))
  exact Measure.measurable_coe (hI.measurableSet k j) (measurableSet_singleton 1)

/-- For a point measure `μ` and a cell `B` of level `n ≥ k`, one has `μ B ≤ 1{μ B = 1} + μ (B ∩ U)`,
where `U = crowdedSet I k μ`. -/
theorem apply_le_indicator_add_crowdedSet (hI : IsDissectionSystem I) {μ : Measure S} (hμ : μ.IsPointMeasure) {k n : ℕ} (hkn : k ≤ n) (j : ℕ) :
    μ (I n j) ≤ {ν : Measure S | ν (I n j) = 1}.indicator 1 μ + μ.restrict (crowdedSet I k μ) (I n j) := by
  rcases (I n j).eq_empty_or_nonempty with h0 | ⟨s, hs⟩
  · simp [h0]
  obtain ⟨i, hi⟩ := exists_mem_dissectionSystem hI k s
  have hsub := dissectionSystem_subset_of_le hI hkn hs hi
  by_cases h1 : μ (I k i) = 1
  · obtain ⟨N, hN⟩ := hμ _ (hI.measurableSet n j) (hI.isBounded n j)
    have hle : μ (I n j) ≤ 1 := h1 ▸ measure_mono hsub
    have hN1 : N ≤ 1 := by rw [hN] at hle; exact_mod_cast hle
    interval_cases N
    · simp [hN]
    · have hmem : μ ∈ {ν : Measure S | ν (I n j) = 1} := by simpa using hN
      rw [Set.indicator_of_mem hmem]
      exact hle.trans (by simp)
  · have hsub' : I n j ⊆ crowdedSet I k μ := fun x hx ↦ (mem_crowdedSet_iff hI (hsub hx)).2 h1
    rw [Measure.restrict_eq_self _ hsub']
    exact le_add_self

/-- For a simple point measure `μ`, the mass in a cell of the points that are not alone in their
cell of level `k` tends to `0`, as `k → ∞`. -/
theorem tendsto_restrict_crowdedSet [StandardBorelSpace S] (hI : IsDissectionSystem I) {μ : Measure S} (hμ : μ.IsBoundedlyFinite)
    (hs : μ.IsSimplePointMeasure) (m i : ℕ) : Tendsto (fun k ↦ μ.restrict (crowdedSet I k μ) (I m i)) atTop (𝓝 0) := by
  have hC := hμ.measure_lt_top_of_isBounded (hI.isBounded m i)
  have : IsFiniteMeasure (μ.restrict (I m i)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h : ∀ᵐ s ∂(μ.restrict (I m i)), ∀ᶠ k in atTop, s ∈ crowdedSet I k μ ↔ s ∈ (∅ : Set S) := by
    filter_upwards [ae_restrict_of_ae (ae_forall_dissectionSystem_measure_ne_zero I μ)] with s h0
    have hanti : Antitone fun k ↦ I k (dissectionCellIndex hI k s) := fun k l hkl ↦
      dissectionSystem_subset_of_le hI hkl (mem_dissectionCellIndex hI l s) (mem_dissectionCellIndex hI k s)
    have hinter : ⋂ k, I k (dissectionCellIndex hI k s) = {s} := by
      refine Set.Subset.antisymm (fun t ht ↦ ?_) (Set.singleton_subset_iff.2 (Set.mem_iInter.2 fun k ↦ mem_dissectionCellIndex hI k s))
      exact (eq_of_mem_same_dissectionSystem_cell hI fun n ↦ ⟨_, mem_dissectionCellIndex hI n s, Set.mem_iInter.1 ht n⟩).symm
    have hlim : Tendsto (fun k ↦ μ (I k (dissectionCellIndex hI k s))) atTop (𝓝 (μ {s})) := by
      rw [← hinter]
      exact tendsto_measure_iInter_atTop (fun k ↦ (hI.measurableSet k _).nullMeasurableSet) hanti
        ⟨0, (hμ.measure_lt_top_of_isBounded (hI.isBounded 0 _)).ne⟩
    have hlt : μ {s} < 2 := by rcases hs.2 s with h | h <;> rw [h] <;> norm_num
    filter_upwards [hlim.eventually_lt_const hlt] with k hk
    rw [mem_crowdedSet_iff hI (mem_dissectionCellIndex hI k s)]
    simp only [Set.mem_empty_iff_false, iff_false, not_not]
    obtain ⟨N, hN⟩ := hs.1 _ (hI.measurableSet k (dissectionCellIndex hI k s)) (hI.isBounded k _)
    have hN0 := h0 k _ (mem_dissectionCellIndex hI k s)
    rw [hN] at hk hN0 ⊢
    have h2 : N < 2 := by exact_mod_cast hk
    have h3 : N ≠ 0 := by exact_mod_cast hN0
    have h4 : N = 1 := by omega
    simp [h4]
  have h' := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ.restrict (I m i)) atTop MeasurableSet.empty
    (fun k ↦ measurableSet_crowdedSet hI k μ) h
  rw [measure_empty] at h'
  refine h'.congr fun k ↦ ?_
  rw [Measure.restrict_apply (measurableSet_crowdedSet hI k μ), Measure.restrict_apply (hI.measurableSet m i), Set.inter_comm]

end Crowded

/-! ### Hitting probabilities of small cells -/

section Hitting

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [MeasurableSpace S] [Bornology S] {ξ : Ω → Measure S}
  {I : ℕ → ℕ → Set S}

omit [Bornology S] in
/-- The intensity for `Q ≪ P` is absolutely continuous with respect to the intensity for `P`. -/
theorem bind_absolutelyContinuous_bind (hξ : Measurable ξ) (hQ : Q ≪ P) : Q.bind ξ ≪ P.bind ξ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h ↦ ?_
  rw [Measure.bind_apply hA hξ.aemeasurable] at h ⊢
  have hm : Measurable fun ω ↦ ξ ω A := (Measure.measurable_coe hA).comp hξ
  rw [lintegral_eq_zero_iff hm] at h ⊢
  exact hQ.ae_le h

/-- [kallenberg2021], used for Theorem 31.9: for a point process `ξ` and a cell `B` of level
`n ≥ k`, `Q{ξ B = 1} ≤ Q{ξ B > 0} ≤ E ξ B ≤ Q{ξ B = 1} + E ξ (B ∩ U_k)`, where `U_k` is the union of
the cells of level `k` that do not have mass `1`. The expectations are for a measure `Q` on `Ω`,
which can be `η P`, for a weight `η`. -/
theorem measure_apply_eq_one_le_and_le (hI : IsDissectionSystem I) (hξ : Measurable ξ) (hpt : ∀ᵐ ω ∂Q, (ξ ω).IsPointMeasure) {k n : ℕ}
    (hkn : k ≤ n) (j : ℕ) :
    Q {ω | ξ ω (I n j) = 1} ≤ Q {ω | 0 < ξ ω (I n j)} ∧ Q {ω | 0 < ξ ω (I n j)} ≤ Q.bind ξ (I n j) ∧
      Q.bind ξ (I n j) ≤ Q {ω | ξ ω (I n j) = 1} + Q.bind (fun ω ↦ (ξ ω).restrict (crowdedSet I k (ξ ω))) (I n j) := by
  have hm : Measurable fun ω ↦ ξ ω (I n j) := (Measure.measurable_coe (hI.measurableSet n j)).comp hξ
  have hm' : Measurable fun ω ↦ (ξ ω).restrict (crowdedSet I k (ξ ω)) := (measurable_restrict_crowdedSet hI k).comp hξ
  have h1 : MeasurableSet {ω | ξ ω (I n j) = 1} := hm (measurableSet_singleton 1)
  have h2 : MeasurableSet {ω | 0 < ξ ω (I n j)} := hm measurableSet_Ioi
  rw [Measure.bind_apply (hI.measurableSet n j) hξ.aemeasurable, Measure.bind_apply (hI.measurableSet n j) hm'.aemeasurable]
  refine ⟨measure_mono fun ω hω ↦ ?_, ?_, ?_⟩
  · rw [Set.mem_ofPred_eq] at hω ⊢
    rw [hω]
    exact one_pos
  · rw [← lintegral_indicator_one h2]
    refine lintegral_mono_ae ?_
    filter_upwards [hpt] with ω hω
    obtain ⟨N, hN⟩ := hω _ (hI.measurableSet n j) (hI.isBounded n j)
    by_cases h0 : ω ∈ {ω | 0 < ξ ω (I n j)}
    · rw [Set.indicator_of_mem h0, Pi.one_apply]
      rw [Set.mem_ofPred_eq] at h0
      rw [hN] at h0 ⊢
      have h3 : 0 < N := by exact_mod_cast h0
      exact_mod_cast h3
    · rw [Set.indicator_of_notMem h0]
      exact zero_le
  · rw [← lintegral_indicator_one h1, ← lintegral_add_left (measurable_one.indicator h1)]
    refine lintegral_mono_ae ?_
    filter_upwards [hpt] with ω hω
    exact apply_le_indicator_add_crowdedSet hI hω hkn j

/-- For a simple point process `ξ` and a cell `C` with `E ξ C < ∞`, the mean number of the points in
`C` that are not alone in their cell of level `k` tends to `0`, as `k → ∞`. The expectation is for a
measure `Q` on `Ω`. -/
theorem tendsto_bind_restrict_crowdedSet [StandardBorelSpace S] (hI : IsDissectionSystem I) (hξ : IsRandomMeasure ξ Q)
    (hsimple : ∀ᵐ ω ∂Q, (ξ ω).IsSimplePointMeasure) {n i : ℕ} (hfin : Q.bind ξ (I n i) ≠ ∞) :
    Tendsto (fun k ↦ Q.bind (fun ω ↦ (ξ ω).restrict (crowdedSet I k (ξ ω))) (I n i)) atTop (𝓝 0) := by
  have hm : ∀ k, Measurable fun ω ↦ (ξ ω).restrict (crowdedSet I k (ξ ω)) := fun k ↦
    (measurable_restrict_crowdedSet hI k).comp hξ.measurable
  rw [Measure.bind_apply (hI.measurableSet n i) hξ.measurable.aemeasurable] at hfin
  simp only [Measure.bind_apply (hI.measurableSet n i) (hm _).aemeasurable]
  have h := tendsto_lintegral_of_dominated_convergence (μ := Q) (F := fun k ω ↦ (ξ ω).restrict (crowdedSet I k (ξ ω)) (I n i))
    (f := fun _ ↦ 0) (fun ω ↦ ξ ω (I n i)) (fun k ↦ (Measure.measurable_coe (hI.measurableSet n i)).comp (hm k))
    (fun k ↦ ae_of_all _ fun ω ↦ Measure.restrict_le_self _) hfin
    (by filter_upwards [hξ.ae_isBoundedlyFinite, hsimple] with ω h1 h2 using tendsto_restrict_crowdedSet hI h1 h2 n i)
  simpa only [lintegral_zero] using h

/-- [kallenberg2021], used for Theorem 31.9 (i) and (iii): let `ξ` be a simple point process for
`P`, and let `Q ≪ P`. If almost every point is in a cell with finite `E_P ξ`, and in one with finite
`E_Q ξ`, then, for almost every `s`, the ratios `Q{ξ B = 1} / E_P ξ B` and `Q{ξ B > 0} / E_P ξ B`
tend to the density `(dE_Q ξ / dE_P ξ)(s)`, which is finite, as `B` runs through the cells that
contain `s`. -/
theorem ae_tendsto_measure_apply_div_intensity_of_absolutelyContinuous [StandardBorelSpace S] (hQ : Q ≪ P) (hξ : IsPointProcess ξ P)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hI : IsDissectionSystem I)
    (hcell : ∀ᵐ s ∂(P.bind ξ), ∃ n j, s ∈ I n j ∧ P.bind ξ (I n j) ≠ ∞)
    (hcellQ : ∀ᵐ s ∂(P.bind ξ), ∃ n j, s ∈ I n j ∧ Q.bind ξ (I n j) ≠ ∞) :
    ∀ᵐ s ∂(P.bind ξ), (Q.bind ξ).rnDeriv (P.bind ξ) s < ∞ ∧ ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) →
      Tendsto (fun n ↦ Q {ω | ξ ω (I n (j n)) = 1} / P.bind ξ (I n (j n))) atTop (𝓝 ((Q.bind ξ).rnDeriv (P.bind ξ) s)) ∧
        Tendsto (fun n ↦ Q {ω | 0 < ξ ω (I n (j n))} / P.bind ξ (I n (j n))) atTop (𝓝 ((Q.bind ξ).rnDeriv (P.bind ξ) s)) := by
  have hac : Q.bind ξ ≪ P.bind ξ := bind_absolutelyContinuous_bind hξ.measurable hQ
  have hσP : SigmaFinite (P.bind ξ) := sigmaFinite_of_ae_mem_dissectionSystem hI Measure.AbsolutelyContinuous.rfl hcell
  have hσQ : SigmaFinite (Q.bind ξ) := sigmaFinite_of_ae_mem_dissectionSystem hI hac hcellQ
  set δ : ℕ → Measure S := fun k ↦ Q.bind fun ω ↦ (ξ ω).restrict (crowdedSet I k (ξ ω)) with hδ
  have hδle : ∀ k, δ k ≤ Q.bind ξ := fun k ↦ Measure.le_iff.2 fun A hA ↦ by
    have hm : Measurable fun ω ↦ (ξ ω).restrict (crowdedSet I k (ξ ω)) := (measurable_restrict_crowdedSet hI k).comp hξ.measurable
    simp only [hδ]
    rw [Measure.bind_apply hA hm.aemeasurable, Measure.bind_apply hA hξ.measurable.aemeasurable]
    exact lintegral_mono fun ω ↦ Measure.restrict_le_self A
  have hξQ : IsRandomMeasure ξ Q := ⟨hξ.measurable, hQ.ae_le hξ.ae_isBoundedlyFinite⟩
  refine ae_of_forall_ae_restrict_dissectionSystem hI (ae_exists_mem_dissectionSystem_ne_top_and_ne_top hI hcell hcellQ) ?_
  rintro n₀ i ⟨hP, hQi⟩
  have h1 := ae_restrict_tendsto_measure_div_rnDeriv hI hac hP hQi
  have h2 : ∀ᵐ s ∂((P.bind ξ).restrict (I n₀ i)), ∀ k, ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) →
      Tendsto (fun n ↦ δ k (I n (j n)) / P.bind ξ (I n (j n))) atTop (𝓝 ((δ k).rnDeriv (P.bind ξ) s)) := by
    rw [ae_all_iff]
    intro k
    have : SigmaFinite (δ k) := Measure.sigmaFinite_of_le (Q.bind ξ) (hδle k)
    exact ae_restrict_tendsto_measure_div_rnDeriv hI ((Measure.absolutelyContinuous_of_le (hδle k)).trans hac) hP
      (ne_top_of_le_ne_top hQi (hδle k _))
  have h3 : ∀ᵐ s ∂((P.bind ξ).restrict (I n₀ i)), ⨅ k, (δ k).rnDeriv (P.bind ξ) s = 0 := by
    have hle : ∀ k, ∫⁻ s in I n₀ i, ⨅ k, (δ k).rnDeriv (P.bind ξ) s ∂(P.bind ξ) ≤ δ k (I n₀ i) := fun k ↦
      (lintegral_mono fun s ↦ iInf_le _ k).trans (Measure.setLIntegral_rnDeriv_le _)
    have h0 := le_antisymm (ge_of_tendsto' (tendsto_bind_restrict_crowdedSet hI hξQ (hQ.ae_le hsimple) hQi) hle) zero_le
    exact (lintegral_eq_zero_iff (Measurable.iInf fun k ↦ Measure.measurable_rnDeriv _ _)).1 h0
  filter_upwards [h1, h2, h3, ae_restrict_of_ae (Measure.rnDeriv_lt_top (Q.bind ξ) (P.bind ξ))] with s h1 h2 h3 h4
  refine ⟨h4, fun j hj ↦ ?_⟩
  have h1 := h1 j hj
  have hsq := fun {k n : ℕ} (hkn : k ≤ n) ↦
    measure_apply_eq_one_le_and_le (Q := Q) hI hξ.measurable (hQ.ae_le hξ.ae_isPointMeasure) hkn (j n)
  have hlow : ∀ b < (Q.bind ξ).rnDeriv (P.bind ξ) s, ∀ᶠ n in atTop, b < Q {ω | ξ ω (I n (j n)) = 1} / P.bind ξ (I n (j n)) := by
    intro b hb
    obtain ⟨k, hk⟩ := iInf_lt_iff.1 (h3.trans_lt (tsub_pos_of_lt hb))
    filter_upwards [(ENNReal.Tendsto.sub h1 (h2 k j hj) (Or.inl h4.ne)).eventually_const_lt (lt_tsub_comm.1 hk), eventually_ge_atTop k]
      with n hn hkn
    refine hn.trans_le (tsub_le_iff_right.2 ?_)
    rw [← ENNReal.add_div]
    exact ENNReal.div_le_div_right (hsq hkn).2.2 _
  have h12 : ∀ n, Q {ω | ξ ω (I n (j n)) = 1} / P.bind ξ (I n (j n)) ≤ Q {ω | 0 < ξ ω (I n (j n))} / P.bind ξ (I n (j n)) := fun n ↦
    ENNReal.div_le_div_right (hsq (le_refl n)).1 _
  have h23 : ∀ n, Q {ω | 0 < ξ ω (I n (j n))} / P.bind ξ (I n (j n)) ≤ Q.bind ξ (I n (j n)) / P.bind ξ (I n (j n)) := fun n ↦
    ENNReal.div_le_div_right (hsq (le_refl n)).2.1 _
  have hone : Tendsto (fun n ↦ Q {ω | ξ ω (I n (j n)) = 1} / P.bind ξ (I n (j n))) atTop (𝓝 ((Q.bind ξ).rnDeriv (P.bind ξ) s)) :=
    tendsto_order.2 ⟨hlow, fun b hb ↦ (h1.eventually_lt_const hb).mono fun n hn ↦ ((h12 n).trans (h23 n)).trans_lt hn⟩
  exact ⟨hone, tendsto_of_tendsto_of_tendsto_of_le_of_le hone h1 h12 h23⟩

omit [Bornology S] in
/-- The intensity of `ξ` for the measure `η P`, on a measurable set `A`, is `E(η ξ A)`. -/
theorem withDensity_bind_apply (hξ : Measurable ξ) {η : Ω → ℝ≥0∞} (hη : Measurable η) {A : Set S} (hA : MeasurableSet A) :
    (P.withDensity η).bind ξ A = ∫⁻ ω, η ω * ξ ω A ∂P := by
  rw [Measure.bind_apply hA hξ.aemeasurable]
  exact lintegral_withDensity_eq_lintegral_mul _ hη ((Measure.measurable_coe hA).comp hξ)

/-- [kallenberg2021], used for Theorem 31.9 (iii): let `ξ` be a simple point process and let
`η ≥ 0`. If almost every point is in a cell with finite `E ξ`, and in one with finite `E(η ξ)`,
then, for almost every `s`, the ratios `E(η; ξ B = 1) / E ξ B` and `E(η; ξ B > 0) / E ξ B` tend to
the density `(dE(η ξ) / dE ξ)(s)`, which is finite, as `B` runs through the cells that contain `s`.
The measure `E(η ξ)` is `(P.withDensity η).bind ξ`, see `withDensity_bind_apply`. -/
theorem ae_tendsto_setLIntegral_div_intensity [StandardBorelSpace S] (hξ : IsPointProcess ξ P)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hI : IsDissectionSystem I)
    (hcell : ∀ᵐ s ∂(P.bind ξ), ∃ n j, s ∈ I n j ∧ P.bind ξ (I n j) ≠ ∞) {η : Ω → ℝ≥0∞} (hη : Measurable η)
    (hcellη : ∀ᵐ s ∂(P.bind ξ), ∃ n j, s ∈ I n j ∧ ∫⁻ ω, η ω * ξ ω (I n j) ∂P ≠ ∞) :
    ∀ᵐ s ∂(P.bind ξ), ((P.withDensity η).bind ξ).rnDeriv (P.bind ξ) s < ∞ ∧ ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) →
      Tendsto (fun n ↦ (∫⁻ ω in {ω | ξ ω (I n (j n)) = 1}, η ω ∂P) / P.bind ξ (I n (j n))) atTop
          (𝓝 (((P.withDensity η).bind ξ).rnDeriv (P.bind ξ) s)) ∧
        Tendsto (fun n ↦ (∫⁻ ω in {ω | 0 < ξ ω (I n (j n))}, η ω ∂P) / P.bind ξ (I n (j n))) atTop
          (𝓝 (((P.withDensity η).bind ξ).rnDeriv (P.bind ξ) s)) := by
  have hm : ∀ n j, Measurable fun ω ↦ ξ ω (I n j) := fun n j ↦ (Measure.measurable_coe (hI.measurableSet n j)).comp hξ.measurable
  have h1 : ∀ n j, P.withDensity η {ω | ξ ω (I n j) = 1} = ∫⁻ ω in {ω | ξ ω (I n j) = 1}, η ω ∂P := fun n j ↦
    withDensity_apply _ (hm n j (measurableSet_singleton 1))
  have h2 : ∀ n j, P.withDensity η {ω | 0 < ξ ω (I n j)} = ∫⁻ ω in {ω | 0 < ξ ω (I n j)}, η ω ∂P := fun n j ↦
    withDensity_apply _ (hm n j measurableSet_Ioi)
  simp only [← h1, ← h2]
  refine ae_tendsto_measure_apply_div_intensity_of_absolutelyContinuous (withDensity_absolutelyContinuous P η) hξ hsimple hI hcell ?_
  simpa only [withDensity_bind_apply hξ.measurable hη (hI.measurableSet _ _)] using hcellη

/-- If almost every point `s` is in a cell of finite mass, then, for almost every `s`, the cells
that contain `s` have a mass different from `0` and from `∞` at all fine enough levels. -/
theorem ae_eventually_dissectionSystem_ne_zero_and_ne_top (hI : IsDissectionSystem I) {μ : Measure S}
    (hcell : ∀ᵐ s ∂μ, ∃ n j, s ∈ I n j ∧ μ (I n j) ≠ ∞) :
    ∀ᵐ s ∂μ, ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) → ∀ᶠ n in atTop, μ (I n (j n)) ≠ 0 ∧ μ (I n (j n)) ≠ ∞ := by
  filter_upwards [hcell, ae_forall_dissectionSystem_measure_ne_zero I μ] with s ⟨n₀, i, hs, hfin⟩ h0 j hj
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact ⟨h0 n _ (hj n), measure_ne_top_of_subset (dissectionSystem_subset_of_le hI hn (hj n) hs) hfin⟩

end Hitting

/-! ### The equivalence of the hitting probabilities and the intensity -/

section Target

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
  [Bornology S] {ξ : Ω → Measure S} {I : ℕ → ℕ → Set S}

omit [IsProbabilityMeasure P] in
/-- Step for Theorem 31.9 (i) of [kallenberg2021], for any measure `P`: for a simple point process
`ξ` and a dissection system `I`, for almost every `s` for `E ξ`, the masses `P{ξ B > 0}` and
`P{ξ B = 1}` are equivalent to `E ξ B`, as `B` runs through the sets `I n (j n)` that contain `s`.
-/
theorem ae_tendsto_measure_apply_div_intensity_of_measure (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hI : IsDissectionSystem I) (hcell : ∀ᵐ s ∂(P.bind ξ), ∃ n j, s ∈ I n j ∧ P.bind ξ (I n j) ≠ ∞) :
    ∀ᵐ s ∂(P.bind ξ), ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) →
      Tendsto (fun n ↦ P {ω | 0 < ξ ω (I n (j n))} / P {ω | ξ ω (I n (j n)) = 1}) atTop (𝓝 1) ∧
        Tendsto (fun n ↦ P {ω | ξ ω (I n (j n)) = 1} / P.bind ξ (I n (j n))) atTop (𝓝 1) := by
  have : SigmaFinite (P.bind ξ) := sigmaFinite_of_ae_mem_dissectionSystem hI Measure.AbsolutelyContinuous.rfl hcell
  filter_upwards [ae_tendsto_measure_apply_div_intensity_of_absolutelyContinuous Measure.AbsolutelyContinuous.rfl hξ hsimple hI hcell hcell,
    Measure.rnDeriv_self (P.bind ξ), ae_eventually_dissectionSystem_ne_zero_and_ne_top hI hcell] with s h1 h2 h3 j hj
  obtain ⟨ha, hb⟩ := h1.2 j hj
  rw [h2] at ha hb
  refine ⟨?_, ha⟩
  have h := ENNReal.Tendsto.div hb (Or.inl one_ne_zero) ha (Or.inl ENNReal.one_ne_top)
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [h3 j hj] with n hn
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 hn.1)) (Or.inr (ENNReal.inv_ne_zero.2 hn.2)),
    inv_inv, mul_mul_mul_comm, ENNReal.inv_mul_cancel hn.1 hn.2, mul_one, div_eq_mul_inv]

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Theorem 31.9 (i): for a simple point process `ξ` and a dissection system `I`,
for almost every `s` for `E ξ`, the probabilities `P{ξ B > 0}` and `P{ξ B = 1}` are equivalent to
`E ξ B`, as `B` runs through the sets `I n (j n)` that contain `s`. The hypothesis `hcell` says that
almost every `s` is in some set of the system with finite intensity. -/
theorem ae_tendsto_measure_apply_div_intensity (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hI : IsDissectionSystem I) (hcell : ∀ᵐ s ∂(P.bind ξ), ∃ n j, s ∈ I n j ∧ P.bind ξ (I n j) ≠ ∞) :
    ∀ᵐ s ∂(P.bind ξ), ∀ j : ℕ → ℕ, (∀ n, s ∈ I n (j n)) →
      Tendsto (fun n ↦ P {ω | 0 < ξ ω (I n (j n))} / P {ω | ξ ω (I n (j n)) = 1}) atTop (𝓝 1) ∧
        Tendsto (fun n ↦ P {ω | ξ ω (I n (j n)) = 1} / P.bind ξ (I n (j n))) atTop (𝓝 1) :=
  ae_tendsto_measure_apply_div_intensity_of_measure hξ hsimple hI hcell

end Target

end Kallenberg.Internal.PalmMeasures
