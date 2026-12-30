/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.VagueRelativeCompactness
public import Kallenberg.Internal.VagueConvergence.WeakVagueTopology
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results: tightness of random measures for the vague topology

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueCompactness`.

The tightness of the laws on `𝓜_S` is reduced to the description of the relatively compact subsets
of `𝓜_S` (`isCompact_closure_boundedlyFiniteMeasure_iff`), by a truncated form of Markov's
inequality and a union bound. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

/-! ### Truncated expectations -/

section Truncation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ≥0∞}

/-- Markov's inequality for a truncated variable: if `E (X ∧ 1) ≤ η δ` with `0 < η ≤ 1`, then
`P {X > η} ≤ δ`. -/
theorem measure_lt_le_of_lintegral_min_one_le (hX : AEMeasurable X P) {η δ : ℝ≥0∞} (h0 : η ≠ 0) (h1 : η ≤ 1)
    (h : ∫⁻ ω, min (X ω) 1 ∂P ≤ η * δ) : P {ω | η < X ω} ≤ δ := by
  have hsub : {ω | η < X ω} ⊆ {ω | η ≤ min (X ω) 1} := fun ω hω ↦ le_min (le_of_lt hω) h1
  have hmarkov : η * P {ω | η ≤ min (X ω) 1} ≤ η * δ :=
    (mul_meas_ge_le_lintegral₀ (hX.min aemeasurable_const) η).trans h
  exact (measure_mono hsub).trans ((ENNReal.mul_le_mul_iff_right h0 (ne_top_of_le_ne_top ENNReal.one_ne_top h1)).1 hmarkov)

/-- If `X ≤ ε` almost surely outside of an event `E`, then `E (X ∧ 1) ≤ ε + P E`. The set `E` need
not be measurable. -/
theorem lintegral_min_one_le_add [IsProbabilityMeasure P] {E : Set Ω} {ε : ℝ≥0∞} (h : ∀ᵐ ω ∂P, ω ∉ E → X ω ≤ ε) :
    ∫⁻ ω, min (X ω) 1 ∂P ≤ ε + P E := by
  calc ∫⁻ ω, min (X ω) 1 ∂P ≤ ∫⁻ ω, (ε + E.indicator (fun _ ↦ 1) ω) ∂P := by
        refine lintegral_mono_ae (h.mono fun ω hω ↦ ?_)
        by_cases hE : ω ∈ E
        · rw [Set.indicator_of_mem hE]
          exact (min_le_right _ _).trans le_add_self
        · exact ((min_le_left _ _).trans (hω hE)).trans le_self_add
    _ = ε + ∫⁻ ω, E.indicator (fun _ ↦ 1) ω ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ε + P E := by
        gcongr
        exact (lintegral_indicator_const_le E 1).trans (one_mul _).le

end Truncation

/-! ### Bounds along an exhaustion give relative compactness -/

section Compactness

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- A sufficient condition of vague relative compactness along the exhaustion `S_n` of the space by
bounded sets: `μ S_n ≤ r_n` and `μ (S_n \ K_n) ≤ η_n` for all `n`, with constants `r_n < ∞`, compact
sets `K_n` and `η_n → 0` that do not depend on `μ`. -/
theorem isCompact_closure_of_forall_measure_seq_le {r : ℕ → ℝ≥0} {K : ℕ → Set S} (hK : ∀ n, IsCompact (K n)) {η : ℕ → ℝ≥0∞}
    (hη : Tendsto η atTop (𝓝 0)) :
    IsCompact (closure {μ : BoundedlyFiniteMeasure S | ∀ n, (μ : Measure S) (LocalizedSpace.seq S n) ≤ r n ∧
      (μ : Measure S) (LocalizedSpace.seq S n \ K n) ≤ η n}) := by
  refine isCompact_closure_boundedlyFiniteMeasure_iff.2 ⟨fun B _ hb ↦ ?_, fun B _ hb ↦ ?_⟩
  · obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hb
    exact (iSup₂_le fun μ hμ ↦ (measure_mono hn).trans (hμ n).1).trans_lt ENNReal.coe_lt_top
  · obtain ⟨N, hN⟩ := LocalizedSpace.exists_subset_seq hb
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) zero_le
    obtain ⟨n, hn, hnN⟩ := ((hη.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop N)).exists
    refine iInf₂_le_of_le (K n) (hK n) (iSup₂_le fun μ hμ ↦ ?_)
    exact (measure_mono (Set.sdiff_subset_sdiff_left (hN.trans (LocalizedSpace.monotone_seq hnN)))).trans ((hμ n).2.trans hn.le)

end Compactness

/-! ### Tightness -/

section Tightness

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {A : Type*}
  {Ω : A → Type*} {m : ∀ a, MeasurableSpace (Ω a)} {P : ∀ a, Measure (Ω a)} [∀ a, IsProbabilityMeasure (P a)]
  {ξ : ∀ a, Ω a → Measure S}

/-- [kallenberg2021], Theorem 23.15, first part: a family of random measures `ξ_a` on a separable,
complete metric space is vaguely tight iff, for every bounded measurable set `B`,
`sup_a P {ξ_a B > r} → 0` as `r → ∞`, and `inf_K sup_a E (ξ_a (B \ K) ∧ 1) = 0`, where `K` runs
through the compact sets. The family is arbitrary, and each `ξ_a` may have its own probability
space. -/
theorem isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral (hξ : ∀ a, IsRandomMeasure (ξ a) (P a)) :
    IsVaguelyTight ξ P ↔
      (∀ B, MeasurableSet B → Bornology.IsBounded B →
        Tendsto (fun r : ℝ≥0 ↦ ⨆ a, P a {ω | (r : ℝ≥0∞) < ξ a ω B}) atTop (𝓝 0)) ∧
      ∀ B, MeasurableSet B → Bornology.IsBounded B →
        ⨅ (K : Set S) (_ : IsCompact K), ⨆ a, ∫⁻ ω, min (ξ a ω (B \ K)) 1 ∂P a = 0 := by
  have hver : ∀ a, ∀ᵐ ω ∂P a, ((ξ a ω).boundedlyFiniteVersion : Measure S) = ξ a ω :=
    fun a ↦ (hξ a).ae_isBoundedlyFinite.mono fun ω hω ↦ coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
  rw [isVaguelyTight_iff hξ]
  constructor
  · intro h
    have hex : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : Set (BoundedlyFiniteMeasure S), IsCompact (closure M) ∧
        ∀ a, P a {ω | (ξ a ω).boundedlyFiniteVersion ∉ M} ≤ ε := by
      intro ε hε
      have := t2Space_boundedlyFiniteMeasure (S := S)
      rw [← h] at hε
      obtain ⟨M, hM'⟩ := iInf_lt_iff.1 hε
      obtain ⟨hM, hMε⟩ := iInf_lt_iff.1 hM'
      exact ⟨M, hM.closure, fun a ↦ (le_iSup _ a).trans hMε.le⟩
    refine ⟨fun B hB hb ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_, fun B hB hb ↦ ?_⟩
    · obtain ⟨M, hM, hMε⟩ := hex ε hε
      have hfin := (isCompact_closure_boundedlyFiniteMeasure_iff.1 hM).1 B hB hb
      filter_upwards [eventually_ge_atTop (⨆ μ ∈ M, (μ : Measure S) B).toNNReal] with r hr
      refine iSup_le fun a ↦ (measure_mono_ae ?_).trans (hMε a)
      filter_upwards [hver a] with ω hω hlt hmem
      have hle : ((ξ a ω).boundedlyFiniteVersion : Measure S) B ≤ ⨆ μ ∈ M, (μ : Measure S) B :=
        le_iSup₂ (f := fun (μ : BoundedlyFiniteMeasure S) (_ : μ ∈ M) ↦ (μ : Measure S) B) _ hmem
      rw [hω] at hle
      exact absurd (hle.trans ((ENNReal.coe_toNNReal hfin.ne).symm.le.trans (ENNReal.coe_le_coe.2 hr))) (not_le.2 hlt)
    · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
      have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos (ENNReal.coe_pos.2 hε).ne'
      obtain ⟨M, hM, hMε⟩ := hex _ hε2
      have hinf := (isCompact_closure_boundedlyFiniteMeasure_iff.1 hM).2 B hB hb
      rw [← hinf] at hε2
      obtain ⟨K, hK'⟩ := iInf_lt_iff.1 hε2
      obtain ⟨hK, hKε⟩ := iInf_lt_iff.1 hK'
      rw [zero_add]
      refine iInf₂_le_of_le K hK (iSup_le fun a ↦ ?_)
      refine (lintegral_min_one_le_add (E := {ω | (ξ a ω).boundedlyFiniteVersion ∉ M}) (ε := ε / 2) ?_).trans
        ((add_le_add_right (hMε a) _).trans (ENNReal.add_halves _).le)
      filter_upwards [hver a] with ω hω hmem
      have hle : ((ξ a ω).boundedlyFiniteVersion : Measure S) (B \ K) ≤ ⨆ μ ∈ M, (μ : Measure S) (B \ K) :=
        le_iSup₂ (f := fun (μ : BoundedlyFiniteMeasure S) (_ : μ ∈ M) ↦ (μ : Measure S) (B \ K)) _ (not_not.1 hmem)
      rw [hω] at hle
      exact hle.trans hKε.le
  · rintro ⟨h1, h2⟩
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) zero_le
    obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos hε.ne').ne' ℕ
    let η : ℕ → ℝ≥0∞ := fun n ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
    have hη0 : ∀ n, η n ≠ 0 := fun n ↦ ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
    have hη1 : ∀ n, η n ≤ 1 := fun n ↦ ENNReal.inv_le_one.2 (by exact_mod_cast Nat.le_add_left 1 n)
    have hη : Tendsto η atTop (𝓝 0) := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have hr : ∀ n, ∃ r : ℝ≥0, ∀ a, P a {ω | (r : ℝ≥0∞) < ξ a ω (LocalizedSpace.seq S n)} ≤ δ n := by
      intro n
      obtain ⟨r, hr⟩ := (ENNReal.tendsto_nhds_zero.1
        (h1 _ (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)) (δ n) (hδ n)).exists
      exact ⟨r, fun a ↦ (le_iSup (fun a ↦ P a {ω | (r : ℝ≥0∞) < ξ a ω (LocalizedSpace.seq S n)}) a).trans hr⟩
    have hK : ∀ n, ∃ K : Set S, IsCompact K ∧ ∀ a, P a {ω | η n < ξ a ω (LocalizedSpace.seq S n \ K)} ≤ δ n := by
      intro n
      have hpos : 0 < η n * δ n := ENNReal.mul_pos (hη0 n) (hδ n).ne'
      rw [← h2 _ (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)] at hpos
      obtain ⟨K, hK'⟩ := iInf_lt_iff.1 hpos
      obtain ⟨hK, hKδ⟩ := iInf_lt_iff.1 hK'
      refine ⟨K, hK, fun a ↦ measure_lt_le_of_lintegral_min_one_le ?_ (hη0 n) (hη1 n)
        ((le_iSup (fun a ↦ ∫⁻ ω, min (ξ a ω (LocalizedSpace.seq S n \ K)) 1 ∂P a) a).trans hKδ.le)⟩
      exact ((Measure.measurable_coe ((LocalizedSpace.measurableSet_seq n).diff hK.isClosed.measurableSet)).comp
        (hξ a).measurable).aemeasurable
    choose r hr using hr
    choose K hK hKδ using hK
    refine iInf₂_le_of_le _ (isCompact_closure_of_forall_measure_seq_le (r := r) hK hη) (iSup_le fun a ↦ ?_)
    calc P a {ω | (ξ a ω).boundedlyFiniteVersion ∉ closure {μ : BoundedlyFiniteMeasure S | ∀ n,
            (μ : Measure S) (LocalizedSpace.seq S n) ≤ r n ∧ (μ : Measure S) (LocalizedSpace.seq S n \ K n) ≤ η n}}
        ≤ P a (⋃ n, ({ω | (r n : ℝ≥0∞) < ξ a ω (LocalizedSpace.seq S n)} ∪
            {ω | η n < ξ a ω (LocalizedSpace.seq S n \ K n)})) := by
          refine measure_mono_ae ?_
          filter_upwards [hver a] with ω hω hnot
          by_contra hcon
          refine hnot (subset_closure fun n ↦ ?_)
          rw [hω]
          have hn := fun h ↦ hcon (Set.mem_iUnion.2 ⟨n, h⟩)
          exact ⟨not_lt.1 fun h ↦ hn (Or.inl h), not_lt.1 fun h ↦ hn (Or.inr h)⟩
      _ ≤ ∑' n, (δ n + δ n) := (measure_iUnion_le _).trans
          (ENNReal.tsum_le_tsum fun n ↦ (measure_union_le _ _).trans (add_le_add (hr n a) (hKδ n a)))
      _ = ∑' n, δ n + ∑' n, δ n := ENNReal.tsum_add
      _ ≤ ε / 2 + ε / 2 := add_le_add hsum.le hsum.le
      _ = ε := ENNReal.add_halves ε

end Tightness

end Kallenberg.Internal.VagueConvergence
