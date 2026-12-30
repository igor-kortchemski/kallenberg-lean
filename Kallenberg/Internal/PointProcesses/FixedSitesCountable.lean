/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions

/-! # FixedSitesCountable

A random measure on a product space has at most countably many fixed sites, with no σ-finiteness
assumption on the intensity. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

section FixedSites

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [MeasurableSingletonClass S] [Bornology S] [MeasurableSpace T] [Bornology T]

/-- For a random measure on a product space and a bounded measurable set `A`, only finitely many
sites `s` can have a large probability of carrying mass more than `ε` in the fibre `{s} × T` inside
`A`. -/
private lemma finite_set_of_large_bind_measure {ξ : Ω → Measure (S × T)} (hξ : IsRandomMeasure ξ P)
    {A : Set (S × T)} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    {ε : ℝ≥0} (hε : 0 < ε) :
    {s : S | (ε : ℝ≥0∞) < P {ω | (ε : ℝ≥0∞) < ξ ω (({s} ×ˢ Set.univ) ∩ A)}}.Finite := by
  classical
  let F : Set S := {s : S | (ε : ℝ≥0∞) < P {ω | (ε : ℝ≥0∞) < ξ ω (({s} ×ˢ Set.univ) ∩ A)}}
  let X : Ω → ℝ≥0∞ := fun ω ↦ ξ ω A
  have hXmeas : Measurable X := (Measure.measurable_coe hA).comp hξ.measurable
  have hXfin : ∀ᵐ ω ∂P, X ω < ∞ := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    exact hω.measure_lt_top_of_isBounded hAb
  have hεpos : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_of_gt hε
  have hεtop : (ε : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hhalf_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos hεpos (by simp)
  have hhalf_ne : (ε : ℝ≥0∞) / 2 ≠ 0 := ne_of_gt hhalf_pos
  -- A tail threshold `M` with `P {M < X} < ε / 2`.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, P {ω | (M : ℝ≥0∞) < X ω} < (ε : ℝ≥0∞) / 2 := by
    let s : ℕ → Set Ω := fun M ↦ {ω | (M : ℝ≥0∞) < X ω}
    have hs_meas : ∀ M, MeasurableSet (s M) := fun M ↦
      measurableSet_lt measurable_const hXmeas
    have hs_anti : Antitone s := by
      intro M N hMN ω hω
      have hMN' : (M : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by exact_mod_cast hMN
      exact lt_of_le_of_lt hMN' (by simpa [s] using hω)
    have hInter : ⋂ M, s M = {ω | X ω = ∞} := by
      ext ω
      simp only [Set.mem_iInter, s, Set.mem_ofPred_eq]
      constructor
      · intro h
        by_contra hne
        obtain ⟨M, hMgt⟩ := ENNReal.exists_nat_gt hne
        exact (not_lt_of_ge (le_of_lt hMgt)) (h M)
      · intro h M
        rw [h]
        exact ENNReal.natCast_lt_top M
    have hzero : P {ω | X ω = ∞} = 0 := by
      have hne : ∀ᵐ ω ∂P, X ω ≠ ∞ := by
        filter_upwards [hXfin] with ω hω
        exact ne_of_lt hω
      simpa using (ae_iff (μ := P) (p := fun ω ↦ X ω ≠ ∞)).mp hne
    have htend : Tendsto (fun M ↦ P (s M)) atTop (𝓝 (P (⋂ M, s M))) :=
      tendsto_measure_iInter_atTop (fun M ↦ (hs_meas M).nullMeasurableSet) hs_anti ⟨0, by simp⟩
    rw [hInter, hzero] at htend
    exact (htend.eventually (Iio_mem_nhds hhalf_pos)).exists
  -- Pick a cardinal larger than `M / ε` divided by `ε / 2`.
  obtain ⟨N, hNgt⟩ : ∃ N : ℕ, (M : ℝ≥0∞) / (ε : ℝ≥0∞) < (N : ℝ≥0∞) * ((ε : ℝ≥0∞) / 2) := by
    have hb : (M : ℝ≥0∞) / (ε : ℝ≥0∞) ≠ ∞ :=
      ENNReal.div_ne_top (ENNReal.natCast_ne_top M) hεpos
    exact ENNReal.exists_nat_mul_gt hhalf_ne hb
  have hNpos : 0 < N := by
    by_contra hN0
    have hN0' : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst hN0'
    simp at hNgt
  by_contra hFfin
  have hFinf : F.Infinite := hFfin
  obtain ⟨t, htF, htcard⟩ := hFinf.exists_subset_card_eq N
  have ht_nonempty : t.Nonempty := by
    rw [← Finset.card_pos]
    rw [htcard]
    exact hNpos
  let B : S → Set (S × T) := fun s ↦ ({s} ×ˢ Set.univ) ∩ A
  have hB_meas : ∀ s, MeasurableSet (B s) := fun s ↦
    ((measurableSet_singleton s).prod MeasurableSet.univ).inter hA
  have hC_meas : ∀ s, MeasurableSet {ω | (ε : ℝ≥0∞) < ξ ω (B s)} := fun s ↦
    measurableSet_lt measurable_const ((Measure.measurable_coe (hB_meas s)).comp hξ.measurable)
  let C : S → Set Ω := fun s ↦ {ω | (ε : ℝ≥0∞) < ξ ω (B s)}
  let E : Set Ω := {ω | X ω ≤ (M : ℝ≥0∞)}
  have hE_meas : MeasurableSet E :=
    (measurableSet_Iic.preimage hXmeas)
  have hEcompl : P Eᶜ < (ε : ℝ≥0∞) / 2 := by
    have heq : Eᶜ = {ω | (M : ℝ≥0∞) < X ω} := by
      ext ω; simp [E]
    rw [heq]
    exact hM
  -- Each fibre event has probability `> ε / 2` inside `E`.
  have hInter_gt : ∀ s ∈ t, (ε : ℝ≥0∞) / 2 < P (E ∩ C s) := by
    intro s hs
    have hFs : (ε : ℝ≥0∞) < P (C s) := htF hs
    by_contra hle
    have hle' : P (E ∩ C s) ≤ (ε : ℝ≥0∞) / 2 := le_of_not_gt hle
    have hC_le : P (C s) ≤ (ε : ℝ≥0∞) := by
      calc
        P (C s) ≤ P ((E ∩ C s) ∪ Eᶜ) := by
          apply measure_mono
          intro ω hω
          by_cases hE : ω ∈ E
          · exact Or.inl ⟨hE, hω⟩
          · exact Or.inr hE
        _ ≤ P (E ∩ C s) + P Eᶜ := measure_union_le _ _
        _ ≤ (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 :=
          add_le_add hle' (le_of_lt hEcompl)
        _ = (ε : ℝ≥0∞) := ENNReal.add_halves _
    exact not_lt.mpr hC_le hFs
  -- Sum of the indicators over `t` is bounded by `M` on `E`.
  have hdisj : (↑t : Set S).PairwiseDisjoint B := by
    intro s _ s' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ hx hx'
    simp only [B, Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
      and_true] at hx hx'
    exact hne (hx.1.symm.trans hx'.1)
  have hsum_bound : (ε : ℝ≥0∞) * ∑ s ∈ t, P (E ∩ C s) ≤ (M : ℝ≥0∞) := by
    calc
      (ε : ℝ≥0∞) * ∑ s ∈ t, P (E ∩ C s)
          = ∑ s ∈ t, ∫⁻ ω, (C s).indicator (fun _ => (ε : ℝ≥0∞)) ω ∂(P.restrict E) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              rw [lintegral_indicator_const (hC_meas s) (ε : ℝ≥0∞)]
              rw [Measure.restrict_apply (hC_meas s)]
              rw [Set.inter_comm]
      _ = ∫⁻ ω, ∑ s ∈ t, (C s).indicator (fun _ => (ε : ℝ≥0∞)) ω ∂(P.restrict E) := by
              rw [lintegral_finsetSum]
              intro s hs
              exact measurable_const.indicator (hC_meas s)
      _ ≤ ∫⁻ ω, (M : ℝ≥0∞) ∂(P.restrict E) := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem hE_meas] with ω hωE
              have hterm : ∀ s ∈ t,
                    (C s).indicator (fun _ => (ε : ℝ≥0∞)) ω ≤ ξ ω (B s) := by
                intro s hs
                by_cases hωC : ω ∈ C s
                · rw [Set.indicator_of_mem hωC]
                  exact le_of_lt hωC
                · rw [Set.indicator_of_notMem hωC]
                  exact bot_le
              calc
                ∑ s ∈ t, (C s).indicator (fun _ => (ε : ℝ≥0∞)) ω
                    ≤ ∑ s ∈ t, ξ ω (B s) := Finset.sum_le_sum hterm
                _ = ξ ω (⋃ s ∈ t, B s) := by
                    rw [measure_biUnion_finset hdisj (fun s _ => hB_meas s)]
                _ ≤ ξ ω A := measure_mono (by
                    intro p hp
                    simp only [Set.mem_iUnion] at hp
                    rcases hp with ⟨s, hs, hp⟩
                    exact hp.2)
                _ = X ω := rfl
                _ ≤ (M : ℝ≥0∞) := hωE
      _ = (M : ℝ≥0∞) * P E := by
              rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ (M : ℝ≥0∞) := by
              have hPE : P E ≤ 1 := by
                simpa using (measure_mono (Set.subset_univ E) : P E ≤ P Set.univ)
              exact mul_le_of_le_one_right' hPE
  have hsum_le : ∑ s ∈ t, P (E ∩ C s) ≤ (M : ℝ≥0∞) / (ε : ℝ≥0∞) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hεpos) (Or.inl hεtop)]
    rw [mul_comm]
    exact hsum_bound
  have hsum_ge : (t.card : ℝ≥0∞) * ((ε : ℝ≥0∞) / 2) ≤ ∑ s ∈ t, P (E ∩ C s) := by
    have h1 : ∀ s ∈ t, (ε : ℝ≥0∞) / 2 ≤ P (E ∩ C s) := fun s hs => le_of_lt (hInter_gt s hs)
    calc
      (t.card : ℝ≥0∞) * ((ε : ℝ≥0∞) / 2) = ∑ x ∈ t, ((ε : ℝ≥0∞) / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ t, P (E ∩ C s) := Finset.sum_le_sum h1
  rw [htcard] at hsum_ge
  exact not_lt_of_ge (hsum_ge.trans hsum_le) hNgt

/-- If a nonnegative measurable function has positive integral, some mesh `1/(n+1)` is strictly
below the probability that the function exceeds that mesh. -/
private lemma exists_inv_nat_lt_measure_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X)
    (hpos : 0 < ∫⁻ ω, X ω ∂P) :
    ∃ n : ℕ, ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) <
      P {ω | ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) < X ω} := by
  classical
  let e : ℕ → ℝ≥0 := fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹
  let p : ℝ≥0∞ := P {ω | 0 < X ω}
  have hp_pos : 0 < p := by
    by_contra hnot
    have hp0 : p = 0 := le_antisymm (le_of_not_gt hnot) bot_le
    have hae : ∀ᵐ ω ∂P, ¬ (0 < X ω) := by
      apply (ae_iff (μ := P) (p := fun ω => ¬ (0 < X ω))).mpr
      have hset : {ω : Ω | ¬ ¬ (0 < X ω)} = {ω | 0 < X ω} := by
        ext ω
        simp
      rw [hset]
      exact hp0
    have hX0 : ∀ᵐ ω ∂P, X ω = 0 :=
      hae.mono fun ω h => le_antisymm (le_of_not_gt h) bot_le
    have hzero : ∫⁻ ω, X ω ∂P = 0 := by
      rw [lintegral_congr_ae hX0]
      simp
    exact ne_of_gt hpos hzero
  have hp_ne_top : p ≠ ∞ := measure_ne_top P _
  have hp_half_lt : p / 2 < p := ENNReal.half_lt_self (ne_of_gt hp_pos) hp_ne_top
  let s : ℕ → Set Ω := fun n => {ω | (e n : ℝ≥0∞) < X ω}
  have he_anti : Antitone e := by
    intro m n hmn
    have hmn' : ((m + 1 : ℕ) : ℝ≥0) ≤ ((n + 1 : ℕ) : ℝ≥0) := by
      exact_mod_cast Nat.succ_le_succ hmn
    exact (inv_le_inv₀ (show (0 : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) by positivity)
      (show (0 : ℝ≥0) < ((m + 1 : ℕ) : ℝ≥0) by positivity)).mpr hmn'
  have hs_mono : Monotone s := by
    intro m n hmn ω hω
    have hle : (e n : ℝ≥0∞) ≤ (e m : ℝ≥0∞) := by exact_mod_cast he_anti hmn
    exact lt_of_le_of_lt hle (by simpa [s] using hω)
  have hs_meas : ∀ n, MeasurableSet (s n) := fun n =>
    measurableSet_lt measurable_const hX
  have he_eq : ∀ m : ℕ, (e m : ℝ≥0∞) = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro m
    dsimp [e]
    rw [ENNReal.coe_inv (by positivity : ((m + 1 : ℕ) : ℝ≥0) ≠ 0)]
    norm_num
  have hUnion : ⋃ n, s n = {ω | 0 < X ω} := by
    ext ω
    simp only [Set.mem_iUnion, s, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      have hpos_e : (0 : ℝ≥0∞) < (e n : ℝ≥0∞) := by
        exact_mod_cast (show 0 < e n from by dsimp [e]; positivity)
      exact lt_trans hpos_e hn
    · intro hω
      obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hω.ne'
      have hNpos : 0 < N := by
        by_contra hN0
        have h0 : N = 0 := Nat.eq_zero_of_not_pos hN0
        subst h0
        simp at hN
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hNpos)
      have hm' : m + 1 = N := by omega
      refine ⟨m, ?_⟩
      rw [he_eq m, hm']
      exact hN
  have htend : Tendsto (fun n => P (s n)) atTop (𝓝 p) := by
    have h := tendsto_measure_iUnion_atTop (μ := P) (s := s) hs_mono
    rw [hUnion] at h
    exact h
  obtain ⟨N1, hN1⟩ := (htend.eventually (Ioi_mem_nhds hp_half_lt)).exists
  have hex : ∃ n : ℕ, (e n : ℝ≥0∞) < p / 2 := by
    have hp2_pos : 0 < p / 2 := ENNReal.div_pos (ne_of_gt hp_pos) (by simp)
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt (a := p / 2) (ne_of_gt hp2_pos)
    have hNpos : 0 < N := by
      by_contra hN0
      have h0 : N = 0 := Nat.eq_zero_of_not_pos hN0
      subst h0
      simp at hN
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hNpos)
    have hm' : m + 1 = N := by omega
    refine ⟨m, ?_⟩
    rw [he_eq m, hm']
    exact hN
  obtain ⟨n0, hn0⟩ := hex
  refine ⟨max N1 n0, ?_⟩
  have hP1 : p / 2 < P (s N1) := hN1
  have hP2 : P (s N1) ≤ P (s (max N1 n0)) :=
    measure_mono (hs_mono (le_max_left _ _))
  have he_le : (e (max N1 n0) : ℝ≥0∞) ≤ (e n0 : ℝ≥0∞) := by
    exact_mod_cast he_anti (le_max_right _ _)
  have hlt : (e (max N1 n0) : ℝ≥0∞) < P (s (max N1 n0)) :=
    lt_of_lt_of_le (lt_of_le_of_lt he_le hn0) (le_trans (le_of_lt hP1) hP2)
  have hcastmax : ((max N1 n0 : ℕ) : ℝ≥0∞) = max (N1 : ℝ≥0∞) (n0 : ℝ≥0∞) := by
    rcases le_total N1 n0 with h | h
    · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
    · rw [max_eq_left h, max_eq_left (by exact_mod_cast h)]
  simpa [s, e, hcastmax] using hlt

end FixedSites

section ChecksExtended

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]

omit [StandardBorelSpace S] [StandardBorelSpace T] in
/-- [kallenberg2021], before Theorem 15.10: a random measure on `S × T` has at most countably many
fixed sites. Its intensity need not be σ-finite. -/
theorem countable_fixedSites [MeasurableSingletonClass S] {ξ : Ω → Measure (S × T)}
    (hξ : IsRandomMeasure ξ P) : (P.bind ξ).fixedSites.Countable := by
  classical
  let e : ℕ → ℝ≥0 := fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹
  have hsub : (P.bind ξ).fixedSites ⊆ ⋃ k : ℕ, ⋃ n : ℕ,
      {s : S | (e n : ℝ≥0∞) <
        P {ω | (e n : ℝ≥0∞) < ξ ω (({s} ×ˢ Set.univ) ∩ LocalizedSpace.seq (S × T) k)}} := by
    intro s hs
    change 0 < (P.bind ξ) ({s} ×ˢ Set.univ) at hs
    have hUnion : ({s} ×ˢ Set.univ : Set (S × T)) =
        ⋃ m : ℕ, ({s} ×ˢ LocalizedSpace.seq T m) := by
      rw [← Set.prod_iUnion, LocalizedSpace.iUnion_seq]
    have hmono : Monotone (fun m : ℕ ↦ ({s} ×ˢ LocalizedSpace.seq T m : Set (S × T))) :=
      fun m n hmn => Set.prod_mono le_rfl (LocalizedSpace.monotone_seq hmn)
    have hsup : (P.bind ξ) ({s} ×ˢ Set.univ) =
        ⨆ m : ℕ, (P.bind ξ) ({s} ×ˢ LocalizedSpace.seq T m) := by
      conv_lhs => rw [hUnion]
      exact hmono.measure_iUnion
    have hm_exists : ∃ m, 0 < (P.bind ξ) ({s} ×ˢ LocalizedSpace.seq T m) := by
      by_contra hno
      have hall : ∀ m, (P.bind ξ) ({s} ×ˢ LocalizedSpace.seq T m) = 0 := by
        intro m
        exact le_antisymm (not_lt.mp (fun h => hno ⟨m, h⟩)) bot_le
      have hzero : (⨆ m : ℕ, (P.bind ξ) ({s} ×ˢ LocalizedSpace.seq T m)) = 0 := by
        simp [hall]
      rw [← hsup] at hzero
      exact ne_of_gt hs hzero
    obtain ⟨m, hm⟩ := hm_exists
    have hbdd : Bornology.IsBounded ({s} ×ˢ LocalizedSpace.seq T m : Set (S × T)) :=
      (Bornology.isBounded_singleton : Bornology.IsBounded ({s} : Set S)).prod
        (LocalizedSpace.isBounded_seq m)
    obtain ⟨k, hk⟩ := LocalizedSpace.exists_subset_seq hbdd
    let K : Set (S × T) := LocalizedSpace.seq (S × T) k
    have hK_meas : MeasurableSet K := LocalizedSpace.measurableSet_seq k
    have hB_meas : MeasurableSet (({s} ×ˢ Set.univ) ∩ K) :=
      ((measurableSet_singleton s).prod MeasurableSet.univ).inter hK_meas
    have hB_pos : 0 < (P.bind ξ) (({s} ×ˢ Set.univ) ∩ K) := by
      refine lt_of_lt_of_le hm (measure_mono ?_)
      intro p hp
      exact ⟨⟨hp.1, trivial⟩, hk hp⟩
    have hint_pos : 0 < ∫⁻ ω, ξ ω (({s} ×ˢ Set.univ) ∩ K) ∂P := by
      rwa [Measure.bind_apply hB_meas hξ.measurable.aemeasurable] at hB_pos
    have hX : Measurable (fun ω ↦ ξ ω (({s} ×ˢ Set.univ) ∩ K)) :=
      (Measure.measurable_coe hB_meas).comp hξ.measurable
    obtain ⟨n, hn⟩ := exists_inv_nat_lt_measure_gt hX hint_pos
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨n, ?_⟩⟩
    change (e n : ℝ≥0∞) < P {ω | (e n : ℝ≥0∞) < ξ ω (({s} ×ˢ Set.univ) ∩ K)}
    exact hn
  refine Set.Countable.mono hsub ?_
  refine Set.countable_iUnion fun k => Set.countable_iUnion fun n => ?_
  exact (finite_set_of_large_bind_measure hξ (LocalizedSpace.measurableSet_seq k)
    (LocalizedSpace.isBounded_seq k) (show (0 : ℝ≥0) < e n from by
      dsimp [e]; positivity)).countable

end ChecksExtended

end Kallenberg.Internal.PointProcesses
