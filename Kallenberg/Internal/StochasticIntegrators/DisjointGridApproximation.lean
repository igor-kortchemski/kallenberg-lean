/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.PredictableGridApprox

/-! # Stochastic integrators and predictable transformations helpers: approximation of disjoint predictable sets by disjoint sets on a grid

* `measure_setDuration_lt_and_lt_norm_le_initialTail`: a predictable set of small duration has a
  small terminal integral.
* `exists_disjoint_gridSet_approx`: finitely many disjoint predictable sets are approximated by
  disjoint sets on the same dyadic grid.

Both are used in the proofs of the statements of
`Kallenberg.StochasticIntegrators.PredictableInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

open Kallenberg.Internal.Semimartingales Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- Step for [kallenberg2021], Theorem 27.16, integrals over sets of small duration: a predictable
set of duration `< δ` has a small terminal integral with probability at most
`initialTail X P (2δ) (ε/2)`. -/
theorem measure_setDuration_lt_and_lt_norm_le_initialTail {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {A : Set (ℝ≥0 × Ω)} (hA : MeasurableSet[𝓕.predictable] A)
    (J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hJ : IsSetIntegral 𝓕 P X A J)
    (δ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | setDuration T A ω < (δ : ℝ≥0∞) ∧ ε < ‖J T ω‖} ≤
      initialTail X P (2 * δ) (ε / 2) := by
  classical
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hempty : {ω | setDuration T A ω < ((0 : ℝ≥0) : ℝ≥0∞) ∧ ε < ‖J T ω‖} = ∅ := by
      ext ω
      simp
    rw [hempty, measure_empty]
    exact zero_le
  have hδpos : 0 < δ := pos_iff_ne_zero.mpr hδ0
  let LHS : ℝ≥0∞ := P {ω | setDuration T A ω < (δ : ℝ≥0∞) ∧ ε < ‖J T ω‖}
  have key : ∀ η : ℝ, 0 < η → η ≤ (δ : ℝ) → η ≤ ε / 2 →
      LHS ≤ initialTail X P (2 * δ) (ε / 2) + ENNReal.ofReal η + ENNReal.ofReal η := by
    intro η hηpos hηδ hηε2
    obtain ⟨n₀, hn₀⟩ := exists_gridSet_approx h𝓕 hX hXc hXsemi hA J hJ hηpos
    obtain ⟨a, ha, hdg, hig⟩ := hn₀ n₀ le_rfl
    let G := gridSet T (2 ^ n₀) a
    let D1 : Set Ω := {ω | ENNReal.ofReal η < setDuration T (symmDiff A G) ω}
    let D2 : Set Ω := {ω | η < ‖J T ω - gridIntegral X T (2 ^ n₀) a T ω‖}
    let E3 : Set Ω := {ω | setDuration T G ω ≤ ((2 * δ : ℝ≥0) : ℝ≥0∞) ∧
      ε / 2 < ‖gridIntegral X T (2 ^ n₀) a T ω‖}
    have hD1 : P D1 ≤ ENNReal.ofReal η := hdg
    have hD2 : P D2 ≤ ENNReal.ofReal η := hig
    have hE3 : P E3 ≤ initialTail X P (2 * δ) (ε / 2) := by
      have hN : (2 ^ n₀ : ℕ) ≠ 0 := pow_ne_zero n₀ two_ne_zero
      exact measure_setDuration_le_and_lt_norm_gridIntegral_le_initialTail (E := EuclideanSpace ℝ (Fin d))
        (P := P) hX ha (2 * δ) (ε / 2)
    have hsub : {ω | setDuration T A ω < (δ : ℝ≥0∞) ∧ ε < ‖J T ω‖} ⊆ D1 ∪ D2 ∪ E3 := by
      intro ω hω
      by_cases h1 : ω ∈ D1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : ω ∈ D2
        · exact Or.inl (Or.inr h2)
        · right
          simp only [D1, D2, Set.mem_ofPred_eq, not_lt] at h1 h2
          simp only [Set.mem_ofPred_eq] at hω
          have hA_dur : setDuration T A ω ≤ (δ : ℝ≥0∞) := (le_of_lt hω.1)
          have hsymm_dur : setDuration T (symmDiff A G) ω ≤ (δ : ℝ≥0∞) := by
            have hηδ' : ENNReal.ofReal η ≤ (δ : ℝ≥0∞) := by
              simpa using ENNReal.ofReal_le_ofReal hηδ
            exact h1.trans hηδ'
          have hG_dur : setDuration T G ω ≤ ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
            have hmono := setDuration_le_add_symmDiff T A G ω
            have hsum := (hmono.trans (add_le_add hA_dur hsymm_dur))
            refine hsum.trans ?_
            rw [← ENNReal.coe_add]
            exact ENNReal.coe_le_coe.2 (le_of_eq (two_mul δ).symm)
          have hG_norm : ε / 2 < ‖gridIntegral X T (2 ^ n₀) a T ω‖ := by
            have htri : ‖J T ω‖ ≤ ‖gridIntegral X T (2 ^ n₀) a T ω‖ +
                ‖J T ω - gridIntegral X T (2 ^ n₀) a T ω‖ := by
              calc
                ‖J T ω‖ = ‖gridIntegral X T (2 ^ n₀) a T ω +
                    (J T ω - gridIntegral X T (2 ^ n₀) a T ω)‖ := by
                  congr 1
                  abel
                _ ≤ _ := norm_add_le _ _
            have h2' : ‖J T ω - gridIntegral X T (2 ^ n₀) a T ω‖ ≤ ε / 2 :=
              h2.trans hηε2
            linarith [hω.2]
          exact show ω ∈ E3 from ⟨hG_dur, hG_norm⟩
    calc
      LHS = P {ω | setDuration T A ω < (δ : ℝ≥0∞) ∧ ε < ‖J T ω‖} := rfl
      _ ≤ P (D1 ∪ D2 ∪ E3) := measure_mono hsub
      _ = P ((D1 ∪ D2) ∪ E3) := by rw [Set.union_assoc]
      _ ≤ P (D1 ∪ D2) + P E3 := measure_union_le _ _
      _ ≤ (P D1 + P D2) + P E3 := add_le_add (measure_union_le D1 D2) le_rfl
      _ ≤ (ENNReal.ofReal η + ENNReal.ofReal η) + initialTail X P (2 * δ) (ε / 2) :=
        add_le_add (add_le_add hD1 hD2) hE3
      _ = initialTail X P (2 * δ) (ε / 2) + ENNReal.ofReal η + ENNReal.ofReal η := by
        ac_rfl
  have hmpos : 0 < min (δ : ℝ) (ε / 2) := lt_min (by exact_mod_cast hδpos) (by positivity)
  have hev : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      LHS ≤ initialTail X P (2 * δ) (ε / 2) + ENNReal.ofReal η + ENNReal.ofReal η := by
    have h0 : ∀ᶠ η : ℝ in 𝓝 (0 : ℝ), η < min (δ : ℝ) (ε / 2) := Iio_mem_nhds hmpos
    have hIio : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η < min (δ : ℝ) (ε / 2) :=
      h0.filter_mono nhdsWithin_le_nhds
    filter_upwards [hIio, self_mem_nhdsWithin] with η hηlt hηpos
    have hηδ : η ≤ (δ : ℝ) := le_of_lt (lt_of_lt_of_le hηlt (min_le_left _ _))
    have hηε2 : η ≤ ε / 2 := le_of_lt (lt_of_lt_of_le hηlt (min_le_right _ _))
    exact key η hηpos hηδ hηε2
  have hlim : Tendsto (fun η : ℝ ↦ initialTail X P (2 * δ) (ε / 2) +
      ENNReal.ofReal η + ENNReal.ofReal η) (𝓝[>] (0 : ℝ))
      (𝓝 (initialTail X P (2 * δ) (ε / 2))) := by
    have hof : Tendsto (fun η : ℝ ↦ ENNReal.ofReal η) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds.add hof).add hof
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev

/-- A finite union of grid sets is the grid set of the pointwise finite union. -/
private lemma gridSet_iUnion_finset {ι : Type*} (T : ℝ≥0) (N : ℕ) (s : Finset ι)
    (a : ι → Fin N → Set Ω) :
    (⋃ k ∈ s, gridSet T N (a k)) = gridSet T N (fun j ↦ ⋃ k ∈ s, a k j) := by
  ext ⟨u, ω⟩
  simp only [Set.mem_iUnion, Set.mem_prod, gridSet, exists_prop]
  constructor
  · rintro ⟨k, hk, j, hcell, hmem⟩
    exact ⟨j, hcell, k, hk, hmem⟩
  · rintro ⟨j, hcell, k, hk, hmem⟩
    exact ⟨k, hk, j, hcell, hmem⟩

/-- The symmetric difference with `G \ H` lies in the symmetric difference with `G` and `H`. -/
private lemma symmDiff_sdiff_subset {α : Type*} (A G H : Set α) :
    symmDiff A (G \ H) ⊆ symmDiff A G ∪ H := by
  intro x hx
  rcases hx with ⟨hA, hnot⟩ | ⟨hnot, hA⟩
  · by_cases hxG : x ∈ G
    · right
      by_contra hxH
      exact hnot ⟨hxG, hxH⟩
    · exact Or.inl (Or.inl ⟨hA, hxG⟩)
  · exact Or.inl (Or.inr ⟨hnot.1, hA⟩)

/-- The duration of a finite union is at most the sum of the durations. -/
private lemma setDuration_iUnion_finset_le {ι : Type*} (s : Finset ι) (T : ℝ≥0)
    (A : ι → Set (ℝ≥0 × Ω)) (ω : Ω) :
    setDuration T (⋃ k ∈ s, A k) ω ≤ ∑ k ∈ s, setDuration T (A k) ω := by
  classical
  unfold setDuration
  have hset : {u : ℝ≥0 | u ≤ T ∧ (u, ω) ∈ (⋃ k ∈ s, A k)} =
      ⋃ k ∈ s, {u : ℝ≥0 | u ≤ T ∧ (u, ω) ∈ A k} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨huT, k, hk, hmem⟩
      exact ⟨k, hk, huT, hmem⟩
    · rintro ⟨k, hk, huT, hmem⟩
      exact ⟨huT, k, hk, hmem⟩
  rw [hset]
  simpa using measure_biUnion_finset_le s
    (fun k : ι => {u : ℝ≥0 | u ≤ T ∧ (u, ω) ∈ A k})

/-- Step for [kallenberg2021], Theorem 27.16, approximation of disjoint predictable sets by disjoint
sets on a grid: for disjoint predictable sets `A_l` and every positive `ε`, all large dyadic orders
admit pairwise disjoint grid sets `G_l` of that order approximating each `A_l` in duration and
terminal integral. -/
theorem exists_disjoint_gridSet_approx {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {p : ℕ} {A : Fin p → Set (ℝ≥0 × Ω)} (hA : ∀ l, MeasurableSet[𝓕.predictable] (A l))
    (hAdisj : Pairwise fun l k ↦ Disjoint (A l) (A k))
    (J : Fin p → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hJ : ∀ l, IsSetIntegral 𝓕 P X (A l) (J l))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ a : Fin p → Fin (2 ^ n) → Set Ω,
      (∀ l (j : Fin (2 ^ n)), MeasurableSet[𝓕 (gridTime T (2 ^ n) (j : ℕ))] (a l j)) ∧
      (∀ l k, l ≠ k → Disjoint (gridSet T (2 ^ n) (a l)) (gridSet T (2 ^ n) (a k))) ∧
      (∀ l, P {ω | ENNReal.ofReal ε <
          setDuration T (symmDiff (A l) (gridSet T (2 ^ n) (a l))) ω} ≤ ENNReal.ofReal ε) ∧
      (∀ l, P {ω | ε < ‖J l T ω - gridIntegral X T (2 ^ n) (a l) T ω‖} ≤ ENNReal.ofReal ε) := by
  classical
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨0, fun n _ ↦ ⟨fun l : Fin 0 ↦ fun _ ↦ ∅, ?_, ?_, ?_, ?_⟩⟩
    · intro l; exact Fin.elim0 l
    · intro l; exact Fin.elim0 l
    · intro l; exact Fin.elim0 l
    · intro l; exact Fin.elim0 l
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
  have hp_pos_real : 0 < (p : ℝ) := by exact_mod_cast hp_pos
  have hTailLim := tendsto_initialTail_nhds_zero hX.measurable hXc (show 0 < ε / 4 by positivity)
  have hTailSmall : ∀ᶠ δ' : ℝ≥0 in 𝓝 0,
      initialTail X P δ' (ε / 4) < ENNReal.ofReal (ε / 4) :=
    hTailLim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨ρ, hρpos, hρ⟩ := Metric.eventually_nhds_iff.1 hTailSmall
  let ρnn : ℝ≥0 := Real.toNNReal (ρ / 2)
  have hρnn_pos : 0 < ρnn := Real.toNNReal_pos.mpr (by linarith)
  have hTailρ : initialTail X P ρnn (ε / 4) < ENNReal.ofReal (ε / 4) := by
    refine hρ (y := ρnn) ?_
    have hlt : (ρnn : ℝ) < ρ := by
      have h : (ρnn : ℝ) = ρ / 2 := Real.coe_toNNReal _ (by linarith)
      linarith
    have hdist : dist ρnn (0 : ℝ≥0) = (ρnn : ℝ) := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    rwa [hdist]
  let η0 : ℝ := ε / (8 * ((2 * (p : ℝ)) + 1))
  let η : ℝ := min η0 ((ρnn : ℝ) / (12 * (p : ℝ)))
  have hη0_pos : 0 < η0 := by
    have hden : (0 : ℝ) < 8 * ((2 * (p : ℝ)) + 1) := by positivity
    simp only [η0]
    positivity
  have hηpos : 0 < η := lt_min hη0_pos (by positivity)
  have hηη0 : η ≤ η0 := min_le_left _ _
  have hηρ : η ≤ (ρnn : ℝ) / (12 * (p : ℝ)) := min_le_right _ _
  have hηε4 : η ≤ ε / 4 := by
    have hdenpos : 0 < 8 * ((2 * (p : ℝ)) + 1) := by positivity
    have hden : (4 : ℝ) ≤ 8 * ((2 * (p : ℝ)) + 1) := by nlinarith [hp_pos_real]
    have h1 : ε / (8 * ((2 * (p : ℝ)) + 1)) ≤ ε / 4 := by
      rw [div_le_div_iff₀ hdenpos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [hε.le, hden]
    exact hηη0.trans h1
  have hηε2 : η ≤ ε / 2 := by linarith [hηε4, hε]
  have h2p1η : (2 * (p : ℝ) + 1) * η ≤ ε / 4 := by
    have hdenpos : 0 < 8 * ((2 * (p : ℝ)) + 1) := by positivity
    have hcoef : 0 ≤ 2 * (p : ℝ) + 1 := by positivity
    calc
      (2 * (p : ℝ) + 1) * η ≤ (2 * (p : ℝ) + 1) * η0 := by gcongr
      _ = ε / 8 := by
        simp only [η0]
        field_simp
      _ ≤ ε / 4 := by nlinarith [hε]
  have h6p_le_ρ : Real.toNNReal (6 * (p : ℝ) * η) ≤ ρnn := by
    rw [Real.toNNReal_le_iff_le_coe]
    have hρnonneg : 0 ≤ (ρnn : ℝ) := NNReal.coe_nonneg _
    calc
      6 * (p : ℝ) * η ≤ 6 * (p : ℝ) * ((ρnn : ℝ) / (12 * (p : ℝ))) := by gcongr
      _ = (ρnn : ℝ) / 2 := by field_simp; ring
      _ ≤ (ρnn : ℝ) := by linarith
  let ηnn : ℝ≥0 := Real.toNNReal η
  have hηnn_coe : (ηnn : ℝ) = η := Real.coe_toNNReal _ hηpos.le
  have hη_ofReal : ENNReal.ofReal η = (ηnn : ℝ≥0∞) := by
    rw [← hηnn_coe, ENNReal.ofReal_coe_nnreal]
  let δ_b : ℝ≥0 := 3 * (p : ℝ≥0) * ηnn
  have h6nn : 6 * (p : ℝ≥0) * ηnn = Real.toNNReal (6 * (p : ℝ) * η) := by
    apply NNReal.coe_inj.1
    push_cast
    rw [hηnn_coe, Real.coe_toNNReal _ (by positivity)]
  have hTailBound : initialTail X P (2 * δ_b) (ε / 4) ≤ ENNReal.ofReal (ε / 4) := by
    have h2δ : 2 * δ_b = 6 * (p : ℝ≥0) * ηnn := by
      dsimp only [δ_b]
      ring
    rw [h2δ, h6nn]
    exact (initialTail_mono X P h6p_le_ρ le_rfl).trans (le_of_lt hTailρ)
  have h2lt3 : 2 * (p : ℝ≥0) * ηnn < 3 * (p : ℝ≥0) * ηnn := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have hηR : 0 < (ηnn : ℝ) := by rw [hηnn_coe]; exact hηpos
    nlinarith [hp_pos_real, hηR]
  choose n_l hn_l using fun l : Fin p =>
    exists_gridSet_approx h𝓕 hX hXc hXsemi (hA l) (J l) (hJ l) hηpos
  let n₀ := Finset.univ.sup n_l
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hge (l : Fin p) : n_l l ≤ n := (Finset.le_sup (Finset.mem_univ l)).trans hn
  choose a₀ hprops using fun l : Fin p => hn_l l n (hge l)
  have ha₀ (l : Fin p) (j : Fin (2 ^ n)) :
      MeasurableSet[𝓕 (gridTime T (2 ^ n) (j : ℕ))] (a₀ l j) := (hprops l).1 j
  have hdA₀ (l : Fin p) : P {ω | ENNReal.ofReal η <
      setDuration T (symmDiff (A l) (gridSet T (2 ^ n) (a₀ l))) ω} ≤ ENNReal.ofReal η :=
    (hprops l).2.1
  have hiA₀ (l : Fin p) : P {ω | η <
      ‖J l T ω - gridIntegral X T (2 ^ n) (a₀ l) T ω‖} ≤ ENNReal.ofReal η :=
    (hprops l).2.2
  let N := 2 ^ n
  have hN : N ≠ 0 := pow_ne_zero n two_ne_zero
  let prev : Fin p → Finset (Fin p) :=
    fun l ↦ Finset.univ.filter (fun k : Fin p ↦ (k : ℕ) < (l : ℕ))
  let U : Fin p → Fin N → Set Ω := fun l j ↦ ⋃ k ∈ prev l, a₀ k j
  let a' : Fin p → Fin N → Set Ω := fun l j ↦ a₀ l j \ U l j
  let c : Fin p → Fin N → Set Ω := fun l j ↦ a₀ l j ∩ U l j
  have ha'_meas (l : Fin p) : ∀ j : Fin N,
      MeasurableSet[𝓕 (gridTime T N (j : ℕ))] (a' l j) := by
    intro j
    have hUmeas : MeasurableSet[𝓕 (gridTime T N (j : ℕ))] (U l j) := by
      apply Finset.measurableSet_biUnion
      intro k _
      exact ha₀ k j
    exact (ha₀ l j).diff hUmeas
  have hc_meas (l : Fin p) : ∀ j : Fin N,
      MeasurableSet[𝓕 (gridTime T N (j : ℕ))] (c l j) := by
    intro j
    have hUmeas : MeasurableSet[𝓕 (gridTime T N (j : ℕ))] (U l j) := by
      apply Finset.measurableSet_biUnion
      intro k _
      exact ha₀ k j
    exact (ha₀ l j).inter hUmeas
  have hU_eq (l : Fin p) : gridSet T N (U l) =
      ⋃ k ∈ prev l, gridSet T N (a₀ k) :=
    (gridSet_iUnion_finset T N (prev l) a₀).symm
  have hH_eq (l : Fin p) : gridSet T N (c l) =
      gridSet T N (a₀ l) ∩ (⋃ k ∈ prev l, gridSet T N (a₀ k)) := by
    rw [show c l = fun j => a₀ l j ∩ U l j from rfl, ← gridSet_inter T N (a₀ l) (U l), hU_eq l]
  have hG'_eq (l : Fin p) : gridSet T N (a' l) =
      gridSet T N (a₀ l) \ gridSet T N (c l) := by
    have ha'_diff : gridSet T N (a' l) =
        gridSet T N (a₀ l) \ gridSet T N (U l) := by
      rw [gridSet_diff T N (a₀ l) (U l)]
    rw [ha'_diff, hU_eq l, hH_eq l]
    ext x
    by_cases hxG : x ∈ gridSet T N (a₀ l)
    · by_cases hxU : x ∈ (⋃ k ∈ prev l, gridSet T N (a₀ k)) <;> simp [hxG, hxU]
    · simp [hxG]
  have hH_sub_G0 (l : Fin p) : gridSet T N (c l) ⊆ gridSet T N (a₀ l) := by
    rw [hH_eq l]; exact Set.inter_subset_left
  have hSymm_l (l : Fin p) : symmDiff (A l) (gridSet T N (a' l)) ⊆
      symmDiff (A l) (gridSet T N (a₀ l)) ∪ gridSet T N (c l) := by
    rw [hG'_eq l]
    exact symmDiff_sdiff_subset (A l) (gridSet T N (a₀ l)) (gridSet T N (c l))
  have hH_sub_union (l : Fin p) : gridSet T N (c l) ⊆
      ⋃ k ∈ prev l, gridSet T N (fun j => a₀ l j ∩ a₀ k j) := by
    intro x hx
    rw [hH_eq l] at hx
    obtain ⟨hxG, hxU⟩ := hx
    simp only [Set.mem_iUnion, exists_prop] at hxU
    obtain ⟨k, hk, hxk⟩ := hxU
    refine Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hk, ?_⟩⟩
    rw [← gridSet_inter T N (a₀ l) (a₀ k)]
    exact ⟨hxG, hxk⟩
  let E_dur_m : Fin p → Set Ω := fun m =>
    {ω | ENNReal.ofReal η < setDuration T (symmDiff (A m) (gridSet T N (a₀ m))) ω}
  let D_dur : Set Ω := ⋃ m : Fin p, E_dur_m m
  have hD_dur_le_p : P D_dur ≤ (p : ℝ≥0∞) * ENNReal.ofReal η := by
    calc
      P D_dur ≤ ∑' m : Fin p, P (E_dur_m m) := measure_iUnion_le _
      _ = ∑ m : Fin p, P (E_dur_m m) := tsum_fintype _
      _ ≤ ∑ _m : Fin p, ENNReal.ofReal η := Finset.sum_le_sum fun m _ ↦ hdA₀ m
      _ = (p : ℝ≥0∞) * ENNReal.ofReal η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpη_le : (p : ℝ) * η ≤ ε / 4 := by
    calc
      (p : ℝ) * η ≤ (2 * (p : ℝ) + 1) * η := by gcongr; linarith [hp_pos_real]
      _ ≤ ε / 4 := h2p1η
  have hD_dur : P D_dur ≤ ENNReal.ofReal (ε / 4) := by
    refine hD_dur_le_p.trans ?_
    rw [← ENNReal.ofReal_natCast p, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (p : ℝ))]
    exact ENNReal.ofReal_le_ofReal hpη_le
  have hH_dur (l : Fin p) (ω : Ω) (hω : ω ∉ D_dur) :
      setDuration T (gridSet T N (c l)) ω ≤ ((2 * (p : ℝ≥0) * ηnn : ℝ≥0) : ℝ≥0∞) := by
    have hnotm : ∀ m : Fin p,
        setDuration T (symmDiff (A m) (gridSet T N (a₀ m))) ω ≤ (ηnn : ℝ≥0∞) := by
      intro m
      have hm : ¬ ENNReal.ofReal η <
          setDuration T (symmDiff (A m) (gridSet T N (a₀ m))) ω :=
        fun hmem ↦ hω (Set.mem_iUnion.2 ⟨m, hmem⟩)
      simpa [hη_ofReal] using le_of_not_gt hm
    have hterm : ∀ k ∈ prev l,
        setDuration T (gridSet T N (fun j => a₀ l j ∩ a₀ k j)) ω ≤
          ((2 * ηnn : ℝ≥0) : ℝ≥0∞) := by
      intro k hk
      have hkval : (k : ℕ) < (l : ℕ) := (Finset.mem_filter.mp hk).2
      have hklt : k < l := (Fin.lt_def).mpr hkval
      have hdisjk : Disjoint (A l) (A k) := hAdisj (ne_of_gt hklt)
      have hsub := inter_subset_symmDiff_of_disjoint (A := A l) (B := A k)
        (G := gridSet T N (a₀ l)) (K := gridSet T N (a₀ k)) hdisjk
      rw [← gridSet_inter T N (a₀ l) (a₀ k)]
      have hmono := setDuration_mono (T := T) hsub ω
      have hsum := (hmono.trans (setDuration_union_le T _ _ ω)).trans
        (add_le_add (hnotm l) (hnotm k))
      refine hsum.trans ?_
      rw [← ENNReal.coe_add]
      exact ENNReal.coe_le_coe.2 (le_of_eq (two_mul ηnn).symm)
    calc
      setDuration T (gridSet T N (c l)) ω
          ≤ ∑ k ∈ prev l, setDuration T (gridSet T N (fun j => a₀ l j ∩ a₀ k j)) ω :=
            (setDuration_mono (hH_sub_union l) ω).trans
              (setDuration_iUnion_finset_le (prev l) T
                (fun k => gridSet T N (fun j => a₀ l j ∩ a₀ k j)) ω)
      _ ≤ ∑ _k ∈ prev l, ((2 * ηnn : ℝ≥0) : ℝ≥0∞) := Finset.sum_le_sum hterm
      _ = (prev l).card * ((2 * ηnn : ℝ≥0) : ℝ≥0∞) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ≥0∞) * ((2 * ηnn : ℝ≥0) : ℝ≥0∞) := by
        gcongr
        have hcard : (prev l).card ≤ p := (Finset.card_le_univ (prev l)).trans (by simp)
        exact_mod_cast hcard
      _ = ((2 * (p : ℝ≥0) * ηnn : ℝ≥0) : ℝ≥0∞) := by
        rw [show (p : ℝ≥0∞) = ((p : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_mul]
        congr 1
        ring
  have hdur_ev_l (l : Fin p) (ω : Ω) (hω : ω ∉ D_dur) :
      setDuration T (symmDiff (A l) (gridSet T N (a' l))) ω ≤ ENNReal.ofReal ε := by
    have hnot_l : setDuration T (symmDiff (A l) (gridSet T N (a₀ l))) ω ≤ (ηnn : ℝ≥0∞) := by
      have hm : ¬ ENNReal.ofReal η <
          setDuration T (symmDiff (A l) (gridSet T N (a₀ l))) ω :=
        fun hmem ↦ hω (Set.mem_iUnion.2 ⟨l, hmem⟩)
      simpa [hη_ofReal] using le_of_not_gt hm
    have hle := (setDuration_mono (hSymm_l l) ω).trans
      ((setDuration_union_le T _ _ ω).trans (add_le_add hnot_l (hH_dur l ω hω)))
    have hcomb : (ηnn : ℝ≥0∞) + ((2 * (p : ℝ≥0) * ηnn : ℝ≥0) : ℝ≥0∞) =
        (((2 * (p : ℝ≥0) + 1) * ηnn : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_add]
      congr 1
      ring
    refine hle.trans (hcomb.le.trans ?_)
    have hreal_le : (((2 * (p : ℝ≥0) + 1) * ηnn : ℝ≥0) : ℝ) ≤ ε := by
      push_cast
      rw [hηnn_coe]
      nlinarith [h2p1η]
    rw [ENNReal.coe_nnreal_eq]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hdur_l (l : Fin p) : P {ω | ENNReal.ofReal ε <
      setDuration T (symmDiff (A l) (gridSet T N (a' l))) ω} ≤ ENNReal.ofReal ε := by
    have hsub : {ω | ENNReal.ofReal ε <
        setDuration T (symmDiff (A l) (gridSet T N (a' l))) ω} ⊆ D_dur := by
      intro ω hω
      by_contra h
      exact not_lt_of_ge (hdur_ev_l l ω h) hω
    exact (measure_mono hsub).trans (hD_dur.trans (ENNReal.ofReal_le_ofReal (by linarith [hε])))
  have hDint_l (l : Fin p) : P {ω | ε / 2 <
      ‖J l T ω - gridIntegral X T N (a₀ l) T ω‖} ≤ ENNReal.ofReal η := by
    have hsub : {ω | ε / 2 < ‖J l T ω - gridIntegral X T N (a₀ l) T ω‖} ⊆
        {ω | η < ‖J l T ω - gridIntegral X T (2 ^ n) (a₀ l) T ω‖} := by
      intro ω hω
      exact lt_of_le_of_lt hηε2 hω
    exact (measure_mono hsub).trans (hiA₀ l)
  have hchange_bound (l : Fin p) : P {ω | ε / 2 <
      ‖gridIntegral X T N (c l) T ω‖} ≤ ENNReal.ofReal (ε / 2) := by
    let Hl := gridSet T N (c l)
    have hHmeas : MeasurableSet[𝓕.predictable] Hl :=
      IsGridSet.measurableSet ⟨c l, hc_meas l, rfl⟩
    have hHintegral : IsSetIntegral 𝓕 P X Hl (gridIntegral X T N (c l)) :=
      isSetIntegral_gridSet h𝓕 hXsemi (hc_meas l)
    have hb := measure_setDuration_lt_and_lt_norm_le_initialTail h𝓕 hX hXc hXsemi
      hHmeas (gridIntegral X T N (c l)) hHintegral δ_b (show 0 < ε / 2 by positivity)
    have hb' : P {ω | setDuration T Hl ω < (δ_b : ℝ≥0∞) ∧
        ε / 2 < ‖gridIntegral X T N (c l) T ω‖} ≤ initialTail X P (2 * δ_b) (ε / 4) := by
      have hdiv : ε / 2 / 2 = ε / 4 := by ring
      simpa [hdiv] using hb
    have hsub : {ω | ε / 2 < ‖gridIntegral X T N (c l) T ω‖} ⊆
        D_dur ∪ {ω | setDuration T Hl ω < (δ_b : ℝ≥0∞) ∧
          ε / 2 < ‖gridIntegral X T N (c l) T ω‖} := by
      intro ω hω
      by_cases hdur : ω ∈ D_dur
      · exact Or.inl hdur
      · right
        have hle := hH_dur l ω hdur
        have hlt_coe : ((2 * (p : ℝ≥0) * ηnn : ℝ≥0) : ℝ≥0∞) < (δ_b : ℝ≥0∞) := by
          apply ENNReal.coe_lt_coe.2
          simpa [δ_b] using h2lt3
        exact ⟨hle.trans_lt hlt_coe, hω⟩
    calc
      P {ω | ε / 2 < ‖gridIntegral X T N (c l) T ω‖}
          ≤ P (D_dur ∪ {ω | setDuration T Hl ω < (δ_b : ℝ≥0∞) ∧
              ε / 2 < ‖gridIntegral X T N (c l) T ω‖}) := measure_mono hsub
      _ ≤ P D_dur + P {ω | setDuration T Hl ω < (δ_b : ℝ≥0∞) ∧
              ε / 2 < ‖gridIntegral X T N (c l) T ω‖} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 4) + initialTail X P (2 * δ_b) (ε / 4) :=
        add_le_add hD_dur hb'
      _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
        add_le_add le_rfl hTailBound
      _ = ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hint_l (l : Fin p) : P {ω | ε <
      ‖J l T ω - gridIntegral X T N (a' l) T ω‖} ≤ ENNReal.ofReal ε := by
    have hdecomp (ω : Ω) : J l T ω - gridIntegral X T N (a' l) T ω =
        (J l T ω - gridIntegral X T N (a₀ l) T ω) + gridIntegral X T N (c l) T ω := by
      have hgd := gridIntegral_self_sdiff (X := X) T N (a₀ l) (U l) ω
      have ha' : (fun j => a₀ l j \ U l j) = a' l := rfl
      have hc : (fun j => a₀ l j ∩ U l j) = c l := rfl
      rw [ha', hc] at hgd
      rw [hgd]
      module
    have hsub : {ω | ε < ‖J l T ω - gridIntegral X T N (a' l) T ω‖} ⊆
        {ω | ε / 2 < ‖J l T ω - gridIntegral X T N (a₀ l) T ω‖} ∪
        {ω | ε / 2 < ‖gridIntegral X T N (c l) T ω‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      have h1 : ‖J l T ω - gridIntegral X T N (a₀ l) T ω‖ ≤ ε / 2 :=
        le_of_not_gt hnot.1
      have h2 : ‖gridIntegral X T N (c l) T ω‖ ≤ ε / 2 := le_of_not_gt hnot.2
      have hsum : ‖J l T ω - gridIntegral X T N (a' l) T ω‖ ≤
          ‖J l T ω - gridIntegral X T N (a₀ l) T ω‖ +
            ‖gridIntegral X T N (c l) T ω‖ := by
        rw [hdecomp ω]
        exact norm_add_le _ _
      linarith
    have hsum_bound : ENNReal.ofReal η + ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith [hηε2]
    calc
      P {ω | ε < ‖J l T ω - gridIntegral X T N (a' l) T ω‖}
          ≤ P ({ω | ε / 2 < ‖J l T ω - gridIntegral X T N (a₀ l) T ω‖} ∪
              {ω | ε / 2 < ‖gridIntegral X T N (c l) T ω‖}) := measure_mono hsub
      _ ≤ P {ω | ε / 2 < ‖J l T ω - gridIntegral X T N (a₀ l) T ω‖} +
            P {ω | ε / 2 < ‖gridIntegral X T N (c l) T ω‖} := measure_union_le _ _
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal (ε / 2) :=
        add_le_add (hDint_l l) (hchange_bound l)
      _ ≤ ENNReal.ofReal ε := hsum_bound
  have hdisj_lt : ∀ {l k : Fin p}, l < k →
      Disjoint (gridSet T N (a' l)) (gridSet T N (a' k)) := by
    intro l k hlt
    rw [hG'_eq l, hG'_eq k, Set.disjoint_left]
    intro x hxl hxk
    have hxGl : x ∈ gridSet T N (a₀ l) := hxl.1
    have hxnotHk : x ∉ gridSet T N (c k) := hxk.2
    have hkl : (l : ℕ) < (k : ℕ) := Fin.lt_def.mp hlt
    have hmemprev : l ∈ prev k := by
      simp only [prev, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hkl
    have hxU_k : x ∈ ⋃ i ∈ prev k, gridSet T N (a₀ i) :=
      Set.mem_iUnion.2 ⟨l, Set.mem_iUnion.2 ⟨hmemprev, hxGl⟩⟩
    have : x ∈ gridSet T N (c k) := by
      rw [hH_eq k]
      exact ⟨hxk.1, hxU_k⟩
    exact hxnotHk this
  refine ⟨a', ?_, ?_, ?_, ?_⟩
  · intro l j
    exact ha'_meas l j
  · intro l k hlk
    rcases lt_or_gt_of_ne hlk with hlt | hgt
    · exact hdisj_lt hlt
    · exact (hdisj_lt hgt).symm
  · intro l
    exact hdur_l l
  · intro l
    exact hint_l l

end Kallenberg.Internal.StochasticIntegrators
