/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.DyadicGrid
public import Kallenberg.Internal.PointProcesses.SymmetricPointProcess
public import Kallenberg.Internal.PointProcesses.ExchangeableCellCounts
public import Kallenberg.Internal.PointProcesses.SimplePointProcess
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # CellUnionVoid

The void probability of finite unions of grid cells for a symmetric simple point process.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval Asymptotics

namespace Kallenberg.Internal.PointProcesses

private lemma gridIndex_ne_of_lt_of_one_lt_mul_sub {N : ℕ} [NeZero N] {u v : I}
    (huv : (u : ℝ) < (v : ℝ))
    (hmul : 1 < (N : ℝ) * ((v : ℝ) - (u : ℝ))) :
    gridIndex N u ≠ gridIndex N v := by
  intro heq
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (NeZero.pos N)
  have hNu_nonneg : 0 ≤ (u : ℝ) * (N : ℝ) := mul_nonneg u.2.1 hNpos.le
  have hNv_nonneg : 0 ≤ (v : ℝ) * (N : ℝ) := mul_nonneg v.2.1 hNpos.le
  let Fu : ℕ := ⌊(u : ℝ) * (N : ℝ)⌋₊
  let Fv : ℕ := ⌊(v : ℝ) * (N : ℝ)⌋₊
  have hNu_ge : (Fu : ℝ) ≤ (u : ℝ) * (N : ℝ) := Nat.floor_le hNu_nonneg
  have hNv_gt : (Fu : ℝ) + 1 < (v : ℝ) * (N : ℝ) := by
    have hlt := mul_lt_mul_of_pos_left huv hNpos
    nlinarith
  have hFu_succ_le_Fv : Fu + 1 ≤ Fv := by
    apply Nat.le_floor
    have hcast : ((Fu + 1 : ℕ) : ℝ) = (Fu : ℝ) + 1 := by norm_num
    rw [hcast]
    exact le_of_lt hNv_gt
  have hFv_le_N : Fv ≤ N := by
    have hNv_le : (v : ℝ) * (N : ℝ) ≤ (N : ℝ) := by
      have hv1 : (v : ℝ) ≤ 1 := v.2.2
      nlinarith
    have : (Fv : ℝ) ≤ (N : ℝ) := (Nat.floor_le hNv_nonneg).trans hNv_le
    exact_mod_cast this
  have hmin : min (N - 1) Fu = min (N - 1) Fv := by
    have h1 : (gridIndex N u).val = min (N - 1) Fu := rfl
    have h2 : (gridIndex N v).val = min (N - 1) Fv := rfl
    have := congrArg Fin.val heq
    simpa [h1, h2]
  by_cases hcase : Fv < N - 1
  · have hFu_lt : Fu < N - 1 := by omega
    have hminu : min (N - 1) Fu = Fu := Nat.min_eq_right (le_of_lt hFu_lt)
    have hminv : min (N - 1) Fv = Fv := Nat.min_eq_right (le_of_lt hcase)
    omega
  · have hle : N - 1 ≤ Fv := le_of_not_gt hcase
    have hminv : min (N - 1) Fv = N - 1 := Nat.min_eq_left hle
    have hminu : min (N - 1) Fu = N - 1 := by rw [hmin, hminv]
    have hFu_ge : N - 1 ≤ Fu := by
      have := Nat.min_le_right (N - 1) Fu
      omega
    have hNu_ge : (N : ℝ) - 1 ≤ (u : ℝ) * (N : ℝ) := by
      have hFu_le : (Fu : ℝ) ≤ (u : ℝ) * (N : ℝ) := Nat.floor_le hNu_nonneg
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos N))
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]
        norm_num
      have : ((N - 1 : ℕ) : ℝ) ≤ (Fu : ℝ) := by exact_mod_cast hFu_ge
      linarith
    have hNv_le : (v : ℝ) * (N : ℝ) ≤ (N : ℝ) := by
      have hv1 : (v : ℝ) ≤ 1 := v.2.2
      nlinarith
    nlinarith

private lemma exists_level_separating_injective {k : ℕ} (u : Fin k → I)
    (hu : Function.Injective u) :
    ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ (N : ℕ) [NeZero N], N0 ≤ N → ∀ i j : Fin k,
      gridIndex N (u i) = gridIndex N (u j) → i = j := by
  classical
  let bound : Fin k × Fin k → ℕ := fun p =>
    if h : p.1 ≠ p.2 then
      ⌈(1 : ℝ) / |(u p.1 : ℝ) - (u p.2 : ℝ)|⌉₊ + 1
    else 1
  let N0 : ℕ := max 1 ((Finset.univ : Finset (Fin k × Fin k)).sup bound)
  have hN0ge1 : 1 ≤ N0 := le_max_left _ _
  refine ⟨N0, hN0ge1, ?_⟩
  intro N _ hN i j hij
  by_contra hne
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) (le_trans hN0ge1 hN)
  have hbound_le : bound (i, j) ≤ N := by
    calc bound (i, j) ≤ (Finset.univ : Finset (Fin k × Fin k)).sup bound :=
          Finset.le_sup (Finset.mem_univ _)
      _ ≤ N0 := le_max_right _ _
      _ ≤ N := hN
  have huij : u i ≠ u j := fun h => hne (hu h)
  have hdiff : (u i : ℝ) ≠ (u j : ℝ) := fun h => huij (Subtype.ext h)
  have hbound : bound (i, j) = ⌈(1 : ℝ) / |(u i : ℝ) - (u j : ℝ)|⌉₊ + 1 := by
    simp [bound, hne]
  have hceil_le : ⌈(1 : ℝ) / |(u i : ℝ) - (u j : ℝ)|⌉₊ + 1 ≤ N := by
    rw [← hbound]; exact hbound_le
  have habs_pos : 0 < |(u i : ℝ) - (u j : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hdiff)
  have hreal_le : (⌈(1 : ℝ) / |(u i : ℝ) - (u j : ℝ)|⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast hceil_le
  have h1div_le : (1 : ℝ) / |(u i : ℝ) - (u j : ℝ)| ≤
      (⌈(1 : ℝ) / |(u i : ℝ) - (u j : ℝ)|⌉₊ : ℝ) := Nat.le_ceil _
  have hNmul : (1 : ℝ) < (N : ℝ) * |(u i : ℝ) - (u j : ℝ)| := by
    have hle' : (1 : ℝ) / |(u i : ℝ) - (u j : ℝ)| + 1 ≤ (N : ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_right hle' habs_pos.le
    have hcalc : (1 : ℝ) / |(u i : ℝ) - (u j : ℝ)| * |(u i : ℝ) - (u j : ℝ)| = 1 :=
      div_mul_cancel₀ _ (ne_of_gt habs_pos)
    nlinarith
  by_cases hlt : (u i : ℝ) < (u j : ℝ)
  · have hmul' : 1 < (N : ℝ) * ((u j : ℝ) - (u i : ℝ)) := by
      have habs : |(u i : ℝ) - (u j : ℝ)| = (u j : ℝ) - (u i : ℝ) := by
        rw [abs_of_neg (sub_neg.mpr hlt)]; ring
      simpa [habs] using hNmul
    exact gridIndex_ne_of_lt_of_one_lt_mul_sub hlt hmul' hij
  · have hgt : (u j : ℝ) < (u i : ℝ) := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hdiff)
    have hmul' : 1 < (N : ℝ) * ((u i : ℝ) - (u j : ℝ)) := by
      have hdiffpos : 0 < (u i : ℝ) - (u j : ℝ) := sub_pos.mpr hgt
      simpa [abs_of_pos hdiffpos] using hNmul
    exact (gridIndex_ne_of_lt_of_one_lt_mul_sub hgt hmul').symm hij

private lemma ae_eventually_gridCell_count_eq_of_isSymmetricUnder {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S}
    [NullSingletonClass μ] (hμ : μ ≠ 0) (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hsym : IsSymmetricUnder ξ μ P)
    {K : Set S} (hKm : MeasurableSet K) (hKfin : μ K < ∞)
    {g : S → I} {N : Set S} (hg : Measurable g)
    (hNm : MeasurableSet N) (hN0 : ((μ K)⁻¹ • μ.restrict K) N = 0)
    (hgInj : Set.InjOn g Nᶜ) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ξ ω K = (k : ℝ≥0∞) →
      ∀ᶠ j : ℕ in atTop,
        (Finset.univ.filter fun i : Fin (2 ^ j) => ξ ω (gridCell K g j i) ≠ 0).card = k := by
  classical
  let N' : Set S := N ∩ K
  have hN'm : MeasurableSet N' := hNm.inter hKm
  have hresN : (μ.restrict K) N = 0 := by
    have hsm := hN0
    rw [Measure.smul_apply, smul_eq_mul] at hsm
    have hinv : (μ K)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ne_of_lt hKfin)
    exact (mul_eq_zero.mp hsm).resolve_left hinv
  have hN'0 : μ N' = 0 := by
    have h1 : μ (N ∩ K) = 0 := by
      rw [Measure.restrict_apply hNm] at hresN
      exact hresN
    simpa [N'] using h1
  have hNzero : ∀ᵐ ω ∂P, ξ ω N' = 0 :=
    ae_apply_eq_zero_of_measure_eq_zero_of_isSymmetricUnder hμ hξ hsym hN'm hN'0
  filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure, hs, hNzero] with ω hbf hpt hsimple hNw
  intro k hk
  let ρ : Measure S := (ξ ω).restrict K
  have hbfρ : ρ.IsBoundedlyFinite := by
    have := hbf; infer_instance
  have hptρ : ρ.IsPointMeasure := by
    intro B hB hBb
    rw [Measure.restrict_apply hB]
    exact hpt _ (hB.inter hKm) (hBb.subset Set.inter_subset_left)
  have hsimpleρ : ρ.IsSimplePointMeasure := by
    refine ⟨hptρ, fun s => ?_⟩
    obtain ⟨n, hn⟩ := hptρ {s} (measurableSet_singleton s) Bornology.isBounded_singleton
    have hρval : ρ {s} = (ξ ω) ({s} ∩ K) := by
      rw [Measure.restrict_apply (measurableSet_singleton s)]
    have hle : (ξ ω) ({s} ∩ K) ≤ 1 := by
      calc (ξ ω) ({s} ∩ K) ≤ (ξ ω) {s} := measure_mono Set.inter_subset_left
        _ ≤ 1 := by
          rcases hsimple.2 s with h0 | h1
          · rw [h0]; simp
          · rw [h1]
    have hle' : (n : ℝ≥0∞) ≤ 1 := by
      have hn' : (ξ ω) ({s} ∩ K) = (n : ℝ≥0∞) := by
        rw [← hρval, hn]
      rwa [hn'] at hle
    have hnat : n ≤ 1 := by exact_mod_cast hle'
    have hcases : n = 0 ∨ n = 1 := by omega
    rw [hn]
    rcases hcases with h0 | h1 <;> simp [*]
  have hunivρ : ρ Set.univ = (k : ℝ≥0∞) := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hk
  obtain ⟨x, hxinj, hsum⟩ := exists_fin_sum_dirac_of_isSimplePointMeasure hbfρ hsimpleρ hunivρ
  have hx_sing : ∀ i : Fin k, ρ {x i} = 1 := by
    intro i
    rw [hsum, Measure.finsetSum_apply]
    have hterm : ∀ j : Fin k, (Measure.dirac (x j)) {x i} = if j = i then 1 else 0 := by
      intro j
      rw [Measure.dirac_apply' _ (measurableSet_singleton (x i))]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : x j ≠ x i := fun h => hji (hxinj h)
        simp [hji, hne]
    simp_rw [hterm]
    simp
  have hxK : ∀ i : Fin k, x i ∈ K := by
    intro i
    by_contra hnot
    have hρsing : ρ {x i} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton (x i))]
      have hdisj : ({x i} : Set S) ∩ K = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hy, hyK⟩
        subst hy
        exact hnot hyK
      rw [hdisj, measure_empty]
    have := hx_sing i
    rw [hρsing] at this
    norm_num at this
  have hρN' : ρ N' = 0 := by
    rw [Measure.restrict_apply hN'm, Set.inter_eq_left.mpr (fun y hy => hy.2)]
    exact hNw
  have hxN' : ∀ i : Fin k, x i ∉ N' := by
    intro i hi
    have hle : ρ {x i} ≤ ρ N' := measure_mono (Set.singleton_subset_iff.mpr hi)
    rw [hx_sing i, hρN'] at hle
    norm_num at hle
  let u : Fin k → I := fun i => g (x i)
  have huinj : Function.Injective u := by
    intro i j hij
    have hxeq : x i = x j :=
      hgInj (show x i ∈ Nᶜ from fun h => hxN' i ⟨h, hxK i⟩)
        (show x j ∈ Nᶜ from fun h => hxN' j ⟨h, hxK j⟩) hij
    exact hxinj hxeq
  obtain ⟨N0, hN0ge1, hsep⟩ := exists_level_separating_injective u huinj
  refine eventually_atTop.mpr ⟨N0, fun j hj => ?_⟩
  let Nlev : ℕ := 2 ^ j
  have hNlev_ne : NeZero Nlev := ⟨by positivity⟩
  have hNlev_ge : N0 ≤ Nlev := by
    have h1 : N0 ≤ j := hj
    have h2 : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  have hginj : Function.Injective (fun i : Fin k => gridIndex Nlev (u i)) := by
    intro i j' hij
    exact hsep Nlev hNlev_ge i j' hij
  have hfilter_eq : (Finset.univ.filter fun a : Fin Nlev => ξ ω (gridCell K g j a) ≠ 0) =
      Finset.univ.image (fun i : Fin k => gridIndex Nlev (u i)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    have hρcell : ρ (gridCell K g j a) = ξ ω (gridCell K g j a) := by
      have hcellK : gridCell K g j a ⊆ K := Set.inter_subset_left
      rw [Measure.restrict_apply (measurableSet_gridCell hKm hg j a),
        Set.inter_eq_left.mpr hcellK]
    have hval : ξ ω (gridCell K g j a) =
        ∑ i : Fin k, (if gridIndex Nlev (u i) = a then (1 : ℝ≥0∞) else 0) := by
      rw [← hρcell, hsum, Measure.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.dirac_apply' _ (measurableSet_gridCell hKm hg j a)]
      have hmem : x i ∈ gridCell K g j a ↔ gridIndex Nlev (u i) = a := by
        have h1 : g (x i) ∈ gridInterval (2 ^ j) a ↔ gridIndex (2 ^ j) (g (x i)) = a := by
          rw [mem_gridInterval_iff, eq_comm]
        simpa [gridCell, u, hxK i, Nlev] using h1
      by_cases hcond : gridIndex Nlev (u i) = a
      · have := hmem.mpr hcond
        simp [hcond, this]
      · have := hmem.not.mpr hcond
        simp [hcond, this]
    rw [hval]
    constructor
    · intro hne
      by_contra hnone
      push Not at hnone
      apply hne
      rw [Finset.sum_eq_zero_iff]
      intro i _
      simp [hnone i]
    · rintro ⟨i, rfl⟩
      intro hzero
      have h0 := (Finset.sum_eq_zero_iff.mp hzero) i (Finset.mem_univ i)
      simp at h0
  rw [hfilter_eq, Finset.card_image_of_injective _ hginj]
  simp

private lemma measurableSet_filter_card_eq {Ω : Type*} {m : MeasurableSpace Ω} {N : ℕ}
    {X : Ω → Fin N → ℝ≥0∞} (hXm : Measurable X) (k : ℕ) :
    MeasurableSet {ω | (Finset.univ.filter fun i => X ω i ≠ 0).card = k} := by
  classical
  let O : Ω → Finset (Fin N) := fun ω => Finset.univ.filter fun i => X ω i ≠ 0
  have hO : ∀ T : Finset (Fin N), MeasurableSet {ω | O ω = T} := by
    intro T
    have heq : {ω | O ω = T} = ⋂ i : Fin N, {ω | (X ω i ≠ 0) ↔ i ∈ T} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, O]
      constructor
      · intro h i
        have hi := congrArg (fun s : Finset (Fin N) => i ∈ s) h
        simpa [O] using hi
      · intro h
        ext i
        have hi := h i
        simpa [O] using hi
    rw [heq]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : i ∈ T
    · have hset : {ω | (X ω i ≠ 0) ↔ i ∈ T} = {ω | X ω i ≠ 0} := by
        ext ω; simp [hi]
      rw [hset]
      exact (measurableSet_eq_fun ((measurable_pi_iff.mp hXm) i) measurable_const).compl
    · have hset : {ω | (X ω i ≠ 0) ↔ i ∈ T} = {ω | X ω i = 0} := by
        ext ω; simp [hi]
      rw [hset]
      exact measurableSet_eq_fun ((measurable_pi_iff.mp hXm) i) measurable_const
  have hcard : {ω | (O ω).card = k} =
      ⋃ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)), {ω | O ω = T} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_powersetCard]
    constructor
    · intro h; exact ⟨O ω, ⟨Finset.subset_univ _, h⟩, rfl⟩
    · rintro ⟨T, ⟨_, hT⟩, hOT⟩; rw [hOT]; exact hT
  rw [hcard]
  exact Finset.measurableSet_biUnion _ (fun T _ => hO T)

/-- For a symmetric simple point process, the probability that a finite union of grid cells is empty
and the containing set has `k` points equals `(1 - |A0| / 2^j0)^k` times the probability of `k`
points. -/
lemma measure_cellUnion_void_of_isSymmetricUnder {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S}
    [NullSingletonClass μ] (hμ : μ ≠ 0) (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hsym : IsSymmetricUnder ξ μ P)
    {K : Set S} (hKm : MeasurableSet K) (hKpos : 0 < μ K) (hKfin : μ K < ∞)
    {g : S → I} {N : Set S} (hg : Measurable g)
    (hgmp : MeasurePreserving g ((μ K)⁻¹ • μ.restrict K) volume)
    (hNm : MeasurableSet N) (hN0 : ((μ K)⁻¹ • μ.restrict K) N = 0)
    (hgInj : Set.InjOn g Nᶜ) (j0 : ℕ) (A0 : Finset (Fin (2 ^ j0))) (k : ℕ) :
    P {ω | ξ ω (⋃ i ∈ A0, gridCell K g j0 i) = 0 ∧ ξ ω K = (k : ℝ≥0∞)} =
      ENNReal.ofReal ((1 - (A0.card : ℝ) / (2 ^ j0 : ℕ)) ^ k) *
        P {ω | ξ ω K = (k : ℝ≥0∞)} := by
  classical
  let N0 : ℕ := 2 ^ j0
  have hN0pos : 0 < N0 := by positivity
  have hA0le : A0.card ≤ N0 := by
    have := Finset.card_le_univ A0
    simpa [N0] using this
  let A : Set S := ⋃ i ∈ A0, gridCell K g j0 i
  let E : ℕ → Set Ω := fun d =>
    {ω | (Finset.univ.filter fun i : Fin (2 ^ (j0 + d)) =>
        ξ ω (gridCell K g (j0 + d) i) ≠ 0).card = k ∧ ξ ω K = (k : ℝ≥0∞)}
  let E0 : Set Ω := {ω | ξ ω K = (k : ℝ≥0∞)}
  let L : ℕ → Set Ω := fun d =>
    {ω | ξ ω A = 0 ∧
        (Finset.univ.filter fun i : Fin (2 ^ (j0 + d)) =>
          ξ ω (gridCell K g (j0 + d) i) ≠ 0).card = k ∧ ξ ω K = (k : ℝ≥0∞)}
  let L0 : Set Ω := {ω | ξ ω A = 0 ∧ ξ ω K = (k : ℝ≥0∞)}
  let p0 : ℝ≥0∞ := P E0
  let q : ℝ≥0∞ := P L0
  have hKm' : MeasurableSet {ω | ξ ω K = (k : ℝ≥0∞)} :=
    measurableSet_eq_fun ((Measure.measurable_coe hKm).comp hξ.measurable) measurable_const
  have hAm : MeasurableSet A :=
    Finset.measurableSet_biUnion A0 (fun i _ => measurableSet_gridCell hKm hg j0 i)
  have hAmeas : MeasurableSet {ω | ξ ω A = 0} :=
    (Measure.measurable_coe hAm).comp hξ.measurable (measurableSet_singleton (0 : ℝ≥0∞))
  have hEm : ∀ d, MeasurableSet (E d) := by
    intro d
    let Nlev := 2 ^ (j0 + d)
    let Xd : Ω → Fin Nlev → ℝ≥0∞ := fun ω i => ξ ω (gridCell K g (j0 + d) i)
    have hXm : Measurable Xd := measurable_pi_iff.2 fun i =>
      (Measure.measurable_coe (measurableSet_gridCell hKm hg (j0 + d) i)).comp hξ.measurable
    have hcardm : MeasurableSet
        {ω | (Finset.univ.filter fun i : Fin Nlev => Xd ω i ≠ 0).card = k} :=
      measurableSet_filter_card_eq hXm k
    have hset : E d = {ω | (Finset.univ.filter fun i : Fin Nlev => Xd ω i ≠ 0).card = k} ∩
        {ω | ξ ω K = (k : ℝ≥0∞)} := by
      ext ω; simp [E, Nlev, Xd]
    rw [hset]
    exact hcardm.inter hKm'
  have hLm : ∀ d, MeasurableSet (L d) := by
    intro d
    let Nlev := 2 ^ (j0 + d)
    let Xd : Ω → Fin Nlev → ℝ≥0∞ := fun ω i => ξ ω (gridCell K g (j0 + d) i)
    have hXm : Measurable Xd := measurable_pi_iff.2 fun i =>
      (Measure.measurable_coe (measurableSet_gridCell hKm hg (j0 + d) i)).comp hξ.measurable
    have hcardm : MeasurableSet
        {ω | (Finset.univ.filter fun i : Fin Nlev => Xd ω i ≠ 0).card = k} :=
      measurableSet_filter_card_eq hXm k
    have hset : L d = {ω | ξ ω A = 0} ∩
        ({ω | (Finset.univ.filter fun i : Fin Nlev => Xd ω i ≠ 0).card = k} ∩
          {ω | ξ ω K = (k : ℝ≥0∞)}) := by
      ext ω; simp [L, Nlev, Xd]
    rw [hset]
    exact hAmeas.inter (hcardm.inter hKm')
  have hae_count := ae_eventually_gridCell_count_eq_of_isSymmetricUnder hμ hξ hs hsym
    hKm hKfin hg hNm hN0 hgInj
  have hae_fixed : ∀ᵐ ω ∂P, ξ ω K = (k : ℝ≥0∞) → ∀ᶠ d : ℕ in atTop,
      (Finset.univ.filter fun i : Fin (2 ^ (j0 + d)) =>
        ξ ω (gridCell K g (j0 + d) i) ≠ 0).card = k := by
    filter_upwards [hae_count] with ω hω hkω
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hω k hkω)
    exact eventually_atTop.mpr ⟨J, fun d hd => hJ (j0 + d) (by omega)⟩
  have hE_lim : ∀ᵐ ω ∂P, ∀ᶠ d : ℕ in atTop, ω ∈ E d ↔ ω ∈ E0 := by
    filter_upwards [hae_fixed] with ω hω
    by_cases hkω : ξ ω K = (k : ℝ≥0∞)
    · filter_upwards [hω hkω] with d hd
      simp [E, E0, hkω, hd]
    · filter_upwards with d
      simp [E, E0, hkω]
  have hL_lim : ∀ᵐ ω ∂P, ∀ᶠ d : ℕ in atTop, ω ∈ L d ↔ ω ∈ L0 := by
    filter_upwards [hae_fixed] with ω hω
    by_cases h0 : ξ ω A = 0 ∧ ξ ω K = (k : ℝ≥0∞)
    · filter_upwards [hω h0.2] with d hd
      simp [L, L0, h0.1, h0.2, hd]
    · filter_upwards with d
      simp only [L, L0, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hA, _, hK⟩; exact absurd ⟨hA, hK⟩ h0
      · intro h; exact absurd h h0
  have hE_tend : Tendsto (fun d => P (E d)) atTop (𝓝 p0) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (L := atTop)
      hKm' hEm hE_lim
  have hL_tend : Tendsto (fun d => P (L d)) atTop (𝓝 q) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (L := atTop)
      (hAmeas.inter hKm') hLm hL_lim
  have hformula : ∀ d : ℕ,
      P (L d) * (((N0 * 2 ^ d).choose k : ℕ) : ℝ≥0∞) =
        ((((N0 - A0.card) * 2 ^ d).choose k : ℕ) : ℝ≥0∞) * P (E d) := by
    intro d
    let Nlev : ℕ := 2 ^ (j0 + d)
    let C : Fin Nlev → Set S := fun i => gridCell K g (j0 + d) i
    have hNlev_mul : Nlev = N0 * 2 ^ d := by
      dsimp [Nlev, N0]; rw [pow_add]
    have hNlev_ne : NeZero Nlev := ⟨by positivity⟩
    have hCm : ∀ i, MeasurableSet (C i) := fun i => measurableSet_gridCell hKm hg (j0 + d) i
    have hCdisj : Pairwise fun i j' => Disjoint (C i) (C j') := gridCell_disjoint K g (j0 + d)
    have hCmass : ∀ i, μ (C i) = μ K * (2 ^ (j0 + d) : ℝ≥0∞)⁻¹ := by
      intro i
      exact measure_gridCell (μ := μ) (K := K) (K' := K) (g := g) hKm subset_rfl rfl hg
        hKpos.ne' (ne_of_lt hKfin) hgmp (j0 + d) i
    have hpow_pos : (0 : ℝ≥0∞) < (2 ^ (j0 + d) : ℝ≥0∞) := ENNReal.pow_pos (by norm_num) _
    have hpow_ne_top : (2 ^ (j0 + d) : ℝ≥0∞) ≠ ∞ :=
      (ENNReal.pow_lt_top (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
    have hCpos : 0 < μ (C 0) := by
      rw [hCmass 0]
      exact ENNReal.mul_pos hKpos.ne' (ENNReal.inv_ne_zero.mpr hpow_ne_top)
    have hCfin : μ (C 0) < ∞ := by
      rw [hCmass 0]
      exact ENNReal.mul_lt_top hKfin (ENNReal.inv_lt_top.mpr hpow_pos)
    have hCμ : ∀ i, μ (C i) = μ (C 0) := fun i => by rw [hCmass i, hCmass 0]
    let X : Ω → Fin Nlev → ℝ≥0∞ := fun ω i => ξ ω (C i)
    have hXm : Measurable X := measurable_pi_iff.2 fun i =>
      (Measure.measurable_coe (hCm i)).comp hξ.measurable
    have hexch : ∀ e : Equiv.Perm (Fin Nlev),
        IdentDistrib (fun ω i => X ω i) (fun ω i => X ω (e i)) P P := by
      intro e
      exact identDistrib_cellCounts_perm (μ := μ) hμ hξ hsym hCm hCdisj hCpos hCfin hCμ e
    let Afine : Finset (Fin Nlev) := refinedSet j0 A0 d
    have hAfineCard : Afine.card = A0.card * 2 ^ d :=
      card_refinedSet (μ := μ) (K := K) (K' := K) (g := g) hKm subset_rfl rfl hg
        hKpos.ne' (ne_of_lt hKfin) hgmp j0 A0 d
    have hdisj_iff : ∀ ω, Disjoint (Finset.univ.filter fun i : Fin Nlev => X ω i ≠ 0) Afine ↔
        ξ ω A = 0 := by
      intro ω
      have hAmeasure : ξ ω A = ∑ i ∈ Afine, ξ ω (C i) := by
        have hAeq : A = ⋃ i ∈ Afine, C i := (gridCell_union_refinedSet K g j0 A0 d).symm
        rw [hAeq]
        exact measure_biUnion_finset (fun i _ j' _ hij => hCdisj hij) (fun i _ => hCm i)
      rw [hAmeasure]
      constructor
      · intro hdisj
        rw [Finset.sum_eq_zero_iff]
        intro i hi
        by_contra hne
        have hOi : i ∈ Finset.univ.filter (fun i : Fin Nlev => X ω i ≠ 0) := by
          simp [X, C, hne]
        exact Finset.disjoint_left.mp hdisj hOi hi
      · intro hzero
        rw [Finset.sum_eq_zero_iff] at hzero
        rw [Finset.disjoint_left]
        intro i hiO hiA
        have hXi : X ω i ≠ 0 := by simpa using hiO
        exact hXi (hzero i hiA)
    have hsumX : ∀ ω, (∑ i : Fin Nlev, X ω i) = ξ ω K := by
      intro ω
      have hKmeasure : (∑ i : Fin Nlev, ξ ω (C i)) = ξ ω K := by
        have hKeq : K = ⋃ i : Fin Nlev, C i := (gridCell_union K g (j0 + d)).symm
        rw [hKeq]
        have h := measure_biUnion_finset (μ := ξ ω) (s := (Finset.univ : Finset (Fin Nlev)))
          (f := C) (fun i _ j' _ hij => hCdisj hij) (fun i _ => hCm i)
        have hun : (⋃ i ∈ (Finset.univ : Finset (Fin Nlev)), C i) = (⋃ i : Fin Nlev, C i) := by
          simp
        calc (∑ i : Fin Nlev, ξ ω (C i))
            = ∑ i ∈ (Finset.univ : Finset (Fin Nlev)), ξ ω (C i) := by simp
          _ = ξ ω (⋃ i ∈ (Finset.univ : Finset (Fin Nlev)), C i) := h.symm
          _ = ξ ω (⋃ i : Fin Nlev, C i) := by rw [hun]
      simpa [X] using hKmeasure
    have hLset : {ω | Disjoint (Finset.univ.filter fun i : Fin Nlev => X ω i ≠ 0) Afine ∧
          (Finset.univ.filter fun i : Fin Nlev => X ω i ≠ 0).card = k ∧
          (∑ i, X ω i) ∈ ({(k : ℝ≥0∞)} : Set ℝ≥0∞)} = L d := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hdisj_iff ω, hsumX ω]
      simp [L, Nlev, X, C]
    have hEset : {ω | (Finset.univ.filter fun i : Fin Nlev => X ω i ≠ 0).card = k ∧
          (∑ i, X ω i) ∈ ({(k : ℝ≥0∞)} : Set ℝ≥0∞)} = E d := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hsumX ω]
      simp [E, Nlev, X, C]
    have hex := exchangeable_counts_void_prob hXm hexch Afine k (measurableSet_singleton (k : ℝ≥0∞))
    rw [hLset, hEset, hAfineCard] at hex
    have hsub : N0 * 2 ^ d - A0.card * 2 ^ d = (N0 - A0.card) * 2 ^ d := by
      rw [← Nat.sub_mul]
    rw [hNlev_mul, hsub] at hex
    exact hex
  have hratio : Tendsto (fun d : ℕ =>
      ((((N0 - A0.card) * 2 ^ d).choose k : ℝ) / ((N0 * 2 ^ d).choose k : ℝ)))
      atTop (𝓝 ((1 - (A0.card : ℝ) / (2 ^ j0 : ℕ)) ^ k)) := by
    have hpow : Tendsto (fun d : ℕ => 2 ^ d) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨b, fun d hd => le_trans hd Nat.lt_two_pow_self.le⟩
    exact (tendsto_choose_ratio k N0 A0.card hN0pos hA0le).comp hpow
  have hden_pos : ∀ᶠ d : ℕ in atTop, 0 < ((N0 * 2 ^ d).choose k : ℝ) := by
    refine eventually_atTop.mpr ⟨k, fun d hd => ?_⟩
    have hN0ge1 : 1 ≤ N0 := by dsimp [N0]; exact Nat.one_le_two_pow
    have h2ge : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
    have hge : k ≤ N0 * 2 ^ d := by
      calc k ≤ d := hd
        _ ≤ 2 ^ d := h2ge
        _ ≤ N0 * 2 ^ d := Nat.le_mul_of_pos_left (2 ^ d) hN0ge1
    have hchoose : 0 < (N0 * 2 ^ d).choose k := Nat.choose_pos hge
    exact_mod_cast hchoose
  have hreal_seq : ∀ᶠ d : ℕ in atTop, (P (L d)).toReal =
      ((((N0 - A0.card) * 2 ^ d).choose k : ℝ) / ((N0 * 2 ^ d).choose k : ℝ)) *
        (P (E d)).toReal := by
    filter_upwards [hden_pos] with d hd
    have h := congrArg ENNReal.toReal (hformula d)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
    have hden_ne : ((N0 * 2 ^ d).choose k : ℝ) ≠ 0 := ne_of_gt hd
    calc (P (L d)).toReal
        = ((P (L d)).toReal * ((N0 * 2 ^ d).choose k : ℝ)) /
            ((N0 * 2 ^ d).choose k : ℝ) := by
          field_simp [hden_ne]
      _ = ((((N0 - A0.card) * 2 ^ d).choose k : ℝ) * (P (E d)).toReal) /
            ((N0 * 2 ^ d).choose k : ℝ) := by rw [h]
      _ = ((((N0 - A0.card) * 2 ^ d).choose k : ℝ) / ((N0 * 2 ^ d).choose k : ℝ)) *
            (P (E d)).toReal := by ring
  have hqne : q ≠ ∞ := measure_ne_top P _
  have hpne : p0 ≠ ∞ := measure_ne_top P _
  have hl_tend : Tendsto (fun d => (P (L d)).toReal) atTop (𝓝 q.toReal) :=
    (ENNReal.tendsto_toReal hqne).comp hL_tend
  have hp_tend : Tendsto (fun d => (P (E d)).toReal) atTop (𝓝 p0.toReal) :=
    (ENNReal.tendsto_toReal hpne).comp hE_tend
  have hreal_lim : Tendsto (fun d : ℕ =>
      ((((N0 - A0.card) * 2 ^ d).choose k : ℝ) / ((N0 * 2 ^ d).choose k : ℝ)) *
        (P (E d)).toReal) atTop
      (𝓝 (((1 - (A0.card : ℝ) / (2 ^ j0 : ℕ)) ^ k) * p0.toReal)) :=
    hratio.mul hp_tend
  have hreal : q.toReal = ((1 - (A0.card : ℝ) / (2 ^ j0 : ℕ)) ^ k) * p0.toReal :=
    tendsto_nhds_unique (Tendsto.congr' hreal_seq hl_tend) hreal_lim
  have hr_nonneg : 0 ≤ (1 - (A0.card : ℝ) / (2 ^ j0 : ℕ)) ^ k := by
    apply pow_nonneg
    have hN0R : (0 : ℝ) < (2 ^ j0 : ℕ) := by positivity
    have hle : (A0.card : ℝ) ≤ (2 ^ j0 : ℕ) := by exact_mod_cast hA0le
    rw [sub_nonneg, div_le_one hN0R]
    exact hle
  calc q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hqne).symm
    _ = ENNReal.ofReal (((1 - (A0.card : ℝ) / (2 ^ j0 : ℕ)) ^ k) * p0.toReal) := by rw [hreal]
    _ = ENNReal.ofReal ((1 - (A0.card : ℝ) / (2 ^ j0 : ℕ)) ^ k) *
          ENNReal.ofReal p0.toReal := ENNReal.ofReal_mul hr_nonneg
    _ = ENNReal.ofReal ((1 - (A0.card : ℝ) / (2 ^ j0 : ℕ)) ^ k) * p0 := by
          rw [ENNReal.ofReal_toReal hpne]

end Kallenberg.Internal.PointProcesses
