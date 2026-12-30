/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.Atomless
public import Kallenberg.Internal.PointProcesses.SymmetricPointProcess
public import Kallenberg.Internal.PointProcesses.CellPermutation
public import Kallenberg.Internal.PointProcesses.DyadicGrid
public import Kallenberg.Internal.PointProcesses.CellUnionVoid

/-! # SubsetVoid

The void probability of arbitrary measurable subsets for a symmetric simple point process, obtained
from the grid-cell estimates by approximation. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval Asymptotics

namespace Kallenberg.Internal.PointProcesses

private lemma measure_dyadic_subset_void_of_isSymmetricUnder {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    [NullSingletonClass μ] (hμ : μ ≠ 0) (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hsym : IsSymmetricUnder ξ μ P)
    {K : Set S} (hKm : MeasurableSet K) (hKpos : 0 < μ K) (hKfin : μ K < ∞)
    (a : S) {g : S → I} {N : Set S} (hg : Measurable g)
    (hgmp : MeasurePreserving g ((μ K)⁻¹ • μ.restrict K) volume)
    (hNm : MeasurableSet N) (hN0 : ((μ K)⁻¹ • μ.restrict K) N = 0)
    (hgInj : Set.InjOn g Nᶜ) {j : ℕ} {C : Set S} (hCm : MeasurableSet C) (hCK : C ⊆ K)
    (A0 : Finset (Fin (2 ^ j)))
    (hμC : μ C = (A0.card : ℝ≥0∞) * (μ K * (2 ^ j : ℝ≥0∞)⁻¹)) (k : ℕ) :
    P {ω | ξ ω C = 0 ∧ ξ ω K = (k : ℝ≥0∞)} =
      ENNReal.ofReal ((1 - (A0.card : ℝ) / (2 ^ j : ℕ)) ^ k) *
        P {ω | ξ ω K = (k : ℝ≥0∞)} := by
  classical
  let A : Set S := ⋃ i ∈ A0, gridCell K g j i
  have hAm : MeasurableSet A :=
    Finset.measurableSet_biUnion A0 (fun i _ => measurableSet_gridCell hKm hg j i)
  have hAK : A ⊆ K := by
    intro x hx
    rcases Set.mem_iUnion₂.1 hx with ⟨i, _, hxi⟩
    exact hxi.1
  have hμA : μ A = (A0.card : ℝ≥0∞) * (μ K * (2 ^ j : ℝ≥0∞)⁻¹) := by
    simpa [A] using measure_biUnion_gridCell (μ := μ) (K := K) (K' := K) (g := g)
      hKm subset_rfl rfl hg hKpos.ne' (ne_of_lt hKfin) hgmp A0
  have hμAC : μ A = μ C := hμA.trans hμC.symm
  have hAv := measure_cellUnion_void_of_isSymmetricUnder hμ hξ hs hsym hKm hKpos hKfin hg hgmp
    hNm hN0 hgInj j A0 k
  obtain ⟨f, hfm, hfmp, hA_sdiff, hferC_sdiff, hK_sdiff, hferK_sdiff⟩ :=
    exists_measurePreserving_map_subsets a hKm hKfin hAm hCm hAK hCK hμAC
  have hnullC : ∀ᵐ ω ∂P, ξ ω (f ⁻¹' C) = ξ ω A := by
    let E : Set S := (f ⁻¹' C \ A) ∪ (A \ f ⁻¹' C)
    have hEm : MeasurableSet E :=
      ((hfm hCm).diff hAm).union (hAm.diff (hfm hCm))
    have hE0 : μ E = 0 := measure_union_null hferC_sdiff hA_sdiff
    have hξE : ∀ᵐ ω ∂P, ξ ω E = 0 :=
      ae_apply_eq_zero_of_measure_eq_zero_of_isSymmetricUnder hμ hξ hsym hEm hE0
    filter_upwards [hξE] with ω hω
    exact measure_eq_of_subset_sdiff_of_measure_zero (hfm hCm) hAm
      (Set.subset_union_left) (Set.subset_union_right) hω
  have hnullK : ∀ᵐ ω ∂P, ξ ω (f ⁻¹' K) = ξ ω K := by
    let E : Set S := (f ⁻¹' K \ K) ∪ (K \ f ⁻¹' K)
    have hEm : MeasurableSet E :=
      ((hfm hKm).diff hKm).union (hKm.diff (hfm hKm))
    have hE0 : μ E = 0 := measure_union_null hferK_sdiff hK_sdiff
    have hξE : ∀ᵐ ω ∂P, ξ ω E = 0 :=
      ae_apply_eq_zero_of_measure_eq_zero_of_isSymmetricUnder hμ hξ hsym hEm hE0
    filter_upwards [hξE] with ω hω
    exact measure_eq_of_subset_sdiff_of_measure_zero (hfm hKm) hKm
      (Set.subset_union_left) (Set.subset_union_right) hω
  have hae_mapped : ∀ᵐ ω ∂P,
      ((ξ ω).map f C, (ξ ω).map f K) = (ξ ω A, ξ ω K) := by
    filter_upwards [hnullC, hnullK] with ω hC hK
    rw [Measure.map_apply hfm hCm, Measure.map_apply hfm hKm, hC, hK]
  let G : Measure S → ℝ≥0∞ × ℝ≥0∞ := fun ν => (ν C, ν K)
  have hGm : Measurable G :=
    (Measure.measurable_coe hCm).prodMk (Measure.measurable_coe hKm)
  have hmap : IdentDistrib (fun ω => (ξ ω).map f) ξ P P := hsym f hfmp
  have hId1 : IdentDistrib (fun ω => G ((ξ ω).map f)) (fun ω => G (ξ ω)) P P :=
    hmap.comp hGm
  have hmeasMapped : Measurable fun ω => G ((ξ ω).map f) :=
    hGm.comp ((Measure.measurable_map f hfm).comp hξ.measurable)
  have hId2 : IdentDistrib (fun ω => G ((ξ ω).map f))
      (fun ω => (ξ ω A, ξ ω K)) P P := by
    refine IdentDistrib.of_ae_eq hmeasMapped.aemeasurable ?_
    filter_upwards [hae_mapped] with ω hω
    simpa [G] using hω
  have hIdAC : IdentDistrib (fun ω => (ξ ω A, ξ ω K))
      (fun ω => (ξ ω C, ξ ω K)) P P := hId2.symm.trans hId1
  let S0 : Set (ℝ≥0∞ × ℝ≥0∞) := {(0, (k : ℝ≥0∞))}
  have hS0meas : MeasurableSet S0 := measurableSet_singleton _
  have hm := hIdAC.measure_mem_eq hS0meas
  have hpre : (fun ω => (ξ ω A, ξ ω K)) ⁻¹' S0 =
      {ω | ξ ω A = 0 ∧ ξ ω K = (k : ℝ≥0∞)} := by
    ext ω; simp [S0]
  have hpre2 : (fun ω => (ξ ω C, ξ ω K)) ⁻¹' S0 =
      {ω | ξ ω C = 0 ∧ ξ ω K = (k : ℝ≥0∞)} := by
    ext ω; simp [S0]
  have hsets : P {ω | ξ ω A = 0 ∧ ξ ω K = (k : ℝ≥0∞)} =
      P {ω | ξ ω C = 0 ∧ ξ ω K = (k : ℝ≥0∞)} := by
    rw [← hpre, ← hpre2]
    exact hm
  rw [← hsets, hAv]

private lemma exists_finset_card_le {N c : ℕ} (hc : c ≤ N) :
    ∃ A0 : Finset (Fin N), A0.card = c := by
  classical
  let emb : Fin c → Fin N := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hc⟩
  refine ⟨Finset.univ.image emb, ?_⟩
  rw [Finset.card_image_of_injective _ ?_]
  · simp
  · intro i j hij
    exact Fin.ext (by simpa [emb] using congrArg Fin.val hij)

private lemma tendsto_floor_div_pow_two (t : ℝ) (ht0 : 0 ≤ t) :
    Tendsto (fun m : ℕ => (Nat.floor (t * (2 : ℝ) ^ m) : ℝ) / (2 : ℝ) ^ m)
      atTop (𝓝 t) := by
  have hNpos : ∀ m : ℕ, (0 : ℝ) < (2 : ℝ) ^ m := fun m => pow_pos (by norm_num) _
  have hNtend : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hinv : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
    hNtend.inv_tendsto_atTop
  have hlow : Tendsto (fun m : ℕ => t - ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub hinv
  have hup : Tendsto (fun m : ℕ => t + ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup ?_ ?_
  · intro m
    dsimp only
    have hNp := hNpos m
    have hinvpos : 0 < ((2 : ℝ) ^ m)⁻¹ := inv_pos.mpr hNp
    have hfloor_gt : t * (2 : ℝ) ^ m - 1 < (Nat.floor (t * (2 : ℝ) ^ m) : ℝ) := by
      have := Nat.lt_floor_add_one (t * (2 : ℝ) ^ m)
      linarith
    have hdiv := div_lt_div_of_pos_right hfloor_gt hNp
    have hcalc : (t * (2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m = t - ((2 : ℝ) ^ m)⁻¹ := by
      field_simp [hNp.ne']
    linarith
  · intro m
    dsimp only
    have hNp := hNpos m
    have hinvpos : 0 < ((2 : ℝ) ^ m)⁻¹ := inv_pos.mpr hNp
    have hfloor_le : (Nat.floor (t * (2 : ℝ) ^ m) : ℝ) ≤ t * (2 : ℝ) ^ m :=
      Nat.floor_le (mul_nonneg ht0 hNp.le)
    have hdiv := div_le_div_of_nonneg_right hfloor_le hNp.le
    have hcalc : (t * (2 : ℝ) ^ m) / (2 : ℝ) ^ m = t := by field_simp [hNp.ne']
    linarith

private lemma tendsto_ceil_div_pow_two (t : ℝ) (ht0 : 0 ≤ t) :
    Tendsto (fun m : ℕ => (Nat.ceil (t * (2 : ℝ) ^ m) : ℝ) / (2 : ℝ) ^ m)
      atTop (𝓝 t) := by
  have hNpos : ∀ m : ℕ, (0 : ℝ) < (2 : ℝ) ^ m := fun m => pow_pos (by norm_num) _
  have hNtend : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hinv : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
    hNtend.inv_tendsto_atTop
  have hlow : Tendsto (fun m : ℕ => t - ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub hinv
  have hup : Tendsto (fun m : ℕ => t + ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup ?_ ?_
  · intro m
    dsimp only
    have hNp := hNpos m
    have hinvpos : 0 < ((2 : ℝ) ^ m)⁻¹ := inv_pos.mpr hNp
    have hceil_ge : t * (2 : ℝ) ^ m ≤ (Nat.ceil (t * (2 : ℝ) ^ m) : ℝ) := Nat.le_ceil _
    have hdiv := div_le_div_of_nonneg_right hceil_ge hNp.le
    have hcalc : (t * (2 : ℝ) ^ m) / (2 : ℝ) ^ m = t := by field_simp [hNp.ne']
    linarith
  · intro m
    dsimp only
    have hNp := hNpos m
    have hinvpos : 0 < ((2 : ℝ) ^ m)⁻¹ := inv_pos.mpr hNp
    have hceil_lt : (Nat.ceil (t * (2 : ℝ) ^ m) : ℝ) < t * (2 : ℝ) ^ m + 1 := by
      simpa using Nat.ceil_lt_add_one (mul_nonneg ht0 hNp.le)
    have hdiv := div_lt_div_of_pos_right hceil_lt hNp
    have hcalc : (t * (2 : ℝ) ^ m + 1) / (2 : ℝ) ^ m = t + ((2 : ℝ) ^ m)⁻¹ := by
      field_simp [hNp.ne']
    linarith

private lemma ofReal_div_mul_eq_nat_mul_measure_inv {X : ℝ≥0∞} {c N : ℕ} (hN : 0 < N) :
    ENNReal.ofReal ((c : ℝ) / (N : ℝ)) * X = (c : ℝ≥0∞) * (X * (N : ℝ≥0∞)⁻¹) := by
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdiv : ENNReal.ofReal ((c : ℝ) / (N : ℝ)) = (c : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
    rw [show (c : ℝ≥0∞) = ENNReal.ofReal (c : ℝ) by simp]
    rw [show (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) by simp]
    rw [← ENNReal.ofReal_inv_of_pos hNposR]
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg c), div_eq_mul_inv]
  rw [hdiv, mul_assoc, mul_comm (N : ℝ≥0∞)⁻¹ X]

/-- For a symmetric simple point process, the probability that a measurable subset `C` of a
finite-measure set `K` is empty and `K` has `k` points equals `(1 - μ C / μ K)^k` times the
probability of `k` points. -/
lemma measure_subset_void_of_isSymmetricUnder {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    [NullSingletonClass μ] (hμ : μ ≠ 0) (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hsym : IsSymmetricUnder ξ μ P)
    {K : Set S} (hKm : MeasurableSet K) (hKpos : 0 < μ K) (hKfin : μ K < ∞)
    (a : S) {g : S → I} {N : Set S} (hg : Measurable g)
    (hgmp : MeasurePreserving g ((μ K)⁻¹ • μ.restrict K) volume)
    (hNm : MeasurableSet N) (hN0 : ((μ K)⁻¹ • μ.restrict K) N = 0)
    (hgInj : Set.InjOn g Nᶜ) {C : Set S} (hCm : MeasurableSet C) (hCK : C ⊆ K) (k : ℕ) :
    P {ω | ξ ω C = 0 ∧ ξ ω K = (k : ℝ≥0∞)} =
      ENNReal.ofReal ((1 - (μ C).toReal / (μ K).toReal) ^ k) *
        P {ω | ξ ω K = (k : ℝ≥0∞)} := by
  classical
  let t : ℝ := (μ C).toReal / (μ K).toReal
  have hKne0 : μ K ≠ 0 := hKpos.ne'
  have hKtop : μ K ≠ ∞ := hKfin.ne
  have hKposR : (0 : ℝ) < (μ K).toReal := ENNReal.toReal_pos hKne0 hKtop
  have hCfin : μ C < ∞ := lt_of_le_of_lt (measure_mono hCK) hKfin
  have hCtop : μ C ≠ ∞ := hCfin.ne
  have ht0 : 0 ≤ t := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have ht1 : t ≤ 1 := by
    have hle : μ C ≤ μ K := measure_mono hCK
    have hleR : (μ C).toReal ≤ (μ K).toReal := ENNReal.toReal_mono hKtop hle
    rw [div_le_one hKposR]
    exact hleR
  have htmul : t * (μ K).toReal = (μ C).toReal := by
    dsimp [t]
    field_simp [hKposR.ne']
  let Npow : ℕ → ℕ := fun j => 2 ^ j
  let am : ℕ → ℕ := fun j => Nat.floor (t * (2 : ℝ) ^ j)
  let bm : ℕ → ℕ := fun j => Nat.ceil (t * (2 : ℝ) ^ j)
  have hpow_pos : ∀ j, 0 < Npow j := fun j => by positivity
  have ham_le : ∀ j, am j ≤ Npow j := by
    intro j
    have hNpR : (0 : ℝ) < (Npow j : ℝ) := by exact_mod_cast hpow_pos j
    have hNcast : (Npow j : ℝ) = (2 : ℝ) ^ j := by simp [Npow]
    have htN : t * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ j := by nlinarith
    have hfloorR : (am j : ℝ) ≤ (Npow j : ℝ) := by
      have h1 : (am j : ℝ) ≤ t * (2 : ℝ) ^ j :=
        Nat.floor_le (mul_nonneg ht0 (by positivity))
      linarith
    exact_mod_cast hfloorR
  have hbm_le : ∀ j, bm j ≤ Npow j := by
    intro j
    have hNcast : (Npow j : ℝ) = (2 : ℝ) ^ j := by simp [Npow]
    have htN : t * (2 : ℝ) ^ j ≤ (Npow j : ℝ) := by
      rw [hNcast]
      nlinarith
    exact Nat.ceil_le.mpr htN
  have ham_le_t : ∀ j, (am j : ℝ) / (Npow j : ℝ) ≤ t := by
    intro j
    have hNpR : (0 : ℝ) < (Npow j : ℝ) := by exact_mod_cast hpow_pos j
    have hNcast : (Npow j : ℝ) = (2 : ℝ) ^ j := by simp [Npow]
    have hfloor : (am j : ℝ) ≤ t * (2 : ℝ) ^ j :=
      Nat.floor_le (mul_nonneg ht0 (by positivity))
    rw [div_le_iff₀ hNpR]
    rw [hNcast]
    linarith
  have ht_le_bm : ∀ j, t ≤ (bm j : ℝ) / (Npow j : ℝ) := by
    intro j
    have hNpR : (0 : ℝ) < (Npow j : ℝ) := by exact_mod_cast hpow_pos j
    have hNcast : (Npow j : ℝ) = (2 : ℝ) ^ j := by simp [Npow]
    have hceil : t * (2 : ℝ) ^ j ≤ (bm j : ℝ) := Nat.le_ceil _
    rw [le_div_iff₀ hNpR]
    rw [hNcast]
    linarith
  let p0 : ℝ≥0∞ := P {ω | ξ ω K = (k : ℝ≥0∞)}
  let q : ℝ≥0∞ := P {ω | ξ ω C = 0 ∧ ξ ω K = (k : ℝ≥0∞)}
  have hsL_le : ∀ j, ENNReal.ofReal ((am j : ℝ) / (Npow j : ℝ)) * μ K ≤ μ C := by
    intro j
    have hNpR : (0 : ℝ) < (Npow j : ℝ) := by exact_mod_cast hpow_pos j
    have hr0 : 0 ≤ (am j : ℝ) / (Npow j : ℝ) := div_nonneg (Nat.cast_nonneg _) hNpR.le
    have hleR : ((am j : ℝ) / (Npow j : ℝ)) * (μ K).toReal ≤ (μ C).toReal := by
      have h1 := mul_le_mul_of_nonneg_right (ham_le_t j) (ENNReal.toReal_nonneg (a := μ K))
      rwa [htmul] at h1
    calc ENNReal.ofReal ((am j : ℝ) / (Npow j : ℝ)) * μ K
        = ENNReal.ofReal (((am j : ℝ) / (Npow j : ℝ)) * (μ K).toReal) := by
          conv_lhs => rw [show μ K = ENNReal.ofReal (μ K).toReal from
            (ENNReal.ofReal_toReal hKtop).symm]
          rw [← ENNReal.ofReal_mul hr0]
      _ ≤ ENNReal.ofReal (μ C).toReal := ENNReal.ofReal_le_ofReal hleR
      _ = μ C := ENNReal.ofReal_toReal hCtop
  have hAminus : ∀ j, ∃ Am : Set S, MeasurableSet Am ∧ Am ⊆ C ∧
      μ Am = ENNReal.ofReal ((am j : ℝ) / (Npow j : ℝ)) * μ K := by
    intro j
    exact exists_measurable_subset_measure_eq hCm hCfin (hsL_le j)
  choose Am hAmusing using hAminus
  have hAm_meas : ∀ j, MeasurableSet (Am j) := fun j => (hAmusing j).1
  have hAm_sub : ∀ j, Am j ⊆ C := fun j => (hAmusing j).2.1
  have hAm_mass : ∀ j, μ (Am j) = ENNReal.ofReal ((am j : ℝ) / (Npow j : ℝ)) * μ K :=
    fun j => (hAmusing j).2.2
  have hsU_le : ∀ j, ENNReal.ofReal ((bm j : ℝ) / (Npow j : ℝ)) * μ K ≤ μ K := by
    intro j
    have hNpR : (0 : ℝ) < (Npow j : ℝ) := by exact_mod_cast hpow_pos j
    have hratio_le1 : (bm j : ℝ) / (Npow j : ℝ) ≤ 1 := by
      rw [div_le_one hNpR]
      exact_mod_cast hbm_le j
    have hr0 : 0 ≤ (bm j : ℝ) / (Npow j : ℝ) := div_nonneg (Nat.cast_nonneg _) hNpR.le
    calc ENNReal.ofReal ((bm j : ℝ) / (Npow j : ℝ)) * μ K
        = ENNReal.ofReal (((bm j : ℝ) / (Npow j : ℝ)) * (μ K).toReal) := by
          conv_lhs => rw [show μ K = ENNReal.ofReal (μ K).toReal from
            (ENNReal.ofReal_toReal hKtop).symm]
          rw [← ENNReal.ofReal_mul hr0]
      _ ≤ ENNReal.ofReal (1 * (μ K).toReal) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hratio_le1 (ENNReal.toReal_nonneg (a := μ K)))
      _ = μ K := by simp [ENNReal.ofReal_toReal hKtop]
  have hμC_le_sU : ∀ j, μ C ≤ ENNReal.ofReal ((bm j : ℝ) / (Npow j : ℝ)) * μ K := by
    intro j
    have hNpR : (0 : ℝ) < (Npow j : ℝ) := by exact_mod_cast hpow_pos j
    have hr0 : 0 ≤ (bm j : ℝ) / (Npow j : ℝ) := div_nonneg (Nat.cast_nonneg _) hNpR.le
    have hleR : (μ C).toReal ≤ ((bm j : ℝ) / (Npow j : ℝ)) * (μ K).toReal := by
      have h1 := mul_le_mul_of_nonneg_right (ht_le_bm j) (ENNReal.toReal_nonneg (a := μ K))
      rwa [htmul] at h1
    calc μ C = ENNReal.ofReal (μ C).toReal := (ENNReal.ofReal_toReal hCtop).symm
      _ ≤ ENNReal.ofReal (((bm j : ℝ) / (Npow j : ℝ)) * (μ K).toReal) :=
          ENNReal.ofReal_le_ofReal hleR
      _ = ENNReal.ofReal ((bm j : ℝ) / (Npow j : ℝ)) * μ K := by
          conv_rhs => rw [show μ K = ENNReal.ofReal (μ K).toReal from
            (ENNReal.ofReal_toReal hKtop).symm]
          rw [← ENNReal.ofReal_mul hr0]
  have hEcomp_m : MeasurableSet (K \ C) := hKm.diff hCm
  have hEcomp_fin : μ (K \ C) < ∞ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hKfin
  have hEcomp_mass : μ (K \ C) = μ K - μ C :=
    measure_sdiff hCK hCm.nullMeasurableSet hCtop
  have hrem_le : ∀ j, ENNReal.ofReal ((bm j : ℝ) / (Npow j : ℝ)) * μ K - μ C ≤ μ (K \ C) := by
    intro j
    rw [hEcomp_mass]
    exact tsub_le_tsub_right (hsU_le j) (μ C)
  have hAplus : ∀ j, ∃ Dm : Set S, MeasurableSet Dm ∧ Dm ⊆ K \ C ∧
      μ Dm = ENNReal.ofReal ((bm j : ℝ) / (Npow j : ℝ)) * μ K - μ C := by
    intro j
    exact exists_measurable_subset_measure_eq hEcomp_m hEcomp_fin (hrem_le j)
  choose Dm hDmusing using hAplus
  let Ap : ℕ → Set S := fun j => C ∪ Dm j
  have hAp_meas : ∀ j, MeasurableSet (Ap j) := fun j => hCm.union (hDmusing j).1
  have hAp_sub : ∀ j, Ap j ⊆ K := by
    intro j x hx
    rcases hx with hxC | hxD
    · exact hCK hxC
    · exact Set.sdiff_subset ((hDmusing j).2.1 hxD)
  have hAp_mass : ∀ j, μ (Ap j) = ENNReal.ofReal ((bm j : ℝ) / (Npow j : ℝ)) * μ K := by
    intro j
    have hdisj : Disjoint C (Dm j) := by
      rw [Set.disjoint_left]
      intro x hxC hxD
      exact ((hDmusing j).2.1 hxD).2 hxC
    have hDmeas : MeasurableSet (Dm j) := (hDmusing j).1
    have hDmass : μ (Dm j) = ENNReal.ofReal ((bm j : ℝ) / (Npow j : ℝ)) * μ K - μ C :=
      (hDmusing j).2.2
    calc μ (Ap j) = μ C + μ (Dm j) := measure_union hdisj hDmeas
      _ = μ C + (ENNReal.ofReal ((bm j : ℝ) / (Npow j : ℝ)) * μ K - μ C) := by rw [hDmass]
      _ = ENNReal.ofReal ((bm j : ℝ) / (Npow j : ℝ)) * μ K := by
          rw [add_comm, tsub_add_cancel_of_le (hμC_le_sU j)]
  choose A0m hA0m using fun j => exists_finset_card_le (ham_le j)
  choose A0p hA0p using fun j => exists_finset_card_le (hbm_le j)
  have hAm_dyadic : ∀ j, μ (Am j) =
      (A0m j).card * (μ K * (2 ^ j : ℝ≥0∞)⁻¹) := by
    intro j
    rw [hAm_mass j, ← hA0m j]
    simpa [Npow] using ofReal_div_mul_eq_nat_mul_measure_inv (X := μ K) (c := (A0m j).card)
      (N := 2 ^ j) (by positivity)
  have hAp_dyadic : ∀ j, μ (Ap j) =
      (A0p j).card * (μ K * (2 ^ j : ℝ≥0∞)⁻¹) := by
    intro j
    rw [hAp_mass j, ← hA0p j]
    simpa [Npow] using ofReal_div_mul_eq_nat_mul_measure_inv (X := μ K) (c := (A0p j).card)
      (N := 2 ^ j) (by positivity)
  have hE_Am : ∀ j, P {ω | ξ ω (Am j) = 0 ∧ ξ ω K = (k : ℝ≥0∞)} =
      ENNReal.ofReal ((1 - (am j : ℝ) / (Npow j : ℝ)) ^ k) * p0 := by
    intro j
    have h := measure_dyadic_subset_void_of_isSymmetricUnder hμ hξ hs hsym hKm hKpos hKfin a hg hgmp
      hNm hN0 hgInj (hAm_meas j) ((hAm_sub j).trans hCK) (A0m j) (hAm_dyadic j) k
    simpa [hA0m j, Npow, p0] using h
  have hE_Ap : ∀ j, P {ω | ξ ω (Ap j) = 0 ∧ ξ ω K = (k : ℝ≥0∞)} =
      ENNReal.ofReal ((1 - (bm j : ℝ) / (Npow j : ℝ)) ^ k) * p0 := by
    intro j
    have h := measure_dyadic_subset_void_of_isSymmetricUnder hμ hξ hs hsym hKm hKpos hKfin a hg hgmp
      hNm hN0 hgInj (hAp_meas j) (hAp_sub j) (A0p j) (hAp_dyadic j) k
    simpa [hA0p j, Npow, p0] using h
  have hbase_am : ∀ j, 0 ≤ 1 - (am j : ℝ) / (Npow j : ℝ) := by
    intro j
    have hNpR : (0 : ℝ) < (Npow j : ℝ) := by exact_mod_cast hpow_pos j
    have hle : (am j : ℝ) / (Npow j : ℝ) ≤ 1 := (ham_le_t j).trans ht1
    linarith
  have hbase_bm : ∀ j, 0 ≤ 1 - (bm j : ℝ) / (Npow j : ℝ) := by
    intro j
    have hNpR : (0 : ℝ) < (Npow j : ℝ) := by exact_mod_cast hpow_pos j
    have hle : (bm j : ℝ) / (Npow j : ℝ) ≤ 1 := by
      rw [div_le_one hNpR]
      exact_mod_cast hbm_le j
    linarith
  have hupper : ∀ j, q ≤ ENNReal.ofReal ((1 - (am j : ℝ) / (Npow j : ℝ)) ^ k) * p0 := by
    intro j
    have hsub_event : {ω | ξ ω C = 0 ∧ ξ ω K = (k : ℝ≥0∞)} ⊆
        {ω | ξ ω (Am j) = 0 ∧ ξ ω K = (k : ℝ≥0∞)} := by
      intro ω hω
      refine ⟨?_, hω.2⟩
      have hle : ξ ω (Am j) ≤ ξ ω C := measure_mono (hAm_sub j)
      have hzero : ξ ω C = 0 := hω.1
      rw [hzero] at hle
      exact le_antisymm hle zero_le
    have hprob : q ≤ P {ω | ξ ω (Am j) = 0 ∧ ξ ω K = (k : ℝ≥0∞)} :=
      measure_mono (μ := P) hsub_event
    rw [hE_Am j] at hprob
    exact hprob
  have hlower : ∀ j, ENNReal.ofReal ((1 - (bm j : ℝ) / (Npow j : ℝ)) ^ k) * p0 ≤ q := by
    intro j
    have hsub_event : {ω | ξ ω (Ap j) = 0 ∧ ξ ω K = (k : ℝ≥0∞)} ⊆
        {ω | ξ ω C = 0 ∧ ξ ω K = (k : ℝ≥0∞)} := by
      intro ω hω
      refine ⟨?_, hω.2⟩
      have hle : ξ ω C ≤ ξ ω (Ap j) := measure_mono (by
        intro x hx
        exact Or.inl hx)
      have hzero : ξ ω (Ap j) = 0 := hω.1
      rw [hzero] at hle
      exact le_antisymm hle zero_le
    have hprob : P {ω | ξ ω (Ap j) = 0 ∧ ξ ω K = (k : ℝ≥0∞)} ≤ q :=
      measure_mono (μ := P) hsub_event
    rw [hE_Ap j] at hprob
    exact hprob
  have hp0_fin : p0 ≠ ∞ := measure_ne_top P _
  have hq_fin : q ≠ ∞ := measure_ne_top P _
  have hupper_real : ∀ j, q.toReal ≤
      (1 - (am j : ℝ) / (Npow j : ℝ)) ^ k * p0.toReal := by
    intro j
    have hfinR : ENNReal.ofReal ((1 - (am j : ℝ) / (Npow j : ℝ)) ^ k) * p0 ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp0_fin
    have h := ENNReal.toReal_mono hfinR (hupper j)
    have hpow_nonneg : 0 ≤ (1 - (am j : ℝ) / (Npow j : ℝ)) ^ k := pow_nonneg (hbase_am j) k
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpow_nonneg] using h
  have hlower_real : ∀ j,
      (1 - (bm j : ℝ) / (Npow j : ℝ)) ^ k * p0.toReal ≤ q.toReal := by
    intro j
    have hfinL : ENNReal.ofReal ((1 - (bm j : ℝ) / (Npow j : ℝ)) ^ k) * p0 ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp0_fin
    have h := ENNReal.toReal_mono hq_fin (hlower j)
    have hpow_nonneg : 0 ≤ (1 - (bm j : ℝ) / (Npow j : ℝ)) ^ k := pow_nonneg (hbase_bm j) k
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpow_nonneg] using h
  have hfloor_tend : Tendsto (fun j : ℕ => (am j : ℝ) / (Npow j : ℝ)) atTop (𝓝 t) := by
    simpa [am, Npow] using tendsto_floor_div_pow_two t ht0
  have hceil_tend : Tendsto (fun j : ℕ => (bm j : ℝ) / (Npow j : ℝ)) atTop (𝓝 t) := by
    simpa [bm, Npow] using tendsto_ceil_div_pow_two t ht0
  have hcoeff_floor : Tendsto (fun j : ℕ => (1 - (am j : ℝ) / (Npow j : ℝ)) ^ k) atTop
      (𝓝 ((1 - t) ^ k)) :=
    (tendsto_const_nhds.sub hfloor_tend).pow k
  have hcoeff_ceil : Tendsto (fun j : ℕ => (1 - (bm j : ℝ) / (Npow j : ℝ)) ^ k) atTop
      (𝓝 ((1 - t) ^ k)) :=
    (tendsto_const_nhds.sub hceil_tend).pow k
  have hlim_real : q.toReal = (1 - t) ^ k * p0.toReal := by
    have hlow_lim := hcoeff_ceil.mul_const p0.toReal
    have hup_lim := hcoeff_floor.mul_const p0.toReal
    have hsqueeze : Tendsto (fun _ : ℕ => q.toReal) atTop (𝓝 ((1 - t) ^ k * p0.toReal)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hup_lim hlower_real hupper_real
    exact tendsto_nhds_unique tendsto_const_nhds hsqueeze
  have hr_nonneg : 0 ≤ (1 - t) ^ k := pow_nonneg (by linarith) k
  calc q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq_fin).symm
    _ = ENNReal.ofReal ((1 - t) ^ k * p0.toReal) := by rw [hlim_real]
    _ = ENNReal.ofReal ((1 - t) ^ k) * ENNReal.ofReal p0.toReal :=
        ENNReal.ofReal_mul hr_nonneg
    _ = ENNReal.ofReal ((1 - t) ^ k) * p0 := by rw [ENNReal.ofReal_toReal hp0_fin]

end Kallenberg.Internal.PointProcesses
