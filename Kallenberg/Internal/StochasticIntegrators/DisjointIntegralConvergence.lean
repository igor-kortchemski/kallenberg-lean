/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.DisjointGridApproximation
public import Kallenberg.Internal.StochasticIntegrators.PredictableCellAllocation
public import Kallenberg.Internal.StochasticIntegrators.PredictableEqualLaws
public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure
public import Kallenberg.Internal.LimitTheorems.WeakConvergence
public import Kallenberg.Internal.LimitTheorems.UniformIntegrability

/-! # Stochastic integrators and predictable transformations helpers: the law of the integrals over disjoint predictable sets

`tendsto_integral_setIntegral_of_tendstoInMeasure_setDuration`: if the durations of finitely many
disjoint predictable sets tend to constants, the integrals of an exchangeable process over these
sets tend jointly in law to its increments over consecutive intervals with these lengths. It is used
in the proofs of the statements of `Kallenberg.StochasticIntegrators.PredictableInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

open Kallenberg.Internal.Semimartingales Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- A set integral over a subset of the empty time rectangle vanishes at time zero. -/
private lemma terminal_setIntegral_eq_zero {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {A : Set (ℝ≥0 × Ω)} {J : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hA : A ⊆ Set.Ioc 0 0 ×ˢ Set.univ) (hJ : IsSetIntegral 𝓕 P X A J) :
    ∀ᵐ ω ∂P, J 0 ω = 0 := by
  have hAempty : A = ∅ := by
    simpa only [Set.Ioc_self, Set.empty_prod, Set.subset_empty_iff] using hA
  subst A
  have h := IsSetIntegral.indistinguishable h𝓕 hXsemi hJ (isSetIntegral_empty h𝓕 hXsemi)
  filter_upwards [h] with ω hω
  exact hω 0

/-- The number of grid cells reserved for a duration, with margin `η`. -/
private noncomputable def timeQuota (T η : ℝ≥0) (N : ℕ) (b : ℝ≥0) : ℕ :=
  ⌊(b - η) * (N : ℝ≥0) / T⌋₊

private lemma timeQuota_le_scaled {T η : ℝ≥0} {N : ℕ} {b : ℝ≥0} :
    (timeQuota T η N b : ℝ≥0) ≤ (b - η) * (N : ℝ≥0) / T := by
  exact Nat.floor_le (by positivity)

private lemma timeQuotaTotal_le {p : ℕ} {T η : ℝ≥0} {N : ℕ} {b : Fin p → ℝ≥0}
    (hT : 0 < T) (hb : ∑ l, b l ≤ T) :
    quotaTotal (timeQuota T η N ∘ b) ≤ N := by
  have hsum : ((quotaTotal (timeQuota T η N ∘ b) : ℕ) : ℝ≥0) ≤ (N : ℝ≥0) := by
    rw [quotaTotal, Nat.cast_sum]
    calc
      (∑ l, ((timeQuota T η N ∘ b) l : ℝ≥0)) ≤
          ∑ l, (b l - η) * (N : ℝ≥0) / T := by
        exact Finset.sum_le_sum fun l _ ↦ timeQuota_le_scaled
      _ = (∑ l, (b l - η)) * (N : ℝ≥0) / T := by
        rw [Finset.sum_mul, Finset.sum_div]
      _ ≤ (∑ l, b l) * (N : ℝ≥0) / T := by
        gcongr
        exact (tsub_le_self : b l - η ≤ b l)
      _ ≤ T * (N : ℝ≥0) / T := by gcongr
      _ = (N : ℝ≥0) := by field_simp
  exact_mod_cast hsum

private lemma timeQuota_duration_le {T η : ℝ≥0} {N : ℕ} {b : ℝ≥0}
    (hT : 0 < T) (hN : 0 < N) :
    (timeQuota T η N b : ℝ) * (T : ℝ) / N ≤ ((b - η : ℝ≥0) : ℝ) := by
  let x : ℝ≥0 := (b - η) * (N : ℝ≥0) / T
  have hfloor : (timeQuota T η N b : ℝ≥0) ≤ x := timeQuota_le_scaled
  have hfloorR : (timeQuota T η N b : ℝ) ≤ (x : ℝ) := by exact_mod_cast hfloor
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hx : (x : ℝ) * (T : ℝ) / N = ((b - η : ℝ≥0) : ℝ) := by
    dsimp only [x]
    push_cast
    field_simp
  calc
    (timeQuota T η N b : ℝ) * (T : ℝ) / N ≤ (x : ℝ) * (T : ℝ) / N := by gcongr
    _ = ((b - η : ℝ≥0) : ℝ) := hx

private lemma sub_mesh_lt_timeQuota_duration {T η : ℝ≥0} {N : ℕ} {b : ℝ≥0}
    (hT : 0 < T) (hN : 0 < N) :
    ((b - η : ℝ≥0) : ℝ) - (T : ℝ) / N < (timeQuota T η N b : ℝ) * (T : ℝ) / N := by
  let x : ℝ≥0 := (b - η) * (N : ℝ≥0) / T
  have hfloor : (x : ℝ) < (timeQuota T η N b : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one x
    exact_mod_cast h
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hx : (x : ℝ) * (T : ℝ) / N = ((b - η : ℝ≥0) : ℝ) := by
    dsimp only [x]
    push_cast
    field_simp
  calc
    ((b - η : ℝ≥0) : ℝ) - (T : ℝ) / N = (x : ℝ) * (T : ℝ) / N - (T : ℝ) / N := by rw [hx]
    _ < ((timeQuota T η N b : ℝ) + 1) * (T : ℝ) / N - (T : ℝ) / N := by gcongr
    _ = (timeQuota T η N b : ℝ) * (T : ℝ) / N := by ring

/-- The sum of the durations before a label. -/
noncomputable def prefixSum {p : ℕ} (b : Fin p → ℝ≥0) (l : Fin p) : ℝ≥0 :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ i < l), b i

private lemma gridTime_quotaStart_le_prefixSum {p : ℕ} {T η : ℝ≥0} {N : ℕ}
    {b : Fin p → ℝ≥0} (hT : 0 < T) (hN : 0 < N) (l : Fin p) :
    (gridTime T N (quotaStart (timeQuota T η N ∘ b) l) : ℝ) ≤ (prefixSum b l : ℝ) := by
  let q := timeQuota T η N ∘ b
  let s := Finset.univ.filter (fun i : Fin p ↦ i < l)
  have hsum : (quotaStart q l : ℝ) * (T : ℝ) / N = ∑ i ∈ s, (q i : ℝ) * (T : ℝ) / N := by
    simp only [quotaStart, Nat.cast_sum, s, q]
    rw [Finset.sum_mul, Finset.sum_div]
  rw [gridTime]
  push_cast
  rw [hsum]
  calc
    (∑ i ∈ s, (q i : ℝ) * (T : ℝ) / N) ≤ ∑ i ∈ s, ((b i - η : ℝ≥0) : ℝ) := by
      exact Finset.sum_le_sum fun i _ ↦ timeQuota_duration_le hT hN
    _ ≤ ∑ i ∈ s, (b i : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [NNReal.coe_sub_def]
      exact max_le (by linarith [NNReal.coe_nonneg η]) (by positivity)
    _ = (prefixSum b l : ℝ) := by simp [prefixSum, s]

private lemma prefixSum_sub_le_gridTime_quotaStart {p : ℕ} {T η : ℝ≥0} {N : ℕ}
    {b : Fin p → ℝ≥0} (hT : 0 < T) (hN : 0 < N) (l : Fin p) :
    (prefixSum b l : ℝ) - (p : ℝ) * ((η : ℝ) + (T : ℝ) / N) ≤
      (gridTime T N (quotaStart (timeQuota T η N ∘ b) l) : ℝ) := by
  let q := timeQuota T η N ∘ b
  let s := Finset.univ.filter (fun i : Fin p ↦ i < l)
  have hcard : (s.card : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.subset_univ s)).trans_eq (by simp)
  have hη : 0 ≤ (η : ℝ) + (T : ℝ) / N := by positivity
  have hsum : (quotaStart q l : ℝ) * (T : ℝ) / N = ∑ i ∈ s, (q i : ℝ) * (T : ℝ) / N := by
    simp only [quotaStart, Nat.cast_sum, s, q]
    rw [Finset.sum_mul, Finset.sum_div]
  rw [gridTime]
  push_cast
  rw [hsum]
  calc
    (prefixSum b l : ℝ) - (p : ℝ) * ((η : ℝ) + (T : ℝ) / N) ≤
        (prefixSum b l : ℝ) - (s.card : ℝ) * ((η : ℝ) + (T : ℝ) / N) := by
      gcongr
    _ = ∑ i ∈ s, ((b i : ℝ) - (η : ℝ) - (T : ℝ) / N) := by
      simp only [prefixSum, s, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ ∑ i ∈ s, (((b i - η : ℝ≥0) : ℝ) - (T : ℝ) / N) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [NNReal.coe_sub_def]
      have hmax : max ((b i : ℝ) - (η : ℝ)) 0 ≥ (b i : ℝ) - (η : ℝ) := le_max_left _ _
      linarith
    _ ≤ ∑ i ∈ s, (q i : ℝ) * (T : ℝ) / N := by
      exact Finset.sum_le_sum fun i _ ↦ (sub_mesh_lt_timeQuota_duration hT hN).le

private lemma gridTime_quotaEnd_le_prefixSum_add {p : ℕ} {T η : ℝ≥0} {N : ℕ}
    {b : Fin p → ℝ≥0} (hT : 0 < T) (hN : 0 < N) (l : Fin p) :
    (gridTime T N (quotaStart (timeQuota T η N ∘ b) l + timeQuota T η N (b l)) : ℝ) ≤
      (prefixSum b l + b l : ℝ≥0) := by
  let q := timeQuota T η N ∘ b
  have hstart := gridTime_quotaStart_le_prefixSum (b := b) (η := η) hT hN l
  have hq := timeQuota_duration_le (T := T) (η := η) (N := N) (b := b l) hT hN
  have hend : (gridTime T N (quotaStart q l + q l) : ℝ) =
      (gridTime T N (quotaStart q l) : ℝ) + (q l : ℝ) * (T : ℝ) / N := by
    simp only [gridTime, Nat.cast_add]
    push_cast
    ring
  change (gridTime T N (quotaStart q l + q l) : ℝ) ≤ (prefixSum b l + b l : ℝ≥0)
  rw [hend, NNReal.coe_add]
  calc
    (gridTime T N (quotaStart q l) : ℝ) + (q l : ℝ) * (T : ℝ) / N ≤
        (prefixSum b l : ℝ) + ((b l - η : ℝ≥0) : ℝ) := add_le_add hstart hq
    _ ≤ (prefixSum b l : ℝ) + (b l : ℝ) := by
      apply add_le_add le_rfl
      rw [NNReal.coe_sub_def]
      exact max_le (by linarith [NNReal.coe_nonneg η]) (by positivity)

private lemma prefixSum_add_sub_le_gridTime_quotaEnd {p : ℕ} {T η : ℝ≥0} {N : ℕ}
    {b : Fin p → ℝ≥0} (hT : 0 < T) (hN : 0 < N) (l : Fin p) :
    (prefixSum b l + b l : ℝ≥0) - ((p : ℝ) + 1) * ((η : ℝ) + (T : ℝ) / N) ≤
      (gridTime T N (quotaStart (timeQuota T η N ∘ b) l + timeQuota T η N (b l)) : ℝ) := by
  let q := timeQuota T η N ∘ b
  have hstart := prefixSum_sub_le_gridTime_quotaStart (b := b) (η := η) hT hN l
  have hq := sub_mesh_lt_timeQuota_duration (T := T) (η := η) (N := N) (b := b l) hT hN
  have hend : (gridTime T N (quotaStart q l + q l) : ℝ) =
      (gridTime T N (quotaStart q l) : ℝ) + (q l : ℝ) * (T : ℝ) / N := by
    simp only [gridTime, Nat.cast_add]
    push_cast
    ring
  change (prefixSum b l + b l : ℝ≥0) - ((p : ℝ) + 1) * ((η : ℝ) + (T : ℝ) / N) ≤
    (gridTime T N (quotaStart q l + q l) : ℝ)
  rw [hend, NNReal.coe_add]
  have hsub : (b l : ℝ) - (η : ℝ) ≤ ((b l - η : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub_def]
    exact le_max_left _ _
  calc
    (prefixSum b l : ℝ) + (b l : ℝ) - ((p : ℝ) + 1) * ((η : ℝ) + (T : ℝ) / N) =
        ((prefixSum b l : ℝ) - (p : ℝ) * ((η : ℝ) + (T : ℝ) / N)) +
          (((b l : ℝ) - (η : ℝ)) - (T : ℝ) / N) := by ring
    _ ≤ (gridTime T N (quotaStart q l) : ℝ) + (q l : ℝ) * (T : ℝ) / N := by
      apply add_le_add hstart
      dsimp only [q]
      simp only [Function.comp_apply]
      linarith

private lemma sub_sub_lt_toReal_setDuration_of_bounds {T b δ ε : ℝ≥0}
    {A G : Set (ℝ≥0 × Ω)} {ω : Ω}
    (hdur : edist (setDuration T A ω) (b : ℝ≥0∞) < (δ : ℝ≥0∞))
    (hsymm : setDuration T (symmDiff A G) ω ≤ (ε : ℝ≥0∞)) :
    (b : ℝ) - (δ : ℝ) - (ε : ℝ) < (setDuration T G ω).toReal := by
  have hfinA : setDuration T A ω ≠ ∞ := (setDuration_le T A ω).trans_lt ENNReal.coe_lt_top |>.ne
  have hfinS : setDuration T (symmDiff A G) ω ≠ ∞ :=
    (setDuration_le T (symmDiff A G) ω).trans_lt ENNReal.coe_lt_top |>.ne
  have hgrid : setDuration T A ω ≤ setDuration T G ω + setDuration T (symmDiff A G) ω := by
    simpa only [symmDiff_comm] using setDuration_le_add_symmDiff T G A ω
  have hfinG : setDuration T G ω ≠ ∞ := (setDuration_le T G ω).trans_lt ENNReal.coe_lt_top |>.ne
  have hgridR := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfinG, hfinS⟩) hgrid
  have hgridR' : (setDuration T A ω).toReal ≤
      (setDuration T G ω).toReal + (setDuration T (symmDiff A G) ω).toReal := by
    calc
      (setDuration T A ω).toReal ≤
          (setDuration T G ω + setDuration T (symmDiff A G) ω).toReal := hgridR
      _ = _ := ENNReal.toReal_add hfinG hfinS
  have hb := ENNReal.le_add_edist (b : ℝ≥0∞) (setDuration T A ω)
  have hfinE0 : edist (setDuration T A ω) (b : ℝ≥0∞) ≠ ∞ := (hdur.trans_le le_top).ne
  have hfinE : edist (b : ℝ≥0∞) (setDuration T A ω) ≠ ∞ := by
    rw [edist_comm]
    exact hfinE0
  have hbR := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfinA, hfinE⟩) hb
  have hbR' : (b : ℝ) ≤ (setDuration T A ω).toReal +
      (edist (b : ℝ≥0∞) (setDuration T A ω)).toReal := by
    calc
      (b : ℝ) ≤ (setDuration T A ω + edist (b : ℝ≥0∞) (setDuration T A ω)).toReal := hbR
      _ = _ := ENNReal.toReal_add hfinA hfinE
  have hdurR : (edist (b : ℝ≥0∞) (setDuration T A ω)).toReal < (δ : ℝ) := by
    rw [edist_comm]
    exact (ENNReal.toReal_lt_toReal hfinE0 ENNReal.coe_ne_top).2 hdur
  have hsymmR : (setDuration T (symmDiff A G) ω).toReal ≤ (ε : ℝ) := by
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hsymm
  linarith [hbR']

private lemma enoughCells_of_gridTime_gt {N p : ℕ} {T η : ℝ≥0} (hT : 0 < T) (hN : 0 < N)
    {b : Fin p → ℝ≥0} {a : Fin p → Fin N → Set Ω} {ω : Ω}
    (h : ∀ l, ((b l - η : ℝ≥0) : ℝ) ≤
      (gridTime T N {j | cellLabel a ω j = some l}.ncard : ℝ)) :
    EnoughCells (cellLabel a ω) (timeQuota T η N ∘ b) := by
  intro l
  by_contra hn
  have hlt : {j | cellLabel a ω j = some l}.ncard < timeQuota T η N (b l) :=
    Nat.lt_of_not_ge (by simpa only [Function.comp_apply] using hn)
  have hsucc : {j | cellLabel a ω j = some l}.ncard + 1 ≤ timeQuota T η N (b l) := hlt
  have hmono := monotone_gridTime T N hsucc
  rw [gridTime_succ] at hmono
  have hmonoR : (gridTime T N {j | cellLabel a ω j = some l}.ncard : ℝ) + (T : ℝ) / N ≤
      (timeQuota T η N (b l) : ℝ) * (T : ℝ) / N := by
    change ((gridTime T N {j | cellLabel a ω j = some l}.ncard + T / (N : ℝ≥0) : ℝ≥0) : ℝ) ≤
      (gridTime T N (timeQuota T η N (b l)) : ℝ)
    exact_mod_cast hmono
  have hq := timeQuota_duration_le (T := T) (η := η) (N := N) (b := b l) hT hN
  have hmesh : 0 < (T : ℝ) / N := by positivity
  have hl := h l
  linarith

private lemma toReal_setDuration_lt_add_add_of_bounds {T b δ ε : ℝ≥0}
    {A G : Set (ℝ≥0 × Ω)} {ω : Ω}
    (hdur : edist (setDuration T A ω) (b : ℝ≥0∞) < (δ : ℝ≥0∞))
    (hsymm : setDuration T (symmDiff A G) ω ≤ (ε : ℝ≥0∞)) :
    (setDuration T G ω).toReal < (b : ℝ) + (δ : ℝ) + (ε : ℝ) := by
  have hfinA : setDuration T A ω ≠ ∞ := (setDuration_le T A ω).trans_lt ENNReal.coe_lt_top |>.ne
  have hfinS : setDuration T (symmDiff A G) ω ≠ ∞ :=
    (setDuration_le T (symmDiff A G) ω).trans_lt ENNReal.coe_lt_top |>.ne
  have hgrid := setDuration_le_add_symmDiff T A G ω
  have hgridR := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfinA, hfinS⟩) hgrid
  have hgridR' : (setDuration T G ω).toReal ≤
      (setDuration T A ω).toReal + (setDuration T (symmDiff A G) ω).toReal := by
    calc
      (setDuration T G ω).toReal ≤
          (setDuration T A ω + setDuration T (symmDiff A G) ω).toReal := hgridR
      _ = _ := ENNReal.toReal_add hfinA hfinS
  have hb := ENNReal.le_add_edist (setDuration T A ω) (b : ℝ≥0∞)
  have hfinE : edist (setDuration T A ω) (b : ℝ≥0∞) ≠ ∞ := (hdur.trans_le le_top).ne
  have hbR := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, hfinE⟩) hb
  have hbR' : (setDuration T A ω).toReal ≤ (b : ℝ) +
      (edist (setDuration T A ω) (b : ℝ≥0∞)).toReal := by
    calc
      (setDuration T A ω).toReal ≤
          ((b : ℝ≥0∞) + edist (setDuration T A ω) (b : ℝ≥0∞)).toReal := hbR
      _ = _ := by rw [ENNReal.toReal_add ENNReal.coe_ne_top hfinE, ENNReal.coe_toReal]
  have hdurR : (edist (setDuration T A ω) (b : ℝ≥0∞)).toReal < (δ : ℝ) :=
    (ENNReal.toReal_lt_toReal hfinE ENNReal.coe_ne_top).2 hdur
  have hsymmR : (setDuration T (symmDiff A G) ω).toReal ≤ (ε : ℝ) :=
    ENNReal.toReal_mono ENNReal.coe_ne_top hsymm
  linarith

private lemma gridTime_overflow_lt {N p : ℕ} {T η δ ε : ℝ≥0} (hT : 0 < T) (hN : 0 < N)
    {b : Fin p → ℝ≥0} {a : Fin p → Fin N → Set Ω}
    (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j)) {ω : Ω}
    (hΓ : EnoughCells (cellLabel a ω) (timeQuota T η N ∘ b)) {l : Fin p}
    (hupper : (gridTime T N {j | cellLabel a ω j = some l}.ncard : ℝ) <
      (b l : ℝ) + (δ : ℝ) + (ε : ℝ)) :
    (gridTime T N {j | ω ∈ overflowSet a (timeQuota T η N ∘ b) l j}.ncard : ℝ) <
      (η : ℝ) + (δ : ℝ) + (ε : ℝ) + (T : ℝ) / N := by
  have hcard := ncard_overflowSet_add_quota hAdisj hΓ l
  have htime : (gridTime T N {j | ω ∈ overflowSet a (timeQuota T η N ∘ b) l j}.ncard : ℝ) +
      (timeQuota T η N (b l) : ℝ) * (T : ℝ) / N =
      (gridTime T N {j | cellLabel a ω j = some l}.ncard : ℝ) := by
    simp only [gridTime, Function.comp_apply] at *
    calc
      _ = (({j | ω ∈ overflowSet a (timeQuota T η N ∘ b) l j}.ncard +
          timeQuota T η N (b l) : ℕ) : ℝ) * (T : ℝ) / N := by push_cast; ring
      _ = _ := by rw [hcard]; push_cast; rfl
  have hq := sub_mesh_lt_timeQuota_duration (T := T) (η := η) (N := N) (b := b l) hT hN
  have hsub : (b l : ℝ) - (η : ℝ) ≤ ((b l - η : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub_def]
    exact le_max_left _ _
  linarith

private lemma disjoint_cell_of_disjoint_gridSet {N : ℕ} {T : ℝ≥0} (hT : 0 < T) (hN : 0 < N)
    {a b : Fin N → Set Ω} (h : Disjoint (gridSet T N a) (gridSet T N b)) (j : Fin N) :
    Disjoint (a j) (b j) := by
  rw [Set.disjoint_left]
  intro ω ha hb
  have hpos : 0 < T / (N : ℝ≥0) := by positivity
  have hhalf : (T / (N : ℝ≥0)) / 2 < T / (N : ℝ≥0) := by
    calc
      (T / (N : ℝ≥0)) / 2 = (T / (N : ℝ≥0)) * (1 / 2) := by ring
      _ < (2 * (T / (N : ℝ≥0))) * (1 / 2) := by
        apply mul_lt_mul_of_pos_right _ (by positivity : (0 : ℝ≥0) < 1 / 2)
        calc
          T / (N : ℝ≥0) = 1 * (T / (N : ℝ≥0)) := by rw [one_mul]
          _ < 2 * (T / (N : ℝ≥0)) :=
            mul_lt_mul_of_pos_right (by norm_num : (1 : ℝ≥0) < 2) hpos
      _ = T / (N : ℝ≥0) := by ring
  let s := gridTime T N (j : ℕ) + (T / (N : ℝ≥0)) / 2
  have hs : s ∈ Set.Ioc (gridTime T N (j : ℕ)) (gridTime T N ((j : ℕ) + 1)) := by
    constructor
    · dsimp only [s]
      exact lt_add_of_pos_right _ (by positivity)
    · dsimp only [s]
      rw [gridTime_succ]
      exact (add_lt_add_right hhalf _).le
  have hma : (s, ω) ∈ gridSet T N a := Set.mem_iUnion.2 ⟨j, hs, ha⟩
  have hmb : (s, ω) ∈ gridSet T N b := Set.mem_iUnion.2 ⟨j, hs, hb⟩
  exact Set.disjoint_left.1 h hma hmb

private lemma cellwise_disjoint_of_disjoint_gridSet {N p : ℕ} {T : ℝ≥0} (hT : 0 < T) (hN : 0 < N)
    {a : Fin p → Fin N → Set Ω}
    (h : Pairwise fun l k ↦ Disjoint (gridSet T N (a l)) (gridSet T N (a k))) :
    Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j) := by
  intro l k hlk j
  exact disjoint_cell_of_disjoint_gridSet hT hN (h hlk) j

private lemma exists_disjoint_gridSet_approx_mesh {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0} (hT : 0 < T)
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {p : ℕ} {A : Fin p → Set (ℝ≥0 × Ω)} (hA : ∀ l, MeasurableSet[𝓕.predictable] (A l))
    (hAdisj : Pairwise fun l k ↦ Disjoint (A l) (A k))
    (J : Fin p → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hJ : ∀ l, IsSetIntegral 𝓕 P X (A l) (J l))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ (T : ℝ) / N < η ∧ ∃ a : Fin p → Fin N → Set Ω,
      (∀ l (j : Fin N), MeasurableSet[𝓕 (gridTime T N j)] (a l j)) ∧
      (Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j)) ∧
      (∀ l, P {ω | ENNReal.ofReal ε <
          setDuration T (symmDiff (A l) (gridSet T N (a l))) ω} ≤ ENNReal.ofReal ε) ∧
      (∀ l, P {ω | ε < ‖J l T ω - gridIntegral X T N (a l) T ω‖} ≤ ENNReal.ofReal ε) := by
  obtain ⟨n₀, hn₀⟩ := exists_disjoint_gridSet_approx h𝓕 hX hXc hXsemi hA hAdisj J hJ hε
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((T : ℝ) / η) (by norm_num : (1 : ℝ) < 2)
  let k := n₀ + K
  let N := 2 ^ k
  have hN : 0 < N := by positivity
  have hKN : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k := by
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.le_add_left K n₀
  have hmesh : (T : ℝ) / N < η := by
    have hTη : 0 ≤ (T : ℝ) / η := by positivity
    have hlt : (T : ℝ) < (2 : ℝ) ^ K * η := (div_lt_iff₀ hη).1 hK
    have hlt' : (T : ℝ) < (2 : ℝ) ^ k * η := hlt.trans_le (by gcongr)
    simp only [N, Nat.cast_pow, Nat.cast_ofNat]
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).2 (by simpa [mul_comm] using hlt')
  refine ⟨N, hN, hmesh, ?_⟩
  obtain ⟨a, ha, hdisj, hdur, hint⟩ := hn₀ k (Nat.le_add_right n₀ K)
  exact ⟨a, ha, cellwise_disjoint_of_disjoint_gridSet hT hN hdisj, hdur, hint⟩

private lemma exists_disjoint_gridSet_approx_total {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {p : ℕ} {A : Fin p → Set (ℝ≥0 × Ω)} (hA : ∀ l, MeasurableSet[𝓕.predictable] (A l))
    (hAdisj : Pairwise fun l k ↦ Disjoint (A l) (A k))
    (hAIoc : ∀ l, A l ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (J : Fin p → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hJ : ∀ l, IsSetIntegral 𝓕 P X (A l) (J l))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ (T : ℝ) / N < η ∧ ∃ a : Fin p → Fin N → Set Ω,
      (∀ l (j : Fin N), MeasurableSet[𝓕 (gridTime T N j)] (a l j)) ∧
      (Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j)) ∧
      (∀ l, P {ω | ENNReal.ofReal ε <
          setDuration T (symmDiff (A l) (gridSet T N (a l))) ω} ≤ ENNReal.ofReal ε) ∧
      (∀ l, P {ω | ε < ‖J l T ω - gridIntegral X T N (a l) T ω‖} ≤ ENNReal.ofReal ε) := by
  by_cases hT : 0 < T
  · exact exists_disjoint_gridSet_approx_mesh h𝓕 hT hX hXc hXsemi hA hAdisj J hJ hε hη
  · have hT0 : T = 0 := le_antisymm (le_of_not_gt hT) zero_le
    subst T
    have hAempty (l : Fin p) : A l = ∅ := by
      simpa only [Set.Ioc_self, Set.empty_prod, Set.subset_empty_iff] using hAIoc l
    refine ⟨1, by norm_num, by simpa using hη, fun _ _ ↦ ∅, ?_, ?_, ?_, ?_⟩
    · intro l j
      exact @MeasurableSet.empty Ω (𝓕 (gridTime 0 1 (j : ℕ)))
    · intro l k hlk j
      simp
    · intro l
      simp [hAempty l, gridSet, setDuration]
    · intro l
      have hzero := terminal_setIntegral_eq_zero h𝓕 hXsemi (hAIoc l) (hJ l)
      have hnull : P {ω | ε < ‖J l 0 ω - gridIntegral X 0 1 (fun _ : Fin 1 ↦ (∅ : Set Ω)) 0 ω‖} = 0 := by
        apply measure_eq_zero_iff_ae_notMem.2
        filter_upwards [hzero] with ω hω
        simpa [gridIntegral, hω] using hε.le
      rw [hnull]
      exact bot_le

private lemma integral_min_dist_le_add_measureReal {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    [IsProbabilityMeasure P] {U V : Ω → S} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, min (dist (U ω) (V ω)) 1 ∂P) ≤ ε + (P {ω | ε ≤ dist (U ω) (V ω)}).toReal := by
  have hbad : NullMeasurableSet {ω | ε ≤ dist (U ω) (V ω)} P :=
    nullMeasurableSet_le aemeasurable_const (hU.dist hV)
  have hmin : Integrable (fun ω ↦ min (dist (U ω) (V ω)) 1) P := by
    apply (integrable_const (1 : ℝ)).mono'
      ((hU.dist hV).min aemeasurable_const).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
      exact min_le_right _ _
  have hpoint (ω : Ω) : min (dist (U ω) (V ω)) 1 ≤
      ε + {ω | ε ≤ dist (U ω) (V ω)}.indicator (1 : Ω → ℝ) ω := by
    by_cases hω : ε ≤ dist (U ω) (V ω)
    · simp only [Set.indicator_of_mem (s := {ω | ε ≤ dist (U ω) (V ω)}) hω (1 : Ω → ℝ), Pi.one_apply]
      exact (min_le_right _ _).trans (by linarith)
    · simp only [Set.indicator_of_notMem (s := {ω | ε ≤ dist (U ω) (V ω)}) hω (1 : Ω → ℝ), add_zero]
      exact (min_le_left _ _).trans (le_of_not_ge hω)
  calc
    (∫ ω, min (dist (U ω) (V ω)) 1 ∂P) ≤
        ∫ ω, (ε + {ω | ε ≤ dist (U ω) (V ω)}.indicator (1 : Ω → ℝ) ω) ∂P := by
      apply integral_mono (hmin)
        ((integrable_const ε).add ((integrable_const (1 : ℝ)).indicator₀ hbad))
      exact hpoint
    _ = ε + (P {ω | ε ≤ dist (U ω) (V ω)}).toReal := by
      have hadd := integral_add (μ := P) (f := fun _ ↦ ε)
        (g := {ω | ε ≤ dist (U ω) (V ω)}.indicator (1 : Ω → ℝ))
        (integrable_const ε) ((integrable_const (1 : ℝ)).indicator₀ hbad)
      rw [hadd, integral_const, integral_indicator₀ hbad]
      simp [measureReal_def]

private lemma dist_integral_sub_le {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    [IsProbabilityMeasure P] {U V : Ω → S} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (f : BoundedContinuousFunction S ℝ) {L : ℝ≥0} (hL : LipschitzWith L f)
    {ε : ℝ} (hε : 0 < ε) :
    dist (∫ ω, f (U ω) ∂P) (∫ ω, f (V ω) ∂P) ≤
      max (L : ℝ) (2 * ‖f‖) * (ε + (P {ω | ε ≤ dist (U ω) (V ω)}).toReal) := by
  let C := max (L : ℝ) (2 * ‖f‖)
  have hC : 0 ≤ C := le_trans L.coe_nonneg (le_max_left _ _)
  have hmin : Integrable (fun ω ↦ min (dist (U ω) (V ω)) 1) P := by
    apply (integrable_const (1 : ℝ)).mono'
      ((hU.dist hV).min aemeasurable_const).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
      exact min_le_right _ _
  have hfU : Integrable (fun ω ↦ f (U ω)) P := (f.integrable (P.map U)).comp_aemeasurable hU
  have hfV : Integrable (fun ω ↦ f (V ω)) P := (f.integrable (P.map V)).comp_aemeasurable hV
  rw [Real.dist_eq, ← integral_sub hfU hfV]
  calc
    |∫ ω, f (U ω) - f (V ω) ∂P| ≤ ∫ ω, |f (U ω) - f (V ω)| ∂P :=
      abs_integral_le_integral_abs
    _ ≤ ∫ ω, C * min (dist (U ω) (V ω)) 1 ∂P := by
      apply integral_mono (hfU.sub hfV).abs
        (hmin |>.const_mul C)
      intro ω
      simpa only [Real.dist_eq, Pi.sub_apply, C] using
        Kallenberg.Internal.LimitTheorems.dist_bounded_lipschitz_le_min f L hL (U ω) (V ω)
    _ = C * ∫ ω, min (dist (U ω) (V ω)) 1 ∂P := integral_const_mul _ _
    _ ≤ C * (ε + (P {ω | ε ≤ dist (U ω) (V ω)}).toReal) :=
      mul_le_mul_of_nonneg_left (integral_min_dist_le_add_measureReal hU hV hε) hC

private lemma dist_gridTime_quotaStart_prefix_le {p : ℕ} {T η : ℝ≥0} {N : ℕ}
    {b : Fin p → ℝ≥0} (hN : 0 < N) (hmesh : (T : ℝ) / N < (η : ℝ))
    (hb : ∑ l, b l ≤ T) (l : Fin p) :
    dist (gridTime T N (quotaStart (timeQuota T η N ∘ b) l)) (prefixSum b l) ≤
      2 * (p : ℝ) * (η : ℝ) := by
  by_cases hT : 0 < T
  · have hupper := gridTime_quotaStart_le_prefixSum (b := b) (η := η) hT hN l
    have hlower := prefixSum_sub_le_gridTime_quotaStart (b := b) (η := η) hT hN l
    rw [NNReal.dist_eq, abs_of_nonpos (by exact sub_nonpos.mpr hupper)]
    have hmesh' : (η : ℝ) + (T : ℝ) / N ≤ 2 * (η : ℝ) := by linarith
    have hη : 0 ≤ (η : ℝ) := by positivity
    nlinarith
  · have hT0 : T = 0 := le_antisymm (le_of_not_gt hT) zero_le
    have hb0 : ∀ l, b l = 0 := by
      intro k
      exact Finset.sum_eq_zero_iff.1 (by simpa [hT0] using hb) k (Finset.mem_univ k)
    simp [hT0, hb0, gridTime, prefixSum]; positivity

private lemma dist_gridTime_quotaEnd_prefix_add_le {p : ℕ} {T η : ℝ≥0} {N : ℕ}
    {b : Fin p → ℝ≥0} (hN : 0 < N) (hmesh : (T : ℝ) / N < (η : ℝ))
    (hb : ∑ l, b l ≤ T) (l : Fin p) :
    dist (gridTime T N (quotaStart (timeQuota T η N ∘ b) l + timeQuota T η N (b l)))
      (prefixSum b l + b l) ≤ 2 * ((p : ℝ) + 1) * (η : ℝ) := by
  by_cases hT : 0 < T
  · have hupper := gridTime_quotaEnd_le_prefixSum_add (b := b) (η := η) hT hN l
    have hlower := prefixSum_add_sub_le_gridTime_quotaEnd (b := b) (η := η) hT hN l
    rw [NNReal.dist_eq, abs_of_nonpos (by exact sub_nonpos.mpr hupper)]
    have hmesh' : (η : ℝ) + (T : ℝ) / N ≤ 2 * (η : ℝ) := by linarith
    have hη : 0 ≤ (η : ℝ) := by positivity
    nlinarith
  · have hT0 : T = 0 := le_antisymm (le_of_not_gt hT) zero_le
    have hb0 : ∀ l, b l = 0 := by
      intro k
      exact Finset.sum_eq_zero_iff.1 (by simpa [hT0] using hb) k (Finset.mem_univ k)
    simp [hT0, hb0, gridTime, prefixSum]; positivity

private lemma gridTime_label_lt_of_duration_good {N p : ℕ} {T : ℝ≥0} {ρ : ℝ≥0}
    {b : Fin p → ℝ≥0} {A : Fin p → Set (ℝ≥0 × Ω)} {a : Fin p → Fin N → Set Ω}
    (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j)) {ω : Ω} {l : Fin p}
    (hdur : edist (setDuration T (A l) ω) (b l : ℝ≥0∞) < (ρ : ℝ≥0∞))
    (hsymm : setDuration T (symmDiff (A l) (gridSet T N (a l))) ω ≤ (ρ : ℝ≥0∞)) :
    (gridTime T N {j | cellLabel a ω j = some l}.ncard : ℝ) <
      (b l : ℝ) + (ρ : ℝ) + (ρ : ℝ) := by
  have h := toReal_setDuration_lt_add_add_of_bounds hdur hsymm
  have hset : {j | cellLabel a ω j = some l} = {j | ω ∈ a l j} := by
    ext j
    exact cellLabel_eq_some_iff hAdisj
  simpa only [setDuration_gridSet, hset, ENNReal.coe_toReal] using h

private lemma gridTime_label_gt_of_duration_good {N p : ℕ} {T η ρ : ℝ≥0}
    (hη : η = 2 * ρ) {b : Fin p → ℝ≥0} {A : Fin p → Set (ℝ≥0 × Ω)}
    {a : Fin p → Fin N → Set Ω}
    (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j)) {ω : Ω} {l : Fin p}
    (hdur : edist (setDuration T (A l) ω) (b l : ℝ≥0∞) < (ρ : ℝ≥0∞))
    (hsymm : setDuration T (symmDiff (A l) (gridSet T N (a l))) ω ≤ (ρ : ℝ≥0∞)) :
    ((b l - η : ℝ≥0) : ℝ) ≤ (gridTime T N {j | cellLabel a ω j = some l}.ncard : ℝ) := by
  have h := sub_sub_lt_toReal_setDuration_of_bounds hdur hsymm
  have hset : {j | cellLabel a ω j = some l} = {j | ω ∈ a l j} := by
    ext j
    exact cellLabel_eq_some_iff hAdisj
  rw [setDuration_gridSet, ENNReal.coe_toReal] at h
  rw [hset]
  have hρ : (ρ : ℝ) + (ρ : ℝ) = (η : ℝ) := by rw [hη]; push_cast; ring
  rw [NNReal.coe_sub_def]
  exact max_le (by linarith) (by positivity)

private lemma enoughCells_of_duration_good {N p : ℕ} (hN : 0 < N) {T η ρ : ℝ≥0}
    (hT : 0 < T) (hη : η = 2 * ρ) {b : Fin p → ℝ≥0} {A : Fin p → Set (ℝ≥0 × Ω)}
    {a : Fin p → Fin N → Set Ω}
    (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j)) {ω : Ω}
    (hdur : ∀ l, edist (setDuration T (A l) ω) (b l : ℝ≥0∞) < (ρ : ℝ≥0∞))
    (hsymm : ∀ l, setDuration T (symmDiff (A l) (gridSet T N (a l))) ω ≤ (ρ : ℝ≥0∞)) :
    EnoughCells (cellLabel a ω) (timeQuota T η N ∘ b) := by
  apply enoughCells_of_gridTime_gt hT hN
  intro l
  exact gridTime_label_gt_of_duration_good hη hAdisj (hdur l) (hsymm l)

/-- The sum of the increments allocated to one reserved block. -/
private noncomputable def allocatedBlock {N p : ℕ} (hN : 0 < N)
    {E : Type*} [AddCommGroup E] (X : ℝ≥0 → Ω → E) (T : ℝ≥0)
    (a : Fin p → Fin N → Set Ω) (q : Fin p → ℕ) (l : Fin p) (ω : Ω) : E :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ quotaStart q l ≤ (k : ℕ) ∧
    (k : ℕ) < quotaStart q l + q l),
    gridIncrement X T N ((fillPerm (allocationPlace hN (cellLabel a ω) q)).symm k) ω

private lemma measure_sub_allocatedBlock_le {N p : ℕ} (hN : 0 < N)
    {T η ρ : ℝ≥0} (hT : 0 < T) (hη : η = 2 * ρ) (hmesh : (T : ℝ) / N < (η : ℝ))
    {α : ℝ} (hα : 0 < α) (hρα : (ρ : ℝ) < α)
    {𝓕 : Filtration ℝ≥0 m} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    {A : Fin p → Set (ℝ≥0 × Ω)} {a : Fin p → Fin N → Set Ω}
    (ha : ∀ l (j : Fin N), MeasurableSet[𝓕 (gridTime T N j)] (a l j))
    (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j))
    (J : Fin p → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    {b : Fin p → ℝ≥0} (hb : ∑ l, b l ≤ T)
    (hint : ∀ l, P {ω | (ρ : ℝ) < ‖J l T ω - gridIntegral X T N (a l) T ω‖} ≤
      ENNReal.ofReal (ρ : ℝ)) :
    P {ω | 2 * α ≤ dist ((fun l ↦ J l T ω) -
        (fun l ↦ allocatedBlock hN X T a (timeQuota T η N ∘ b) l ω)) 0} ≤
      (p : ℝ≥0∞) * ENNReal.ofReal (ρ : ℝ) +
        (∑ l, (P {ω | (ρ : ℝ≥0∞) ≤ edist (setDuration T (A l) ω) (b l : ℝ≥0∞)} +
          P {ω | ENNReal.ofReal (ρ : ℝ) <
            setDuration T (symmDiff (A l) (gridSet T N (a l))) ω})) +
      (p : ℝ≥0∞) * initialTail X P (3 * η) α := by
  classical
  let q := timeQuota T η N ∘ b
  let B : Fin p → Ω → EuclideanSpace ℝ (Fin d) := fun l ↦ allocatedBlock hN X T a q l
  let R : Fin p → Ω → EuclideanSpace ℝ (Fin d) := fun l ω ↦
    ∑ j, (overflowSet a q l j).indicator (gridIncrement X T N j) ω
  let Eint := ⋃ l, {ω | (ρ : ℝ) < ‖J l T ω - gridIntegral X T N (a l) T ω‖}
  let Edur := ⋃ l, ({ω | (ρ : ℝ≥0∞) ≤ edist (setDuration T (A l) ω) (b l : ℝ≥0∞)} ∪
    {ω | ENNReal.ofReal (ρ : ℝ) < setDuration T (symmDiff (A l) (gridSet T N (a l))) ω})
  let Eover := ⋃ l, {ω | gridTime T N {j | ω ∈ overflowSet a q l j}.ncard ≤ 3 * η ∧
    α < ‖R l ω‖}
  have hqN : quotaTotal q ≤ N := timeQuotaTotal_le hT hb
  have hsub : {ω | 2 * α ≤ dist ((fun l ↦ J l T ω) - (fun l ↦ B l ω)) 0} ⊆
      Eint ∪ Edur ∪ Eover := by
    intro ω hω
    by_cases hi : ω ∈ Eint
    · exact Or.inl (Or.inl hi)
    · by_cases hd : ω ∈ Edur
      · exact Or.inl (Or.inr hd)
      · by_cases ho : ω ∈ Eover
        · exact Or.inr ho
        · exfalso
          change 2 * α ≤ dist ((fun l ↦ J l T ω) - (fun l ↦ B l ω)) 0 at hω
          apply (not_lt_of_ge hω)
          have hJi (l : Fin p) : ‖J l T ω - gridIntegral X T N (a l) T ω‖ ≤ (ρ : ℝ) := by
            by_contra h
            exact hi (Set.mem_iUnion.2 ⟨l, lt_of_not_ge h⟩)
          have hduri (l : Fin p) : edist (setDuration T (A l) ω) (b l : ℝ≥0∞) < (ρ : ℝ≥0∞) := by
            by_contra h
            exact hd (Set.mem_iUnion.2 ⟨l, Or.inl (le_of_not_gt h)⟩)
          have hsymmi (l : Fin p) : setDuration T (symmDiff (A l) (gridSet T N (a l))) ω ≤
              ENNReal.ofReal (ρ : ℝ) := by
            by_contra h
            exact hd (Set.mem_iUnion.2 ⟨l, Or.inr (lt_of_not_ge h)⟩)
          have hΓ : EnoughCells (cellLabel a ω) q := enoughCells_of_duration_good hN hT hη hAdisj hduri
            (fun l ↦ by simpa only [ENNReal.ofReal_coe_nnreal] using hsymmi l)
          have hRo (l : Fin p) : ‖R l ω‖ ≤ α := by
            have hupper := gridTime_label_lt_of_duration_good hAdisj (hduri l)
              (by simpa only [ENNReal.ofReal_coe_nnreal] using hsymmi l)
            have hoverflow := gridTime_overflow_lt hT hN hAdisj hΓ hupper
            have hnot : ¬ (gridTime T N {j | ω ∈ overflowSet a q l j}.ncard ≤ 3 * η ∧
                α < ‖R l ω‖) := fun h ↦ ho (Set.mem_iUnion.2 ⟨l, h⟩)
            have hreal : (gridTime T N {j | ω ∈ overflowSet a q l j}.ncard : ℝ) < (3 * η : ℝ) := by
              have h3 : (η : ℝ) + (ρ : ℝ) + (ρ : ℝ) + (T : ℝ) / N ≤ 3 * (η : ℝ) := by
                have hηρ : (ρ : ℝ) + (ρ : ℝ) = (η : ℝ) := by rw [hη]; push_cast; ring
                linarith
              exact hoverflow.trans_le h3
            by_contra hnorm
            exact hnot ⟨by exact_mod_cast hreal.le, lt_of_not_ge hnorm⟩
          rw [dist_pi_lt_iff (by positivity : 0 < 2 * α)]
          intro l
          have hdecomp := gridIntegral_eq_block_add_overflow hN hΓ hqN hAdisj (label := cellLabel a ω)
            (q := q) (a := a) (ω := ω) rfl X T l
          change gridIntegral X T N (a l) T ω = B l ω + R l ω at hdecomp
          have heq : J l T ω - B l ω = (J l T ω - gridIntegral X T N (a l) T ω) + R l ω := by
            rw [hdecomp]
            abel
          simp only [Pi.sub_apply, Pi.zero_apply, heq, dist_zero_right]
          calc
            ‖(J l T ω - gridIntegral X T N (a l) T ω) + R l ω‖ ≤
                ‖J l T ω - gridIntegral X T N (a l) T ω‖ + ‖R l ω‖ := norm_add_le _ _
            _ ≤ (ρ : ℝ) + α := add_le_add (hJi l) (hRo l)
            _ < 2 * α := by linarith
  have hEint : P Eint ≤ (p : ℝ≥0∞) * ENNReal.ofReal (ρ : ℝ) := by
    calc
      P Eint ≤ ∑ l, P {ω | (ρ : ℝ) < ‖J l T ω - gridIntegral X T N (a l) T ω‖} :=
        measure_iUnion_fintype_le _ _
      _ ≤ ∑ _l : Fin p, ENNReal.ofReal (ρ : ℝ) := Finset.sum_le_sum fun l _ ↦ hint l
      _ = (p : ℝ≥0∞) * ENNReal.ofReal (ρ : ℝ) := by simp
  have hEdur : P Edur ≤ ∑ l, (P {ω | (ρ : ℝ≥0∞) ≤ edist (setDuration T (A l) ω) (b l : ℝ≥0∞)} +
      P {ω | ENNReal.ofReal (ρ : ℝ) < setDuration T (symmDiff (A l) (gridSet T N (a l))) ω}) := by
    calc
      P Edur ≤ ∑ l, P ({ω | (ρ : ℝ≥0∞) ≤ edist (setDuration T (A l) ω) (b l : ℝ≥0∞)} ∪
          {ω | ENNReal.ofReal (ρ : ℝ) < setDuration T (symmDiff (A l) (gridSet T N (a l))) ω}) :=
        measure_iUnion_fintype_le _ _
      _ ≤ _ := Finset.sum_le_sum fun l _ ↦ measure_union_le _ _
  have hEover : P Eover ≤ (p : ℝ≥0∞) * initialTail X P (3 * η) α := by
    calc
      P Eover ≤ ∑ l, P {ω | gridTime T N {j | ω ∈ overflowSet a q l j}.ncard ≤ 3 * η ∧
          α < ‖R l ω‖} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _l : Fin p, initialTail X P (3 * η) α := by
        apply Finset.sum_le_sum
        intro l hl
        exact measure_gridTime_ncard_le_and_lt_norm_sum_le_initialTail hX
          (fun j ↦ measurable_overflowSet ha hAdisj q l j) (3 * η) α
      _ = (p : ℝ≥0∞) * initialTail X P (3 * η) α := by simp
  calc
    P {ω | 2 * α ≤ dist ((fun l ↦ J l T ω) -
        (fun l ↦ allocatedBlock hN X T a (timeQuota T η N ∘ b) l ω)) 0} ≤
        P (Eint ∪ Edur ∪ Eover) := measure_mono hsub
    _ ≤ P (Eint ∪ Edur) + P Eover := measure_union_le _ _
    _ ≤ (P Eint + P Edur) + P Eover := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hEint hEdur) hEover

private lemma tendstoInMeasure_pair_increment {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] {X : ℝ≥0 → Ω → E}
    (hX : IsContinuousInProbability X P) (b c : Fin p → ℝ≥0) :
    TendstoInMeasure P
      (fun u : (Fin p → ℝ≥0) × (Fin p → ℝ≥0) ↦ fun ω l ↦ X (u.1 l) ω - X (u.2 l) ω)
      (𝓝 (fun l ↦ c l + b l, c)) (fun ω l ↦ X (c l + b l) ω - X (c l) ω) := by
  apply tendstoInMeasure_pi
  intro l
  apply Kallenberg.Internal.LevyProcesses.tendstoInMeasure_sub
  · simpa only [Function.comp_def] using TendstoInMeasure.comp (f := X) (ns := fun u : (Fin p → ℝ≥0) × (Fin p → ℝ≥0) ↦ u.1 l) (hX _)
      (((continuous_apply l).comp continuous_fst).tendsto _)
  · simpa only [Function.comp_def] using TendstoInMeasure.comp (f := X) (ns := fun u : (Fin p → ℝ≥0) × (Fin p → ℝ≥0) ↦ u.2 l) (hX _)
      (((continuous_apply l).comp continuous_snd).tendsto _)

private lemma measure_sub_allocatedBlock_le_total {N p : ℕ} (hN : 0 < N)
    {T η ρ : ℝ≥0} (hT : 0 < T) (hη : η = 2 * ρ) (hmesh : (T : ℝ) / N < (η : ℝ))
    {α : ℝ} (hα : 0 < α) (hρα : (ρ : ℝ) < α)
    {𝓕 : Filtration ℝ≥0 m} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    {A : Fin p → Set (ℝ≥0 × Ω)} {a : Fin p → Fin N → Set Ω}
    (J : Fin p → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ha : ∀ l (j : Fin N), MeasurableSet[𝓕 (gridTime T N j)] (a l j))
    (hAdisj : Pairwise fun l k ↦ ∀ j, Disjoint (a l j) (a k j))
    {b : Fin p → ℝ≥0} (hb : ∑ l, b l ≤ T)
    (hint : ∀ l, P {ω | (ρ : ℝ) < ‖J l T ω - gridIntegral X T N (a l) T ω‖} ≤
      ENNReal.ofReal (ρ : ℝ))
    (hdur : ∀ l, P {ω | ENNReal.ofReal (ρ : ℝ) <
      setDuration T (symmDiff (A l) (gridSet T N (a l))) ω} ≤ ENNReal.ofReal (ρ : ℝ))
    (hOrig : ∀ l, P {ω | (ρ : ℝ≥0∞) ≤ edist (setDuration T (A l) ω) (b l : ℝ≥0∞)} <
      ENNReal.ofReal α)
    (htail_le : initialTail X P (3 * η) α ≤ ENNReal.ofReal α) :
    P {ω | 2 * α ≤ dist ((fun l ↦ J l T ω) -
        (fun l ↦ allocatedBlock hN X T a (timeQuota T η N ∘ b) l ω)) 0} ≤
      (4 * (p : ℝ≥0∞)) * ENNReal.ofReal α := by
  have hsum : (∑ l, (P {ω | (ρ : ℝ≥0∞) ≤ edist (setDuration T (A l) ω) (b l : ℝ≥0∞)} +
      P {ω | ENNReal.ofReal (ρ : ℝ) < setDuration T (symmDiff (A l) (gridSet T N (a l))) ω})) ≤
      (p : ℝ≥0∞) * (ENNReal.ofReal α + ENNReal.ofReal (ρ : ℝ)) := by
    calc
      _ ≤ ∑ _l : Fin p, (ENNReal.ofReal α + ENNReal.ofReal (ρ : ℝ)) := by
        apply Finset.sum_le_sum
        intro l hl
        exact add_le_add (hOrig l).le (hdur l)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  have hmain := measure_sub_allocatedBlock_le hN hT hη hmesh hα hρα hX (A := A) ha hAdisj J hb hint
  calc
    P {ω | 2 * α ≤ dist ((fun l ↦ J l T ω) -
        (fun l ↦ allocatedBlock hN X T a (timeQuota T η N ∘ b) l ω)) 0} ≤
        (p : ℝ≥0∞) * ENNReal.ofReal (ρ : ℝ) +
          (∑ l, (P {ω | (ρ : ℝ≥0∞) ≤ edist (setDuration T (A l) ω) (b l : ℝ≥0∞)} +
            P {ω | ENNReal.ofReal (ρ : ℝ) <
              setDuration T (symmDiff (A l) (gridSet T N (a l))) ω})) +
          (p : ℝ≥0∞) * initialTail X P (3 * η) α := hmain
    _ ≤ (p : ℝ≥0∞) * ENNReal.ofReal (ρ : ℝ) +
          (p : ℝ≥0∞) * (ENNReal.ofReal α + ENNReal.ofReal (ρ : ℝ)) +
          (p : ℝ≥0∞) * ENNReal.ofReal α := by gcongr
    _ = 2 * (p : ℝ≥0∞) * ENNReal.ofReal (ρ : ℝ) + 2 * (p : ℝ≥0∞) * ENNReal.ofReal α := by ring
    _ ≤ (4 * (p : ℝ≥0∞)) * ENNReal.ofReal α := by
      have hρle' : ENNReal.ofReal (ρ : ℝ) ≤ ENNReal.ofReal α :=
        ENNReal.ofReal_le_ofReal hρα.le
      calc
        2 * (p : ℝ≥0∞) * ENNReal.ofReal (ρ : ℝ) + 2 * (p : ℝ≥0∞) * ENNReal.ofReal α ≤
            2 * (p : ℝ≥0∞) * ENNReal.ofReal α + 2 * (p : ℝ≥0∞) * ENNReal.ofReal α := by
          exact add_le_add (mul_le_mul_of_nonneg_left hρle' (by positivity)) le_rfl
        _ = 4 * (p : ℝ≥0∞) * ENNReal.ofReal α := by ring

private lemma measure_originalBlock_lt {N p : ℕ} {T η : ℝ≥0} {re α : ℝ} {b : Fin p → ℝ≥0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hmesh : (T : ℝ) / N < (η : ℝ)) (hb : ∑ l, b l ≤ T) (hrepos : 0 < re)
    {ηend : ℝ≥0} (hηend : η ≤ ηend)
    (hηendcoe : (ηend : ℝ) = re / (4 * ((p : ℝ) + 1)))
    (hre : ∀ y : (Fin p → ℝ≥0) × (Fin p → ℝ≥0),
      dist y (fun l ↦ prefixSum b l + b l, prefixSum b) < re →
      P {ω | α ≤ dist (fun l ↦ X (y.1 l) ω - X (y.2 l) ω)
        (fun l ↦ X (prefixSum b l + b l) ω - X (prefixSum b l) ω)} < ENNReal.ofReal α) :
    P {ω | α ≤ dist
      (fun l ↦ X (gridTime T N (quotaStart (timeQuota T η N ∘ b) l + timeQuota T η N (b l))) ω -
        X (gridTime T N (quotaStart (timeQuota T η N ∘ b) l)) ω)
      (fun l ↦ X (prefixSum b l + b l) ω - X (prefixSum b l) ω)} < ENNReal.ofReal α := by
  have hdist : dist
      ((fun l ↦ gridTime T N (quotaStart (timeQuota T η N ∘ b) l + timeQuota T η N (b l))),
        (fun l ↦ gridTime T N (quotaStart (timeQuota T η N ∘ b) l)))
      (fun l ↦ prefixSum b l + b l, prefixSum b) < re := by
    rw [Prod.dist_eq]
    simp only
    refine max_lt ?_ ?_
    · change dist (fun l ↦ gridTime T N (quotaStart (timeQuota T η N ∘ b) l + timeQuota T η N (b l)))
        (fun l ↦ prefixSum b l + b l) < re
      rw [dist_pi_lt_iff (show 0 < (re : ℝ) by exact_mod_cast hrepos)]
      intro l
      have hd := dist_gridTime_quotaEnd_prefix_add_le hN hmesh hb l
      have hsmall : 2 * ((p : ℝ) + 1) * (η : ℝ) < re := by
        have hle := mul_le_mul_of_nonneg_left hηend (by positivity : 0 ≤ 2 * ((p : ℝ≥0) + 1))
        have hleR : 2 * ((p : ℝ) + 1) * (η : ℝ) ≤ 2 * ((p : ℝ) + 1) * (ηend : ℝ) := by
          exact_mod_cast hle
        rw [hηendcoe] at hleR
        have hcoef : 0 < 2 * ((p : ℝ) + 1) := by positivity
        have hηR : (η : ℝ) ≤ re / (4 * ((p : ℝ) + 1)) := le_of_mul_le_mul_left hleR hcoef
        calc
          2 * ((p : ℝ) + 1) * (η : ℝ) ≤ 2 * ((p : ℝ) + 1) * (re / (4 * ((p : ℝ) + 1))) := hleR
          _ = re / 2 := by field_simp [ne_of_gt hcoef]; norm_num
          _ < re := by linarith [hrepos]
      exact hd.trans_lt hsmall
    · change dist (fun l ↦ gridTime T N (quotaStart (timeQuota T η N ∘ b) l)) (prefixSum b) < re
      rw [dist_pi_lt_iff (show 0 < (re : ℝ) by exact_mod_cast hrepos)]
      intro l
      have hd := dist_gridTime_quotaStart_prefix_le hN hmesh hb l
      have hsmall : 2 * ((p : ℝ) + 1) * (η : ℝ) < re := by
        have hle := mul_le_mul_of_nonneg_left hηend (by positivity : 0 ≤ 2 * ((p : ℝ≥0) + 1))
        have hleR : 2 * ((p : ℝ) + 1) * (η : ℝ) ≤ 2 * ((p : ℝ) + 1) * (ηend : ℝ) := by
          exact_mod_cast hle
        rw [hηendcoe] at hleR
        have hcoef : 0 < 2 * ((p : ℝ) + 1) := by positivity
        have hηR : (η : ℝ) ≤ re / (4 * ((p : ℝ) + 1)) := le_of_mul_le_mul_left hleR hcoef
        calc
          2 * ((p : ℝ) + 1) * (η : ℝ) ≤ 2 * ((p : ℝ) + 1) * (re / (4 * ((p : ℝ) + 1))) := hleR
          _ = re / 2 := by field_simp [ne_of_gt hcoef]; norm_num
          _ < re := by linarith [hrepos]
      exact hd.trans_lt (by nlinarith [hsmall, show 0 ≤ (η : ℝ) by positivity])
  have hres := hre _ hdist
  exact hres

private lemma tendsto_lipschitz_integral_terminal {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {T : ℕ → ℝ≥0} (hX : ∀ n, IsFiltrationExchangeableUpTo 𝓕 X (T n) P)
    {p : ℕ} {b : Fin p → ℝ≥0} (hb : ∀ n, ∑ l, b l ≤ T n)
    {A : ℕ → Fin p → Set (ℝ≥0 × Ω)} (hA : ∀ n l, MeasurableSet[𝓕.predictable] (A n l))
    (hAdisj : ∀ n, Pairwise fun l k ↦ Disjoint (A n l) (A n k))
    (hAIoc : ∀ n l, A n l ⊆ Set.Ioc 0 (T n) ×ˢ Set.univ)
    {J : ℕ → Fin p → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ : ∀ n l, IsSetIntegral 𝓕 P X (A n l) (J n l))
    (hduration : ∀ l, TendstoInMeasure P (fun n ↦ setDuration (T n) (A n l)) atTop
      (fun _ ↦ (b l : ℝ≥0∞)))
    (f : (Fin p → EuclideanSpace ℝ (Fin d)) → ℝ)
    (hfb : ∃ C, ∀ x y, dist (f x) (f y) ≤ C) (hfl : ∃ L, LipschitzWith L f) :
    Tendsto (fun n ↦ ∫ ω, f (fun l ↦ J n l (T n) ω) ∂P) atTop
      (𝓝 (∫ ω, f (fun l ↦ X (prefixSum b l + b l) ω - X (prefixSum b l) ω) ∂P)) := by
  classical
  obtain ⟨L, hL⟩ := hfl
  let g : BoundedContinuousFunction (Fin p → EuclideanSpace ℝ (Fin d)) ℝ :=
    ⟨⟨f, hL.continuous⟩, hfb⟩
  let Z : Ω → (Fin p → EuclideanSpace ℝ (Fin d)) := fun ω l ↦
    X (prefixSum b l + b l) ω - X (prefixSum b l) ω
  let C := max (L : ℝ) (2 * ‖g‖)
  let K : ℝ := 4 * (p : ℝ) + 4
  have hC : 0 ≤ C := le_trans L.coe_nonneg (le_max_left _ _)
  have hK : 0 < K := by dsimp [K]; positivity
  rw [Metric.tendsto_atTop]
  intro τ hτ
  let α : ℝ := τ / (2 * (C + 1) * K)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαC : K * C * α < τ := by
    dsimp [α]
    have hC1 : 0 < C + 1 := by positivity
    field_simp
    nlinarith
  have hXm (t : ℝ≥0) : Measurable (X t) := (hX 0).measurable t
  obtain ⟨rt, hrtpos, hrt⟩ := Metric.eventually_nhds_iff.1
    ((tendsto_initialTail_nhds_zero hXm hXc hα).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hα)))
  let ηtail : ℝ≥0 := Real.toNNReal (rt / 4)
  have hηtailpos : 0 < ηtail := Real.toNNReal_pos.mpr (by linarith)
  have hηtailcoe : (ηtail : ℝ) = rt / 4 := Real.coe_toNNReal _ (by linarith)
  have htaildist : dist (3 * ηtail) 0 < rt := by
    rw [NNReal.dist_eq]
    push_cast
    rw [sub_zero, abs_of_nonneg (by positivity), hηtailcoe]
    linarith
  have htail : initialTail X P (3 * ηtail) α < ENNReal.ofReal α := hrt htaildist
  let target : (Fin p → ℝ≥0) × (Fin p → ℝ≥0) :=
    (fun l ↦ prefixSum b l + b l, prefixSum b)
  have hcont : TendstoInMeasure P
      (fun u : (Fin p → ℝ≥0) × (Fin p → ℝ≥0) ↦ fun ω l ↦ X (u.1 l) ω - X (u.2 l) ω)
      (𝓝 target) Z := by
    exact tendstoInMeasure_pair_increment (hX 0).isContinuousInProbability b (prefixSum b)
  obtain ⟨re, hrepos, hre⟩ := Metric.eventually_nhds_iff.1
    ((tendstoInMeasure_iff_dist.mp hcont α hα).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hα)))
  let ηend : ℝ≥0 := Real.toNNReal (re / (4 * ((p : ℝ) + 1)))
  have hηendpos : 0 < ηend := Real.toNNReal_pos.mpr (by positivity)
  have hηendcoe : (ηend : ℝ) = re / (4 * ((p : ℝ) + 1)) :=
    Real.coe_toNNReal _ (by positivity)
  let ρ : ℝ≥0 := min (ηtail / 2) (min (ηend / 2) (Real.toNNReal (α / 2)))
  have hρpos : 0 < ρ := by
    apply lt_min (by positivity)
    exact lt_min (by positivity) (Real.toNNReal_pos.mpr (by positivity))
  let η : ℝ≥0 := 2 * ρ
  have hηpos : 0 < η := by positivity
  have hηtail : η ≤ ηtail := by
    dsimp [η, ρ]
    calc
      2 * min (ηtail / 2) (min (ηend / 2) (Real.toNNReal (α / 2))) ≤ 2 * (ηtail / 2) := by
        gcongr
        exact min_le_left _ _
      _ = ηtail := by ring
  have hηend : η ≤ ηend := by
    dsimp [η, ρ]
    calc
      2 * min (ηtail / 2) (min (ηend / 2) (Real.toNNReal (α / 2))) ≤ 2 * (ηend / 2) := by
        gcongr
        exact (min_le_right _ _).trans (min_le_left _ _)
      _ = ηend := by ring
  have hρα : (ρ : ℝ) < α := by
    have hle : ρ ≤ Real.toNNReal (α / 2) := by
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hleR0 : (ρ : ℝ) ≤ ((Real.toNNReal (α / 2) : ℝ≥0) : ℝ) := by exact_mod_cast hle
    have hleR : (ρ : ℝ) ≤ α / 2 := by
      rwa [Real.coe_toNNReal _ (by positivity)] at hleR0
    linarith
  choose N hN hmesh a ha hdisj hdur hint using fun n ↦
    exists_disjoint_gridSet_approx_total h𝓕 (hX n) hXc hXsemi (hA n) (hAdisj n) (hAIoc n)
      (J n) (hJ n) hρpos (by exact_mod_cast hηpos)
  let q : ℕ → Fin p → ℕ := fun n ↦ timeQuota (T n) η (N n) ∘ b
  let B : ℕ → Ω → Fin p → EuclideanSpace ℝ (Fin d) := fun n ω l ↦ allocatedBlock (hN n) X (T n) (a n) (q n) l ω
  let Y : ℕ → Ω → Fin p → EuclideanSpace ℝ (Fin d) := fun n ω l ↦
    X (gridTime (T n) (N n) (quotaStart (q n) l + q n l)) ω -
      X (gridTime (T n) (N n) (quotaStart (q n) l)) ω
  have hqN (n : ℕ) : quotaTotal (q n) ≤ N n := by
    by_cases hT : 0 < T n
    · exact timeQuotaTotal_le hT (hb n)
    · have hT0 : T n = 0 := le_antisymm (le_of_not_gt hT) zero_le
      have hb0 : ∀ l, b l = 0 := by
        intro l
        exact Finset.sum_eq_zero_iff.1 (by simpa [hT0] using hb n) l (Finset.mem_univ l)
      simp [q, hT0, hb0, timeQuota, quotaTotal]
  have hYbad (n : ℕ) : P {ω | α ≤ dist (Y n ω) (Z ω)} < ENNReal.ofReal α := by
    exact measure_originalBlock_lt (hN n) (hmesh n) (hb n) hrepos hηend hηendcoe hre
  have hIdent (n : ℕ) : IdentDistrib (B n) (Y n) P P := by
    exact identDistrib_allocationPlace_block (hN n) (hX n) (ha n) (hdisj n) (q n) (hqN n)
  have hJm (n : ℕ) : Measurable (fun ω l ↦ J n l (T n) ω) := by
    rw [measurable_pi_iff]
    intro l
    exact IsSetIntegral.measurable h𝓕 (hJ n l) (T n)
  have hYm (n : ℕ) : Measurable (Y n) := by
    rw [measurable_pi_iff]
    intro l
    exact (hXm _).sub (hXm _)
  have hZm : Measurable Z := by
    rw [measurable_pi_iff]
    intro l
    exact (hXm _).sub (hXm _)
  have hOrig (l : Fin p) : ∀ᶠ n in atTop,
      P {ω | (ρ : ℝ≥0∞) ≤ edist (setDuration (T n) (A n l) ω) (b l : ℝ≥0∞)} <
        ENNReal.ofReal α := by
    exact (hduration l (ρ : ℝ≥0∞) (by positivity)).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hα))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_all.2 hOrig)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hPbad : P {ω | 2 * α ≤ dist ((fun l ↦ J n l (T n) ω) - B n ω) 0} ≤
      (4 * (p : ℝ≥0∞)) * ENNReal.ofReal α := by
    by_cases hT : 0 < T n
    · exact measure_sub_allocatedBlock_le_total (hN n) hT rfl (hmesh n) hα hρα (hX n)
        (J n) (ha n) (hdisj n) (hb n) (hint n) (hdur n) (hn₀ n hn)
        ((initialTail_mono X P (by gcongr) le_rfl).trans htail.le)
    · have hT0 : T n = 0 := le_antisymm (le_of_not_gt hT) zero_le
      have hzero (l : Fin p) : ∀ᵐ ω ∂P, J n l 0 ω = 0 := by
        apply terminal_setIntegral_eq_zero h𝓕 hXsemi _ (hJ n l)
        simpa [hT0] using hAIoc n l
      have hB0 : B n = 0 := by
        funext l ω
        simp [B, allocatedBlock, gridIncrement, gridTime, hT0]
      have hnull : P {ω | 2 * α ≤ dist ((fun l ↦ J n l (T n) ω) - B n ω) 0} = 0 := by
        apply measure_eq_zero_iff_ae_notMem.2
        filter_upwards [eventually_all.2 hzero] with ω hω
        have hJv : (fun l ↦ J n l 0 ω) = 0 := by
          funext l
          exact hω l
        have heq : (fun l ↦ J n l (T n) ω) - B n ω = 0 := by
          rw [hT0, hJv, hB0]
          simp
        rw [heq, dist_self]
        exact not_le_of_gt (by positivity : 0 < 2 * α)
      rw [hnull]
      exact bot_le
  have hPbadR : (P {ω | 2 * α ≤ dist ((fun l ↦ J n l (T n) ω) - B n ω) 0}).toReal ≤
      4 * (p : ℝ) * α := by
    have hR := ENNReal.toReal_mono (by finiteness) hPbad
    simpa [ENNReal.toReal_ofReal hα.le] using hR
  have hYbadR : (P {ω | α ≤ dist (Y n ω) (Z ω)}).toReal ≤ α := by
    have hR := ENNReal.toReal_mono (by finiteness) (hYbad n).le
    simpa [ENNReal.toReal_ofReal hα.le] using hR
  have hfirst := dist_integral_sub_le (P := P) (S := Fin p → EuclideanSpace ℝ (Fin d)) (hJm n).aemeasurable (hIdent n).aemeasurable_fst g hL
    (show 0 < 2 * α by positivity)
  have hsecond := dist_integral_sub_le (P := P) (S := Fin p → EuclideanSpace ℝ (Fin d)) (hYm n).aemeasurable hZm.aemeasurable g hL hα
  have hlawint : (∫ ω, g (B n ω) ∂P) = ∫ ω, g (Y n ω) ∂P :=
    ((hIdent n).comp g.continuous.measurable).integral_eq
  rw [← hlawint] at hsecond
  calc
    dist (∫ ω, f (fun l ↦ J n l (T n) ω) ∂P) (∫ ω, f (Z ω) ∂P) ≤
        dist (∫ ω, g (fun l ↦ J n l (T n) ω) ∂P) (∫ ω, g (B n ω) ∂P) +
          dist (∫ ω, g (B n ω) ∂P) (∫ ω, g (Z ω) ∂P) := dist_triangle _ _ _
    _ ≤ max (L : ℝ) (2 * ‖g‖) *
          (2 * α + (P {ω | 2 * α ≤ dist ((fun l ↦ J n l (T n) ω) - B n ω) 0}).toReal) +
          max (L : ℝ) (2 * ‖g‖) * (α + (P {ω | α ≤ dist (Y n ω) (Z ω)}).toReal) :=
      add_le_add (by simpa only [dist_eq_norm_sub, sub_zero] using hfirst) hsecond
    _ ≤ K * C * α := by
      dsimp [K]
      nlinarith [hPbadR, hYbadR, hC]
    _ < τ := hαC

/-- Step for [kallenberg2021], Theorem 27.16: if the durations of finitely many disjoint predictable
sets tend to `b l` in probability, the integrals of an exchangeable process over these sets tend
jointly in law to its increments over consecutive intervals of lengths `b l`. -/
theorem tendsto_integral_setIntegral_of_tendstoInMeasure_setDuration
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {T : ℕ → ℝ≥0} (hX : ∀ n, IsFiltrationExchangeableUpTo 𝓕 X (T n) P)
    {p : ℕ} {b : Fin p → ℝ≥0} (hb : ∀ n, ∑ l, b l ≤ T n)
    {A : ℕ → Fin p → Set (ℝ≥0 × Ω)} (hA : ∀ n l, MeasurableSet[𝓕.predictable] (A n l))
    (hAdisj : ∀ n, Pairwise fun l k ↦ Disjoint (A n l) (A n k))
    (hAIoc : ∀ n l, A n l ⊆ Set.Ioc 0 (T n) ×ˢ Set.univ)
    {J : ℕ → Fin p → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ : ∀ n l, IsSetIntegral 𝓕 P X (A n l) (J n l))
    (hduration : ∀ l, TendstoInMeasure P (fun n ↦ setDuration (T n) (A n l)) atTop
      (fun _ ↦ (b l : ℝ≥0∞)))
    (f : BoundedContinuousFunction (Fin p → EuclideanSpace ℝ (Fin d)) ℝ) :
    Tendsto (fun n ↦ ∫ ω, f (fun l ↦ J n l (T n) ω) ∂P) atTop
      (𝓝 (∫ ω, f (fun l ↦ X (prefixSum b l + b l) ω - X (prefixSum b l) ω) ∂P)) := by
  let Z : Ω → (Fin p → EuclideanSpace ℝ (Fin d)) := fun ω l ↦
    X (prefixSum b l + b l) ω - X (prefixSum b l) ω
  have hJm (n : ℕ) : Measurable (fun ω l ↦ J n l (T n) ω) := by
    rw [measurable_pi_iff]
    intro l
    exact IsSetIntegral.measurable h𝓕 (hJ n l) (T n)
  have hZm : Measurable Z := by
    rw [measurable_pi_iff]
    intro l
    exact (hX 0).measurable _ |>.sub ((hX 0).measurable _)
  suffices hdist : TendstoInDistribution (fun n ω l ↦ J n l (T n) ω) atTop Z (fun _ ↦ P) P by
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (hJm n).aemeasurable) hZm.aemeasurable).mp hdist f
  refine ⟨fun n ↦ (hJm n).aemeasurable, hZm.aemeasurable, ?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro g hgb hgl
  have h := tendsto_lipschitz_integral_terminal h𝓕 hXc hXsemi hX hb hA hAdisj hAIoc hJ hduration
    g hgb hgl
  simpa only [ProbabilityMeasure.coe_mk, integral_map (hJm _).aemeasurable hgl.choose_spec.continuous.measurable.aestronglyMeasurable,
    integral_map hZm.aemeasurable hgl.choose_spec.continuous.measurable.aestronglyMeasurable] using h

end Kallenberg.Internal.StochasticIntegrators
