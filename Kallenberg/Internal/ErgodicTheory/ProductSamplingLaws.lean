/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.Measure.TotalVariation
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ConditionalProbability

/-! # Auxiliary results: Total variation of products; independent asymptotically invariant times

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SamplingLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- The law of the first `k` coordinates of the infinite product `Measure.infinitePi μ` is the
finite product `Measure.pi`. -/
theorem infinitePi_map_fin {T : Type*} [MeasurableSpace T] {μ : ℕ → Measure T}
    [∀ i, IsProbabilityMeasure (μ i)] (k : ℕ) :
    (Measure.infinitePi μ).map (fun (t : ℕ → T) (j : Fin k) ↦ t j) =
      Measure.pi (fun j : Fin k ↦ μ j) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hproj : Measurable (fun (t : ℕ → T) (j : Fin k) ↦ t j) :=
    measurable_pi_iff.2 fun j ↦ measurable_pi_apply (j : ℕ)
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply hproj hbox]
  have hpre : (fun (t : ℕ → T) (j : Fin k) ↦ t j) ⁻¹' Set.univ.pi s =
      (Finset.range k : Set ℕ).pi
        (fun i : ℕ ↦ if hi : i < k then s ⟨i, hi⟩ else Set.univ) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i hi
      have hik : i < k := Finset.mem_range.mp hi
      simpa [hik] using h ⟨i, hik⟩
    · intro h j
      simpa using h (j : ℕ) (Finset.mem_range.mpr j.isLt)
  rw [hpre, Measure.infinitePi_pi]
  · rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [j.isLt]
  · intro i hi
    split_ifs with h
    · exact hs ⟨i, h⟩
    · exact MeasurableSet.univ

/-- Translation of a finite product measure by a point is the product of the translated factors. -/
theorem pi_conv_dirac {T : Type*} [AddGroup T] [MeasurableSpace T] [MeasurableAdd₂ T]
    {k : ℕ} (α : Fin k → Measure T) [∀ j, IsFiniteMeasure (α j)] (x : Fin k → T) :
    Measure.pi α ∗ Measure.dirac x = Measure.pi (fun j ↦ α j ∗ Measure.dirac (x j)) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hadd : Measurable (fun y : Fin k → T ↦ y + x) := measurable_add_const x
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.conv_dirac, Measure.map_apply hadd hbox]
  have hpre : (fun (y : Fin k → T) ↦ y + x) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun j ↦ (fun y : T ↦ y + x j) ⁻¹' s j) := by
    ext y
    simp [Set.mem_pi, Pi.add_apply]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const (x j)) (hs j)]

/-- Set-wise bound for finite products of probability measures: the mass of a measurable set under
`Measure.pi α` exceeds its mass under `Measure.pi β` by at most the sum of the total-variation
distances of the factors. -/
private theorem pi_apply_le_pi_apply_add_sum_etvDist {T : Type*} [MeasurableSpace T] {k : ℕ}
    (α β : Fin k → Measure T) [∀ j, IsProbabilityMeasure (α j)] [∀ j, IsProbabilityMeasure (β j)]
    {D : Set (Fin k → T)} (hD : MeasurableSet D) :
    Measure.pi α D ≤ Measure.pi β D + ∑ j : Fin k, etvDist (α j) (β j) := by
  induction k with
  | zero =>
    have hα : Measure.pi α = Measure.dirac (isEmptyElim : Fin 0 → T) := Measure.pi_of_empty α
    have hβ : Measure.pi β = Measure.dirac (isEmptyElim : Fin 0 → T) := Measure.pi_of_empty β
    simp [hα, hβ]
  | succ n ih =>
    let α' : Fin n → Measure T := fun j ↦ α j.succ
    let β' : Fin n → Measure T := fun j ↦ β j.succ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ T) 0
    let E : Set (T × (Fin n → T)) := e.symm ⁻¹' D
    have hE : MeasurableSet E := e.measurable_invFun hD
    have hmpα : MeasurePreserving e (Measure.pi α)
        ((α 0).prod (Measure.pi α')) := by
      simpa only [Fin.succAbove_zero] using
        measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ α i) 0
    have hmpβ : MeasurePreserving e (Measure.pi β)
        ((β 0).prod (Measure.pi β')) := by
      simpa only [Fin.succAbove_zero] using
        measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ β i) 0
    have hDα : Measure.pi α D = ((α 0).prod (Measure.pi α')) E := by
      rw [← hmpα.map_eq, Measure.map_apply hmpα.measurable hE]
      congr 1
      ext y
      simp [E]
    have hDβ : Measure.pi β D = ((β 0).prod (Measure.pi β')) E := by
      rw [← hmpβ.map_eq, Measure.map_apply hmpβ.measurable hE]
      congr 1
      ext y
      simp [E]
    rw [hDα, hDβ]
    have hS (a : T) : MeasurableSet (Prod.mk a ⁻¹' E) := measurable_prodMk_left hE
    have hint : ∀ a : T, (Measure.pi α') (Prod.mk a ⁻¹' E) ≤
        (Measure.pi β') (Prod.mk a ⁻¹' E) + ∑ j : Fin n, etvDist (α' j) (β' j) :=
      fun a ↦ ih α' β' (hS a)
    have hmeas : Measurable fun a : T ↦ (Measure.pi β') (Prod.mk a ⁻¹' E) :=
      measurable_measure_prodMk_left hE
    have h1 : ∫⁻ a, (Measure.pi α') (Prod.mk a ⁻¹' E) ∂(α 0) ≤
        ∫⁻ a, ((Measure.pi β') (Prod.mk a ⁻¹' E) + ∑ j : Fin n, etvDist (α' j) (β' j)) ∂(α 0) :=
      lintegral_mono hint
    have h2 : ∫⁻ a, ((Measure.pi β') (Prod.mk a ⁻¹' E) + ∑ j : Fin n, etvDist (α' j) (β' j)) ∂(α 0) =
        ∫⁻ a, (Measure.pi β') (Prod.mk a ⁻¹' E) ∂(α 0) + ∑ j : Fin n, etvDist (α' j) (β' j) := by
      rw [lintegral_add_left hmeas]
      simp
    have hbound : ∫⁻ a, (Measure.pi β') (Prod.mk a ⁻¹' E) ∂(α 0) ≤
        ∫⁻ a, (Measure.pi β') (Prod.mk a ⁻¹' E) ∂(β 0) + etvDist (α 0) (β 0) := by
      have hb := Kallenberg.Internal.Measure.setLIntegral_le_add_mul_etvDist
        (α := α 0) (β := β 0) (h := fun a : T ↦ (Measure.pi β') (Prod.mk a ⁻¹' E)) (M := 1)
        (fun a ↦ by
          simpa using measure_mono (μ := Measure.pi β') (Set.subset_univ (Prod.mk a ⁻¹' E)))
        Set.univ
      simpa using hb
    rw [Measure.prod_apply (μ := α 0) (ν := Measure.pi α') hE,
      Measure.prod_apply (μ := β 0) (ν := Measure.pi β') hE]
    calc ∫⁻ a, (Measure.pi α') (Prod.mk a ⁻¹' E) ∂(α 0)
        ≤ ∫⁻ a, ((Measure.pi β') (Prod.mk a ⁻¹' E) + ∑ j : Fin n, etvDist (α' j) (β' j)) ∂(α 0) := h1
      _ = ∫⁻ a, (Measure.pi β') (Prod.mk a ⁻¹' E) ∂(α 0) + ∑ j : Fin n, etvDist (α' j) (β' j) := h2
      _ ≤ (∫⁻ a, (Measure.pi β') (Prod.mk a ⁻¹' E) ∂(β 0) + etvDist (α 0) (β 0)) +
            ∑ j : Fin n, etvDist (α' j) (β' j) := add_le_add hbound le_rfl
      _ = ∫⁻ a, (Measure.pi β') (Prod.mk a ⁻¹' E) ∂(β 0) +
            (etvDist (α 0) (β 0) + ∑ j : Fin n, etvDist (α' j) (β' j)) := add_assoc _ _ _
      _ = ∫⁻ a, (Measure.pi β') (Prod.mk a ⁻¹' E) ∂(β 0) +
            ∑ j : Fin (n + 1), etvDist (α j) (β j) := by
          congr 1
          rw [Fin.sum_univ_succ]

/-- Total variation of finite products of probability measures is at most twice the sum of the
total-variation distances of the factors. -/
theorem etvDist_pi_le_two_mul_sum {T : Type*} [MeasurableSpace T] {k : ℕ}
    (α β : Fin k → Measure T) [∀ j, IsProbabilityMeasure (α j)] [∀ j, IsProbabilityMeasure (β j)] :
    etvDist (Measure.pi α) (Measure.pi β) ≤ 2 * ∑ j : Fin k, etvDist (α j) (β j) := by
  refine Kallenberg.Internal.Measure.etvDist_le_two_mul_of_forall_le ?_ ?_
  · intro D hD
    exact pi_apply_le_pi_apply_add_sum_etvDist α β hD
  · intro D hD
    have h := pi_apply_le_pi_apply_add_sum_etvDist β α hD
    have hcomm : ∑ j : Fin k, etvDist (β j) (α j) = ∑ j : Fin k, etvDist (α j) (β j) :=
      Finset.sum_congr rfl fun j _ ↦ etvDist_comm (β j) (α j)
    rwa [hcomm] at h

/-- Check of `Measure.IsAsymptoticallyInvariantOnSequences`: independent times with the same law
`ν_n`, where the `ν_n` are asymptotically invariant. -/
theorem isAsymptoticallyInvariantOnSequences_infinitePi {T : Type*} [MeasurableSpace T]
    [AddGroup T] [MeasurableAdd₂ T] {ν : ℕ → Measure T} [∀ n, IsProbabilityMeasure (ν n)]
    (hν : Measure.IsAsymptoticallyInvariant ν atTop) :
    Measure.IsAsymptoticallyInvariantOnSequences (fun n ↦ Measure.infinitePi fun _ : ℕ ↦ ν n) atTop := by
  intro k
  refine ⟨⟨1, ENNReal.one_lt_top, fun n ↦ ?_⟩, fun x ↦ ?_⟩
  · dsimp only
    rw [Measure.map_apply (f := fun (t : ℕ → T) (j : Fin k) ↦ t j)
      (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (j : ℕ)) MeasurableSet.univ]
    simp
  · have hsum : Tendsto (fun n : ℕ ↦ 2 * ∑ j : Fin k, etvDist (ν n) (ν n ∗ Measure.dirac (x j)))
        atTop (𝓝 0) := by
      have hfin : Tendsto (fun n : ℕ ↦ ∑ j : Fin k, etvDist (ν n) (ν n ∗ Measure.dirac (x j)))
          atTop (𝓝 (∑ j : Fin k, (0 : ℝ≥0∞))) :=
        tendsto_finsetSum (Finset.univ : Finset (Fin k)) (fun j _ ↦ hν.2 (x j))
      have h0 : (∑ j : Fin k, (0 : ℝ≥0∞)) = 0 := by simp
      rw [h0] at hfin
      have h2 := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) hfin (Or.inr ENNReal.ofNat_ne_top)
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun n ↦ ?_
    have h1 : (Measure.infinitePi (fun _ : ℕ ↦ ν n)).map (fun (t : ℕ → T) (j : Fin k) ↦ t j)
        = Measure.pi (fun _ : Fin k ↦ ν n) := by
      simpa using infinitePi_map_fin (μ := fun _ : ℕ ↦ ν n) k
    have h2 : Measure.pi (fun _ : Fin k ↦ ν n) ∗ Measure.dirac x
        = Measure.pi (fun j : Fin k ↦ ν n ∗ Measure.dirac (x j)) :=
      pi_conv_dirac (fun _ : Fin k ↦ ν n) x
    dsimp only
    rw [h1, h2]
    exact etvDist_pi_le_two_mul_sum (fun _ : Fin k ↦ ν n)
      (fun j : Fin k ↦ ν n ∗ Measure.dirac (x j))

private lemma volume_Icc_diff_Icc_le (a b r : ℝ) :
    volume (Set.Icc a (a + r) \ Set.Icc b (b + r)) ≤ ENNReal.ofReal |a - b| := by
  have hpre : (fun t : ℝ ↦ t + a) ⁻¹' (Set.Icc a (a + r) \ Set.Icc b (b + r)) =
      Set.Icc (0 : ℝ) r \ Set.Icc (b - a) ((b - a) + r) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      intro h
      exact h3 ⟨by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      intro h
      exact h3 ⟨by linarith, by linarith⟩
  rw [← measure_preimage_add_right volume a
    (Set.Icc a (a + r) \ Set.Icc b (b + r)), hpre]
  rcases le_or_gt 0 (b - a) with h | h
  · have hsub : Set.Icc (0 : ℝ) r \ Set.Icc (b - a) ((b - a) + r) ⊆ Set.Ico 0 (b - a) := by
      rintro t ⟨⟨ht0, htr⟩, hnot⟩
      refine ⟨ht0, ?_⟩
      by_contra hlt
      exact hnot ⟨le_of_not_gt hlt, by linarith⟩
    calc volume (Set.Icc (0 : ℝ) r \ Set.Icc (b - a) ((b - a) + r))
        ≤ volume (Set.Ico (0 : ℝ) (b - a)) := measure_mono hsub
      _ = ENNReal.ofReal (b - a) := by rw [Real.volume_Ico, sub_zero]
      _ = ENNReal.ofReal |a - b| := by
          rw [abs_sub_comm, abs_of_nonneg h]
  · have hsub : Set.Icc (0 : ℝ) r \ Set.Icc (b - a) ((b - a) + r) ⊆ Set.Ioc ((b - a) + r) r := by
      rintro t ⟨⟨ht0, htr⟩, hnot⟩
      refine ⟨?_, htr⟩
      by_contra hle
      exact hnot ⟨by linarith, le_of_not_gt hle⟩
    calc volume (Set.Icc (0 : ℝ) r \ Set.Icc (b - a) ((b - a) + r))
        ≤ volume (Set.Ioc ((b - a) + r) r) := measure_mono hsub
      _ = ENNReal.ofReal (r - ((b - a) + r)) := Real.volume_Ioc
      _ = ENNReal.ofReal |a - b| := by
          have hsub : r - ((b - a) + r) = -(b - a) := by ring
          rw [hsub, abs_sub_comm, abs_of_nonpos h.le]

/-- For a measurable set, the mass under the uniform law on `[0, n + 1]` is the Lebesgue measure
of its intersection with `[0, n + 1]`, divided by `n + 1`. -/
private lemma cond_volume_Icc_apply_eq (n : ℕ) {D : Set ℝ} (hD : MeasurableSet D) :
    ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1)) D =
      (ENNReal.ofReal ((n : ℝ) + 1))⁻¹ *
        volume (D ∩ Set.Icc (0 : ℝ) ((n : ℝ) + 1)) := by
  rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply hD, smul_eq_mul,
    Real.volume_Icc, sub_zero]

/-- The same mass for the preimage of a measurable set under translation by `x`. -/
private lemma cond_volume_Icc_apply_shift_eq (n : ℕ) (x : ℝ) {D : Set ℝ}
    (hD : MeasurableSet D) :
    ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1))
        ((fun t : ℝ ↦ t + x) ⁻¹' D) =
      (ENNReal.ofReal ((n : ℝ) + 1))⁻¹ *
        volume (D ∩ Set.Icc x (x + ((n : ℝ) + 1))) := by
  rw [cond_volume_Icc_apply_eq n (hD.preimage (measurable_add_const x))]
  congr 1
  have hset : ((fun t : ℝ ↦ t + x) ⁻¹' D) ∩ Set.Icc (0 : ℝ) ((n : ℝ) + 1) =
      (fun t : ℝ ↦ t + x) ⁻¹' (D ∩ Set.Icc x (x + ((n : ℝ) + 1))) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
  rw [hset, measure_preimage_add_right volume x]

/-- Translation of a measurable set changes its mass under the uniform law on `[0, n + 1]` by at
most `|x| / (n + 1)`, in one direction. -/
private lemma cond_volume_Icc_apply_le_shift (n : ℕ) (x : ℝ) {D : Set ℝ} (hD : MeasurableSet D) :
    ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1)) D ≤
      ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1))
        ((fun t : ℝ ↦ t + x) ⁻¹' D) +
      ENNReal.ofReal (|x| / ((n : ℝ) + 1)) := by
  rw [cond_volume_Icc_apply_eq n hD, cond_volume_Icc_apply_shift_eq n x hD]
  set r : ℝ := (n : ℝ) + 1 with hr
  have hrpos : 0 < r := by rw [hr]; positivity
  have hset : D ∩ Set.Icc (0 : ℝ) r ⊆
      (D ∩ Set.Icc x (x + r)) ∪ (Set.Icc (0 : ℝ) r \ Set.Icc x (x + r)) := by
    intro t ht
    by_cases h : t ∈ Set.Icc x (x + r)
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨ht.2, h⟩
  have hvol : volume (D ∩ Set.Icc (0 : ℝ) r) ≤
      volume (D ∩ Set.Icc x (x + r)) + ENNReal.ofReal |x| := by
    calc volume (D ∩ Set.Icc (0 : ℝ) r)
        ≤ volume ((D ∩ Set.Icc x (x + r)) ∪ (Set.Icc (0 : ℝ) r \ Set.Icc x (x + r))) :=
          measure_mono hset
      _ ≤ volume (D ∩ Set.Icc x (x + r)) + volume (Set.Icc (0 : ℝ) r \ Set.Icc x (x + r)) :=
          measure_union_le _ _
      _ ≤ volume (D ∩ Set.Icc x (x + r)) + ENNReal.ofReal |x| := by
          gcongr
          have h := volume_Icc_diff_Icc_le (r := r) (a := 0) (b := x)
          simpa using h
  have hdiv : (ENNReal.ofReal r)⁻¹ * ENNReal.ofReal |x| = ENNReal.ofReal (|x| / r) := by
    rw [ENNReal.ofReal_div_of_pos hrpos, ENNReal.div_eq_inv_mul]
  calc (ENNReal.ofReal r)⁻¹ * volume (D ∩ Set.Icc (0 : ℝ) r)
      ≤ (ENNReal.ofReal r)⁻¹ *
          (volume (D ∩ Set.Icc x (x + r)) + ENNReal.ofReal |x|) :=
        mul_le_mul_right hvol (ENNReal.ofReal r)⁻¹
    _ = (ENNReal.ofReal r)⁻¹ * volume (D ∩ Set.Icc x (x + r)) +
          (ENNReal.ofReal r)⁻¹ * ENNReal.ofReal |x| := mul_add _ _ _
    _ = (ENNReal.ofReal r)⁻¹ * volume (D ∩ Set.Icc x (x + r)) +
          ENNReal.ofReal (|x| / r) := by rw [hdiv]

/-- The uniform laws on `[0, n + 1]` are probability measures. -/
theorem isProbabilityMeasure_cond_volume_Icc (n : ℕ) :
    IsProbabilityMeasure
      (ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1))) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Icc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_ne_top

/-- The uniform laws on `[0, n + 1]` are asymptotically invariant under translations as `n → ∞`. -/
theorem isAsymptoticallyInvariant_cond_volume_Icc :
    Measure.IsAsymptoticallyInvariant
      (fun n : ℕ ↦ ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1))) atTop := by
  have := isProbabilityMeasure_cond_volume_Icc
  refine ⟨⟨1, ENNReal.one_lt_top, fun n ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [measure_univ]
  · have hle (n : ℕ) :
        etvDist (ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1)))
            (ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1)) ∗
              Measure.dirac x) ≤
          2 * ENNReal.ofReal (|x| / ((n : ℝ) + 1)) := by
      refine Kallenberg.Internal.Measure.etvDist_le_two_mul_of_forall_le ?_ ?_
      · intro D hD
        have hconv : (ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1)) ∗
              Measure.dirac x) D =
            ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1))
              ((fun t : ℝ ↦ t + x) ⁻¹' D) := by
          rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const x) hD]
        rw [hconv]
        exact cond_volume_Icc_apply_le_shift n x hD
      · intro D hD
        have hD' : MeasurableSet ((fun t : ℝ ↦ t + x) ⁻¹' D) :=
          hD.preimage (measurable_add_const x)
        have h := cond_volume_Icc_apply_le_shift n (-x) hD'
        have hpre : (fun t : ℝ ↦ t + (-x)) ⁻¹' ((fun t : ℝ ↦ t + x) ⁻¹' D) = D := by
          ext t
          simp [add_assoc]
        rw [hpre] at h
        have hconv : (ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1)) ∗
              Measure.dirac x) D =
            ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1))
              ((fun t : ℝ ↦ t + x) ⁻¹' D) := by
          rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const x) hD]
        rw [hconv]
        simpa [abs_neg] using h
    have hreal : Tendsto (fun n : ℕ ↦ |x| / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := |x|)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [mul_zero] at h
      exact h.congr fun n ↦ by simp [div_eq_mul_inv]
    have hlim : Tendsto (fun n : ℕ ↦ 2 * ENNReal.ofReal (|x| / ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal hreal
      simpa using ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) h (Or.inr ENNReal.ofNat_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) hle

end Kallenberg.Internal.ErgodicTheory
