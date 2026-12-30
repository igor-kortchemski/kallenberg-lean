/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Auxiliary results: the substitution rule for paths of finite variation

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Ito`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] pathVariation_zero pathIntegral_zero_time

attribute [local instance] isLocallyFiniteMeasure_pathMeasure
  isLocallyFiniteMeasure_pathVariationMeasure

/-- Auxiliary result for [kallenberg2021], Theorem 18.18: In coordinates, the Fréchet derivative of
`f` at `y`, applied to `h`, is the sum of `h i` times the partial derivative `∂_i f y`. -/
theorem fderiv_eq_sum_partialDeriv {d : ℕ} {f : (Fin d → ℝ) → ℝ} (y h : Fin d → ℝ) :
    fderiv ℝ f y h = ∑ i, h i * partialDeriv i f y := by
  conv_lhs => rw [pi_eq_sum_univ' h]
  simp [map_sum, map_smul, partialDeriv]

private noncomputable def partitionPoint (t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) * (t / ((n + 1 : ℕ) : ℝ≥0))

private lemma partitionPoint_zero (t : ℝ≥0) (n : ℕ) : partitionPoint t n 0 = 0 := by
  simp [partitionPoint]

private lemma partitionPoint_top (t : ℝ≥0) (n : ℕ) : partitionPoint t n (n + 1) = t := by
  dsimp only [partitionPoint]
  exact mul_div_cancel₀ t (by simp)

private lemma partitionPoint_monotone (t : ℝ≥0) (n : ℕ) :
    Monotone (partitionPoint t n) := by
  intro k l hkl
  dsimp only [partitionPoint]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hkl) zero_le

private lemma partitionPoint_nonneg (t : ℝ≥0) (n k : ℕ) : 0 ≤ partitionPoint t n k := zero_le

private lemma partitionPoint_le_top (t : ℝ≥0) (n k : ℕ) (hk : k ≤ n + 1) :
    partitionPoint t n k ≤ t := by
  calc partitionPoint t n k ≤ partitionPoint t n (n + 1) := partitionPoint_monotone t n hk
    _ = t := partitionPoint_top t n

private lemma partitionPoint_mem_Icc (t : ℝ≥0) (n k : ℕ) (hk : k ≤ n + 1) :
    partitionPoint t n k ∈ Set.Icc (0 : ℝ≥0) t :=
  ⟨partitionPoint_nonneg t n k, partitionPoint_le_top t n k hk⟩

private lemma partitionPoint_step_real (t : ℝ≥0) (n k : ℕ) :
    ((partitionPoint t n (k + 1) : ℝ≥0) : ℝ) - ((partitionPoint t n k : ℝ≥0) : ℝ) =
      (t : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  dsimp only [partitionPoint]
  push_cast
  ring

private lemma tendsto_partitionPoint_mesh (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (t : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hN
  have h2 := h1.const_mul (t : ℝ)
  simpa [div_eq_mul_inv] using h2

private noncomputable def spatialMesh {d : ℕ} (t : ℝ≥0) (x : ℝ≥0 → Fin d → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' (⟨0, by simp⟩ : (Finset.range (n + 1)).Nonempty)
    fun k ↦ ‖x (partitionPoint t n (k + 1)) - x (partitionPoint t n k)‖

private lemma spatialMesh_nonneg {d : ℕ} (t : ℝ≥0) (x : ℝ≥0 → Fin d → ℝ) (n : ℕ) :
    0 ≤ spatialMesh t x n := by
  have h := Finset.le_sup' (fun k ↦ ‖x (partitionPoint t n (k + 1)) - x (partitionPoint t n k)‖)
    (Finset.mem_range.2 (Nat.succ_pos n) : (0 : ℕ) ∈ Finset.range (n + 1))
  exact (norm_nonneg _).trans h

private lemma spatialMesh_bound {d : ℕ} (t : ℝ≥0) (x : ℝ≥0 → Fin d → ℝ) (n k : ℕ)
    (hk : k < n + 1) :
    ‖x (partitionPoint t n (k + 1)) - x (partitionPoint t n k)‖ ≤ spatialMesh t x n :=
  Finset.le_sup' (fun k ↦ ‖x (partitionPoint t n (k + 1)) - x (partitionPoint t n k)‖)
    (Finset.mem_range.2 hk)

private lemma tendsto_spatialMesh {d : ℕ} (t : ℝ≥0) (ht : 0 < t) (x : ℝ≥0 → Fin d → ℝ)
    (hcont : Continuous x) :
    Tendsto (spatialMesh t x) atTop (𝓝 0) := by
  have hunif : UniformContinuousOn x (Set.Icc (0 : ℝ≥0) t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 hunif ε hε
  have hτ := tendsto_partitionPoint_mesh (t := t)
  have hev : ∀ᶠ n : ℕ in atTop, (t : ℝ) / ((n + 1 : ℕ) : ℝ) < η := by
    have h := (Metric.tendsto_nhds.1 hτ) η hηpos
    filter_upwards [h] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    have h0 : 0 ≤ (t : ℝ) / ((n + 1 : ℕ) : ℝ) := div_nonneg (by positivity) (by positivity)
    exact (abs_of_nonneg h0).symm ▸ hn
  filter_upwards [hev] with n hn
  have hlt : spatialMesh t x n < ε := by
    refine (Finset.sup'_lt_iff (⟨0, by simp⟩ : (Finset.range (n + 1)).Nonempty)).2 ?_
    intro k hk
    have hklt : k < n + 1 := Finset.mem_range.1 hk
    have hk_le_n : k ≤ n := Nat.lt_succ_iff.1 hklt
    have hx0 : partitionPoint t n k ∈ Set.Icc (0 : ℝ≥0) t :=
      partitionPoint_mem_Icc t n k (Nat.le_succ_of_le hk_le_n)
    have hx1 : partitionPoint t n (k + 1) ∈ Set.Icc (0 : ℝ≥0) t :=
      partitionPoint_mem_Icc t n (k + 1) (Nat.succ_le_succ hk_le_n)
    have hle : ((partitionPoint t n k : ℝ≥0) : ℝ) ≤ ((partitionPoint t n (k + 1) : ℝ≥0) : ℝ) := by
      exact_mod_cast partitionPoint_monotone t n (Nat.le_succ k)
    have hdist_step : dist (partitionPoint t n k) (partitionPoint t n (k + 1)) =
        (t : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 hle)]
      linarith [partitionPoint_step_real t n k]
    have hdist_lt : dist (partitionPoint t n k) (partitionPoint t n (k + 1)) < η := by
      rw [hdist_step]
      exact hn
    have hinc := hη (partitionPoint t n k) hx0 (partitionPoint t n (k + 1)) hx1 hdist_lt
    simpa [dist_eq_norm, norm_sub_rev] using hinc
  have hw_nonneg := spatialMesh_nonneg t x n
  simpa [Real.dist_eq, abs_of_nonneg hw_nonneg] using hlt

private lemma exists_partitionPoint_lt_le (t : ℝ≥0) {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 t)
    (n : ℕ) :
    ∃ k ≤ n, partitionPoint t n k < s ∧ s ≤ partitionPoint t n (k + 1) := by
  let c : ℝ≥0 := t / ((n + 1 : ℕ) : ℝ≥0)
  have htop : ((n + 1 : ℕ) : ℝ≥0) * c = t := by
    dsimp only [c]
    exact mul_div_cancel₀ t (by simp)
  have hspec_n : s ≤ ((n + 1 : ℕ) : ℝ≥0) * c := by
    rw [htop]
    exact hs.2
  have hex : ∃ k : ℕ, s ≤ ((k + 1 : ℕ) : ℝ≥0) * c := ⟨n, hspec_n⟩
  let k : ℕ := Nat.find hex
  have hkspec : s ≤ ((k + 1 : ℕ) : ℝ≥0) * c := Nat.find_spec hex
  have hkle : k ≤ n := Nat.find_min' hex hspec_n
  have hklower : (k : ℝ≥0) * c < s := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0]
      simpa using hs.1
    · have hlt : k - 1 < k := Nat.sub_one_lt hkpos.ne'
      have hnot := Nat.find_min hex hlt
      have hkeq : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
      rw [hkeq] at hnot
      exact lt_of_not_ge hnot
  refine ⟨k, hkle, ?_, ?_⟩
  · simpa [partitionPoint, c] using hklower
  · simpa [partitionPoint, c] using hkspec

private lemma indicator_partitionPoint_sum_eq (t : ℝ≥0) (n : ℕ) {s : ℝ≥0} {k : ℕ}
    (hk : k ≤ n) (hks : partitionPoint t n k < s) (hsk : s ≤ partitionPoint t n (k + 1))
    (c : ℕ → ℝ) :
    ∑ j ∈ Finset.range (n + 1),
      c j * (Set.Ioc (partitionPoint t n j) (partitionPoint t n (j + 1))).indicator (fun _ ↦ (1 : ℝ)) s =
      c k := by
  rw [Finset.sum_eq_single k]
  · simp only [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨hks, hsk⟩), mul_one]
  · intro j hj hjk
    have hnot : s ∉ Set.Ioc (partitionPoint t n j) (partitionPoint t n (j + 1)) := by
      intro hmem
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle : j + 1 ≤ k := Nat.succ_le_iff.2 hlt
        have hle' : partitionPoint t n (j + 1) ≤ partitionPoint t n k :=
          partitionPoint_monotone t n hle
        exact (not_lt_of_ge (hmem.2.trans hle')) hks
      · have hle : k + 1 ≤ j := Nat.succ_le_iff.2 hgt
        have hle' : partitionPoint t n (k + 1) ≤ partitionPoint t n j :=
          partitionPoint_monotone t n hle
        exact (not_lt_of_ge (hsk.trans hle')) hmem.1
    simp [Set.indicator_of_notMem hnot]
  · intro hnot
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hnot

private lemma indicator_partitionPoint_eq_zero (t : ℝ≥0) {s : ℝ≥0}
    (hs : s ∉ Set.Ioc 0 t) (n j : ℕ) (hj : j ≤ n) :
    (Set.Ioc (partitionPoint t n j) (partitionPoint t n (j + 1))).indicator (fun _ ↦ (1 : ℝ)) s = 0 := by
  rw [Set.indicator_of_notMem]
  intro hmem
  exact hs ⟨lt_of_le_of_lt (partitionPoint_nonneg t n j) hmem.1,
    le_trans hmem.2 (partitionPoint_le_top t n (j + 1) (Nat.succ_le_of_lt (Nat.lt_succ_of_le hj)))⟩

private lemma tendsto_partitionPoint_of_mem (t : ℝ≥0)
    {s : ℝ≥0} {k : ℕ → ℕ} (hk : ∀ n, partitionPoint t n (k n) < s ∧
      s ≤ partitionPoint t n (k n + 1)) :
    Tendsto (fun n ↦ partitionPoint t n (k n)) atTop (𝓝 s) := by
  have hreal : Tendsto (fun n ↦ ((partitionPoint t n (k n) : ℝ≥0) : ℝ)) atTop (𝓝 (s : ℝ)) := by
    have hle : ∀ n, ((partitionPoint t n (k n) : ℝ≥0) : ℝ) ≤ (s : ℝ) := fun n ↦ by
      exact_mod_cast (hk n).1.le
    have hgap : ∀ n, (s : ℝ) - ((partitionPoint t n (k n) : ℝ≥0) : ℝ) ≤
        (t : ℝ) / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
      have hup : (s : ℝ) ≤ ((partitionPoint t n (k n + 1) : ℝ≥0) : ℝ) := by
        exact_mod_cast (hk n).2
      calc (s : ℝ) - ((partitionPoint t n (k n) : ℝ≥0) : ℝ)
          ≤ ((partitionPoint t n (k n + 1) : ℝ≥0) : ℝ) -
              ((partitionPoint t n (k n) : ℝ≥0) : ℝ) := by linarith
        _ = (t : ℝ) / ((n + 1 : ℕ) : ℝ) := partitionPoint_step_real t n (k n)
    have hlow : Tendsto (fun n : ℕ ↦ (s : ℝ) - (t : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (s : ℝ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_partitionPoint_mesh t)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n ↦ by linarith [hgap n]) (fun n ↦ hle n)
  exact NNReal.tendsto_coe.1 hreal

private lemma pathIntegral_indicator_Ioc_coe {y : ℝ≥0 → ℝ} (hy : LocallyBoundedVariationOn y Set.univ)
    (hrc : IsRightContinuous y) {a b t : ℝ≥0} (hab : a ≤ b) (hbt : b ≤ t) :
    pathIntegral ((Set.Ioc a b).indicator fun _ ↦ (1 : ℝ)) y t = y b - y a := by
  have h := pathIntegral_indicator_Ioc hy hrc (a := (a : WithTop ℝ≥0)) (b := (b : WithTop ℝ≥0))
    (WithTop.coe_le_coe.2 hab) t
  have hset : {s : ℝ≥0 | (a : WithTop ℝ≥0) < ↑s ∧ ↑s ≤ (b : WithTop ℝ≥0)} = Set.Ioc a b := by
    ext s
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨WithTop.coe_lt_coe.1 h1, WithTop.coe_le_coe.1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨WithTop.coe_lt_coe.2 h1, WithTop.coe_le_coe.2 h2⟩
  have hminb : (min (t : WithTop ℝ≥0) (b : WithTop ℝ≥0)).untopA = b := by
    rw [min_eq_right (WithTop.coe_le_coe.2 hbt), WithTop.untopA, WithTop.untopD_coe]
  have hmina : (min (t : WithTop ℝ≥0) (a : WithTop ℝ≥0)).untopA = a := by
    rw [min_eq_right (WithTop.coe_le_coe.2 (hab.trans hbt)), WithTop.untopA, WithTop.untopD_coe]
  rw [← hset, h, hminb, hmina]

private lemma integrableOn_const_mul_indicator_Ioc {y : ℝ≥0 → ℝ}
    (hy : LocallyBoundedVariationOn y Set.univ) (hrc : IsRightContinuous y)
    {a b t : ℝ≥0} (c : ℝ) :
    IntegrableOn (fun s ↦ c * (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) s) (Set.Ioc 0 t)
      (pathVariationMeasure y) := by
  refine IntegrableOn.of_bound (pathVariationMeasure_Ioc_lt_top hy hrc t) ?_ |c| ?_
  · exact (measurable_const.mul (measurable_const.indicator measurableSet_Ioc)).aestronglyMeasurable
  · filter_upwards with s
    by_cases hs : s ∈ Set.Ioc a b <;> simp [Set.indicator, hs]

private lemma pathIntegral_step_sum {y : ℝ≥0 → ℝ} (hy : LocallyBoundedVariationOn y Set.univ)
    (hrc : IsRightContinuous y) (t : ℝ≥0) (n : ℕ) (c : ℕ → ℝ)
    (q : ℕ → ℝ≥0)
    (hmono : Monotone q) (hle : ∀ k ≤ n + 1, q k ≤ t) :
    pathIntegral (fun s ↦ ∑ k ∈ Finset.range (n + 1),
        c k * (Set.Ioc (q k) (q (k + 1))).indicator (fun _ ↦ (1 : ℝ)) s) y t =
      ∑ k ∈ Finset.range (n + 1), c k * (y (q (k + 1)) - y (q k)) := by
  rw [pathIntegral_finset_sum (Finset.range (n + 1)) hy hrc
    (fun k _ ↦ integrableOn_const_mul_indicator_Ioc hy hrc (c k))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [pathIntegral_const_mul, pathIntegral_indicator_Ioc_coe hy hrc
    (hmono (Nat.le_succ k)) (hle (k + 1) (Nat.succ_le_of_lt (Nat.lt_succ_of_le hk')))]

private lemma exists_oscillation_weight {d : ℕ} {x : ℝ≥0 → Fin d → ℝ} (hcont : Continuous x)
    {t : ℝ≥0} (ht : 0 < t) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ B : Set (Fin d → ℝ), IsCompact B ∧ Convex ℝ B ∧ (∀ s ∈ Set.Icc (0 : ℝ≥0) t, x s ∈ B) ∧
      ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧ Tendsto w atTop (𝓝 0) ∧
        ∀ n, ∀ y ∈ B, ∀ z ∈ B, dist y z ≤ spatialMesh t x n → ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ w n := by
  have hScomp : IsCompact (x '' Set.Icc (0 : ℝ≥0) t) := isCompact_Icc.image hcont
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).1 hScomp.isBounded
  let B : Set (Fin d → ℝ) := Metric.closedBall 0 R
  have hBcomp : IsCompact B := isCompact_closedBall 0 R
  have hBconv : Convex ℝ B := convex_closedBall 0 R
  have hxB : ∀ s ∈ Set.Icc (0 : ℝ≥0) t, x s ∈ B := by
    intro s hs
    exact hR ⟨s, hs, rfl⟩
  let F : ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ := fun p ↦
    ‖fderiv ℝ f p.1 - fderiv ℝ f p.2‖
  have hFcont : Continuous F := by
    have h1 : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fderiv ℝ f p.1 :=
      (hf.continuous_fderiv (by simp)).comp continuous_fst
    have h2 : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ fderiv ℝ f p.2 :=
      (hf.continuous_fderiv (by simp)).comp continuous_snd
    exact (h1.sub h2).norm
  let C : ℕ → Set ((Fin d → ℝ) × (Fin d → ℝ)) := fun n ↦
    {p | p.1 ∈ B ∧ p.2 ∈ B ∧ dist p.1 p.2 ≤ spatialMesh t x n}
  have hCcomp : ∀ n, IsCompact (C n) := by
    intro n
    have hprod : IsCompact (B ×ˢ B) := hBcomp.prod hBcomp
    have hclosed : IsClosed {p : (Fin d → ℝ) × (Fin d → ℝ) |
        dist p.1 p.2 ≤ spatialMesh t x n} :=
      isClosed_Iic.preimage (continuous_fst.dist continuous_snd)
    have hCeq : C n = (B ×ˢ B) ∩ {p : (Fin d → ℝ) × (Fin d → ℝ) |
        dist p.1 p.2 ≤ spatialMesh t x n} := by
      ext p
      simp [C, and_assoc]
    rw [hCeq]
    exact hprod.inter_right hclosed
  let D : ℕ → Set ℝ := fun n ↦ F '' C n
  have hDcomp : ∀ n, IsCompact (D n) := fun n ↦ (hCcomp n).image hFcont
  have hDne : ∀ n, (D n).Nonempty := by
    intro n
    have hx0B : x 0 ∈ B := hxB 0 ⟨le_rfl, zero_le⟩
    have hp0 : (x 0, x 0) ∈ C n := by
      refine ⟨hx0B, hx0B, ?_⟩
      simpa [dist_self] using spatialMesh_nonneg t x n
    exact ⟨F (x 0, x 0), ⟨(x 0, x 0), hp0, rfl⟩⟩
  let w : ℕ → ℝ := fun n ↦ sSup (D n)
  have hw_nonneg : ∀ n, 0 ≤ w n := by
    intro n
    have hx0B : x 0 ∈ B := hxB 0 ⟨le_rfl, zero_le⟩
    have hp0 : (x 0, x 0) ∈ C n := by
      refine ⟨hx0B, hx0B, ?_⟩
      simpa [dist_self] using spatialMesh_nonneg t x n
    have hmem : F (x 0, x 0) ∈ D n := ⟨(x 0, x 0), hp0, rfl⟩
    have h00 : F (x 0, x 0) = 0 := by simp [F]
    rw [← h00]
    exact le_csSup (hDcomp n).bddAbove hmem
  have hw_bound : ∀ n, ∀ y ∈ B, ∀ z ∈ B,
      dist y z ≤ spatialMesh t x n → ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ w n := by
    intro n y hy z hz hdist
    have hmem : F (y, z) ∈ D n := ⟨(y, z), ⟨hy, hz, hdist⟩, rfl⟩
    exact le_csSup (hDcomp n).bddAbove hmem
  have hw_lim : Tendsto w atTop (𝓝 0) := by
    have hunif : UniformContinuousOn (fderiv ℝ f) B :=
      hBcomp.uniformContinuousOn_of_continuous (hf.continuous_fderiv (by simp)).continuousOn
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 hunif (ε / 2) (by positivity)
    have hsp := tendsto_spatialMesh t ht x hcont
    have hev : ∀ᶠ n : ℕ in atTop, spatialMesh t x n < η := by
      have h := (Metric.tendsto_nhds.1 hsp) η hηpos
      filter_upwards [h] with n hn
      rw [Real.dist_eq, sub_zero] at hn
      exact (abs_of_nonneg (spatialMesh_nonneg t x n)).symm ▸ hn
    filter_upwards [hev] with n hn
    have hle : w n ≤ ε / 2 := by
      refine csSup_le (hDne n) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hdist_lt : dist p.1 p.2 < η := lt_of_le_of_lt hp.2.2 hn
      have hbound : dist (fderiv ℝ f p.1) (fderiv ℝ f p.2) < ε / 2 :=
        hη p.1 hp.1 p.2 hp.2.1 hdist_lt
      dsimp only [F]
      rw [← dist_eq_norm]
      exact hbound.le
    have hw0 := hw_nonneg n
    simpa [Real.dist_eq, abs_of_nonneg hw0] using lt_of_le_of_lt hle (by linarith : ε / 2 < ε)
  exact ⟨B, hBcomp, hBconv, hxB, w, hw_nonneg, hw_lim, hw_bound⟩

/-- Variant of [kallenberg2021], Theorem 18.18, for ordinary Stieltjes integrals: If `x` is a
continuous path whose coordinates have locally finite variation and `f` is of class `C¹`, then
`f (x_t) = f (x_0) + ∑_i ∫_0^t ∂_i f (x) dx^i`. -/
theorem comp_eq_add_sum_pathIntegral {d : ℕ} {x : ℝ≥0 → Fin d → ℝ} (hcont : Continuous x)
    (hx : ∀ i, LocallyBoundedVariationOn (fun t ↦ x t i) Set.univ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (t : ℝ≥0) :
    f (x t) = f (x 0) + ∑ i, pathIntegral (fun s ↦ partialDeriv i f (x s)) (fun s ↦ x s i) t := by
  by_cases ht0 : t = 0
  · subst t
    simp
  · have ht : 0 < t := pos_iff_ne_zero.2 ht0
    have hcont_i : ∀ i : Fin d, Continuous (fun s ↦ x s i) :=
      fun i ↦ (continuous_apply i).comp hcont
    have hrc_i : ∀ i : Fin d, IsRightContinuous (fun s ↦ x s i) :=
      fun i ↦ (hcont_i i).isRightContinuous
    have hpartial_cont : ∀ i : Fin d, Continuous (partialDeriv i f) := by
      intro i
      change Continuous fun y : Fin d → ℝ ↦ (fderiv ℝ f y) (Pi.single i 1)
      exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDiff : ∀ y : Fin d → ℝ, DifferentiableAt ℝ f y :=
      fun y ↦ hf.differentiable (by simp) y
    obtain ⟨B, hBcomp, hBconv, hxB, w, hw_nonneg, hw_lim, hw_bound⟩ :=
      exists_oscillation_weight hcont ht hf
    have hM : ∀ i : Fin d, ∃ Mi : ℝ, 0 ≤ Mi ∧
        ∀ s ∈ Set.Icc (0 : ℝ≥0) t, |partialDeriv i f (x s)| ≤ Mi := by
      intro i
      have hc : Continuous fun s : ℝ≥0 ↦ partialDeriv i f (x s) := (hpartial_cont i).comp hcont
      obtain ⟨Mi, hMi⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
      refine ⟨Mi, ?_, ?_⟩
      · have h0mem : (0 : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) t := ⟨le_rfl, zero_le⟩
        have h := hMi 0 h0mem
        simpa [Real.norm_eq_abs] using (norm_nonneg (partialDeriv i f (x 0))).trans h
      · intro s hs
        simpa [Real.norm_eq_abs] using hMi s hs
    choose M hM0 hMb using hM
    let φ : ℕ → Fin d → ℝ≥0 → ℝ := fun n i s ↦
      ∑ k ∈ Finset.range (n + 1),
        partialDeriv i f (x (partitionPoint t n k)) *
          (Set.Ioc (partitionPoint t n k) (partitionPoint t n (k + 1))).indicator (fun _ ↦ (1 : ℝ)) s
    let rem : ℕ → ℕ → ℝ := fun n k ↦
      f (x (partitionPoint t n (k + 1))) - f (x (partitionPoint t n k)) -
        ∑ i, partialDeriv i f (x (partitionPoint t n k)) *
          (x (partitionPoint t n (k + 1)) i - x (partitionPoint t n k) i)
    let R : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), rem n k
    have htel : ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1),
            (f (x (partitionPoint t n (k + 1))) - f (x (partitionPoint t n k))) =
          f (x t) - f (x 0) := by
      intro n
      have h := Finset.sum_range_sub (fun k ↦ f (x (partitionPoint t n k))) (n + 1)
      simpa [partitionPoint_top t n, partitionPoint_zero t n] using h
    have hpath_sum : ∀ n : ℕ, ∀ i : Fin d,
        pathIntegral (φ n i) (fun s ↦ x s i) t =
          ∑ k ∈ Finset.range (n + 1),
            partialDeriv i f (x (partitionPoint t n k)) *
              (x (partitionPoint t n (k + 1)) i - x (partitionPoint t n k) i) := by
      intro n i
      have h := pathIntegral_step_sum (hx i) (hrc_i i) t n
        (fun k ↦ partialDeriv i f (x (partitionPoint t n k))) (partitionPoint t n)
        (partitionPoint_monotone t n) (fun k hk ↦ partitionPoint_le_top t n k hk)
      simpa only [φ] using h
    have hrem_bound : ∀ n k : ℕ, k < n + 1 →
        ‖rem n k‖ ≤ w n * ‖x (partitionPoint t n (k + 1)) - x (partitionPoint t n k)‖ := by
      intro n k hk
      have hk_le_n : k ≤ n := Nat.lt_succ_iff.1 hk
      let a : Fin d → ℝ := x (partitionPoint t n k)
      let b : Fin d → ℝ := x (partitionPoint t n (k + 1))
      have haB : a ∈ B :=
        hxB (partitionPoint t n k) (partitionPoint_mem_Icc t n k (Nat.le_succ_of_le hk_le_n))
      have hbB : b ∈ B :=
        hxB (partitionPoint t n (k + 1))
          (partitionPoint_mem_Icc t n (k + 1) (Nat.succ_le_succ hk_le_n))
      have hbound_seg : ∀ y ∈ segment ℝ a b, ‖fderiv ℝ f y - fderiv ℝ f a‖ ≤ w n := by
        intro y hy
        have hyB : y ∈ B := hBconv.segment_subset haB hbB hy
        have hya : ‖y - a‖ ≤ spatialMesh t x n := by
          rw [segment_eq_image'] at hy
          obtain ⟨θ, hθ, rfl⟩ := hy
          have hsub : (a + θ • (b - a)) - a = θ • (b - a) := by abel
          have hθabs : |θ| ≤ 1 := abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩
          rw [hsub, norm_smul, Real.norm_eq_abs]
          calc |θ| * ‖b - a‖ ≤ 1 * ‖b - a‖ :=
                mul_le_mul_of_nonneg_right hθabs (norm_nonneg _)
            _ = ‖b - a‖ := one_mul _
            _ ≤ spatialMesh t x n := spatialMesh_bound t x n k hk
        have hdist : dist y a ≤ spatialMesh t x n := by
          simpa [dist_eq_norm] using hya
        exact hw_bound n y hyB a haB hdist
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le' (f := f) (s := segment ℝ a b)
        (φ := fderiv ℝ f a) (C := w n) (x := a) (y := b)
        (fun y _ ↦ hDiff y) hbound_seg (convex_segment a b)
        (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
      have hfd : fderiv ℝ f a (b - a) =
          ∑ i, partialDeriv i f (x (partitionPoint t n k)) *
            (x (partitionPoint t n (k + 1)) i - x (partitionPoint t n k) i) := by
        rw [fderiv_eq_sum_partialDeriv a (b - a)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [a, b]
        simp only [Pi.sub_apply, mul_comm]
      simpa [rem, hfd, a, b] using hmv
    let V : ℝ := ∑ i : Fin d, pathVariation (fun s ↦ x s i) t
    have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ pathVariation_nonneg _ t
    have hsum_norm_le : ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1),
            ‖x (partitionPoint t n (k + 1)) - x (partitionPoint t n k)‖ ≤ V := by
      intro n
      have hpi : ∀ k : ℕ,
          ‖x (partitionPoint t n (k + 1)) - x (partitionPoint t n k)‖ ≤
            ∑ i : Fin d, |x (partitionPoint t n (k + 1)) i - x (partitionPoint t n k) i| := by
        intro k
        have hnonneg : 0 ≤ ∑ i : Fin d,
            |x (partitionPoint t n (k + 1)) i - x (partitionPoint t n k) i| :=
          Finset.sum_nonneg fun i _ ↦ abs_nonneg _
        refine (pi_norm_le_iff_of_nonneg hnonneg).2 fun i ↦ ?_
        calc ‖x (partitionPoint t n (k + 1)) i - x (partitionPoint t n k) i‖
            = |x (partitionPoint t n (k + 1)) i - x (partitionPoint t n k) i| :=
              Real.norm_eq_abs _
          _ ≤ ∑ j : Fin d,
                |x (partitionPoint t n (k + 1)) j - x (partitionPoint t n k) j| :=
              Finset.single_le_sum
                (f := fun j : Fin d ↦
                  |x (partitionPoint t n (k + 1)) j - x (partitionPoint t n k) j|)
                (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      calc
        ∑ k ∈ Finset.range (n + 1),
            ‖x (partitionPoint t n (k + 1)) - x (partitionPoint t n k)‖
          ≤ ∑ k ∈ Finset.range (n + 1),
              ∑ i : Fin d,
                |x (partitionPoint t n (k + 1)) i - x (partitionPoint t n k) i| :=
              Finset.sum_le_sum fun k _ ↦ hpi k
        _ = ∑ i : Fin d, ∑ k ∈ Finset.range (n + 1),
              |x (partitionPoint t n (k + 1)) i - x (partitionPoint t n k) i| := by
              rw [Finset.sum_comm]
        _ ≤ ∑ i : Fin d, ∑ k ∈ Finset.range (n + 1),
              (pathVariation (fun s ↦ x s i) (partitionPoint t n (k + 1)) -
                pathVariation (fun s ↦ x s i) (partitionPoint t n k)) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
              exact abs_sub_le_pathVariation_sub (hx i) (partitionPoint_monotone t n (Nat.le_succ k))
        _ = ∑ i : Fin d, pathVariation (fun s ↦ x s i) t := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have htel_i := Finset.sum_range_sub
                (fun k ↦ pathVariation (fun s ↦ x s i) (partitionPoint t n k)) (n + 1)
              simpa [partitionPoint_top t n, partitionPoint_zero t n] using htel_i
    have hR_bound : ∀ n : ℕ, ‖R n‖ ≤ w n * V := by
      intro n
      calc
        ‖R n‖ = ‖∑ k ∈ Finset.range (n + 1), rem n k‖ := rfl
        _ ≤ ∑ k ∈ Finset.range (n + 1), ‖rem n k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1),
              w n * ‖x (partitionPoint t n (k + 1)) - x (partitionPoint t n k)‖ :=
              Finset.sum_le_sum fun k hk ↦ hrem_bound n k (Finset.mem_range.1 hk)
        _ = w n * ∑ k ∈ Finset.range (n + 1),
              ‖x (partitionPoint t n (k + 1)) - x (partitionPoint t n k)‖ :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ w n * V := mul_le_mul_of_nonneg_left (hsum_norm_le n) (hw_nonneg n)
    have hR_lim : Tendsto R atTop (𝓝 0) := by
      have hnorm_lim : Tendsto (fun n ↦ ‖R n‖) atTop (𝓝 0) := by
        have hzero : Tendsto (fun n : ℕ ↦ w n * V) atTop (𝓝 0) := by
          simpa using hw_lim.mul_const V
        exact squeeze_zero (fun n ↦ norm_nonneg (R n)) hR_bound hzero
      exact tendsto_zero_iff_norm_tendsto_zero.2 hnorm_lim
    have hφ_meas : ∀ n i, Measurable (φ n i) := by
      intro n i
      dsimp only [φ]
      refine Finset.measurable_sum _ fun k _ ↦ ?_
      exact measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
    have hφ_bound : ∀ n i, ∀ s : ℝ≥0, |φ n i s| ≤ M i := by
      intro n i s
      by_cases hs : s ∈ Set.Ioc 0 t
      · obtain ⟨k, hk_le, hks, hsk⟩ := exists_partitionPoint_lt_le t hs n
        have heq : φ n i s = partialDeriv i f (x (partitionPoint t n k)) := by
          dsimp only [φ]
          exact indicator_partitionPoint_sum_eq t n hk_le hks hsk
            (fun j ↦ partialDeriv i f (x (partitionPoint t n j)))
        rw [heq]
        exact hMb i (partitionPoint t n k)
          (partitionPoint_mem_Icc t n k (Nat.le_succ_of_le hk_le))
      · have hzero : φ n i s = 0 := by
          dsimp only [φ]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjle : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hind := indicator_partitionPoint_eq_zero t hs n j hjle
          simp [hind]
        rw [hzero, abs_zero]
        exact hM0 i
    have hφ_tend : ∀ i s, s ∈ Set.Ioc 0 t →
        Tendsto (fun n ↦ φ n i s) atTop (𝓝 (partialDeriv i f (x s))) := by
      intro i s hs
      let k : ℕ → ℕ := fun n ↦ Classical.choose (exists_partitionPoint_lt_le t hs n)
      have hk_spec : ∀ n, k n ≤ n ∧ partitionPoint t n (k n) < s ∧
          s ≤ partitionPoint t n (k n + 1) :=
        fun n ↦ Classical.choose_spec (exists_partitionPoint_lt_le t hs n)
      have hφ_eq : ∀ n, φ n i s = partialDeriv i f (x (partitionPoint t n (k n))) := by
        intro n
        dsimp only [φ]
        exact indicator_partitionPoint_sum_eq t n (hk_spec n).1 (hk_spec n).2.1 (hk_spec n).2.2
          (fun j ↦ partialDeriv i f (x (partitionPoint t n j)))
      have hq_tend : Tendsto (fun n ↦ partitionPoint t n (k n)) atTop (𝓝 s) :=
        tendsto_partitionPoint_of_mem t (fun n ↦ ⟨(hk_spec n).2.1, (hk_spec n).2.2⟩)
      have hcont_pt : Tendsto (fun n ↦ partialDeriv i f (x (partitionPoint t n (k n)))) atTop
          (𝓝 (partialDeriv i f (x s))) :=
        (((hpartial_cont i).comp hcont).tendsto s).comp hq_tend
      exact Tendsto.congr' (Eventually.of_forall fun n ↦ (hφ_eq n).symm) hcont_pt
    have hconv : ∀ i : Fin d,
        Tendsto (fun n ↦ pathIntegral (φ n i) (fun s ↦ x s i) t) atTop
          (𝓝 (pathIntegral (fun s ↦ partialDeriv i f (x s)) (fun s ↦ x s i) t)) := by
      intro i
      have hdom := tendsto_pathIntegral_of_dominated (hx i) (hrc_i i)
        (v := fun n ↦ φ n i) (g := fun _ ↦ M i)
        (w := fun s ↦ partialDeriv i f (x s)) (t := t)
        (fun n ↦ (hφ_meas n i).aestronglyMeasurable)
        (integrableOn_const (μ := pathVariationMeasure (fun s ↦ x s i)) (s := Set.Ioc 0 t)
          (C := M i) (ne_of_lt (pathVariationMeasure_Ioc_lt_top (hx i) (hrc_i i) t))
          (by simp))
        (fun n ↦ Eventually.of_forall fun s ↦ hφ_bound n i s)
        (by
          rw [ae_restrict_iff' measurableSet_Ioc]
          exact Eventually.of_forall fun s hs ↦ hφ_tend i s hs)
      exact hdom.2 t le_rfl
    have hdecomp : ∀ n : ℕ,
        f (x t) - f (x 0) =
          (∑ i : Fin d, pathIntegral (φ n i) (fun s ↦ x s i) t) + R n := by
      intro n
      rw [← htel n]
      calc
        ∑ k ∈ Finset.range (n + 1),
            (f (x (partitionPoint t n (k + 1))) - f (x (partitionPoint t n k)))
          = ∑ k ∈ Finset.range (n + 1),
              ((∑ i : Fin d, partialDeriv i f (x (partitionPoint t n k)) *
                  (x (partitionPoint t n (k + 1)) i - x (partitionPoint t n k) i)) +
                rem n k) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [rem]
              ring
        _ = (∑ k ∈ Finset.range (n + 1),
              ∑ i : Fin d, partialDeriv i f (x (partitionPoint t n k)) *
                (x (partitionPoint t n (k + 1)) i - x (partitionPoint t n k) i)) + R n := by
              rw [Finset.sum_add_distrib]
        _ = (∑ i : Fin d, ∑ k ∈ Finset.range (n + 1),
              partialDeriv i f (x (partitionPoint t n k)) *
                (x (partitionPoint t n (k + 1)) i - x (partitionPoint t n k) i)) + R n := by
              rw [Finset.sum_comm]
        _ = (∑ i : Fin d, pathIntegral (φ n i) (fun s ↦ x s i) t) + R n := by
              congr 1
              exact Finset.sum_congr rfl fun i _ ↦ (hpath_sum n i).symm
    let S : ℝ := ∑ i : Fin d,
      pathIntegral (fun s ↦ partialDeriv i f (x s)) (fun s ↦ x s i) t
    have hS_conv : Tendsto (fun n ↦ ∑ i : Fin d, pathIntegral (φ n i) (fun s ↦ x s i) t)
        atTop (𝓝 S) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ hconv i
    have hlim0 : Tendsto (fun n ↦
        ((∑ i : Fin d, pathIntegral (φ n i) (fun s ↦ x s i) t) - S) + R n) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦
          (∑ i : Fin d, pathIntegral (φ n i) (fun s ↦ x s i) t) - S) atTop (𝓝 0) := by
        have := hS_conv.sub (tendsto_const_nhds (x := S))
        simpa using this
      simpa using hsub.add hR_lim
    have hconst : Tendsto (fun n ↦
        ((∑ i : Fin d, pathIntegral (φ n i) (fun s ↦ x s i) t) - S) + R n) atTop
        (𝓝 (f (x t) - f (x 0) - S)) := by
      have heq : (fun n : ℕ ↦
          ((∑ i : Fin d, pathIntegral (φ n i) (fun s ↦ x s i) t) - S) + R n) =
          fun _ : ℕ ↦ f (x t) - f (x 0) - S := by
        funext n
        linarith [hdecomp n]
      rw [heq]
      exact tendsto_const_nhds
    have hzero : f (x t) - f (x 0) - S = 0 := tendsto_nhds_unique hconst hlim0
    dsimp only [S] at hzero
    linarith

private lemma partialDeriv_exp_mul_fin_one (n : ℝ) (y : Fin 1 → ℝ) :
    partialDeriv 0 (fun y : Fin 1 → ℝ ↦ Real.exp (n * y 0)) y = n * Real.exp (n * y 0) := by
  have hlin : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hg : HasDerivAt (fun x : ℝ ↦ Real.exp (n * x)) (n * Real.exp (n * y 0)) (y 0) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ n * x) n (y 0) := by
      simpa using (hasDerivAt_id (y 0)).const_mul n
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (n * x)) (Real.exp (n * y 0) * n) (y 0) :=
      (Real.hasDerivAt_exp (n * y 0)).comp (y 0) h1
    simpa [mul_comm] using h2
  have hcomp := HasDerivAt.comp_hasFDerivAt y hg hlin
  have hcomp' : HasFDerivAt (fun y : Fin 1 → ℝ ↦ Real.exp (n * y 0))
      ((n * Real.exp (n * y 0)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) y := by
    simpa [Function.comp_def] using hcomp
  rw [partialDeriv, hcomp'.fderiv]
  simp [ContinuousLinearMap.proj]

private lemma integrableOn_exp_mul_pathMeasure {a : ℝ≥0 → ℝ} (ha : Continuous a) (hmono : Monotone a)
    (n : ℝ) {t : ℝ≥0} :
    IntegrableOn (fun s : ℝ≥0 ↦ n * Real.exp (n * a s)) (Set.Ioc 0 t) (pathMeasure a) := by
  have hcont : Continuous (fun s : ℝ≥0 ↦ n * Real.exp (n * a s)) := by fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine IntegrableOn.of_bound (pathMeasure_lt_top hmono ha.isRightContinuous t)
    hcont.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun s hs ↦ hC s ⟨hs.1.le, hs.2⟩

/-- Auxiliary form of [kallenberg2021], Theorem 18.18, for `exp (n a)` along a continuous
nondecreasing path `a`: The Lebesgue–Stieltjes integral of `n exp (n a)` over `(r, t]` is the
increment of `exp (n a)`. -/
theorem integral_exp_mul_pathMeasure {a : ℝ≥0 → ℝ} (ha : Continuous a) (hmono : Monotone a)
    (n : ℝ) (_hn : 0 < n) {r t : ℝ≥0} (hrt : r ≤ t) :
    ∫ s in Set.Ioc r t, n * Real.exp (n * a s) ∂pathMeasure a =
      Real.exp (n * a t) - Real.exp (n * a r) := by
  let x1 : ℝ≥0 → Fin 1 → ℝ := fun s _ ↦ a s
  let F : (Fin 1 → ℝ) → ℝ := fun y ↦ Real.exp (n * y 0)
  have hcont1 : Continuous x1 := by
    refine continuous_pi fun i ↦ ?_
    exact ha
  have hd : ∀ i : Fin 1, LocallyBoundedVariationOn (fun s ↦ x1 s i) Set.univ := by
    intro i
    have hfun : (fun s ↦ x1 s i) = a := by funext s; rfl
    rw [hfun]
    exact locallyBoundedVariationOn_of_monotone hmono
  have hFdiff : ContDiff ℝ 1 F := by
    have hlin : ContDiff ℝ 1 (fun y : Fin 1 → ℝ ↦ n * y 0) := by
      simpa using (contDiff_const (c := n)).mul (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)
    exact Real.contDiff_exp.comp hlin
  let v : ℝ≥0 → ℝ := fun s ↦ n * Real.exp (n * a s)
  have hmain_r := comp_eq_add_sum_pathIntegral hcont1 hd hFdiff r
  have hmain_r' : Real.exp (n * a r) =
      Real.exp (n * a 0) + pathIntegral v a r := by
    simpa [x1, F, v, Fin.sum_univ_one, partialDeriv_exp_mul_fin_one] using hmain_r
  have hmain_t := comp_eq_add_sum_pathIntegral hcont1 hd hFdiff t
  have hmain_t' : Real.exp (n * a t) =
      Real.exp (n * a 0) + pathIntegral v a t := by
    simpa [x1, F, v, Fin.sum_univ_one, partialDeriv_exp_mul_fin_one] using hmain_t
  have hspec := pathIntegral_spec (locallyBoundedVariationOn_of_monotone hmono) ha.isRightContinuous
  have hpi_t : pathIntegral v a t = ∫ s in Set.Ioc 0 t, v s ∂pathMeasure a :=
    (hspec.2.2.2 hmono).2 v t
  have hpi_r : pathIntegral v a r = ∫ s in Set.Ioc 0 r, v s ∂pathMeasure a :=
    (hspec.2.2.2 hmono).2 v r
  have hInt_t : IntegrableOn v (Set.Ioc 0 t) (pathMeasure a) :=
    integrableOn_exp_mul_pathMeasure ha hmono n
  have hInt_r : IntegrableOn v (Set.Ioc 0 r) (pathMeasure a) :=
    hInt_t.mono_set (Set.Ioc_subset_Ioc_right hrt)
  have hInt_rt : IntegrableOn v (Set.Ioc r t) (pathMeasure a) :=
    hInt_t.mono_set (Set.Ioc_subset_Ioc_left zero_le)
  have hunion : ∫ s in Set.Ioc 0 t, v s ∂pathMeasure a =
      (∫ s in Set.Ioc 0 r, v s ∂pathMeasure a) +
        ∫ s in Set.Ioc r t, v s ∂pathMeasure a := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ r) hrt]
    have hdisj : Disjoint (Set.Ioc 0 r) (Set.Ioc r t) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact not_lt_of_ge hx1.2 hx2.1
    exact setIntegral_union hdisj measurableSet_Ioc hInt_r hInt_rt
  rw [hpi_t] at hmain_t'
  rw [hpi_r] at hmain_r'
  dsimp only [v] at hmain_r' hmain_t' hunion
  linarith

/-- Auxiliary `∫⁻` form of the substitution rule for `exp (n a)`: For a continuous nondecreasing
path `a`, `0 < n`, and `r ≤ t`, the lower Lebesgue integral of `ENNReal.ofReal (n * exp (n * a))`
over `(r, t]` is `ENNReal.ofReal` of the increment of `exp (n a)`. -/
theorem lintegral_exp_mul_pathMeasure {a : ℝ≥0 → ℝ} (ha : Continuous a) (hmono : Monotone a)
    (n : ℝ) (hn : 0 < n) {r t : ℝ≥0} (hrt : r ≤ t) :
    ∫⁻ s in Set.Ioc r t, ENNReal.ofReal (n * Real.exp (n * a s)) ∂pathMeasure a =
      ENNReal.ofReal (Real.exp (n * a t) - Real.exp (n * a r)) := by
  let v : ℝ≥0 → ℝ := fun s ↦ n * Real.exp (n * a s)
  have hInt_t : IntegrableOn v (Set.Ioc 0 t) (pathMeasure a) :=
    integrableOn_exp_mul_pathMeasure ha hmono n
  have hInt_rt : IntegrableOn v (Set.Ioc r t) (pathMeasure a) :=
    hInt_t.mono_set (Set.Ioc_subset_Ioc_left zero_le)
  have hnonneg : 0 ≤ᵐ[(pathMeasure a).restrict (Set.Ioc r t)] v :=
    ae_of_all _ fun s ↦ mul_nonneg hn.le (Real.exp_pos _).le
  have hlin := ofReal_integral_eq_lintegral_ofReal hInt_rt hnonneg
  have hint := integral_exp_mul_pathMeasure ha hmono n hn hrt
  dsimp only [v] at hlin hint
  rw [hint] at hlin
  exact hlin.symm

end Kallenberg.Internal.StochasticCalculus
