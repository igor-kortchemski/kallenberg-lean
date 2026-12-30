/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BackwardClock
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results: A coefficient singular everywhere

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.DriftlessEquations`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace VacuousLaw

private noncomputable def ratIndex : ℕ ≃ ℚ × ℕ :=
  (Denumerable.eqv (ℚ × ℕ)).symm

private noncomputable def center (n : ℕ) : ℝ :=
  ((ratIndex n).1 : ℝ)

private noncomputable def radius (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1)

private def ball (n : ℕ) : Set ℝ :=
  Set.Ioo (center n - radius n) (center n + radius n)

private lemma volume_ball (n : ℕ) : volume (ball n) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  unfold ball
  rw [Real.volume_Ioo]
  congr 1
  unfold radius
  rw [pow_succ]
  ring

private lemma volume_ball_ne_zero (n : ℕ) : volume (ball n) ≠ 0 := by
  rw [volume_ball]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

private lemma volume_ball_ne_top (n : ℕ) : volume (ball n) ≠ ⊤ := by
  rw [volume_ball]
  exact ENNReal.ofReal_ne_top

private lemma tsum_volume_ball_ne_top : (∑' n, volume (ball n)) ≠ ∞ := by
  rw [show (fun n => volume (ball n)) = fun n => ENNReal.ofReal ((1 / 2 : ℝ) ^ n) from
    funext volume_ball]
  exact summable_geometric_two.tsum_ofReal_ne_top

private noncomputable def spike (n : ℕ) : ℝ → ℝ≥0∞ :=
  fun x => (volume (ball n))⁻¹ * Set.indicator (ball n) (fun _ => (1 : ℝ≥0∞)) x

private noncomputable def density (x : ℝ) : ℝ≥0∞ :=
  1 + ∑' n, spike n x

private lemma measurable_spike (n : ℕ) : Measurable (spike n) := by
  unfold spike
  exact measurable_const.mul (measurable_const.indicator measurableSet_Ioo)

private lemma measurable_spikeDensity : Measurable density := by
  unfold density
  exact measurable_const.add (Measurable.tsum measurable_spike)

private lemma one_le_density (x : ℝ) : (1 : ℝ≥0∞) ≤ density x := by
  unfold density
  exact le_self_add

private lemma spike_lt_top (n : ℕ) (x : ℝ) : spike n x < ⊤ := by
  unfold spike
  have hinv : (volume (ball n))⁻¹ < ⊤ := by
    rw [lt_top_iff_ne_top]
    exact ENNReal.inv_ne_top.2 (volume_ball_ne_zero n)
  by_cases hx : x ∈ ball n
  · simp only [Set.indicator_of_mem hx, mul_one, hinv]
  · simp only [Set.indicator_of_notMem hx, mul_zero]
    exact ENNReal.zero_lt_top

private lemma density_lt_top_of_notMem_limsup {x : ℝ}
    (hx : x ∉ limsup ball atTop) : density x < ⊤ := by
  have hev : ∀ᶠ n in atTop, x ∉ ball n := by
    simpa [Filter.mem_limsup_iff_frequently_mem] using hx
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hsum : (∑' n, spike n x) = ∑ n ∈ Finset.range N, spike n x := by
    refine tsum_eq_sum (fun n hn => ?_)
    have hnN : N ≤ n := Nat.le_of_not_lt (by simpa using hn)
    have hxnot : x ∉ ball n := hN n hnN
    simp [spike, hxnot]
  unfold density
  rw [hsum]
  exact ENNReal.add_lt_top.2 ⟨by simp, ENNReal.sum_lt_top.2 fun n _ => spike_lt_top n x⟩

private lemma density_lt_top_ae : ∀ᵐ x ∂volume, density x < ⊤ := by
  have hBC : volume (limsup ball atTop) = 0 :=
    measure_limsup_atTop_eq_zero tsum_volume_ball_ne_top
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hBC] with x hx
  exact density_lt_top_of_notMem_limsup hx

private lemma infinite_repeatSet (q : ℚ) :
    Set.Infinite {n : ℕ | (ratIndex n).1 = q} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => ratIndex.symm (q, k)) ?_ ?_
  · intro k l hkl
    have hpair := ratIndex.symm.injective hkl
    simpa using congrArg Prod.snd hpair
  · intro k
    simp [ratIndex]

private lemma infinite_repeatSet_ge (q : ℚ) (N : ℕ) :
    Set.Infinite {n : ℕ | (ratIndex n).1 = q ∧ N ≤ n} := by
  have h := infinite_repeatSet q
  have hfin : ({n : ℕ | (ratIndex n).1 = q} \ {n : ℕ | N ≤ n}).Finite := by
    refine (Set.finite_lt_nat N).subset ?_
    intro n hn
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le] at hn
    exact hn.2
  simpa [Set.ofPred_and] using h.inter_of_finite_sdiff hfin

private lemma setLIntegral_spike_eq_one_of_subset (n : ℕ) {a b : ℝ}
    (hsub : ball n ⊆ Set.Ioo a b) :
    ∫⁻ x in Set.Ioo a b, spike n x ∂volume = 1 := by
  have hball_meas : MeasurableSet (ball n) := by
    unfold ball
    exact measurableSet_Ioo
  unfold spike
  rw [lintegral_const_mul _ (measurable_const.indicator hball_meas)]
  rw [setLIntegral_indicator hball_meas]
  have hinter : ball n ∩ Set.Ioo a b = ball n := Set.inter_eq_left.mpr hsub
  rw [hinter, setLIntegral_one]
  exact ENNReal.inv_mul_cancel (volume_ball_ne_zero n) (volume_ball_ne_top n)

private lemma setLIntegral_density_Ioo_eq_top {a b : ℝ} (hab : a < b) :
    ∫⁻ x in Set.Ioo a b, density x ∂volume = ∞ := by
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  let δ : ℝ := min ((q : ℝ) - a) (b - (q : ℝ))
  have hδpos : 0 < δ := lt_min (sub_pos.mpr hqa) (sub_pos.mpr hqb)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδpos (by norm_num : (1 / 2 : ℝ) < 1)
  have hNlt : radius N < δ := by
    unfold radius
    have hpow : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ N)
    exact lt_of_le_of_lt hpow hN
  let Good : Set ℕ := {n | (ratIndex n).1 = q ∧ N ≤ n}
  have hGood_inf : Good.Infinite := infinite_repeatSet_ge q N
  have hball_sub (n : ℕ) (hn : n ∈ Good) : ball n ⊆ Set.Ioo a b := by
    rcases hn with ⟨hcenter, hnN⟩
    have hrN : radius n ≤ radius N := by
      unfold radius
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ hnN)
    have hr : radius n < δ := lt_of_le_of_lt hrN hNlt
    have h1 : radius n < (q : ℝ) - a := lt_of_lt_of_le hr (min_le_left _ _)
    have h2 : radius n < b - (q : ℝ) := lt_of_lt_of_le hr (min_le_right _ _)
    intro x hx
    have hc : center n = (q : ℝ) := by simp [center, hcenter]
    constructor
    · have hx1 : center n - radius n < x := hx.1
      rw [hc] at hx1
      linarith
    · have hx2 : x < center n + radius n := hx.2
      rw [hc] at hx2
      linarith
  have hsplit :
      ∫⁻ x in Set.Ioo a b, density x ∂volume =
        ∫⁻ x in Set.Ioo a b, (1 : ℝ≥0∞) ∂volume +
          ∑' n, ∫⁻ x in Set.Ioo a b, spike n x ∂volume := by
    change ∫⁻ x, (1 + ∑' n, spike n x) ∂(volume.restrict (Set.Ioo a b)) = _
    rw [lintegral_add_left (f := fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const]
    congr 1
    exact lintegral_tsum (fun n => (measurable_spike n).aemeasurable)
  have htsum_top : (∑' n, ∫⁻ x in Set.Ioo a b, spike n x ∂volume) = ∞ := by
    by_contra hne
    have hfin : {n : ℕ | (1 : ℝ≥0∞) ≤ ∫⁻ x in Set.Ioo a b, spike n x ∂volume}.Finite :=
      ENNReal.finite_const_le_of_tsum_ne_top hne one_ne_zero
    apply hGood_inf
    refine hfin.subset ?_
    intro n hn
    change (1 : ℝ≥0∞) ≤ ∫⁻ x in Set.Ioo a b, spike n x ∂volume
    rw [setLIntegral_spike_eq_one_of_subset n (hball_sub n hn)]
  rw [hsplit, htsum_top]
  simp

private noncomputable def coeff (x : ℝ) : ℝ :=
  if density x = ⊤ then 1 else (Real.sqrt (density x).toReal)⁻¹

private lemma measurable_coeff : Measurable coeff := by
  unfold coeff
  refine Measurable.ite (measurable_spikeDensity (measurableSet_singleton ⊤)) measurable_const ?_
  have htoReal : Measurable fun x : ℝ => (density x).toReal :=
    ENNReal.measurable_toReal.comp measurable_spikeDensity
  have hsqrt : Measurable fun x : ℝ => Real.sqrt (density x).toReal :=
    Real.continuous_sqrt.measurable.comp htoReal
  exact measurable_inv.comp hsqrt

private lemma coeff_ne_zero (x : ℝ) : coeff x ≠ 0 := by
  unfold coeff
  split_ifs with h
  · simp
  · have hge : (1 : ℝ≥0∞) ≤ density x := one_le_density x
    have hpos : 0 < density x := lt_of_lt_of_le zero_lt_one hge
    have htoReal_pos : 0 < (density x).toReal :=
      ENNReal.toReal_pos (ne_of_gt hpos) h
    have hsqrt_pos : 0 < Real.sqrt (density x).toReal := Real.sqrt_pos.mpr htoReal_pos
    exact inv_ne_zero (ne_of_gt hsqrt_pos)

private lemma reciprocal_density_eq (x : ℝ) (hfin : density x < ⊤) :
    (‖coeff x‖ₑ ^ 2)⁻¹ = density x := by
  have hne_top : density x ≠ ⊤ := ne_of_lt hfin
  let t : ℝ := (density x).toReal
  have hge : (1 : ℝ≥0∞) ≤ density x := one_le_density x
  have hpos : 0 < density x := lt_of_lt_of_le zero_lt_one hge
  have htpos : 0 < t := ENNReal.toReal_pos (ne_of_gt hpos) hne_top
  have hcoeff : coeff x = (Real.sqrt t)⁻¹ := by
    simp [coeff, hne_top, t]
  have hcoeff_pos : 0 < coeff x := by
    rw [hcoeff]
    exact inv_pos.mpr (Real.sqrt_pos.mpr htpos)
  have hsq : coeff x ^ 2 = t⁻¹ := by
    rw [hcoeff, inv_pow, Real.sq_sqrt (le_of_lt htpos)]
  have hen : ‖coeff x‖ₑ = ENNReal.ofReal (coeff x) :=
    Real.enorm_eq_ofReal (le_of_lt hcoeff_pos)
  have hpow : ‖coeff x‖ₑ ^ 2 = ENNReal.ofReal (coeff x ^ 2) := by
    rw [hen, ← ENNReal.ofReal_pow (le_of_lt hcoeff_pos)]
  calc
    (‖coeff x‖ₑ ^ 2)⁻¹ = (ENNReal.ofReal (coeff x ^ 2))⁻¹ := by rw [hpow]
    _ = (ENNReal.ofReal t⁻¹)⁻¹ := by rw [hsq]
    _ = (ENNReal.ofReal t)⁻¹⁻¹ := by rw [ENNReal.ofReal_inv_of_pos htpos]
    _ = ENNReal.ofReal t := by rw [inv_inv]
    _ = density x := ENNReal.ofReal_toReal hne_top

private lemma reciprocal_density_eq_density_ae :
    (fun x : ℝ => (‖coeff x‖ₑ ^ 2)⁻¹) =ᵐ[volume] density := by
  filter_upwards [density_lt_top_ae] with x hx
  exact reciprocal_density_eq x hx

private lemma reciprocalSquareMeasure_coeff :
    reciprocalSquareMeasure coeff = volume.withDensity density := by
  rw [reciprocalSquareMeasure, withDensity_congr_ae reciprocal_density_eq_density_ae]

private lemma singularitySet_coeff :
    (reciprocalSquareMeasure coeff).singularitySet = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    rw [(mem_singularitySet_iff_and_isClosed (reciprocalSquareMeasure coeff)).1 x]
    intro ε hε
    rw [reciprocalSquareMeasure_coeff, withDensity_apply _ measurableSet_Ioo]
    exact setLIntegral_density_Ioo_eq_top (by linarith)

private lemma zeroSet_coeff : {x : ℝ | coeff x = 0} = ∅ := by
  ext x
  simp [coeff_ne_zero x]

private lemma no_weakSolution :
    ∀ Q : Measure C(ℝ≥0, Fin 1 → ℝ),
      ¬ IsWeakSolutionLaw (scalarDiffusion coeff) (scalarDrift fun _ ↦ 0) Q := by
  intro Q hQ
  have hQprob : IsProbabilityMeasure Q := by
    obtain ⟨Ω, m, P, 𝓕, B, X, hP, hsol, hmap⟩ := hQ
    rw [← hmap]
    infer_instance
  have hae : ∀ᵐ x ∂Q, coeff (x 0 0) = 0 := by
    filter_upwards [BackwardClock.necessary hQ] with x hx
    exact hx (by rw [singularitySet_coeff]; exact Set.mem_univ _)
  have hfalse : ∀ᵐ x ∂Q, False := by
    filter_upwards [hae] with x hx
    exact coeff_ne_zero (x 0 0) hx
  rw [ae_iff] at hfalse
  have hq0 : Q Set.univ = 0 := by
    have hset : {x : C(ℝ≥0, Fin 1 → ℝ) | ¬ False} = Set.univ := by
      ext x
      simp
    rwa [hset] at hfalse
  have hq1 : Q Set.univ = 1 := by simp
  rw [hq1] at hq0
  exact one_ne_zero hq0

private lemma coeff_uniqueness (μ : Measure (Fin 1 → ℝ)) :
    UniquenessInLaw (scalarDiffusion coeff) (scalarDrift fun _ ↦ 0) μ := by
  intro Q Q' hQ _ _ _
  exact (no_weakSolution Q hQ).elim

end VacuousLaw

/-- The hypothesis `S_σ ⊆ N_σ` of `forall_uniquenessInLaw_iff_singularitySet_eq` cannot be omitted.
For the bounded measurable coefficient `VacuousLaw.coeff`, whose singularity set is `Set.univ` and
whose zero set is empty, there is no solution for any initial law, so uniqueness in law holds, but
`S_σ ≠ N_σ`. -/
theorem exists_forall_uniquenessInLaw_and_singularitySet_ne :
    ∃ σ : ℝ → ℝ, Measurable σ ∧
      (∀ μ : Measure (Fin 1 → ℝ), IsProbabilityMeasure μ → UniquenessInLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) μ) ∧
        (reciprocalSquareMeasure σ).singularitySet ≠ {x | σ x = 0} := by
  refine ⟨VacuousLaw.coeff, VacuousLaw.measurable_coeff, ?_, ?_⟩
  · intro μ _
    exact VacuousLaw.coeff_uniqueness μ
  · rw [VacuousLaw.singularitySet_coeff, VacuousLaw.zeroSet_coeff]
    intro h
    have hmem : (0 : ℝ) ∈ Set.univ := Set.mem_univ 0
    rw [h] at hmem
    exact hmem

end Kallenberg.Internal.OneDimensionalDiffusions
