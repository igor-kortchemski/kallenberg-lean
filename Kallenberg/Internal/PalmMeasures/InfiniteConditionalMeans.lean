/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PalmMeasures.PalmKernelBasic
public import Kallenberg.Internal.PalmMeasures.InfiniteCellIntensities
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-! # A counterexample for the conditional means

Proof of the counterexample to Theorem 31.9 (iii), stated in
`Kallenberg.PalmMeasures.LocalPalmApproximation`. The mark is `h(U)`, where `U` is uniform on
`[0, 1]` and `h = ∑ₖ 4⁻ᵏ / |x - q_k|` for an enumeration `(q_k)` of the rationals. By the
Borel–Cantelli lemma, `h` is almost everywhere finite, but its integral over every interval is
infinite. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- The function `x ↦ 4⁻ᵏ / |x - q_k|`. -/
private noncomputable def reciprocalTerm (q : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ((4 : ℝ≥0∞) ^ k)⁻¹ * ENNReal.ofReal (1 / |x - q k|)

/-- The function `x ↦ ∑ₖ 4⁻ᵏ / |x - q_k|`, with values in `[0, ∞]`. -/
private noncomputable def reciprocalSum (q : ℕ → ℝ) (x : ℝ) : ℝ≥0∞ := ∑' k, reciprocalTerm q k x

/-- The ball of center `q_k` and radius `2⁻ᵏ`. -/
private noncomputable def closeToRational (q : ℕ → ℝ) (k : ℕ) : Set ℝ :=
  Metric.ball (q k) ((2 : ℝ) ^ k)⁻¹

private theorem measurable_reciprocalSum (q : ℕ → ℝ) : Measurable (reciprocalSum q) := by
  refine Measurable.tsum fun k ↦ measurable_const.mul (ENNReal.measurable_ofReal.comp ?_)
  exact measurable_const.div (continuous_abs.measurable.comp (measurable_id.sub measurable_const))

private theorem volume_closeToRational (q : ℕ → ℝ) (k : ℕ) :
    volume (closeToRational q k) = 2 * ((2 : ℝ≥0∞)⁻¹ ^ k) := by
  simp only [closeToRational, Real.volume_ball]
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  simpa using congrArg (fun x : ℝ≥0∞ ↦ 2 * x) ENNReal.inv_pow

private theorem tsum_volume_closeToRational (q : ℕ → ℝ) : ∑' k, volume (closeToRational q k) ≠ ∞ := by
  simp_rw [volume_closeToRational]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  norm_num

private theorem reciprocalTerm_le_of_notMem {q : ℕ → ℝ} {x : ℝ} {k : ℕ}
    (hx : x ∉ closeToRational q k) : reciprocalTerm q k x ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
  have hr : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by positivity
  have hdist : ((2 : ℝ) ^ k)⁻¹ ≤ |x - q k| := by
    simpa [closeToRational, Metric.mem_ball, Real.dist_eq, abs_sub_comm, not_lt] using hx
  have hinv : 1 / |x - q k| ≤ (2 : ℝ) ^ k := by
    have h := one_div_le_one_div_of_le hr hdist
    simpa [one_div, inv_inv] using h
  have hreal : ((4 : ℝ) ^ k)⁻¹ * (1 / |x - q k|) ≤ ((2 : ℝ)⁻¹) ^ k := by
    calc
      ((4 : ℝ) ^ k)⁻¹ * (1 / |x - q k|) ≤ ((4 : ℝ) ^ k)⁻¹ * 2 ^ k :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ((2 : ℝ)⁻¹) ^ k := by
        field_simp
        rw [← mul_pow]
        norm_num
  have henn := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((4 : ℝ) ^ k)⁻¹),
    ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ k),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)] at henn
  norm_num at henn
  simpa only [reciprocalTerm, one_div] using henn

private theorem reciprocalSum_lt_top_of_eventually {q : ℕ → ℝ} {x : ℝ}
    (hx : ∀ᶠ k in atTop, x ∉ closeToRational q k) : reciprocalSum q x < ∞ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  rw [reciprocalSum, ← ENNReal.sum_add_tsum_compl (Finset.range N)]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.sum_lt_top.2 fun k hk ↦ ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by positivity)) ENNReal.ofReal_lt_top
  · calc
      (∑' i : ↥((Finset.range N : Set ℕ)ᶜ), reciprocalTerm q i x) ≤
          ∑' i : ↥((Finset.range N : Set ℕ)ᶜ), (2 : ℝ≥0∞)⁻¹ ^ (i : ℕ) := by
        refine ENNReal.tsum_le_tsum fun i ↦ reciprocalTerm_le_of_notMem (hN i ?_)
        simpa using i.2
      _ ≤ ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.coe_injective _
      _ < ∞ := tsum_geometric_lt_top.2 (by norm_num)

private theorem ae_reciprocalSum_lt_top (q : ℕ → ℝ) : ∀ᵐ x, reciprocalSum q x < ∞ := by
  filter_upwards [ae_eventually_notMem (μ := volume) (tsum_volume_closeToRational q)] with x hx
  exact reciprocalSum_lt_top_of_eventually hx

private theorem measurable_weightedDirac {h : ℝ → ℝ≥0} (hh : Measurable h) :
    Measurable fun ω : ℝ ↦ (h ω : ℝ≥0∞) • Measure.dirac ω := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp only [Measure.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  exact hh.coe_nnreal_ennreal.mul (measurable_one.indicator hA)

private theorem bind_weightedDirac {P : Measure ℝ} {h : ℝ → ℝ≥0} (hh : Measurable h) :
    (P.bind fun ω : ℝ ↦ (h ω : ℝ≥0∞) • Measure.dirac ω) =
      P.withDensity fun ω ↦ (h ω : ℝ≥0∞) := by
  ext A hA
  rw [Measure.bind_apply hA (measurable_weightedDirac hh).aemeasurable,
    withDensity_apply _ hA, ← lintegral_indicator hA]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ A <;> simp [Measure.smul_apply, Measure.dirac_apply' _ hA, hω]

private theorem sigmaFinite_bind_weightedDirac {P : Measure ℝ} [SigmaFinite P]
    {h : ℝ → ℝ≥0} (hh : Measurable h) :
    SigmaFinite (P.bind fun ω : ℝ ↦ (h ω : ℝ≥0∞) • Measure.dirac ω) := by
  rw [bind_weightedDirac hh]
  infer_instance

private theorem ae_lintegral_eq {P : Measure ℝ} {h : ℝ → ℝ≥0} (hh : Measurable h) {κ : Kernel ℝ ℝ≥0}
    (hκ : IsPalmKernel κ P (fun ω : ℝ ↦ Measure.dirac ω) h P) : ∀ᵐ s ∂P, ∫⁻ y, y ∂(κ s) = h s := by
  filter_upwards [ae_eq_dirac_of_isPalmKernel_dirac hh hκ] with s hs
  rw [hs, lintegral_dirac' _ measurable_coe_nnreal_ennreal]

private theorem not_integrableOn_abs_sub_inv {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Set.Ioo a b) : ¬ IntegrableOn (fun x : ℝ ↦ |x - c|⁻¹) (Set.Ico a b) := by
  have hnon : ¬ IntervalIntegrable (fun x : ℝ ↦ (x - c)⁻¹) volume a b := by
    rw [intervalIntegrable_sub_inv_iff]
    push Not
    exact ⟨hab.ne, by simpa [Set.uIcc_of_le hab.le] using ⟨hc.1.le, hc.2.le⟩⟩
  intro hint
  have hnormint : IntegrableOn (fun x : ℝ ↦ ‖(x - c)⁻¹‖) (Set.Ico a b) := by
    simpa [Real.norm_eq_abs] using hint
  have hsigned : IntegrableOn (fun x : ℝ ↦ (x - c)⁻¹) (Set.Ico a b) :=
    (integrable_norm_iff (measurable_id.sub measurable_const).inv.aestronglyMeasurable).1 hnormint
  exact hnon ((intervalIntegrable_iff_integrableOn_Ico_of_le hab.le).2 hsigned)

private theorem lintegral_ofReal_abs_sub_inv_eq_top {a b c : ℝ} (hab : a < b)
    (hc : c ∈ Set.Ioo a b) :
    ∫⁻ x in Set.Ico a b, ENNReal.ofReal (1 / |x - c|) = ∞ := by
  by_contra hne
  have hmeas : Measurable fun x : ℝ ↦ 1 / |x - c| :=
    measurable_const.div (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  have hint : IntegrableOn (fun x : ℝ ↦ 1 / |x - c|) (Set.Ico a b) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by positivity)).1 hne
  exact not_integrableOn_abs_sub_inv hab hc (by simpa only [one_div] using hint)

private theorem lintegral_reciprocalTerm_eq_top {q : ℕ → ℝ} {a b : ℝ} {k : ℕ}
    (hab : a < b) (hk : q k ∈ Set.Ioo a b) :
    ∫⁻ x in Set.Ico a b, reciprocalTerm q k x = ∞ := by
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (1 / |x - q k|) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.div (continuous_abs.measurable.comp (measurable_id.sub measurable_const)))
  change ∫⁻ x in Set.Ico a b, ((4 : ℝ≥0∞) ^ k)⁻¹ * ENNReal.ofReal (1 / |x - q k|) = ∞
  rw [lintegral_const_mul _ hmeas, lintegral_ofReal_abs_sub_inv_eq_top hab hk]
  exact ENNReal.mul_top (ENNReal.inv_ne_zero.2 (by finiteness))

private theorem lintegral_reciprocalSum_eq_top {q : ℕ → ℝ} {a b : ℝ} {k : ℕ}
    (hab : a < b) (hk : q k ∈ Set.Ioo a b) :
    ∫⁻ x in Set.Ico a b, reciprocalSum q x = ∞ := by
  refine top_le_iff.1 ?_
  calc
    ∞ = ∫⁻ x in Set.Ico a b, reciprocalTerm q k x := (lintegral_reciprocalTerm_eq_top hab hk).symm
    _ ≤ ∫⁻ x in Set.Ico a b, reciprocalSum q x :=
        lintegral_mono fun x ↦ by simpa only [reciprocalSum] using (ENNReal.le_tsum (f := fun k ↦ reciprocalTerm q k x) k)

private theorem dyadicSystem_subset_unit {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    {n j : ℕ} (hsj : s ∈ dyadicSystem n j) : dyadicSystem n j ⊆ Set.Ico (0 : ℝ) 1 := by
  rw [mem_dyadicSystem_iff] at hsj
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have ha0 : 0 ≤ Equiv.intEquivNat.symm j := by
    rw [← hsj]
    exact Int.floor_nonneg.2 (mul_nonneg hs.1 h2.le)
  have ha1 : Equiv.intEquivNat.symm j < ((2 ^ n : ℕ) : ℤ) := by
    rw [← hsj, Int.floor_lt]
    push_cast
    exact mul_lt_of_lt_one_left h2 hs.2
  intro x hx
  rw [dyadicSystem, Set.mem_Ico] at hx
  constructor
  · exact le_trans (div_nonneg (Int.cast_nonneg ha0) h2.le) hx.1
  · refine hx.2.trans_le ((div_le_one h2).2 ?_)
    have ha1' : (Equiv.intEquivNat.symm j : ℝ) + 1 ≤ (2 ^ n : ℕ) := by
      exact_mod_cast ha1
    simpa using ha1'

private theorem measure_dyadicSystem {n j : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hsj : s ∈ dyadicSystem n j) :
    volume.restrict (Set.Icc (0 : ℝ) 1) (dyadicSystem n j) = ENNReal.ofReal (1 / 2 ^ n) := by
  have hsub := (dyadicSystem_subset_unit hs hsj).trans Set.Ico_subset_Icc_self
  rw [Measure.restrict_apply (isDissectionSystem_dyadicSystem.measurableSet n j),
    Set.inter_eq_left.2 hsub, dyadicSystem, Real.volume_Ico]
  congr 1
  ring

private theorem hit_dirac {B : Set ℝ} (hB : MeasurableSet B) :
    {ω : ℝ | 0 < Measure.dirac ω B} = B := by
  ext ω
  by_cases hω : ω ∈ B <;> simp [Measure.dirac_apply' _ hB, hω]

private theorem cond_dyadicSystem_eq_top {h : ℝ → ℝ≥0} {H : ℝ → ℝ≥0∞}
    (hae : (fun ω ↦ (h ω : ℝ≥0∞)) =ᵐ[volume] H)
    (hdiv : ∀ {a b : ℝ}, a < b → ∫⁻ x in Set.Ico a b, H x = ∞)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) {n j : ℕ} (hsj : s ∈ dyadicSystem n j) :
    ∫⁻ ω, h ω ∂(volume.restrict (Set.Icc (0 : ℝ) 1))[|{ω | 0 < Measure.dirac ω (dyadicSystem n j)}] = ∞ := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let B : Set ℝ := dyadicSystem n j
  have hB : MeasurableSet B := isDissectionSystem_dyadicSystem.measurableSet n j
  have hsub : B ⊆ Set.Icc (0 : ℝ) 1 := (dyadicSystem_subset_unit hs hsj).trans Set.Ico_subset_Icc_self
  have hrestrict : P.restrict B = volume.restrict B := by
    rw [show P = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl,
      Measure.restrict_restrict hB, Set.inter_eq_left.2 hsub]
  have hdivB : ∫⁻ x in B, H x ∂P = ∞ := by
    rw [hrestrict]
    exact hdiv (a := (Equiv.intEquivNat.symm j : ℝ) / 2 ^ n)
      (b := ((Equiv.intEquivNat.symm j : ℝ) + 1) / 2 ^ n) (by
        have h2 : (0 : ℝ) < 2 ^ n := by positivity
        exact div_lt_div_of_pos_right (by linarith) h2)
  have hhH : ∫⁻ ω in B, (h ω : ℝ≥0∞) ∂P = ∫⁻ ω in B, H ω ∂P := by
    rw [hrestrict]
    exact lintegral_congr_ae (ae_restrict_of_ae hae)
  have hPB : P B = ENNReal.ofReal (1 / 2 ^ n) := measure_dyadicSystem hs hsj
  rw [hit_dirac hB, ProbabilityTheory.cond, lintegral_smul_measure]
  change (P B)⁻¹ * ∫⁻ ω in B, (h ω : ℝ≥0∞) ∂P = ∞
  rw [hhH, hdivB]
  exact ENNReal.mul_top (ENNReal.inv_ne_zero.2 (by rw [hPB]; exact ENNReal.ofReal_ne_top))

/-- An enumeration of the rational numbers. -/
private noncomputable def rationalEnumeration (k : ℕ) : ℝ :=
  ((exists_surjective_nat ℚ).choose k : ℝ)

private theorem exists_rationalEnumeration_mem_Ioo {a b : ℝ} (hab : a < b) :
    ∃ k, rationalEnumeration k ∈ Set.Ioo a b := by
  obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
  obtain ⟨k, hk⟩ := (exists_surjective_nat ℚ).choose_spec r
  refine ⟨k, ?_⟩
  change (((exists_surjective_nat ℚ).choose k : ℚ) : ℝ) ∈ Set.Ioo a b
  rw [hk]
  exact ⟨har, hrb⟩

private theorem ae_mem_unit : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), s ∈ Set.Ico 0 1 := by
  have hne : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), s ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with s hs hns
  exact ⟨hs.1, lt_of_le_of_ne hs.2 hns⟩

/-- [kallenberg2021], Theorem 31.9 (iii), the literal reading does not hold: for the unit mass at a
point uniform on `[0, 1]`, there are a nonnegative measurable mark and a dissection system for which
the marked intensity is σ-finite, but every conditional cell mean is infinite almost everywhere,
while the Palm-kernel mean is the finite value of the mark. The mark is the finite part of a
weighted sum of reciprocal singularities at an enumeration of the rationals, and the system is
`dyadicSystem`. -/
theorem exists_lintegral_cond_eq_top_and_palmKernel_lt_top :
    ∃ (h : ℝ → ℝ≥0) (I : ℕ → ℕ → Set ℝ), Measurable h ∧ IsDissectionSystem I ∧
        (∀ s : ℝ, ∀ U : Set ℝ, IsOpen U → s ∈ U → ∃ n j, s ∈ I n j ∧ I n j ⊆ U) ∧
      SigmaFinite ((volume.restrict (Set.Icc 0 1)).bind fun ω : ℝ ↦ (h ω : ℝ≥0∞) • Measure.dirac ω) ∧
      ∀ κ : Kernel ℝ ℝ≥0, IsPalmKernel κ (volume.restrict (Set.Icc 0 1)) (fun ω : ℝ ↦ Measure.dirac ω) h (volume.restrict (Set.Icc 0 1)) →
        ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∫⁻ y, y ∂(κ s) = h s ∧
          ∀ n j, s ∈ I n j → ∫⁻ ω, h ω ∂(volume.restrict (Set.Icc (0 : ℝ) 1))[|{ω | 0 < Measure.dirac ω (I n j)}] = ∞ := by
  let h : ℝ → ℝ≥0 := fun x ↦ (reciprocalSum rationalEnumeration x).toNNReal
  have hHm : Measurable (reciprocalSum rationalEnumeration) := measurable_reciprocalSum rationalEnumeration
  have hh : Measurable h := ENNReal.measurable_toNNReal.comp hHm
  have hae : (fun x ↦ (h x : ℝ≥0∞)) =ᵐ[volume] reciprocalSum rationalEnumeration := by
    filter_upwards [ae_reciprocalSum_lt_top rationalEnumeration] with x hx
    exact ENNReal.coe_toNNReal hx.ne
  refine ⟨h, dyadicSystem, hh, isDissectionSystem_dyadicSystem, exists_mem_dyadicSystem_subset,
    sigmaFinite_bind_weightedDirac hh, fun κ hκ ↦ ?_⟩
  filter_upwards [ae_lintegral_eq hh hκ, ae_mem_unit] with s hks hs
  refine ⟨hks, fun n j hsj ↦ cond_dyadicSystem_eq_top hae ?_ hs hsj⟩
  intro a b hab
  obtain ⟨k, hk⟩ := exists_rationalEnumeration_mem_Ioo hab
  exact lintegral_reciprocalSum_eq_top hab hk

end Kallenberg.Internal.PalmMeasures
