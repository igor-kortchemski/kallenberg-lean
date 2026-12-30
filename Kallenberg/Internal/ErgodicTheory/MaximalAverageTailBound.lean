/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.ERealAbs
public import Kallenberg.Internal.ErgodicTheory.MaximalErgodicInequality

/-! # Auxiliary results ([kallenberg2021], 25.11: the tail estimate, without integrability)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.DominatedErgodicTheorem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section Tail

/-- Truncation above a threshold `r`: `x` if `r < x`, and `0` otherwise. -/
private noncomputable def truncAbove (r x : ℝ) : ℝ := if r < x then x else 0

private theorem measurable_truncAbove (r : ℝ) : Measurable (truncAbove r) := by
  unfold truncAbove
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const

private theorem truncAbove_nonneg {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : 0 ≤ truncAbove r x := by
  unfold truncAbove
  split_ifs with h
  · exact hr.trans (le_of_lt h)
  · exact le_rfl

private theorem le_truncAbove_add {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : x ≤ truncAbove r x + r := by
  unfold truncAbove
  split_ifs with h
  · linarith
  · have hx : x ≤ r := le_of_not_gt h
    linarith

private theorem lintegral_ofReal_truncAbove_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : IsStationaryProcess ξ P) (r : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (truncAbove (r : ℝ) (ξ 0 ω)) ∂P =
      ∫⁻ ω in {ω | (r : ℝ) < ξ 0 ω}, ENNReal.ofReal (ξ 0 ω) ∂P := by
  have hmeas : NullMeasurableSet {ω | (r : ℝ) < ξ 0 ω} P :=
    nullMeasurableSet_lt (aemeasurable_const) (IsStationaryProcess.aemeasurable_apply hξ 0)
  calc
    ∫⁻ ω, ENNReal.ofReal (truncAbove (r : ℝ) (ξ 0 ω)) ∂P
        = ∫⁻ ω, {ω | (r : ℝ) < ξ 0 ω}.indicator (fun ω ↦ ENNReal.ofReal (ξ 0 ω)) ω ∂P := by
            refine lintegral_congr fun ω ↦ ?_
            by_cases h : (r : ℝ) < ξ 0 ω <;> simp [truncAbove, h, Set.indicator]
    _ = ∫⁻ ω in {ω | (r : ℝ) < ξ 0 ω}, ENNReal.ofReal (ξ 0 ω) ∂P :=
            lintegral_indicator₀ hmeas _

/-- [kallenberg2021], Lemma 25.11: `r P {sup_n S_n / n > 2 r} ≤ E(ξ_1 ; ξ_1 > r)` for a stationary
sequence. The book assumes that the variables are integrable and that `r > 0`. Neither is needed
here, since the right side is an integral with values in `[0, ∞]`. -/
theorem mul_measure_supAverage_gt_le_setLIntegral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : IsStationaryProcess ξ P) (r : ℝ≥0) :
    r * P {ω | ((2 * r : ℝ) : EReal) < supAverage ξ ω} ≤
      ∫⁻ ω in {ω | (r : ℝ) < ξ 0 ω}, ENNReal.ofReal (ξ 0 ω) ∂P := by
  by_cases hinf : (∫⁻ ω in {ω | (r : ℝ) < ξ 0 ω}, ENNReal.ofReal (ξ 0 ω) ∂P) = ∞
  · simp [hinf]
  have hfin : (∫⁻ ω in {ω | (r : ℝ) < ξ 0 ω}, ENNReal.ofReal (ξ 0 ω) ∂P) < ∞ :=
    lt_top_iff_ne_top.2 hinf
  let q : ℝ → ℝ := truncAbove (r : ℝ)
  let ζ : ℕ → Ω → ℝ := fun k ω ↦ q (ξ k ω) - (r : ℝ)
  have hq : Measurable q := measurable_truncAbove (r : ℝ)
  have hq_nonneg : ∀ x, 0 ≤ q x := fun x ↦ truncAbove_nonneg r.coe_nonneg x
  have hlin : ∫⁻ ω, ENNReal.ofReal (q (ξ 0 ω)) ∂P =
      ∫⁻ ω in {ω | (r : ℝ) < ξ 0 ω}, ENNReal.ofReal (ξ 0 ω) ∂P :=
    lintegral_ofReal_truncAbove_eq hξ r
  have htrunc_ae : AEMeasurable (fun ω ↦ q (ξ 0 ω)) P :=
    hq.comp_aemeasurable (IsStationaryProcess.aemeasurable_apply hξ 0)
  have htrunc_int : Integrable (fun ω ↦ q (ξ 0 ω)) P := by
    refine ⟨htrunc_ae.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hnorm : ∀ ω, ‖q (ξ 0 ω)‖ₑ = ENNReal.ofReal (q (ξ 0 ω)) := fun ω ↦
      Real.enorm_eq_ofReal (hq_nonneg (ξ 0 ω))
    simp_rw [hnorm]
    rw [hlin]
    exact hfin
  have hconst_int : Integrable (fun _ : Ω ↦ (r : ℝ)) P := integrable_const _
  have hζ_int : Integrable (ζ 0) P :=
    htrunc_int.sub hconst_int
  have hζ_stat : IsStationaryProcess ζ P := IsStationaryProcess.comp_measurable hξ (hq.sub measurable_const)
  let A : Set Ω := {ω | (0 : EReal) < ⨆ n : ℕ, ((∑ k ∈ Finset.range (n + 1), ζ k ω : ℝ) : EReal)}
  have hHopf : 0 ≤ ∫ ω in A, ζ 0 ω ∂P :=
    setIntegral_iSup_sum_pos_nonneg hζ_stat hζ_int
  have hPA_fin : P A ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (measure_mono (Set.subset_univ A))
  have htrunc_intOn : IntegrableOn (fun ω ↦ q (ξ 0 ω)) A P := htrunc_int.integrableOn
  have hconst_intOn : IntegrableOn (fun _ : Ω ↦ (r : ℝ)) A P :=
    integrableOn_const hPA_fin enorm_ne_top
  have hsub : ∫ ω in A, ζ 0 ω ∂P =
      (∫ ω in A, q (ξ 0 ω) ∂P) - P.real A * (r : ℝ) := by
    dsimp only [ζ]
    rw [integral_sub htrunc_intOn hconst_intOn, setIntegral_const, smul_eq_mul]
  have hreal_le : P.real A * (r : ℝ) ≤ ∫ ω in A, q (ξ 0 ω) ∂P := by
    have := hHopf
    rw [hsub, sub_nonneg] at this
    exact this
  have htrunc_nonneg_ae : 0 ≤ᵐ[P] fun ω ↦ q (ξ 0 ω) :=
    Eventually.of_forall fun ω ↦ hq_nonneg (ξ 0 ω)
  have hreal_le' : P.real A * (r : ℝ) ≤ ∫ ω, q (ξ 0 ω) ∂P :=
    hreal_le.trans (setIntegral_le_integral htrunc_int htrunc_nonneg_ae)
  have hleft : ENNReal.ofReal (P.real A * (r : ℝ)) = (r : ℝ≥0∞) * P A := by
    rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hPA_fin]
    simp [mul_comm]
  have hright : ENNReal.ofReal (∫ ω, q (ξ 0 ω) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (q (ξ 0 ω)) ∂P :=
    ofReal_integral_eq_lintegral_ofReal htrunc_int htrunc_nonneg_ae
  have hPA : (r : ℝ≥0∞) * P A ≤
      ∫⁻ ω in {ω | (r : ℝ) < ξ 0 ω}, ENNReal.ofReal (ξ 0 ω) ∂P := by
    have hENN := ENNReal.ofReal_le_ofReal hreal_le'
    rw [hleft, hright, hlin] at hENN
    exact hENN
  have hE_sub : {ω | ((2 * r : ℝ) : EReal) < supAverage ξ ω} ⊆ A := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [supAverage] at hω
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hω
    rw [EReal.coe_lt_coe_iff] at hn
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hmul : (2 * (r : ℝ)) * (n + 1 : ℝ) <
        ∑ k ∈ Finset.range (n + 1), ξ k ω := by
      calc
        (2 * (r : ℝ)) * (n + 1 : ℝ) <
            ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ξ k ω) * (n + 1 : ℝ) :=
          mul_lt_mul_of_pos_right hn hpos
        _ = ∑ k ∈ Finset.range (n + 1), ξ k ω := by
            calc
              ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ξ k ω) * (n + 1 : ℝ) =
                  ((n + 1 : ℝ)⁻¹ * (n + 1 : ℝ)) *
                    ∑ k ∈ Finset.range (n + 1), ξ k ω := by ring
              _ = ∑ k ∈ Finset.range (n + 1), ξ k ω := by
                    rw [inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
    have hle (k : ℕ) : ξ k ω ≤ q (ξ k ω) + (r : ℝ) := by
      simpa [q] using le_truncAbove_add r.coe_nonneg (ξ k ω)
    have hsum_le : ∑ k ∈ Finset.range (n + 1), ξ k ω ≤
        ∑ k ∈ Finset.range (n + 1), (q (ξ k ω) + (r : ℝ)) :=
      Finset.sum_le_sum fun k _ ↦ hle k
    have hsum_qadd : ∑ k ∈ Finset.range (n + 1), (q (ξ k ω) + (r : ℝ)) =
        (∑ k ∈ Finset.range (n + 1), q (ξ k ω)) + (n + 1 : ℝ) * (r : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have hsum_zeta : ∑ k ∈ Finset.range (n + 1), ζ k ω =
        (∑ k ∈ Finset.range (n + 1), q (ξ k ω)) - (n + 1 : ℝ) * (r : ℝ) := by
      simp only [ζ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have hsum_pos : 0 < ∑ k ∈ Finset.range (n + 1), ζ k ω := by
      linarith
    have hEReal_pos : (0 : EReal) <
        ((∑ k ∈ Finset.range (n + 1), ζ k ω : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr hsum_pos
    exact lt_of_lt_of_le hEReal_pos
      (le_iSup (fun m : ℕ ↦ ((∑ k ∈ Finset.range (m + 1), ζ k ω : ℝ) : EReal)) n)
  have hPE : P {ω | ((2 * r : ℝ) : EReal) < supAverage ξ ω} ≤ P A :=
    measure_mono hE_sub
  exact (mul_le_mul_of_nonneg_left hPE (zero_le : (0 : ℝ≥0∞) ≤ (r : ℝ≥0∞))).trans hPA

/-- The maximal average `sup_n (n + 1)⁻¹ ∑_{k ≤ n} ‖ξ k‖ₑ` of the norms of a sequence, in `[0, ∞]`.
-/
noncomputable def supAverageEnorm {Ω : Type*} (ξ : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, (n + 1 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), ‖ξ k ω‖ₑ

private theorem inv_mul_sum_enorm_eq_ofReal {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (n + 1 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), ‖ξ k ω‖ₑ =
      ENNReal.ofReal ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |ξ k ω|) := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hcoef : (n + 1 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
    have hcast : (n + 1 : ℝ≥0∞) = ENNReal.ofReal (n + 1 : ℝ) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one]
      simp
    rw [hcast]
    exact (ENNReal.ofReal_inv_of_pos hpos).symm
  have hsum : ∑ k ∈ Finset.range (n + 1), ‖ξ k ω‖ₑ =
      ENNReal.ofReal (∑ k ∈ Finset.range (n + 1), |ξ k ω|) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ abs_nonneg (ξ k ω))]
    exact Finset.sum_congr rfl fun k _ ↦ Real.enorm_eq_ofReal_abs (ξ k ω)
  rw [hcoef, hsum, ← ENNReal.ofReal_mul (by positivity)]

private theorem lt_supAverageEnorm_iff {Ω : Type*} (ξ : ℕ → Ω → ℝ) (r : ℝ≥0) (ω : Ω) :
    (2 * r : ℝ≥0∞) < supAverageEnorm ξ ω ↔
      ((2 * r : ℝ) : EReal) < supAverage (fun k ω ↦ |ξ k ω|) ω := by
  unfold supAverageEnorm
  have h2 : (2 * r : ℝ≥0∞) = ENNReal.ofReal (2 * (r : ℝ)) := by simp
  rw [h2, lt_iSup_iff, supAverage, lt_iSup_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, EReal.coe_lt_coe_iff.mpr ?_⟩
    rw [inv_mul_sum_enorm_eq_ofReal] at hn
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))).mp hn
  · rintro ⟨n, hn⟩
    rw [EReal.coe_lt_coe_iff] at hn
    refine ⟨n, ?_⟩
    rw [inv_mul_sum_enorm_eq_ofReal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ))).mpr hn

private theorem abs_term_le_supAverageEnorm {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ((ENNReal.ofReal ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |ξ k ω|) : ℝ≥0∞) : EReal) ≤
      (supAverageEnorm ξ ω : EReal) := by
  rw [← inv_mul_sum_enorm_eq_ofReal]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (le_iSup (fun m : ℕ ↦ (m + 1 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (m + 1), ‖ξ k ω‖ₑ) n)

private theorem term_le_supAverageEnorm {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal) ≤
      (supAverageEnorm ξ ω : EReal) := by
  have hxn : ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) ≤
      (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |ξ k ω| := by
    calc
      ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ)
          ≤ |(n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ξ k ω| := le_abs_self _
      _ ≤ (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |ξ k ω| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  refine (EReal.coe_le_coe_iff.mpr hxn).trans ?_
  have hnonneg : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |ξ k ω| := by positivity
  have hcast : (((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |ξ k ω| : ℝ) : EReal) =
      ((ENNReal.ofReal ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |ξ k ω|) : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hnonneg]
  rw [hcast]
  exact abs_term_le_supAverageEnorm ξ n ω

/-- The absolute value of the maximal average is bounded everywhere by the maximal average of the
norms, in `[0, ∞]`. -/
theorem abs_supAverage_le_supAverageEnorm {Ω : Type*} {ξ : ℕ → Ω → ℝ} (ω : Ω) :
    (supAverage ξ ω).abs ≤ supAverageEnorm ξ ω := by
  have hM_le : supAverage ξ ω ≤ (supAverageEnorm ξ ω : EReal) := by
    rw [supAverage]
    exact iSup_le fun n ↦ term_le_supAverageEnorm ξ n ω
  have h0le : (ξ 0 ω : EReal) ≤ supAverage ξ ω := by
    rw [supAverage]
    have hle := le_iSup (fun n : ℕ ↦
      (((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)) 0
    refine le_trans ?_ hle
    norm_num
  have hneg_le : -supAverage ξ ω ≤ (supAverageEnorm ξ ω : EReal) := by
    have hneg : -supAverage ξ ω ≤ -(ξ 0 ω : EReal) := by
      rw [EReal.neg_le_neg_iff]
      exact h0le
    refine hneg.trans ?_
    have h2 : -(ξ 0 ω : EReal) ≤ ((|ξ 0 ω| : ℝ) : EReal) := by
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
      exact neg_le_abs (ξ 0 ω)
    refine h2.trans ?_
    have hx0 : (((0 : ℕ) + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range ((0 : ℕ) + 1), |ξ k ω|) = |ξ 0 ω| := by
      norm_num
    have hcast : ((|ξ 0 ω| : ℝ) : EReal) =
        ((ENNReal.ofReal (((0 : ℕ) + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range ((0 : ℕ) + 1), |ξ k ω|) : ℝ≥0∞) : EReal) := by
      rw [hx0, EReal.coe_ennreal_ofReal, max_eq_left (abs_nonneg _)]
    rw [hcast]
    exact abs_term_le_supAverageEnorm ξ 0 ω
  simpa using EReal.abs_le_toENNReal hM_le hneg_le

/-- A variant of [kallenberg2021], Lemma 25.11, for the maximal average of the norms `‖ξ k‖ₑ`: for a
stationary sequence `ξ`, `r P {sup_n (n + 1)⁻¹ ∑_{k ≤ n} ‖ξ k‖ₑ > 2 r} ≤ ∫⁻_{‖ξ 0‖ₑ > r} ‖ξ 0‖ₑ` for
every `r : ℝ≥0`. -/
theorem mul_measure_supAverageEnorm_gt_le_setLIntegral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : IsStationaryProcess ξ P) (r : ℝ≥0) :
    r * P {ω | (2 * r : ℝ≥0∞) < supAverageEnorm ξ ω} ≤
      ∫⁻ ω in {ω | (r : ℝ≥0∞) < ‖ξ 0 ω‖ₑ}, ‖ξ 0 ω‖ₑ ∂P := by
  have hset : {ω | (2 * r : ℝ≥0∞) < supAverageEnorm ξ ω} =
      {ω | ((2 * r : ℝ) : EReal) < supAverage (fun k ω ↦ |ξ k ω|) ω} :=
    Set.ext fun ω ↦ lt_supAverageEnorm_iff ξ r ω
  have habs : IsStationaryProcess (fun k ω ↦ |ξ k ω|) P := IsStationaryProcess.comp_measurable hξ measurable_norm
  have h := mul_measure_supAverage_gt_le_setLIntegral habs r
  rw [← hset] at h
  refine h.trans_eq ?_
  have hset0 : {ω | (r : ℝ) < |ξ 0 ω|} = {ω | (r : ℝ≥0∞) < ‖ξ 0 ω‖ₑ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.enorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_coe_nnreal (p := r)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg).symm
  rw [hset0]
  congr 1
  funext ω
  exact (Real.enorm_eq_ofReal_abs (ξ 0 ω)).symm

end Tail

end Kallenberg.Internal.ErgodicTheory
