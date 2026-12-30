/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.LintegralMulLogPowOfTail
public import Kallenberg.Internal.ErgodicTheory.LintegralRpowOfTail
public import Kallenberg.Internal.ErgodicTheory.StationarySequenceChecks
public import Kallenberg.Internal.ErgodicTheory.MaximalAverageTailBound

/-! # Auxiliary results ([kallenberg2021], 25.10: maximum inequalities in L^p and L log^m L)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.DominatedErgodicTheorem`. The
tail estimate for the maximal averages is integrated with `lintegral_rpow_le_of_tail` and
`lintegral_mulLogPow_le_of_tail`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.ErgodicTheory

/-- Almost everywhere measurability of the maximal average of the norms. -/
private theorem aemeasurable_supAverageEnorm {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : IsStationaryProcess ξ P) :
    AEMeasurable (supAverageEnorm ξ) P := by
  unfold supAverageEnorm
  refine AEMeasurable.iSup fun n => ?_
  have hsum : AEMeasurable (fun ω => ∑ k ∈ Finset.range (n + 1), ‖ξ k ω‖ₑ) P := by
    let F : ℕ → Ω → ℝ≥0∞ := fun k ω => ‖ξ k ω‖ₑ
    have h := Finset.aemeasurable_sum (Finset.range (n + 1)) (f := F)
      (fun k _ => (IsStationaryProcess.aemeasurable_apply hξ k).enorm)
    have hfun : (∑ k ∈ Finset.range (n + 1), F k) =
        fun ω => ∑ k ∈ Finset.range (n + 1), ‖ξ k ω‖ₑ := by
      funext ω
      simp [F]
    rwa [hfun] at h
  exact hsum.const_mul _

/-- [kallenberg2021], Proposition 25.10 (i): for every `p > 1` there is a constant `C` with
`E |M|^p ≤ C E |ξ_1|^p` for a stationary sequence, where `M = sup_n S_n / n` in `(-∞, ∞]`.
The constant depends on `p` only. -/
theorem exists_lintegral_supAverage_rpow_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {Ω : Type u} {_m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ},
      IsStationaryProcess ξ P → ∫⁻ ω, (supAverage ξ ω).abs ^ p ∂P ≤ C * ∫⁻ ω, ‖ξ 0 ω‖ₑ ^ p ∂P := by
  refine ⟨maximalRpowConstant p, ?_⟩
  intro Ω m P _ ξ hξ
  have hX : AEMeasurable (supAverageEnorm ξ) P := aemeasurable_supAverageEnorm hξ
  have hY : AEMeasurable (fun ω => ‖ξ 0 ω‖ₑ) P :=
    (IsStationaryProcess.aemeasurable_apply hξ 0).enorm
  have hH : ∀ r : ℝ≥0, (r : ℝ≥0∞) * P {ω | (2 * (r : ℝ≥0∞)) < supAverageEnorm ξ ω} ≤
      ∫⁻ ω in {ω | (r : ℝ≥0∞) < ‖ξ 0 ω‖ₑ}, ‖ξ 0 ω‖ₑ ∂P := by
    intro r
    exact mul_measure_supAverageEnorm_gt_le_setLIntegral hξ r
  refine le_trans ?_ (lintegral_rpow_le_of_tail hX hY hH hp)
  refine lintegral_mono fun ω => ?_
  exact ENNReal.rpow_le_rpow (abs_supAverage_le_supAverageEnorm (ξ := ξ) ω) (by linarith : 0 ≤ p)

/-- [kallenberg2021], Proposition 25.10 (ii): for every real `r ≥ 0` there is a constant `C` with
`E(|M| log₊^r |M|) ≤ C (1 + E(|ξ_1| log₊^{r+1} |ξ_1|))` for a stationary sequence, where
`M = sup_n S_n / n` in `(-∞, ∞]`. The constant depends on `r` only. -/
theorem exists_lintegral_mulLogPow_supAverage_le {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ≥0, ∀ {Ω : Type u} {_m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ},
      IsStationaryProcess ξ P → ∫⁻ ω, ENNReal.mulLogPow r (supAverage ξ ω).abs ∂P ≤
        C * (1 + ∫⁻ ω, ENNReal.mulLogPow (r + 1) ‖ξ 0 ω‖ₑ ∂P) := by
  refine ⟨maximalMulLogPowConstant r, ?_⟩
  intro Ω m P _ ξ hξ
  have hX : AEMeasurable (supAverageEnorm ξ) P := aemeasurable_supAverageEnorm hξ
  have hY : AEMeasurable (fun ω => ‖ξ 0 ω‖ₑ) P :=
    (IsStationaryProcess.aemeasurable_apply hξ 0).enorm
  have hH : ∀ s : ℝ≥0, (s : ℝ≥0∞) * P {ω | (2 * (s : ℝ≥0∞)) < supAverageEnorm ξ ω} ≤
      ∫⁻ ω in {ω | (s : ℝ≥0∞) < ‖ξ 0 ω‖ₑ}, ‖ξ 0 ω‖ₑ ∂P := by
    intro s
    exact mul_measure_supAverageEnorm_gt_le_setLIntegral hξ s
  refine le_trans ?_ (lintegral_mulLogPow_le_of_tail hX hY hH hr)
  refine lintegral_mono fun ω => ?_
  exact mulLogPow_mono hr (abs_supAverage_le_supAverageEnorm (ξ := ξ) ω)

/-- The `L log^r L` maximal inequality for the maximal average of the iterates of a measurable
function under a measure-preserving map. -/
theorem lintegral_mulLogPow_iSup_average_iterate_le {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {T : S → S} (hT : MeasurePreserving T μ μ)
    {g : S → ℝ≥0∞} (hg : Measurable g) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ s, ENNReal.mulLogPow r (⨆ n : ℕ, (n + 1 : ℝ≥0∞)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), g (T^[k] s)) ∂μ ≤
      maximalMulLogPowConstant r * (1 + ∫⁻ s, ENNReal.mulLogPow (r + 1) (g s) ∂μ) := by
  by_cases hGint : (∫⁻ s, ENNReal.mulLogPow (r + 1) (g s) ∂μ) = ⊤
  · have hCne : (maximalMulLogPowConstant r : ℝ≥0∞) ≠ 0 :=
      ne_of_gt (ENNReal.coe_pos.mpr (maximalMulLogPowConstant_pos r))
    have hmul : (maximalMulLogPowConstant r : ℝ≥0∞) *
        (1 + ∫⁻ s, ENNReal.mulLogPow (r + 1) (g s) ∂μ) = ⊤ := by
      rw [hGint, add_top, ENNReal.mul_top hCne]
    rw [hmul]
    exact le_top
  have hGint_ne : (∫⁻ s, ENNReal.mulLogPow (r + 1) (g s) ∂μ) ≠ ⊤ := hGint
  have hG_lt : ∀ᵐ s ∂μ, ENNReal.mulLogPow (r + 1) (g s) < ⊤ := by
    refine ae_lt_top' ?_ hGint_ne
    exact (measurable_mulLogPow (r + 1)).comp_aemeasurable hg.aemeasurable
  have hg_ae_fin : ∀ᵐ s ∂μ, g s ≠ ⊤ := by
    filter_upwards [hG_lt] with s hs htop
    rw [htop, mulLogPow_top (by linarith : 0 ≤ r + 1)] at hs
    exact (lt_irrefl ⊤) hs
  have hg_all_ae_fin : ∀ᵐ s ∂μ, ∀ k : ℕ, g (T^[k] s) ≠ ⊤ := by
    refine MeasureTheory.ae_all_iff.mpr fun k => ?_
    exact (hT.iterate k).quasiMeasurePreserving.ae hg_ae_fin
  let ξ : ℕ → S → ℝ := fun k s => (g (T^[k] s)).toReal
  have hξ_stat : IsStationaryProcess ξ μ :=
    isStationaryProcess_comp_iterate (ξ := id) hT.measurable
      ⟨hT.aemeasurable, aemeasurable_id, by simpa using hT.map_eq⟩ hg.ennreal_toReal
  have hX : AEMeasurable (supAverageEnorm ξ) μ := aemeasurable_supAverageEnorm hξ_stat
  have hY : AEMeasurable (fun s => ‖ξ 0 s‖ₑ) μ :=
    (IsStationaryProcess.aemeasurable_apply hξ_stat 0).enorm
  have hH : ∀ rho : ℝ≥0, (rho : ℝ≥0∞) *
        μ {s | (2 * (rho : ℝ≥0∞)) < supAverageEnorm ξ s} ≤
      ∫⁻ s in {s | (rho : ℝ≥0∞) < ‖ξ 0 s‖ₑ}, ‖ξ 0 s‖ₑ ∂μ := by
    intro rho
    exact mul_measure_supAverageEnorm_gt_le_setLIntegral hξ_stat rho
  have hbound := lintegral_mulLogPow_le_of_tail hX hY hH hr
  let supG : S → ℝ≥0∞ := fun s =>
    ⨆ n : ℕ, (n + 1 : ℝ≥0∞)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), g (T^[k] s)
  have hG_eq : supG =ᵐ[μ] supAverageEnorm ξ := by
    filter_upwards [hg_all_ae_fin] with s hs
    have hterm : ∀ k : ℕ, ‖ξ k s‖ₑ = g (T^[k] s) := by
      intro k
      dsimp only [ξ]
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hs k)]
    simp only [supG, supAverageEnorm]
    refine iSup_congr fun n => ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ => (hterm k).symm
  have hY_fun_eq : (fun s => ‖ξ 0 s‖ₑ) =ᵐ[μ] g := by
    filter_upwards [hg_ae_fin] with s hs
    dsimp only [ξ]
    simp only [Function.iterate_zero, id_eq]
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hs]
  have hY_int_eq : ∫⁻ s, ENNReal.mulLogPow (r + 1) ‖ξ 0 s‖ₑ ∂μ =
      ∫⁻ s, ENNReal.mulLogPow (r + 1) (g s) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hY_fun_eq] with s hs
    rw [hs]
  calc
    ∫⁻ s, ENNReal.mulLogPow r (⨆ n : ℕ, (n + 1 : ℝ≥0∞)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), g (T^[k] s)) ∂μ
        = ∫⁻ s, ENNReal.mulLogPow r (supAverageEnorm ξ s) ∂μ := by
            refine lintegral_congr_ae ?_
            filter_upwards [hG_eq] with s hs
            exact congrArg (ENNReal.mulLogPow r) hs
    _ ≤ maximalMulLogPowConstant r *
          (1 + ∫⁻ s, ENNReal.mulLogPow (r + 1) ‖ξ 0 s‖ₑ ∂μ) := hbound
    _ = maximalMulLogPowConstant r *
          (1 + ∫⁻ s, ENNReal.mulLogPow (r + 1) (g s) ∂μ) := by rw [hY_int_eq]

end Kallenberg.Internal.ErgodicTheory
