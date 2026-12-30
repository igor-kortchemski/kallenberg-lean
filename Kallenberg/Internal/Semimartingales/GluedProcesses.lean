/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities
public import Kallenberg.Internal.Semimartingales.StoppedPaths
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.Semimartingales.CadlagPaths

/-! # Processes glued along a localizing sequence

For times `ρ 0 ≤ ρ 1 ≤ …` which tend to `∞` and processes `Z k`, the process whose increment on
`(ρ k, ρ (k + 1)]` is that of `Z k`: its paths, and the local martingale property. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The process whose increment on `(ρ k, ρ (k + 1)]` is that of `Z k`, for every `k`. -/
noncomputable def gluedProcess (ρ : ℕ → Ω → WithTop ℝ≥0) (Z : ℕ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' k, (stoppedProcess (Z k) (ρ (k + 1)) t ω - stoppedProcess (Z k) (ρ k) t ω)

variable {ρ : ℕ → Ω → WithTop ℝ≥0} {Z Z' : ℕ → ℝ≥0 → Ω → ℝ}

/-- Up to the time `ρ j`, the glued process is a sum of `j` increments. -/
theorem gluedProcess_eq_sum {ω : Ω} (hm : Monotone fun k ↦ ρ k ω) {j : ℕ} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ ρ j ω) :
    gluedProcess ρ Z t ω = ∑ k ∈ Finset.range j, (stoppedProcess (Z k) (ρ (k + 1)) t ω - stoppedProcess (Z k) (ρ k) t ω) := by
  refine tsum_eq_sum fun k hk ↦ ?_
  have h1 : j ≤ k := by simpa using hk
  rw [stoppedProcess_eq_of_le (ht.trans (hm (h1.trans k.le_succ))), stoppedProcess_eq_of_le (ht.trans (hm h1)), sub_self]

/-- The glued process stopped at `ρ j` is a sum of `j` increments, at every time. -/
theorem stoppedProcess_gluedProcess {ω : Ω} (hm : Monotone fun k ↦ ρ k ω) (j : ℕ) (t : ℝ≥0) :
    stoppedProcess (gluedProcess ρ Z) (ρ j) t ω =
      ∑ k ∈ Finset.range j, (stoppedProcess (Z k) (ρ (k + 1)) t ω - stoppedProcess (Z k) (ρ k) t ω) := by
  have h1 := coe_untopA_min t (ρ j ω)
  have h2 {i : ℕ} (hi : i ≤ j) (X : ℝ≥0 → Ω → ℝ) :
      stoppedProcess X (ρ i) (min (t : WithTop ℝ≥0) (ρ j ω)).untopA ω = stoppedProcess X (ρ i) t ω := by
    simp only [stoppedProcess]
    rw [h1, min_assoc, min_eq_right (hm hi)]
  rw [stoppedProcess, gluedProcess_eq_sum hm (j := j) (by rw [h1]; exact min_le_right _ _)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h3 : k < j := by simpa using hk
  rw [h2 h3, h2 h3.le]

/-- Times which tend to `∞` exceed every finite time. -/
theorem exists_coe_lt_of_tendsto_top {ω : Ω} (ht : Tendsto (fun k ↦ ρ k ω) atTop (𝓝 ⊤)) (t : ℝ≥0) : ∃ j, (t : WithTop ℝ≥0) < ρ j ω :=
  (ht.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists

/-- The pieces of a process `M` stopped at the times `ρ (k + 1)` are glued to `M - M 0`. -/
theorem gluedProcess_stoppedProcess {ω : Ω} (hm : Monotone fun k ↦ ρ k ω) (ht : Tendsto (fun k ↦ ρ k ω) atTop (𝓝 ⊤)) (h0 : ρ 0 ω = 0)
    (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : gluedProcess ρ (fun k ↦ stoppedProcess M (ρ (k + 1))) t ω = M t ω - M 0 ω := by
  obtain ⟨j, hj⟩ := exists_coe_lt_of_tendsto_top ht t
  have h1 (k : ℕ) : stoppedProcess (stoppedProcess M (ρ (k + 1))) (ρ (k + 1)) t ω -
      stoppedProcess (stoppedProcess M (ρ (k + 1))) (ρ k) t ω = stoppedProcess M (ρ (k + 1)) t ω - stoppedProcess M (ρ k) t ω := by
    rw [stoppedProcess_stoppedProcess, stoppedProcess_stoppedProcess, inf_idem,
      stoppedProcess_congr_time (σ := ρ k ⊓ ρ (k + 1)) (τ := ρ k) (inf_eq_left.2 (hm k.le_succ))]
  rw [gluedProcess_eq_sum hm hj.le, Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_range_sub fun k ↦ stoppedProcess M (ρ k) t ω,
    stoppedProcess_eq_of_le hj.le, stoppedProcess_eq_of_ge (by rw [h0]; exact zero_le), h0]
  rfl

/-- The difference of two glued processes is glued from the differences. -/
theorem gluedProcess_sub {ω : Ω} (hm : Monotone fun k ↦ ρ k ω) (ht : Tendsto (fun k ↦ ρ k ω) atTop (𝓝 ⊤)) (t : ℝ≥0) :
    gluedProcess ρ Z t ω - gluedProcess ρ Z' t ω = gluedProcess ρ (fun k t ω ↦ Z k t ω - Z' k t ω) t ω := by
  obtain ⟨j, hj⟩ := exists_coe_lt_of_tendsto_top ht t
  rw [gluedProcess_eq_sum hm hj.le, gluedProcess_eq_sum hm hj.le, gluedProcess_eq_sum hm hj.le, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [stoppedProcess]
  ring

/-- The total supremum of a glued process is at most twice the sum of the total suprema of the
pieces. -/
theorem totalSup_gluedProcess_le {ω : Ω} (hm : Monotone fun k ↦ ρ k ω) (ht : Tendsto (fun k ↦ ρ k ω) atTop (𝓝 ⊤)) :
    totalSup (gluedProcess ρ Z) ω ≤ ∑' k, 2 * totalSup (Z k) ω := by
  refine iSup_le fun t ↦ ?_
  obtain ⟨j, hj⟩ := exists_coe_lt_of_tendsto_top ht t
  rw [gluedProcess_eq_sum hm hj.le]
  refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans (ENNReal.sum_le_tsum (Finset.range j)))
  rw [two_mul]
  exact enorm_sub_le.trans (add_le_add (le_iSup (fun t ↦ ‖Z k t ω‖ₑ) _) (le_iSup (fun t ↦ ‖Z k t ω‖ₑ) _))

/-- Continuity at all times follows from the continuity of the stopped paths. -/
theorem continuous_of_forall_stoppedProcess {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (ht : Tendsto (fun k ↦ ρ k ω) atTop (𝓝 ⊤))
    (h : ∀ j, Continuous fun t ↦ stoppedProcess X (ρ j) t ω) : Continuous fun t ↦ X t ω := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  obtain ⟨j, hj⟩ := exists_coe_lt_of_tendsto_top ht (t + 1)
  refine (h j).continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds (lt_add_one t)] with s hs
  have h1 : (s : WithTop ℝ≥0) ≤ ((t + 1 : ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_le_coe.2 (le_of_lt hs)
  exact stoppedProcess_eq_of_le (h1.trans hj.le)

/-- A process glued from continuous paths has a continuous path. -/
theorem continuous_gluedProcess {ω : Ω} (hm : Monotone fun k ↦ ρ k ω) (ht : Tendsto (fun k ↦ ρ k ω) atTop (𝓝 ⊤))
    (h : ∀ k, Continuous fun t ↦ Z k t ω) : Continuous fun t ↦ gluedProcess ρ Z t ω := by
  refine continuous_of_forall_stoppedProcess ht fun j ↦ ?_
  simp only [stoppedProcess_gluedProcess hm]
  exact continuous_finsetSum _ fun k _ ↦ (Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess (h k) _).sub (Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess (h k) _)

/-- A process glued from processes with càdlàg paths has almost surely càdlàg paths. -/
theorem ae_isCadlag_gluedProcess (hρ : IsLocalizingSequence 𝓕 ρ P) (h : ∀ k, ∀ᵐ ω ∂P, IsCadlag fun t ↦ Z k t ω) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦ gluedProcess ρ Z t ω := by
  refine ae_isCadlag_of_forall_stoppedProcess hρ fun j ↦ ?_
  filter_upwards [hρ.mono, ae_all_iff.2 h] with ω h1 h2
  simp only [stoppedProcess_gluedProcess h1]
  exact isCadlag_finsetSum _ fun k _ ↦ (isCadlag_stoppedProcess (h2 k) _).fun_sub (isCadlag_stoppedProcess (h2 k) _)

/-- A process glued from processes of locally finite variation is of locally finite variation. -/
theorem hasLocallyFiniteVariation_gluedProcess (hρ : IsLocalizingSequence 𝓕 ρ P) (h : ∀ k, HasLocallyFiniteVariation P (Z k)) :
    HasLocallyFiniteVariation P (gluedProcess ρ Z) := by
  have h1 (j : ℕ) : HasLocallyFiniteVariation P fun t ω ↦
      ∑ k ∈ Finset.range j, (stoppedProcess (Z k) (ρ (k + 1)) t ω - stoppedProcess (Z k) (ρ k) t ω) := by
    induction j with
    | zero =>
      refine .of_forall fun ω ↦ ?_
      simpa using locallyBoundedVariationOn_of_monotone (monotone_const (c := (0 : ℝ)))
    | succ j ih =>
      simp only [Finset.sum_range_succ]
      exact hasLocallyFiniteVariation_add ih (hasLocallyFiniteVariation_sub (hasLocallyFiniteVariation_stoppedProcess (h j))
        (hasLocallyFiniteVariation_stoppedProcess (h j)))
  filter_upwards [hρ.mono, hρ.tendsto_top, ae_all_iff.2 h1] with ω h2 h3 h4 a b _ _
  obtain ⟨j, hj⟩ := exists_coe_lt_of_tendsto_top h3 b
  rw [BoundedVariationOn, eVariationOn.eq_of_edist_zero_on]
  · exact h4 j a b (Set.mem_univ a) (Set.mem_univ b)
  · intro t ht
    rw [gluedProcess_eq_sum h2 ((WithTop.coe_le_coe.2 ht.2.2).trans hj.le)]
    exact edist_self _

/-- A process glued from local martingales with càdlàg paths is a local martingale. -/
theorem isLocalMartingale_gluedProcess [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hρ : IsLocalizingSequence 𝓕 ρ P) (h : ∀ k, IsLocalMartingale 𝓕 P (Z k)) (hc : ∀ k, ∀ᵐ ω ∂P, IsCadlag fun t ↦ Z k t ω) :
    IsLocalMartingale 𝓕 P (gluedProcess ρ Z) := by
  have hW (k : ℕ) : IsLocalMartingale 𝓕 P fun t ω ↦ stoppedProcess (Z k) (ρ (k + 1)) t ω - stoppedProcess (Z k) (ρ k) t ω := by
    have hrc := (hc k).mono fun ω h ↦ h.isRightContinuous
    exact IsLocalMartingale.sub h𝓕 (isLocalMartingale_stoppedProcess h𝓕 (h k) hrc (hρ.isStoppingTime _))
      (isLocalMartingale_stoppedProcess h𝓕 (h k) hrc (hρ.isStoppingTime _))
      (hrc.mono fun ω h ↦ isRightContinuous_stoppedProcess h _) (hrc.mono fun ω h ↦ isRightContinuous_stoppedProcess h _)
  have hWc : ∀ᵐ ω ∂P, ∀ k, IsCadlag fun t ↦ stoppedProcess (Z k) (ρ (k + 1)) t ω - stoppedProcess (Z k) (ρ k) t ω :=
    ae_all_iff.2 fun k ↦ (hc k).mono fun ω h ↦ (isCadlag_stoppedProcess h _).fun_sub (isCadlag_stoppedProcess h _)
  have h1 (j : ℕ) : IsLocalMartingale 𝓕 P fun t ω ↦
      ∑ k ∈ Finset.range j, (stoppedProcess (Z k) (ρ (k + 1)) t ω - stoppedProcess (Z k) (ρ k) t ω) := by
    induction j with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact isLocalMartingale_of_martingale (martingale_zero ℝ 𝓕 P)
    | succ j ih =>
      simp only [Finset.sum_range_succ]
      exact IsLocalMartingale.add h𝓕 ih (hW j) (hWc.mono fun ω h ↦ (isCadlag_finsetSum _ fun k _ ↦ h k).isRightContinuous)
        (hWc.mono fun ω h ↦ (h j).isRightContinuous)
  refine (isLocalMartingale_iff_forall_stoppedProcess h𝓕 ((ae_isCadlag_gluedProcess hρ hc).mono fun ω h ↦ h.isRightContinuous) hρ).2
    fun j ↦ IsLocalMartingale.congr_indistinguishable h𝓕 (h1 j) ?_
  filter_upwards [hρ.mono] with ω h2 t using (stoppedProcess_gluedProcess h2 j t).symm

/-- A bound of the squared total supremum of the difference of two glued processes by those of the
pieces. -/
theorem lintegral_totalSup_gluedProcess_sub_le (hρ : IsLocalizingSequence 𝓕 ρ P) {c : ℝ≥0∞}
    (hZ : ∀ k, AEMeasurable (fun ω ↦ totalSup (fun t ω ↦ Z k t ω - Z' k t ω) ω) P)
    (h : ∀ k, ∫⁻ ω, totalSup (fun t ω ↦ Z k t ω - Z' k t ω) ω ^ 2 ∂P ≤ (4 ^ (k + 2))⁻¹ * (2⁻¹ ^ (k + 1) * c)) :
    ∫⁻ ω, totalSup (fun t ω ↦ gluedProcess ρ Z t ω - gluedProcess ρ Z' t ω) ω ^ 2 ∂P ≤ c := by
  calc ∫⁻ ω, totalSup (fun t ω ↦ gluedProcess ρ Z t ω - gluedProcess ρ Z' t ω) ω ^ 2 ∂P
      ≤ ∫⁻ ω, ∑' k, 4 ^ (k + 2) * totalSup (fun t ω ↦ Z k t ω - Z' k t ω) ω ^ 2 ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hρ.mono, hρ.tendsto_top] with ω h1 h2
        have h3 : totalSup (fun t ω ↦ gluedProcess ρ Z t ω - gluedProcess ρ Z' t ω) ω =
            totalSup (gluedProcess ρ fun k t ω ↦ Z k t ω - Z' k t ω) ω :=
          iSup_congr fun t ↦ congrArg _ (gluedProcess_sub h1 h2 t)
        rw [h3]
        refine (pow_le_pow_left' (totalSup_gluedProcess_le h1 h2) 2).trans ((sq_tsum_le_tsum_four_pow_mul_sq _).trans_eq (tsum_congr fun k ↦ ?_))
        rw [mul_pow, ← mul_assoc, pow_succ 4 (k + 1)]
        norm_num
    _ = ∑' k, 4 ^ (k + 2) * ∫⁻ ω, totalSup (fun t ω ↦ Z k t ω - Z' k t ω) ω ^ 2 ∂P := by
        rw [lintegral_tsum fun k ↦ ((hZ k).pow_const 2).const_mul _]
        exact tsum_congr fun k ↦ lintegral_const_mul' _ _ (by finiteness)
    _ ≤ ∑' k : ℕ, 2⁻¹ ^ (k + 1) * c := by
        refine ENNReal.tsum_le_tsum fun k ↦ (mul_le_mul_right (h k) _).trans_eq ?_
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
    _ = c := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

end Kallenberg.Internal.Semimartingales
