/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.MartingaleMomentBounds
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Auxiliary results ([kallenberg2021], 18.8: uniform integrability)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Inequalities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-- A continuous local martingale whose paths are almost surely bounded by a fixed integrable
function is a martingale. -/
theorem martingale_of_isLocalMartingale_of_dominated {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P)
    {L : ℝ≥0 → Ω → ℝ} (hL : IsContinuousLocalMartingale 𝓕 P L)
    {G : Ω → ℝ} (hG : Integrable G P) (hbound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖L t ω‖ ≤ G ω) :
    Martingale L 𝓕 P := by
  obtain ⟨τ, hτ, hmart⟩ := hL.toIsLocalMartingale.exists_localizing
  have hL0_int : Integrable (L 0) P :=
    hG.mono' ((hL.stronglyAdapted 0).mono (𝓕.le 0)).aestronglyMeasurable (by
      filter_upwards [hbound] with ω hω
      simpa using hω 0)
  have hstop_mart : ∀ n : ℕ, Martingale (stoppedProcess L (τ n)) 𝓕 P := by
    intro n
    have hconst : Martingale (fun _ : ℝ≥0 => L 0) 𝓕 P :=
      martingale_const_fun 𝓕 P (hL.stronglyAdapted 0) hL0_int
    refine (hmart n |>.add hconst).congr ?_ ?_
    · exact stronglyAdapted_stoppedProcess_of_rc h𝓕 hL.stronglyAdapted
        (hL.continuous.mono fun ω hω => hω.isRightContinuous) (hτ.isStoppingTime n)
    · intro t
      filter_upwards with ω
      simp
  refine ⟨hL.stronglyAdapted, fun i j hij => ?_⟩
  have hli_int : Integrable (L i) P :=
    hG.mono' ((hL.stronglyAdapted i).mono (𝓕.le i)).aestronglyMeasurable (by
      filter_upwards [hbound] with ω hω
      exact hω i)
  have hbound_fs : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖stoppedProcess L (τ n) j ω‖ ≤ G ω := by
    intro n
    filter_upwards [hbound] with ω hω
    exact hω _
  have hbound_gs : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖stoppedProcess L (τ n) i ω‖ ≤ G ω := by
    intro n
    filter_upwards [hbound] with ω hω
    exact hω _
  have hfs_int : ∀ n : ℕ, Integrable (stoppedProcess L (τ n) j) P :=
    fun n => (hstop_mart n).integrable j
  have hgs_int : ∀ n : ℕ, Integrable (stoppedProcess L (τ n) i) P :=
    fun n => (hstop_mart n).integrable i
  have hfs_tend : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => stoppedProcess L (τ n) j ω) atTop (𝓝 (L j ω)) := by
    filter_upwards [hτ.tendsto_top] with ω hω
    refine tendsto_const_nhds.congr' ?_
    have hlt := hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (j : ℝ≥0)))
    filter_upwards [hlt] with n hn
    exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
  have hgs_tend : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => stoppedProcess L (τ n) i ω) atTop (𝓝 (L i ω)) := by
    filter_upwards [hτ.tendsto_top] with ω hω
    refine tendsto_const_nhds.congr' ?_
    have hlt := hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (i : ℝ≥0)))
    filter_upwards [hlt] with n hn
    exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
  have hfg : ∀ n : ℕ, P[stoppedProcess L (τ n) j | 𝓕 i] =ᵐ[P] P[stoppedProcess L (τ n) i | 𝓕 i] := by
    intro n
    exact ((hstop_mart n).condExp_ae_eq hij).trans
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝓕.le i)
        ((hstop_mart n).stronglyMeasurable i) ((hstop_mart n).integrable i))).symm
  have hcond := tendsto_condExp_unique (μ := P) (m := 𝓕 i)
    (fun n : ℕ => stoppedProcess L (τ n) j) (fun n : ℕ => stoppedProcess L (τ n) i)
    (L j) (L i) hfs_int hgs_int hfs_tend hgs_tend G hG G hG hbound_fs hbound_gs hfg
  exact hcond.trans (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝓕.le i)
    (hL.stronglyAdapted i) hli_int))

/-- A family of real functions dominated almost surely by one integrable function is uniformly
integrable. -/
private theorem uniformIntegrable_of_dominated {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} {X : ι → Ω → ℝ} {H : Ω → ℝ}
    (hH : Integrable H P) (hmeas : ∀ i, AEStronglyMeasurable (X i) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ H ω) :
    UniformIntegrable X 1 P := by
  refine uniformIntegrable_of (p := 1) le_rfl ENNReal.one_ne_top hmeas ?_
  intro ε hε
  obtain ⟨M, hM⟩ := (memLp_one_iff_integrable.2 hH).eLpNorm_indicator_norm_ge_le hε
  let C : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hC : (C : ℝ) = max M 0 := rfl
  have hset : {x : Ω | M ≤ (‖H x‖₊ : ℝ)} = {x : Ω | C ≤ ‖H x‖₊} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      rw [← NNReal.coe_le_coe]
      exact max_le_iff.mpr ⟨hx, NNReal.coe_nonneg _⟩
    · intro hx
      rw [← NNReal.coe_le_coe] at hx
      rw [hC] at hx
      exact (max_le_iff.mp hx).1
  refine ⟨C, fun i => ?_⟩
  have hmeas_ind : AEStronglyMeasurable ({x | C ≤ ‖X i x‖₊}.indicator (X i)) P :=
    (hmeas i).indicator₀ (nullMeasurableSet_le aemeasurable_const (hmeas i).nnnorm.aemeasurable)
  have hle := eLpNorm_mono_ae_real (p := 1) (μ := P) (f := {x | C ≤ ‖X i x‖₊}.indicator (X i))
    (g := {x | C ≤ ‖H x‖₊}.indicator H) hmeas_ind ?_
  · refine hle.trans ?_
    rw [← hset]
    exact hM
  filter_upwards [hbound i] with ω hω
  by_cases hx : C ≤ ‖X i ω‖₊
  · have hxH : C ≤ ‖H ω‖₊ := by
      rw [← NNReal.coe_le_coe] at hx ⊢
      have hHnonneg : 0 ≤ H ω := le_trans (norm_nonneg _) hω
      calc (C : ℝ) ≤ ‖X i ω‖ := hx
        _ ≤ H ω := hω
        _ = |H ω| := (abs_of_nonneg hHnonneg).symm
        _ = (‖H ω‖₊ : ℝ) := rfl
    rw [Set.indicator_of_mem (s := {x | C ≤ ‖X i x‖₊}) (a := ω) hx (X i),
      Set.indicator_of_mem (s := {x | C ≤ ‖H x‖₊}) (a := ω) hxH H]
    exact hω
  · rw [Set.indicator_of_notMem (s := {x | C ≤ ‖X i x‖₊}) (a := ω) hx (X i), norm_zero]
    by_cases hHx : C ≤ ‖H ω‖₊
    · rw [Set.indicator_of_mem (s := {x | C ≤ ‖H x‖₊}) (a := ω) hHx H]
      exact le_trans (norm_nonneg _) hω
    · rw [Set.indicator_of_notMem (s := {x | C ≤ ‖H x‖₊}) (a := ω) hHx H]

/-- [kallenberg2021], Corollary 18.8: a continuous local martingale `M`, with quadratic variation
`Q`, such that `E (|M_0| + [M]_∞^{1/2}) < ∞` is a uniformly integrable martingale. -/
theorem martingale_and_uniformIntegrable_of_lintegral_lt_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (hQ : IsCovariation 𝓕 P M M Q)
    (hint : ∫⁻ ω, (‖M 0 ω‖ₑ + terminalValue Q ω ^ (1 / 2 : ℝ)) ∂P < ∞) :
    Martingale M 𝓕 P ∧ UniformIntegrable M 1 P := by
  have hM0_linf : ∫⁻ ω, ‖M 0 ω‖ₑ ∂P < ∞ :=
    lt_of_le_of_lt (lintegral_mono (f := fun ω => ‖M 0 ω‖ₑ)
      (g := fun ω => ‖M 0 ω‖ₑ + terminalValue Q ω ^ (1 / 2 : ℝ))
      (fun ω => le_add_of_nonneg_right zero_le)) hint
  have hQ_linf : ∫⁻ ω, terminalValue Q ω ^ (1 / 2 : ℝ) ∂P < ∞ :=
    lt_of_le_of_lt (lintegral_mono (f := fun ω => terminalValue Q ω ^ (1 / 2 : ℝ))
      (g := fun ω => ‖M 0 ω‖ₑ + terminalValue Q ω ^ (1 / 2 : ℝ))
      (fun ω => le_add_of_nonneg_left zero_le)) hint
  let L : ℝ≥0 → Ω → ℝ := fun t ω => M t ω - M 0 ω
  have hL : IsContinuousLocalMartingale 𝓕 P L := IsContinuousLocalMartingale.sub_initial hM
  have hL0 : ∀ᵐ ω ∂P, L 0 ω = 0 := ae_of_all _ fun ω => by simp [L]
  have hQ' : IsCovariation 𝓕 P L L Q := (isCovariation_sub_initial_iff h𝓕 hM hM).2.mp hQ
  obtain ⟨c, -, hc⟩ := exists_lintegral_totalSup_rpow_le (p := 1) one_pos
  have hineq := (hc Ω m P 𝓕 h𝓕 L Q hL hL0 hQ').1
  have hc_lt : (c : ℝ≥0∞) < ∞ := ENNReal.coe_lt_top
  have hL_linf : ∫⁻ ω, totalSup L ω ∂P < ∞ := by
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hc_lt hQ_linf)
    simpa only [ENNReal.rpow_one] using hineq
  have hL_ad : ∀ t : ℝ≥0, AEMeasurable (L t) P := fun t =>
    ((hL.stronglyAdapted t).mono (𝓕.le t)).aemeasurable
  have htot_meas : AEMeasurable (fun ω => totalSup L ω) P :=
    aemeasurable_totalSup L hL_ad (hL.continuous.mono fun ω hω => hω.isRightContinuous)
  have htot_lt_top : ∀ᵐ ω ∂P, totalSup L ω < ∞ := ae_lt_top' htot_meas hL_linf.ne
  let G : Ω → ℝ := fun ω => (totalSup L ω).toReal
  have hG_int : Integrable G P := integrable_toReal_of_lintegral_ne_top htot_meas hL_linf.ne
  have hL_bound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖L t ω‖ ≤ G ω := by
    filter_upwards [htot_lt_top] with ω hfin
    intro t
    have h1 : ‖L t ω‖ₑ ≤ totalSup L ω := le_iSup (fun s : ℝ≥0 => ‖L s ω‖ₑ) t
    have h2 : (‖L t ω‖ₑ).toReal ≤ (totalSup L ω).toReal := ENNReal.toReal_mono hfin.ne h1
    rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h2
    rwa [Real.norm_eq_abs]
  have hL_mart : Martingale L 𝓕 P :=
    martingale_of_isLocalMartingale_of_dominated h𝓕 hL hG_int hL_bound
  have hM0_int : Integrable (M 0) P :=
    ⟨((hM.stronglyAdapted 0).mono (𝓕.le 0)).aestronglyMeasurable, hM0_linf⟩
  have hM0_mart : Martingale (fun _ : ℝ≥0 => M 0) 𝓕 P :=
    martingale_const_fun 𝓕 P (hM.stronglyAdapted 0) hM0_int
  have hM_mart : Martingale M 𝓕 P := by
    refine (hL_mart.add hM0_mart).congr hM.stronglyAdapted ?_
    intro t
    filter_upwards with ω
    simp [L]
  refine ⟨hM_mart, ?_⟩
  let H : Ω → ℝ := fun ω => G ω + ‖M 0 ω‖
  have hH_int : Integrable H P := hG_int.add hM0_int.norm
  have hM_meas : ∀ t : ℝ≥0, AEStronglyMeasurable (M t) P := fun t =>
    ((hM.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
  have hM_bound : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ‖M t ω‖ ≤ H ω := by
    intro t
    filter_upwards [hL_bound] with ω hω
    calc ‖M t ω‖ = ‖L t ω + M 0 ω‖ := by simp [L]
      _ ≤ ‖L t ω‖ + ‖M 0 ω‖ := norm_add_le _ _
      _ ≤ G ω + ‖M 0 ω‖ := add_le_add_left (hω t) _
  exact uniformIntegrable_of_dominated hH_int hM_meas hM_bound

end Kallenberg.Internal.StochasticCalculus
