/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Internal.LocalTime.OccupationDensityFormula
public import Kallenberg.Internal.LocalTime.UniformLocalTimeLevels
public import Kallenberg.StochasticCalculus.IntegrationByParts
public import Kallenberg.Internal.StochasticCalculus.Partitions
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Brownian.StrongMarkov
public import Kallenberg.Martingale.HittingTimes
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Auxiliary results: Tanaka's local times are the occupation density along the path

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LocalTimeComparison`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

/-! ### Convergence in measure along a law -/

private lemma tendstoInMeasure_comp_of_hasLaw {Ω 𝓧 ι : Type*} {mΩ : MeasurableSpace Ω}
    {m𝓧 : MeasurableSpace 𝓧} {P : Measure Ω} {μ : Measure 𝓧} {X : Ω → 𝓧} (hX : HasLaw X μ P)
    {l : Filter ι} {f : ι → 𝓧 → ℝ} {g : 𝓧 → ℝ} (hf : ∀ i, Measurable (f i)) (hg : Measurable g)
    (h : TendstoInMeasure μ f l g) :
    TendstoInMeasure P (fun i ω ↦ f i (X ω)) l (fun ω ↦ g (X ω)) := by
  rw [tendstoInMeasure_iff_enorm] at h ⊢
  intro ε hε hεtop
  have hmeas (i : ι) : MeasurableSet {x : 𝓧 | ε ≤ ‖f i x - g x‖ₑ} :=
    measurableSet_le measurable_const ((hf i).sub hg).enorm
  have heq (i : ι) : P {ω : Ω | ε ≤ ‖f i (X ω) - g (X ω)‖ₑ} =
      μ {x : 𝓧 | ε ≤ ‖f i x - g x‖ₑ} :=
    hX.measure_eq (hmeas i)
  simp_rw [heq]
  exact h ε hε hεtop

/-! ### The covariation of a path with Brownian law -/

private lemma ae_forall_eq_id_of_isSemimartingaleCovariation {Q : Kernel ℝ (ContinuousPath ℝ)}
    (hQ : IsRealBrownianFamily Q) {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : Ω → ContinuousPath ℝ} {x : ℝ} (hX : HasLaw X (Q x) P) {C : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ (X ω).1 t) (fun t ω ↦ (X ω).1 t) C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, C t ω = (t : ℝ) := by
  classical
  let ν : Measure (ContinuousPath ℝ) := Q x
  have : IsProbabilityMeasure ν :=
    (hQ x).isGaussianProcess.isProbabilityMeasure
  let Y : ℝ≥0 → ContinuousPath ℝ → ℝ := fun t ω ↦ ω.1 t
  let B : ℝ≥0 → ContinuousPath ℝ → ℝ := fun t ω ↦ ω.1 t - x
  have hBm : ∀ t : ℝ≥0, Measurable (B t) := fun t ↦
    ((measurable_pi_apply t).comp measurable_subtype_coe).sub measurable_const
  have hB_indep : HasIndepFutureIncrements B (Filtration.induced B hBm) ν :=
    Kallenberg.hasIndepFutureIncrements_induced_real hBm (hQ x)
  let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace (ContinuousPath ℝ) ν)) :=
    (Filtration.induced B hBm).augmentation ν
  have : IsProbabilityMeasure ν.completion :=
    ⟨by change ν Set.univ = 1; exact measure_univ⟩
  have : 𝓖.IsRightContinuous :=
    (Kallenberg.Internal.Martingale.augmentation_isLeast (Filtration.induced B hBm) ν).1.1
  have h𝓖_complete : 𝓖.IsCompleteFor ν.completion :=
    (Kallenberg.Internal.Martingale.augmentation_isLeast (Filtration.induced B hBm) ν).1.2.1
  have hB_aug : HasIndepFutureIncrements B 𝓖 ν.completion :=
    Kallenberg.Internal.BrownianCalculus.hasIndepFutureIncrements_augmentation (hQ x).cont hB_indep
  have hQx : IsBrownianReal B ν.completion := Kallenberg.Internal.BrownianCalculus.isBrownianReal_completion (hQ x)
  have hB_cov := Kallenberg.isCovariation_brownian (P := ν.completion) (𝓕 := 𝓖) (B := B) hQx hB_aug
  have hBdec : IsContinuousSemimartingaleDecomposition 𝓖 ν.completion B B (fun _ _ ↦ (0 : ℝ)) :=
    { adapted := hB_aug.adapted
      isContinuousLocalMartingale := hB_cov.1
      adapted_variation := adapted_const 𝓖 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := by
        filter_upwards with ω
        exact MonotoneOn.locallyBoundedVariationOn (s := Set.univ)
          ((monotone_const : Monotone fun _ : ℝ≥0 ↦ (0 : ℝ)).monotoneOn Set.univ)
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hB_covSM : IsSemimartingaleCovariation 𝓖 ν.completion B B (fun t _ ↦ (t : ℝ)) :=
    ⟨B, fun _ _ ↦ (0 : ℝ), B, fun _ _ ↦ (0 : ℝ), hBdec, hBdec, hB_cov.2⟩
  have hY_meas : ∀ s : ℝ≥0, Measurable (Y s) := fun s ↦
    (measurable_pi_apply s).comp measurable_subtype_coe
  have hrat : ∀ q : ℚ≥0, C (q : ℝ≥0) =ᵐ[P] fun _ ↦ ((q : ℝ≥0) : ℝ) := by
    intro q
    let t : ℝ≥0 := q
    let s : ℕ → ℕ → ℝ≥0 := fun n k ↦ dyadicPartition t n k
    let FΩ : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (2 ^ n),
      ((X ω).1 (s n (k + 1)) - (X ω).1 (s n k)) * ((X ω).1 (s n (k + 1)) - (X ω).1 (s n k))
    let Fc : ℕ → ContinuousPath ℝ → ℝ := fun n y ↦ ∑ k ∈ Finset.range (2 ^ n),
      (Y (s n (k + 1)) y - Y (s n k) y) * (Y (s n (k + 1)) y - Y (s n k) y)
    let FB : ℕ → ContinuousPath ℝ → ℝ := fun n y ↦ ∑ k ∈ Finset.range (2 ^ n),
      (B (s n (k + 1)) y - B (s n k) y) * (B (s n (k + 1)) y - B (s n k) y)
    have hFΩ_lim : TendstoInMeasure P FΩ atTop (fun ω ↦ C t ω) :=
      tendstoInMeasure_sum_increments h𝓕 hC (fun n ↦ dyadicPartition_zero t n)
        (fun n ↦ dyadicPartition_top t n) (fun n k _ ↦ dyadicPartition_mono t n (Nat.le_succ k))
        (tendsto_dyadicPartition_mesh t)
    have hFB_lim : TendstoInMeasure ν FB atTop (fun _ ↦ (t : ℝ)) := by
      have h : TendstoInMeasure ν.completion FB atTop (fun _ ↦ (t : ℝ)) :=
        tendstoInMeasure_sum_increments h𝓖_complete hB_covSM
          (fun n ↦ dyadicPartition_zero t n) (fun n ↦ dyadicPartition_top t n)
          (fun n k _ ↦ dyadicPartition_mono t n (Nat.le_succ k)) (tendsto_dyadicPartition_mesh t)
      exact h
    have hFB_Fc : ∀ n y, FB n y = Fc n y := by
      intro n y
      simp only [FB, Fc]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Y, B]
      ring
    have hFc_lim : TendstoInMeasure ν Fc atTop (fun _ ↦ (t : ℝ)) :=
      hFB_lim.congr_left fun n ↦ Eventually.of_forall fun y ↦ hFB_Fc n y
    have hFc_meas : ∀ n, Measurable (Fc n) := by
      intro n
      refine Finset.measurable_sum _ fun k _ ↦ ?_
      exact ((hY_meas _).sub (hY_meas _)).mul ((hY_meas _).sub (hY_meas _))
    have hFc_const_meas : Measurable (fun _ : ContinuousPath ℝ ↦ (t : ℝ)) := measurable_const
    have hFΩ_lim_id : TendstoInMeasure P (fun n ω ↦ Fc n (X ω)) atTop (fun _ ↦ (t : ℝ)) :=
      tendstoInMeasure_comp_of_hasLaw (μ := ν) (f := Fc) (g := fun _ : ContinuousPath ℝ ↦ (t : ℝ))
        hX hFc_meas hFc_const_meas hFc_lim
    have hFΩ_eq : (fun n ω ↦ Fc n (X ω)) = FΩ := by
      funext n ω
      simp only [Fc, FΩ, Y]
    rw [hFΩ_eq] at hFΩ_lim_id
    exact tendstoInMeasure_ae_unique hFΩ_lim hFΩ_lim_id
  have hrat_all : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, C (q : ℝ≥0) ω = ((q : ℝ≥0) : ℝ) :=
    ae_all_iff.2 fun q ↦ hrat q
  obtain ⟨M, A, N, B', -, -, hCovMN⟩ := hC
  have hC_cont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ C t ω := hCovMN.continuous
  filter_upwards [hrat_all, hC_cont] with ω hrat_ω hcont
  intro t
  obtain ⟨u, -, hu_gt, hu_lim⟩ := Real.exists_seq_rat_strictAnti_tendsto (t : ℝ)
  let qn : ℕ → ℚ≥0 := fun n ↦ ⟨u n, Rat.cast_nonneg.mp (le_of_lt (lt_of_le_of_lt (NNReal.coe_nonneg t) (hu_gt n)))⟩
  have hqn_coe : (fun n : ℕ ↦ ((qn n : ℝ≥0) : ℝ)) = fun n ↦ (u n : ℝ) := by
    funext n
    rfl
  have hqn_lim_coe : Tendsto (fun n : ℕ ↦ ((qn n : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    rw [hqn_coe]
    exact hu_lim
  have hqn_lim : Tendsto (fun n : ℕ ↦ (qn n : ℝ≥0)) atTop (𝓝 t) :=
    tendsto_subtype_rng.2 hqn_lim_coe
  have hleft : Tendsto (fun n : ℕ ↦ C (qn n : ℝ≥0) ω) atTop (𝓝 (C t ω)) :=
    (hcont.tendsto t).comp hqn_lim
  have hright : Tendsto (fun n : ℕ ↦ C (qn n : ℝ≥0) ω) atTop (𝓝 (t : ℝ)) := by
    have hseq : (fun n : ℕ ↦ C (qn n : ℝ≥0) ω) = fun n : ℕ ↦ ((qn n : ℝ≥0) : ℝ) := by
      funext n
      exact hrat_ω (qn n)
    rw [hseq]
    exact hqn_lim_coe
  exact tendsto_nhds_unique hleft hright

/-! ### Comparing the occupation densities -/

/-- The restrictions of Lebesgue measure on `ℝ≥0` to `(0, t]` and `[0, t]` agree. -/
private lemma restrict_Ioc_zero_eq_restrict_Iic (t : ℝ≥0) :
    lebesgueNNReal.restrict (Set.Ioc 0 t) = lebesgueNNReal.restrict (Set.Iic t) := by
  apply Measure.restrict_congr_set
  have hDnull : lebesgueNNReal (Set.Iic t \ Set.Ioc 0 t) = 0 := by
    refine measure_mono_null (t := ({0} : Set ℝ≥0)) ?_ (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
    intro a ha
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, Set.mem_singleton_iff] at ha ⊢
    by_contra ha0
    exact ha.2 ⟨pos_iff_ne_zero.2 ha0, ha.1⟩
  rw [Filter.EventuallyEqSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hDnull] with a ha
  refine propext ⟨fun h ↦ h.2, fun hia ↦ ?_⟩
  by_contra hnot
  exact ha ⟨hia, hnot⟩

/-- Check of `IsOccupationDensityField` against the local times defined by Tanaka's formula: let `X`
be a process with the law of Brownian motion started at `x`, on a filtered space that satisfies the
usual conditions, and let `L'` be a regular version of its semi-martingale local times. Almost
surely `L'` is the occupation density field `L` along the path of `X`, for all levels and times
together. -/
theorem ae_forall_eq_of_isSemimartingaleLocalTimeField_of_isOccupationDensityField
    {Q : Kernel ℝ (ContinuousPath ℝ)} {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ}
    (hQ : IsRealBrownianFamily Q) (hL : IsOccupationDensityField Q L) {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : Ω → ContinuousPath ℝ} {x : ℝ} (hX : HasLaw X (Q x) P)
    {L' : ℝ → ℝ≥0 → Ω → ℝ} (hL' : IsSemimartingaleLocalTimeField 𝓕 P (fun t ω ↦ (X ω).1 t) L') :
    ∀ᵐ ω ∂P, ∀ y t, L' y t ω = L y t (X ω) := by
  classical
  let Xproc : ℝ≥0 → Ω → ℝ := fun t ω ↦ (X ω).1 t
  have hXsm : IsContinuousSemimartingale 𝓕 P Xproc := isContinuousSemimartingale_of_isSemimartingaleLocalTimeField h𝓕 hL'
  obtain ⟨C, hC⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 hXsm hXsm).1
  have hC_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, C t ω = (t : ℝ) :=
    ae_forall_eq_id_of_isSemimartingaleCovariation hQ h𝓕 hX hC
  have hη : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, clockOccupationMeasure Xproc C t ω ≪ volume ∧
      clockOccupationMeasure Xproc C t ω =
        volume.withDensity fun y ↦ ENNReal.ofReal (L' y t ω) :=
    ae_clockOccupationMeasure_eq_withDensity_of_isSemimartingaleLocalTimeField h𝓕 hL' hC
  have hL_nonneg : ∀ᵐ ω ∂P, ∀ y t, 0 ≤ L y t (X ω) := by
    have h := hL.ae_nonneg x
    rw [← hX.map_eq] at h
    exact ae_of_ae_map hX.aemeasurable h
  have hL_cont : ∀ᵐ ω ∂P, Continuous fun p : ℝ × ℝ≥0 ↦ L p.1 p.2 (X ω) := by
    have h := hL.ae_continuous x
    rw [← hX.map_eq] at h
    exact ae_of_ae_map hX.aemeasurable h
  have hL_map : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (lebesgueNNReal.restrict (Set.Iic t)).map (X ω).1 =
        volume.withDensity fun y ↦ ENNReal.ofReal (L y t (X ω)) := by
    have h := hL.ae_map_eq_withDensity x
    rw [← hX.map_eq] at h
    exact ae_of_ae_map hX.aemeasurable h
  have hL'_cadlag : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IsCadlag fun a ↦ L' a t ω :=
    ae_isCadlag_level_of_isSemimartingaleLocalTimeField hL'
  have hL'_nonneg : ∀ᵐ ω ∂P, ∀ y t, 0 ≤ L' y t ω := by
    filter_upwards [ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓕 hL']
      with ω hω
    intro y t
    rw [← (hω.1 y).1]
    exact (hω.1 y).2.1 (zero_le : (0 : ℝ≥0) ≤ t)
  filter_upwards [hC_eq, hη, hL_nonneg, hL_cont, hL_map, hL'_cadlag, hL'_nonneg]
    with ω hCω hηω hLnonnegω hLcontω hLmapω hcadω hL'nonnegω
  intro y t
  have hη_eq : clockOccupationMeasure Xproc (fun s _ ↦ (s : ℝ)) t ω =
      volume.withDensity fun y ↦ ENNReal.ofReal (L' y t ω) := by
    have hCpath : (fun s : ℝ≥0 ↦ C s ω) = fun s : ℝ≥0 ↦ (s : ℝ) := funext hCω
    have hclock : clockOccupationMeasure Xproc C t ω =
        clockOccupationMeasure Xproc (fun s _ ↦ (s : ℝ)) t ω := by
      unfold clockOccupationMeasure
      rw [hCpath]
    exact hclock.symm.trans (hηω t).2
  have hocc : (lebesgueNNReal.restrict (Set.Ioc 0 t)).map (X ω).1 =
      volume.withDensity (fun y ↦ ENNReal.ofReal (L' y t ω)) := by
    rw [← hη_eq]
    unfold clockOccupationMeasure
    rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal]
  have hIoc_Iic : lebesgueNNReal.restrict (Set.Ioc 0 t) = lebesgueNNReal.restrict (Set.Iic t) :=
    restrict_Ioc_zero_eq_restrict_Iic t
  have hwith_eq : volume.withDensity (fun y ↦ ENNReal.ofReal (L' y t ω)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (L y t (X ω))) := by
    calc
      volume.withDensity (fun y ↦ ENNReal.ofReal (L' y t ω))
          = (lebesgueNNReal.restrict (Set.Ioc 0 t)).map (X ω).1 := hocc.symm
      _ = (lebesgueNNReal.restrict (Set.Iic t)).map (X ω).1 := by rw [hIoc_Iic]
      _ = volume.withDensity (fun y ↦ ENNReal.ofReal (L y t (X ω))) := hLmapω t
  have hL'meas : Measurable fun a : ℝ ↦ L' a t ω :=
    measurable_of_isRightContinuous_real (hcadω t).isRightContinuous
  have hLcont_t : Continuous fun a : ℝ ↦ L a t (X ω) :=
    hLcontω.comp (continuous_id.prodMk continuous_const)
  have hae_enn : (fun y : ℝ ↦ ENNReal.ofReal (L' y t ω)) =ᵐ[volume]
      (fun y : ℝ ↦ ENNReal.ofReal (L y t (X ω))) :=
    (withDensity_eq_iff_of_sigmaFinite (hL'meas.ennreal_ofReal.aemeasurable)
      (hLcont_t.measurable.ennreal_ofReal.aemeasurable)).1 hwith_eq
  have hae_real : (fun y : ℝ ↦ L' y t ω) =ᵐ[volume]
      (fun y : ℝ ↦ L y t (X ω)) := by
    filter_upwards [hae_enn] with a ha
    exact (ENNReal.ofReal_eq_ofReal_iff (hL'nonnegω a t) (hLnonnegω a t)).1 ha
  have hN0 : volume {a : ℝ | L' a t ω ≠ L a t (X ω)} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae_real] with a ha hne
    exact hne ha
  have hex : ∀ n : ℕ, ∃ a : ℝ, y < a ∧ a < y + 1 / ((n : ℝ) + 1) ∧
      L' a t ω = L a t (X ω) := by
    intro n
    by_contra h
    push Not at h
    have hsub : Set.Ioo y (y + 1 / ((n : ℝ) + 1)) ⊆ {a : ℝ | L' a t ω ≠ L a t (X ω)} := by
      intro a ha
      exact h a ha.1 ha.2
    have hzero : volume (Set.Ioo y (y + 1 / ((n : ℝ) + 1))) = 0 :=
      measure_mono_null hsub hN0
    rw [Real.volume_Ioo] at hzero
    have hpos : (0 : ℝ) < y + 1 / ((n : ℝ) + 1) - y := by
      rw [add_sub_cancel_left]
      positivity
    exact (ENNReal.ofReal_pos.mpr hpos).ne' hzero
  choose a ha_pos ha_lt ha_eq using hex
  have ha_lim : Tendsto a atTop (𝓝 y) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hupper : Tendsto (fun n : ℕ ↦ y + 1 / ((n : ℝ) + 1)) atTop (𝓝 y) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ y) atTop (𝓝 y)).add h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ (ha_pos n).le) (fun n ↦ (ha_lt n).le)
  have hL'_seq : Tendsto (fun n : ℕ ↦ L' (a n) t ω) atTop (𝓝 (L' y t ω)) := by
    have hwithin : Tendsto a atTop (𝓝[>] y) :=
      tendsto_nhdsWithin_iff.2 ⟨ha_lim, Eventually.of_forall fun n ↦ ha_pos n⟩
    exact ((hcadω t).isRightContinuous y).tendsto.comp hwithin
  have hL_seq : Tendsto (fun n : ℕ ↦ L (a n) t (X ω)) atTop (𝓝 (L y t (X ω))) :=
    (hLcont_t.tendsto y).comp ha_lim
  have hseq : (fun n : ℕ ↦ L' (a n) t ω) = fun n : ℕ ↦ L (a n) t (X ω) :=
    funext fun n ↦ ha_eq n
  rw [hseq] at hL'_seq
  exact tendsto_nhds_unique hL'_seq hL_seq

end Kallenberg.Internal.LocalTime
