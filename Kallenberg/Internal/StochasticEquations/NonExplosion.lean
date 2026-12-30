/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.GronwallInequality
public import Kallenberg.Internal.StochasticCalculus.MartingaleMomentBounds
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.BrownianIntegralRepresentation
public import Kallenberg.Internal.LimitTheorems.Convergence
public import Kallenberg.Internal.Compensator.StrictPast
public import Kallenberg.Internal.StochasticEquations.SolutionPathSpace
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities

/-! # No explosion under linear growth

Used for the statements of `Kallenberg.StochasticEquations.StrongSolutions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

open ContinuousMap

namespace Kallenberg.Internal.StochasticEquations

open Kallenberg.Internal.StochasticCalculus

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-! ### The integral with respect to a stopped Brownian motion -/

/-- The path measure of `s ↦ min s τ` is Lebesgue measure restricted to the times up to `τ`. -/
private lemma pathMeasure_min_time (τ : WithTop ℝ≥0) :
    pathMeasure (fun s : ℝ≥0 ↦ (((min (s : WithTop ℝ≥0) τ).untopA : ℝ≥0) : ℝ)) =
      lebesgueNNReal.restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ} := by
  cases τ with
  | top =>
    have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ :=
      Set.eq_univ_of_forall fun s ↦ (le_top : (s : WithTop ℝ≥0) ≤ ⊤)
    rw [hset, Measure.restrict_univ]
    simp only [untopA_min_top]
    exact Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal
  | coe c =>
    have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} = Set.Iic c := by
      ext s
      exact WithTop.coe_le_coe
    rw [hset]
    simp only [untopA_min_coe]
    have hmono : Monotone fun s : ℝ≥0 ↦ ((min s c : ℝ≥0) : ℝ) :=
      fun a b hab ↦ NNReal.coe_mono (min_le_min_right c hab)
    have hc : Continuous fun s : ℝ≥0 ↦ ((min s c : ℝ≥0) : ℝ) := by fun_prop
    have hspec := Kallenberg.Internal.Compensator.pathMeasure_spec hmono hc.isRightContinuous
    refine Kallenberg.Internal.BrownianCalculus.measure_eq_of_Ioc_zero ?_ ?_ ?_ ?_
    · rw [hspec.2.1 0, Kallenberg.pathJump_zero]
      simp
    · rw [Measure.restrict_apply (measurableSet_singleton (0 : ℝ≥0)),
        Set.singleton_inter_of_mem (Set.mem_Iic.2 (zero_le : (0 : ℝ≥0) ≤ c))]
      exact Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
    · intro t
      rw [hspec.1 0 t]
      exact ENNReal.ofReal_ne_top
    · intro t
      rw [hspec.1 0 t, Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Iic,
        Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp

/-- Used for [kallenberg2021], Proposition 32.6; a case of [kallenberg2021], Theorem 18.7 for
`p = 2` and an integral with respect to a continuous local martingale `W` with `[W]_t = t`, such as
a real Brownian motion, stopped at an optional time `τ`: if `J = V · W^τ`, then
`E sup_t |J_t|² ≤ c E ∫_0^τ |V_s|² ds`, for a universal constant `c`. -/
theorem exists_lintegral_totalSup_sq_le_of_stoppedProcess :
    ∃ c : ℝ≥0, ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P → ∀ (W V J : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0),
        IsContinuousLocalMartingale 𝓕 P W → IsCovariation 𝓕 P W W (fun t _ ↦ (t : ℝ)) → IsStoppingTime 𝓕 τ →
          IsSemimartingaleIntegral 𝓕 P (stoppedProcess W τ) V J →
            AEMeasurable (totalSup J) P ∧ ∫⁻ ω, totalSup J ω ^ 2 ∂P ≤
              c * ∫⁻ ω, ∫⁻ s in {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω}, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P := by
  obtain ⟨c, -, hc⟩ := Kallenberg.Internal.StochasticCalculus.exists_lintegral_totalSup_rpow_le.{u} (p := 2) two_pos
  refine ⟨c, ?_⟩
  intro Ω m P _ 𝓕 _ h𝓕 W V J τ hW hQ hτ hJ
  obtain ⟨M, A, V', I, hX, hI, hAV, hVV, hY⟩ := hJ
  have hWτ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess W τ) :=
    isContinuousLocalMartingale_stoppedProcess h𝓕 hW hτ
  obtain ⟨hMW, hA0⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hX
    (Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hWτ)
  -- the quadratic variation of `M` is `min t τ`
  have hQτ : IsCovariation 𝓕 P M M (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ) :=
    IsCovariation.congr h𝓕 (isCovariation_stoppedProcess h𝓕 hW hW hQ hτ).2 hMW.symm hMW.symm
      (Indistinguishable.refl P _)
  have hM := hX.isContinuousLocalMartingale
  -- `J` and `I` are indistinguishable
  have hJI : Indistinguishable P J I := by
    filter_upwards [hY, (pathMeasure_congr_of_indistinguishable hA0).2.2 V'] with ω h1 h2 t
    rw [h1 t, h2 t, finiteVariationIntegral_zero_right, add_zero]
  have hJM : IsContinuousLocalMartingale 𝓕 P J :=
    IsContinuousLocalMartingale.congr h𝓕 hI.isContinuousLocalMartingale hJI.symm
  have hJ0 : ∀ᵐ ω ∂P, J 0 ω = 0 := by
    filter_upwards [hI.zero, hJI] with ω h1 h2
    rw [h2 0, h1]
  have hJQ := IsCovariation.congr h𝓕 (isCovariation_isStochasticIntegral h𝓕 hI hI hQτ) hJI.symm hJI.symm
    (Indistinguishable.refl P _)
  have hmain := (hc Ω m P 𝓕 h𝓕 J _ hJM hJ0 hJQ).1
  refine ⟨aemeasurable_totalSup J (fun t ↦ ((hJM.stronglyAdapted t).mono (𝓕.le t)).measurable.aemeasurable)
    (hJM.continuous.mono fun ω h ↦ h.isRightContinuous), ?_⟩
  simp only [ENNReal.rpow_two, div_self (two_ne_zero' ℝ), ENNReal.rpow_one] at hmain
  refine hmain.trans (mul_le_mul_right (lintegral_mono_ae ?_) _)
  have hcov := (isCovariation_covariation h𝓕 hM hM).2 _ hQτ
  filter_upwards [hVV, (pathMeasure_congr_of_indistinguishable hcov).1] with ω h1 h2
  have hpm : pathMeasure (fun t ↦ stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ t ω) =
      lebesgueNNReal.restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} := pathMeasure_min_time (τ ω)
  have h3 : ∀ᵐ s ∂lebesgueNNReal.restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}, V s ω = V' s ω := by
    rw [← hpm, h2]
    simp only [integratorMeasure] at h1
    exact (ae_add_measure_iff.mp h1).1
  have hmono : Monotone fun t ↦ stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ t ω :=
    monotone_stoppedProcess (V := fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) (ω := ω) NNReal.coe_mono
  have hcont : Continuous fun t ↦ stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ t ω :=
    continuous_stoppedProcess (M := fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) NNReal.continuous_coe τ
  refine iSup_le fun t ↦ ?_
  have h4 := ((pathIntegral_spec (locallyBoundedVariationOn_of_monotone hmono)
    hcont.isRightContinuous).2.2.2 hmono).2 (fun s ↦ V' s ω * V' s ω) t
  rw [finiteVariationIntegral, h4, hpm]
  refine (Real.ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans ?_)
  rw [Measure.restrict_restrict measurableSet_Ioc]
  have h5 : ∀ᵐ s ∂lebesgueNNReal.restrict (Set.Ioc 0 t ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}), V s ω = V' s ω :=
    ae_mono (Measure.restrict_mono_set _ Set.inter_subset_right) h3
  calc ∫⁻ s in Set.Ioc 0 t ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}, ‖V' s ω * V' s ω‖ₑ ∂lebesgueNNReal
      = ∫⁻ s in Set.Ioc 0 t ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal := by
        refine lintegral_congr_ae ?_
        filter_upwards [h5] with s hs
        rw [hs, enorm_mul, sq]
    _ ≤ ∫⁻ s in {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω}, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal :=
        lintegral_mono_set fun s hs ↦ ⟨hs.1.1, hs.2⟩

/-! ### The running supremum of a continuous process -/

section RunningSup

variable {Ω : Type*} {d : ℕ}

private lemma enorm_le_runningSup {E : Type*} [NormedAddCommGroup E] (Y : ℝ≥0 → Ω → E) {s t : ℝ≥0} (h : s ≤ t) (ω : Ω) :
    ‖Y s ω‖ₑ ≤ runningSup Y t ω :=
  le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖Y s ω‖ₑ) s h

private lemma runningSup_mono {E : Type*} [NormedAddCommGroup E] (Y : ℝ≥0 → Ω → E) (ω : Ω) :
    Monotone fun t ↦ runningSup Y t ω :=
  fun _ _ hst ↦ iSup₂_le fun _ hu ↦ enorm_le_runningSup Y (hu.trans hst) ω

/-- For a process with continuous paths, the running supremum is a countable supremum. -/
private lemma runningSup_eq_iSup_denseSeq {E : Type*} [NormedAddCommGroup E] {Y : ℝ≥0 → Ω → E} {ω : Ω}
    (hY : Continuous fun t ↦ Y t ω) (t : ℝ≥0) :
    runningSup Y t ω = ⨆ q : ℕ, ‖Y (min (TopologicalSpace.denseSeq ℝ≥0 q) t) ω‖ₑ := by
  refine le_antisymm (iSup₂_le fun s hs ↦ ?_) (iSup_le fun q ↦ enorm_le_runningSup Y (min_le_right _ _) ω)
  have hc : Continuous fun v : ℝ≥0 ↦ ‖Y (min v t) ω‖ₑ :=
    (hY.comp (continuous_id.min continuous_const)).enorm
  have h := isClosed_property (TopologicalSpace.denseRange_denseSeq ℝ≥0) (isClosed_le hc
    (continuous_const (y := ⨆ q : ℕ, ‖Y (min (TopologicalSpace.denseSeq ℝ≥0 q) t) ω‖ₑ)))
    (fun q ↦ le_iSup (fun q : ℕ ↦ ‖Y (min (TopologicalSpace.denseSeq ℝ≥0 q) t) ω‖ₑ) q) s
  simpa only [min_eq_left hs] using h

/-- The running supremum of a measurable process with continuous paths is jointly measurable. -/
private lemma measurable_uncurry_runningSup {m : MeasurableSpace Ω} {Y : ℝ≥0 → Ω → Fin d → ℝ} (hY : ∀ t, Measurable (Y t))
    (hc : ∀ ω, Continuous fun t ↦ Y t ω) : Measurable (Function.uncurry (runningSup Y)) := by
  have h1 : Measurable (Function.uncurry Y) := measurable_uncurry_of_continuous_of_measurable hc hY
  have h2 : Function.uncurry (runningSup Y) =
      fun p : ℝ≥0 × Ω ↦ ⨆ q : ℕ, ‖Y (min (TopologicalSpace.denseSeq ℝ≥0 q) p.1) p.2‖ₑ := by
    funext p
    exact runningSup_eq_iSup_denseSeq (hc p.2) p.1
  rw [h2]
  refine Measurable.iSup fun q ↦ ?_
  exact (h1.comp ((measurable_const.min measurable_fst).prodMk measurable_snd)).enorm

end RunningSup

/-! ### Elementary inequalities -/

/-- The Cauchy–Schwarz inequality for a finite sum in `[0, ∞]`: `(∑ f_i)² ≤ n ∑ f_i²`, where `n` is
the number of terms. -/
private lemma sum_sq_le_card_mul {ι : Type*} [Fintype ι] (f : ι → ℝ≥0∞) :
    (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i, f i ^ 2 := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ f (p := 2) one_le_two
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  simpa only [ENNReal.rpow_two, h1, ENNReal.rpow_one, Finset.card_univ] using h

/-! ### The Gronwall estimate -/

section Estimate

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {ι : Type*} [Fintype ι] {d : ℕ}

/-- The second moment estimate up to the first time where `|Y| ≥ n`, with a bound which does not
depend on `n`. -/
private lemma exists_setLIntegral_runningSup_stopped_sq_le (h𝓕 : 𝓕.IsCompleteFor P) (c C C' T : ℝ≥0) (k : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (Y : ℝ≥0 → Ω → Fin d → ℝ) (J V : ι → ℝ≥0 → Ω → ℝ) (ρ : Ω → WithTop ℝ≥0),
      StronglyAdapted 𝓕 Y → (∀ ω, Continuous fun t ↦ Y t ω) →
      (∀ e, ∀ θ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 θ → AEMeasurable (totalSup (stoppedProcess (J e) θ)) P ∧
        ∫⁻ ω, totalSup (stoppedProcess (J e) θ) ω ^ 2 ∂P ≤
          c * ∫⁻ ω, ∫⁻ s in {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ min (θ ω) (ρ ω)}, ‖V e s ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P) →
      (∀ᵐ ω ∂P, ∀ e, ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ ρ ω → ‖V e s ω‖ₑ ≤ C * (1 + runningSup Y s ω)) →
      (∀ᵐ ω ∂P, ∀ s ≤ T, ‖Y s ω‖ₑ ≤ ‖Y 0 ω‖ₑ + ∑ e, ‖J e s ω‖ₑ +
        C' * ∫⁻ u in Set.Ioc 0 s, (1 + runningSup Y u ω) ∂lebesgueNNReal) →
      ∀ n : ℕ, k ≤ n → ∫⁻ ω in {ω | ‖Y 0 ω‖ ≤ k},
        runningSup (stoppedProcess Y (debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ ‖Y p.1 p.2‖})) T ω ^ 2 ∂P ≤ K := by
  classical
  let N : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)
  let D : ℝ≥0∞ := 16 * N * (N * (c * C ^ 2)) + 4 * (C' ^ 2 * T)
  have hN : N ≠ ∞ := ENNReal.natCast_ne_top _
  have hD : D ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hN)
      (ENNReal.mul_ne_top hN (ENNReal.mul_ne_top (by simp) (by simp))),
      ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (by simp))⟩
  let a : ℝ≥0∞ := 16 * (k : ℝ≥0∞) ^ 2 + D * (4 * T)
  have ha : a ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (by simp),
    ENNReal.mul_ne_top hD (ENNReal.mul_ne_top (by simp) (by simp))⟩
  have hD4 : D * 4 ≠ ∞ := ENNReal.mul_ne_top hD (by simp)
  refine ⟨a * ENNReal.ofReal (Real.exp ((D * 4).toReal * T)), ENNReal.mul_ne_top ha ENNReal.ofReal_ne_top, ?_⟩
  intro Y J V ρ hYa hYc hJ hV hY n hkn
  let L : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ ‖Y p.1 p.2‖}
  let A : Set Ω := {ω | ‖Y 0 ω‖ ≤ k}
  have hA0 : MeasurableSet[𝓕 0] A := (hYa 0).norm.measurable measurableSet_Iic
  have hA : MeasurableSet A := 𝓕.le 0 _ hA0
  have hL : IsStoppingTime 𝓕 L := isStoppingTime_firstLevel h𝓕 (Y := fun t ω ↦ ‖Y t ω‖) (fun t ↦ (hYa t).norm)
    (fun ω ↦ (hYc ω).norm) n
  let Z : ℝ≥0 → Ω → Fin d → ℝ := stoppedProcess Y L
  have hZc : ∀ ω, Continuous fun t ↦ Z t ω := fun ω ↦ continuous_stoppedProcess (hYc ω) L
  have hZa : StronglyAdapted 𝓕 Z := (hYa.isStronglyProgressive_of_continuous hYc).stronglyAdapted_stoppedProcess hL
  have hZm : ∀ t, Measurable (Z t) := fun t ↦ ((hZa t).mono (𝓕.le t)).measurable
  have hRm : Measurable (Function.uncurry (runningSup Z)) := measurable_uncurry_runningSup hZm hZc
  -- before `L`, the running suprema of `Y` and `Z` agree
  have hRL : ∀ ω (s : ℝ≥0), (s : WithTop ℝ≥0) ≤ L ω → runningSup Y s ω = runningSup Z s ω := by
    intro ω s hs
    refine iSup_congr fun u ↦ iSup_congr fun hu ↦ ?_
    rw [show Z u ω = Y u ω from stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hu).trans hs)]
  -- on `A` the process `Z` is bounded by `n`
  have hZn : ∀ ω ∈ A, ∀ t, runningSup Z t ω ≤ n := by
    intro ω hω t
    refine iSup₂_le fun s _ ↦ ?_
    have h1 : ‖Z s ω‖ ≤ n := stoppedProcess_firstLevel_le (Y := fun t ω ↦ ‖Y t ω‖) (hYc ω).norm
      (le_trans (show ‖Y 0 ω‖ ≤ k from hω) (Nat.cast_le.2 hkn)) s
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal h1).trans (by simp)
  let g : ℝ≥0 → ℝ≥0∞ := fun t ↦ ∫⁻ ω in A, runningSup Z t ω ^ 2 ∂P
  have hg : Monotone g := fun s t hst ↦ lintegral_mono fun ω ↦ pow_le_pow_left' (runningSup_mono Z ω hst) 2
  have hgT : g T < ∞ := by
    calc g T ≤ ∫⁻ ω in A, (n : ℝ≥0∞) ^ 2 ∂P :=
          setLIntegral_mono' hA fun ω hω ↦ pow_le_pow_left' (hZn ω hω T) 2
      _ = (n : ℝ≥0∞) ^ 2 * P A := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top (by simp) (measure_lt_top P A)
  let H : ℝ≥0 → ℝ≥0∞ := fun t ↦ ∫⁻ ω in A, ∫⁻ s in Set.Ioc 0 t, (1 + runningSup Z s ω) ^ 2 ∂lebesgueNNReal ∂P
  have hψm : Measurable fun p : Ω × ℝ≥0 ↦ (1 + runningSup Z p.2 p.1) ^ 2 :=
    ((hRm.comp measurable_swap).const_add 1).pow_const 2
  have hψm' (t : ℝ≥0) : Measurable fun ω ↦ ∫⁻ s in Set.Ioc 0 t, (1 + runningSup Z s ω) ^ 2 ∂lebesgueNNReal :=
    hψm.lintegral_prod_right'
  have hleb (t : ℝ≥0) : lebesgueNNReal (Set.Ioc 0 t) = t := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hH : ∀ t ≤ T, H t ≤ 4 * T + 4 * ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal := by
    intro t ht
    calc H t = ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω in A, (1 + runningSup Z s ω) ^ 2 ∂P ∂lebesgueNNReal :=
          lintegral_lintegral_swap hψm.aemeasurable
      _ ≤ ∫⁻ s in Set.Ioc 0 t, (4 + 4 * g s) ∂lebesgueNNReal := by
          refine lintegral_mono fun s ↦ ?_
          calc ∫⁻ ω in A, (1 + runningSup Z s ω) ^ 2 ∂P
              ≤ ∫⁻ ω in A, (4 + 4 * runningSup Z s ω ^ 2) ∂P := by
                refine lintegral_mono fun ω ↦ (Kallenberg.Internal.Semimartingales.add_sq_le_four_mul _ _).trans_eq ?_
                rw [one_pow, mul_add, mul_one]
            _ = 4 * P A + 4 * g s := by
                rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul' _ _ (by simp)]
            _ ≤ _ := add_le_add (mul_le_of_le_one_right' prob_le_one) le_rfl
      _ = 4 * t + 4 * ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, hleb, lintegral_const_mul' _ _ (by simp)]
      _ ≤ _ := by gcongr
  refine lintegral_gronwall hg hgT ha hD4 fun t ht ↦ ?_
  -- the stopping time `L ∧ t` on `A`, and `0` off `A`
  let θ : Ω → WithTop ℝ≥0 := fun ω ↦ if ω ∈ A then min (L ω) t else 0
  have hθ : IsStoppingTime 𝓕 θ := by
    intro s
    have h1 : {ω | θ ω ≤ (s : WithTop ℝ≥0)} = (A ∩ {ω | min (L ω) (t : WithTop ℝ≥0) ≤ s}) ∪ Aᶜ := by
      ext ω
      by_cases hω : ω ∈ A
      · simp [θ, hω]
      · have h0 : (0 : WithTop ℝ≥0) ≤ s := WithTop.coe_le_coe.2 (zero_le : (0 : ℝ≥0) ≤ s)
        simp only [hω, θ, ite_false,Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, false_and, Set.mem_compl_iff,
          not_false_eq_true, or_true, iff_true]
        exact h0
    rw [h1]
    exact ((𝓕.mono zero_le _ hA0).inter ((hL.min_const t) s)).union (𝓕.mono zero_le _ hA0).compl
  have hθA : ∀ ω ∈ A, θ ω = min (L ω) t := fun ω hω ↦ by simp [θ, hω]
  have hθA' : ∀ ω ∉ A, θ ω = 0 := fun ω hω ↦ by simp [θ, hω]
  let S : ι → Ω → ℝ≥0∞ := fun e ↦ totalSup (stoppedProcess (J e) θ)
  have hS : ∀ e, ∫⁻ ω, S e ω ^ 2 ∂P ≤ c * (C ^ 2 * H t) := by
    intro e
    refine (hJ e θ hθ).2.trans (mul_le_mul_right ?_ _)
    calc ∫⁻ ω, ∫⁻ s in {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ min (θ ω) (ρ ω)}, ‖V e s ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P
        ≤ ∫⁻ ω, A.indicator (fun ω ↦ C ^ 2 * ∫⁻ s in Set.Ioc 0 t, (1 + runningSup Z s ω) ^ 2 ∂lebesgueNNReal) ω ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hV] with ω hVω
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω, ← lintegral_const_mul' _ _ (by simp)]
            have hsub : {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ min (θ ω) (ρ ω)} ⊆ Set.Ioc 0 t := by
              rintro s ⟨hs0, hs⟩
              rw [hθA ω hω] at hs
              exact ⟨hs0, WithTop.coe_le_coe.1 (hs.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
            have hmeas : MeasurableSet {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ min (θ ω) (ρ ω)} :=
              measurableSet_Ioi.inter (measurableSet_le WithTop.measurable_coe measurable_const)
            refine (setLIntegral_mono' hmeas fun s hs ↦ ?_).trans (lintegral_mono_set hsub)
            have h1 : (s : WithTop ℝ≥0) ≤ L ω := by
              have := hs.2.trans (min_le_left _ _)
              rw [hθA ω hω] at this
              exact this.trans (min_le_left _ _)
            have h2 := hVω e s ((hsub hs).2.trans ht) (hs.2.trans (min_le_right _ _))
            rw [hRL ω s h1] at h2
            rw [← mul_pow]
            exact pow_le_pow_left' h2 2
          · have hempty : {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ min (θ ω) (ρ ω)} = ∅ := by
              refine Set.eq_empty_of_forall_notMem fun s hs ↦ ?_
              have h1 := hs.2.trans (min_le_left _ _)
              rw [hθA' ω hω] at h1
              exact absurd (WithTop.coe_le_coe.1 h1) (not_le.2 hs.1)
            rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
            exact zero_le
      _ = C ^ 2 * H t := by
          rw [lintegral_indicator hA, lintegral_const_mul' _ _ (by simp)]
  have hpt : ∀ᵐ ω ∂P, ω ∈ A → runningSup Z t ω ^ 2 ≤ 16 * (k : ℝ≥0∞) ^ 2 + (16 * N * ∑ e, S e ω ^ 2 +
      4 * (C' ^ 2 * T) * ∫⁻ s in Set.Ioc 0 t, (1 + runningSup Z s ω) ^ 2 ∂lebesgueNNReal) := by
    filter_upwards [hY] with ω hYω hω
    let I : ℝ≥0∞ := ∫⁻ s in Set.Ioc 0 t, (1 + runningSup Z s ω) ∂lebesgueNNReal
    have h1 : runningSup Z t ω ≤ (k + ∑ e, S e ω) + C' * I := by
      refine iSup₂_le fun s hs ↦ ?_
      let v : ℝ≥0 := (min (s : WithTop ℝ≥0) (L ω)).untopA
      have hv : (v : WithTop ℝ≥0) = min (s : WithTop ℝ≥0) (L ω) := coe_untopA_min _ _
      have hvs : v ≤ s := WithTop.coe_le_coe.1 (hv.trans_le (min_le_left _ _))
      have hvL : (v : WithTop ℝ≥0) ≤ L ω := hv.trans_le (min_le_right _ _)
      have hvθ : (v : WithTop ℝ≥0) ≤ θ ω := by
        rw [hθA ω hω]
        exact le_min hvL (WithTop.coe_le_coe.2 (hvs.trans hs))
      refine (hYω v (hvs.trans (hs.trans ht))).trans (add_le_add (add_le_add ?_ ?_) (mul_le_mul_right ?_ _))
      · rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal (show ‖Y 0 ω‖ ≤ k from hω)).trans (by simp)
      · refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [← show stoppedProcess (J e) θ v ω = J e v ω from stoppedProcess_eq_of_le hvθ]
        exact le_iSup (fun u ↦ ‖stoppedProcess (J e) θ u ω‖ₑ) v
      · refine (setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_).trans
          (lintegral_mono_set (Set.Ioc_subset_Ioc_right (hvs.trans hs)))
        rw [hRL ω u ((WithTop.coe_le_coe.2 hu.2).trans hvL)]
    have hI : I ^ 2 ≤ T * ∫⁻ s in Set.Ioc 0 t, (1 + runningSup Z s ω) ^ 2 ∂lebesgueNNReal := by
      have hm : Measurable fun s ↦ 1 + runningSup Z s ω :=
        (hRm.comp (measurable_id.prodMk measurable_const)).const_add 1
      have h2 := MeasureTheory.sq_lintegral_le_lintegral_sq_mul_measure
        (μ := lebesgueNNReal.restrict (Set.Ioc 0 t)) hm.aemeasurable
      rw [Measure.restrict_apply_univ, hleb, mul_comm] at h2
      exact h2.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 ht) _)
    calc runningSup Z t ω ^ 2 ≤ ((k + ∑ e, S e ω) + C' * I) ^ 2 := pow_le_pow_left' h1 2
      _ ≤ 4 * ((k + ∑ e, S e ω) ^ 2 + (C' * I) ^ 2) := Kallenberg.Internal.Semimartingales.add_sq_le_four_mul _ _
      _ ≤ 4 * (4 * ((k : ℝ≥0∞) ^ 2 + N * ∑ e, S e ω ^ 2) +
            C' ^ 2 * (T * ∫⁻ s in Set.Ioc 0 t, (1 + runningSup Z s ω) ^ 2 ∂lebesgueNNReal)) := by
          rw [mul_pow]
          gcongr
          refine (Kallenberg.Internal.Semimartingales.add_sq_le_four_mul _ _).trans ?_
          gcongr
          exact sum_sq_le_card_mul _
      _ = _ := by ring
  have hSm : ∀ e, AEMeasurable (fun ω ↦ S e ω ^ 2) (P.restrict A) := fun e ↦
    ((hJ e θ hθ).1.pow_const 2).restrict
  calc g t ≤ ∫⁻ ω in A, (16 * (k : ℝ≥0∞) ^ 2 + (16 * N * ∑ e, S e ω ^ 2 +
        4 * (C' ^ 2 * T) * ∫⁻ s in Set.Ioc 0 t, (1 + runningSup Z s ω) ^ 2 ∂lebesgueNNReal)) ∂P :=
        lintegral_mono_ae ((ae_restrict_iff' hA).2 hpt)
    _ = 16 * (k : ℝ≥0∞) ^ 2 * P A + (16 * N * ∑ e, ∫⁻ ω in A, S e ω ^ 2 ∂P + 4 * (C' ^ 2 * T) * H t) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_add_right _ ((hψm' t).const_mul _), lintegral_const_mul _ (hψm' t),
          lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun e _ ↦ hSm e),
          lintegral_finsetSum' _ fun e _ ↦ hSm e]
    _ ≤ 16 * (k : ℝ≥0∞) ^ 2 + (16 * N * ∑ _e : ι, c * (C ^ 2 * H t) + 4 * (C' ^ 2 * T) * H t) := by
        refine add_le_add (mul_le_of_le_one_right' prob_le_one) (add_le_add (mul_le_mul_right ?_ _) le_rfl)
        exact Finset.sum_le_sum fun e _ ↦ (setLIntegral_le_lintegral _ _).trans (hS e)
    _ = 16 * (k : ℝ≥0∞) ^ 2 + D * H t := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ 16 * (k : ℝ≥0∞) ^ 2 + D * (4 * T + 4 * ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal) := by
        gcongr
        exact hH t ht
    _ = a + D * 4 * ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal := by ring

/-- The second moment estimate for a continuous process `Y` with
`|Y_s| ≤ |Y_0| + ∑_e |J^e_s| + C' ∫_0^s (1 + Y*_u) du`, where the processes `J^e` satisfy
Burkholder's inequality with integrands of linear growth in `Y`. The bound depends only on the
constants. -/
private lemma exists_setLIntegral_runningSup_sq_le (h𝓕 : 𝓕.IsCompleteFor P) (c C C' T : ℝ≥0) (k : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (Y : ℝ≥0 → Ω → Fin d → ℝ) (J V : ι → ℝ≥0 → Ω → ℝ) (ρ : Ω → WithTop ℝ≥0),
      StronglyAdapted 𝓕 Y → (∀ ω, Continuous fun t ↦ Y t ω) →
      (∀ e, ∀ θ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 θ → AEMeasurable (totalSup (stoppedProcess (J e) θ)) P ∧
        ∫⁻ ω, totalSup (stoppedProcess (J e) θ) ω ^ 2 ∂P ≤
          c * ∫⁻ ω, ∫⁻ s in {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ min (θ ω) (ρ ω)}, ‖V e s ω‖ₑ ^ 2 ∂lebesgueNNReal ∂P) →
      (∀ᵐ ω ∂P, ∀ e, ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ ρ ω → ‖V e s ω‖ₑ ≤ C * (1 + runningSup Y s ω)) →
      (∀ᵐ ω ∂P, ∀ s ≤ T, ‖Y s ω‖ₑ ≤ ‖Y 0 ω‖ₑ + ∑ e, ‖J e s ω‖ₑ +
        C' * ∫⁻ u in Set.Ioc 0 s, (1 + runningSup Y u ω) ∂lebesgueNNReal) →
      ∫⁻ ω in {ω | ‖Y 0 ω‖ ≤ k}, runningSup Y T ω ^ 2 ∂P ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_setLIntegral_runningSup_stopped_sq_le (P := P) (ι := ι) (d := d) h𝓕 c C C' T k
  refine ⟨K, hK, ?_⟩
  intro Y J V ρ hYa hYc hJ hV hY
  let L : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ debut {p : ℝ≥0 × Ω | ((k + n : ℕ) : ℝ) ≤ ‖Y p.1 p.2‖}
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ runningSup (stoppedProcess Y (L n)) T ω ^ 2
  have hF : ∀ n, Measurable (F n) := by
    intro n
    have hL : IsStoppingTime 𝓕 (L n) := isStoppingTime_firstLevel h𝓕 (Y := fun t ω ↦ ‖Y t ω‖) (fun t ↦ (hYa t).norm)
      (fun ω ↦ (hYc ω).norm) _
    have hZa := (hYa.isStronglyProgressive_of_continuous hYc).stronglyAdapted_stoppedProcess hL
    have hRm := measurable_uncurry_runningSup (fun t ↦ ((hZa t).mono (𝓕.le t)).measurable)
      (fun ω ↦ continuous_stoppedProcess (hYc ω) (L n))
    exact (hRm.comp (measurable_const.prodMk measurable_id)).pow_const 2
  have hlim : ∀ ω, runningSup Y T ω ^ 2 = liminf (fun n ↦ F n ω) atTop := by
    intro ω
    refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ≥0) T) (hYc ω).continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt B
    filter_upwards [eventually_ge_atTop N] with n hn
    have hTL : (T : WithTop ℝ≥0) ≤ L n ω := by
      refine le_sInf ?_
      rintro _ ⟨s, hs, rfl⟩
      refine WithTop.coe_le_coe.2 (le_of_not_ge fun hsT ↦ ?_)
      have h1 : ‖Y s ω‖ ≤ B := hB s ⟨zero_le, hsT⟩
      have h2 : ((k + n : ℕ) : ℝ) ≤ ‖Y s ω‖ := hs
      have h3 : (N : ℝ) ≤ ((k + n : ℕ) : ℝ) := Nat.cast_le.2 (hn.trans (Nat.le_add_left n k))
      linarith
    have h4 : runningSup Y T ω = runningSup (stoppedProcess Y (L n)) T ω := by
      refine iSup_congr fun u ↦ iSup_congr fun hu ↦ ?_
      rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hu).trans hTL)]
    simp only [F, h4]
  calc ∫⁻ ω in {ω | ‖Y 0 ω‖ ≤ k}, runningSup Y T ω ^ 2 ∂P
      = ∫⁻ ω in {ω | ‖Y 0 ω‖ ≤ k}, liminf (fun n ↦ F n ω) atTop ∂P := by simp only [hlim]
    _ ≤ liminf (fun n ↦ ∫⁻ ω in {ω | ‖Y 0 ω‖ ≤ k}, F n ω ∂P) atTop := lintegral_liminf_le hF
    _ ≤ liminf (fun _ : ℕ ↦ K) atTop :=
        liminf_le_liminf (.of_forall fun n ↦ h Y J V ρ hYa hYc hJ hV hY (k + n) (Nat.le_add_right k n))
    _ = K := liminf_const K

end Estimate

/-! ### Coefficients along a process defined before a time -/

section Along

variable {Ω : Type*} {d r : ℕ}

/-- The linear growth condition (12) of [kallenberg2021], Chapter 32, along a process `X` which is
continuous on `[0, ζ)`: at every time `s < ζ` with `s ≤ T` the coefficients are at most
`C (1 + sup_{u ≤ s} |X_u|)`. -/
theorem enorm_functionalAlong_le_of_growth {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {C T : ℝ≥0}
    (hC : ∀ t ≤ T, ∀ x : C(ℝ≥0, Fin d → ℝ),
      (∀ i j, ‖σ t x i j‖ₑ ≤ C * (1 + x.runningNorm t)) ∧ ∀ i, ‖b t x i‖ₑ ≤ C * (1 + x.runningNorm t))
    {X : ℝ≥0 → Ω → Fin d → ℝ} {ω : Ω} {ζ : WithTop ℝ≥0}
    (hX : ContinuousOn (fun t ↦ X t ω) {t | (t : WithTop ℝ≥0) < ζ}) {s : ℝ≥0} (hs : s ≤ T) (hsζ : (s : WithTop ℝ≥0) < ζ) :
    (∀ i j, ‖functionalAlong σ X s ω i j‖ₑ ≤ C * (1 + runningSup X s ω)) ∧
      ∀ i, ‖functionalAlong b X s ω i‖ₑ ≤ C * (1 + runningSup X s ω) := by
  have hc : Continuous fun u ↦ X (min u s) ω :=
    hX.comp_continuous (continuous_id.min continuous_const)
      fun u ↦ (WithTop.coe_le_coe.2 (min_le_right u s)).trans_lt hsζ
  have hnorm : (ofPath fun u ↦ X (min u s) ω).runningNorm s = runningSup X s ω := by
    rw [ofPath, dite_eq_left hc]
    refine iSup_congr fun u ↦ iSup_congr fun hu ↦ ?_
    simp only [ContinuousMap.coe_mk, min_eq_left hu]
  have h := hC s hs (ofPath fun u ↦ X (min u s) ω)
  rw [hnorm] at h
  exact h

end Along

/-! ### Stopping a process defined before a time -/

section Stopping

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {d : ℕ}

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A finite infimum of optional times is optional. -/
private lemma isStoppingTime_finset_inf {ι : Type*} (s : Finset ι) {τ : ι → Ω → WithTop ℝ≥0}
    (hτ : ∀ e, IsStoppingTime 𝓕 (τ e)) : IsStoppingTime 𝓕 fun ω ↦ s.inf fun e ↦ τ e ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro t
    have h : {ω : Ω | ((∅ : Finset ι).inf fun e ↦ τ e ω) ≤ (t : WithTop ℝ≥0)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦ absurd (WithTop.coe_lt_top t) (not_lt.2 hω)
    rw [h]
    exact @MeasurableSet.empty _ (𝓕 t)
  | insert e s _ ih =>
    simp only [Finset.inf_insert]
    exact (hτ e).min ih

omit [𝓕.IsRightContinuous] in
/-- A process which is adapted, and almost surely continuous on `[0, ζ)`, stopped at an optional
time `ρ < ζ`, is indistinguishable from an adapted process with continuous paths. -/
theorem exists_continuous_indistinguishable_stoppedProcess_of_lt (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : Adapted 𝓕 X) {ζ ρ : Ω → WithTop ℝ≥0} (hζ : IsStoppingTime 𝓕 ζ)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) {t | (t : WithTop ℝ≥0) < ζ ω}) (hρ : IsStoppingTime 𝓕 ρ)
    (hlt : ∀ᵐ ω ∂P, ρ ω < ζ ω) :
    ∃ Y : ℝ≥0 → Ω → Fin d → ℝ, StronglyAdapted 𝓕 Y ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
      Indistinguishable P (stoppedProcess X ρ) Y := by
  have hmin : ∀ (t : ℝ≥0) (ω : Ω), ((min (t : WithTop ℝ≥0) (ρ ω)).untopA : WithTop ℝ≥0) ≤ ρ ω := fun t ω ↦
    (coe_untopA_min t (ρ ω)).trans_le (min_le_right _ _)
  let U : Fin d → ℝ≥0 → Ω → ℝ := fun i t ↦ {ω | (t : WithTop ℝ≥0) < ζ ω}.indicator fun ω ↦ X t ω i
  have hUa : ∀ i, StronglyAdapted 𝓕 (U i) := by
    intro i t
    have hset : MeasurableSet[𝓕 t] {ω | (t : WithTop ℝ≥0) < ζ ω} := by
      have h1 : {ω | (t : WithTop ℝ≥0) < ζ ω} = {ω | ζ ω ≤ t}ᶜ := by
        ext ω
        exact (not_le (a := ζ ω) (b := (t : WithTop ℝ≥0))).symm
      rw [h1]
      exact (hζ t).compl
    exact (((measurable_pi_apply i).comp (hX t)).indicator hset).stronglyMeasurable
  have hUrc : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ U i t ω := by
    intro i
    filter_upwards [hc] with ω hω a
    rcases lt_or_ge (a : WithTop ℝ≥0) (ζ ω) with ha | ha
    · have hopen : {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} ∈ 𝓝 a :=
        (isOpen_Iio.preimage WithTop.continuous_coe).mem_nhds ha
      have h1 : ContinuousAt (fun t ↦ X t ω i) a :=
        (continuous_apply i).continuousAt.comp (f := fun t ↦ X t ω) (hω.continuousAt hopen)
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [hopen] with t ht
      exact (Set.indicator_of_mem (s := {ω | (t : WithTop ℝ≥0) < ζ ω}) ht fun ω ↦ X t ω i).symm
    · have h0 : ∀ t : ℝ≥0, a ≤ t → U i t ω = 0 := fun t ht ↦
        Set.indicator_of_notMem (s := {ω | (t : WithTop ℝ≥0) < ζ ω})
          (not_lt.2 (ha.trans (WithTop.coe_le_coe.2 ht))) _
      exact continuousWithinAt_const.congr (fun t ht ↦ h0 t (le_of_lt ht)) (h0 a le_rfl)
  have hXa : StronglyAdapted 𝓕 (stoppedProcess X ρ) := by
    intro t
    suffices h : Measurable[𝓕 t] (stoppedProcess X ρ t) from h.stronglyMeasurable
    refine @Measurable.of_eval _ _ _ (𝓕 t) _ _ fun i ↦ ?_
    refine (stronglyMeasurable_of_ae_eq h𝓕 (stronglyAdapted_stoppedProcess_of_rc h𝓕 (hUa i) (hUrc i) hρ t) ?_).measurable
    filter_upwards [hlt] with ω hω
    exact Set.indicator_of_mem (s := {ω' | ((min (t : WithTop ℝ≥0) (ρ ω)).untopA : WithTop ℝ≥0) < ζ ω'})
      ((hmin t ω).trans_lt hω) fun ω' ↦ X (min (t : WithTop ℝ≥0) (ρ ω)).untopA ω' i
  refine exists_continuous_indistinguishable h𝓕 hXa ?_
  filter_upwards [hc, hlt] with ω hω hltω
  exact hω.comp_continuous (continuous_stoppedProcess (M := fun (t : ℝ≥0) (_ : Ω) ↦ t) (ω := ω) continuous_id ρ)
    fun t ↦ (hmin t ω).trans_lt hltω

end Stopping

/-! ### No explosion -/

private lemma enorm_apply_le {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : ‖x i‖ₑ ≤ ‖x‖ₑ :=
  enorm_le_iff_norm_le.2 (norm_le_pi_norm x i)

section Explosion

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- For a solution `X` on `[0, ζ)` of an equation with coefficients of linear growth, there are
optional times `ρ n < ζ` converging to `ζ`, and continuous versions `Y n` of the stopped processes
`X^{ρ n}`, such that for all `T` and `k` the second moments of `sup_{s ≤ T} |Y^n_s|` on
`{|X_0| ≤ k}` are bounded in `n`. -/
theorem exists_stopped_versions_setLIntegral_runningSup_sq_le {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)} {ζ : Ω → WithTop ℝ≥0}
    {X : ℝ≥0 → Ω → Fin d → ℝ} (hgrowth : HasLinearGrowthCoefficients σ b) (hX : IsSDESolutionBefore σ b 𝓕 P B ζ X) :
    ∃ (ρ : ℕ → Ω → WithTop ℝ≥0) (Y : ℕ → ℝ≥0 → Ω → Fin d → ℝ),
      (∀ n, IsStoppingTime 𝓕 (ρ n)) ∧ (∀ᵐ ω ∂P, ∀ n, ρ n ω < ζ ω) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → ∀ᶠ n in atTop, (t : WithTop ℝ≥0) < ρ n ω) ∧
          (∀ n, StronglyAdapted 𝓕 (Y n) ∧ (∀ ω, Continuous fun t ↦ Y n t ω) ∧ Indistinguishable P (stoppedProcess X (ρ n)) (Y n)) ∧
            ∀ (T : ℝ≥0) (k : ℕ), ∃ K : ℝ≥0∞, K ≠ ∞ ∧
              ∀ n, ∫⁻ ω in {ω | ‖Y n 0 ω‖ ≤ k}, runningSup (Y n) T ω ^ 2 ∂P ≤ K := by
  classical
  have : 𝓕.IsRightContinuous := hX.isRightContinuous
  have h𝓕 := hX.isCompleteFor
  obtain ⟨J, hJ, hEq⟩ := hX.isSDEImageBefore.exists_integral
  choose τ hτ hJτ using hJ
  obtain ⟨τ₀, hτ₀⟩ := hX.isPredictableTime
  have hζ : IsStoppingTime 𝓕 ζ := Kallenberg.Internal.Compensator.isStoppingTime_of_isPredictableTime h𝓕 hX.isPredictableTime
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦
    min (τ₀ n ω) ((Finset.univ : Finset (Fin d × Fin r)).inf fun e ↦ τ e.1 e.2 n ω)
  have hρ : ∀ n, IsStoppingTime 𝓕 (ρ n) := fun n ↦ (hτ₀.isStoppingTime n).min
    (isStoppingTime_finset_inf Finset.univ fun e : Fin d × Fin r ↦ (hτ e.1 e.2).isStoppingTime n)
  have hρτ : ∀ n (e : Fin d × Fin r), ρ n ≤ τ e.1 e.2 n := fun n e ω ↦
    (min_le_right _ _).trans (Finset.inf_le (f := fun e : Fin d × Fin r ↦ τ e.1 e.2 n ω) (Finset.mem_univ e))
  have hρζ : ∀ᵐ ω ∂P, ∀ n, ρ n ω < ζ ω := by
    filter_upwards [hτ₀.lt, hX.pos] with ω h1 h2 n
    exact (min_le_left _ _).trans_lt (h1 h2 n)
  have hρlim : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → ∀ᶠ n in atTop, (t : WithTop ℝ≥0) < ρ n ω := by
    have h1 : ∀ᵐ ω ∂P, ∀ e : Fin d × Fin r, Tendsto (fun n ↦ τ e.1 e.2 n ω) atTop (𝓝 (ζ ω)) :=
      ae_all_iff.2 fun e ↦ (hτ e.1 e.2).tendsto
    filter_upwards [hτ₀.tendsto, h1] with ω h0 h1 t ht
    filter_upwards [h0.eventually_const_lt ht, eventually_all.2 fun e ↦ (h1 e).eventually_const_lt ht] with n h2 h3
    exact lt_min h2 ((Finset.lt_inf_iff (WithTop.coe_lt_top t)).2 fun e _ ↦ h3 e)
  choose Y hYa hYc hXY using fun n ↦ exists_continuous_indistinguishable_stoppedProcess_of_lt h𝓕 hX.adapted hζ
    hX.continuousOn (hρ n) (hρζ.mono fun ω h ↦ h n)
  refine ⟨ρ, Y, hρ, hρζ, hρlim, fun n ↦ ⟨hYa n, hYc n, hXY n⟩, fun T k ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_lintegral_totalSup_sq_le_of_stoppedProcess.{u}
  obtain ⟨C, hC⟩ := hgrowth T
  obtain ⟨K, hK, h⟩ := exists_setLIntegral_runningSup_sq_le (P := P) (ι := Fin d × Fin r) (d := d) h𝓕 c C C T k
  refine ⟨K, hK, fun n ↦ ?_⟩
  -- `X` and `Y n` agree up to `ρ n`
  have hsup : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ ρ n ω → runningSup X s ω = runningSup (Y n) s ω := by
    filter_upwards [hXY n] with ω hω s hs
    refine iSup_congr fun u ↦ iSup_congr fun hu ↦ ?_
    rw [← hω u, stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hu).trans hs)]
  refine h (Y n) (fun e ↦ stoppedProcess (J e.1 e.2) (ρ n)) (fun e s ω ↦ functionalAlong σ X s ω e.1 e.2) (ρ n)
    (hYa n) (hYc n) ?_ ?_ ?_
  · intro e θ hθ
    have hB := Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hX.isFiltrationBrownianVec
    have hQ : IsCovariation 𝓕 P (fun t ω ↦ B t ω e.2) (fun t ω ↦ B t ω e.2) fun t _ ↦ (t : ℝ) := by
      simpa using hB.2 e.2 e.2
    have h1 := IsSemimartingaleIntegral.stoppedProcess h𝓕 (hJτ e.1 e.2 n) (hρ n)
    rw [stoppedProcess_stoppedProcess_of_le_right (hρτ n e), stoppedProcess_stoppedProcess_of_le_right (hρτ n e)] at h1
    have h2 := IsSemimartingaleIntegral.stoppedProcess h𝓕 h1 hθ
    rw [stoppedProcess_stoppedProcess (u := fun t ω ↦ B t ω e.2)] at h2
    exact hc Ω m P 𝓕 h𝓕 _ _ _ _ (hB.1 e.2) hQ (hθ.min (hρ n)) h2
  · filter_upwards [hX.continuousOn, hρζ, hsup] with ω h1 h2 h3 e s hsT hs
    rw [← h3 s hs]
    exact (enorm_functionalAlong_le_of_growth hC h1 hsT (hs.trans_lt (h2 n))).1 e.1 e.2
  · filter_upwards [hX.continuousOn, hρζ, hsup, hXY n, hEq] with ω h1 h2 h3 h4 h5 s hsT
    let v : ℝ≥0 := (min (s : WithTop ℝ≥0) (ρ n ω)).untopA
    have hv : (v : WithTop ℝ≥0) = min (s : WithTop ℝ≥0) (ρ n ω) := coe_untopA_min _ _
    have hvs : v ≤ s := WithTop.coe_le_coe.1 (hv.trans_le (min_le_left _ _))
    have hvρ : (v : WithTop ℝ≥0) ≤ ρ n ω := hv.trans_le (min_le_right _ _)
    have hY0 : Y n 0 ω = X 0 ω := by rw [← h4 0, stoppedProcess_zero_time]
    rw [← h4 s, hY0]
    change ‖X v ω‖ₑ ≤ ‖X 0 ω‖ₑ + ∑ e : Fin d × Fin r, ‖J e.1 e.2 v ω‖ₑ + _
    refine enorm_pi_le fun i ↦ ?_
    rw [h5 v (hvρ.trans_lt (h2 n)) i]
    refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add (enorm_apply_le _ _) ?_)) ?_)
    · refine (enorm_sum_le _ _).trans ?_
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ ∑ j, ‖J i j v ω‖ₑ) (Finset.mem_univ i)
    · refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine (setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_).trans
        (lintegral_mono_set (Set.Ioc_subset_Ioc_right hvs))
      have hu' : (u : WithTop ℝ≥0) ≤ ρ n ω := (WithTop.coe_le_coe.2 hu.2).trans hvρ
      rw [← h3 u hu']
      exact (enorm_functionalAlong_le_of_growth hC h1 (hu.2.trans (hvs.trans hsT)) (hu'.trans_lt (h2 n))).2 i

/-- [kallenberg2021], Proposition 32.6: let `σ` and `b` be progressive with linear growth (12), and
let `X` solve the equation `(σ, b)` on `[0, ζ)`, where `ζ` is an explosion time. Then almost surely
there is no explosion: `ζ = ∞`. Nothing is assumed on the moments of `X_0`. The coefficients are
only evaluated along `X` before `ζ`, never at the point added at infinity. That `σ` and `b` are
progressive is part of the definition of a solution. -/
theorem ae_eq_top_of_hasLinearGrowthCoefficients {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)} {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hgrowth : HasLinearGrowthCoefficients σ b)
    (hX : IsSDESolutionBefore σ b 𝓕 P B ζ X) (hζ : IsExplosionTime P ζ X) : ∀ᵐ ω ∂P, ζ ω = ⊤ := by
  obtain ⟨ρ, Y, -, -, hρlim, hY, hbound⟩ := exists_stopped_versions_setLIntegral_runningSup_sq_le hgrowth hX
  have hXY : ∀ᵐ ω ∂P, ∀ n t, stoppedProcess X (ρ n) t ω = Y n t ω := ae_all_iff.2 fun n ↦ (hY n).2.2
  -- for all `T` and `k`, almost surely on `{|X_0| ≤ k}` the lower limit of the running suprema is finite
  have hfin : ∀ᵐ ω ∂P, ∀ T k : ℕ, liminf (fun n ↦ {ω | ‖Y n 0 ω‖ ≤ k}.indicator
      (fun ω ↦ runningSup (Y n) T ω ^ 2) ω) atTop < ∞ := by
    refine ae_all_iff.2 fun T ↦ ae_all_iff.2 fun k ↦ ?_
    obtain ⟨K, hK, h⟩ := hbound T k
    have hm : ∀ n t, Measurable (Y n t) := fun n t ↦ (((hY n).1 t).mono (𝓕.le t)).measurable
    have hA : ∀ n, MeasurableSet {ω | ‖Y n 0 ω‖ ≤ k} := fun n ↦ (hm n 0).norm measurableSet_Iic
    have hF : ∀ n, Measurable fun ω ↦ {ω | ‖Y n 0 ω‖ ≤ k}.indicator (fun ω ↦ runningSup (Y n) T ω ^ 2) ω := fun n ↦
      (((measurable_uncurry_runningSup (hm n) (hY n).2.1).comp
        (measurable_const.prodMk measurable_id)).pow_const 2).indicator (hA n)
    refine ae_lt_top (Measurable.liminf hF) (ne_top_of_le_ne_top hK ?_)
    calc _ ≤ _ := lintegral_liminf_le hF
      _ ≤ liminf (fun _ : ℕ ↦ K) atTop := liminf_le_liminf (.of_forall fun n ↦ by
          rw [lintegral_indicator (hA n)]
          exact h n)
      _ = K := liminf_const K
  filter_upwards [hζ, hρlim, hXY, hfin] with ω h1 h2 h3 h4
  by_contra hne
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hne
  obtain ⟨T, hT⟩ := exists_nat_ge z
  obtain ⟨k, hk⟩ := exists_nat_ge ‖X 0 ω‖
  refine (h4 T k).ne (ENNReal.eq_top_of_forall_nnreal_le fun a ↦ ?_)
  obtain ⟨t, ht, hat⟩ := h1 hne (a + 1 : ℝ)
  have htT : t ≤ T := by
    rw [← hz] at ht
    exact (WithTop.coe_lt_coe.1 ht).le.trans hT
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h2 t ht] with n hn
  have h0 : ‖Y n 0 ω‖ ≤ k := by rwa [← h3 n 0, stoppedProcess_zero_time]
  rw [Set.indicator_of_mem (s := {ω | ‖Y n 0 ω‖ ≤ k}) h0]
  have h5 : ((a + 1 : ℝ≥0) : ℝ≥0∞) ≤ runningSup (Y n) T ω := by
    refine le_trans ?_ (enorm_le_runningSup (Y n) htT ω)
    rw [← h3 n t, stoppedProcess_eq_of_le hn.le]
    refine ENNReal.coe_le_coe.2 ?_
    rw [← NNReal.coe_le_coe]
    simpa using hat
  calc (a : ℝ≥0∞) ≤ ((a + 1 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 (le_add_of_nonneg_right zero_le_one)
    _ ≤ ((a + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 := le_self_pow₀ (ENNReal.coe_le_coe.2 (le_add_of_nonneg_left zero_le)) two_ne_zero
    _ ≤ _ := pow_le_pow_left' h5 2

end Explosion

end Kallenberg.Internal.StochasticEquations
