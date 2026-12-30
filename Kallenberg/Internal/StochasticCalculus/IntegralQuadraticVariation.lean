/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationContinuity

/-! # Auxiliary results ([kallenberg2021], 18.12: continuity of the martingale integral)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.MartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

--------------------------------- helpers ---------------------------------

/-- The stopped process at a constant deterministic time `t`, evaluated at `u`. -/
private lemma stoppedProcess_const_time_apply {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (t u : ℝ≥0) (ω : Ω) :
    stoppedProcess X (fun _ ↦ (t : WithTop ℝ≥0)) u ω = X (min u t) ω := by
  unfold stoppedProcess
  rw [← WithTop.coe_min]
  have h : ((min u t : ℝ≥0) : WithTop ℝ≥0).untopA = min u t := by
    unfold WithTop.untopA
    exact WithTop.untop_coe _
  rw [h]

/-- Stopping at a constant time `t` turns the total supremum into the running supremum at `t`. -/
private lemma totalSup_stoppedProcess_const_time {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    totalSup (stoppedProcess X (fun _ ↦ (t : WithTop ℝ≥0))) ω = runningSup X t ω := by
  unfold totalSup runningSup
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u ↦ ?_
    rw [stoppedProcess_const_time_apply]
    calc ‖X (min u t) ω‖ₑ
        ≤ ⨆ (_ : min u t ≤ t), ‖X (min u t) ω‖ₑ :=
          le_iSup (fun _ ↦ ‖X (min u t) ω‖ₑ) (min_le_right u t)
      _ ≤ ⨆ s : ℝ≥0, ⨆ (_ : s ≤ t), ‖X s ω‖ₑ :=
          le_iSup (fun s : ℝ≥0 ↦ ⨆ (_ : s ≤ t), ‖X s ω‖ₑ) (min u t)
  · refine iSup_le fun s ↦ iSup_le fun hs ↦ ?_
    have hmin : min s t = s := min_eq_left hs
    rw [← hmin, ← stoppedProcess_const_time_apply X t s ω]
    exact le_iSup (fun u : ℝ≥0 ↦ ‖stoppedProcess X (fun _ ↦ (t : WithTop ℝ≥0)) u ω‖ₑ) s

/-- For a nondecreasing right-continuous path with no mass at `0`, the supremum over finite times of
the increasing integral equals the integral over all of `ℝ≥0`. -/
private lemma iSup_increasingIntegral_eq_stieltjesLIntegral {Ω : Type*} {A : ℝ≥0 → Ω → ℝ}
    {f : ℝ≥0 → Ω → ℝ≥0∞} {ω : Ω}
    (hmono : Monotone fun t ↦ A t ω) (hrc : IsRightContinuous fun t ↦ A t ω) :
    (⨆ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, f s ω ∂pathMeasure fun s ↦ A s ω) =
      ∫⁻ s, f s ω ∂pathMeasure fun s ↦ A s ω := by
  let μ : Measure ℝ≥0 := pathMeasure fun s ↦ A s ω
  let g : ℝ≥0 → ℝ≥0∞ := fun s ↦ f s ω
  have hμ0 : μ {0} = 0 := by
    have h0 := (Kallenberg.Internal.Compensator.pathMeasure_spec hmono hrc).2.1 0
    simpa [μ, Kallenberg.Internal.Compensator.pathJump_zero] using h0
  have hzero : ∫⁻ s in ({0} : Set ℝ≥0), g s ∂μ = 0 := by
    rw [show μ.restrict ({0} : Set ℝ≥0) = 0 from (Measure.restrict_eq_zero).2 hμ0,
      lintegral_zero_measure]
  have hspl : ∫⁻ s, g s ∂μ = ∫⁻ s in ({0} : Set ℝ≥0)ᶜ, g s ∂μ := by
    have h := lintegral_add_compl (μ := μ) g (MeasurableSet.singleton (0 : ℝ≥0))
    rw [hzero, zero_add] at h
    exact h.symm
  have hcompl : ({0} : Set ℝ≥0)ᶜ = ⋃ n : ℕ, Set.Ioc 0 (n : ℝ≥0) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hx
      have hpos : 0 < x := lt_of_le_of_ne (bot_le : (0 : ℝ≥0) ≤ x) (Ne.symm hx)
      obtain ⟨n, hn⟩ := exists_nat_ge (x : ℝ)
      refine ⟨n, hpos, ?_⟩
      exact_mod_cast hn
    · rintro ⟨n, h0, -⟩ hx
      rw [hx] at h0
      exact lt_irrefl (0 : ℝ≥0) h0
  have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Set.Ioc 0 (n : ℝ≥0)) := by
    intro m n
    refine ⟨max m n, ?_, ?_⟩
    · apply Set.Ioc_subset_Ioc_right
      exact_mod_cast le_max_left m n
    · apply Set.Ioc_subset_Ioc_right
      exact_mod_cast le_max_right m n
  calc
    (⨆ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, f s ω ∂pathMeasure fun s ↦ A s ω)
        = ⨆ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, g s ∂μ := rfl
    _ = ⨆ n : ℕ, ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), g s ∂μ := by
        refine le_antisymm ?_ ?_
        · refine iSup_le fun t ↦ ?_
          obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
          have htn : t ≤ (n : ℝ≥0) := by exact_mod_cast hn
          exact (lintegral_mono_set (Set.Ioc_subset_Ioc_right htn)).trans
            (le_iSup (fun n : ℕ ↦ ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), g s ∂μ) n)
        · refine iSup_le fun n ↦
            le_iSup (fun t : ℝ≥0 ↦ ∫⁻ s in Set.Ioc 0 t, g s ∂μ) (n : ℝ≥0)
    _ = ∫⁻ s, g s ∂μ := by
        rw [← setLIntegral_iUnion_of_directed (μ := μ) g hdir, ← hcompl, ← hspl]

/-- The almost sure path properties of a version `Q` of `[M]` and an integrand `V` in `L(M)`. -/
private lemma ae_properties_of_covariation_and_integrand {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M Q V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hQ : IsCovariation 𝓕 P M M Q)
    (hV : IsMartingaleIntegrand 𝓕 P M V) :
    ∀ᵐ ω ∂P,
      (Continuous fun t ↦ Q t ω) ∧
      LocallyBoundedVariationOn (fun t ↦ Q t ω) Set.univ ∧
      (Monotone fun t ↦ Q t ω) ∧
      ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂pathMeasure (fun s ↦ Q s ω) < ∞ := by
  have hcont := hQ.continuous
  have hvar := hQ.hasLocallyFiniteVariation
  have hmono := (isCovariation_self_monotone h𝓕 hM).1 Q hQ
  have hlt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞ :=
    (((isMartingaleIntegrand_iff_and_stepProcess h𝓕 hM hQ).1 V).mp hV).2
  filter_upwards [hcont, hvar, hmono, hlt] with ω hc hv hm hltω
  exact ⟨hc, hv, hm, fun t ↦ by simpa [increasingIntegral] using hltω t⟩

/-- For almost every `ω` and every `t`, the finite variation integral of `V ^ 2` against `Q` equals
the increasing integral of `‖V‖ₑ ^ 2` against the path measure of `Q`. -/
private lemma ae_ofReal_finiteVariationIntegral_eq_increasingIntegral {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M Q V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hQ : IsCovariation 𝓕 P M M Q)
    (hV : IsMartingaleIntegrand 𝓕 P M V) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ENNReal.ofReal (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q t ω) =
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω := by
  have hVmeas : Measurable (Function.uncurry V) :=
    IsStronglyProgressive.measurable_uncurry hV.isStronglyProgressive
  filter_upwards [ae_properties_of_covariation_and_integrand h𝓕 hM hQ hV] with ω hω
  rcases hω with ⟨hcont, hvar, hmono, hfin⟩
  intro t
  let μ : Measure ℝ≥0 := pathMeasure fun s ↦ Q s ω
  let f : ℝ≥0 → ℝ := fun s ↦ (V s ω) ^ 2
  have hpath : finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q t ω =
      ∫ s in Set.Ioc 0 t, f s ∂μ := by
    unfold finiteVariationIntegral
    exact ((pathIntegral_spec hvar hcont.isRightContinuous).2.2.2 hmono).2
      (fun s ↦ V s ω ^ 2) t
  rw [hpath]
  have hmeas_f : AEStronglyMeasurable f (μ.restrict (Set.Ioc 0 t)) := by
    have hmeas : Measurable fun s : ℝ≥0 ↦ V s ω :=
      hVmeas.comp (measurable_id.prodMk measurable_const)
    exact hmeas.aestronglyMeasurable.pow 2
  have hfin_f : HasFiniteIntegral f (μ.restrict (Set.Ioc 0 t)) := by
    rw [hasFiniteIntegral_iff_enorm]
    have hcongr : ∫⁻ s, ‖f s‖ₑ ∂(μ.restrict (Set.Ioc 0 t)) =
        ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂μ := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp [f]
      rw [enorm_pow]
    rw [hcongr]
    exact hfin t
  have hint : Integrable f (μ.restrict (Set.Ioc 0 t)) := ⟨hmeas_f, hfin_f⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun s ↦ sq_nonneg (V s ω))
  rw [hofReal]
  unfold increasingIntegral
  refine setLIntegral_congr_fun (μ := μ) measurableSet_Ioc fun s _ ↦ ?_
  dsimp [f]
  calc ENNReal.ofReal (V s ω ^ 2)
      = ‖V s ω ^ 2‖ₑ := (Real.enorm_eq_ofReal (sq_nonneg (V s ω))).symm
    _ = ‖V s ω‖ₑ ^ 2 := enorm_pow (V s ω) 2

/-- The terminal value of the finite variation integral of `V ^ 2` against `Q` is the Stieltjes
integral of `‖V‖ₑ ^ 2` against `Q`, almost surely. -/
private lemma terminalValue_finiteVariationIntegral_eq_stieltjesLIntegral {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M Q V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hQ : IsCovariation 𝓕 P M M Q)
    (hV : IsMartingaleIntegrand 𝓕 P M V) :
    terminalValue (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q) =ᵐ[P]
      stieltjesLIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q := by
  filter_upwards [ae_ofReal_finiteVariationIntegral_eq_increasingIntegral h𝓕 hM hQ hV,
    ae_properties_of_covariation_and_integrand h𝓕 hM hQ hV] with ω hval hprop
  rcases hprop with ⟨hcont, -, hmono, -⟩
  calc
    terminalValue (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q) ω
        = ⨆ t : ℝ≥0, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω := by
          unfold terminalValue
          exact iSup_congr fun t ↦ hval t
    _ = stieltjesLIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q ω := by
          unfold stieltjesLIntegral increasingIntegral
          exact iSup_increasingIntegral_eq_stieltjesLIntegral
            (f := fun s ω ↦ ‖V s ω‖ₑ ^ 2) hmono hcont.isRightContinuous

/-- `V² · Q` is a version of the quadratic variation of `I = V · M`. -/
private lemma isCovariation_finiteVariationIntegral_sq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M V I) (hQ : IsCovariation 𝓕 P M M Q) :
    IsCovariation 𝓕 P I I (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q) := by
  have h := isCovariation_isStochasticIntegral h𝓕 hI hI hQ
  have hfun : (fun t ω ↦ V t ω * V t ω) = fun t ω ↦ V t ω ^ 2 := by
    funext t ω
    ring
  rwa [hfun] at h

/-- The terminal value of a stopped process at a constant time `t` is the value at `t`, provided the
of-realized path is nondecreasing. -/
private lemma terminalValue_stoppedProcess_const_time_eq {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {t : ℝ≥0} (hmono : Monotone fun u ↦ ENNReal.ofReal (A u ω)) :
    terminalValue (stoppedProcess A (fun _ ↦ (t : WithTop ℝ≥0))) ω = ENNReal.ofReal (A t ω) := by
  unfold terminalValue
  refine le_antisymm (iSup_le fun u ↦ ?_) ?_
  · rw [stoppedProcess_const_time_apply]
    exact hmono (min_le_right u t)
  · have ht : stoppedProcess A (fun _ ↦ (t : WithTop ℝ≥0)) t ω = A t ω := by
      rw [stoppedProcess_const_time_apply, min_self]
    rw [← ht]
    exact le_iSup (fun u : ℝ≥0 ↦ ENNReal.ofReal
      (stoppedProcess A (fun _ ↦ (t : WithTop ℝ≥0)) u ω)) t

/-- The terminal value of the stopped process `(V² · Q)^t` is the increasing integral at time `t`,
almost surely. -/
private lemma terminalValue_stoppedProcess_finiteVariationIntegral_eq_increasingIntegral
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hQ : IsCovariation 𝓕 P M M Q) (hV : IsMartingaleIntegrand 𝓕 P M V) (t : ℝ≥0) :
    terminalValue (stoppedProcess (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q)
        (fun _ ↦ (t : WithTop ℝ≥0))) =ᵐ[P]
      fun ω ↦ increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω := by
  filter_upwards [ae_ofReal_finiteVariationIntegral_eq_increasingIntegral h𝓕 hM hQ hV] with ω hval
  have hmono : Monotone fun u : ℝ≥0 ↦ ENNReal.ofReal
      (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q u ω) := by
    intro u v huv
    dsimp only
    rw [hval u, hval v]
    exact lintegral_mono_set (Set.Ioc_subset_Ioc_right huv)
  rw [terminalValue_stoppedProcess_const_time_eq hmono, hval t]

--------------------------------- public statements ---------------------------------

/-- [kallenberg2021], Lemma 18.12: for continuous local martingales `M n`, with quadratic variations
`Q n`, and `V n` in `L(M n)`, `(V n · M n)* → 0` in probability iff `(V n² · [M n])_∞ → 0` in
probability. Both variables have values in `[0, ∞]`. -/
theorem tendstoInMeasure_totalSup_integral_iff {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℕ → ℝ≥0 → Ω → ℝ}
    (hI : ∀ n, IsStochasticIntegral 𝓕 P (M n) (V n) (I n))
    (hQ : ∀ n, IsCovariation 𝓕 P (M n) (M n) (Q n)) :
    TendstoInMeasure P (fun n ↦ totalSup (I n)) atTop (fun _ ↦ 0) ↔
      TendstoInMeasure P (fun n ↦ stieltjesLIntegral (fun s ω ↦ ‖V n s ω‖ₑ ^ 2) (Q n)) atTop
        (fun _ ↦ 0) := by
  let R : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ finiteVariationIntegral (fun t ω ↦ V n t ω ^ 2) (Q n)
  have hRcov : ∀ n, IsCovariation 𝓕 P (I n) (I n) (R n) := fun n ↦
    isCovariation_finiteVariationIntegral_sq h𝓕 (hI n) (hQ n)
  have hstep1 := tendstoInMeasure_totalSup_iff_terminalValue h𝓕
    (fun n ↦ (hI n).isContinuousLocalMartingale) (fun n ↦ (hI n).zero) hRcov
  have hstep2 : ∀ n, terminalValue (R n) =ᵐ[P]
      stieltjesLIntegral (fun s ω ↦ ‖V n s ω‖ₑ ^ 2) (Q n) := fun n ↦
    terminalValue_finiteVariationIntegral_eq_stieltjesLIntegral h𝓕
      (hI n).integrator (hQ n) (hI n).integrand
  constructor
  · intro h
    exact TendstoInMeasure.congr' (Eventually.of_forall fun n ↦ hstep2 n) EventuallyEq.rfl
      (hstep1.mp h)
  · intro h
    exact hstep1.mpr
      (TendstoInMeasure.congr' (Eventually.of_forall fun n ↦ (hstep2 n).symm) EventuallyEq.rfl h)

/-- Variant of [kallenberg2021], Lemma 18.12, at a fixed finite time: For continuous local
martingales `M n`, with quadratic variations `Q n`, and `V n` in `L(M n)`, `(V n · M n)^*_t → 0` in
probability if and only if `(V n² · [M n])_t → 0` in probability. -/
theorem tendstoInMeasure_runningSup_integral_martingale_iff {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℕ → ℝ≥0 → Ω → ℝ}
    (hI : ∀ n, IsStochasticIntegral 𝓕 P (M n) (V n) (I n))
    (hQ : ∀ n, IsCovariation 𝓕 P (M n) (M n) (Q n)) (t : ℝ≥0) :
    TendstoInMeasure P (fun n ↦ runningSup (I n) t) atTop (fun _ ↦ 0) ↔
      TendstoInMeasure P
        (fun n ↦ increasingIntegral (fun s ω ↦ ‖V n s ω‖ₑ ^ 2) (Q n) t) atTop (fun _ ↦ 0) := by
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (t : WithTop ℝ≥0)
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 t
  let R : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ finiteVariationIntegral (fun t ω ↦ V n t ω ^ 2) (Q n)
  have hRcov : ∀ n, IsCovariation 𝓕 P (I n) (I n) (R n) := fun n ↦
    isCovariation_finiteVariationIntegral_sq h𝓕 (hI n) (hQ n)
  have hIstop : ∀ n, IsContinuousLocalMartingale 𝓕 P (stoppedProcess (I n) τ) := by
    intro n
    refine ⟨isLocalMartingale_stoppedProcess h𝓕
      (hI n).isContinuousLocalMartingale.toIsLocalMartingale ?_ hτ, ?_⟩
    · exact (hI n).isContinuousLocalMartingale.continuous.mono fun ω h ↦ h.isRightContinuous
    · exact (hI n).isContinuousLocalMartingale.continuous.mono fun ω h ↦
        continuous_stoppedProcess h τ
  have hIzero : ∀ n, ∀ᵐ ω ∂P, stoppedProcess (I n) τ 0 ω = 0 := by
    intro n
    filter_upwards [(hI n).zero] with ω h
    rw [stoppedProcess_zero_time, h]
  have hRstop : ∀ n, IsCovariation 𝓕 P (stoppedProcess (I n) τ) (stoppedProcess (I n) τ)
      (stoppedProcess (R n) τ) := fun n ↦
    (isCovariation_stoppedProcess h𝓕 (hI n).isContinuousLocalMartingale
      (hI n).isContinuousLocalMartingale (hRcov n) hτ).2
  have hstep := tendstoInMeasure_totalSup_iff_terminalValue h𝓕 hIstop hIzero hRstop
  have htotal : ∀ n, totalSup (stoppedProcess (I n) τ) = fun ω ↦ runningSup (I n) t ω := by
    intro n
    funext ω
    exact totalSup_stoppedProcess_const_time (I n) t ω
  have hterm : ∀ n, terminalValue (stoppedProcess (R n) τ) =ᵐ[P]
      fun ω ↦ increasingIntegral (fun s ω ↦ ‖V n s ω‖ₑ ^ 2) (Q n) t ω := fun n ↦
    terminalValue_stoppedProcess_finiteVariationIntegral_eq_increasingIntegral h𝓕
      (hI n).integrator (hQ n) (hI n).integrand t
  have htot_iff : TendstoInMeasure P (fun n ↦ runningSup (I n) t) atTop (fun _ ↦ 0) ↔
      TendstoInMeasure P (fun n ↦ totalSup (stoppedProcess (I n) τ)) atTop (fun _ ↦ 0) := by
    have hfun : (fun n ↦ runningSup (I n) t) = fun n ↦ totalSup (stoppedProcess (I n) τ) := by
      funext n
      exact (htotal n).symm
    rw [hfun]
  have hterm_iff : TendstoInMeasure P (fun n ↦ terminalValue (stoppedProcess (R n) τ)) atTop
      (fun _ ↦ 0) ↔
      TendstoInMeasure P
        (fun n ↦ increasingIntegral (fun s ω ↦ ‖V n s ω‖ₑ ^ 2) (Q n) t) atTop (fun _ ↦ 0) := by
    constructor
    · intro h
      exact TendstoInMeasure.congr' (Eventually.of_forall fun n ↦ hterm n) EventuallyEq.rfl h
    · intro h
      exact TendstoInMeasure.congr'
        (Eventually.of_forall fun n ↦ (hterm n).symm) EventuallyEq.rfl h
  exact htot_iff.trans (hstep.trans hterm_iff)

/-- Variant of [kallenberg2021], Proposition 18.6, giving the first inequality at a fixed time: For
a continuous local martingale `M`, a version `Q` of `[M]`, `V` in `L(M)`, a version `I` of `V · M`,
a fixed time `t`, and positive levels `ε, δ` in `[0, ∞]`,
`P {(V² · [M])_t ≥ δ} ≤ P {(V · M)^*_t ≥ ε} + ε² / δ`. -/
theorem measure_increasingIntegral_ge_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M V I) (hQ : IsCovariation 𝓕 P M M Q) (t : ℝ≥0)
    {ε δ : ℝ≥0∞} (hε : 0 < ε) (hδ : 0 < δ) :
    P {ω | δ ≤ increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω} ≤
      P {ω | ε ≤ runningSup I t ω} + ε ^ 2 / δ := by
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (t : WithTop ℝ≥0)
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 t
  let R : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q
  have hRcov : IsCovariation 𝓕 P I I R := isCovariation_finiteVariationIntegral_sq h𝓕 hI hQ
  have hIstop : IsContinuousLocalMartingale 𝓕 P (stoppedProcess I τ) := by
    refine ⟨isLocalMartingale_stoppedProcess h𝓕
      hI.isContinuousLocalMartingale.toIsLocalMartingale ?_ hτ, ?_⟩
    · exact hI.isContinuousLocalMartingale.continuous.mono fun ω h ↦ h.isRightContinuous
    · exact hI.isContinuousLocalMartingale.continuous.mono fun ω h ↦
        continuous_stoppedProcess h τ
  have hIzero : ∀ᵐ ω ∂P, stoppedProcess I τ 0 ω = 0 := by
    filter_upwards [hI.zero] with ω h
    rw [stoppedProcess_zero_time, h]
  have hRstop : IsCovariation 𝓕 P (stoppedProcess I τ) (stoppedProcess I τ)
      (stoppedProcess R τ) :=
    (isCovariation_stoppedProcess h𝓕 hI.isContinuousLocalMartingale
      hI.isContinuousLocalMartingale hRcov hτ).2
  have hterm : terminalValue (stoppedProcess R τ) =ᵐ[P]
      fun ω ↦ increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω :=
    terminalValue_stoppedProcess_finiteVariationIntegral_eq_increasingIntegral h𝓕
      hI.integrator hQ hI.integrand t
  have hineq := measure_terminalValue_ge_le h𝓕 hIstop hIzero hRstop (ε := ε) (δ := δ) hε hδ
  have hset1 : P {ω | δ ≤ increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω} =
      P {ω | δ ≤ terminalValue (stoppedProcess R τ) ω} := by
    refine measure_congr ?_
    filter_upwards [hterm] with ω hω
    rw [hω]
  have hset2 : {ω | ε ≤ runningSup I t ω} = {ω | ε ≤ totalSup (stoppedProcess I τ) ω} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, totalSup_stoppedProcess_const_time]
  calc
    P {ω | δ ≤ increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω}
        = P {ω | δ ≤ terminalValue (stoppedProcess R τ) ω} := hset1
    _ ≤ P {ω | ε ≤ totalSup (stoppedProcess I τ) ω} + ε ^ 2 / δ := hineq
    _ = P {ω | ε ≤ runningSup I t ω} + ε ^ 2 / δ := by rw [hset2]

/-- Variant of [kallenberg2021], Proposition 18.6, giving the second inequality at a fixed time: For
a continuous local martingale `M`, a version `Q` of `[M]`, `V` in `L(M)`, a version `I` of `V · M`,
a fixed time `t`, and positive levels `ε, δ` in `[0, ∞]`,
`P {(V · M)^*_t ≥ δ} ≤ P {(V² · [M])_t ≥ ε} + 4 ε / δ²`. -/
theorem measure_runningSup_ge_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M V I) (hQ : IsCovariation 𝓕 P M M Q) (t : ℝ≥0)
    {ε δ : ℝ≥0∞} (hε : 0 < ε) (hδ : 0 < δ) :
    P {ω | δ ≤ runningSup I t ω} ≤
      P {ω | ε ≤ increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω} + 4 * ε / δ ^ 2 := by
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (t : WithTop ℝ≥0)
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 t
  let R : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q
  have hRcov : IsCovariation 𝓕 P I I R := isCovariation_finiteVariationIntegral_sq h𝓕 hI hQ
  have hIstop : IsContinuousLocalMartingale 𝓕 P (stoppedProcess I τ) := by
    refine ⟨isLocalMartingale_stoppedProcess h𝓕
      hI.isContinuousLocalMartingale.toIsLocalMartingale ?_ hτ, ?_⟩
    · exact hI.isContinuousLocalMartingale.continuous.mono fun ω h ↦ h.isRightContinuous
    · exact hI.isContinuousLocalMartingale.continuous.mono fun ω h ↦
        continuous_stoppedProcess h τ
  have hIzero : ∀ᵐ ω ∂P, stoppedProcess I τ 0 ω = 0 := by
    filter_upwards [hI.zero] with ω h
    rw [stoppedProcess_zero_time, h]
  have hRstop : IsCovariation 𝓕 P (stoppedProcess I τ) (stoppedProcess I τ)
      (stoppedProcess R τ) :=
    (isCovariation_stoppedProcess h𝓕 hI.isContinuousLocalMartingale
      hI.isContinuousLocalMartingale hRcov hτ).2
  have hterm : terminalValue (stoppedProcess R τ) =ᵐ[P]
      fun ω ↦ increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω :=
    terminalValue_stoppedProcess_finiteVariationIntegral_eq_increasingIntegral h𝓕
      hI.integrator hQ hI.integrand t
  have hineq := measure_totalSup_ge_le h𝓕 hIstop hIzero hRstop (ε := ε) (δ := δ) hε hδ
  have hset1 : {ω | δ ≤ runningSup I t ω} = {ω | δ ≤ totalSup (stoppedProcess I τ) ω} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, totalSup_stoppedProcess_const_time]
  have hset2 : P {ω | ε ≤ terminalValue (stoppedProcess R τ) ω} =
      P {ω | ε ≤ increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω} := by
    refine measure_congr ?_
    filter_upwards [hterm] with ω hω
    rw [hω]
  calc
    P {ω | δ ≤ runningSup I t ω} = P {ω | δ ≤ totalSup (stoppedProcess I τ) ω} := by rw [hset1]
    _ ≤ P {ω | ε ≤ terminalValue (stoppedProcess R τ) ω} + 4 * ε / δ ^ 2 := hineq
    _ = P {ω | ε ≤ increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω} + 4 * ε / δ ^ 2 := by
        rw [hset2]

end Kallenberg.Internal.StochasticCalculus
