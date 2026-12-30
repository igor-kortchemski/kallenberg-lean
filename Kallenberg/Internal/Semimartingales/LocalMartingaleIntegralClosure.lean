/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.IntegralBilinearity
public import Kallenberg.Internal.Semimartingales.LocalMartingales
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.Semimartingales.StepProcesses
public import Kallenberg.Internal.Semimartingales.StoppedPaths

/-! # The integral with respect to a local martingale is a local martingale

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SemimartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Elementary integrals of martingales, and path congruences -/

section ElementaryIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- The clamped coefficient `max (-C) (min C x)` is bounded by `C` when `C ≥ 0`. -/
private lemma abs_clamped_le {C x : ℝ} (hC : 0 ≤ C) : |max (-C) (min C x)| ≤ C := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A finite sum of martingales is a martingale. -/
private lemma martingale_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0 → Ω → ℝ}
    (hf : ∀ i ∈ s, Martingale (f i) 𝓕 P) :
    Martingale (fun t ω ↦ ∑ i ∈ s, f i t ω) 𝓕 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun t ω => ∑ i ∈ (∅ : Finset ι), f i t ω) = 0 := by
        funext t ω
        simp
      rw [h0]
      exact martingale_zero ℝ 𝓕 P
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have h := h1.add h2
      convert h using 1
      funext t ω
      simp [Finset.sum_insert ha]

/-- Step for [kallenberg2021], Theorem 20.4: the elementary integral of a martingale with almost
surely right-continuous paths is a martingale. -/
private lemma martingale_stepProcess_integral (h𝓕 : 𝓕.IsCompleteFor P) {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N 𝓕 P) (hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω) {V : StepProcess 𝓕}
    (hV : V.IsElementary) : Martingale (V.integral N) 𝓕 P := by
  obtain ⟨C, hC⟩ := hV.bounded
  set C' : ℝ := max C 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hCb : ∀ t ω, |V.toProcess t ω| ≤ C' := fun t ω => (hC t ω).trans (le_max_left _ _)
  let W : StepProcess 𝓕 :=
    { length := V.length
      time := V.time
      coeff := fun k ω => max (-C') (min C' (V.coeff k ω))
      isStoppingTime := V.isStoppingTime
      mono := V.mono
      measurable_coeff := fun k =>
        measurable_const.max (measurable_const.min (V.measurable_coeff k)) }
  have hW_int : W.integral N = V.integral N := by
    funext t ω
    refine Finset.sum_congr rfl fun k _ => ?_
    change max (-C') (min C' (V.coeff k ω)) * (stoppedProcess N (V.time k.succ) t ω -
      stoppedProcess N (V.time k.castSucc) t ω) = _
    rcases (V.mono ω k.castSucc_lt_succ.le).lt_or_eq with h | h
    · obtain ⟨u, hu⟩ := exists_toProcess_eq_coeff V k h
      have hle := abs_le.mp (hCb u ω)
      rw [hu] at hle
      rw [min_eq_right hle.2, max_eq_right hle.1]
    · rw [stoppedProcess_congr_time (M := N) h t, sub_self, mul_zero, mul_zero]
  have hWb (k : Fin W.length) : ∀ᵐ ω ∂P, |W.coeff k ω| ≤ C' :=
    .of_forall fun ω => abs_clamped_le hC0
  have hterm (k : Fin W.length) : Martingale (fun t ω => W.coeff k ω *
      (stoppedProcess N (W.time k.succ) t ω - stoppedProcess N (W.time k.castSucc) t ω)) 𝓕 P := by
    have hξ := W.measurable_coeff k
    have h1 := martingale_mul_sub_stoppedProcess_of_rc h𝓕 hN hNrc (W.isStoppingTime k.castSucc) hξ (hWb k)
    have hξu : Measurable[(W.isStoppingTime k.succ).ambientSpace] (W.coeff k) :=
      hξ.mono (Kallenberg.Internal.Martingale.ambientSpace_mono (W.isStoppingTime k.castSucc)
        (W.isStoppingTime k.succ) fun ω => W.mono ω k.castSucc_lt_succ.le) le_rfl
    have h2 := martingale_mul_sub_stoppedProcess_of_rc h𝓕 hN hNrc (W.isStoppingTime k.succ) hξu (hWb k)
    have h := h1.sub h2
    convert h using 1
    funext t ω
    simp only [Pi.sub_apply]
    ring
  have hsum : Martingale (fun t ω => ∑ k : Fin W.length, W.coeff k ω *
      (stoppedProcess N (W.time k.succ) t ω - stoppedProcess N (W.time k.castSucc) t ω)) 𝓕 P :=
    martingale_finset_sum Finset.univ fun k _ => hterm k
  have hWmart : Martingale (W.integral N) 𝓕 P := by
    convert hsum using 1
    funext t ω
    simp only [StepProcess.integral]
  rwa [hW_int] at hWmart

omit [𝓕.IsRightContinuous] in
/-- The Stieltjes integral of a step process depends only on the values of the integrator at a fixed
`ω`. -/
private lemma stepProcess_integral_congr_integrator (V : StepProcess 𝓕) {X Y : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : ∀ s, X s ω = Y s ω) (t : ℝ≥0) : V.integral X t ω = V.integral Y t ω := by
  simp only [StepProcess.integral, stoppedProcess]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h, h]

/-- If two integrands agree on `(0, ρ]` and the integrator is stopped at `ρ`, their Stieltjes
integrals agree. -/
private lemma finiteVariationIntegral_stopped_eq_of_eq_on_le {L V V' : ℝ≥0 → Ω → ℝ} {ρ : Ω → WithTop ℝ≥0}
    {ω : Ω} (hx : LocallyBoundedVariationOn (fun t ↦ L t ω) Set.univ)
    (hrc : IsRightContinuous fun t ↦ L t ω)
    (hVeq : ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ ρ ω → V s ω = V' s ω) (t : ℝ≥0) :
    finiteVariationIntegral V' (stoppedProcess L ρ) t ω =
      finiteVariationIntegral V (stoppedProcess L ρ) t ω := by
  cases hρ : ρ ω with
  | top =>
      simp only [stoppedProcess, hρ, untopA_min_top, finiteVariationIntegral]
      exact pathIntegral_congr _ fun s hs _ => (hVeq s hs (by rw [hρ]; exact le_top)).symm
  | coe c =>
      simp only [stoppedProcess, hρ, untopA_min_coe, finiteVariationIntegral]
      rw [pathIntegral_stop hx hrc (fun s => V' s ω) c t,
        pathIntegral_stop hx hrc (fun s => V s ω) c t]
      exact pathIntegral_congr _ fun s hs hst =>
        (hVeq s hs (by rw [hρ]; exact WithTop.coe_le_coe.2 (hst.trans (min_le_right _ _)))).symm

end ElementaryIntegral

/-! ### Predictable indicators of stopped intervals -/

section Indicators

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For an optional time `τ`, the indicator of `(0, τ]` is strongly predictable. -/
private lemma isStronglyPredictable_indicator_Ioc_time {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyPredictable 𝓕
      (fun t ω => if (0 : ℝ≥0) < t ∧ (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) := by
  classical
  let V : StepProcess 𝓕 :=
    { length := 1
      time := fun k ω => if k = 0 then (0 : WithTop ℝ≥0) else τ ω
      coeff := fun _ _ => (1 : ℝ)
      isStoppingTime := by
        intro k
        fin_cases k
        · simpa using isStoppingTime_const 𝓕 (0 : ℝ≥0)
        · simpa using hτ
      mono := by
        intro ω i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      measurable_coeff := fun _ => measurable_const }
  have hproc : V.toProcess =
      fun t ω => if (0 : ℝ≥0) < t ∧ (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0 := by
    funext t ω
    rw [StepProcess.toProcess]
    change (∑ k : Fin 1, {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω}.indicator (V.coeff k) ω) = _
    rw [Fin.sum_univ_one]
    simp only [V]
    rw [Set.indicator_apply]
    apply if_congr
    · exact ⟨fun h => ⟨WithTop.coe_lt_coe.mp h.1, h.2⟩, fun h => ⟨WithTop.coe_lt_coe.mpr h.1, h.2⟩⟩
    · rfl
    · rfl
  rw [← hproc]
  exact (stepProcess_isStronglyPredictable_and_zero V).1

/-- For an optional time `τ`, the indicator of `(0, τ]` is predictable. -/
private lemma isPredictableProcess_indicator_Ioc_time {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableProcess 𝓕 P
      (fun t ω => if (0 : ℝ≥0) < t ∧ (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) :=
  ⟨_, isStronglyPredictable_indicator_Ioc_time hτ, Indistinguishable.refl P _⟩

end Indicators

/-! ### The stopped Stieltjes integral of a bounded-jump local martingale -/

section StoppedIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For fixed `t` and a step process `W`, the function `ω ↦ ∫ (0,t] |W - V'| d|A'|` is almost surely
measurable, provided `V'` is predictable and `A'` is adapted with regular paths. -/
private lemma aemeasurable_increasingIntegral_stepProcess_sub
    {A' V₀ V' : ℝ≥0 → Ω → ℝ} (hA'ad : Adapted 𝓕 A')
    (hA'var : ∀ ω, LocallyBoundedVariationOn (fun t ↦ A' t ω) Set.univ)
    (hA'rc : ∀ ω, IsRightContinuous fun t ↦ A' t ω)
    (hV₀sp : IsStronglyPredictable 𝓕 V₀) (hV'V₀ : Indistinguishable P V' V₀)
    (W : StepProcess 𝓕) (t : ℝ≥0) :
    AEMeasurable (fun ω =>
      increasingIntegral (fun s ω => ‖W.toProcess s ω - V' s ω‖ₑ)
        (fun s ω => pathVariation (fun r ↦ A' r ω) s) t ω) P := by
  classical
  let v : ℝ≥0 → Ω → ℝ := fun s ω => pathVariation (fun r ↦ A' r ω) s
  have hva : Adapted 𝓕 v := adapted_pathVariation hA'ad hA'rc
  have hvm : ∀ ω, Monotone fun t ↦ v t ω := fun ω => monotone_pathVariation (hA'var ω)
  have hvr : ∀ ω, IsRightContinuous fun t ↦ v t ω := fun ω =>
    isRightContinuous_pathVariation (hA'var ω) (hA'rc ω)
  have hWprog : IsStronglyProgressive 𝓕 W.toProcess :=
    (stepProcess_isStronglyPredictable_and_zero W).1.isStronglyProgressive
  have hV₀prog : IsStronglyProgressive 𝓕 V₀ := hV₀sp.isStronglyProgressive
  have hsub : IsStronglyProgressive 𝓕 (fun s ω => W.toProcess s ω - V₀ s ω) :=
    hWprog.sub hV₀prog
  have hinf : IsStronglyProgressive 𝓕 (fun s ω => ‖W.toProcess s ω - V₀ s ω‖ₑ) := by
    intro s
    exact (continuous_enorm.stronglyMeasurable).comp_measurable (hsub s).measurable
  have hadapt : Adapted 𝓕 (fun t ω => increasingIntegral
      (fun s ω => ‖W.toProcess s ω - V₀ s ω‖ₑ) v t ω) :=
    adapted_increasingIntegral_of_isCadlag hva hvm hvr hinf
  have hmeas : Measurable (fun ω => increasingIntegral
      (fun s ω => ‖W.toProcess s ω - V₀ s ω‖ₑ) v t ω) :=
    (hadapt t).mono (𝓕.le t) le_rfl
  refine ⟨_, hmeas, ?_⟩
  filter_upwards [hV'V₀] with ω hω
  simp only [v, increasingIntegral]
  refine lintegral_congr fun s => ?_
  rw [hω s]

/-- Step for [kallenberg2021], Theorem 20.4 (iii): if `L` is a cadlag local martingale of locally
finite variation, stopped at a time `ρ` at which it has integrable total variation and the integrand
is bounded on `(0, ρ]`, then the stopped Stieltjes integral is a martingale. -/
private theorem martingale_stopped_finiteVariationIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {L V : ℝ≥0 → Ω → ℝ} {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hL : IsLocalMartingale 𝓕 P L) (hLcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω)
    (hLv : HasLocallyFiniteVariation P L)
    (hmart : Martingale (fun t ω ↦ stoppedProcess L ρ t ω - L 0 ω) 𝓕 P)
    (hvarfin : ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess L ρ t ω) Set.univ ∂P < ∞)
    (hV : IsLocallyBoundedPredictable 𝓕 P V)
    {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) ≤ ρ ω → |V t ω| ≤ C) :
    Martingale (stoppedProcess (finiteVariationIntegral V L) ρ) 𝓕 P := by
  classical
  let A : ℝ≥0 → Ω → ℝ := stoppedProcess L ρ
  have hAstron : StronglyAdapted 𝓕 A :=
    stronglyAdapted_stoppedProcess_of_rc h𝓕 hL.stronglyAdapted
      (hLcad.mono fun ω h => h.isRightContinuous) hρ
  have hAad : Adapted 𝓕 A := fun t => (hAstron t).measurable
  have hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω := by
    filter_upwards [hLcad] with ω hω
    exact isCadlag_stoppedPath hω
  have hAvar : HasLocallyFiniteVariation P A := by
    filter_upwards [hLv] with ω hω
    exact locallyBoundedVariationOn_stoppedProcess hω ρ
  obtain ⟨A', hA'ad, hA'cad, hA'var, hAA'⟩ :=
    exists_isCadlag_indistinguishable_of_ae h𝓕 hAad hAcad hAvar
  have hA'rc : ∀ ω, IsRightContinuous fun t ↦ A' t ω := fun ω => (hA'cad ω).isRightContinuous
  have hvarfin' : ∫⁻ ω, eVariationOn (fun t ↦ A' t ω) Set.univ ∂P < ∞ := by
    rw [lintegral_congr_ae (by
      filter_upwards [hAA'] with ω hω
      exact eVariationOn.eq_of_eqOn (s := Set.univ) fun s _ => (hω s).symm)]
    exact hvarfin
  let N : ℝ≥0 → Ω → ℝ := fun t ω => A' t ω - L 0 ω
  have hN : Martingale N 𝓕 P := by
    refine Martingale.congr_ae h𝓕 hmart ?_
    intro t
    filter_upwards [hAA'] with ω hω
    have h := hω t
    dsimp only [N, A] at h ⊢
    rw [h]
  have hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω :=
    .of_forall fun ω => (hA'rc ω).sub (IsRightContinuous.const (c := L 0 ω))
  let V' : ℝ≥0 → Ω → ℝ := fun t ω =>
    V t ω * (if (0 : ℝ≥0) < t ∧ (t : WithTop ℝ≥0) ≤ ρ ω then (1 : ℝ) else 0)
  have hV'eq : ∀ t ω, (0 : ℝ≥0) < t ∧ (t : WithTop ℝ≥0) ≤ ρ ω → V' t ω = V t ω := by
    intro t ω h
    simp only [V']
    rw [ite_eq_left h, mul_one]
  have hV'pred : IsPredictableProcess 𝓕 P V' :=
    isPredictableProcess_mul hV.isPredictableProcess (isPredictableProcess_indicator_Ioc_time hρ)
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hCb : ∀ᵐ ω ∂P, ∀ t, |V' t ω| ≤ C' := by
    filter_upwards [hC] with ω hω t
    by_cases h : (0 : ℝ≥0) < t ∧ (t : WithTop ℝ≥0) ≤ ρ ω
    · rw [hV'eq t ω h]
      exact (hω t h.1 h.2).trans (le_max_left _ _)
    · simp only [V']
      rw [ite_eq_right h, mul_zero, abs_zero]
      exact hC'0
  have hV'lb : IsLocallyBoundedPredictable 𝓕 P V' :=
    { isPredictableProcess := hV'pred
      exists_localizing := ⟨fun _ _ => ⊤, isLocalizingSequence_const_top 𝓕 P, fun _ =>
        ⟨C', by filter_upwards [hCb] with ω hω t _ _; exact hω t⟩⟩ }
  let v : ℝ≥0 → Ω → ℝ := fun t ω => pathVariation (fun s ↦ A' s ω) t
  have hva : Adapted 𝓕 v := adapted_pathVariation hA'ad hA'rc
  have hvm : ∀ ω, Monotone fun t ↦ v t ω := fun ω => monotone_pathVariation (hA'var ω)
  have hvr : ∀ ω, IsRightContinuous fun t ↦ v t ω := fun ω =>
    isRightContinuous_pathVariation (hA'var ω) (hA'rc ω)
  have hvmeas : ∀ t, Measurable (v t) := fun t => (hva t).mono (𝓕.le t) le_rfl
  obtain ⟨W, hWelem, hWlim⟩ := exists_isElementary_bounded_tendsto_increasingIntegral
    (𝓕 := 𝓕) (P := P) (A := v) (V := V') hvmeas (.of_forall fun ω => ⟨hvm ω, hvr ω⟩)
    (p := 1) le_rfl hV'pred hCb
  have hWlim' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun n ↦ increasingIntegral
      (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ) v t ω) atTop (𝓝 0) :=
    hWlim.mono fun ω hω t => by simpa only [ENNReal.rpow_one] using hω t
  have hV'meas : ∀ᵐ ω ∂P, Measurable fun s ↦ V' s ω :=
    ae_measurable_path_of_isPredictableProcess hV'pred
  obtain ⟨V₀, hV₀sp, hV'V₀⟩ := hV'pred
  have hg : StronglyAdapted 𝓕 (finiteVariationIntegral V' A') := by
    have hreg := finiteVariationIntegral_regular_of_isLocallyBoundedPredictable h𝓕 hA'ad
      (.of_forall hA'cad) (.of_forall hA'var) hV'lb
    exact hreg.1.stronglyAdapted
  have hf : ∀ n, Martingale ((W n).integral N) 𝓕 P :=
    fun n => martingale_stepProcess_integral h𝓕 hN hNrc (hWelem n).1
  have hl1 : ∀ t : ℝ≥0, Tendsto (fun n ↦ ∫⁻ ω,
      ‖(W n).integral N t ω - finiteVariationIntegral V' A' t ω‖ₑ ∂P) atTop (𝓝 0) := by
    intro t
    let G : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (2 * C') * ENNReal.ofReal (v t ω)
    have hF_meas : ∀ n, AEMeasurable (fun ω => increasingIntegral
        (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ) v t ω) P :=
      fun n => aemeasurable_increasingIntegral_stepProcess_sub hA'ad hA'var hA'rc hV₀sp hV'V₀ (W n) t
    have hF_bound : ∀ n, (fun ω => increasingIntegral
        (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ) v t ω) ≤ᵐ[P] G := by
      intro n
      filter_upwards [hCb] with ω hωC
      have hpt : ∀ s, ‖(W n).toProcess s ω - V' s ω‖ₑ ≤ ENNReal.ofReal (2 * C') := by
        intro s
        have h1 := (hWelem n).2 s ω
        have h2 := hωC s
        calc ‖(W n).toProcess s ω - V' s ω‖ₑ
            ≤ ‖(W n).toProcess s ω‖ₑ + ‖V' s ω‖ₑ := enorm_sub_le
          _ ≤ ENNReal.ofReal C' + ENNReal.ofReal C' := by
              refine add_le_add ?_ ?_
              · rw [Real.enorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal h1
              · rw [Real.enorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal h2
          _ = ENNReal.ofReal (2 * C') := by
              rw [← ENNReal.ofReal_add hC'0 hC'0]
              congr 1
              ring
      simp only [G, increasingIntegral]
      calc ∫⁻ s in Set.Ioc 0 t, ‖(W n).toProcess s ω - V' s ω‖ₑ ∂pathMeasure (fun s => v s ω)
          ≤ ∫⁻ _ in Set.Ioc 0 t, ENNReal.ofReal (2 * C') ∂pathMeasure (fun s => v s ω) :=
            setLIntegral_mono' measurableSet_Ioc fun s _ => hpt s
        _ = ENNReal.ofReal (2 * C') * pathMeasure (fun s => v s ω) (Set.Ioc 0 t) := by
            rw [setLIntegral_const]
        _ = ENNReal.ofReal (2 * C') * ENNReal.ofReal (v t ω) := by
            rw [(Kallenberg.Internal.Compensator.pathMeasure_spec (hvm ω) (hvr ω)).1 0 t]
            simp only [v, pathVariation_zero, sub_zero]
    have hG_fin : ∫⁻ ω, G ω ∂P ≠ ∞ := by
      have hle : (fun ω => ENNReal.ofReal (v t ω)) ≤ᵐ[P]
          fun ω => eVariationOn (fun s ↦ A' s ω) Set.univ := by
        refine .of_forall fun ω => ?_
        have h1 : ENNReal.ofReal (v t ω) ≤ eVariationOn (fun s ↦ A' s ω) (Set.Icc 0 t) := by
          rw [show v t ω = (eVariationOn (fun s ↦ A' s ω) (Set.Icc 0 t)).toReal from rfl]
          exact ENNReal.ofReal_toReal_le
        exact h1.trans (eVariationOn.mono _ (Set.subset_univ _))
      have hInt_le : ∫⁻ ω, ENNReal.ofReal (v t ω) ∂P ≤
          ∫⁻ ω, eVariationOn (fun s ↦ A' s ω) Set.univ ∂P := lintegral_mono_ae hle
      have hInt_lt : ∫⁻ ω, ENNReal.ofReal (v t ω) ∂P < ∞ := lt_of_le_of_lt hInt_le hvarfin'
      have hG_eq : ∫⁻ ω, G ω ∂P =
          ENNReal.ofReal (2 * C') * ∫⁻ ω, ENNReal.ofReal (v t ω) ∂P := by
        simp only [G]
        rw [lintegral_const_mul' (ENNReal.ofReal (2 * C')) (fun ω => ENNReal.ofReal (v t ω))
          ENNReal.ofReal_ne_top]
      rw [hG_eq]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hInt_lt.ne
    have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun n => increasingIntegral
        (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ) v t ω) atTop (𝓝 0) := by
      filter_upwards [hWlim'] with ω hω
      exact hω t
    have hInt_lim : Tendsto (fun n => ∫⁻ ω, increasingIntegral
        (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ) v t ω ∂P) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence' (μ := P)
        (F := fun n ω => increasingIntegral (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ) v t ω)
        (f := fun _ => 0) (bound := G) hF_meas hF_bound hG_fin hF_lim
      simpa using h
    have hpt_bound : ∀ n, ∀ᵐ ω ∂P,
        ‖(W n).integral N t ω - finiteVariationIntegral V' A' t ω‖ₑ ≤
          increasingIntegral (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ) v t ω := by
      intro n
      filter_upwards [hAA', hCb, hV'meas] with ω hAAω hCω hVmeasω
      have hA'0 : A' 0 ω = L 0 ω := by
        rw [← hAAω 0]
        exact stoppedProcess_zero_time L ρ ω
      have hN_eq : ∀ s, N s ω = (fun s (ω' : Ω) => A' s ω' - A' 0 ω') s ω := by
        intro s
        simp only [N, hA'0]
      have hstep1 : (W n).integral N t ω = (W n).integral A' t ω := by
        rw [stepProcess_integral_congr_integrator (V := W n) (X := N)
          (Y := fun s (ω' : Ω) => A' s ω' - A' 0 ω') (ω := ω) hN_eq t,
          ← (stepProcess_integral_basic (W n) A' ω).2.1 t]
      have hstep2 : (W n).integral A' t ω = finiteVariationIntegral (W n).toProcess A' t ω :=
        (finiteVariationIntegral_toProcess (W n) A' (hA'var ω) (hA'rc ω) t).symm
      have hf_eq : (W n).integral N t ω = finiteVariationIntegral (W n).toProcess A' t ω := by
        rw [hstep1, hstep2]
      have hWpath : Measurable fun s : ℝ≥0 => (W n).toProcess s ω :=
        measurable_section_of_isStronglyProgressive
          ((stepProcess_isStronglyPredictable_and_zero (W n)).1.isStronglyProgressive) ω
      have hWint : IntegrableOn (fun s => (W n).toProcess s ω) (Set.Ioc 0 t)
          (pathVariationMeasure (fun s => A' s ω)) :=
        integrableOn_pathVariationMeasure_of_bound (hA'var ω) (hA'rc ω) hWpath
          (fun s _ _ => (hWelem n).2 s ω)
      have hVint : IntegrableOn (fun s => V' s ω) (Set.Ioc 0 t)
          (pathVariationMeasure (fun s => A' s ω)) :=
        integrableOn_pathVariationMeasure_of_bound (hA'var ω) (hA'rc ω) hVmeasω
          (fun s _ _ => hCω s)
      have hbd : ∀ s, |(W n).toProcess s ω - V' s ω| ≤ 2 * C' := by
        intro s
        calc |(W n).toProcess s ω - V' s ω|
            ≤ |(W n).toProcess s ω| + |V' s ω| := by
              simpa only [sub_eq_add_neg, abs_neg] using
                abs_add_le ((W n).toProcess s ω) (-V' s ω)
          _ ≤ C' + C' := add_le_add ((hWelem n).2 s ω) (hCω s)
          _ = 2 * C' := by ring
      have hsubint : IntegrableOn (fun s => (W n).toProcess s ω - V' s ω) (Set.Ioc 0 t)
          (pathVariationMeasure (fun s => A' s ω)) :=
        integrableOn_pathVariationMeasure_of_bound (hA'var ω) (hA'rc ω) (hWpath.sub hVmeasω)
          (fun s _ _ => hbd s)
      have hdiff_eq : (W n).integral N t ω - finiteVariationIntegral V' A' t ω =
          pathIntegral (fun s => (W n).toProcess s ω - V' s ω) (fun s => A' s ω) t := by
        rw [hf_eq]
        simp only [finiteVariationIntegral]
        exact (pathIntegral_sub (hA'var ω) (hA'rc ω) hWint hVint).symm
      rw [hdiff_eq]
      calc ‖pathIntegral (fun s => (W n).toProcess s ω - V' s ω) (fun s => A' s ω) t‖ₑ
          ≤ ∫⁻ s in Set.Ioc 0 t, ‖(W n).toProcess s ω - V' s ω‖ₑ
              ∂pathVariationMeasure (fun s => A' s ω) :=
            (pathIntegral_spec (hA'var ω) (hA'rc ω)).2.2.1 _ t hsubint
        _ = increasingIntegral (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ) v t ω := by
            simp only [increasingIntegral, pathVariationMeasure, v]
    have hInt_le : ∀ n, ∫⁻ ω,
        ‖(W n).integral N t ω - finiteVariationIntegral V' A' t ω‖ₑ ∂P ≤
          ∫⁻ ω, increasingIntegral (fun s ω => ‖(W n).toProcess s ω - V' s ω‖ₑ) v t ω ∂P :=
      fun n => lintegral_mono_ae (hpt_bound n)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hInt_lim
      (fun _ => zero_le) hInt_le
  have hg_mart : Martingale (finiteVariationIntegral V' A') 𝓕 P :=
    martingale_of_tendsto_lintegral hf hg hl1
  have hFL_eq : Indistinguishable P (finiteVariationIntegral V' A')
      (stoppedProcess (finiteVariationIntegral V L) ρ) := by
    filter_upwards [hLcad, hLv, hAA'] with ω hLcadω hLvω hAAω
    intro t
    have hx : LocallyBoundedVariationOn (fun s => L s ω) Set.univ := hLvω
    have hrc : IsRightContinuous fun s => L s ω := hLcadω.isRightContinuous
    calc finiteVariationIntegral V' A' t ω
        = finiteVariationIntegral V' (stoppedProcess L ρ) t ω := by
          simp only [finiteVariationIntegral]
          exact pathIntegral_congr_integrator (v := fun s => V' s ω)
            (x := fun s => A' s ω) (y := fun s => stoppedProcess L ρ s ω)
            (fun s => (hAAω s).symm) t
      _ = finiteVariationIntegral V (stoppedProcess L ρ) t ω :=
          finiteVariationIntegral_stopped_eq_of_eq_on_le (L := L) (ω := ω) hx hrc
            (fun s hs hle => (hV'eq s ω ⟨hs, hle⟩).symm) t
      _ = stoppedProcess (finiteVariationIntegral V L) ρ t ω :=
          finiteVariationIntegral_stoppedProcess (A := L) (ω := ω) hx hrc V ρ t
  exact Martingale.congr_ae h𝓕 hg_mart (fun t => by
    filter_upwards [hFL_eq] with ω hω
    exact hω t)

/-- Step for [kallenberg2021], Theorem 20.4 (iii): the Stieltjes integral of a locally bounded,
predictable process with respect to a cadlag local martingale of locally integrable variation is a
local martingale. -/
theorem isLocalMartingale_finiteVariationIntegral (h𝓕 : 𝓕.IsCompleteFor P) {L V : ℝ≥0 → Ω → ℝ}
    (hL : IsLocalMartingale 𝓕 P L) (hLcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω)
    (hLv : HasLocallyIntegrableVariation 𝓕 P L) (hV : IsLocallyBoundedPredictable 𝓕 P V) :
    IsLocalMartingale 𝓕 P (finiteVariationIntegral V L) := by
  obtain ⟨σ, hσ, hσm⟩ := hL.exists_localizing
  obtain ⟨τ, hτ, hτv⟩ := hLv.exists_localizing
  obtain ⟨υ, hυ, hυb⟩ := hV.exists_localizing
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (min (σ n ω) (τ n ω)) (υ n ω)
  have hρ : IsLocalizingSequence 𝓕 ρ P := (hσ.min hτ).min hυ
  have hloc : ∀ n, Martingale (stoppedProcess (finiteVariationIntegral V L) (ρ n)) 𝓕 P := by
    intro n
    have hmn : Martingale (fun t ω ↦ stoppedProcess L (ρ n) t ω - L 0 ω) 𝓕 P :=
      martingale_stoppedProcess_sub_initial_of_le h𝓕
        (hLcad.mono fun ω h => h.isRightContinuous) (hσm n) (hρ.isStoppingTime n)
        (fun ω => (min_le_left _ _).trans (min_le_left _ _))
    have hvarfin : ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess L (ρ n) t ω) Set.univ ∂P < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (hτv n)
      exact eVariationOn_stoppedProcess_mono (A := L) (ω := ω)
        (show ρ n ω ≤ τ n ω from (min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨C, hC⟩ := hυb n
    exact martingale_stopped_finiteVariationIntegral h𝓕 (hρ.isStoppingTime n) hL hLcad
      hLv.hasLocallyFiniteVariation hmn hvarfin hV (C := C) (by
        filter_upwards [hC] with ω hω t ht htρ
        exact hω t ht (htρ.trans (min_le_right _ _)))
  have hreg := finiteVariationIntegral_regular_of_isLocallyBoundedPredictable h𝓕
    (hL.stronglyAdapted.adapted) hLcad hLv.hasLocallyFiniteVariation hV
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ finiteVariationIntegral V L t ω :=
    hreg.2.1.mono fun ω h => h.isRightContinuous
  exact (isLocalMartingale_iff_forall_stoppedProcess h𝓕 hrc hρ).2 fun n =>
    isLocalMartingale_of_martingale (hloc n)

end StoppedIntegral

section PredictableIntegralTarget

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 20.4 (iii): if `X` is a local martingale, so is `V · X`. -/
theorem isLocalMartingale_predictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalMartingale 𝓕 P X) (hY : IsPredictableIntegral 𝓕 P X V Y) :
    IsLocalMartingale 𝓕 P Y := by
  have hY' := hY
  obtain ⟨hV, M, A, _, hdec, -, -⟩ := hY
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := by
    filter_upwards [hdec.indistinguishable, hdec.isCadlag_martingale, hdec.isCadlag_variation] with ω h1 h2 h3
    rw [show (fun t ↦ X t ω) = fun t ↦ M t ω + A t ω from funext h1]
    exact h2.fun_add h3
  obtain ⟨M', M'', hXeq, hM'l, hM'cad, hM''l, hM''cad, hM'0, hM'v, hM''j⟩ :=
    exists_isLocalMartingale_add_abs_pathJump_le h𝓕 hX hXcad one_pos
  have hL2 : IsLocalL2Martingale 𝓕 P (fun t ω ↦ M'' t ω - M'' 0 ω) :=
    isLocalL2Martingale_sub_initial_of_abs_pathJump_le h𝓕 hM''l hM''cad hM''j
  have hdec2 : IsSemimartingaleDecomposition 𝓕 P X M'' M' :=
    { adapted := hdec.adapted
      isLocalMartingale := hM''l
      isCadlag_martingale := hM''cad
      adapted_variation := hM'l.stronglyAdapted.adapted
      isCadlag_variation := hM'cad
      zero_variation := hM'0
      hasLocallyFiniteVariation := hM'v.hasLocallyFiniteVariation
      indistinguishable := .of_forall fun ω t => by
        rw [hXeq t ω, add_comm] }
  have hIint : IsPredictableL2Integrand 𝓕 P (fun t ω ↦ M'' t ω - M'' 0 ω) V :=
    isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hL2 hV
  obtain ⟨I', hI'⟩ := exists_isL2MartingaleIntegral h𝓕 hL2 hIint
  have hYeq' : Indistinguishable P Y fun t ω ↦ I' t ω + finiteVariationIntegral V M' t ω :=
    (isPredictableIntegral_iff h𝓕 hdec2 hV hI' Y).1 hY'
  have hI'l : IsLocalMartingale 𝓕 P I' :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hI'.isLocalL2Martingale
      hI'.isLocalL2Martingale).1.1
  have hI'c : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ I' t ω :=
    ((isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hI'.isLocalL2Martingale
      hI'.isLocalL2Martingale).1.2.1).mono fun ω h => h.isRightContinuous
  have hFVl : IsLocalMartingale 𝓕 P (finiteVariationIntegral V M') :=
    isLocalMartingale_finiteVariationIntegral h𝓕 hM'l hM'cad hM'v hV
  have hFVc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ finiteVariationIntegral V M' t ω :=
    (finiteVariationIntegral_regular_of_isLocallyBoundedPredictable h𝓕 hM'l.stronglyAdapted.adapted
      hM'cad hM'v.hasLocallyFiniteVariation hV).2.1.mono fun ω h => h.isRightContinuous
  have hsum : IsLocalMartingale 𝓕 P fun t ω ↦ I' t ω + finiteVariationIntegral V M' t ω :=
    IsLocalMartingale.add h𝓕 hI'l hFVl hI'c hFVc
  exact IsLocalMartingale.congr_indistinguishable h𝓕 hsum hYeq'.symm

end PredictableIntegralTarget

end Kallenberg.Internal.Semimartingales
