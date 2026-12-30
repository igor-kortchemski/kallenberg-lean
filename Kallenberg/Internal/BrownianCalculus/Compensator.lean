/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Compensator.NormInequality
public import Kallenberg.Internal.BrownianCalculus.Base

/-! # Local integrability of compensators -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The untop of a finite `WithTop` value is the value itself. -/
@[local simp] private lemma compensator_untopA_coe (x : ℝ≥0) : ((x : WithTop ℝ≥0)).untopA = x := by
  rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top)]
  rfl

omit [𝓕.IsRightContinuous] in
/-- Stopping an increasing process at an earlier stopping time increases its terminal value. -/
private lemma compensator_terminalValue_stoppedProcess_mono {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    {σ τ : Ω → WithTop ℝ≥0} (hστ : ∀ ω, σ ω ≤ τ ω) (ω : Ω) :
    terminalValue (stoppedProcess A σ) ω ≤ terminalValue (stoppedProcess A τ) ω := by
  unfold terminalValue
  refine iSup_le fun t => ?_
  have hmin : min (t : WithTop ℝ≥0) (σ ω) ≤ min (t : WithTop ℝ≥0) (τ ω) :=
    min_le_min_left _ (hστ ω)
  have hnt : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ := by
    exact ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (min_le_left _ _)
  have hle_untop : (min (t : WithTop ℝ≥0) (σ ω)).untopA ≤
      (min (t : WithTop ℝ≥0) (τ ω)).untopA :=
    WithTop.untopA_mono (x := min (t : WithTop ℝ≥0) (τ ω))
      (y := min (t : WithTop ℝ≥0) (σ ω)) hnt hmin
  have hle : stoppedProcess A σ t ω ≤ stoppedProcess A τ t ω := hA.mono ω hle_untop
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (le_iSup (fun t => ENNReal.ofReal (stoppedProcess A τ t ω)) t)

omit [𝓕.IsRightContinuous] in
/-- Stopping an increasing process at an earlier stopping time preserves integrability of its limit.
-/
private lemma compensator_hasIntegrableLimit_stoppedProcess_of_le {P : Measure Ω} {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) {σ τ : Ω → WithTop ℝ≥0} (hστ : ∀ ω, σ ω ≤ τ ω)
    (hint : HasIntegrableLimit P (stoppedProcess A τ)) :
    HasIntegrableLimit P (stoppedProcess A σ) := by
  unfold HasIntegrableLimit at hint ⊢
  exact lt_of_le_of_lt (lintegral_mono fun ω => compensator_terminalValue_stoppedProcess_mono hA hστ ω) hint

omit [𝓕.IsRightContinuous] in
/-- A stopped real process with right-continuous paths is measurable at each fixed time. -/
private lemma compensator_measurable_stoppedProcess_of_rightContinuous {X : ℝ≥0 → Ω → ℝ}
    (hXa : Adapted 𝓕 X) (hXrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) (t : ℝ≥0) :
    Measurable[𝓕 t] (stoppedProcess X ρ t) := by
  let τρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (ρ ω) (t : WithTop ℝ≥0)
  have hτρ : IsStoppingTime 𝓕 τρ := hρ.min_const t
  let τval : Ω → ℝ≥0 := fun ω ↦ (τρ ω).untopA
  have hτmeas : Measurable[𝓕 t] τval :=
    (hτρ.measurable_of_le (fun ω => min_le_right _ _)).untopA
  have hτval_le : ∀ ω, τval ω ≤ t := by
    intro ω
    change (τρ ω).untopA ≤ t
    exact (WithTop.untopA_le_iff (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t))
      (min_le_right _ _))).mpr (min_le_right _ _)
  let qv : ℕ → Ω → ℝ≥0 := fun n ω =>
    min t (((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)
  have hstep_meas (n : ℕ) : Measurable[𝓕 t] fun ω ↦ X (qv n ω) ω := by
    let T : Ω → ℕ := fun ω ↦ ⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1
    have hT : Measurable[𝓕 t] T :=
      (Nat.measurable_floor.comp (hτmeas.const_mul ((2 : ℝ≥0) ^ n))).add_const 1
    let q : ℕ → ℝ≥0 := fun m ↦ min t ((m : ℝ≥0) / (2 : ℝ≥0) ^ n)
    have hf (m : ℕ) : Measurable[𝓕 t] fun ω ↦ X (q m) ω := by
      have hqle : q m ≤ t := min_le_left _ _
      exact (hXa (q m)).mono (𝓕.mono hqle) le_rfl
    have hp (m : ℕ) : MeasurableSet[𝓕 t] {ω | T ω = m} :=
      hT (measurableSet_singleton m)
    let h_ex : ∀ ω, ∃ m : ℕ, T ω = m := fun ω => ⟨T ω, rfl⟩
    have hfind : Measurable[𝓕 t] fun ω ↦ X (q (Nat.find (h_ex ω))) ω :=
      Measurable.find (f := fun m ω ↦ X (q m) ω) hf hp h_ex
    have hfun_eq : (fun ω ↦ X (q (Nat.find (h_ex ω))) ω) = (fun ω ↦ X (qv n ω) ω) := by
      funext ω
      have hspec : T ω = Nat.find (h_ex ω) := Nat.find_spec (h_ex ω)
      have hqv_eq : qv n ω = q (Nat.find (h_ex ω)) := by
        simp only [q, qv, T]
        rw [← hspec]
      rw [hqv_eq]
    rw [hfun_eq] at hfind
    exact hfind
  have hconv (ω : Ω) : Tendsto (fun n => X (qv n ω) ω) atTop (𝓝 (X (τval ω) ω)) := by
    have hq_ge (n : ℕ) : τval ω ≤ qv n ω := by
      have hle_t : τval ω ≤ t := hτval_le ω
      have hfloor : (2 : ℝ≥0) ^ n * τval ω <
          ((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1 : ℕ) : ℝ≥0) := by
        exact_mod_cast Nat.lt_floor_add_one ((2 : ℝ≥0) ^ n * τval ω)
      have hdiv : τval ω < ((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ n := by
        rw [lt_div_iff₀ (by positivity)]
        simpa [mul_comm] using hfloor
      exact le_min hle_t (le_of_lt hdiv)
    have hq_le (n : ℕ) : qv n ω ≤ τval ω + (1 / 2 : ℝ≥0) ^ n := by
      have hfloor_le : (((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1 : ℕ) : ℝ≥0) /
          (2 : ℝ≥0) ^ n) ≤ τval ω + 1 / (2 : ℝ≥0) ^ n := by
        rw [div_le_iff₀ (by positivity)]
        have hlt : ((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * τval ω :=
          Nat.floor_le (by positivity)
        calc
          ((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1 : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * τval ω + 1 := by
            push_cast
            exact add_le_add hlt le_rfl
          _ = (τval ω + 1 / (2 : ℝ≥0) ^ n) * (2 : ℝ≥0) ^ n := by
            field_simp [show (2 : ℝ≥0) ^ n ≠ 0 by positivity]
      calc
        qv n ω ≤ ((⌊(2 : ℝ≥0) ^ n * τval ω⌋₊ + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := min_le_right _ _
        _ ≤ τval ω + 1 / (2 : ℝ≥0) ^ n := hfloor_le
        _ = τval ω + (1 / 2 : ℝ≥0) ^ n := by
          congr 1
          rw [one_div_pow]
    have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have hq_tend : Tendsto (fun n => qv n ω) atTop (𝓝 (τval ω)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hq_ge hq_le
      have hconst : Tendsto (fun _ : ℕ => τval ω) atTop (𝓝 (τval ω)) := tendsto_const_nhds
      simpa using hconst.add hpow
    have h5 : ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici (τval ω)) (τval ω) :=
      continuousWithinAt_Ioi_iff_Ici.1 (hXrc ω (τval ω))
    exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hq_tend, Filter.Eventually.of_forall hq_ge⟩)
  have hfun_eq : stoppedProcess X ρ t = fun ω => X (τval ω) ω := by
    funext ω
    simp only [stoppedProcess]
    have hmin : (min (t : WithTop ℝ≥0) (ρ ω)).untopA = τval ω := by
      simp only [τval, τρ, min_comm]
    rw [hmin]
  rw [hfun_eq]
  exact @measurable_of_tendsto_metrizable Ω ℝ (𝓕 t) _ _ _ _
    (fun n ω => X (qv n ω) ω) (fun ω => X (τval ω) ω)
    (fun n => hstep_meas n) (tendsto_pi_nhds.2 fun ω => hconv ω)

omit [𝓕.IsRightContinuous] in
/-- A right-continuous adapted real process stopped at a stopping time is strongly adapted. -/
private lemma compensator_stronglyAdapted_stoppedProcess_of_rightContinuous {X : ℝ≥0 → Ω → ℝ}
    (hXa : Adapted 𝓕 X) (hXrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    StronglyAdapted 𝓕 (stoppedProcess X ρ) := by
  intro t
  exact (compensator_measurable_stoppedProcess_of_rightContinuous hXa hXrc hρ t).stronglyMeasurable

/-- Stopping a right-continuous path at a random time preserves right-continuity. -/
private lemma compensator_isRightContinuous_stoppedProcess {x : ℝ≥0 → ℝ} (hx : IsRightContinuous x)
    (τ : WithTop ℝ≥0) :
    IsRightContinuous fun t : ℝ≥0 => x (min (t : WithTop ℝ≥0) τ).untopA := by
  intro a
  by_cases h : τ ≤ (a : WithTop ℝ≥0)
  · have hev : (fun t : ℝ≥0 => x (min (t : WithTop ℝ≥0) τ).untopA) =ᶠ[𝓝[>] a]
        fun _ => x τ.untopA := by
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi a)] with t ht
      have h1 : τ ≤ (t : WithTop ℝ≥0) := h.trans (WithTop.coe_le_coe.mpr ht.le)
      rw [min_eq_right h1]
    have ha : x (min (a : WithTop ℝ≥0) τ).untopA = x τ.untopA := by
      rw [min_eq_right h]
    exact (continuousWithinAt_const).congr_of_eventuallyEq hev ha
  · have ha : (a : WithTop ℝ≥0) < τ := lt_of_not_ge h
    have hev : (fun t : ℝ≥0 => x (min (t : WithTop ℝ≥0) τ).untopA) =ᶠ[𝓝[>] a]
        fun t : ℝ≥0 => x t := by
      have hopen : IsOpen {t : ℝ≥0 | (t : WithTop ℝ≥0) < τ} :=
        isOpen_Iio.preimage WithTop.continuous_coe
      have hmem : {t : ℝ≥0 | (t : WithTop ℝ≥0) < τ} ∈ 𝓝 a := hopen.mem_nhds ha
      filter_upwards [nhdsWithin_le_nhds hmem] with t ht
      rw [min_eq_left ht.le, compensator_untopA_coe]
    have haeq : x (min (a : WithTop ℝ≥0) τ).untopA = x a := by
      rw [min_eq_left ha.le, compensator_untopA_coe]
    exact (hx a).congr_of_eventuallyEq hev haeq

private lemma compensator_stoppedProcess_sub (X Y : ℝ≥0 → Ω → ℝ) (ρ : Ω → WithTop ℝ≥0) :
    stoppedProcess (fun t ω => X t ω - Y t ω) ρ =
      fun t ω => stoppedProcess X ρ t ω - stoppedProcess Y ρ t ω := by
  funext t ω
  simp [stoppedProcess]

omit [𝓕.IsRightContinuous] in
private lemma compensator_stoppedProcess_mono {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (ρ : Ω → WithTop ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    stoppedProcess A ρ s ω ≤ stoppedProcess A ρ t ω := by
  have hmin : min (s : WithTop ℝ≥0) (ρ ω) ≤ min (t : WithTop ℝ≥0) (ρ ω) :=
    min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl
  have hnt : min (t : WithTop ℝ≥0) (ρ ω) ≠ ⊤ := by
    exact ne_top_of_le_ne_top (WithTop.coe_ne_top (a := t)) (min_le_left _ _)
  have hle : (min (s : WithTop ℝ≥0) (ρ ω)).untopA ≤
      (min (t : WithTop ℝ≥0) (ρ ω)).untopA :=
    WithTop.untopA_mono hnt hmin
  exact hA.mono ω hle

omit [𝓕.IsRightContinuous] in
private lemma compensator_stoppedProcess_nonneg {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (ρ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    0 ≤ stoppedProcess A ρ t ω := by
  have h := hA.mono ω (by positivity : (0 : ℝ≥0) ≤ (min (t : WithTop ℝ≥0) (ρ ω)).untopA)
  simpa [hA.zero ω, stoppedProcess] using h

omit [IsProbabilityMeasure P] in

omit [𝓕.IsRightContinuous] in
private lemma compensator_integrable_stoppedProcess {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    (hint : HasIntegrableLimit P (stoppedProcess A ρ)) (t : ℝ≥0) :
    Integrable (stoppedProcess A ρ t) P := by
  have hmeasM : Measurable (stoppedProcess A ρ t) :=
    (compensator_measurable_stoppedProcess_of_rightContinuous hA.adapted hA.isRightContinuous hρ t).mono
      (𝓕.le t) le_rfl
  have hmeas : AEStronglyMeasurable (stoppedProcess A ρ t) P := hmeasM.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[P] stoppedProcess A ρ t :=
    Filter.Eventually.of_forall fun ω => compensator_stoppedProcess_nonneg hA ρ t ω
  have hle : ∫⁻ ω, ENNReal.ofReal (stoppedProcess A ρ t ω) ∂P ≤
      ∫⁻ ω, terminalValue (stoppedProcess A ρ) ω ∂P :=
    lintegral_mono fun ω =>
      le_iSup (fun t => ENNReal.ofReal (stoppedProcess A ρ t ω)) t
  have hne : ∫⁻ ω, ENNReal.ofReal (stoppedProcess A ρ t ω) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top hint.ne hle
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas hnn).mp hne

private lemma compensator_coe_untopA {x : WithTop ℝ≥0} (hx : x ≠ ⊤) :
    ((x.untopA : ℝ≥0) : WithTop ℝ≥0) = x := by
  cases x with
  | top => exact absurd rfl hx
  | coe r => exact congrArg (fun y : ℝ≥0 => (y : WithTop ℝ≥0)) (compensator_untopA_coe r)

private lemma compensator_stoppedProcess_stoppedProcess {M : ℝ≥0 → Ω → ℝ}
    {ρ υ : Ω → WithTop ℝ≥0} (hρυ : ∀ ω, ρ ω ≤ υ ω) :
    stoppedProcess (stoppedProcess M υ) ρ = stoppedProcess M ρ := by
  funext a ω
  simp only [stoppedProcess]
  have hmin_fin : min (a : WithTop ℝ≥0) (ρ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top (a := a)) (min_le_left _ _)
  rw [compensator_coe_untopA hmin_fin]
  have hle : min (a : WithTop ℝ≥0) (ρ ω) ≤ υ ω :=
    le_trans (min_le_right _ _) (hρυ ω)
  rw [min_eq_left hle]

/-- Stopping a martingale at a smaller stopping time yields a martingale, in continuous time under
right-continuity. -/
private lemma compensator_martingale_stoppedProcess_of_le {M : ℝ≥0 → Ω → ℝ}
    {υ ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) (hρυ : ∀ ω, ρ ω ≤ υ ω)
    (hSA : StronglyAdapted 𝓕 (stoppedProcess M ρ))
    (hM : Martingale (stoppedProcess M υ) 𝓕 P)
    (hMrc : ∀ ω, IsRightContinuous fun t => M t ω) :
    Martingale (stoppedProcess M ρ) 𝓕 P := by
  let N : ℝ≥0 → Ω → ℝ := stoppedProcess M υ
  have hN : Martingale N 𝓕 P := hM
  have hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => N t ω :=
    ae_of_all _ fun ω => compensator_isRightContinuous_stoppedProcess (hMrc ω) (υ ω)
  have hN_eq : stoppedProcess N ρ = stoppedProcess M ρ :=
    compensator_stoppedProcess_stoppedProcess hρυ
  refine ⟨hSA, fun s t hst => ?_⟩
  let τmin : Ω → WithTop ℝ≥0 := fun ω => min (t : WithTop ℝ≥0) (ρ ω)
  have hτmin : IsStoppingTime 𝓕 τmin :=
    (isStoppingTime_const 𝓕 t).min hρ
  have hbdd : IsAEBoundedTime P τmin := ⟨t, ae_of_all _ fun ω => min_le_left _ _⟩
  obtain ⟨hσ, hσamb⟩ := Kallenberg.ambientSpace_const 𝓕 s
  have hNst : ∀ ω, stoppedValue N τmin ω = stoppedProcess M ρ t ω := by
    intro ω
    have h1 : stoppedValue N τmin ω = stoppedProcess N ρ t ω := rfl
    rw [h1, hN_eq]
  have hNstL : ∀ ω,
      stoppedValue N (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) ω =
        stoppedProcess M ρ s ω := by
    intro ω
    have hmin : min (s : WithTop ℝ≥0) (τmin ω) = min (s : WithTop ℝ≥0) (ρ ω) := by
      simp only [τmin]
      rw [← min_assoc, min_eq_left (WithTop.coe_le_coe.mpr hst)]
    have h1 : stoppedValue N (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) ω =
        stoppedProcess N ρ s ω := by
      simp only [stoppedValue, stoppedProcess, hmin]
    rw [h1, hN_eq]
  have hle := (submartingale_stoppedValue_min_le_condExp hN.submartingale hNrc hσ hτmin hbdd).2
  have hle' : stoppedProcess M ρ s ≤ᵐ[P] P[stoppedProcess M ρ t | 𝓕 s] := by
    have hle'' : stoppedValue N (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) ≤ᵐ[P]
        P[stoppedValue N τmin | hσ.ambientSpace] := hle
    have hEqL : stoppedValue N (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) =ᵐ[P]
        stoppedProcess M ρ s := Filter.Eventually.of_forall hNstL
    have hEqR : stoppedValue N τmin =ᵐ[P] stoppedProcess M ρ t :=
      Filter.Eventually.of_forall hNst
    have hcond : P[stoppedValue N τmin | hσ.ambientSpace] =ᵐ[P]
        P[stoppedProcess M ρ t | 𝓕 s] := by
      rw [hσamb]
      exact condExp_congr_ae hEqR
    filter_upwards [hle'', hEqL, hcond] with ω h1 h2 h3
    rwa [h2, h3] at h1
  have hleNeg := (submartingale_stoppedValue_min_le_condExp
    hN.neg.submartingale (hNrc.mono fun ω hω => hω.neg) hσ hτmin hbdd).2
  have hleNeg' : P[stoppedProcess M ρ t | 𝓕 s] ≤ᵐ[P] stoppedProcess M ρ s := by
    have hleNeg'' : stoppedValue (-N) (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) ≤ᵐ[P]
        P[stoppedValue (-N) τmin | hσ.ambientSpace] := hleNeg
    have hNegL : stoppedValue (-N) (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) =
        - stoppedValue N (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) := by
      funext ω
      simp [stoppedValue]
    have hNegR : stoppedValue (-N) τmin = - stoppedValue N τmin := by
      funext ω
      simp [stoppedValue]
    have hcond : P[stoppedValue (-N) τmin | hσ.ambientSpace] =ᵐ[P]
        - P[stoppedProcess M ρ t | 𝓕 s] := by
      rw [hσamb]
      calc
        P[stoppedValue (-N) τmin | 𝓕 s] =ᵐ[P]
            P[-stoppedValue N τmin | 𝓕 s] := condExp_congr_ae
              (Filter.Eventually.of_forall fun ω => by simp [hNegR])
        _ =ᵐ[P] - P[stoppedValue N τmin | 𝓕 s] := condExp_neg _ _
        _ =ᵐ[P] - P[stoppedProcess M ρ t | 𝓕 s] :=
          (condExp_congr_ae (Filter.Eventually.of_forall hNst)).neg
    have hEqL : stoppedValue (-N) (fun ω => min (s : WithTop ℝ≥0) (τmin ω)) =ᵐ[P]
        - stoppedProcess M ρ s := by
      filter_upwards [Filter.Eventually.of_forall (fun ω => congrFun hNegL ω),
        Filter.Eventually.of_forall hNstL] with ω h1 h2
      rw [h1]
      simp only [Pi.neg_apply]
      exact congrArg Neg.neg h2
    filter_upwards [hleNeg'', hEqL, hcond] with ω h1 h2 h3
    rw [h2, h3] at h1
    simpa using h1
  exact (hle'.antisymm hleNeg').symm

/-- For a nondecreasing process, its terminal value is the supremum over the natural times. -/
private lemma compensator_terminalValue_eq_iSup_nat {A : ℝ≥0 → Ω → ℝ} (hmono : ∀ ω, Monotone fun t ↦ A t ω) :
    terminalValue A = fun ω => ⨆ n : ℕ, ENNReal.ofReal (A (n : ℝ≥0) ω) := by
  funext ω
  exact terminalValue_eq_iSup_nat_of_monotone hmono ω

/-- The increasing process underlying a compensator is locally integrable: intersect the localizing
sequences of `A` and of the local martingale `X - A`, and use that the stopped difference has mean
`0`. -/
theorem hasLocallyIntegrableLimit_of_isCompensator (_h𝓕 : 𝓕.IsCompleteFor P)
    {X A : ℝ≥0 → Ω → ℝ} (hX : IsIncreasingProcess 𝓕 X) (hA : IsCompensator 𝓕 P X A) :
    HasLocallyIntegrableLimit 𝓕 P X := by
  obtain ⟨τ', hτ'seq, hτ'Aint⟩ := hA.hasLocallyIntegrableLimit
  obtain ⟨τ, hτseq, hτmart⟩ := hA.isLocalMartingale.exists_localizing
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n => min (τ n) (τ' n)
  have hρseq : IsLocalizingSequence 𝓕 ρ P := hτseq.min hτ'seq
  refine ⟨ρ, hρseq, fun n => ?_⟩
  have hAρint : HasIntegrableLimit P (stoppedProcess A (ρ n)) :=
    compensator_hasIntegrableLimit_stoppedProcess_of_le hA.isIncreasingProcess (fun ω => min_le_right _ _)
      (hτ'Aint n)
  let M : ℝ≥0 → Ω → ℝ := fun t ω => X t ω - A t ω
  have hMrc : ∀ ω, IsRightContinuous fun t => M t ω :=
    fun ω => (hX.isRightContinuous ω).sub (hA.isIncreasingProcess.isRightContinuous ω)
  have hMAadapted : Adapted 𝓕 M := hX.adapted.sub hA.isIncreasingProcess.adapted
  have hMstop : StronglyAdapted 𝓕 (stoppedProcess M (ρ n)) :=
    compensator_stronglyAdapted_stoppedProcess_of_rightContinuous hMAadapted hMrc (hρseq.isStoppingTime n)
  have hM0 : (fun t ω => stoppedProcess M (τ n) t ω - M 0 ω) = stoppedProcess M (τ n) := by
    funext t ω
    simp [M, hX.zero ω, hA.isIncreasingProcess.zero ω]
  have hMmart : Martingale (stoppedProcess M (τ n)) 𝓕 P := by
    rw [← hM0]
    exact hτmart n
  have hMρ : Martingale (stoppedProcess M (ρ n)) 𝓕 P :=
    compensator_martingale_stoppedProcess_of_le (hρseq.isStoppingTime n) (fun ω => min_le_left _ _)
      hMstop hMmart hMrc
  have hsub_eq : stoppedProcess M (ρ n) =
      fun t ω => stoppedProcess X (ρ n) t ω - stoppedProcess A (ρ n) t ω :=
    compensator_stoppedProcess_sub X A (ρ n)
  have hint_eq (t : ℝ≥0) :
      ∫⁻ ω, ENNReal.ofReal (stoppedProcess X (ρ n) t ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (stoppedProcess A (ρ n) t ω) ∂P := by
    have hMint : Integrable (stoppedProcess M (ρ n) t) P := hMρ.integrable t
    have hAint_t : Integrable (stoppedProcess A (ρ n) t) P :=
      compensator_integrable_stoppedProcess hA.isIncreasingProcess (hρseq.isStoppingTime n) hAρint t
    have hsum_int : Integrable (fun ω => stoppedProcess M (ρ n) t ω + stoppedProcess A (ρ n) t ω) P :=
      hMint.add hAint_t
    have hXint_t : Integrable (stoppedProcess X (ρ n) t) P := by
      refine hsum_int.congr (Filter.Eventually.of_forall fun ω => ?_)
      have hpt := congrFun (congrFun hsub_eq t) ω
      change stoppedProcess M (ρ n) t ω + stoppedProcess A (ρ n) t ω =
        stoppedProcess X (ρ n) t ω
      rw [hpt]
      ring
    have hMmean : ∫ ω, stoppedProcess M (ρ n) t ω ∂P = 0 := by
      have hset := hMρ.setIntegral_eq (i := 0) (j := t) (zero_le : (0 : ℝ≥0) ≤ t) (s := Set.univ)
        MeasurableSet.univ
      simp only [setIntegral_univ] at hset
      rw [← hset]
      have h0 : stoppedProcess M (ρ n) 0 = fun _ => (0 : ℝ) := by
        funext ω
        simp [stoppedProcess, M, hX.zero ω, hA.isIncreasingProcess.zero ω]
      rw [h0]
      simp
    have hreal_eq : ∫ ω, stoppedProcess X (ρ n) t ω ∂P =
        ∫ ω, stoppedProcess A (ρ n) t ω ∂P := by
      have h1 : ∫ ω, stoppedProcess M (ρ n) t ω ∂P =
          ∫ ω, (stoppedProcess X (ρ n) t ω - stoppedProcess A (ρ n) t ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards with ω
        exact congrFun (congrFun hsub_eq t) ω
      rw [h1, integral_sub hXint_t hAint_t] at hMmean
      linarith
    have hXnn : 0 ≤ᵐ[P] stoppedProcess X (ρ n) t :=
      Filter.Eventually.of_forall fun ω => compensator_stoppedProcess_nonneg hX (ρ n) t ω
    have hAnn : 0 ≤ᵐ[P] stoppedProcess A (ρ n) t :=
      Filter.Eventually.of_forall fun ω =>
        compensator_stoppedProcess_nonneg hA.isIncreasingProcess (ρ n) t ω
    rw [← ofReal_integral_eq_lintegral_ofReal hXint_t hXnn,
      ← ofReal_integral_eq_lintegral_ofReal hAint_t hAnn, hreal_eq]
  have hXmeas (k : ℕ) : Measurable fun ω => ENNReal.ofReal (stoppedProcess X (ρ n) (k : ℝ≥0) ω) :=
    ENNReal.measurable_ofReal.comp
      ((compensator_measurable_stoppedProcess_of_rightContinuous hX.adapted hX.isRightContinuous
        (hρseq.isStoppingTime n) (k : ℝ≥0)).mono (𝓕.le (k : ℝ≥0)) le_rfl)
  have hmonoX : ∀ ω, Monotone fun t => stoppedProcess X (ρ n) t ω :=
    fun ω s t hst => compensator_stoppedProcess_mono hX (ρ n) hst ω
  have hmonoSeq : Monotone fun k : ℕ => fun ω =>
      ENNReal.ofReal (stoppedProcess X (ρ n) (k : ℝ≥0) ω) := by
    intro k m hkm ω
    apply ENNReal.ofReal_le_ofReal
    exact hmonoX ω (by exact_mod_cast hkm)
  unfold HasIntegrableLimit
  calc
    ∫⁻ ω, terminalValue (stoppedProcess X (ρ n)) ω ∂P
        = ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (stoppedProcess X (ρ n) (k : ℝ≥0) ω) ∂P := by
            rw [compensator_terminalValue_eq_iSup_nat hmonoX]
    _ = ⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal (stoppedProcess X (ρ n) (k : ℝ≥0) ω) ∂P :=
            lintegral_iSup hXmeas hmonoSeq
    _ = ⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal (stoppedProcess A (ρ n) (k : ℝ≥0) ω) ∂P := by
            congr 1
            funext k
            exact hint_eq (k : ℝ≥0)
    _ ≤ ∫⁻ ω, terminalValue (stoppedProcess A (ρ n)) ω ∂P := by
            refine iSup_le fun k => ?_
            exact lintegral_mono fun ω =>
              le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (stoppedProcess A (ρ n) t ω)) (k : ℝ≥0)
    _ < ∞ := hAρint

end Kallenberg.Internal.BrownianCalculus
