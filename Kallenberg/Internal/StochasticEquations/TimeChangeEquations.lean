/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
public import Kallenberg.Martingale.Definitions
public import Kallenberg.Internal.StochasticEquations.SolutionPathSpace
public import Kallenberg.Internal.StochasticEquations.SolutionTimeChange
public import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness

/-! # Scaling by a random change of time

Used for the statements of `Kallenberg.StochasticEquations.CoefficientTransformations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.StochasticEquations

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

attribute [local instance] pseudoMetrizableSpace_matrix secondCountableTopology_matrix
attribute [local simp] timeChangeClock_coe

variable {d : ℕ}

private lemma measurable_secondOrderOperator_state {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hf : ContDiff ℝ 2 f)
    (x : C(ℝ≥0, Fin d → ℝ)) :
    Measurable fun u : ℝ≥0 ↦ secondOrderOperator (a (x u)) (b (x u)) f (x u) := by
  have hax : Measurable fun u : ℝ≥0 ↦ a (x u) := ha.comp x.continuous.measurable
  have hbx : Measurable fun u : ℝ≥0 ↦ b (x u) := hb.comp x.continuous.measurable
  have hx : Continuous fun u : ℝ≥0 ↦ x u := x.continuous
  unfold secondOrderOperator
  refine Measurable.add ?_ ?_
  · refine measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    have hentry : Measurable fun u : ℝ≥0 ↦ a (x u) i j :=
      (Continuous.matrix_elem continuous_id i j).measurable.comp hax
    have hd2 : Measurable fun u : ℝ≥0 ↦ partialDeriv i (partialDeriv j f) (x u) :=
      (continuous_partialDeriv_two hf i j).measurable.comp hx.measurable
    exact hentry.mul hd2
  · refine Finset.measurable_sum _ fun i _ ↦ ?_
    have hentry : Measurable fun u : ℝ≥0 ↦ b (x u) i :=
      (continuous_apply i).measurable.comp hbx
    have hd1 : Measurable fun u : ℝ≥0 ↦ partialDeriv i f (x u) :=
      (contDiff_partialDeriv_one hf i).continuous.measurable.comp hx.measurable
    exact hentry.mul hd1

private lemma secondOrderOperator_smul_left (a : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (r : ℝ) :
    secondOrderOperator (r • a) (r • b) f x = r * secondOrderOperator a b f x := by
  rw [secondOrderOperator, secondOrderOperator]
  simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ i : Fin d, ∑ j : Fin d, (r * a i j) * partialDeriv i (partialDeriv j f) x) =
      r * ∑ i : Fin d, ∑ j : Fin d, a i j * partialDeriv i (partialDeriv j f) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : (∑ i : Fin d, (r * b i) * partialDeriv i f x) =
      r * ∑ i : Fin d, b i * partialDeriv i f x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1, h2]
  ring

private lemma coefficientClock_scaled {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {c : (Fin d → ℝ) → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) :
    coefficientClock (stateFunctional fun z ↦ c z ^ 2 • a z)
        (stateFunctional fun z ↦ c z ^ 2 • b z) t (timeChangePath c x) =
      coefficientClock (stateFunctional a) (stateFunctional b)
        (timeChangeInverse c x t) x := by
  have hax : Measurable fun r : ℝ≥0 ↦ a (x r) := ha.comp x.continuous.measurable
  have hbx : Measurable fun r : ℝ≥0 ↦ b (x r) := hb.comp x.continuous.measurable
  have hg : Measurable fun r : ℝ≥0 ↦
      (∑ i : Fin d, ∑ j : Fin d, ‖a (x r) i j‖ₑ + ∑ i : Fin d, ‖b (x r) i‖ₑ) := by
    refine Measurable.add ?_ ?_
    · refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
      exact measurable_enorm.comp
        ((Continuous.matrix_elem continuous_id i j).measurable.comp hax)
    · refine Finset.measurable_sum _ fun i _ ↦ ?_
      exact measurable_enorm.comp ((continuous_apply i).measurable.comp hbx)
  have hclock_eq : (fun s : ℝ≥0 ↦
      (∑ i : Fin d, ∑ j : Fin d,
          ‖(stateFunctional (fun z ↦ c z ^ 2 • a z) s (timeChangePath c x)) i j‖ₑ +
        ∑ i : Fin d, ‖(stateFunctional (fun z ↦ c z ^ 2 • b z) s (timeChangePath c x)) i‖ₑ)) =
      fun s ↦ (∑ i : Fin d, ∑ j : Fin d,
          ‖a (x (timeChangeInverse c x s)) i j‖ₑ + ∑ i : Fin d,
            ‖b (x (timeChangeInverse c x s)) i‖ₑ) *
        ENNReal.ofReal ((c (x (timeChangeInverse c x s))) ^ 2) := by
    funext s
    simp only [stateFunctional]
    rw [timeChangePath_apply hc_meas hε hc x s]
    simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ r : ℝ, ‖(c (x (timeChangeInverse c x s)) ^ 2) * r‖ₑ =
        ENNReal.ofReal (c (x (timeChangeInverse c x s)) ^ 2) * ‖r‖ₑ := by
      intro r
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_mul,
        abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hterm]
    simp_rw [← Finset.mul_sum]
    rw [← mul_add, mul_comm]
  have hc0 : coefficientClock (stateFunctional fun z ↦ c z ^ 2 • a z)
      (stateFunctional fun z ↦ c z ^ 2 • b z) t (timeChangePath c x) =
      ∫⁻ s in Set.Ioc 0 t, (∑ i : Fin d, ∑ j : Fin d,
          ‖(stateFunctional (fun z ↦ c z ^ 2 • a z) s (timeChangePath c x)) i j‖ₑ +
        ∑ i : Fin d, ‖(stateFunctional (fun z ↦ c z ^ 2 • b z) s (timeChangePath c x)) i‖ₑ)
        ∂lebesgueNNReal := rfl
  rw [hc0]
  simp_rw [hclock_eq]
  have hres := lintegral_timeChangePath_comp hc_meas hε hc x hg t
  calc (∫⁻ s in Set.Ioc 0 t, (∑ i : Fin d, ∑ j : Fin d,
          ‖a (x (timeChangeInverse c x s)) i j‖ₑ +
        ∑ i : Fin d, ‖b (x (timeChangeInverse c x s)) i‖ₑ) *
          ENNReal.ofReal ((c (x (timeChangeInverse c x s))) ^ 2) ∂lebesgueNNReal)
      = ∫⁻ r in Set.Ioc 0 (timeChangeInverse c x t),
          (∑ i : Fin d, ∑ j : Fin d, ‖a (x r) i j‖ₑ + ∑ i : Fin d, ‖b (x r) i‖ₑ)
            ∂lebesgueNNReal := hres
    _ = coefficientClock (stateFunctional a) (stateFunctional b)
          (timeChangeInverse c x t) x := rfl

private lemma martingaleProblemProcess_scaled {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {c : (Fin d → ℝ) → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : C(ℝ≥0, Fin d → ℝ)) (s : ℝ≥0) :
    martingaleProblemProcess (stateFunctional fun z ↦ c z ^ 2 • a z)
        (stateFunctional fun z ↦ c z ^ 2 • b z) f s (timeChangePath c x) =
      martingaleProblemProcess (stateFunctional a) (stateFunctional b) f
        (timeChangeInverse c x s) x := by
  unfold martingaleProblemProcess
  rw [timeChangePath_apply hc_meas hε hc x s, timeChangePath_zero hc_meas hε hc x]
  have hfun : (fun r : ℝ≥0 ↦ secondOrderOperator
        (stateFunctional (fun z ↦ c z ^ 2 • a z) r (timeChangePath c x))
        (stateFunctional (fun z ↦ c z ^ 2 • b z) r (timeChangePath c x)) f
          ((timeChangePath c x) r)) =
      fun r : ℝ≥0 ↦ secondOrderOperator (stateFunctional a (timeChangeInverse c x r) x)
          (stateFunctional b (timeChangeInverse c x r) x) f (x (timeChangeInverse c x r)) *
            (c (x (timeChangeInverse c x r))) ^ 2 := by
    funext r
    simp only [stateFunctional]
    rw [timeChangePath_apply hc_meas hε hc x r]
    rw [secondOrderOperator_smul_left (a (x (timeChangeInverse c x r)))
      (b (x (timeChangeInverse c x r))) f (x (timeChangeInverse c x r))
      ((c (x (timeChangeInverse c x r))) ^ 2)]
    ring
  rw [hfun]
  simp only [stateFunctional]
  have hint := integral_timeChangePath_comp hc_meas hε hc x
    (measurable_secondOrderOperator_state ha hb hf x) s
  rw [hint]

/-- Extension of the clock `V` to `WithTop ℝ≥0`, with `V_∞ = ∞`. -/
noncomputable def timeChangeClockTop (c : (Fin d → ℝ) → ℝ) (x : C(ℝ≥0, Fin d → ℝ)) :
    WithTop ℝ≥0 → WithTop ℝ≥0 :=
  WithTop.recTopCoe ⊤ (fun u ↦ (timeChangeClock c x u : WithTop ℝ≥0))

@[local simp] private lemma timeChangeClockTop_coe (c : (Fin d → ℝ) → ℝ) (x : C(ℝ≥0, Fin d → ℝ))
    (u : ℝ≥0) : timeChangeClockTop c x (u : WithTop ℝ≥0) = (timeChangeClock c x u : WithTop ℝ≥0) := rfl

@[local simp] private lemma timeChangeClockTop_top (c : (Fin d → ℝ) → ℝ) (x : C(ℝ≥0, Fin d → ℝ)) :
    timeChangeClockTop c x ⊤ = ⊤ := rfl

private lemma timeChangeClockTop_le_iff {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) (v : WithTop ℝ≥0) (t : ℝ≥0) :
    v ≤ (timeChangeInverse c x t : WithTop ℝ≥0) ↔ timeChangeClockTop c x v ≤ (t : WithTop ℝ≥0) := by
  cases v with
  | top =>
    rw [timeChangeClockTop_top]
    have h1 := WithTop.not_top_le_coe (timeChangeInverse c x t)
    have h2 := WithTop.not_top_le_coe t
    exact iff_of_false h1 h2
  | coe u =>
    rw [timeChangeClockTop_coe, WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact le_timeChangeInverse_iff hc_meas hε hc x t u

private lemma regularClock_scaled {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {c : (Fin d → ℝ) → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    {x : C(ℝ≥0, Fin d → ℝ)}
    (hx : ∀ t, coefficientClock (stateFunctional a) (stateFunctional b) t x < ∞)
    (t : ℝ≥0) :
    regularClock (stateFunctional fun z ↦ c z ^ 2 • a z)
        (stateFunctional fun z ↦ c z ^ 2 • b z) t (timeChangePath c x) =
      regularClock (stateFunctional a) (stateFunctional b)
        (timeChangeInverse c x t) x := by
  have hfinAc : coefficientClock (stateFunctional fun z ↦ c z ^ 2 • a z)
      (stateFunctional fun z ↦ c z ^ 2 • b z) t (timeChangePath c x) < ∞ := by
    rw [coefficientClock_scaled ha hb hc_meas hε hc x t]
    exact hx _
  have hfinA : coefficientClock (stateFunctional a) (stateFunctional b)
      (timeChangeInverse c x t) x < ∞ := hx _
  rw [regularClock_eq_of_lt_top hfinAc, regularClock_eq_of_lt_top hfinA]
  exact coefficientClock_scaled ha hb hc_meas hε hc x t

private lemma eq_of_forall_le_coe_iff {a b : WithTop ℝ≥0}
    (h : ∀ t : ℝ≥0, a ≤ (t : WithTop ℝ≥0) ↔ b ≤ (t : WithTop ℝ≥0)) : a = b := by
  refine le_antisymm ?_ ?_
  · cases b with
    | top => exact le_top
    | coe u => exact (h u).mpr le_rfl
  · cases a with
    | top => exact le_top
    | coe u => exact (h u).mp le_rfl

private lemma clockTime_scaled {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {c : (Fin d → ℝ) → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    {x : C(ℝ≥0, Fin d → ℝ)}
    (hx : ∀ t, coefficientClock (stateFunctional a) (stateFunctional b) t x < ∞)
    (n : ℕ) :
    clockTime (stateFunctional fun z ↦ c z ^ 2 • a z)
        (stateFunctional fun z ↦ c z ^ 2 • b z) n (timeChangePath c x) =
      timeChangeClockTop c x (clockTime (stateFunctional a) (stateFunctional b) n x) := by
  refine eq_of_forall_le_coe_iff fun t ↦ ?_
  rw [clockTime_le_iff,
    ← timeChangeClockTop_le_iff hc_meas hε hc x
      (clockTime (stateFunctional a) (stateFunctional b) n x) t,
    clockTime_le_iff, regularClock_scaled ha hb hc_meas hε hc hx t]

private lemma isStoppingTime_timeChangeInverse {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K) (t : ℝ≥0) :
    IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont
      (fun x : C(ℝ≥0, Fin d → ℝ) ↦ (timeChangeInverse c x t : WithTop ℝ≥0)) := by
  intro u
  have hset : {x : C(ℝ≥0, Fin d → ℝ) | (timeChangeInverse c x t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} =
      {x | timeChangeInverse c x t ≤ u} := by
    ext x
    exact WithTop.coe_le_coe
  rw [hset]
  have hmeas : MeasurableSet[(evalFiltration (Fin d → ℝ)) u]
      {x : C(ℝ≥0, Fin d → ℝ) | timeChangeInverse c x t ≤ u} := by
    have hset2 : {x : C(ℝ≥0, Fin d → ℝ) | timeChangeInverse c x t ≤ u} =
        {x | t ≤ timeChangeClock c x u} := by
      ext x
      exact timeChangeInverse_le_iff hc_meas hε hc x t u
    rw [hset2]
    exact measurableSet_le measurable_const (measurable_timeChangeClock_evalFiltration hc_meas u)
  exact (Filtration.le_rightCont (evalFiltration (Fin d → ℝ)) u) _ hmeas

/-- The filtration `𝓗_t = 𝓖_{τ_t}` of the time change, where `𝓖` is the right-continuous filtration
of the evaluations. -/
private noncomputable def timeChangeFiltration {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c) {ε K : ℝ} (hε : 0 < ε)
    (hc : ∀ z, ε ≤ c z ∧ c z ≤ K) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, Fin d → ℝ)) :=
  (evalFiltration (Fin d → ℝ)).rightCont.timeChange
    (fun t x ↦ (timeChangeInverse c x t : WithTop ℝ≥0))
    (fun t ↦ isStoppingTime_timeChangeInverse hc_meas hε hc t)
    (fun x ↦ fun _t _s hts ↦ WithTop.coe_le_coe.mpr (timeChangeInverse_mono hc_meas hε hc x hts))

private lemma measurable_stoppedValue_ambientSpace {Ω β : Type*} [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → β}
    (hprog : IsStronglyProgressive 𝓕 X) {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) :
    Measurable[hρ.ambientSpace] (stoppedValue X ρ) := by
  have hmeas : Measurable[hρ.measurableSpace] (stoppedValue X ρ) :=
    measurable_stoppedValue hprog hρ
  have hle : hρ.measurableSpace ≤ hρ.ambientSpace := by
    rw [Kallenberg.measurableSpace_eq_ambientSpace_inf]
    exact inf_le_left
  exact hmeas.mono hle le_rfl

private lemma adapted_timeChangePath {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K) :
    Adapted (timeChangeFiltration hc_meas hε hc)
      (fun t x ↦ timeChangePath c x t) := by
  intro t
  have hprog := isStronglyProgressive_eval_rightCont (E := Fin d → ℝ)
  have hstop := isStoppingTime_timeChangeInverse hc_meas hε hc t
  have hmeas := measurable_stoppedValue_ambientSpace hprog hstop
  have hfun : (fun x : C(ℝ≥0, Fin d → ℝ) ↦ timeChangePath c x t) =
      stoppedValue (fun (s : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) ↦ x s)
        (fun x : C(ℝ≥0, Fin d → ℝ) ↦ (timeChangeInverse c x t : WithTop ℝ≥0)) := by
    funext x
    rw [timeChangePath_apply hc_meas hε hc x t]
    simp only [stoppedValue]
    rfl
  change Measurable[timeChangeFiltration hc_meas hε hc t]
    fun x : C(ℝ≥0, Fin d → ℝ) ↦ timeChangePath c x t
  rw [hfun]
  exact hmeas

private lemma measurable_timeChangePath_evalFiltration {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K) (t : ℝ≥0) :
    Measurable[timeChangeFiltration hc_meas hε hc t, evalFiltration (Fin d → ℝ) t] (timeChangePath c) := by
  rw [measurable_iff_comap_le]
  change (⨆ s ≤ t, MeasurableSpace.comap (fun x : C(ℝ≥0, Fin d → ℝ) ↦ x s) inferInstance).comap
      (timeChangePath c) ≤ timeChangeFiltration hc_meas hε hc t
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun s hs ↦ ?_
  rw [← measurable_iff_comap_le]
  have hprog := isStronglyProgressive_eval_rightCont (E := Fin d → ℝ)
  have hstop_s := isStoppingTime_timeChangeInverse hc_meas hε hc s
  have hstop_t := isStoppingTime_timeChangeInverse hc_meas hε hc t
  have hmeas_s : Measurable[(hstop_s).ambientSpace]
      (stoppedValue (fun (u : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) ↦ x u)
        (fun x ↦ (timeChangeInverse c x s : WithTop ℝ≥0))) :=
    measurable_stoppedValue_ambientSpace hprog hstop_s
  have hmono : (hstop_s).ambientSpace ≤ (hstop_t).ambientSpace :=
    Kallenberg.Internal.Martingale.ambientSpace_mono hstop_s hstop_t
      (fun x ↦ WithTop.coe_le_coe.mpr (timeChangeInverse_mono hc_meas hε hc x hs))
  have hfun : ((fun x : C(ℝ≥0, Fin d → ℝ) ↦ x s) ∘ timeChangePath c) =
      stoppedValue (fun (u : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) ↦ x u)
        (fun x ↦ (timeChangeInverse c x s : WithTop ℝ≥0)) := by
    funext x
    rw [Function.comp_apply, timeChangePath_apply hc_meas hε hc x s]
    simp only [stoppedValue]
    rfl
  rw [hfun]
  exact hmeas_s.mono hmono le_rfl

private lemma stoppedProcess_scaled_eq {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {c : (Fin d → ℝ) → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {x : C(ℝ≥0, Fin d → ℝ)}
    (hx : ∀ t, coefficientClock (stateFunctional a) (stateFunctional b) t x < ∞)
    (n : ℕ) (t : ℝ≥0) :
    stoppedProcess (martingaleProblemProcess (stateFunctional fun z ↦ c z ^ 2 • a z)
        (stateFunctional fun z ↦ c z ^ 2 • b z) f)
        (clockTime (stateFunctional fun z ↦ c z ^ 2 • a z)
          (stateFunctional fun z ↦ c z ^ 2 • b z) n) t (timeChangePath c x) =
      stoppedValue (stoppedProcess (martingaleProblemProcess (stateFunctional a) (stateFunctional b) f)
        (clockTime (stateFunctional a) (stateFunctional b) n))
        (fun x ↦ (timeChangeInverse c x t : WithTop ℝ≥0)) x := by
  have hT : clockTime (stateFunctional fun z ↦ c z ^ 2 • a z)
        (stateFunctional fun z ↦ c z ^ 2 • b z) n (timeChangePath c x) =
      timeChangeClockTop c x (clockTime (stateFunctional a) (stateFunctional b) n x) :=
    clockTime_scaled ha hb hc_meas hε hc hx n
  simp only [stoppedProcess, stoppedValue, Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal]
  rw [hT]
  cases hu : clockTime (stateFunctional a) (stateFunctional b) n x with
  | top =>
    have hminT : min (t : WithTop ℝ≥0) (timeChangeClockTop c x ⊤) = (t : WithTop ℝ≥0) := by
      rw [timeChangeClockTop_top, min_top_right]
    have hminR : min ((timeChangeInverse c x t : ℝ≥0) : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0) =
        ((timeChangeInverse c x t : ℝ≥0) : WithTop ℝ≥0) := min_top_right _
    rw [hminT, hminR]
    simp only [Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal]
    exact martingaleProblemProcess_scaled ha hb hc_meas hε hc hf x t
  | coe v =>
    rw [timeChangeClockTop_coe]
    let w : ℝ≥0 := min t (timeChangeClock c x v)
    have hminT : min (t : WithTop ℝ≥0) (timeChangeClock c x v : WithTop ℝ≥0) = (w : WithTop ℝ≥0) := by
      rw [← WithTop.coe_min]
    have hminR : min ((timeChangeInverse c x t : ℝ≥0) : WithTop ℝ≥0) ((v : ℝ≥0) : WithTop ℝ≥0) =
        ((min (timeChangeInverse c x t) v : ℝ≥0) : WithTop ℝ≥0) := (WithTop.coe_min _ _).symm
    rw [hminT, hminR]
    simp only [Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal]
    rw [martingaleProblemProcess_scaled ha hb hc_meas hε hc hf x w]
    have hτw : timeChangeInverse c x w = min (timeChangeInverse c x t) v := by
      rcases le_total t (timeChangeClock c x v) with hle | hle
      · have hw : w = t := min_eq_left hle
        rw [hw]
        have hτle : timeChangeInverse c x t ≤ v := by
          rw [← timeChangeInverse_timeChangeClock hc_meas hε hc x v]
          exact timeChangeInverse_mono hc_meas hε hc x hle
        exact (min_eq_left hτle).symm
      · have hw : w = timeChangeClock c x v := min_eq_right hle
        rw [hw, timeChangeInverse_timeChangeClock hc_meas hε hc x v]
        have hvle : v ≤ timeChangeInverse c x t := by
          rw [← timeChangeInverse_timeChangeClock hc_meas hε hc x v]
          exact timeChangeInverse_mono hc_meas hε hc x hle
        exact (min_eq_right hvle).symm
    rw [hτw]

private lemma martingale_stoppedValue_timeChange {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {c : (Fin d → ℝ) → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (Q : Measure C(ℝ≥0, Fin d → ℝ)) [IsProbabilityMeasure Q]
    (hclock : ∀ᵐ x ∂Q, ∀ t, coefficientClock (stateFunctional a) (stateFunctional b) t x < ∞)
    {f : C₀(Fin d → ℝ, ℝ)} (hf : f ∈ smoothCompactSupport (Fin d → ℝ))
    (n : ℕ)
    (hNmart : Martingale (stoppedProcess (martingaleProblemProcess (stateFunctional a) (stateFunctional b) f)
      (clockTime (stateFunctional a) (stateFunctional b) n)) (evalFiltration (Fin d → ℝ)) Q) :
    Martingale (fun t x ↦ stoppedValue
      (stoppedProcess (martingaleProblemProcess (stateFunctional a) (stateFunctional b) f)
        (clockTime (stateFunctional a) (stateFunctional b) n))
      (fun x ↦ (timeChangeInverse c x t : WithTop ℝ≥0)) x)
      (timeChangeFiltration hc_meas hε hc) Q := by
  let 𝓖 := evalFiltration (Fin d → ℝ)
  let 𝓗 := timeChangeFiltration hc_meas hε hc
  let A := stateFunctional a
  let B := stateFunctional b
  let M := martingaleProblemProcess A B f
  let N := stoppedProcess M (clockTime A B n)
  let τ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0 :=
    fun t x ↦ (timeChangeInverse c x t : WithTop ℝ≥0)
  let X : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ := fun t x ↦ stoppedValue N (τ t) x
  have ha_prog : IsProgressiveFunctional A := isProgressiveFunctional_stateFunctional ha.stronglyMeasurable
  have hb_prog : IsProgressiveFunctional B := isProgressiveFunctional_stateFunctional hb.stronglyMeasurable
  have hf2 : ContDiff ℝ 2 (f : (Fin d → ℝ) → ℝ) := contDiff_two_of_mem_smoothCompactSupport hf
  have hMprog : IsStronglyProgressive 𝓖 M :=
    isStronglyProgressive_martingaleProblemProcess ha_prog hb_prog hf2
  have hNprogG : IsStronglyProgressive 𝓖 N :=
    hMprog.stoppedProcess (isStoppingTime_clockTime ha_prog hb_prog n)
  have hNprog : IsStronglyProgressive 𝓖.rightCont N :=
    isStronglyProgressive_mono_filtration (Filtration.le_rightCont 𝓖) hNprogG
  have hτ_stop : ∀ t, IsStoppingTime 𝓖.rightCont (τ t) :=
    fun t ↦ isStoppingTime_timeChangeInverse hc_meas hε hc t
  have hStrong : StronglyAdapted 𝓗 X := by
    intro t
    have hmeas := measurable_stoppedValue_ambientSpace hNprog (hτ_stop t)
    exact hmeas.stronglyMeasurable
  obtain ⟨K0, hK0⟩ := exists_abs_stoppedProcess_clockTime_le hf2 hf.2 A B
  have hN_bdd : ∀ᵐ x ∂Q, ∀ t, |N t x| ≤ K0 * (n + 1) := by
    filter_upwards [hclock] with x hx t
    exact hK0 n x hx t
  have hX_bdd : ∀ᵐ x ∂Q, ∀ t, |X t x| ≤ K0 * (n + 1) := by
    filter_upwards [hN_bdd] with x hx t
    exact hx ((τ t x).untopA)
  have hN_cont : ∀ᵐ x ∂Q, Continuous fun t ↦ N t x := by
    filter_upwards [hclock] with x hx
    exact Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess
      (continuous_martingaleProblemProcess ha_prog hb_prog hf2 hf.2 hx) (clockTime A B n)
  refine ⟨hStrong, fun s t hst ↦ ?_⟩
  have hInt_t : Integrable (X t) Q := by
    have hsm : StronglyMeasurable (X t) := (hStrong t).mono (𝓗.le t)
    refine Integrable.of_bound hsm.aestronglyMeasurable (K0 * (n + 1)) ?_
    filter_upwards [hX_bdd] with x hx
    rw [Real.norm_eq_abs]
    exact hx t
  have hInt_s : Integrable (X s) Q := by
    have hsm : StronglyMeasurable (X s) := (hStrong s).mono (𝓗.le s)
    refine Integrable.of_bound hsm.aestronglyMeasurable (K0 * (n + 1)) ?_
    filter_upwards [hX_bdd] with x hx
    rw [Real.norm_eq_abs]
    exact hx s
  have hτ_le : ∀ᵐ x ∂Q, τ s x ≤ τ t x :=
    Eventually.of_forall fun x ↦ WithTop.coe_le_coe.mpr (timeChangeInverse_mono hc_meas hε hc x hst)
  have hfin_all : ∀ᵐ x ∂Q, ∀ C : Set C(ℝ≥0, Fin d → ℝ), x ∈ C → τ t x < ⊤ :=
    Eventually.of_forall fun x _ _ ↦ WithTop.coe_lt_top _
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓗.le s) hInt_t
    (fun C _ _ ↦ hInt_s.integrableOn) (fun C hC _ ↦ ?_) (hStrong s).aestronglyMeasurable).symm
  have hC' : MeasurableSet[(hτ_stop s).ambientSpace] C := hC
  have hfinC : ∀ᵐ x ∂Q, x ∈ C → τ t x < ⊤ := hfin_all.mono fun x hx ↦ hx C
  have hint := setIntegral_stoppedValue_eq hNmart hN_bdd hN_cont (hτ_stop s) (hτ_stop t) hτ_le hC' hfinC
  exact hint.symm

/-- Step for [kallenberg2021], Proposition 32.13, probabilistic part: if `Q` solves the local
martingale problem for `(a, b)` and `c` is measurable with values in a compact subset of `(0, ∞)`,
then the image of `Q` under the time-change map `Θ_c` solves the problem for `(c² a, c² b)`, and
preserves the initial law. -/
theorem isLocalMartingaleProblemLaw_map_timeChange {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {c : (Fin d → ℝ) → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc_meas : Measurable c)
    (hrange : ∃ ε K : ℝ, 0 < ε ∧ ∀ z, ε ≤ c z ∧ c z ≤ K)
    {Q : Measure C(ℝ≥0, Fin d → ℝ)}
    (hQ : IsLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b) Q) :
    IsLocalMartingaleProblemLaw (stateFunctional fun z ↦ c z ^ 2 • a z)
        (stateFunctional fun z ↦ c z ^ 2 • b z) (Q.map (timeChangePath c)) ∧
      (Q.map (timeChangePath c)).map (fun x ↦ x 0) = Q.map (fun x ↦ x 0) := by
  obtain ⟨ε, K, hε, hc⟩ := hrange
  have ha_scaled : Measurable fun z : Fin d → ℝ ↦ c z ^ 2 • a z := (hc_meas.pow_const 2).smul ha
  have hb_scaled : Measurable fun z : Fin d → ℝ ↦ c z ^ 2 • b z := (hc_meas.pow_const 2).smul hb
  have ha_prog : IsProgressiveFunctional (stateFunctional a) :=
    isProgressiveFunctional_stateFunctional ha.stronglyMeasurable
  have hb_prog : IsProgressiveFunctional (stateFunctional b) :=
    isProgressiveFunctional_stateFunctional hb.stronglyMeasurable
  have ha_prog_scaled : IsProgressiveFunctional (stateFunctional fun z ↦ c z ^ 2 • a z) :=
    isProgressiveFunctional_stateFunctional ha_scaled.stronglyMeasurable
  have hb_prog_scaled : IsProgressiveFunctional (stateFunctional fun z ↦ c z ^ 2 • b z) :=
    isProgressiveFunctional_stateFunctional hb_scaled.stronglyMeasurable
  have hQprob : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hclock : ∀ᵐ x ∂Q, ∀ t, coefficientClock (stateFunctional a) (stateFunctional b) t x < ∞ := by
    simpa [coefficientClock, stateFunctional] using hQ.isLocalMartingaleProblemSolution.lintegral_lt_top
  have hfin : ∀ n : ℕ, ∀ᵐ x ∂Q, coefficientClock
      (stateFunctional fun z ↦ c z ^ 2 • a z)
      (stateFunctional fun z ↦ c z ^ 2 • b z) n (timeChangePath c x) < ∞ := by
    intro n
    filter_upwards [hclock] with x hx
    rw [coefficientClock_scaled ha hb hc_meas hε hc x n]
    exact hx _
  have hM : ∀ f ∈ smoothCompactSupport (Fin d → ℝ), ∀ n : ℕ,
      Martingale (fun t x ↦ stoppedProcess
        (martingaleProblemProcess (stateFunctional fun z ↦ c z ^ 2 • a z)
          (stateFunctional fun z ↦ c z ^ 2 • b z) f)
        (clockTime (stateFunctional fun z ↦ c z ^ 2 • a z)
          (stateFunctional fun z ↦ c z ^ 2 • b z) n) t (timeChangePath c x))
        (timeChangeFiltration hc_meas hε hc) Q := by
    intro f hf n
    let A := stateFunctional a
    let B := stateFunctional b
    let Ac := stateFunctional fun z ↦ c z ^ 2 • a z
    let Bc := stateFunctional fun z ↦ c z ^ 2 • b z
    let 𝓖 := evalFiltration (Fin d → ℝ)
    let 𝓗 := timeChangeFiltration hc_meas hε hc
    have hf2 : ContDiff ℝ 2 (f : (Fin d → ℝ) → ℝ) := contDiff_two_of_mem_smoothCompactSupport hf
    have hNmart : Martingale (stoppedProcess (martingaleProblemProcess A B f) (clockTime A B n)) 𝓖 Q :=
      ((isLocalMartingaleProblemLaw_iff_forall_martingale ha_prog hb_prog).1 hQ).2 f hf n
    have hTime := martingale_stoppedValue_timeChange ha hb hc_meas hε hc Q hclock hf n hNmart
    have hZprog : IsStronglyProgressive 𝓖 (stoppedProcess
        (martingaleProblemProcess Ac Bc f) (clockTime Ac Bc n)) :=
      (isStronglyProgressive_martingaleProblemProcess ha_prog_scaled hb_prog_scaled hf2).stoppedProcess
        (isStoppingTime_clockTime ha_prog_scaled hb_prog_scaled n)
    have hStrongZ : StronglyAdapted 𝓗 (fun t x ↦ stoppedProcess
        (martingaleProblemProcess Ac Bc f) (clockTime Ac Bc n) t (timeChangePath c x)) := by
      intro t
      have hcomp := (hZprog.stronglyAdapted t).comp_measurable
        (measurable_timeChangePath_evalFiltration hc_meas hε hc t)
      simpa only [Function.comp_def] using hcomp
    have hEq : ∀ t : ℝ≥0, (fun x ↦ stoppedValue
        (stoppedProcess (martingaleProblemProcess A B f) (clockTime A B n))
        (fun x ↦ (timeChangeInverse c x t : WithTop ℝ≥0)) x) =ᵐ[Q]
        (fun x ↦ stoppedProcess (martingaleProblemProcess Ac Bc f) (clockTime Ac Bc n) t
          (timeChangePath c x)) := by
      intro t
      filter_upwards [hclock] with x hx
      exact (stoppedProcess_scaled_eq ha hb hc_meas hε hc hf2 hx n t).symm
    exact hTime.congr hStrongZ hEq
  have hS : IsLocalMartingaleProblemSolution
      (stateFunctional fun z ↦ c z ^ 2 • a z)
      (stateFunctional fun z ↦ c z ^ 2 • b z)
      (timeChangeFiltration hc_meas hε hc) Q (fun x ↦ timeChangePath c x) :=
    isLocalMartingaleProblemSolution_of_forall_martingale ha_prog_scaled hb_prog_scaled
      (adapted_timeChangePath hc_meas hε hc) hfin hM
  have hLaw : IsLocalMartingaleProblemLaw (stateFunctional fun z ↦ c z ^ 2 • a z)
      (stateFunctional fun z ↦ c z ^ 2 • b z) (Q.map (timeChangePath c)) :=
    (isLocalMartingaleProblemLaw_iff_exists.{0}
      (Q := Q.map (timeChangePath c)) ha_prog_scaled hb_prog_scaled).1.2
      ⟨C(ℝ≥0, Fin d → ℝ), inferInstance, Q, timeChangeFiltration hc_meas hε hc,
        timeChangePath c, hQprob, hS, rfl⟩
  refine ⟨hLaw, ?_⟩
  rw [Measure.map_map (ContinuousMap.measurable_eval 0) (measurable_timeChangePath hc_meas hε hc)]
  congr 1
  funext x
  exact timeChangePath_zero hc_meas hε hc x

private lemma hrange_inv {c : (Fin d → ℝ) → ℝ}
    (hrange : ∃ ε K : ℝ, 0 < ε ∧ ∀ z, ε ≤ c z ∧ c z ≤ K) :
    ∃ ε' K' : ℝ, 0 < ε' ∧ ∀ z, ε' ≤ (c z)⁻¹ ∧ (c z)⁻¹ ≤ K' := by
  obtain ⟨ε, K, hε, hc⟩ := hrange
  have hKpos : 0 < K := lt_of_lt_of_le hε (((hc 0).1).trans (hc 0).2)
  refine ⟨K⁻¹, ε⁻¹, inv_pos.mpr hKpos, fun z ↦ ?_⟩
  have hpos : 0 < c z := lt_of_lt_of_le hε (hc z).1
  exact ⟨inv_anti₀ hpos (hc z).2, inv_anti₀ hε (hc z).1⟩

private lemma timeChangePath_inv_left {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    {ε K : ℝ} (hε : 0 < ε) (hc : ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) :
    timeChangePath (fun z ↦ (c z)⁻¹) (timeChangePath c x) = x := by
  have hc_inv_meas : Measurable fun z : Fin d → ℝ ↦ (c z)⁻¹ := hc_meas.inv
  have hKpos : 0 < K := lt_of_lt_of_le hε (((hc 0).1).trans (hc 0).2)
  have hε' : 0 < K⁻¹ := inv_pos.mpr hKpos
  have hc' : ∀ z, K⁻¹ ≤ (c z)⁻¹ ∧ (c z)⁻¹ ≤ ε⁻¹ := by
    intro z
    have hpos : 0 < c z := lt_of_lt_of_le hε (hc z).1
    exact ⟨inv_anti₀ hpos (hc z).2, inv_anti₀ hε (hc z).1⟩
  have hclock_d : timeChangeClock (fun z ↦ (c z)⁻¹) (timeChangePath c x) =
      timeChangeInverse c x := by
    funext t
    apply NNReal.eq
    rw [timeChangeClock_coe]
    have hys : ∀ r : ℝ≥0, (timeChangePath c x) r = x (timeChangeInverse c x r) :=
      fun r ↦ timeChangePath_apply hc_meas hε hc x r
    simp_rw [hys, inv_inv]
    have hcomp := integral_timeChangePath_comp hc_meas hε hc x
      (h := fun _ : ℝ≥0 ↦ (1 : ℝ)) measurable_const t
    simp only [one_mul] at hcomp
    rw [hcomp, setIntegral_const, smul_eq_mul, Measure.real_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  ext t
  have hcomp_eq : timeChangeInverse (fun z ↦ (c z)⁻¹) (timeChangePath c x) t =
      timeChangeClock c x t := by
    have h1 : timeChangeClock (fun z ↦ (c z)⁻¹) (timeChangePath c x)
        (timeChangeInverse (fun z ↦ (c z)⁻¹) (timeChangePath c x) t) = t :=
      timeChangeClock_timeChangeInverse hc_inv_meas hε' hc' (timeChangePath c x) t
    have h2 : timeChangeClock (fun z ↦ (c z)⁻¹) (timeChangePath c x)
        (timeChangeClock c x t) = t := by
      rw [hclock_d, timeChangeInverse_timeChangeClock hc_meas hε hc x t]
    exact (timeChangeClock_strictMono hc_inv_meas hε' hc' (timeChangePath c x)).injective
      (h1.trans h2.symm)
  rw [timeChangePath_apply hc_inv_meas hε' hc' (timeChangePath c x) t,
    hcomp_eq, timeChangePath_apply hc_meas hε hc x (timeChangeClock c x t),
    timeChangeInverse_timeChangeClock hc_meas hε hc x t]

private lemma timeChangePath_inv_right {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    (hrange : ∃ ε K : ℝ, 0 < ε ∧ ∀ z, ε ≤ c z ∧ c z ≤ K)
    (x : C(ℝ≥0, Fin d → ℝ)) :
    timeChangePath c (timeChangePath (fun z ↦ (c z)⁻¹) x) = x := by
  obtain ⟨ε', K', hε', hc'⟩ := hrange_inv hrange
  have hleft := timeChangePath_inv_left (c := fun z ↦ (c z)⁻¹) hc_meas.inv hε' hc' x
  have hfun : (fun z : Fin d → ℝ ↦ ((c z)⁻¹)⁻¹) = c := by
    funext z
    exact inv_inv (c z)
  rwa [hfun] at hleft

private lemma smul_mul_transpose {d r : ℕ} (M : Matrix (Fin d) (Fin r) ℝ) (a : ℝ) :
    (a • M) * (a • M).transpose = a ^ 2 • (M * M.transpose) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

private lemma measurable_mul_transpose {d r : ℕ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    (hσ : Measurable σ) :
    Measurable fun z : Fin d → ℝ ↦ σ z * (σ z).transpose := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have h1 : Measurable fun z : Fin d → ℝ ↦ σ z i k :=
    (Matrix.measurable_apply (i := i) (j := k)).comp hσ
  have h2 : Measurable fun z : Fin d → ℝ ↦ σ z j k :=
    (Matrix.measurable_apply (i := j) (j := k)).comp hσ
  exact h1.mul h2

private lemma smul_inv_sq_smul {d r : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {c : (Fin d → ℝ) → ℝ} (hcpos : ∀ z, c z ≠ 0) :
    (fun z : Fin d → ℝ ↦ (c z)⁻¹ ^ 2 • (c z ^ 2 • a z)) = a := by
  funext z
  rw [smul_smul]
  have h : (c z)⁻¹ ^ 2 * c z ^ 2 = 1 := by field_simp [hcpos z]
  rw [h, one_smul]

private lemma smul_inv_sq_smul_vec {d : ℕ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {c : (Fin d → ℝ) → ℝ} (hcpos : ∀ z, c z ≠ 0) :
    (fun z : Fin d → ℝ ↦ (c z)⁻¹ ^ 2 • (c z ^ 2 • b z)) = b := by
  funext z
  rw [smul_smul]
  have h : (c z)⁻¹ ^ 2 * c z ^ 2 = 1 := by field_simp [hcpos z]
  rw [h, one_smul]

private lemma map_timeChangePath_inv_map {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    (hrange : ∃ ε K : ℝ, 0 < ε ∧ ∀ z, ε ≤ c z ∧ c z ≤ K)
    (Q : Measure C(ℝ≥0, Fin d → ℝ)) :
    (Q.map (timeChangePath (fun z ↦ (c z)⁻¹))).map (timeChangePath c) = Q := by
  obtain ⟨ε, K, hε, hc⟩ := hrange
  obtain ⟨ε', K', hε', hc'⟩ := hrange_inv ⟨ε, K, hε, hc⟩
  have hc_inv_meas : Measurable fun z : Fin d → ℝ ↦ (c z)⁻¹ := hc_meas.inv
  rw [Measure.map_map (measurable_timeChangePath hc_meas hε hc)
    (measurable_timeChangePath hc_inv_meas hε' hc')]
  have hcomp : (timeChangePath c ∘ timeChangePath (fun z ↦ (c z)⁻¹)) = id := by
    funext x
    exact timeChangePath_inv_right hc_meas ⟨ε, K, hε, hc⟩ x
  rw [hcomp, Measure.map_id]

private lemma map_timeChangePath_map_inv {c : (Fin d → ℝ) → ℝ} (hc_meas : Measurable c)
    (hrange : ∃ ε K : ℝ, 0 < ε ∧ ∀ z, ε ≤ c z ∧ c z ≤ K)
    (Q : Measure C(ℝ≥0, Fin d → ℝ)) :
    (Q.map (timeChangePath c)).map (timeChangePath (fun z ↦ (c z)⁻¹)) = Q := by
  obtain ⟨ε, K, hε, hc⟩ := hrange
  obtain ⟨ε', K', hε', hc'⟩ := hrange_inv ⟨ε, K, hε, hc⟩
  have hc_inv_meas : Measurable fun z : Fin d → ℝ ↦ (c z)⁻¹ := hc_meas.inv
  rw [Measure.map_map (measurable_timeChangePath hc_inv_meas hε' hc')
    (measurable_timeChangePath hc_meas hε hc)]
  have hcomp : (timeChangePath (fun z ↦ (c z)⁻¹) ∘ timeChangePath c) = id := by
    funext x
    exact timeChangePath_inv_left hc_meas hε hc x
  rw [hcomp, Measure.map_id]

variable {r : ℕ}

private lemma uniquenessInLaw_iff_unique_isLocalMartingaleProblemLaw
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    (hσ : Measurable σ) (hb : Measurable b) (μ : Measure (Fin d → ℝ)) :
    UniquenessInLaw (stateFunctional σ) (stateFunctional b) μ ↔
      ∀ Q Q', IsLocalMartingaleProblemLaw (stateFunctional fun z ↦ σ z * (σ z).transpose)
          (stateFunctional b) Q →
        IsLocalMartingaleProblemLaw (stateFunctional fun z ↦ σ z * (σ z).transpose)
          (stateFunctional b) Q' →
        Q.map (fun x ↦ x 0) = μ → Q'.map (fun x ↦ x 0) = μ → Q = Q' := by
  have hσ_prog : IsProgressiveFunctional (stateFunctional σ) :=
    isProgressiveFunctional_stateFunctional hσ.stronglyMeasurable
  have hb_prog : IsProgressiveFunctional (stateFunctional b) :=
    isProgressiveFunctional_stateFunctional hb.stronglyMeasurable
  constructor
  · intro hUniq Q Q' hQ hQ' hInitQ hInitQ'
    exact hUniq Q Q' ((isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ_prog hb_prog Q).2 hQ)
      ((isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ_prog hb_prog Q').2 hQ') hInitQ hInitQ'
  · intro hUniq Q Q' hQ hQ' hInitQ hInitQ'
    exact hUniq Q Q' ((isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ_prog hb_prog Q).1 hQ)
      ((isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ_prog hb_prog Q').1 hQ') hInitQ hInitQ'

private lemma isLocalMartingaleProblemLaw_map_timeChange_inv
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {c : (Fin d → ℝ) → ℝ} (hσ : Measurable σ) (hb : Measurable b) (hc : Measurable c)
    (hrange : ∃ ε K : ℝ, 0 < ε ∧ ∀ z, ε ≤ c z ∧ c z ≤ K)
    {Q : Measure C(ℝ≥0, Fin d → ℝ)}
    (hQ : IsLocalMartingaleProblemLaw
        (stateFunctional fun z ↦ (c z • σ z) * (c z • σ z).transpose)
        (stateFunctional fun z ↦ c z ^ 2 • b z) Q) :
    IsLocalMartingaleProblemLaw (stateFunctional fun z ↦ σ z * (σ z).transpose)
        (stateFunctional b) (Q.map (timeChangePath (fun z ↦ (c z)⁻¹))) ∧
      (Q.map (timeChangePath (fun z ↦ (c z)⁻¹))).map (fun x ↦ x 0) =
        Q.map (fun x ↦ x 0) := by
  obtain ⟨ε, K, hε, hc_range⟩ := hrange
  obtain ⟨ε', K', hε', hc'⟩ := hrange_inv ⟨ε, K, hε, hc_range⟩
  have hcpos : ∀ z, c z ≠ 0 := fun z ↦ (lt_of_lt_of_le hε (hc_range z).1).ne'
  have hc_inv_meas : Measurable fun z : Fin d → ℝ ↦ (c z)⁻¹ := hc.inv
  let σc : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ := fun z ↦ c z • σ z
  let bc : (Fin d → ℝ) → Fin d → ℝ := fun z ↦ c z ^ 2 • b z
  let a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun z ↦ σ z * (σ z).transpose
  let ac : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun z ↦ σc z * (σc z).transpose
  have hσc : Measurable σc := hc.smul hσ
  have hbc : Measurable bc := (hc.pow_const 2).smul hb
  have hac : Measurable ac := measurable_mul_transpose hσc
  have hcov_eq : ac = fun z ↦ c z ^ 2 • a z := by
    funext z
    exact smul_mul_transpose (σ z) (c z)
  have hQ' : IsLocalMartingaleProblemLaw (stateFunctional ac) (stateFunctional bc) Q := hQ
  have hres := isLocalMartingaleProblemLaw_map_timeChange hac hbc hc_inv_meas
    ⟨ε', K', hε', hc'⟩ hQ'
  have hcov_inv : (fun z : Fin d → ℝ ↦ (c z)⁻¹ ^ 2 • ac z) = a := by
    calc (fun z : Fin d → ℝ ↦ (c z)⁻¹ ^ 2 • ac z)
        = fun z ↦ (c z)⁻¹ ^ 2 • (c z ^ 2 • a z) := by
          funext z
          rw [hcov_eq]
      _ = a := smul_inv_sq_smul hcpos
  have hb_inv : (fun z : Fin d → ℝ ↦ (c z)⁻¹ ^ 2 • bc z) = b := by
    exact smul_inv_sq_smul_vec hcpos
  refine ⟨?_, by rw [hres.2]⟩
  have h := hres.1
  rw [congrArg stateFunctional hcov_inv, congrArg stateFunctional hb_inv] at h
  exact h

/-- [kallenberg2021], Proposition 32.13: let `σ`, `b` and `c` be measurable functions on `ℝ^d`,
where the values of `c` lie in a compact subset of `(0, ∞)`. For every initial law, weak existence
holds for the equation `(σ, b)` iff it holds for the equation `(c σ, c² b)`, and so does uniqueness
in law. -/
theorem weakExistence_iff_smul_and_uniquenessInLaw_iff_smul
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {c : (Fin d → ℝ) → ℝ} (hσ : Measurable σ) (hb : Measurable b) (hc : Measurable c)
    (hrange : ∃ ε K : ℝ, 0 < ε ∧ ∀ x, ε ≤ c x ∧ c x ≤ K) (μ : Measure (Fin d → ℝ)) :
    (WeakExistence (stateFunctional σ) (stateFunctional b) μ ↔
      WeakExistence (stateFunctional fun x ↦ c x • σ x)
        (stateFunctional fun x ↦ c x ^ 2 • b x) μ) ∧
      (UniquenessInLaw (stateFunctional σ) (stateFunctional b) μ ↔
        UniquenessInLaw (stateFunctional fun x ↦ c x • σ x)
          (stateFunctional fun x ↦ c x ^ 2 • b x) μ) := by
  obtain ⟨ε, K, hε, hc_range⟩ := hrange
  have hrange' : ∃ ε K : ℝ, 0 < ε ∧ ∀ z, ε ≤ c z ∧ c z ≤ K := ⟨ε, K, hε, hc_range⟩
  let σc : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ := fun x ↦ c x • σ x
  let bc : (Fin d → ℝ) → Fin d → ℝ := fun x ↦ c x ^ 2 • b x
  let cInv : (Fin d → ℝ) → ℝ := fun x ↦ (c x)⁻¹
  have hσc : Measurable σc := hc.smul hσ
  have hbc : Measurable bc := (hc.pow_const 2).smul hb
  have hcInv : Measurable cInv := hc.inv
  obtain ⟨ε', K', hε', hc'⟩ := hrange_inv hrange'
  have hrange_inv' : ∃ ε K : ℝ, 0 < ε ∧ ∀ z, ε ≤ cInv z ∧ cInv z ≤ K := ⟨ε', K', hε', hc'⟩
  have ha : Measurable fun z : Fin d → ℝ ↦ σ z * (σ z).transpose := measurable_mul_transpose hσ
  have hac : Measurable fun z : Fin d → ℝ ↦ σc z * (σc z).transpose := measurable_mul_transpose hσc
  have hcov_eq : (fun z : Fin d → ℝ ↦ σc z * (σc z).transpose) =
      fun z ↦ c z ^ 2 • (σ z * (σ z).transpose) := by
    funext z
    exact smul_mul_transpose (σ z) (c z)
  have hWeakForward : WeakExistence (stateFunctional σ) (stateFunctional b) μ →
      WeakExistence (stateFunctional σc) (stateFunctional bc) μ := by
    rintro ⟨Q, hQ_weak, hQ_init⟩
    have hQ_lmp : IsLocalMartingaleProblemLaw (stateFunctional fun z ↦ σ z * (σ z).transpose)
        (stateFunctional b) Q :=
      (isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw
        (isProgressiveFunctional_stateFunctional hσ.stronglyMeasurable)
        (isProgressiveFunctional_stateFunctional hb.stronglyMeasurable) Q).1 hQ_weak
    have hres := isLocalMartingaleProblemLaw_map_timeChange ha hb hc hrange' hQ_lmp
    have hLaw_scaled : IsLocalMartingaleProblemLaw
        (stateFunctional fun z ↦ σc z * (σc z).transpose) (stateFunctional bc)
        (Q.map (timeChangePath c)) := by
      have h := hres.1
      rw [← congrArg stateFunctional hcov_eq] at h
      exact h
    have hInit_scaled : (Q.map (timeChangePath c)).map (fun x ↦ x 0) = μ := by
      rw [hres.2, hQ_init]
    refine ⟨Q.map (timeChangePath c), ?_, hInit_scaled⟩
    exact (isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw
      (isProgressiveFunctional_stateFunctional hσc.stronglyMeasurable)
      (isProgressiveFunctional_stateFunctional hbc.stronglyMeasurable)
      (Q.map (timeChangePath c))).2 hLaw_scaled
  have hWeakBackward : WeakExistence (stateFunctional σc) (stateFunctional bc) μ →
      WeakExistence (stateFunctional σ) (stateFunctional b) μ := by
    rintro ⟨Q, hQ_weak, hQ_init⟩
    have hQ_lmp : IsLocalMartingaleProblemLaw
        (stateFunctional fun z ↦ σc z * (σc z).transpose) (stateFunctional bc) Q :=
      (isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw
        (isProgressiveFunctional_stateFunctional hσc.stronglyMeasurable)
        (isProgressiveFunctional_stateFunctional hbc.stronglyMeasurable) Q).1 hQ_weak
    have hQ_lmp' : IsLocalMartingaleProblemLaw
        (stateFunctional fun z ↦ (c z • σ z) * (c z • σ z).transpose)
        (stateFunctional fun z ↦ c z ^ 2 • b z) Q := by
      simpa only [σc, bc] using hQ_lmp
    have hres := isLocalMartingaleProblemLaw_map_timeChange_inv hσ hb hc hrange' hQ_lmp'
    have hInit_orig : (Q.map (timeChangePath cInv)).map (fun x ↦ x 0) = μ := by
      rw [hres.2, hQ_init]
    refine ⟨Q.map (timeChangePath cInv), ?_, hInit_orig⟩
    exact (isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw
      (isProgressiveFunctional_stateFunctional hσ.stronglyMeasurable)
      (isProgressiveFunctional_stateFunctional hb.stronglyMeasurable)
      (Q.map (timeChangePath cInv))).2 hres.1
  have hUniqForward : UniquenessInLaw (stateFunctional σ) (stateFunctional b) μ →
      UniquenessInLaw (stateFunctional σc) (stateFunctional bc) μ := by
    intro hUniq
    rw [uniquenessInLaw_iff_unique_isLocalMartingaleProblemLaw hσ hb μ] at hUniq
    rw [uniquenessInLaw_iff_unique_isLocalMartingaleProblemLaw hσc hbc μ]
    intro Q Q' hQ hQ' hInitQ hInitQ'
    have hQ0 : IsLocalMartingaleProblemLaw
        (stateFunctional fun z ↦ (c z • σ z) * (c z • σ z).transpose)
        (stateFunctional fun z ↦ c z ^ 2 • b z) Q := by
      simpa only [σc, bc] using hQ
    have hQ'0 : IsLocalMartingaleProblemLaw
        (stateFunctional fun z ↦ (c z • σ z) * (c z • σ z).transpose)
        (stateFunctional fun z ↦ c z ^ 2 • b z) Q' := by
      simpa only [σc, bc] using hQ'
    have hresQ := isLocalMartingaleProblemLaw_map_timeChange_inv hσ hb hc hrange' hQ0
    have hresQ' := isLocalMartingaleProblemLaw_map_timeChange_inv hσ hb hc hrange' hQ'0
    have hInitQ0 : (Q.map (timeChangePath cInv)).map (fun x ↦ x 0) = μ := by
      rw [hresQ.2, hInitQ]
    have hInitQ'0 : (Q'.map (timeChangePath cInv)).map (fun x ↦ x 0) = μ := by
      rw [hresQ'.2, hInitQ']
    have hEq : Q.map (timeChangePath cInv) = Q'.map (timeChangePath cInv) :=
      hUniq _ _ hresQ.1 hresQ'.1 hInitQ0 hInitQ'0
    have hMap := congrArg (fun R : Measure C(ℝ≥0, Fin d → ℝ) ↦ R.map (timeChangePath c)) hEq
    rwa [map_timeChangePath_inv_map hc hrange', map_timeChangePath_inv_map hc hrange'] at hMap
  have hUniqBackward : UniquenessInLaw (stateFunctional σc) (stateFunctional bc) μ →
      UniquenessInLaw (stateFunctional σ) (stateFunctional b) μ := by
    intro hUniq
    rw [uniquenessInLaw_iff_unique_isLocalMartingaleProblemLaw hσc hbc μ] at hUniq
    rw [uniquenessInLaw_iff_unique_isLocalMartingaleProblemLaw hσ hb μ]
    intro Q Q' hQ hQ' hInitQ hInitQ'
    have hresQ := isLocalMartingaleProblemLaw_map_timeChange ha hb hc hrange' hQ
    have hresQ' := isLocalMartingaleProblemLaw_map_timeChange ha hb hc hrange' hQ'
    have hQ_s : IsLocalMartingaleProblemLaw
        (stateFunctional fun z ↦ σc z * (σc z).transpose) (stateFunctional bc)
        (Q.map (timeChangePath c)) := by
      have h := hresQ.1
      rw [← congrArg stateFunctional hcov_eq] at h
      exact h
    have hQ'_s : IsLocalMartingaleProblemLaw
        (stateFunctional fun z ↦ σc z * (σc z).transpose) (stateFunctional bc)
        (Q'.map (timeChangePath c)) := by
      have h := hresQ'.1
      rw [← congrArg stateFunctional hcov_eq] at h
      exact h
    have hInitQ_s : (Q.map (timeChangePath c)).map (fun x ↦ x 0) = μ := by
      rw [hresQ.2, hInitQ]
    have hInitQ'_s : (Q'.map (timeChangePath c)).map (fun x ↦ x 0) = μ := by
      rw [hresQ'.2, hInitQ']
    have hEq : Q.map (timeChangePath c) = Q'.map (timeChangePath c) :=
      hUniq _ _ hQ_s hQ'_s hInitQ_s hInitQ'_s
    have hMap := congrArg (fun R : Measure C(ℝ≥0, Fin d → ℝ) ↦ R.map (timeChangePath cInv)) hEq
    rwa [map_timeChangePath_map_inv hc hrange', map_timeChangePath_map_inv hc hrange'] at hMap
  exact ⟨⟨hWeakForward, hWeakBackward⟩, ⟨hUniqForward, hUniqBackward⟩⟩

end Kallenberg.Internal.StochasticEquations
