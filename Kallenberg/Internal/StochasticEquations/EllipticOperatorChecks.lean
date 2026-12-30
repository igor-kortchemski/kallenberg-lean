/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration

/-! # The elliptic operator; bounded coefficients; the condition of integrability; the generator 0

Used for the statements of `Kallenberg.StochasticEquations.MartingaleProblems`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.StochasticEquations

/-- The first derivative of `f ∘ WithLp.ofLp` is the derivative of `f` composed with the Euclidean
equivalence. -/
private lemma fderiv_comp_euclideanEquiv {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ f (WithLp.ofLp y)) x =
      (fderiv ℝ f (WithLp.ofLp x)).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  have h : (fun y : EuclideanSpace ℝ (Fin d) ↦ f (WithLp.ofLp y)) = f ∘ (e : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) := rfl
  rw [h, fderiv_comp (x := x) (hf _) e.differentiableAt, ContinuousLinearEquiv.fderiv]
  rfl

/-- The second Fréchet derivative of `f ∘ WithLp.ofLp` applies `ofLp` to its coordinate directions.
-/
private lemma iteratedFDeriv_two_comp_euclideanEquiv {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ f (WithLp.ofLp y)) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      iteratedFDeriv ℝ 2 f (WithLp.ofLp x) ![Pi.single i 1, Pi.single j 1] := by
  change iteratedFDeriv ℝ 2
      (f ∘ ⇑((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap)) x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
    iteratedFDeriv ℝ 2 f (WithLp.ofLp x) ![Pi.single i 1, Pi.single j 1]
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right
    ((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap) hf x (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe]
  have hx : (EuclideanSpace.equiv (Fin d) ℝ) x = WithLp.ofLp x := rfl
  rw [hx]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- Check of `secondOrderOperator`: up to the identification of `ℝ^d` with its Euclidean version, it
is the elliptic operator of Theorem 17.24 with `c = 0`. -/
theorem ellipticOperator_comp_ofLp_eq {d : ℕ} (a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : (Fin d → ℝ) → Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticOperator (fun y ↦ a (WithLp.ofLp y)) (fun y ↦ b (WithLp.ofLp y)) (fun _ ↦ 0) (fun y ↦ f (WithLp.ofLp y)) x =
      secondOrderOperator (a (WithLp.ofLp x)) (b (WithLp.ofLp x)) f (WithLp.ofLp x) := by
  have hfirst (i : Fin d) :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ f (WithLp.ofLp y)) x (EuclideanSpace.single i 1) =
        partialDeriv i f (WithLp.ofLp x) := by
    rw [fderiv_comp_euclideanEquiv (hf.differentiable (by norm_num)) x]
    simp only [ContinuousLinearMap.comp_apply, partialDeriv]
    congr 1
  have hsecond (i j : Fin d) :
      iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ f (WithLp.ofLp y)) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
        partialDeriv i (partialDeriv j f) (WithLp.ofLp x) :=
    (iteratedFDeriv_two_comp_euclideanEquiv hf x i j).trans
      ((partialDeriv_partialDeriv_eq_iteratedFDeriv (hf.contDiffAt) i j).symm)
  unfold ellipticOperator secondOrderOperator
  simp only [zero_mul, sub_zero]
  simp_rw [hsecond, hfirst]

/-- Under bounded coefficients, the clock `A_t(x) = ∫_0^t (∑ |a_ij| + ∑ |b_i|)` grows at most
linearly in `t`. -/
private lemma coefficientClock_le_of_isBoundedCoefficients {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (hbdd : IsBoundedCoefficients a b) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)),
      coefficientClock a b t x ≤ C * (t : ℝ≥0∞) := by
  obtain ⟨K, hK⟩ := hbdd
  let K0 : ℝ := max K 0
  let C : ℝ≥0∞ := ((d * d + d : ℕ) : ℝ≥0∞) * ENNReal.ofReal K0
  refine ⟨C, ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, fun t x => ?_⟩
  rw [coefficientClock]
  calc
    ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖a s x i j‖ₑ + ∑ i, ‖b s x i‖ₑ) ∂lebesgueNNReal
        ≤ ∫⁻ s in Set.Ioc 0 t, C ∂lebesgueNNReal := by
          refine lintegral_mono fun s => ?_
          have ha : ∀ i j, ‖a s x i j‖ₑ ≤ ENNReal.ofReal K0 := by
            intro i j
            rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (((hK s x).1 i j).trans (le_max_left K 0))
          have hb : ∀ i, ‖b s x i‖ₑ ≤ ENNReal.ofReal K0 := by
            intro i
            rw [Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (((hK s x).2 i).trans (le_max_left K 0))
          have hsumA : ∑ i : Fin d, ∑ j : Fin d, ‖a s x i j‖ₑ ≤
              ((d * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal K0 := by
            calc
              ∑ i : Fin d, ∑ j : Fin d, ‖a s x i j‖ₑ
                  ≤ ∑ i : Fin d, ∑ j : Fin d, ENNReal.ofReal K0 :=
                    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ha i j
              _ = ((d * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal K0 := by
                    simp [Finset.sum_const, Nat.cast_mul, mul_assoc]
          have hsumB : ∑ i : Fin d, ‖b s x i‖ₑ ≤ (d : ℝ≥0∞) * ENNReal.ofReal K0 := by
            calc
              ∑ i : Fin d, ‖b s x i‖ₑ ≤ ∑ i : Fin d, ENNReal.ofReal K0 :=
                    Finset.sum_le_sum fun i _ => hb i
              _ = (d : ℝ≥0∞) * ENNReal.ofReal K0 := by
                    simp [Finset.sum_const]
          calc
            (∑ i, ∑ j, ‖a s x i j‖ₑ + ∑ i, ‖b s x i‖ₑ)
                ≤ ((d * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal K0 + (d : ℝ≥0∞) * ENNReal.ofReal K0 :=
                  add_le_add hsumA hsumB
            _ = C := by
                  simp [C, Nat.cast_add, Nat.cast_mul, add_mul]
    _ = C * (t : ℝ≥0∞) := by
          rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0 t]
          simp

/-- [kallenberg2021], before Theorem 32.7: for bounded `a` and `b`, the law `Q` solves the local
martingale problem iff every `M^f` is a true martingale. Then one speaks of the martingale problem.
-/
theorem isLocalMartingaleProblemLaw_iff_martingale {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients a b) {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q] :
    IsLocalMartingaleProblemLaw a b Q ↔
      ∀ f ∈ smoothCompactSupport (Fin d → ℝ), Martingale (martingaleProblemProcess a b f) (evalFiltration (Fin d → ℝ)) Q := by
  constructor
  · intro h f hf
    obtain ⟨-, hstopped⟩ := (isLocalMartingaleProblemLaw_iff_forall_martingale ha hb).1 h
    refine ⟨(isStronglyProgressive_martingaleProblemProcess ha hb
      (contDiff_two_of_mem_smoothCompactSupport hf)).stronglyAdapted, ?_⟩
    intro s t hst
    obtain ⟨C, hCne, hC⟩ := coefficientClock_le_of_isBoundedCoefficients hbdd
    have hCfin : C * (t : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top hCne ENNReal.coe_ne_top
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (r := C * (t : ℝ≥0∞)) hCfin
    have hclock (x : C(ℝ≥0, Fin d → ℝ)) : (t : WithTop ℝ≥0) < clockTime a b n x := by
      rw [lt_clockTime_iff]
      have hfin : coefficientClock a b t x < ∞ :=
        lt_of_le_of_lt (hC t x) (lt_top_iff_ne_top.2 hCfin)
      rw [regularClock_eq_of_lt_top hfin]
      exact (hC t x).trans_lt hn
    have hstop_t : stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t =
        martingaleProblemProcess a b f t := by
      funext x
      exact stoppedProcess_eq_of_le (le_of_lt (hclock x))
    have hstop_s : stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) s =
        martingaleProblemProcess a b f s := by
      funext x
      exact stoppedProcess_eq_of_le (le_of_lt ((WithTop.coe_le_coe.mpr hst).trans_lt (hclock x)))
    have hcond := (hstopped f hf n).condExp_ae_eq hst
    rw [hstop_t, hstop_s] at hcond
    exact hcond
  · intro hmart
    obtain ⟨C, hCne, hC⟩ := coefficientClock_le_of_isBoundedCoefficients hbdd
    have hCfin (t : ℝ≥0) : C * (t : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top hCne ENNReal.coe_ne_top
    refine ⟨inferInstance, ?_⟩
    refine ⟨ha, hb, fun t => measurable_eval_evalFiltration t, ?_, ?_⟩
    · filter_upwards with x t
      exact lt_of_le_of_lt (hC t x) (lt_top_iff_ne_top.2 (hCfin t))
    · intro f hf
      have hM := hmart f hf
      have hzero : (fun x : C(ℝ≥0, Fin d → ℝ) => martingaleProblemProcess a b f 0 x) = 0 := by
        funext x
        exact martingaleProblemProcess_zero _ _
      refine ⟨hM.stronglyAdapted, fun _ _ => ⊤, isLocalizingSequence_const_top _ _, fun n => ?_⟩
      simpa [stoppedProcess_const_top, hzero] using hM

/-- The limit `∫_0^t c / s ds` vanishes in Lean: it is `0` if `c = 0`, and the integral is undefined
(hence `0`) otherwise. -/
private lemma integral_inv_mul_const_Ioc (c : ℝ) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, (s : ℝ)⁻¹ * c ∂lebesgueNNReal = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simp
  have hnot : ¬ IntegrableOn (fun s : ℝ≥0 => (s : ℝ)⁻¹ * c) (Set.Ioc 0 t) lebesgueNNReal := by
    intro hint
    have hint2 : IntegrableOn (fun s : ℝ≥0 => (s : ℝ)⁻¹) (Set.Ioc 0 t) lebesgueNNReal := by
      have h' := hint.integrable.mul_const c⁻¹
      have h'' : Integrable (fun s : ℝ≥0 => (s : ℝ)⁻¹) (lebesgueNNReal.restrict (Set.Ioc 0 t)) := by
        convert h' using 1
        funext s
        rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]

      exact h''
    have hint3 : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc (0:ℝ) (t:ℝ)) volume :=
      (integrableOn_lebesgueNNReal_Ioc_iff (fun x : ℝ => x⁻¹) t).1 hint2
    have hint4 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le]
      · exact hint3
      · exact_mod_cast ht.le
    rw [intervalIntegrable_inv_iff] at hint4
    rcases hint4 with h | h
    · exact (ne_of_lt (show (0 : ℝ) < (t : ℝ) by exact_mod_cast ht)) h
    · exact h (by
        rw [Set.uIcc_of_le (show (0 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht.le)]
        simp)
  exact MeasureTheory.integral_undef hnot

/-- The nonnegative Lebesgue integral of `1 / s` over `(0, 1]` is infinite. -/
private lemma lintegral_inv_Ioc_one_eq_top :
    ∫⁻ s in Set.Ioc 0 (1 : ℝ≥0), ‖((s : ℝ)⁻¹)‖ₑ ∂lebesgueNNReal = ∞ := by
  rw [← not_lt_top_iff]
  intro hfin
  have hmeas : Measurable fun s : ℝ≥0 => ((s : ℝ)⁻¹) := measurable_coe_nnreal_real.inv
  have hint : IntegrableOn (fun s : ℝ≥0 => (s : ℝ)⁻¹) (Set.Ioc 0 (1 : ℝ≥0)) lebesgueNNReal :=
    Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top hmeas hfin
  have hintR : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc (0:ℝ) (1:ℝ)) volume :=
    (integrableOn_lebesgueNNReal_Ioc_iff (fun x : ℝ => x⁻¹) 1).1 hint
  have hintI : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hintR
  rw [intervalIntegrable_inv_iff] at hintI
  rcases hintI with h | h
  · norm_num at h
  · exact h (by simp)

/-- The inverse-time drift `(t, x) ↦ 1 / t` is progressive for the evaluation filtration. -/
private lemma isProgressiveFunctional_inv_time :
    IsProgressiveFunctional (fun (t : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) (_ : Fin 1) ↦ (t : ℝ)⁻¹) := by
  intro t
  let _ : MeasurableSpace (Set.Iic t × C(ℝ≥0, Fin 1 → ℝ)) :=
    Subtype.instMeasurableSpace.prod (evalFiltration (Fin 1 → ℝ) t)
  have hmeas : Measurable (fun p : Set.Iic t × C(ℝ≥0, Fin 1 → ℝ) => fun _ : Fin 1 => ((p.1 : ℝ≥0) : ℝ)⁻¹) := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)).inv
  exact hmeas.stronglyMeasurable

/-- The integrand of the coefficient clock for `σ = 0` and `b = 1 / t` is `‖1 / s‖ₑ`. -/
private lemma inv_time_integrand_eq (s : ℝ≥0) (x : C(ℝ≥0, Fin 1 → ℝ)) :
    (∑ i, ∑ j, ‖(fun (_ : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) => (0 : Matrix (Fin 1) (Fin 1) ℝ)) s x i j‖ₑ +
      ∑ i, ‖(fun (t : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) (_ : Fin 1) => (t : ℝ)⁻¹) s x i‖ₑ) =
      ‖((s : ℝ)⁻¹)‖ₑ := by
  simp

/-- The same integrand for a path functional. -/
private lemma inv_time_functionalAlong_integrand_eq {Ω : Type*} (X : ℝ≥0 → Ω → Fin 1 → ℝ)
    (s : ℝ≥0) (ω : Ω) :
    (∑ i, ∑ j, ‖functionalAlong (fun (_ : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) =>
        (0 : Matrix (Fin 1) (Fin 1) ℝ)) X s ω i j‖ₑ ^ 2 +
      ∑ i, ‖functionalAlong (fun (t : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) (_ : Fin 1) =>
        (t : ℝ)⁻¹) X s ω i‖ₑ) =
      ‖((s : ℝ)⁻¹)‖ₑ := by
  simp [functionalAlong]

/-- For the zero path, the process `M^f` of the inverse-time drift vanishes at every time. -/
private lemma martingaleProblemProcess_inv_time_zero (f : (Fin 1 → ℝ) → ℝ) (t : ℝ≥0) :
    martingaleProblemProcess (fun (_ : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) => (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun (s : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) (_ : Fin 1) => (s : ℝ)⁻¹) f t
      (0 : C(ℝ≥0, Fin 1 → ℝ)) = 0 := by
  have hA (s : ℝ≥0) :
      secondOrderOperator
        ((fun (_ : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) => (0 : Matrix (Fin 1) (Fin 1) ℝ)) s
          (0 : C(ℝ≥0, Fin 1 → ℝ)))
        ((fun (u : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) (_ : Fin 1) => (u : ℝ)⁻¹) s
          (0 : C(ℝ≥0, Fin 1 → ℝ)))
        f ((0 : C(ℝ≥0, Fin 1 → ℝ)) s) =
        (s : ℝ)⁻¹ * partialDeriv 0 f (0 : Fin 1 → ℝ) := by
    simp [secondOrderOperator]
  rw [martingaleProblemProcess]
  simp only [ContinuousMap.zero_apply, sub_self, zero_sub]
  have hint : ∫ s in Set.Ioc 0 t, secondOrderOperator 0 (fun _ : Fin 1 => (s : ℝ)⁻¹) f 0 ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 t, (s : ℝ)⁻¹ * partialDeriv 0 f (0 : Fin 1 → ℝ) ∂lebesgueNNReal := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    simpa using hA s
  rw [hint, integral_inv_mul_const_Ioc]
  simp

set_option maxHeartbeats 400000 in
-- The expanded inverse-time coefficient and the conditional-expectation chain are costly to elaborate.
/-- For `σ = 0` and `b = 1 / t`, the process `M^f` is a martingale under the Dirac law at the zero
path. -/
private lemma martingale_martingaleProblemProcess_inv_time_dirac (f : C₀(Fin 1 → ℝ, ℝ))
    (hf : f ∈ smoothCompactSupport (Fin 1 → ℝ)) :
    Martingale (martingaleProblemProcess (fun (_ : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) =>
        (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun (s : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) (_ : Fin 1) => (s : ℝ)⁻¹) f)
      (evalFiltration (Fin 1 → ℝ)) (Measure.dirac (0 : C(ℝ≥0, Fin 1 → ℝ))) := by
  have ha0 : IsProgressiveFunctional (fun (_ : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) =>
      (0 : Matrix (Fin 1) (Fin 1) ℝ)) := isStronglyProgressive_const _ _
  have hbInv := isProgressiveFunctional_inv_time
  have hf2 : ContDiff ℝ 2 (f : (Fin 1 → ℝ) → ℝ) := contDiff_two_of_mem_smoothCompactSupport hf
  have hadapted := (isStronglyProgressive_martingaleProblemProcess ha0 hbInv hf2).stronglyAdapted
  refine ⟨hadapted, ?_⟩
  have hmeas (u : ℝ≥0) : Measurable fun x : C(ℝ≥0, Fin 1 → ℝ) =>
      martingaleProblemProcess (fun (_ : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) => (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun (s : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) (_ : Fin 1) => (s : ℝ)⁻¹) (f : (Fin 1 → ℝ) → ℝ) u x :=
    ((hadapted u).mono ((evalFiltration (Fin 1 → ℝ)).le u)).measurable
  have hae (u : ℝ≥0) :
      (fun x : C(ℝ≥0, Fin 1 → ℝ) =>
        martingaleProblemProcess (fun (_ : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) => (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun (s : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) (_ : Fin 1) => (s : ℝ)⁻¹) (f : (Fin 1 → ℝ) → ℝ) u x) =ᵐ[
            Measure.dirac (0 : C(ℝ≥0, Fin 1 → ℝ))] 0 := by
    change ∀ᵐ x ∂Measure.dirac (0 : C(ℝ≥0, Fin 1 → ℝ)),
      martingaleProblemProcess (fun (_ : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) => (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun (s : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) (_ : Fin 1) => (s : ℝ)⁻¹) (f : (Fin 1 → ℝ) → ℝ) u x = 0
    rw [ae_dirac_iff (measurableSet_eq_fun (hmeas u) measurable_const)]
    exact martingaleProblemProcess_inv_time_zero (f : (Fin 1 → ℝ) → ℝ) u
  intro s t hst
  have hzero_cond :
      (Measure.dirac (0 : C(ℝ≥0, Fin 1 → ℝ)))[(0 : C(ℝ≥0, Fin 1 → ℝ) → ℝ) | evalFiltration (Fin 1 → ℝ) s] =ᵐ[
        Measure.dirac (0 : C(ℝ≥0, Fin 1 → ℝ))] 0 := by
    rw [condExp_zero]
  exact (condExp_congr_ae (hae t)).trans (hzero_cond.trans (hae s).symm)

/-- The integrability condition in `IsLocalMartingaleProblemLaw` and in `IsSDESolution` cannot be
omitted. Take `d = 1`, `σ = 0` and `b(t, x) = 1 / t`. For the constant path `0` every `M^f` is `0`,
in Lean, since an integral that does not exist is `0`. But no process solves the equation, and the
constant path does not solve the local martingale problem. -/
theorem martingale_and_not_isLocalMartingaleProblemLaw_inv_time :
    (∀ f ∈ smoothCompactSupport (Fin 1 → ℝ), Martingale
      (martingaleProblemProcess (fun _ _ ↦ 0) (fun (t : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) _ ↦ (t : ℝ)⁻¹) f) (evalFiltration (Fin 1 → ℝ))
        (Measure.dirac (0 : C(ℝ≥0, Fin 1 → ℝ)))) ∧
      ¬ IsLocalMartingaleProblemLaw (fun _ _ ↦ 0) (fun (t : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) _ ↦ (t : ℝ)⁻¹)
        (Measure.dirac (0 : C(ℝ≥0, Fin 1 → ℝ))) ∧
      ∀ Q, ¬ IsWeakSolutionLaw (r := 1) (fun _ _ ↦ 0) (fun (t : ℝ≥0) (_ : C(ℝ≥0, Fin 1 → ℝ)) _ ↦ (t : ℝ)⁻¹) Q := by
  refine ⟨fun f hf => martingale_martingaleProblemProcess_inv_time_dirac f hf, ?_, ?_⟩
  · intro h
    have h1 : ∀ᵐ x ∂(Measure.dirac (0 : C(ℝ≥0, Fin 1 → ℝ))),
        ∫⁻ s in Set.Ioc 0 1, ‖((s : ℝ)⁻¹)‖ₑ ∂lebesgueNNReal < ∞ := by
      filter_upwards [h.isLocalMartingaleProblemSolution.lintegral_lt_top] with x hx
      have hx1 := hx 1
      rw [lintegral_congr fun s => inv_time_integrand_eq s x] at hx1
      exact hx1
    have hfalse : ∀ᵐ x ∂(Measure.dirac (0 : C(ℝ≥0, Fin 1 → ℝ))), False := by
      filter_upwards [h1] with x hx
      rw [lintegral_inv_Ioc_one_eq_top] at hx
      exact (lt_irrefl ∞) hx
    obtain ⟨x, hx⟩ := Filter.Eventually.exists hfalse
    exact hx
  · rintro Q ⟨Ω, m, P, 𝓕, B, X, hP, hsol, hmap⟩
    have h1 : ∀ᵐ ω ∂P, ∫⁻ s in Set.Ioc 0 1, ‖((s : ℝ)⁻¹)‖ₑ ∂lebesgueNNReal < ∞ := by
      filter_upwards [hsol.isSDEImageBefore.lintegral_lt_top] with ω hω
      have hω1 := hω 1 (by simp)
      rw [lintegral_congr fun s =>
        inv_time_functionalAlong_integrand_eq (fun t ω => X ω t) s ω] at hω1
      exact hω1
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [h1] with ω hω
      rw [lintegral_inv_Ioc_one_eq_top] at hω
      exact (lt_irrefl ∞) hω
    obtain ⟨ω, hω⟩ := Filter.Eventually.exists hfalse
    exact hω

/-- Check of `LinearPMap.ExtendsSecondOrderOperator`: the generator of the constant semigroup
`T_t = 1` extends the operator with coefficients `0`. -/
theorem extendsSecondOrderOperator_semigroupGenerator_id (d : ℕ) :
    (semigroupGenerator fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(Fin d → ℝ, ℝ)).ExtendsSecondOrderOperator (fun _ ↦ 0) fun _ ↦ 0 := by
  let hD : smoothCompactSupport (Fin d → ℝ) ≤
      (semigroupGenerator fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(Fin d → ℝ, ℝ)).domain :=
    fun _ _ => ⟨0, by simp⟩
  refine ⟨hD, fun f x => ?_⟩
  have hlim : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ •
      ((ContinuousLinearMap.id ℝ C₀(Fin d → ℝ, ℝ)) (f : C₀(Fin d → ℝ, ℝ)) - (f : C₀(Fin d → ℝ, ℝ))))
      (𝓝[>] 0) (𝓝 0) := by
    simp
  have hzero : (semigroupGenerator fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(Fin d → ℝ, ℝ)) ⟨f, hD f.2⟩ = 0 :=
    tendsto_nhds_unique (hD f.2).choose_spec hlim
  rw [hzero]
  simp [secondOrderOperator]

end Kallenberg.Internal.StochasticEquations
