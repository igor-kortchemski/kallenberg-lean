/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
public import Kallenberg.Internal.StochasticEquations.SolutionKernelMixtures
public import Mathlib.Algebra.Order.WithTop.Untop0
public import Kallenberg.Internal.StochasticEquations.SolutionPathSpace

/-! # The strong Markov property

Used for the statements of `Kallenberg.StochasticEquations.WellPosedness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.StochasticEquations

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

attribute [local instance] pseudoMetrizableSpace_matrix secondCountableTopology_matrix

/-! ### Shifts by an optional time and the associated filtration -/

/-- The path `x` shifted by the finite value of the optional time `τ`, with the shift `0` where
`τ = ⊤`. -/
private noncomputable def shiftedPath {d : ℕ} (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0)
    (x : C(ℝ≥0, Fin d → ℝ)) : C(ℝ≥0, Fin d → ℝ) :=
  ⟨fun t ↦ x (t + (τ x).untopD 0), x.continuous.comp (continuous_id.add continuous_const)⟩

/-- Adding a deterministic time to an optional time of the right-continuous evaluation filtration
gives an optional time. -/
private lemma isStoppingTime_add_rightCont {d : ℕ}
    {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont τ) (t : ℝ≥0) :
    IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont
      (fun x ↦ τ x + (t : WithTop ℝ≥0)) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simpa using hτ
  · have hweak : IsWeaklyOptional (evalFiltration (Fin d → ℝ)) τ :=
      Kallenberg.Internal.Martingale.isWeaklyOptional_iff.2 hτ
    have hst : IsStoppingTime (evalFiltration (Fin d → ℝ))
        (fun x ↦ τ x + (t : WithTop ℝ≥0)) := hweak.isStoppingTime_add ht
    exact fun s ↦ ((evalFiltration (Fin d → ℝ)).le_rightCont s) _ (hst s)

/-- The filtration `𝓗_t = 𝓖⁺_{τ + t}` associated with an optional time `τ` of the right-continuous
evaluation filtration. -/
private noncomputable def shiftedFiltration {d : ℕ} {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont τ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, Fin d → ℝ)) where
  seq t := (isStoppingTime_add_rightCont hτ t).ambientSpace
  mono' s t hst := Kallenberg.Internal.Martingale.ambientSpace_mono
    (isStoppingTime_add_rightCont hτ s) (isStoppingTime_add_rightCont hτ t) <| by
      intro x
      simpa [add_comm] using add_le_add_right (WithTop.coe_le_coe.2 hst) (τ x)
  le' t := fun A hA ↦ hA.1

private lemma shiftedPath_apply {d : ℕ} (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0)
    (x : C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) :
    shiftedPath τ x t = x (t + (τ x).untopD 0) := rfl

/-- The constant optional time `t` has ambient σ-field `𝓖⁺_t`. -/
private lemma ambientSpace_const_eq {d : ℕ} (t : ℝ≥0) :
    (isStoppingTime_const (evalFiltration (Fin d → ℝ)).rightCont t).ambientSpace =
      (evalFiltration (Fin d → ℝ)).rightCont t := by
  obtain ⟨h, hh⟩ := Kallenberg.Internal.Martingale.ambientSpace_const (evalFiltration (Fin d → ℝ)).rightCont t
  rw [Subsingleton.elim (isStoppingTime_const (evalFiltration (Fin d → ℝ)).rightCont t) h]
  exact hh

/-- The shifted path is adapted to the filtration `𝓗_t = 𝓖⁺_{τ + t}`. -/
private lemma adapted_shiftedPath {d : ℕ} {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont τ) :
    Adapted (shiftedFiltration hτ) fun (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) ↦ shiftedPath τ x t := by
  intro t
  let ρ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0 := fun x ↦ τ x + (t : WithTop ℝ≥0)
  have hρ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont ρ :=
    isStoppingTime_add_rightCont hτ t
  change Measurable[(isStoppingTime_add_rightCont hτ t).ambientSpace]
    fun x : C(ℝ≥0, Fin d → ℝ) ↦ x (t + (τ x).untopD 0)
  have hle_const : (isStoppingTime_const (evalFiltration (Fin d → ℝ)).rightCont t).ambientSpace ≤
      hρ.ambientSpace := by
    refine Kallenberg.Internal.Martingale.ambientSpace_mono (isStoppingTime_const _ t) hρ fun x ↦ ?_
    change (t : WithTop ℝ≥0) ≤ τ x + (t : WithTop ℝ≥0)
    cases hτx : τ x with
    | top =>
        rw [WithTop.top_add]
        exact le_top
    | coe r =>
        norm_cast
        exact le_add_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ r)
  have h𝒢t_le : (evalFiltration (Fin d → ℝ)).rightCont t ≤ hρ.ambientSpace := by
    rw [← ambientSpace_const_eq (d := d) t]
    exact hle_const
  have hxt : Measurable[hρ.ambientSpace] fun x : C(ℝ≥0, Fin d → ℝ) ↦ x t :=
    ((measurable_eval_evalFiltration (d := d) t).mono
      ((evalFiltration (Fin d → ℝ)).le_rightCont t) le_rfl).mono h𝒢t_le le_rfl
  have hstop : Measurable[hρ.ambientSpace]
      (fun x : C(ℝ≥0, Fin d → ℝ) ↦
        stoppedValue (fun (s : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) ↦ x s) ρ x) :=
    (measurable_stoppedValue (isStronglyProgressive_eval_rightCont (E := Fin d → ℝ)) hρ).mono
      (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hρ) le_rfl
  have htop : MeasurableSet[hρ.ambientSpace] {x : C(ℝ≥0, Fin d → ℝ) | ρ x = ⊤} :=
    (Kallenberg.Internal.Martingale.measurable_ambientSpace hρ) (measurableSet_singleton (⊤ : WithTop ℝ≥0))
  have hfun : (fun x : C(ℝ≥0, Fin d → ℝ) ↦ x (t + (τ x).untopD 0)) =
      fun x ↦ if ρ x = ⊤ then x t else
        stoppedValue (fun (s : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) ↦ x s) ρ x := by
    funext x
    by_cases hx : ρ x = ⊤
    · have hτx : τ x = ⊤ := by
        by_contra hne
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
        have hx' : τ x + (t : WithTop ℝ≥0) = ⊤ := by simpa only [ρ] using hx
        rw [← hr] at hx'
        rw [← WithTop.coe_add] at hx'
        exact WithTop.coe_ne_top hx'
      have h1 : t + (τ x).untopD 0 = t := by
        rw [hτx]
        exact add_zero t
      rw [h1, ite_eq_left hx]
    · have hτx : τ x ≠ ⊤ := by
        intro h
        apply hx
        change τ x + (t : WithTop ℝ≥0) = ⊤
        rw [h]
        exact WithTop.top_add _
      have huntop : (ρ x).untopA = (ρ x).untopD 0 := by
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hx
        rw [← hr]
        rw [WithTop.untopA, WithTop.untopD_coe, WithTop.untopD_coe]
      have hadd : (ρ x).untopD 0 = (τ x).untopD 0 + t := by
        change WithTop.untopD 0 (τ x + (t : WithTop ℝ≥0)) =
          WithTop.untopD 0 (τ x) + t
        rw [WithTop.untopD_add (c := 0) hτx
          (WithTop.coe_ne_top : (t : WithTop ℝ≥0) ≠ ⊤), WithTop.untopD_coe]
      rw [ite_eq_right hx]
      simp only [stoppedValue, huntop, hadd]
      rw [add_comm]
  rw [hfun]
  exact Measurable.ite htop hxt hstop

/-! ### Coefficients and martingale functionals along the shifted path -/

private lemma stateFunctional_shiftedPath {d : ℕ} {F : Type*} (g : (Fin d → ℝ) → F)
    (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (s : ℝ≥0) :
    stateFunctional g s (shiftedPath τ x) =
      stateFunctional g (s + (τ x).untopD 0) x := by
  simp [stateFunctional, shiftedPath]

private lemma secondOrderOperator_shiftedPath {d : ℕ}
    (a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : (Fin d → ℝ) → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0)
    (x : C(ℝ≥0, Fin d → ℝ)) (s : ℝ≥0) :
    secondOrderOperator (stateFunctional a s (shiftedPath τ x))
      (stateFunctional b s (shiftedPath τ x)) f (shiftedPath τ x s) =
      secondOrderOperator (stateFunctional a (s + (τ x).untopD 0) x)
        (stateFunctional b (s + (τ x).untopD 0) x) f (x (s + (τ x).untopD 0)) := rfl

/-- Splitting the second-order integrand along a shifted path, with the clock integrands. -/
private lemma integral_secondOrderOperator_shiftedPath {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ} {x : C(ℝ≥0, Fin d → ℝ)}
    (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0) (r : ℝ≥0) :
    ∫ u in Set.Ioc 0 r,
        secondOrderOperator (stateFunctional a u (shiftedPath τ x))
          (stateFunctional b u (shiftedPath τ x)) f (shiftedPath τ x u) ∂lebesgueNNReal =
      ∫ u in Set.Ioc ((τ x).untopD 0) ((τ x).untopD 0 + r),
        secondOrderOperator (stateFunctional a u x) (stateFunctional b u x) f (x u) ∂lebesgueNNReal := by
  set s : ℝ≥0 := (τ x).untopD 0
  have hA : (fun u : ℝ≥0 => secondOrderOperator (stateFunctional a u (shiftedPath τ x))
      (stateFunctional b u (shiftedPath τ x)) f (shiftedPath τ x u)) =
      fun u : ℝ≥0 => secondOrderOperator (stateFunctional a (s + u) x)
        (stateFunctional b (s + u) x) f (x (s + u)) := by
    funext u
    rw [secondOrderOperator_shiftedPath]
    simp [s, add_comm]
  rw [hA]
  have h := integral_lebesgueNNReal_Ioc_add
    (F := fun u : ℝ≥0 => secondOrderOperator (stateFunctional a u x)
      (stateFunctional b u x) f (x u)) s 0 r
  simpa [s, add_zero] using h.symm

private lemma martingaleProblemProcess_shiftedPath {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional (stateFunctional a))
    (hb : IsProgressiveFunctional (stateFunctional b))
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    {x : C(ℝ≥0, Fin d → ℝ)}
    (hx : ∀ t, coefficientClock (stateFunctional a) (stateFunctional b) t x < ∞)
    (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0) (r : ℝ≥0) :
    martingaleProblemProcess (stateFunctional a) (stateFunctional b) f r (shiftedPath τ x) =
      martingaleProblemProcess (stateFunctional a) (stateFunctional b) f
          ((τ x).untopD 0 + r) x -
        martingaleProblemProcess (stateFunctional a) (stateFunctional b) f
          ((τ x).untopD 0) x := by
  set s : ℝ≥0 := (τ x).untopD 0
  let A : ℝ≥0 → ℝ := fun u => secondOrderOperator (stateFunctional a u x)
    (stateFunctional b u x) f (x u)
  have hYr : (shiftedPath τ x) r = x (s + r) := by
    simp [s, shiftedPath_apply, add_comm]
  have hY0 : (shiftedPath τ x) 0 = x s := by
    simp [s, shiftedPath_apply]
  have hint := integral_secondOrderOperator_shiftedPath (a := a) (b := b) (f := f) (x := x) τ r
  have hIntTot : IntegrableOn A (Set.Ioc 0 (s + r)) lebesgueNNReal :=
    integrableOn_secondOrderOperator ha hb hf hc (hx (s + r))
  have hsub : Set.Ioc 0 s ⊆ Set.Ioc 0 (s + r) :=
    Set.Ioc_subset_Ioc_right (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ r))
  have hdiff : Set.Ioc 0 (s + r) \ Set.Ioc 0 s = Set.Ioc s (s + r) := by
    ext u
    simp only [Set.mem_sdiff, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨hu0, hu2⟩, hnot⟩
      refine ⟨?_, hu2⟩
      by_contra hsu
      exact hnot ⟨hu0, le_of_not_gt hsu⟩
    · rintro ⟨hu1, hu2⟩
      refine ⟨⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hu1, hu2⟩, ?_⟩
      intro h
      exact not_lt_of_ge h.2 hu1
  have hsplit : ∫ u in Set.Ioc 0 (s + r), A u ∂lebesgueNNReal =
      ∫ u in Set.Ioc 0 s, A u ∂lebesgueNNReal +
        ∫ u in Set.Ioc s (s + r), A u ∂lebesgueNNReal := by
    have hsd := setIntegral_sdiff (μ := lebesgueNNReal) (f := A) measurableSet_Ioc hIntTot hsub
    rw [hdiff] at hsd
    linarith
  have hint' : ∫ u in Set.Ioc 0 r,
      secondOrderOperator (stateFunctional a u (shiftedPath τ x))
        (stateFunctional b u (shiftedPath τ x)) f (shiftedPath τ x u) ∂lebesgueNNReal =
      ∫ u in Set.Ioc s (s + r), A u ∂lebesgueNNReal := by
    simpa [s, A] using hint
  have hM : martingaleProblemProcess (stateFunctional a) (stateFunctional b) f (s + r) x -
        martingaleProblemProcess (stateFunctional a) (stateFunctional b) f s x =
      f (x (s + r)) - f (x s) - ∫ u in Set.Ioc s (s + r), A u ∂lebesgueNNReal := by
    have h1 : martingaleProblemProcess (stateFunctional a) (stateFunctional b) f (s + r) x =
        f (x (s + r)) - f (x 0) - ∫ u in Set.Ioc 0 (s + r), A u ∂lebesgueNNReal := by
      unfold martingaleProblemProcess
      rfl
    have h2 : martingaleProblemProcess (stateFunctional a) (stateFunctional b) f s x =
        f (x s) - f (x 0) - ∫ u in Set.Ioc 0 s, A u ∂lebesgueNNReal := by
      unfold martingaleProblemProcess
      rfl
    rw [h1, h2, hsplit]
    ring
  have hL : martingaleProblemProcess (stateFunctional a) (stateFunctional b) f r
        (shiftedPath τ x) =
      f (x (s + r)) - f (x s) - ∫ u in Set.Ioc s (s + r), A u ∂lebesgueNNReal := by
    unfold martingaleProblemProcess
    rw [hYr, hY0, hint']
  rw [hL, hM]

/-- The clock of the shifted path is the clock of the original path integrated over the shifted
interval. -/
private lemma coefficientClock_shiftedPath {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) :
    coefficientClock (stateFunctional a) (stateFunctional b) t (shiftedPath τ x) =
      ∫⁻ u in Set.Ioc ((τ x).untopD 0) ((τ x).untopD 0 + t),
        (∑ i, ∑ j, ‖stateFunctional a u x i j‖ₑ + ∑ i, ‖stateFunctional b u x i‖ₑ)
          ∂lebesgueNNReal := by
  set s : ℝ≥0 := (τ x).untopD 0
  let F : ℝ≥0 → ℝ≥0∞ := fun u =>
    (∑ i, ∑ j, ‖stateFunctional a u x i j‖ₑ + ∑ i, ‖stateFunctional b u x i‖ₑ)
  have hA : (fun u : ℝ≥0 => (∑ i, ∑ j, ‖stateFunctional a u (shiftedPath τ x) i j‖ₑ +
      ∑ i, ‖stateFunctional b u (shiftedPath τ x) i‖ₑ)) =
      fun u : ℝ≥0 => F (s + u) := by
    funext u
    simp only [F, stateFunctional_shiftedPath, s]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_comm]
  rw [coefficientClock, hA]
  have h := lintegral_lebesgueNNReal_Ioc_add F s 0 t
  simpa [s, add_zero] using h.symm

/-! ### Mixtures and conditioning -/

/-- Uniqueness for the Dirac initial laws gives uniqueness for every mixture of the kernel of
solutions. -/
theorem isUniqueLocalMartingaleProblemLaw_bind_stateFunctional {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}
    (ha : Measurable a) (hb : Measurable b)
    (hκ : ∀ x, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac x) (κ x)) (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν] :
    IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b) ν (ν.bind κ) := by
  have hwell : ∀ x, IsWellPosed (stateFunctional a) (stateFunctional b) (Measure.dirac x) :=
    fun x ↦ ⟨κ x, hκ x⟩
  obtain ⟨κ', hκ', hmix⟩ := exists_kernel_isUniqueLocalMartingaleProblemLaw
    (isProgressiveFunctional_stateFunctional ha.stronglyMeasurable)
    (isProgressiveFunctional_stateFunctional hb.stronglyMeasurable) hwell
  have heq : κ' = κ := by
    ext x A hA
    have hx : κ' x = κ x := (hκ x).eq_of_isLocalMartingaleProblemLaw (κ' x)
      (hκ' x).isLocalMartingaleProblemLaw (hκ' x).map_eval_zero
    rw [hx]
  rw [← heq]
  exact hmix ν inferInstance

/-- Integration over a set for elementary conditioning on a measurable event. -/
private lemma setIntegral_cond {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    {B C : Set Ω} (hC : MeasurableSet C) (f : Ω → ℝ) :
    ∫ x in C, f x ∂(ProbabilityTheory.cond P B) =
      (P B).toReal⁻¹ * ∫ x in C ∩ B, f x ∂P := by
  have hr : (ProbabilityTheory.cond P B).restrict C =
      (P B)⁻¹ • P.restrict (C ∩ B) := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict hC]
  change (∫ x, f x ∂((ProbabilityTheory.cond P B).restrict C)) = _
  rw [hr, integral_smul_measure, ENNReal.toReal_inv]
  rfl

/-! ### Delayed original clock times -/

/-- The delay after `τ` before the original clock reaches level `n`; it is infinite when `τ` is. -/
private noncomputable def delayedClockTime {d : ℕ}
    (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0) (n : ℕ)
    (x : C(ℝ≥0, Fin d → ℝ)) : WithTop ℝ≥0 :=
  if τ x = ⊤ then ⊤ else clockTime a b n x - τ x

/-- The delayed original clock times are optional for the filtration shifted by `τ`. -/
private lemma isStoppingTime_delayedClockTime {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont τ) (n : ℕ) :
    IsStoppingTime (shiftedFiltration hτ) (delayedClockTime a b τ n) := by
  intro t
  let ρ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0 := fun x ↦ τ x + (t : WithTop ℝ≥0)
  have hρ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont ρ :=
    isStoppingTime_add_rightCont hτ t
  have hclock : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont (clockTime a b n) :=
    fun s ↦ (evalFiltration (Fin d → ℝ)).le_rightCont s _ (isStoppingTime_clockTime ha hb n s)
  change MeasurableSet[hρ.ambientSpace] {x | delayedClockTime a b τ n x ≤ (t : WithTop ℝ≥0)}
  have hset : {x | delayedClockTime a b τ n x ≤ (t : WithTop ℝ≥0)} =
      {x | clockTime a b n x ≤ ρ x} ∩ {x | ρ x ≠ ⊤} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    by_cases hx : τ x = ⊤
    · have hρx : ρ x = ⊤ := by
        change τ x + (t : WithTop ℝ≥0) = ⊤
        rw [hx, WithTop.top_add]
      simpa [delayedClockTime, hx, hρx] using (WithTop.not_top_le_coe t)
    · have hρx : ρ x ≠ ⊤ := by
        simp only [ρ, ne_eq, WithTop.add_eq_top, WithTop.coe_ne_top, or_false]
        exact hx
      simp only [delayedClockTime, hx, ite_false]
      constructor
      · intro h
        exact ⟨tsub_le_iff_left.1 h, hρx⟩
      · intro h
        exact tsub_le_iff_left.2 h.1
  rw [hset]
  refine MeasurableSet.inter
    (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hρ _
      (hclock.measurableSet_stopping_time_le hρ)) ?_
  exact ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage
    (Kallenberg.Internal.Martingale.measurable_ambientSpace hρ)).compl

/-- The delayed original clock times are nondecreasing. -/
private lemma delayedClockTime_mono {d : ℕ}
    (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) :
    Monotone fun n ↦ delayedClockTime a b τ n x := by
  intro k n hkn
  by_cases hx : τ x = ⊤
  · simp [delayedClockTime, hx]
  · simp only [delayedClockTime, hx, ite_false]
    exact tsub_le_tsub_right (clockTime_mono x hkn) (τ x)

/-- On paths with finite clock and finite `τ`, the delayed original clock times tend to infinity. -/
private lemma tendsto_delayedClockTime {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)}
    (hτx : τ x ≠ ⊤) (hx : ∀ t, coefficientClock a b t x < ∞) :
    Tendsto (fun n ↦ delayedClockTime a b τ n x) atTop (𝓝 ⊤) := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hτx
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ absurd hc not_top_lt⟩
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 hc.ne
  have hlim := (tendsto_clockTime hx).eventually
    (Ioi_mem_nhds (WithTop.coe_lt_top (r + s)))
  filter_upwards [hlim] with n hn
  rw [delayedClockTime, ite_eq_right hτx, lt_tsub_iff_right]
  rw [← hs, ← WithTop.coe_add]
  exact hn

/-- Evaluating a stopped process at a time no larger than its stopping time. -/
private lemma stoppedValue_stoppedProcess_of_le {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (c ρ : Ω → WithTop ℝ≥0) (x : Ω) (hρ : ρ x ≤ c x) (hρfin : ρ x ≠ ⊤) :
    stoppedValue (stoppedProcess M c) ρ x = M (ρ x).untopA x := by
  change M (min (((ρ x).untopA : ℝ≥0) : WithTop ℝ≥0) (c x)).untopA x = M (ρ x).untopA x
  rw [Kallenberg.Internal.StochasticCalculus.coe_untopA_withTop hρfin, min_eq_left hρ]

/-- The shifted martingale functional stopped at a delayed original clock time. -/
private noncomputable def stoppedShiftedProcess {d : ℕ}
    (a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : (Fin d → ℝ) → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0)
    (n : ℕ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) : ℝ :=
  stoppedProcess
    (fun t y ↦ martingaleProblemProcess (stateFunctional a) (stateFunctional b) f t (shiftedPath τ y))
    (delayedClockTime (stateFunctional a) (stateFunctional b) τ n) t x

/-- The corresponding increment of the original martingale functional stopped at the original clock
time. -/
private noncomputable def stoppedOriginalIncrement {d : ℕ}
    (a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : (Fin d → ℝ) → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0)
    (n : ℕ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) : ℝ :=
  stoppedValue
      (stoppedProcess (martingaleProblemProcess (stateFunctional a) (stateFunctional b) f)
        (clockTime (stateFunctional a) (stateFunctional b) n))
      (fun x ↦ min (τ x + (t : WithTop ℝ≥0))
        (clockTime (stateFunctional a) (stateFunctional b) n x)) x -
    stoppedValue
      (stoppedProcess (martingaleProblemProcess (stateFunctional a) (stateFunctional b) f)
        (clockTime (stateFunctional a) (stateFunctional b) n))
      (fun x ↦ min (τ x) (clockTime (stateFunctional a) (stateFunctional b) n x)) x

/-- If the original clock has already fired by `τ`, the delayed stopped shifted process vanishes. -/
private lemma stoppedShiftedProcess_eq_zero_of_clock_le {d : ℕ}
    (a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : (Fin d → ℝ) → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0)
    (n : ℕ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (hτx : τ x ≠ ⊤)
    (hle : clockTime (stateFunctional a) (stateFunctional b) n x ≤ τ x) :
    stoppedShiftedProcess a b f τ n t x = 0 := by
  have hdelay : delayedClockTime (stateFunctional a) (stateFunctional b) τ n x = 0 := by
    simp only [delayedClockTime, hτx, ite_false]
    exact tsub_eq_zero_of_le hle
  unfold stoppedShiftedProcess
  conv_lhs => rw [stoppedProcess]
  rw [hdelay, min_eq_right (zero_le : (0 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0))]
  exact martingaleProblemProcess_zero f (shiftedPath τ x)

/-- If the original clock has already fired by `τ`, the corresponding original stopped increment
vanishes. -/
private lemma stoppedOriginalIncrement_eq_zero_of_clock_le {d : ℕ}
    (a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : (Fin d → ℝ) → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0)
    (n : ℕ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (hτx : τ x ≠ ⊤)
    (hle : clockTime (stateFunctional a) (stateFunctional b) n x ≤ τ x) :
    stoppedOriginalIncrement a b f τ n t x = 0 := by
  have hτtfin : τ x + (t : WithTop ℝ≥0) ≠ ⊤ := by
    simpa only [ne_eq, WithTop.add_eq_top, WithTop.coe_ne_top, or_false] using hτx
  have hfin : min (τ x + (t : WithTop ℝ≥0))
      (clockTime (stateFunctional a) (stateFunctional b) n x) ≠ ⊤ :=
    ne_top_of_le_ne_top hτtfin (min_le_left _ _)
  have hfin0 : min (τ x) (clockTime (stateFunctional a) (stateFunctional b) n x) ≠ ⊤ :=
    ne_top_of_le_ne_top hτx (min_le_left _ _)
  unfold stoppedOriginalIncrement
  rw [stoppedValue_stoppedProcess_of_le _ _ _ x (min_le_right _ _) hfin,
    stoppedValue_stoppedProcess_of_le _ _ _ x (min_le_right _ _) hfin0,
    min_eq_right (hle.trans (le_add_of_nonneg_right (zero_le : (0 : WithTop ℝ≥0) ≤ t))),
    min_eq_right hle, sub_self]

/-- Optional-time arithmetic for the delay until an original clock fires. -/
private lemma untopD_add_min_tsub {τ c : WithTop ℝ≥0} (hτ : τ ≠ ⊤) (hτc : τ ≤ c) (t : ℝ≥0) :
    τ.untopD 0 + (min (t : WithTop ℝ≥0) (c - τ)).untopA =
      (min (τ + (t : WithTop ℝ≥0)) c).untopA := by
  let u := min (t : WithTop ℝ≥0) (c - τ)
  let ρt := min (τ + (t : WithTop ℝ≥0)) c
  have hτtfin : τ + (t : WithTop ℝ≥0) ≠ ⊤ := by
    simpa only [ne_eq, WithTop.add_eq_top, WithTop.coe_ne_top, or_false] using hτ
  have hρtfin : ρt ≠ ⊤ := ne_top_of_le_ne_top hτtfin (min_le_left _ _)
  have hufin : u ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have htime : τ + u = ρt := by
    simp only [u, ρt, add_min, add_tsub_cancel_of_le hτc]
  have hτcoe : ((τ.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = τ := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hτ
    rw [← hs]
    rfl
  apply WithTop.coe_injective
  rw [WithTop.coe_add, hτcoe, Kallenberg.Internal.StochasticCalculus.coe_untopA_withTop hufin,
    Kallenberg.Internal.StochasticCalculus.coe_untopA_withTop hρtfin]
  exact htime

/-- Before the original clock fires, the delayed stopped shifted process is just the shifted
functional at the truncated delay. -/
private lemma stoppedShiftedProcess_eq_of_ne_top {d : ℕ}
    (a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : (Fin d → ℝ) → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0)
    (n : ℕ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (hτx : τ x ≠ ⊤) :
    stoppedShiftedProcess a b f τ n t x =
      martingaleProblemProcess (stateFunctional a) (stateFunctional b) f
        (min (t : WithTop ℝ≥0)
          (clockTime (stateFunctional a) (stateFunctional b) n x - τ x)).untopA (shiftedPath τ x) := by
  have hdelay : delayedClockTime (stateFunctional a) (stateFunctional b) τ n x =
      clockTime (stateFunctional a) (stateFunctional b) n x - τ x := by
    simp [delayedClockTime, hτx]
  unfold stoppedShiftedProcess
  conv_lhs => rw [stoppedProcess]
  rw [hdelay]

/-- Before the original clock fires, the original stopped increment is the increment up to the later
of `τ + t` and the clock time. -/
private lemma stoppedOriginalIncrement_eq_sub_of_le_clock {d : ℕ}
    (a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : (Fin d → ℝ) → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0)
    (n : ℕ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (hτx : τ x ≠ ⊤)
    (hτc : τ x ≤ clockTime (stateFunctional a) (stateFunctional b) n x) :
    stoppedOriginalIncrement a b f τ n t x =
      martingaleProblemProcess (stateFunctional a) (stateFunctional b) f
          (min (τ x + (t : WithTop ℝ≥0))
            (clockTime (stateFunctional a) (stateFunctional b) n x)).untopA x -
        martingaleProblemProcess (stateFunctional a) (stateFunctional b) f ((τ x).untopD 0) x := by
  have hτtfin : τ x + (t : WithTop ℝ≥0) ≠ ⊤ := by
    simpa only [ne_eq, WithTop.add_eq_top, WithTop.coe_ne_top, or_false] using hτx
  have hfin : min (τ x + (t : WithTop ℝ≥0))
      (clockTime (stateFunctional a) (stateFunctional b) n x) ≠ ⊤ :=
    ne_top_of_le_ne_top hτtfin (min_le_left _ _)
  have hfin0 : min (τ x) (clockTime (stateFunctional a) (stateFunctional b) n x) ≠ ⊤ :=
    ne_top_of_le_ne_top hτx (min_le_left _ _)
  have hτAD : (τ x).untopD 0 = (τ x).untopA := by
    apply WithTop.coe_injective
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hτx
    rw [← hs]
    rfl
  unfold stoppedOriginalIncrement
  rw [stoppedValue_stoppedProcess_of_le _ _ _ x (min_le_right _ _) hfin,
    stoppedValue_stoppedProcess_of_le _ _ _ x (min_le_right _ _) hfin0,
    min_eq_left hτc, hτAD]

/-- The stopped shifted increment when the original clock fires after time `τ`. -/
private lemma stoppedProcess_shiftedPath_eq_sub_stoppedValue_of_le_clock {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional (stateFunctional a))
    (hb : IsProgressiveFunctional (stateFunctional b))
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)}
    (hτx : τ x ≠ ⊤) (hx : ∀ t, coefficientClock (stateFunctional a) (stateFunctional b) t x < ∞)
    (n : ℕ) (t : ℝ≥0) (hτc : τ x ≤ clockTime (stateFunctional a) (stateFunctional b) n x) :
    stoppedShiftedProcess a b f τ n t x = stoppedOriginalIncrement a b f τ n t x := by
  rw [stoppedShiftedProcess_eq_of_ne_top a b f τ n t x hτx,
    stoppedOriginalIncrement_eq_sub_of_le_clock a b f τ n t x hτx hτc,
    martingaleProblemProcess_shiftedPath ha hb hf hc hx, untopD_add_min_tsub hτx hτc t]

/-- A shifted martingale functional stopped at a delayed original clock time is the increment of the
original stopped functional at the two corresponding optional times. -/
private lemma stoppedProcess_shiftedPath_eq_sub_stoppedValue {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional (stateFunctional a))
    (hb : IsProgressiveFunctional (stateFunctional b))
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)}
    (hτx : τ x ≠ ⊤) (hx : ∀ t, coefficientClock (stateFunctional a) (stateFunctional b) t x < ∞)
    (n : ℕ) (t : ℝ≥0) :
    stoppedShiftedProcess a b f τ n t x = stoppedOriginalIncrement a b f τ n t x := by
  by_cases hle : clockTime (stateFunctional a) (stateFunctional b) n x ≤ τ x
  · rw [stoppedShiftedProcess_eq_zero_of_clock_le a b f τ n t x hτx hle,
      stoppedOriginalIncrement_eq_zero_of_clock_le a b f τ n t x hτx hle]
  · exact stoppedProcess_shiftedPath_eq_sub_stoppedValue_of_le_clock ha hb hf hc hτx hx n t
      (le_of_not_ge hle)

/-- Evaluating a stopped process at a finite optional time. -/
private lemma stoppedValue_stoppedProcess_apply {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (c ρ : Ω → WithTop ℝ≥0) (x : Ω) (hρfin : ρ x ≠ ⊤) :
    stoppedValue (stoppedProcess M c) ρ x = M (min (ρ x) (c x)).untopA x := by
  change M (min (((ρ x).untopA : ℝ≥0) : WithTop ℝ≥0) (c x)).untopA x =
    M (min (ρ x) (c x)).untopA x
  rw [Kallenberg.Internal.StochasticCalculus.coe_untopA_withTop hρfin]

/-- The original stopped increment written using the unclipped optional times `τ + t` and `τ`. -/
private lemma stoppedOriginalIncrement_eq_stoppedValue_sub {d : ℕ}
    (a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : (Fin d → ℝ) → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0)
    (n : ℕ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (hτx : τ x ≠ ⊤) :
    stoppedOriginalIncrement a b f τ n t x =
      stoppedValue
          (stoppedProcess (martingaleProblemProcess (stateFunctional a) (stateFunctional b) f)
            (clockTime (stateFunctional a) (stateFunctional b) n))
          (fun x ↦ τ x + (t : WithTop ℝ≥0)) x -
        stoppedValue
          (stoppedProcess (martingaleProblemProcess (stateFunctional a) (stateFunctional b) f)
            (clockTime (stateFunctional a) (stateFunctional b) n)) τ x := by
  have hτtfin : τ x + (t : WithTop ℝ≥0) ≠ ⊤ := by
    simpa only [ne_eq, WithTop.add_eq_top, WithTop.coe_ne_top, or_false] using hτx
  have hfin : min (τ x + (t : WithTop ℝ≥0))
      (clockTime (stateFunctional a) (stateFunctional b) n x) ≠ ⊤ :=
    ne_top_of_le_ne_top hτtfin (min_le_left _ _)
  have hfin0 : min (τ x) (clockTime (stateFunctional a) (stateFunctional b) n x) ≠ ⊤ :=
    ne_top_of_le_ne_top hτx (min_le_left _ _)
  unfold stoppedOriginalIncrement
  apply congrArg₂ (· - ·)
  · rw [stoppedValue_stoppedProcess_of_le _ _ _ x (min_le_right _ _) hfin,
      stoppedValue_stoppedProcess_apply _ _ (fun x ↦ τ x + (t : WithTop ℝ≥0)) x hτtfin]
  · rw [stoppedValue_stoppedProcess_of_le _ _ _ x (min_le_right _ _) hfin0,
      stoppedValue_stoppedProcess_apply _ _ τ x hτx]

/-! ### The shifted local martingale after conditioning -/

set_option maxHeartbeats 400000 in
-- Optional sampling and the conditional set-integral identities are expensive to elaborate.
/-- After conditioning on an event at a finite optional time, each shifted martingale functional is
a local martingale for the stopped-time filtration. -/
private lemma isLocalMartingale_shiftedPath_cond {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional (stateFunctional a))
    (hb : IsProgressiveFunctional (stateFunctional b))
    {P : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure P]
    (hP : IsLocalMartingaleProblemSolution (stateFunctional a) (stateFunctional b) (evalFiltration (Fin d → ℝ)) P id)
    {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont τ)
    {B : Set C(ℝ≥0, Fin d → ℝ)} (hB : MeasurableSet[hτ.ambientSpace] B)
    (hBfin : ∀ x ∈ B, τ x ≠ ⊤) (hPB : P B ≠ 0)
    {f : C₀(Fin d → ℝ, ℝ)} (hf : f ∈ smoothCompactSupport (Fin d → ℝ)) :
    IsLocalMartingale (shiftedFiltration hτ) (ProbabilityTheory.cond P B)
      (fun t x ↦ martingaleProblemProcess (stateFunctional a) (stateFunctional b) f t (shiftedPath τ x)) := by
  let Q := ProbabilityTheory.cond P B
  let H := shiftedFiltration hτ
  let G := evalFiltration (Fin d → ℝ)
  let instShiftedCondProbability : IsProbabilityMeasure Q :=
    ProbabilityTheory.cond_isProbabilityMeasure hPB
  have hf2 : ContDiff ℝ 2 (f : (Fin d → ℝ) → ℝ) := contDiff_two_of_mem_smoothCompactSupport hf
  have hfinP : ∀ᵐ x ∂P, ∀ t, coefficientClock (stateFunctional a) (stateFunctional b) t x < ∞ := by
    simpa only [coefficientClock, id] using hP.lintegral_lt_top
  have hfinQ : ∀ᵐ x ∂Q, τ x ≠ ⊤ ∧ ∀ t, coefficientClock (stateFunctional a) (stateFunctional b) t x < ∞ := by
    filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le hfinP,
      ProbabilityTheory.ae_cond_mem hB.1] with x hx hxB
    exact ⟨hBfin x hxB, hx⟩
  have had : Adapted H fun t x ↦ shiftedPath τ x t := adapted_shiftedPath hτ
  have hXm : ∀ t, Measurable[H t, evalFiltration (Fin d → ℝ) t] (shiftedPath τ) :=
    measurable_evalFiltration_of_adapted had
  have hMprog : IsStronglyProgressive G (martingaleProblemProcess (stateFunctional a) (stateFunctional b) f) :=
    isStronglyProgressive_martingaleProblemProcess ha hb hf2
  have hMshiftProg : IsStronglyProgressive H
      (fun t x ↦ martingaleProblemProcess (stateFunctional a) (stateFunctional b) f t (shiftedPath τ x)) := by
    intro t
    exact (hMprog t).comp_measurable
      (measurable_fst.prodMk ((hXm t).comp measurable_snd))
  have hσ (n : ℕ) : IsStoppingTime H (delayedClockTime (stateFunctional a) (stateFunctional b) τ n) :=
    isStoppingTime_delayedClockTime ha hb hτ n
  refine ⟨hMshiftProg.stronglyAdapted, fun n ↦ delayedClockTime (stateFunctional a) (stateFunctional b) τ n,
    ⟨⟨hσ, ?_⟩, ?_⟩, ?_⟩
  · filter_upwards [hfinQ] with x hx
    exact tendsto_delayedClockTime hx.1 hx.2
  · exact .of_forall fun x ↦ delayedClockTime_mono (stateFunctional a) (stateFunctional b) τ x
  · intro n
    let N := stoppedProcess (martingaleProblemProcess (stateFunctional a) (stateFunctional b) f) (clockTime (stateFunctional a) (stateFunctional b) n)
    let Z := fun t x ↦ stoppedProcess
      (fun t x ↦ martingaleProblemProcess (stateFunctional a) (stateFunctional b) f t (shiftedPath τ x))
      (delayedClockTime (stateFunctional a) (stateFunctional b) τ n) t x - martingaleProblemProcess (stateFunctional a) (stateFunctional b) f 0 (shiftedPath τ x)
    have hNmart : Martingale N G P := martingale_of_isLocalMartingaleProblemSolution hP hf n
    obtain ⟨K, hK⟩ := exists_abs_stoppedProcess_clockTime_le hf2 hf.2 (stateFunctional a) (stateFunctional b)
    let K0 := K * (n + 1)
    have hNbdd : ∀ᵐ x ∂P, ∀ t, |N t x| ≤ K0 := by
      filter_upwards [hfinP] with x hx t
      exact hK n x hx t
    have hNcont : ∀ᵐ x ∂P, Continuous fun t ↦ N t x := by
      filter_upwards [hfinP] with x hx
      exact Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess
        (continuous_martingaleProblemProcess ha hb hf2 hf.2 hx) (clockTime (stateFunctional a) (stateFunctional b) n)
    have hNprog : IsStronglyProgressive G N :=
      hMprog.stoppedProcess (isStoppingTime_clockTime ha hb n)
    have hNprogRC : IsStronglyProgressive G.rightCont N :=
      isStronglyProgressive_mono_filtration G.le_rightCont hNprog
    have hNmeas (u : ℝ≥0) : Measurable
        (stoppedValue N (fun x ↦ τ x + (u : WithTop ℝ≥0))) := by
      have hρ := isStoppingTime_add_rightCont hτ u
      exact (((measurable_stoppedValue hNprogRC hρ).mono
        (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hρ) le_rfl).mono
        (fun A hA ↦ hA.1) le_rfl)
    have hNint (u : ℝ≥0) : Integrable
        (stoppedValue N (fun x ↦ τ x + (u : WithTop ℝ≥0))) P := by
      refine Integrable.of_bound (hNmeas u).aestronglyMeasurable K0 ?_
      filter_upwards [hNbdd] with x hx
      simpa only [Real.norm_eq_abs, stoppedValue] using hx ((τ x + (u : WithTop ℝ≥0)).untopA)
    have hNintτ : Integrable (stoppedValue N τ) P := by
      simpa using hNint 0
    have hZeqP (t : ℝ≥0) : ∀ᵐ x ∂P, x ∈ B → Z t x =
        stoppedValue N (fun x ↦ τ x + (t : WithTop ℝ≥0)) x - stoppedValue N τ x := by
      filter_upwards [hfinP] with x hx hxB
      have hpath := stoppedProcess_shiftedPath_eq_sub_stoppedValue ha hb hf2 hf.2
        (hBfin x hxB) hx n t
      have hval := stoppedOriginalIncrement_eq_stoppedValue_sub a b f τ n t x (hBfin x hxB)
      exact (by simpa only [Z, stoppedShiftedProcess, martingaleProblemProcess_zero, sub_zero] using
        hpath.trans hval)
    have hZeqQ (t : ℝ≥0) : ∀ᵐ x ∂Q, Z t x =
        stoppedValue N (fun x ↦ τ x + (t : WithTop ℝ≥0)) x - stoppedValue N τ x := by
      filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le (hZeqP t),
        ProbabilityTheory.ae_cond_mem hB.1] with x hx hxB
      exact hx hxB
    have hZstrong : StronglyAdapted H Z := by
      intro t
      exact (hMshiftProg.stronglyAdapted_stoppedProcess (hσ n) t).sub
        ((hMshiftProg.stronglyAdapted 0).mono (H.mono zero_le))
    have hZint (t : ℝ≥0) : Integrable (Z t) Q := by
      refine Integrable.of_bound ((hZstrong t).mono (H.le t)).aestronglyMeasurable
        (2 * K0) ?_
      filter_upwards [hZeqQ t, ProbabilityTheory.cond_absolutelyContinuous.ae_le hNbdd] with x heq hx
      have h1 : |stoppedValue N (fun x ↦ τ x + (t : WithTop ℝ≥0)) x| ≤ K0 := by
        simpa only [stoppedValue] using hx ((τ x + (t : WithTop ℝ≥0)).untopA)
      have h2 : |stoppedValue N τ x| ≤ K0 := by
        simpa only [stoppedValue] using hx ((τ x).untopA)
      rw [heq]
      calc
        ‖stoppedValue N (fun x ↦ τ x + (t : WithTop ℝ≥0)) x - stoppedValue N τ x‖ ≤
            ‖stoppedValue N (fun x ↦ τ x + (t : WithTop ℝ≥0)) x‖ + ‖stoppedValue N τ x‖ :=
          norm_sub_le _ _
        _ ≤ K0 + K0 := add_le_add (by simpa only [Real.norm_eq_abs] using h1)
          (by simpa only [Real.norm_eq_abs] using h2)
        _ = 2 * K0 := by ring
    refine ⟨hZstrong, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (H.le s)
      (hZint t) (fun C _ _ ↦ (hZint s).integrableOn) (fun C hC _ ↦ ?_)
      (hZstrong s).aestronglyMeasurable).symm⟩
    have hρs : IsStoppingTime G.rightCont (fun x ↦ τ x + (s : WithTop ℝ≥0)) :=
      isStoppingTime_add_rightCont hτ s
    have hρt : IsStoppingTime G.rightCont (fun x ↦ τ x + (t : WithTop ℝ≥0)) :=
      isStoppingTime_add_rightCont hτ t
    have hτle : ∀ x, τ x ≤ τ x + (s : WithTop ℝ≥0) := fun x ↦
      le_add_of_nonneg_right (zero_le : (0 : WithTop ℝ≥0) ≤ s)
    have hCB : MeasurableSet[hρs.ambientSpace] (C ∩ B) := by
      apply MeasurableSet.inter hC
      exact Kallenberg.Internal.Martingale.ambientSpace_mono hτ hρs hτle B hB
    have hst' : ∀ᵐ x ∂P, τ x + (s : WithTop ℝ≥0) ≤ τ x + (t : WithTop ℝ≥0) :=
      .of_forall fun x ↦ by
        simpa only [add_comm] using add_le_add_left (WithTop.coe_le_coe.2 hst) (τ x)
    have hfin : ∀ᵐ x ∂P, x ∈ C ∩ B → τ x + (t : WithTop ℝ≥0) < ⊤ := by
      filter_upwards [] with x hx
      apply lt_top_iff_ne_top.2
      simpa only [ne_eq, WithTop.add_eq_top, WithTop.coe_ne_top, or_false] using hBfin x hx.2
    have hint := setIntegral_stoppedValue_eq hNmart hNbdd hNcont hρs hρt hst' hCB hfin
    have hCamb : MeasurableSet C := H.le s C hC
    rw [setIntegral_cond P hCamb, setIntegral_cond P hCamb]
    rw [setIntegral_congr_ae hCB.1 ((hZeqP t).mono fun x hx hxC ↦ hx hxC.2),
      setIntegral_congr_ae hCB.1 ((hZeqP s).mono fun x hx hxC ↦ hx hxC.2)]
    rw [integral_sub (hNint t).integrableOn hNintτ.integrableOn,
      integral_sub (hNint s).integrableOn hNintτ.integrableOn, hint]

/-- The shifted path solves the local martingale problem after conditioning on an event at a finite
optional time. -/
private lemma isLocalMartingaleProblemSolution_shiftedPath_cond {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    {P : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure P]
    (hP : IsLocalMartingaleProblemSolution (stateFunctional a) (stateFunctional b)
      (evalFiltration (Fin d → ℝ)) P id)
    {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont τ)
    {B : Set C(ℝ≥0, Fin d → ℝ)} (hB : MeasurableSet[hτ.ambientSpace] B)
    (hBfin : ∀ x ∈ B, τ x ≠ ⊤) (hPB : P B ≠ 0) :
    IsLocalMartingaleProblemSolution (stateFunctional a) (stateFunctional b) (shiftedFiltration hτ)
      (ProbabilityTheory.cond P B) (shiftedPath τ) := by
  let Q := ProbabilityTheory.cond P B
  let instSolutionCondProbability : IsProbabilityMeasure Q :=
    ProbabilityTheory.cond_isProbabilityMeasure hPB
  have ha' := isProgressiveFunctional_stateFunctional ha.stronglyMeasurable
  have hb' := isProgressiveFunctional_stateFunctional hb.stronglyMeasurable
  have hfinP : ∀ᵐ x ∂P, ∀ t, coefficientClock (stateFunctional a) (stateFunctional b) t x < ∞ := by
    simpa only [coefficientClock, id] using hP.lintegral_lt_top
  have hfinQ : ∀ᵐ x ∂Q, τ x ≠ ⊤ ∧ ∀ t, coefficientClock (stateFunctional a) (stateFunctional b) t x < ∞ := by
    filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le hfinP,
      ProbabilityTheory.ae_cond_mem hB.1] with x hx hxB
    exact ⟨hBfin x hxB, hx⟩
  refine ⟨ha', hb', adapted_shiftedPath hτ, ?_, fun f hf ↦
    isLocalMartingale_shiftedPath_cond ha' hb' hP hτ hB hBfin hPB hf⟩
  change ∀ᵐ x ∂Q, ∀ t, coefficientClock (stateFunctional a) (stateFunctional b) t (shiftedPath τ x) < ∞
  filter_upwards [hfinQ] with x hx t
  rw [coefficientClock_shiftedPath]
  refine (lintegral_mono_set ?_).trans_lt (hx.2 ((τ x).untopD 0 + t))
  intro u hu
  exact ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ (τ x).untopD 0) hu.1, hu.2⟩

/-- Under elementary conditioning on an event at `τ`, the law of the shifted path is the mixture of
the solution kernel by the conditional law of the path at `τ`. -/
private lemma map_shiftedPath_cond_eq_bind {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)} (ha : Measurable a) (hb : Measurable b)
    (hκ : ∀ x, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac x) (κ x))
    {P : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure P]
    (hP : IsLocalMartingaleProblemSolution (stateFunctional a) (stateFunctional b)
      (evalFiltration (Fin d → ℝ)) P id)
    {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont τ)
    {B : Set C(ℝ≥0, Fin d → ℝ)} (hB : MeasurableSet[hτ.ambientSpace] B)
    (hBfin : ∀ x ∈ B, τ x ≠ ⊤) (hPB : P B ≠ 0) :
    (ProbabilityTheory.cond P B).map (shiftedPath τ) =
      ((ProbabilityTheory.cond P B).map (fun x ↦ x ((τ x).untopD 0))).bind κ := by
  let Q := ProbabilityTheory.cond P B
  let ν := Q.map (fun x ↦ x ((τ x).untopD 0))
  let instLawCondProbability : IsProbabilityMeasure Q :=
    ProbabilityTheory.cond_isProbabilityMeasure hPB
  have hS := isLocalMartingaleProblemSolution_shiftedPath_cond ha hb hP hτ hB hBfin hPB
  have ha' := isProgressiveFunctional_stateFunctional ha.stronglyMeasurable
  have hb' := isProgressiveFunctional_stateFunctional hb.stronglyMeasurable
  have hR : IsLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b) (Q.map (shiftedPath τ)) :=
    (isLocalMartingaleProblemLaw_iff_exists.{0} (Q := Q.map (shiftedPath τ)) ha' hb').1.2
      ⟨C(ℝ≥0, Fin d → ℝ), inferInstance, Q, shiftedFiltration hτ, shiftedPath τ,
        instLawCondProbability, hS, rfl⟩
  have hzero : (Q.map (shiftedPath τ)).map (fun x ↦ x 0) = ν := by
    rw [Measure.map_map (measurable_eval 0) (measurable_of_adapted_eval (adapted_shiftedPath hτ))]
    congr 1
    funext x
    simp [shiftedPath_apply]
  exact (isUniqueLocalMartingaleProblemLaw_bind_stateFunctional ha hb hκ ν).eq_of_isLocalMartingaleProblemLaw
    (Q.map (shiftedPath τ)) hR hzero

/-- Restricted-measure form of the conditional shifted-path law. -/
private lemma map_restrict_shiftedPath_eq_bind {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)} (ha : Measurable a) (hb : Measurable b)
    (hκ : ∀ x, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac x) (κ x))
    {P : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure P]
    (hP : IsLocalMartingaleProblemSolution (stateFunctional a) (stateFunctional b)
      (evalFiltration (Fin d → ℝ)) P id)
    {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont τ)
    {B : Set C(ℝ≥0, Fin d → ℝ)} (hB : MeasurableSet[hτ.ambientSpace] B)
    (hBfin : ∀ x ∈ B, τ x ≠ ⊤) :
    (P.restrict B).map (shiftedPath τ) =
      ((P.restrict B).map (fun x ↦ x ((τ x).untopD 0))).bind κ := by
  by_cases hPB : P B = 0
  · have hzero : P.restrict B = 0 := Measure.restrict_eq_zero.2 hPB
    rw [hzero]
    simp
  · have h := map_shiftedPath_cond_eq_bind ha hb hκ hP hτ hB hBfin hPB
    have hshift : Measurable (shiftedPath τ) := measurable_of_adapted_eval (adapted_shiftedPath hτ)
    have hX : Measurable fun x : C(ℝ≥0, Fin d → ℝ) ↦ x ((τ x).untopD 0) := by
      have hm := adapted_shiftedPath hτ 0
      have hρ := isStoppingTime_add_rightCont hτ 0
      have hfield : hρ.ambientSpace = hτ.ambientSpace := le_antisymm
        (Kallenberg.Internal.Martingale.ambientSpace_mono hρ hτ fun x ↦ by simp)
        (Kallenberg.Internal.Martingale.ambientSpace_mono hτ hρ fun x ↦ by simp)
      simp only [shiftedPath_apply, zero_add] at hm
      change Measurable[hρ.ambientSpace] (fun x ↦ x ((τ x).untopD 0)) at hm
      rw [hfield] at hm
      exact hm.mono (fun A hA ↦ hA.1) le_rfl
    rw [ProbabilityTheory.cond, Measure.map_smul _ hshift.aemeasurable,
      Measure.map_smul _ hX.aemeasurable, Measure.bind_smul _ _ κ.aemeasurable] at h
    have hscaled := congrArg (fun m : Measure C(ℝ≥0, Fin d → ℝ) ↦ P B • m) h
    simpa only [smul_smul, ENNReal.mul_inv_cancel hPB (measure_ne_top P B), one_smul] using hscaled

/-- The coercion of a continuous path to the product path space. -/
private def pathToFunction {d : ℕ} (x : C(ℝ≥0, Fin d → ℝ)) : ℝ≥0 → Fin d → ℝ := fun t ↦ x t

/-- The coercion to the product path space is measurable. -/
private lemma measurable_pathToFunction {d : ℕ} : Measurable (pathToFunction (d := d)) :=
  measurable_pi_iff.2 fun t ↦ measurable_eval t

/-- Evaluation at the finite value of an optional time is measurable for its stopped σ-field. -/
private lemma measurable_pathAt_untop_ambient {d : ℕ}
    {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont τ) :
    Measurable[hτ.ambientSpace] fun x : C(ℝ≥0, Fin d → ℝ) ↦ x ((τ x).untopD 0) := by
  have hm := adapted_shiftedPath hτ 0
  have hρ := isStoppingTime_add_rightCont hτ 0
  have hfield : hρ.ambientSpace = hτ.ambientSpace := le_antisymm
    (Kallenberg.Internal.Martingale.ambientSpace_mono hρ hτ fun x ↦ by simp)
    (Kallenberg.Internal.Martingale.ambientSpace_mono hτ hρ fun x ↦ by simp)
  simp only [shiftedPath_apply, zero_add] at hm
  change Measurable[hρ.ambientSpace] (fun x ↦ x ((τ x).untopD 0)) at hm
  rwa [hfield] at hm

/-- The shifted continuous path coerced to the product path space is the usual path shift. -/
private lemma pathToFunction_shiftedPath {d : ℕ}
    (τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) :
    pathToFunction (shiftedPath τ x) = shiftPath ((τ x).untopD 0) (fun t ↦ x t) := rfl

set_option maxHeartbeats 400000 in
-- The final conditional-expectation argument expands several kernel and restricted-measure identities.
/-- [kallenberg2021], Theorem 32.11 (i): uniqueness for every Dirac initial law implies the strong
Markov property of the solution kernel. -/
theorem hasStrongMarkovAt_of_isUniqueLocalMartingaleProblemLaw {d : ℕ}
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)} (ha : Measurable a) (hb : Measurable b)
    (hκ : ∀ x, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b) (Measure.dirac x) (κ x))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] {τ : C(ℝ≥0, Fin d → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont τ) :
    HasStrongMarkovAt (fun (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) ↦ x t) (κ.map fun x t ↦ x t) τ hτ.ambientSpace (μ.bind κ) := by
  let P := μ.bind κ
  let e := pathToFunction (d := d)
  let ξ := fun x : C(ℝ≥0, Fin d → ℝ) ↦ x ((τ x).untopD 0)
  let η := fun x : C(ℝ≥0, Fin d → ℝ) ↦ e (shiftedPath τ x)
  let F := {x : C(ℝ≥0, Fin d → ℝ) | τ x ≠ ⊤}
  have hPunique := isUniqueLocalMartingaleProblemLaw_bind_stateFunctional ha hb hκ μ
  let instMainProbability : IsProbabilityMeasure P := hPunique.isLocalMartingaleProblemLaw.isProbabilityMeasure
  let instMainMarkovKernel : IsMarkovKernel κ :=
    ⟨fun x ↦ (hκ x).isLocalMartingaleProblemLaw.isProbabilityMeasure⟩
  have hP := hPunique.isLocalMartingaleProblemLaw.isLocalMartingaleProblemSolution
  have hξG : Measurable[hτ.ambientSpace] ξ := measurable_pathAt_untop_ambient hτ
  have hG : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace C(ℝ≥0, Fin d → ℝ)) :=
    fun A hA ↦ hA.1
  have hξ : Measurable ξ := hξG.mono hG le_rfl
  have hshift : Measurable (shiftedPath τ) := measurable_of_adapted_eval (adapted_shiftedPath hτ)
  have hη : Measurable η := measurable_pathToFunction.comp hshift
  have hFG : MeasurableSet[hτ.ambientSpace] F :=
    ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage
      (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ)).compl
  have hF : MeasurableSet F := hFG.1
  intro σ A hA hσ
  let E := η ⁻¹' A ∩ F
  let g := F.indicator fun x ↦ ((κ.map e) (ξ x)).real A
  have hE : MeasurableSet E := (hη hA).inter hF
  have hgG : StronglyMeasurable[hτ.ambientSpace] g :=
    (((κ.map e).measurable_coe hA).ennreal_toReal.comp hξG).stronglyMeasurable.indicator hFG
  have hgi : Integrable g P := by
    refine Integrable.of_bound (hgG.mono hG).aestronglyMeasurable 1 ?_
    filter_upwards [] with x
    simp only [g]
    by_cases hx : x ∈ F
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    · simp [Set.indicator_of_notMem hx]
  have key : g =ᵐ[P] P[E.indicator (fun _ ↦ (1 : ℝ)) | hτ.ambientSpace] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hG ((integrable_const (1 : ℝ)).indicator hE)
      (fun _ _ _ ↦ hgi.integrableOn) (fun B hB _ ↦ ?_) hgG.aestronglyMeasurable
    let D := B ∩ F
    have hD : MeasurableSet[hτ.ambientSpace] D := hB.inter hFG
    have hDfin : ∀ x ∈ D, τ x ≠ ⊤ := fun x hx ↦ hx.2
    have hmapC := map_restrict_shiftedPath_eq_bind ha hb hκ hP hτ hD hDfin
    have hmap : (P.restrict D).map η = ((P.restrict D).map ξ).bind (κ.map e) := by
      calc
        (P.restrict D).map η = ((P.restrict D).map (shiftedPath τ)).map e := by
          rw [Measure.map_map measurable_pathToFunction hshift]
          rfl
        _ = (((P.restrict D).map ξ).bind κ).map e := congrArg (Measure.map e) hmapC
        _ = ((P.restrict D).map ξ).bind (κ.map e) := by
          rw [Measure.map_bind κ.aemeasurable measurable_pathToFunction.aemeasurable]
          congr 1
          funext z
          exact (Kernel.map_apply κ measurable_pathToFunction z).symm
    have hker : ∫ x in D, ((κ.map e) (ξ x)).real A ∂P =
        (((P.restrict D).map ξ).bind (κ.map e) A).toReal := by
      rw [Measure.bind_apply hA (κ.map e).aemeasurable,
        lintegral_map ((κ.map e).measurable_coe hA) hξ]
      exact integral_toReal (((κ.map e).measurable_coe hA).comp hξ).aemeasurable
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)
    calc
      ∫ x in B, g x ∂P = ∫ x in D, ((κ.map e) (ξ x)).real A ∂P :=
        setIntegral_indicator hF
      _ = (((P.restrict D).map ξ).bind (κ.map e) A).toReal := hker
      _ = ((P.restrict D).map η A).toReal := by rw [hmap]
      _ = P.real (η ⁻¹' A ∩ D) := by
        rw [Measure.map_apply hη hA, Measure.restrict_apply (hη hA)]
        rfl
      _ = P.real (B ∩ E) := by
        congr 1
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, D, E, F]
        tauto
      _ = ∫ x in B, E.indicator (fun _ ↦ (1 : ℝ)) x ∂P := by
        rw [integral_indicator_const (1 : ℝ) hE, measureReal_restrict_apply hE,
          smul_eq_mul, mul_one, Set.inter_comm]
  have hset : {x : C(ℝ≥0, Fin d → ℝ) |
      shiftPath (σ x) (fun t ↦ x t) ∈ A ∧ τ x ≠ ⊤} = E := by
    ext x
    by_cases hx : τ x = ⊤
    · simp [E, F, hx]
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hx
      have hrσ : r = σ x := WithTop.coe_injective (hr.trans (hσ x hx))
      have hσval : σ x = (τ x).untopD 0 := by
        rw [← hr, WithTop.untopD_coe, hrσ]
      change (shiftPath (σ x) (fun t ↦ x t) ∈ A ∧ τ x ≠ ⊤) ↔
        (pathToFunction (shiftedPath τ x) ∈ A ∧ τ x ≠ ⊤)
      rw [pathToFunction_shiftedPath, hσval]
  filter_upwards [key] with x hx hxfin
  have hσval : σ x = (τ x).untopD 0 := by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hxfin
    have hrσ : r = σ x := WithTop.coe_injective (hr.trans (hσ x hxfin))
    rw [← hr, WithTop.untopD_coe, hrσ]
  rw [hset, ← hx]
  change g x = ((κ.map e) (x (σ x))).real A
  have hxF : x ∈ F := hxfin
  simp only [g, Set.indicator_of_mem hxF, ξ, hσval]

end Kallenberg.Internal.StochasticEquations
