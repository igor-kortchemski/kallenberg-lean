/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticEquations.EllipticOperatorChecks
public import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals

/-! # Symmetrization of the diffusion matrix

The martingale problem for the coefficients `(a, b)` depends only on the symmetric part of the
matrix `a`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.StochasticEquations

attribute [local instance] pseudoMetrizableSpace_matrix secondCountableTopology_matrix

/-! ### Symmetrization of the diffusion matrix -/

section Symmetrization

variable {d : ℕ}

/-- The symmetric part `(A + Aᵀ)/2` of a matrix. -/
noncomputable def symmMatrix (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ)⁻¹ • (A + A.transpose)

/-- The entries of the symmetric part of a matrix. -/
theorem symmMatrix_apply (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    symmMatrix A i j = (A i j + A j i) / 2 := by
  simp [symmMatrix, Matrix.add_apply, div_eq_mul_inv, mul_add]
  ring

/-- The symmetric part of a matrix is symmetric. -/
theorem symmMatrix_transpose (A : Matrix (Fin d) (Fin d) ℝ) :
    (symmMatrix A).transpose = symmMatrix A := by
  ext i j
  simp [symmMatrix_apply, add_comm]

/-- The symmetric part of a continuous matrix function is continuous. -/
theorem continuous_symmMatrix {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (ha : Continuous a) :
    Continuous fun x ↦ symmMatrix (a x) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [symmMatrix_apply]
  exact (((continuous_apply j).comp ((continuous_apply i).comp ha)).add
    ((continuous_apply i).comp ((continuous_apply j).comp ha))).div_const 2

/-- The symmetric part of a matrix function with bounded entries has bounded entries. -/
theorem exists_abs_symmMatrix_le {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∃ K : ℝ, ∀ x, ∀ i j, |a x i j| ≤ K) :
    ∃ K : ℝ, ∀ x, ∀ i j, |symmMatrix (a x) i j| ≤ K := by
  obtain ⟨K, hK⟩ := ha
  let K' := max K 0
  refine ⟨K', fun x i j ↦ ?_⟩
  rw [symmMatrix_apply, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h1 : |a x i j + a x j i| ≤ 2 * K' := by
    calc |a x i j + a x j i| ≤ |a x i j| + |a x j i| := abs_add_le _ _
      _ ≤ K' + K' := add_le_add ((hK x i j).trans (le_max_left _ _)) ((hK x j i).trans (le_max_left _ _))
      _ = 2 * K' := by ring
  linarith

end Symmetrization

section SecondOrderOperator

variable {d : ℕ}

private lemma partialDeriv_partialDeriv_comm {f : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f y) (i j : Fin d) :
    partialDeriv i (partialDeriv j f) y = partialDeriv j (partialDeriv i f) y := by
  rw [partialDeriv_partialDeriv_eq_iteratedFDeriv hf i j,
    partialDeriv_partialDeriv_eq_iteratedFDeriv hf j i]
  exact (hf.isSymmSndFDerivAt (by simp)).iteratedFDeriv_cons

/-- On `C²` functions, the second-order operator only sees the symmetric part of the matrix. -/
theorem secondOrderOperator_symmMatrix {a : Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ} (hf : ContDiffAt ℝ 2 f y) :
    secondOrderOperator (symmMatrix a) b f y = secondOrderOperator a b f y := by
  let D : Fin d → Fin d → ℝ := fun i j ↦ partialDeriv i (partialDeriv j f) y
  have hD (i j : Fin d) : D i j = D j i := partialDeriv_partialDeriv_comm hf i j
  have hswap : (∑ i, ∑ j, a j i * D i j) = ∑ i, ∑ j, a i j * D i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hD i j]
  have hsum : (∑ i, ∑ j, symmMatrix a i j * D i j) = ∑ i, ∑ j, a i j * D i j := by
    have hEq : ∀ i j, symmMatrix a i j * D i j =
        (1 / 2 : ℝ) * (a i j * D i j) + (1 / 2 : ℝ) * (a j i * D i j) := by
      intro i j
      rw [symmMatrix_apply]
      ring
    calc (∑ i, ∑ j, symmMatrix a i j * D i j)
        = ∑ i, ∑ j, ((1 / 2 : ℝ) * (a i j * D i j) + (1 / 2 : ℝ) * (a j i * D i j)) := by
          simp_rw [hEq]
      _ = (1 / 2 : ℝ) * (∑ i, ∑ j, a i j * D i j) + (1 / 2 : ℝ) * (∑ i, ∑ j, a j i * D i j) := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i, ∑ j, a i j * D i j := by rw [hswap]; ring
  unfold secondOrderOperator
  rw [hsum]

end SecondOrderOperator

section SymmetrizationMartingale

variable {d : ℕ}

private lemma martingaleProblemProcess_symmMatrix {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) :
    martingaleProblemProcess (stateFunctional fun y ↦ symmMatrix (a y)) (stateFunctional b) f t x =
      martingaleProblemProcess (stateFunctional a) (stateFunctional b) f t x := by
  unfold martingaleProblemProcess
  have hint : (∫ s in Set.Ioc 0 t,
        secondOrderOperator (stateFunctional (fun y ↦ symmMatrix (a y)) s x) (stateFunctional b s x) f (x s)
          ∂lebesgueNNReal) =
      ∫ s in Set.Ioc 0 t,
        secondOrderOperator (stateFunctional a s x) (stateFunctional b s x) f (x s) ∂lebesgueNNReal := by
    refine setIntegral_congr_fun (μ := lebesgueNNReal) (s := Set.Ioc 0 t) measurableSet_Ioc ?_
    intro s _
    change secondOrderOperator (symmMatrix (a (x s))) (b (x s)) f (x s) =
      secondOrderOperator (a (x s)) (b (x s)) f (x s)
    exact secondOrderOperator_symmMatrix (hf.contDiffAt)
  rw [hint]

private lemma coefficientClock_lt_top_of_bounded {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ}
    (hbdd : ∃ K : ℝ, ∀ x, (∀ i j, |a x i j| ≤ K) ∧ ∀ i, |b x i| ≤ K)
    (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) :
    coefficientClock (stateFunctional a) (stateFunctional b) t x < ∞ := by
  obtain ⟨K, hK⟩ := hbdd
  let K' : ℝ := max K 0
  have hK'0 : 0 ≤ K' := le_max_right K 0
  let C : ℝ≥0∞ := ((d * d + d : ℕ) : ℝ≥0∞) * ENNReal.ofReal K'
  have hcoef : ((d * d + d : ℕ) : ℝ≥0∞) < ∞ := ENNReal.coe_lt_top
  have hCfin : C < ∞ := ENNReal.mul_lt_top hcoef ENNReal.ofReal_lt_top
  have hbd : ∀ s : ℝ≥0,
      (∑ i : Fin d, ∑ j : Fin d, ‖stateFunctional a s x i j‖ₑ + ∑ i : Fin d, ‖stateFunctional b s x i‖ₑ) ≤ C := by
    intro s
    have ha : ∀ i j, ‖stateFunctional a s x i j‖ₑ ≤ ENNReal.ofReal K' := by
      intro i j
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (((hK (x s)).1 i j).trans (le_max_left K 0))
    have hb : ∀ i, ‖stateFunctional b s x i‖ₑ ≤ ENNReal.ofReal K' := by
      intro i
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (((hK (x s)).2 i).trans (le_max_left K 0))
    have hsumA : (∑ i : Fin d, ∑ j : Fin d, ‖stateFunctional a s x i j‖ₑ) ≤
        ((d * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal K' := by
      calc (∑ i : Fin d, ∑ j : Fin d, ‖stateFunctional a s x i j‖ₑ)
          ≤ ∑ i : Fin d, ∑ j : Fin d, ENNReal.ofReal K' :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ha i j
        _ = ((d * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal K' := by
            simp [Finset.sum_const, Nat.cast_mul, mul_assoc]
    have hsumB : (∑ i : Fin d, ‖stateFunctional b s x i‖ₑ) ≤ (d : ℝ≥0∞) * ENNReal.ofReal K' := by
      calc (∑ i : Fin d, ‖stateFunctional b s x i‖ₑ)
          ≤ ∑ _i : Fin d, ENNReal.ofReal K' := Finset.sum_le_sum fun i _ ↦ hb i
        _ = (d : ℝ≥0∞) * ENNReal.ofReal K' := by simp [Finset.sum_const]
    calc (∑ i : Fin d, ∑ j : Fin d, ‖stateFunctional a s x i j‖ₑ + ∑ i : Fin d, ‖stateFunctional b s x i‖ₑ)
        ≤ ((d * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal K' + (d : ℝ≥0∞) * ENNReal.ofReal K' :=
          add_le_add hsumA hsumB
      _ = C := by
          simp [C, Nat.cast_add, Nat.cast_mul, add_mul]
  rw [coefficientClock]
  calc ∫⁻ s in Set.Ioc 0 t,
        (∑ i : Fin d, ∑ j : Fin d, ‖stateFunctional a s x i j‖ₑ + ∑ i : Fin d, ‖stateFunctional b s x i‖ₑ)
        ∂lebesgueNNReal
      ≤ ∫⁻ _s in Set.Ioc 0 t, C ∂lebesgueNNReal := lintegral_mono hbd
    _ = C * (t : ℝ≥0∞) := by
        rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0 t]
        simp
    _ < ∞ := ENNReal.mul_lt_top hCfin ENNReal.coe_lt_top

private lemma isLocalMartingaleProblemLaw_symmMatrix_iff
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ x, (∀ i j, |a x i j| ≤ K) ∧ ∀ i, |b x i| ≤ K)
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} :
    IsLocalMartingaleProblemLaw (stateFunctional fun y ↦ symmMatrix (a y)) (stateFunctional b) Q ↔
      IsLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b) Q := by
  have ha_prog : IsProgressiveFunctional (stateFunctional a) :=
    isProgressiveFunctional_stateFunctional ha.stronglyMeasurable
  have ha_symm_prog : IsProgressiveFunctional (stateFunctional fun y ↦ symmMatrix (a y)) :=
    isProgressiveFunctional_stateFunctional (continuous_symmMatrix ha).stronglyMeasurable
  have hb_prog : IsProgressiveFunctional (stateFunctional b) :=
    isProgressiveFunctional_stateFunctional hb.stronglyMeasurable
  have hbdd_symm : ∃ K : ℝ, ∀ x, (∀ i j, |symmMatrix (a x) i j| ≤ K) ∧ ∀ i, |b x i| ≤ K := by
    obtain ⟨K, hK⟩ := exists_abs_symmMatrix_le (a := a)
      ⟨hbdd.choose, fun x i j ↦ (hbdd.choose_spec x).1 i j⟩
    refine ⟨max K hbdd.choose, fun x ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
    · exact (hK x i j).trans (le_max_left _ _)
    · exact ((hbdd.choose_spec x).2 i).trans (le_max_right _ _)
  constructor
  · intro h
    refine ⟨h.isProbabilityMeasure, ?_⟩
    refine ⟨ha_prog, hb_prog, h.isLocalMartingaleProblemSolution.adapted, ?_, fun f hf ↦ ?_⟩
    · filter_upwards [h.isLocalMartingaleProblemSolution.lintegral_lt_top] with ω hω t
      exact coefficientClock_lt_top_of_bounded hbdd t (id ω)
    · have hloc := h.isLocalMartingaleProblemSolution.isLocalMartingale f hf
      have hf2 : ContDiff ℝ 2 f := contDiff_two_of_mem_smoothCompactSupport hf
      have hfun : (fun (t : ℝ≥0) (ω : C(ℝ≥0, Fin d → ℝ)) ↦
          martingaleProblemProcess (stateFunctional a) (stateFunctional b) f t (id ω)) =
          (fun (t : ℝ≥0) (ω : C(ℝ≥0, Fin d → ℝ)) ↦
          martingaleProblemProcess (stateFunctional fun y ↦ symmMatrix (a y)) (stateFunctional b) f t (id ω)) := by
        funext t ω
        exact (martingaleProblemProcess_symmMatrix hf2 t ω).symm
      rw [hfun]
      exact hloc
  · intro h
    refine ⟨h.isProbabilityMeasure, ?_⟩
    refine ⟨ha_symm_prog, hb_prog, h.isLocalMartingaleProblemSolution.adapted, ?_, fun f hf ↦ ?_⟩
    · filter_upwards [h.isLocalMartingaleProblemSolution.lintegral_lt_top] with ω hω t
      exact coefficientClock_lt_top_of_bounded hbdd_symm t (id ω)
    · have hloc := h.isLocalMartingaleProblemSolution.isLocalMartingale f hf
      have hf2 : ContDiff ℝ 2 f := contDiff_two_of_mem_smoothCompactSupport hf
      have hfun : (fun (t : ℝ≥0) (ω : C(ℝ≥0, Fin d → ℝ)) ↦
          martingaleProblemProcess (stateFunctional fun y ↦ symmMatrix (a y)) (stateFunctional b) f t (id ω)) =
          (fun (t : ℝ≥0) (ω : C(ℝ≥0, Fin d → ℝ)) ↦
          martingaleProblemProcess (stateFunctional a) (stateFunctional b) f t (id ω)) := by
        funext t ω
        exact martingaleProblemProcess_symmMatrix hf2 t ω
      rw [hfun]
      exact hloc

end SymmetrizationMartingale

variable {d : ℕ}

/-- For bounded continuous coefficients, a law is the unique solution of the local martingale
problem for `(a, b)` iff it is the one for the symmetric part of `a`. -/
theorem isUniqueLocalMartingaleProblemLaw_symmMatrix_iff
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ x, (∀ i j, |a x i j| ≤ K) ∧ ∀ i, |b x i| ≤ K)
    (μ : Measure (Fin d → ℝ)) (Q : Measure C(ℝ≥0, Fin d → ℝ)) :
    IsUniqueLocalMartingaleProblemLaw (stateFunctional fun y ↦ symmMatrix (a y)) (stateFunctional b) μ Q ↔
      IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b) μ Q := by
  constructor
  · intro h
    refine ⟨(isLocalMartingaleProblemLaw_symmMatrix_iff ha hb hbdd).1 h.isLocalMartingaleProblemLaw,
      h.map_eval_zero, ?_⟩
    intro Q' hQ' hQ'μ
    exact h.eq_of_isLocalMartingaleProblemLaw Q'
      ((isLocalMartingaleProblemLaw_symmMatrix_iff ha hb hbdd).2 hQ') hQ'μ
  · intro h
    refine ⟨(isLocalMartingaleProblemLaw_symmMatrix_iff ha hb hbdd).2 h.isLocalMartingaleProblemLaw,
      h.map_eval_zero, ?_⟩
    intro Q' hQ' hQ'μ
    exact h.eq_of_isLocalMartingaleProblemLaw Q'
      ((isLocalMartingaleProblemLaw_symmMatrix_iff ha hb hbdd).1 hQ') hQ'μ

end Kallenberg.Internal.StochasticEquations
