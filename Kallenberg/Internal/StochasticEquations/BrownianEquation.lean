/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.StateCoefficientChecks
public import Kallenberg.Internal.StochasticEquations.CanonicalWeakSolutions
public import Kallenberg.Internal.StochasticEquations.BoundedSolutionsAndExplosion
public import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
public import Kallenberg.Internal.BrownianCalculus.BrownianPaths
public import Kallenberg.Internal.LocalTime.ItoTanakaApproximation

/-! # The equation dX = dB

Used for the statements of `Kallenberg.StochasticEquations.MartingaleProblems`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

open ContinuousMap

namespace Kallenberg.Internal.StochasticEquations

private lemma ae_lintegral_one_zero_lt_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} :
    ∀ᵐ _ ∂P, ∀ t : ℝ≥0,
      ∫⁻ _ in Set.Ioc 0 t,
        (∑ i, ∑ j, ‖(1 : Matrix (Fin d) (Fin d) ℝ) i j‖ₑ ^ 2 +
          ∑ i, ‖(0 : Fin d → ℝ) i‖ₑ) ∂lebesgueNNReal < ∞ := by
  classical
  filter_upwards with ω
  intro t
  have hsum : (∑ i, ∑ j, ‖(1 : Matrix (Fin d) (Fin d) ℝ) i j‖ₑ ^ 2 +
      ∑ i, ‖(0 : Fin d → ℝ) i‖ₑ) = (d : ℝ≥0∞) := by
    simp [Matrix.one_apply, apply_ite]
  simp only [hsum]
  rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  exact ENNReal.mul_lt_top (by simp) (by simp)

/-- For the equation `dX = dB`, a process is a solution exactly when, almost surely, every
coordinate is its initial value plus the corresponding coordinate of `B`, at every time. -/
theorem isSDESolution_one_zero_iff {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {d : ℕ}
    (hRC : 𝓕.IsRightContinuous) (hComp : 𝓕.IsCompleteFor P)
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t)
    {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
    IsSDESolution (fun _ _ ↦ 1) (fun _ _ ↦ 0) 𝓕 P B X ↔
      ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d), X ω t i = X ω 0 i + B ω t i := by
  let _ : 𝓕.IsRightContinuous := hRC
  have hσ : IsProgressiveFunctional
      (fun (_ : ℝ≥0) (_ : C(ℝ≥0, Fin d → ℝ)) ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    isStronglyProgressive_const _ _
  have hb : IsProgressiveFunctional
      (fun (_ : ℝ≥0) (_ : C(ℝ≥0, Fin d → ℝ)) ↦ (0 : Fin d → ℝ)) :=
    isStronglyProgressive_const _ _
  have hcoord (j : Fin d) : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ B ω t j) := by
    simpa using (Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec hComp hB).1 j
  have hsm (j : Fin d) : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ B ω t j) :=
    (Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingale_examples (P := P) (𝓕 := 𝓕)).1 _ (hcoord j)
  have hone_sm (j : Fin d) : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ B ω t j)
      (fun _ _ ↦ (1 : ℝ)) (fun t ω ↦ B ω t j - B ω 0 j) :=
    Kallenberg.Internal.LocalTime.isSemimartingaleIntegral_one hComp (hsm j)
  have hone_int (j : Fin d) : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ B ω t j) (fun _ _ ↦ (1 : ℝ)) :=
    Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded hComp (hcoord j)
      (isStronglyProgressive_const 𝓕 (1 : ℝ)) (.of_forall fun _ t ↦ ⟨1, fun _ _ ↦ by simp⟩)
  have hone (j : Fin d) : IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j)
      (fun _ _ ↦ (1 : ℝ)) (fun t ω ↦ B ω t j - B ω 0 j) :=
    ((Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_special_cases hComp).1
      _ (hcoord j) (hone_int j)).1 (hone_sm j)
  have hzero (j : Fin d) : IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j)
      (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) := by
    simpa using Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_linear_integrand hComp
      (hone j) (hone j) 0 0
  constructor
  · intro hSol
    obtain ⟨-, -, -, -, -, J, hJ, hEq⟩ := (isSDESolution_iff hσ hb).1 hSol
    have hdiag (i : Fin d) : Indistinguishable P (J i i) (fun t ω ↦ B ω t i - B ω 0 i) := by
      apply Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_unique hComp _ (hone i)
      simpa [Matrix.one_apply] using hJ i i
    have hoff (i j : Fin d) (hij : i ≠ j) : Indistinguishable P (J i j) (fun _ _ ↦ (0 : ℝ)) := by
      apply Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_unique hComp _ (hzero j)
      simpa [Matrix.one_apply, hij] using hJ i j
    have hdiagAll : ∀ᵐ ω ∂P, ∀ (i : Fin d) (t : ℝ≥0),
        J i i t ω = B ω t i - B ω 0 i := ae_all_iff.2 hdiag
    have hvalAll : ∀ᵐ ω ∂P, ∀ (i j : Fin d) (t : ℝ≥0),
        J i j t ω = if i = j then B ω t j - B ω 0 j else 0 := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro j
      by_cases hij : i = j
      · subst j
        filter_upwards [hdiag i] with ω hω
        intro t
        simp [hω t]
      · filter_upwards [hoff i j hij] with ω hω
        intro t
        simp [hij, hω t]
    filter_upwards [hEq, hdiagAll, hvalAll,
      Kallenberg.Internal.BrownianCalculus.eval_zero_ae_eq_zero_of_isBrownianVec hB.isBrownianVec] with ω hEqω hdiagω hallω hB0
    intro t i
    have hsum : ∑ j, J i j t ω = B ω t i - B ω 0 i := by
      calc
        ∑ j, J i j t ω = J i i t ω := by
          apply Finset.sum_eq_single i
          · intro j _ hji
            have hval := hallω i j t
            simp [Ne.symm hji] at hval
            exact hval
          · simp
        _ = B ω t i - B ω 0 i := hdiagω i t
    have h0 : B ω 0 i = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hB0
    rw [hEqω t i, hsum, h0]
    simp
  · intro hEq
    refine (isSDESolution_iff hσ hb).2 ⟨hRC, hComp, hB, hX, ae_lintegral_one_zero_lt_top, ?_⟩
    let J : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j t ω ↦
      if i = j then B ω t j - B ω 0 j else 0
    refine ⟨J, ?_, ?_⟩
    · intro i j
      by_cases hij : i = j
      · subst j
        simpa [J, Matrix.one_apply] using hone i
      · simpa [J, Matrix.one_apply, hij] using hzero j
    · filter_upwards [hEq,
        Kallenberg.Internal.BrownianCalculus.eval_zero_ae_eq_zero_of_isBrownianVec hB.isBrownianVec] with ω hω hB0
      intro t i
      have hsum : ∑ j, J i j t ω = B ω t i - B ω 0 i := by simp [J]
      have h0 : B ω 0 i = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hB0
      rw [hsum, h0]
      simpa using hω t i

private lemma strongExistence_one_zero (d : ℕ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    StrongExistence (d := d) (r := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ := by
  intro Ω m P 𝓕 B ξ hP hTriple _hμ
  let _ : IsProbabilityMeasure P := hP
  obtain ⟨F, hF, _hFm, -⟩ := exists_isUniversallyAdapted_add d
  let X : Ω → C(ℝ≥0, Fin d → ℝ) := fun ω ↦ F (ξ ω, B ω)
  have hBadapt : Adapted 𝓕 (fun t ω ↦ B ω t) :=
    hTriple.isFiltrationBrownianVec.hasIndepFutureIncrements.adapted
  have hXadapt : Adapted 𝓕 (fun t ω ↦ X ω t) := by
    intro t
    refine (@measurable_pi_iff Ω (Fin d) (fun _ : Fin d ↦ ℝ) (𝓕 t) _
      (fun ω ↦ X ω t)).2 fun i ↦ ?_
    have hfun : (fun ω ↦ X ω t i) = (fun ω ↦ ξ ω i + B ω t i) :=
      funext fun ω ↦ hF (ξ ω) (B ω) t i
    rw [hfun]
    have hξ : Measurable[𝓕 t] ξ :=
      hTriple.measurable_initial.mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from bot_le)) le_rfl
    exact ((measurable_pi_apply i).comp hξ).add
      ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (hBadapt t))
  have hEq : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d), X ω t i = X ω 0 i + B ω t i := by
    filter_upwards [Kallenberg.Internal.BrownianCalculus.eval_zero_ae_eq_zero_of_isBrownianVec
      hTriple.isFiltrationBrownianVec.isBrownianVec] with ω hB0
    intro t i
    have h0 : B ω 0 i = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hB0
    rw [hF, hF, h0]
    ring
  have hSol : IsSDESolution (fun _ _ ↦ 1) (fun _ _ ↦ 0) 𝓕 P B X :=
    (isSDESolution_one_zero_iff hTriple.isRightContinuous hTriple.isCompleteFor
      hTriple.isFiltrationBrownianVec hXadapt).2 hEq
  refine ⟨X, hSol, ?_⟩
  filter_upwards [Kallenberg.Internal.BrownianCalculus.eval_zero_ae_eq_zero_of_isBrownianVec
    hTriple.isFiltrationBrownianVec.isBrownianVec] with ω hB0
  funext i
  rw [hF]
  have h0 : B ω 0 i = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hB0
  simp [h0]

private lemma pathwiseUniqueness_one_zero (d : ℕ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    PathwiseUniqueness (d := d) (r := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ := by
  intro Ω m P 𝓕 B X Y hP hX hY h0 _hμ
  let _ : IsProbabilityMeasure P := hP
  have hXEq := (isSDESolution_one_zero_iff hX.isRightContinuous hX.isCompleteFor
    hX.isFiltrationBrownianVec hX.adapted).1 hX
  have hYEq := (isSDESolution_one_zero_iff hY.isRightContinuous hY.isCompleteFor
    hY.isFiltrationBrownianVec hY.adapted).1 hY
  filter_upwards [hXEq, hYEq, h0] with ω hXω hYω h0ω
  apply ContinuousMap.ext
  intro t
  funext i
  rw [hXω t i, hYω t i, h0ω]

private lemma map_solution_one_zero {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {d : ℕ}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    (F : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → C(ℝ≥0, Fin d → ℝ))
    (hF : ∀ x w t i, F (x, w) t i = x i + w t i) (hFm : Measurable F)
    (hSol : IsSDESolution (fun _ _ ↦ 1) (fun _ _ ↦ 0) 𝓕 P B X) :
    P.map X = ((P.map fun ω ↦ X ω 0).prod (P.map B)).map F := by
  have hBm : Measurable B := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (hSol.isFiltrationBrownianVec.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl
  have hξ0 : Measurable[𝓕 0] (fun ω ↦ X ω 0) := hSol.adapted 0
  have hξ : Measurable (fun ω ↦ X ω 0) := hξ0.mono (𝓕.le 0) le_rfl
  have hEq := (isSDESolution_one_zero_iff hSol.isRightContinuous hSol.isCompleteFor
    hSol.isFiltrationBrownianVec hSol.adapted).1 hSol
  have hXF : X =ᵐ[P] fun ω ↦ F (X ω 0, B ω) := by
    filter_upwards [hEq] with ω hω
    apply ContinuousMap.ext
    intro t
    funext i
    rw [hF]
    exact hω t i
  calc
    P.map X = P.map (fun ω ↦ F (X ω 0, B ω)) := Measure.map_congr hXF
    _ = (P.map (fun ω ↦ (X ω 0, B ω))).map F := (Measure.map_map hFm (hξ.prodMk hBm)).symm
    _ = ((P.map fun ω ↦ X ω 0).prod (P.map B)).map F := by
      rw [map_initial_brownian_eq_prod hSol.isFiltrationBrownianVec hξ0]

private lemma uniquenessInLaw_one_zero (d : ℕ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    UniquenessInLaw (d := d) (r := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ := by
  rintro Q Q' ⟨Ω, m, P, 𝓕, B, X, hP, hX, rfl⟩ ⟨Ω', m', P', 𝓕', B', X', hP', hX', rfl⟩ hμ hμ'
  let _ : IsProbabilityMeasure P := hP
  let _ : IsProbabilityMeasure P' := hP'
  obtain ⟨F, hF, hFm, -⟩ := exists_isUniversallyAdapted_add d
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (hX.adapted t).mono (𝓕.le t) le_rfl
  have hX'm : Measurable X' := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (hX'.adapted t).mono (𝓕'.le t) le_rfl
  have hBm : Measurable B := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (hX.isFiltrationBrownianVec.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl
  have hB'm : Measurable B' := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (hX'.isFiltrationBrownianVec.hasIndepFutureIncrements.adapted t).mono (𝓕'.le t) le_rfl
  have hμ0 : P.map (fun ω ↦ X ω 0) = μ := by
    rw [← hμ]
    exact (Measure.map_map (measurable_eval 0) hXm).symm
  have hμ0' : P'.map (fun ω ↦ X' ω 0) = μ := by
    rw [← hμ']
    exact (Measure.map_map (measurable_eval 0) hX'm).symm
  have hBW : P.map B = P'.map B' := map_brownian_path_eq hBm
    hX.isFiltrationBrownianVec.isBrownianVec hB'm hX'.isFiltrationBrownianVec.isBrownianVec
  calc
    P.map X = (μ.prod (P.map B)).map F := by rw [map_solution_one_zero F hF hFm hX, hμ0]
    _ = (μ.prod (P'.map B')).map F := by rw [hBW]
    _ = P'.map X' := by rw [map_solution_one_zero F hF hFm hX', hμ0']

private lemma weakExistence_one_zero (d : ℕ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    WeakExistence (d := d) (r := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ := by
  obtain ⟨Ω, m, P, 𝓕, B, ξ, hP, hTriple, hμ⟩ := exists_isBasicTriple (r := d) μ
  let _ : IsProbabilityMeasure P := hP
  obtain ⟨X, hX, hX0⟩ := strongExistence_one_zero d μ Ω m P 𝓕 B ξ hP hTriple hμ
  refine ⟨P.map X, ⟨Ω, m, P, 𝓕, B, X, hP, hX, rfl⟩, ?_⟩
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (hX.adapted t).mono (𝓕.le t) le_rfl
  calc
    (P.map X).map (fun x ↦ x 0) = P.map (fun ω ↦ X ω 0) :=
      Measure.map_map (measurable_eval 0) hXm
    _ = P.map ξ := Measure.map_congr hX0
    _ = μ := hμ

private lemma isWellPosed_one_zero (d : ℕ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    IsWellPosed (d := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ := by
  obtain ⟨Q, hQ, hμ⟩ := weakExistence_one_zero d μ
  have hσ : IsProgressiveFunctional
      (fun (_ : ℝ≥0) (_ : C(ℝ≥0, Fin d → ℝ)) ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    isStronglyProgressive_const _ _
  have hb : IsProgressiveFunctional
      (fun (_ : ℝ≥0) (_ : C(ℝ≥0, Fin d → ℝ)) ↦ (0 : Fin d → ℝ)) :=
    isStronglyProgressive_const _ _
  have hEquiv (R : Measure C(ℝ≥0, Fin d → ℝ)) :
      IsWeakSolutionLaw (d := d) (r := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) R ↔
        IsLocalMartingaleProblemLaw (fun _ _ ↦ 1) (fun _ _ ↦ 0) R := by
    simpa only [Matrix.transpose_one, mul_one] using
      (isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ hb R)
  refine ⟨Q, (hEquiv Q).1 hQ, hμ, ?_⟩
  intro Q' hQ' hμ'
  exact (uniquenessInLaw_one_zero d μ Q Q' hQ ((hEquiv Q').2 hQ') hμ hμ').symm

/-- For `dX = dB`, weak and strong existence, uniqueness in law and pathwise uniqueness hold for
every initial law, and the associated local martingale problem is well posed. -/
theorem existence_and_uniqueness_brownian (d : ℕ) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    WeakExistence (d := d) (r := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ ∧
      UniquenessInLaw (d := d) (r := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ ∧
      StrongExistence (d := d) (r := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ ∧
      PathwiseUniqueness (d := d) (r := d) (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ ∧
      IsWellPosed (fun _ _ ↦ 1) (fun _ _ ↦ 0) μ := by
  exact ⟨weakExistence_one_zero d μ, uniquenessInLaw_one_zero d μ, strongExistence_one_zero d μ,
    pathwiseUniqueness_one_zero d μ, isWellPosed_one_zero d μ⟩

end Kallenberg.Internal.StochasticEquations
