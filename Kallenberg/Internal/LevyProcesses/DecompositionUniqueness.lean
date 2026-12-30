/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure
public import Kallenberg.Internal.Feller.GoodPath
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Uniqueness of the decomposition

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### Right-continuity and density of the rationals -/

/-! ### Jump measures and limits in measure -/

/-- The jump measure of a process depends only on the path. -/
private lemma jumpMeasure_congr {Ω E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {X Y : ℝ≥0 → Ω → E} {ω : Ω} (h : ∀ t, X t ω = Y t ω) :
    jumpMeasure X ω = jumpMeasure Y ω := by
  simp only [jumpMeasure]
  rw [funext h]

/-! ### Uniqueness of the decomposition -/

section Uniqueness

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Theorem 16.3 (i), uniqueness: two decompositions of two versions of the same
process have the same function `b`, and, almost surely, the same Gaussian part at all times, the
same point process and the same integral part at all times. -/
theorem isAdditiveDecomposition_unique {X X' G G' Z Z' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {b b' : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {η η' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hversion : IsVersion P X X') (h : IsAdditiveDecomposition X b G Z η P) (h' : IsAdditiveDecomposition X' b' G' Z' η' P) :
    b = b' ∧ (∀ᵐ ω ∂P, ∀ t, G t ω = G' t ω) ∧ (∀ᵐ ω ∂P, ∀ t, Z t ω = Z' t ω) ∧ ∀ᵐ ω ∂P, η ω = η' ω := by
  -- Step 1: both `X` and `X'` are almost surely càdlàg, and hence indistinguishable.
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := by
    filter_upwards [h.ae_eq, h.isContinuousGaussianAdditive.continuous, h.isCompensatedJumpIntegral.isCadlag]
      with ω hEq hGcont hZcad
    rw [show (fun t ↦ X t ω) = fun t ↦ b t + G t ω + Z t ω from funext hEq]
    exact (h.isCadlag_drift.continuous_comp₂ hGcont.isCadlag continuous_add).continuous_comp₂
      hZcad continuous_add
  have hX'cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X' t ω := by
    filter_upwards [h'.ae_eq, h'.isContinuousGaussianAdditive.continuous, h'.isCompensatedJumpIntegral.isCadlag]
      with ω hEq hGcont hZcad
    rw [show (fun t ↦ X' t ω) = fun t ↦ b' t + G' t ω + Z' t ω from funext hEq]
    exact (h'.isCadlag_drift.continuous_comp₂ hGcont.isCadlag continuous_add).continuous_comp₂
      hZcad continuous_add
  have hXX' : ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω :=
    ae_eq_of_forall_ae_eq_of_isRightContinuous
      (hXcad.mono fun ω hω => hω.isRightContinuous)
      (hX'cad.mono fun ω hω => hω.isRightContinuous) hversion
  -- Step 2: the jump measures, and hence the point processes, agree almost surely.
  have hη : ∀ᵐ ω ∂P, η ω = η' ω := by
    filter_upwards [h.ae_eq_jumpMeasure, h'.ae_eq_jumpMeasure, hXX'] with ω hηω hη'ω hXX'ω
    rw [hηω, hη'ω]
    exact jumpMeasure_congr hXX'ω
  have hbind : P.bind η = P.bind η' := Measure.bind_congr_right hη
  -- Step 3: the integral parts agree at each fixed time, by uniqueness of the limit in measure.
  have hZZt : ∀ t, Z t =ᵐ[P] Z' t := by
    intro t
    let f : (Finset ℝ≥0 × ℝ) → Ω → EuclideanSpace ℝ (Fin d) :=
      fun q ω => compensatedJumpSum (η ω) (P.bind η)
        (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η).fixedSites q.1 q.2) t
    let f' : (Finset ℝ≥0 × ℝ) → Ω → EuclideanSpace ℝ (Fin d) :=
      fun q ω => compensatedJumpSum (η' ω) (P.bind η')
        (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η').fixedSites q.1 q.2) t
    have heq : ∀ q, f q =ᵐ[P] f' q := by
      intro q
      filter_upwards [hη] with ω hω
      simp only [f, f']
      rw [hω, hbind]
    have hZ : TendstoInMeasure P f (atTop ×ˢ 𝓝[>] (0 : ℝ)) (Z t) :=
      h.isCompensatedJumpIntegral.tendstoInMeasure t
    have hZ' : TendstoInMeasure P f' (atTop ×ˢ 𝓝[>] (0 : ℝ)) (Z' t) :=
      h'.isCompensatedJumpIntegral.tendstoInMeasure t
    have hZ'' : TendstoInMeasure P f (atTop ×ˢ 𝓝[>] (0 : ℝ)) (Z' t) :=
      hZ'.congr_left (fun q => (heq q).symm)
    exact tendstoInMeasure_ae_unique_of_neBot hZ hZ''
  -- Step 4: by right-continuity, the integral parts agree at all times almost surely.
  have hZZ : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z' t ω :=
    ae_eq_of_forall_ae_eq_of_isRightContinuous
      (h.isCompensatedJumpIntegral.isCadlag.mono fun ω hω => hω.isRightContinuous)
      (h'.isCompensatedJumpIntegral.isCadlag.mono fun ω hω => hω.isRightContinuous) hZZt
  -- Step 5: the sums `b + G` and `b' + G'` agree at each time, and taking means gives `b = b'`.
  have hbG : ∀ t, (fun ω ↦ b t + G t ω) =ᵐ[P] (fun ω ↦ b' t + G' t ω) := by
    intro t
    filter_upwards [hversion t, h.ae_eq, h'.ae_eq, hZZ] with ω hXeq hXdec hX'dec hZeq
    have h1 : b t + G t ω + Z t ω = b' t + G' t ω + Z' t ω := by
      calc b t + G t ω + Z t ω = X t ω := (hXdec t).symm
        _ = X' t ω := hXeq
        _ = b' t + G' t ω + Z' t ω := hX'dec t
    rw [hZeq t] at h1
    exact add_right_cancel h1
  have hGint : ∀ t, Integrable (fun ω ↦ G t ω) P := fun t =>
    (h.isContinuousGaussianAdditive.isGaussianProcess.hasGaussianLaw_eval t).integrable
  have hG'int : ∀ t, Integrable (fun ω ↦ G' t ω) P := fun t =>
    (h'.isContinuousGaussianAdditive.isGaussianProcess.hasGaussianLaw_eval t).integrable
  have hb_eq : ∀ t, b t = b' t := by
    intro t
    have hint : ∫ ω, (b t + G t ω) ∂P = ∫ ω, (b' t + G' t ω) ∂P := integral_congr_ae (hbG t)
    have hL : ∫ ω, (b t + G t ω) ∂P = b t := by
      rw [integral_add (integrable_const (b t)) (hGint t),
        h.isContinuousGaussianAdditive.integral_eq_zero t, add_zero, integral_const]
      simp
    have hR : ∫ ω, (b' t + G' t ω) ∂P = b' t := by
      rw [integral_add (integrable_const (b' t)) (hG'int t),
        h'.isContinuousGaussianAdditive.integral_eq_zero t, add_zero, integral_const]
      simp
    rw [hL, hR] at hint
    exact hint
  have hbb : b = b' := funext hb_eq
  -- Step 6: subtracting `b` and `Z` from the decomposition gives `G = G'` at all times almost surely.
  have hGG : ∀ᵐ ω ∂P, ∀ t, G t ω = G' t ω := by
    filter_upwards [h.ae_eq, h'.ae_eq, hXX', hZZ] with ω hXdec hX'dec hXX'ω hZZω
    intro t
    have h1 : b t + G t ω + Z t ω = b' t + G' t ω + Z' t ω := by
      calc b t + G t ω + Z t ω = X t ω := (hXdec t).symm
        _ = X' t ω := hXX'ω t
        _ = b' t + G' t ω + Z' t ω := hX'dec t
    rw [hbb, hZZω t] at h1
    exact add_left_cancel (add_right_cancel h1)
  exact ⟨hbb, hGG, hZZ, hη⟩

end Uniqueness

end Kallenberg.Internal.LevyProcesses
