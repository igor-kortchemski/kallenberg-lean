/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.LocalOperatorChecks

/-! # Auxiliary results: checks of the space of smooth functions vanishing at infinity

Lemmas for the proofs of the statements of `Kallenberg.Feller.Characteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

/-- On `ℝᵈ`, the operator norm of the `n`-th derivative of `f` at `x` is bounded by the sum of the
absolute values of the partial derivatives of order `n` of `f` at `x`. -/
theorem norm_iteratedFDeriv_le_sum {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ n f x‖ ≤
      ∑ i : Fin n → Fin d,
        ‖iteratedFDeriv ℝ n f x (fun k ↦ EuclideanSpace.single (i k) 1)‖ := by
  let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := PiLp.basisFun 2 ℝ (Fin d)
  have hb (j : Fin d) : b j = EuclideanSpace.single j 1 := by
    simp [b, PiLp.basisFun_apply]
  have hbrepr (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) : b.repr v j = v j := by
    simp [b, PiLp.basisFun_repr]
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
  intro v
  have hv : v = fun k => ∑ j : Fin d, (v k j) • EuclideanSpace.single j 1 := by
    funext k
    conv_lhs => rw [← b.sum_repr (v k)]
    simp [hb, hbrepr]
  have hLv : (iteratedFDeriv ℝ n f x) v =
      ∑ i : Fin n → Fin d,
        (iteratedFDeriv ℝ n f x) (fun k => (v k (i k)) • EuclideanSpace.single (i k) 1) := by
    conv_lhs => rw [hv]
    rw [show (iteratedFDeriv ℝ n f x)
          (fun k => ∑ j : Fin d, (v k j) • EuclideanSpace.single j 1) =
        ∑ i : Fin n → Fin d,
          (iteratedFDeriv ℝ n f x)
            (fun k => (v k (i k)) • EuclideanSpace.single (i k) 1) by
      exact (iteratedFDeriv ℝ n f x).toMultilinearMap.map_sum
        (fun k j => (v k j) • EuclideanSpace.single j 1)]
  rw [hLv]
  refine (norm_sum_le Finset.univ _).trans ?_
  have hsmul : ∀ i : Fin n → Fin d,
      (iteratedFDeriv ℝ n f x) (fun k => (v k (i k)) • EuclideanSpace.single (i k) 1) =
        (∏ k, v k (i k)) •
          (iteratedFDeriv ℝ n f x) (fun k => EuclideanSpace.single (i k) 1) := by
    intro i
    exact (iteratedFDeriv ℝ n f x).toMultilinearMap.map_smul_univ
      (fun k => v k (i k)) (fun k => EuclideanSpace.single (i k) 1)
  simp_rw [hsmul]
  calc
    ∑ i : Fin n → Fin d,
        ‖(∏ k, v k (i k)) •
          (iteratedFDeriv ℝ n f x) (fun k => EuclideanSpace.single (i k) 1)‖
        = ∑ i : Fin n → Fin d,
            |∏ k, v k (i k)| *
              ‖(iteratedFDeriv ℝ n f x) (fun k => EuclideanSpace.single (i k) 1)‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n → Fin d,
            (∏ k, ‖v k‖) *
              ‖(iteratedFDeriv ℝ n f x) (fun k => EuclideanSpace.single (i k) 1)‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hprod : |∏ k, v k (i k)| ≤ ∏ k, ‖v k‖ := by
            rw [← Real.norm_eq_abs, norm_prod]
            refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => ?_
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v k) (i k)
          exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    _ = (∑ i : Fin n → Fin d,
            ‖(iteratedFDeriv ℝ n f x) (fun k => EuclideanSpace.single (i k) 1)‖) *
              ∏ k, ‖v k‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring

/-- Check of `ZeroAtInftyContinuousMap.smoothSubmodule` on `ℝᵈ`: membership is equivalent to
infinite differentiability together with all partial derivatives vanishing at infinity. -/
theorem mem_smoothSubmodule_iff {d : ℕ} (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) :
    f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d)) ↔
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
        ∀ (n : ℕ) (i : Fin n → Fin d), ∃ g : C₀(EuclideanSpace ℝ (Fin d), ℝ),
          ∀ x, g x = iteratedFDeriv ℝ n f x fun k ↦ EuclideanSpace.single (i k) 1 := by
  set E := EuclideanSpace ℝ (Fin d)
  change (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      ∀ n : ℕ, Tendsto (iteratedFDeriv ℝ n (f : E → ℝ)) (cocompact E) (𝓝 0)) ↔ _
  constructor
  · rintro ⟨hf, hderiv⟩
    refine ⟨hf, fun n i => ?_⟩
    have hcont : Continuous fun x => iteratedFDeriv ℝ n (f : E → ℝ) x :=
      hf.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)
    have hcontL : Continuous fun x =>
        iteratedFDeriv ℝ n (f : E → ℝ) x (fun k => EuclideanSpace.single (i k) 1) :=
      (continuous_eval_const (x := fun k : Fin n => EuclideanSpace.single (i k) 1)).comp hcont
    have hzeroL : Tendsto (fun x =>
        iteratedFDeriv ℝ n (f : E → ℝ) x (fun k => EuclideanSpace.single (i k) 1))
        (cocompact E) (𝓝 0) := by
      have hL : Tendsto (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ =>
          L (fun k => EuclideanSpace.single (i k) 1)) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_eval_const
          (F := ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
          (x := fun k : Fin n => EuclideanSpace.single (i k) 1)).tendsto 0
      exact hL.comp (hderiv n)
    refine ⟨{
      toContinuousMap := ⟨fun x =>
        iteratedFDeriv ℝ n (f : E → ℝ) x (fun k => EuclideanSpace.single (i k) 1), hcontL⟩
      zero_at_infty' := hzeroL }, fun x => rfl⟩
  · rintro ⟨hf, hpart⟩
    refine ⟨hf, fun n => ?_⟩
    choose g hg using hpart n
    have hsum : Tendsto (fun x => ∑ i : Fin n → Fin d, ‖g i x‖) (cocompact E) (𝓝 0) := by
      have h0 : ∀ i : Fin n → Fin d,
          Tendsto (fun x => ‖g i x‖) (cocompact E) (𝓝 0) := by
        intro i
        exact tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty (g i))
      have hfin := tendsto_finsetSum (s := Finset.univ)
        (f := fun i x => ‖g i x‖) (x := cocompact E) (a := fun _ : Fin n → Fin d => (0 : ℝ))
        (fun i _ => h0 i)
      simpa using hfin
    refine squeeze_zero_norm (f := fun x => iteratedFDeriv ℝ n (f : E → ℝ) x)
      (a := fun x => ∑ i : Fin n → Fin d, ‖g i x‖) (fun x => ?_) hsum
    calc
      ‖iteratedFDeriv ℝ n (f : E → ℝ) x‖
          ≤ ∑ i : Fin n → Fin d,
              ‖iteratedFDeriv ℝ n (f : E → ℝ) x
                (fun k => EuclideanSpace.single (i k) 1)‖ :=
            norm_iteratedFDeriv_le_sum (f : E → ℝ) n x
      _ = ∑ i : Fin n → Fin d, ‖g i x‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← hg i x]

/-- Check of `ZeroAtInftyContinuousMap.smoothSubmodule` on `ℝᵈ`: it contains all smooth
functions with compact support and is dense in `C₀(ℝᵈ)`. -/
theorem smoothSubmodule_dense_and_hasCompactSupport_mem {d : ℕ} :
    Dense (ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d)) :
        Set C₀(EuclideanSpace ℝ (Fin d), ℝ)) ∧
      ∀ f : C₀(EuclideanSpace ℝ (Fin d), ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
        HasCompactSupport f →
        f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d)) := by
  set E := EuclideanSpace ℝ (Fin d)
  constructor
  · have hsub : (smoothCompactSupport E : Set C₀(E, ℝ)) ⊆
        (ZeroAtInftyContinuousMap.smoothSubmodule E : Set C₀(E, ℝ)) := by
      intro f hf
      change f ∈ smoothCompactSupport E at hf
      rcases hf with ⟨hfsmooth, hfcs⟩
      change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
        ∀ n : ℕ, Tendsto (iteratedFDeriv ℝ n (f : E → ℝ)) (cocompact E) (𝓝 0)
      refine ⟨hfsmooth, fun n => ?_⟩
      exact (HasCompactSupport.iteratedFDeriv (𝕜 := ℝ) hfcs n).is_zero_at_infty
    exact Dense.mono hsub (dense_smoothCompactSupport (E := E))
  · intro f hf hcs
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      ∀ n : ℕ, Tendsto (iteratedFDeriv ℝ n (f : E → ℝ)) (cocompact E) (𝓝 0)
    refine ⟨hf, fun n => ?_⟩
    exact (HasCompactSupport.iteratedFDeriv (𝕜 := ℝ) hcs n).is_zero_at_infty

end Kallenberg.Internal.Feller
