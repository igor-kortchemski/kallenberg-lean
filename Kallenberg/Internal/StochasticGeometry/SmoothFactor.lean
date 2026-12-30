/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldFoundations
public import Kallenberg.Internal.StochasticCalculus.DerivativeExitChecks
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationChainRule
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Auxiliary results: Smooth first order factorization

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionCalculus`. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

universe u

namespace Kallenberg.Internal.StochasticGeometry

namespace SmoothFactor

/-- Auxiliary result: differentiation under the integral sign for a jointly smooth function
`G` on `ℝ^n × ℝ` with values in a finite-dimensional real normed space. The derivative of
`y ↦ ∫ t in (0,1], G (y, t)` is the integral of the partial Fréchet derivative in the first
variable. -/
private lemma hasFDerivAt_parameterIntegral
    {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : (Fin n → ℝ) → ℝ → F}
    (hG : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2)) (y₀ : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => ∫ t in (0 : ℝ)..1, G y t)
      (∫ t in (0 : ℝ)..1, (fderiv ℝ (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) (y₀, t)).comp
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) y₀ := by
  set Gs : (Fin n → ℝ) × ℝ → F := fun p => G p.1 p.2 with hGs_def
  have hGs : ContDiff ℝ ∞ Gs := by simpa only [hGs_def] using hG
  set F' : (Fin n → ℝ) → ℝ → (Fin n → ℝ) →L[ℝ] F := fun y t =>
    (fderiv ℝ Gs (y, t)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) with hF'_def
  have hfderivGs : ContDiff ℝ ∞ (fderiv ℝ Gs) := hGs.fderiv_right (by simp)
  have hF'_smooth : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => (fderiv ℝ Gs p).comp
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) :=
    hfderivGs.clm_comp (contDiff_const (c := ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ))
  have hcompact : IsCompact (Metric.closedBall y₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall y₀ 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    (f := fun p : (Fin n → ℝ) × ℝ => (fderiv ℝ Gs p).comp
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ))
    hF'_smooth.continuous.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun y t => G y t) (F' := F') (a := 0) (b := 1)
    (s := Metric.closedBall y₀ 1) (bound := fun _ => C) (μ := volume)
    (Metric.closedBall_mem_nhds y₀ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun y => ?_
    have hcont : Continuous (fun t : ℝ => Gs (y, t)) :=
      hGs.continuous.comp ((continuous_const : Continuous (fun _ : ℝ => y)).prodMk continuous_id)
    exact hcont.aestronglyMeasurable
  · exact (hGs.continuous.comp ((continuous_const : Continuous (fun _ : ℝ => y₀)).prodMk
      continuous_id)).continuousOn.intervalIntegrable
  · have hcont := hF'_smooth.continuous.comp
      ((continuous_const : Continuous (fun _ : ℝ => y₀)).prodMk continuous_id)
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht y hy
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact ⟨le_of_lt ht.1, ht.2⟩
    exact hC (y, t) ⟨hy, ht'⟩
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t y _ => ?_
    have hd : HasFDerivAt Gs (fderiv ℝ Gs (y, t)) (y, t) :=
      (hGs.differentiable (by simp) (y, t)).hasFDerivAt
    have h := HasFDerivAt.comp (𝕜 := ℝ) (f := fun z : Fin n → ℝ => (z, t))
      (g := Gs) (g' := fderiv ℝ Gs (y, t))
      (f' := ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) y hd
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (E := Fin n → ℝ) (F := ℝ) y t)
    simpa only [hF'_def, Function.comp_def] using h

/-- Auxiliary result: smoothness of the parameter integral of a jointly smooth function on
`ℝ^n × ℝ`, at every finite order. -/
private theorem contDiff_integral_nat (n : ℕ) :
    ∀ (k : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {G : (Fin n → ℝ) → ℝ → F},
      ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2) →
      ContDiff ℝ k (fun y : Fin n → ℝ => ∫ t in (0 : ℝ)..1, G y t) := by
  intro k
  induction k with
  | zero =>
    intro F _ _ _ G hG
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun y₀ =>
      (hasFDerivAt_parameterIntegral hG y₀).differentiableAt.continuousAt)
  | succ k ih =>
    intro F _ _ _ G hG
    set Gs : (Fin n → ℝ) × ℝ → F := fun p => G p.1 p.2 with hGs_def
    have hGs : ContDiff ℝ ∞ Gs := by simpa only [hGs_def] using hG
    have hHderiv : ∀ y : Fin n → ℝ, HasFDerivAt (fun y : Fin n → ℝ => ∫ t in (0 : ℝ)..1, G y t)
        (∫ t in (0 : ℝ)..1, (fderiv ℝ Gs (y, t)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) y :=
      fun y => hasFDerivAt_parameterIntegral hG y
    have hfderiv : fderiv ℝ (fun y : Fin n → ℝ => ∫ t in (0 : ℝ)..1, G y t) =
        fun y : Fin n → ℝ => ∫ t in (0 : ℝ)..1,
          (fderiv ℝ Gs (y, t)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) := by
      funext y
      exact (hHderiv y).fderiv
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by simp, contDiff_succ_iff_fderiv]
    refine ⟨fun y => (hHderiv y).differentiableAt, by simp, ?_⟩
    rw [hfderiv]
    have hG' : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ =>
        (fderiv ℝ Gs p).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) :=
      (hGs.fderiv_right (by simp)).clm_comp
        (contDiff_const (c := ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ))
    have h := ih (F := (Fin n → ℝ) →L[ℝ] F)
      (G := fun y t => (fderiv ℝ Gs (y, t)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) hG'
    simpa only [Prod.mk.eta] using h

/-- Smooth parameter integration: for a jointly smooth function `G` on `ℝ^n × ℝ` with values in a
finite-dimensional real normed space, the integral `y ↦ ∫ t in (0,1], G (y, t)` is smooth. -/
theorem contDiff_integral {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : (Fin n → ℝ) → ℝ → F}
    (hG : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => G p.1 p.2)) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => ∫ t in (0 : ℝ)..1, G y t) :=
  contDiff_infty.mpr fun k => contDiff_integral_nat n k hG

/-- Auxiliary result for [kallenberg2021], Theorem 35.5: a smooth function `φ` on `ℝ^n` admits, at
each point `a`, a decomposition `φ y = φ a + ∑ i, (y i - a i) h i y` with `h i` smooth, such that
`h i a = ∂_i φ(a)` and `∂_j (h i)(a) = ∂_j ∂_i φ(a) / 2`. -/
theorem factor {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (a : Fin n → ℝ) :
    ∃ h : Fin n → (Fin n → ℝ) → ℝ,
      (∀ i, ContDiff ℝ ∞ (h i)) ∧
      (∀ y, φ y = φ a + ∑ i, (y i - a i) * h i y) ∧
      (∀ i, h i a = partialDeriv i φ a) ∧
      ∀ i j, partialDeriv j (h i) a = partialDeriv j (partialDeriv i φ) a / 2 := by
  have hφ_deriv : ∀ i : Fin n, ContDiff ℝ ∞ (partialDeriv i φ) := fun i =>
    Kallenberg.Internal.StochasticCalculus.contDiff_partialDeriv i hφ (by simp)
  have hψ : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => a + p.2 • (p.1 - a)) := by
    have h1 : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => p.1 - a) :=
      contDiff_fst.sub contDiff_const
    have h2 : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ => p.2) := contDiff_snd
    exact contDiff_const.add (h2.smul h1)
  refine ⟨fun i y => ∫ t in (0 : ℝ)..1, partialDeriv i φ (a + t • (y - a)), ?_, ?_, ?_, ?_⟩
  · -- smoothness
    intro i
    have hG : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ =>
        partialDeriv i φ (a + p.2 • (p.1 - a))) := (hφ_deriv i).comp hψ
    simpa only [Prod.mk.eta] using contDiff_integral (G := fun y t =>
      partialDeriv i φ (a + t • (y - a))) hG
  · -- first-order decomposition
    intro y
    set γ : ℝ → (Fin n → ℝ) := fun t => a + t • (y - a) with hγ
    have hγ_deriv (t : ℝ) : HasDerivAt γ (y - a) t := by
      have h : HasDerivAt (fun s : ℝ => s • (y - a)) ((1 : ℝ) • (y - a)) t :=
        (hasDerivAt_id (𝕜 := ℝ) t).smul_const (y - a)
      have h2 := h.const_add a
      simpa only [hγ, one_smul] using h2
    have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ => φ (γ s))
        (∑ i, (y i - a i) * partialDeriv i φ (γ t)) t := by
      have hφ_at : HasFDerivAt φ (fderiv ℝ φ (γ t)) (γ t) :=
        (hφ.differentiable (by simp) (γ t)).hasFDerivAt
      have h1 := hφ_at.comp_hasDerivAt t (hγ_deriv t)
      have h2 : (fderiv ℝ φ (γ t)) (y - a) =
          ∑ i, (y i - a i) * partialDeriv i φ (γ t) := by
        rw [Kallenberg.Internal.StochasticCalculus.fderiv_eq_sum_partialDeriv (γ t) (y - a)]
        simp only [Pi.sub_apply]
      simpa only [Function.comp_def, h2] using h1
    have hγ_cont : Continuous γ := by
      rw [hγ]
      have h : Continuous (fun s : ℝ => s • (y - a)) :=
        (continuous_id : Continuous (fun s : ℝ => s)).smul
          (continuous_const : Continuous (fun _ : ℝ => y - a))
      convert continuous_const.add h using 1
    have hsum_cont : Continuous (fun t : ℝ => ∑ i, (y i - a i) * partialDeriv i φ (γ t)) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((hφ_deriv i).continuous.comp hγ_cont)
    have hint : IntervalIntegrable (fun t : ℝ => ∑ i, (y i - a i) * partialDeriv i φ (γ t))
        volume 0 1 := hsum_cont.intervalIntegrable 0 1
    have hFTC : ∫ t in (0 : ℝ)..1, (∑ i, (y i - a i) * partialDeriv i φ (γ t))
        = φ (γ 1) - φ (γ 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => φ (γ s))
        (fun t _ => hderiv t) hint
    have hγ1 : γ 1 = y := by simp only [hγ, one_smul, add_sub_cancel]
    have hγ0 : γ 0 = a := by simp only [hγ, zero_smul, add_zero]
    have hsum_int : ∫ t in (0 : ℝ)..1, (∑ i, (y i - a i) * partialDeriv i φ (γ t))
        = ∑ i, (y i - a i) * ∫ t in (0 : ℝ)..1, partialDeriv i φ (a + t • (y - a)) := by
      have h1 : ∫ t in (0 : ℝ)..1, (∑ i, (y i - a i) * partialDeriv i φ (γ t))
          = ∑ i, (y i - a i) * ∫ t in (0 : ℝ)..1, partialDeriv i φ (γ t) := by
        rw [intervalIntegral.integral_finsetSum (s := Finset.univ)]
        · refine Finset.sum_congr rfl fun i _ => ?_
          exact intervalIntegral.integral_const_mul (y i - a i)
            (fun t => partialDeriv i φ (γ t))
        · intro i _
          exact ((continuous_const.mul ((hφ_deriv i).continuous.comp hγ_cont)).intervalIntegrable 0 1)
      simpa only [hγ] using h1
    have hsub : φ y - φ a = ∑ i, (y i - a i) * ∫ t in (0 : ℝ)..1,
        partialDeriv i φ (a + t • (y - a)) := by
      rw [hγ1, hγ0] at hFTC
      rw [← hFTC, hsum_int]
    have h := congrArg (fun z : ℝ => z + φ a) hsub
    simpa [sub_add_cancel, add_comm] using h
  · -- value at the base point
    intro i
    have h0 : ∀ t : ℝ, partialDeriv i φ (a + t • (a - a)) = partialDeriv i φ a := by
      intro t
      simp only [sub_self, smul_zero, add_zero]
    simp only [h0]
    rw [intervalIntegral.integral_const]
    simp
  · -- second derivative at the base point
    intro i j
    have heq_all : ∀ t : ℝ, (fderiv ℝ (fun p : (Fin n → ℝ) × ℝ =>
        partialDeriv i φ (a + p.2 • (p.1 - a))) (a, t)).comp
          (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)
        = t • fderiv ℝ (partialDeriv i φ) a := by
      intro t
      set Gs : (Fin n → ℝ) × ℝ → ℝ := fun p => partialDeriv i φ (a + p.2 • (p.1 - a)) with hGs_def
      have hGs_diff : HasFDerivAt Gs (fderiv ℝ Gs (a, t)) (a, t) :=
        (((hφ_deriv i).comp hψ).differentiable (by simp) (a, t)).hasFDerivAt
      have h2 : HasFDerivAt (fun y : Fin n → ℝ => Gs (y, t))
          ((fderiv ℝ Gs (a, t)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) a := by
        have h := HasFDerivAt.comp (𝕜 := ℝ) (f := fun z : Fin n → ℝ => (z, t))
          (g := Gs) (g' := fderiv ℝ Gs (a, t))
          (f' := ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) a hGs_diff
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) (E := Fin n → ℝ) (F := ℝ) a t)
        simpa only [Function.comp_def] using h
      have hψt : HasFDerivAt (fun y : Fin n → ℝ => a + t • (y - a))
          (t • ContinuousLinearMap.id ℝ (Fin n → ℝ)) a := by
        have hconst : HasFDerivAt (fun _ : Fin n → ℝ => a)
            (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) a := hasFDerivAt_const a a
        have hid : HasFDerivAt (fun y : Fin n → ℝ => y - a)
            (ContinuousLinearMap.id ℝ (Fin n → ℝ)) a := by
          simpa using (hasFDerivAt_id (𝕜 := ℝ) (E := Fin n → ℝ) a).sub hconst
        have hsmul : HasFDerivAt (fun y : Fin n → ℝ => t • (y - a))
            (t • ContinuousLinearMap.id ℝ (Fin n → ℝ)) a := by
          simpa only [Pi.smul_def] using hid.const_smul t
        simpa using hconst.add hsmul
      have hg_diff : HasFDerivAt (partialDeriv i φ) (fderiv ℝ (partialDeriv i φ) (a + t • (a - a)))
          (a + t • (a - a)) :=
        ((hφ_deriv i).differentiable (by simp) _).hasFDerivAt
      have h1 : HasFDerivAt (fun y : Fin n → ℝ => partialDeriv i φ (a + t • (y - a)))
          ((fderiv ℝ (partialDeriv i φ) (a + t • (a - a))).comp
            (t • ContinuousLinearMap.id ℝ (Fin n → ℝ))) a := by
        have h := hg_diff.comp a hψt
        simpa only [Function.comp_def] using h
      have heq := h2.unique h1
      have hψa : a + t • (a - a) = a := by simp
      rw [hψa] at heq
      have hcomp : (fderiv ℝ (partialDeriv i φ) a).comp
          (t • ContinuousLinearMap.id ℝ (Fin n → ℝ)) = t • fderiv ℝ (partialDeriv i φ) a := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
          smul_eq_mul]
        rw [map_smul, smul_eq_mul]
      exact heq.trans hcomp
    have hhi_deriv : HasFDerivAt (fun y : Fin n → ℝ => ∫ t in (0 : ℝ)..1,
        partialDeriv i φ (a + t • (y - a)))
        (∫ t in (0 : ℝ)..1, (fderiv ℝ (fun p : (Fin n → ℝ) × ℝ =>
          partialDeriv i φ (a + p.2 • (p.1 - a))) (a, t)).comp
          (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) a :=
      hasFDerivAt_parameterIntegral (G := fun y t => partialDeriv i φ (a + t • (y - a)))
        (((hφ_deriv i).comp hψ)) a
    have hfderiv_eq : fderiv ℝ (fun y : Fin n → ℝ => ∫ t in (0 : ℝ)..1,
        partialDeriv i φ (a + t • (y - a))) a =
        ∫ t in (0 : ℝ)..1, (fderiv ℝ (fun p : (Fin n → ℝ) × ℝ =>
          partialDeriv i φ (a + p.2 • (p.1 - a))) (a, t)).comp
          (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) := hhi_deriv.fderiv
    have h_int_eq : ∫ t in (0 : ℝ)..1, (fderiv ℝ (fun p : (Fin n → ℝ) × ℝ =>
          partialDeriv i φ (a + p.2 • (p.1 - a))) (a, t)).comp
          (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)
        = ∫ t in (0 : ℝ)..1, t • fderiv ℝ (partialDeriv i φ) a :=
      intervalIntegral.integral_congr fun t _ => heq_all t
    have hint : IntervalIntegrable (fun t : ℝ => t • fderiv ℝ (partialDeriv i φ) a) volume 0 1 := by
      have hcont : Continuous (fun t : ℝ => t • fderiv ℝ (partialDeriv i φ) a) :=
        (continuous_id : Continuous (fun t : ℝ => t)).smul
          (continuous_const : Continuous (fun _ : ℝ => fderiv ℝ (partialDeriv i φ) a))
      exact hcont.intervalIntegrable 0 1
    have hh_fderiv : fderiv ℝ (fun y : Fin n → ℝ => ∫ t in (0 : ℝ)..1,
        partialDeriv i φ (a + t • (y - a))) a
        = ∫ t in (0 : ℝ)..1, t • fderiv ℝ (partialDeriv i φ) a := by
      rw [hfderiv_eq, h_int_eq]
    rw [MeasureTheory.partialDeriv]
    change fderiv ℝ (fun y : Fin n → ℝ => ∫ t in (0 : ℝ)..1,
      partialDeriv i φ (a + t • (y - a))) a (Pi.single j 1) = _
    rw [hh_fderiv, ContinuousLinearMap.intervalIntegral_apply hint (Pi.single j 1)]
    have hstep : ∀ t : ℝ, (t • fderiv ℝ (partialDeriv i φ) a) (Pi.single j 1)
        = t * partialDeriv j (partialDeriv i φ) a := by
      intro t
      rw [MeasureTheory.partialDeriv]
      simp only [smul_apply, smul_eq_mul]
    have hcongr : ∫ t in (0 : ℝ)..1, (t • fderiv ℝ (partialDeriv i φ) a) (Pi.single j 1)
        = ∫ t in (0 : ℝ)..1, t * partialDeriv j (partialDeriv i φ) a :=
      intervalIntegral.integral_congr fun t _ => hstep t
    rw [hcongr, intervalIntegral.integral_mul_const, integral_id]
    ring

end SmoothFactor

end Kallenberg.Internal.StochasticGeometry
