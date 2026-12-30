/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.BoundedRateJumpProcesses
public import Kallenberg.Internal.PureJump.BackwardDerivative
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Probability.Kernel.MeasurableIntegral
import all Kallenberg.Internal.Feller.BoundedRateJumpProcesses

/-! # Bounded rate kernels and exponential semigroups Lemmas for [kallenberg2021], Proposition 17.2, on an arbitrary measurable state space.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.PureJump

open Kallenberg.Internal.Feller

/-! ### The exponential formula for the transition semigroup -/

section Main

variable {S : Type v} [MeasurableSpace S]

private lemma transitionOp_eq_exp_aux {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasOptionalRateKernel.{u, v} μ α) {c : ℝ≥0} (hc : ∀ x, α x Set.univ ≤ c)
    (A : boundedMeasurable S →L[ℝ] boundedMeasurable S)
    (hA : ∀ g x, (A g).1 x = α.jumpGenerator (fun y => g.1 y) x)
    (hμ : ∀ t, IsMarkovKernel (μ t))
    (f : boundedMeasurable S) (a : ℝ≥0) :
    ∀ s ∈ Set.Icc (0 : ℝ) (a : ℝ), ∀ x : S,
      (transitionOpBounded μ f s.toNNReal (hμ s.toNNReal) - NormedSpace.exp (s • A) f).1 x = 0 := by
  have nodeIsFiniteKernel : IsFiniteKernel α := isFiniteKernel_of_bound hc
  have hts : Kernel.IsTransitionSemigroup μ := hα.1
  have hμ0 : μ 0 = Kernel.id := hts.zero
  have nodeCompleteSpace : CompleteSpace (boundedMeasurable S) := completeSpace_boundedMeasurable
  let T : ℝ → boundedMeasurable S := fun s => transitionOpBounded μ f s.toNNReal (hμ s.toNNReal)
  let v : ℝ → boundedMeasurable S := fun s => NormedSpace.exp (s • A) f
  let u : ℝ → boundedMeasurable S := fun s => T s - v s
  have hu_apply (s : ℝ) (x : S) : (u s).1 x = (T s).1 x - (v s).1 x := by
    dsimp [u]
  have hT_deriv (r : ℝ) (hr : 0 ≤ r) (x : S) :
      HasDerivWithinAt (fun s : ℝ => (T s).1 x) ((A (T r)).1 x) (Set.Ici 0) r := by
    have h := (hasDerivWithinAt_semigroup_of_hasOptionalRateKernel hα (f := fun y => f.1 y) f.2
      ⟨‖f‖, fun y => abs_apply_le_norm f y⟩ x).1 r.toNNReal
    rw [Real.coe_toNNReal r hr] at h
    convert h using 1
    · ext s
      dsimp [T]
      rw [transitionOpBounded_apply]
      rfl
    · rw [hA]
      dsimp [T, Kernel.jumpGenerator]
      simp only [transitionOpBounded_apply]
      rfl
  have hv_deriv (r : ℝ) (hr : 0 ≤ r) (x : S) :
      HasDerivAt (fun s : ℝ => (v s).1 x) ((A (v r)).1 x) r := by
    dsimp [v]
    exact hasDerivAt_exp_smul_const_apply A f x r
  have hu_deriv (r : ℝ) (hr : 0 ≤ r) (x : S) :
      HasDerivWithinAt (fun s : ℝ => (u s).1 x) ((A (u r)).1 x) (Set.Ici 0) r := by
    have hsub := (hT_deriv r hr x).sub (hv_deriv r hr x).hasDerivWithinAt
    have hlin : (A (u r)).1 x = (A (T r)).1 x - (A (v r)).1 x := by
      have hmap : A (u r) = A (T r) - A (v r) := by
        simp [u, v, T, map_sub]
      rw [hmap]
      simp
    rw [hlin]
    exact hsub
  have hu_zero (x : S) : (u 0).1 x = 0 := by
    have hT0 : (T 0).1 x = f.1 x := by
      dsimp [T]
      rw [Real.toNNReal_zero, transitionOpBounded_apply, hμ0]
      change (∫ y, f.1 y ∂Measure.dirac x) = f.1 x
      rw [integral_dirac' f.1 x f.2.stronglyMeasurable]
    have hv0 : (v 0).1 x = f.1 x := by
      dsimp [v]
      rw [zero_smul, NormedSpace.exp_zero]
      simp
    rw [hu_apply, hT0, hv0, sub_self]
  let Cexp : ℝ := Real.exp ((a : ℝ) * ‖A‖)
  let M : ℝ := (1 + Cexp) * ‖f‖
  have hM_nonneg : 0 ≤ M := by
    dsimp [M, Cexp]
    exact mul_nonneg (by linarith [Real.exp_pos ((a : ℝ) * ‖A‖)]) (norm_nonneg f)
  have hT_bound (s : ℝ) (x : S) : |(T s).1 x| ≤ ‖f‖ := by
    dsimp [T]
    rw [transitionOpBounded_apply]
    exact abs_transitionOpBounded_le μ f s.toNNReal (hμ s.toNNReal) x
  have hv_bound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (a : ℝ)) (x : S) :
      |(v s).1 x| ≤ Cexp * ‖f‖ := by
    have hs0 : 0 ≤ s := hs.1
    have hsa : s ≤ (a : ℝ) := hs.2
    calc
      |(v s).1 x| ≤ ‖v s‖ := abs_apply_le_norm (v s) x
      _ = ‖NormedSpace.exp (s • A) f‖ := rfl
      _ ≤ ‖NormedSpace.exp (s • A)‖ * ‖f‖ := (NormedSpace.exp (s • A)).le_opNorm f
      _ ≤ Real.exp ‖s • A‖ * ‖f‖ := by
        gcongr
        exact norm_exp_le_exp_norm_clm (s • A)
      _ ≤ Cexp * ‖f‖ := by
        gcongr
        · dsimp [Cexp]
          apply Real.exp_le_exp.mpr
          calc
            ‖s • A‖ ≤ ‖s‖ * ‖A‖ := norm_smul_le s A
            _ = s * ‖A‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hs0]
            _ ≤ (a : ℝ) * ‖A‖ := mul_le_mul_of_nonneg_right hsa (norm_nonneg A)
  have h0_bound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (a : ℝ)) (x : S) :
      |(u s).1 x| ≤ M := by
    rw [hu_apply]
    calc
      |(T s).1 x - (v s).1 x| ≤ |(T s).1 x| + |(v s).1 x| := abs_sub _ _
      _ ≤ ‖f‖ + Cexp * ‖f‖ := add_le_add (hT_bound s x) (hv_bound s hs x)
      _ = (1 + Cexp) * ‖f‖ := by ring
      _ = M := by dsimp [M]
  have hbound : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) (a : ℝ), ∀ x : S,
      |(u s).1 x| ≤ M * (2 * (c : ℝ) * s) ^ n / n.factorial := by
    intro n
    induction n with
    | zero =>
        intro s hs x
        simpa using h0_bound s hs x
    | succ n ih =>
        intro s hs x
        let B : ℝ → ℝ := fun r => M * (2 * (c : ℝ) * r) ^ (n + 1) / (n + 1).factorial
        let B' : ℝ → ℝ := fun r => 2 * (c : ℝ) * (M * (2 * (c : ℝ) * r) ^ n / n.factorial)
        have hu_cont : ContinuousOn (fun r : ℝ => (u r).1 x) (Set.Icc 0 (a : ℝ)) := by
          have hci : ContinuousOn (fun r : ℝ => (u r).1 x) (Set.Ici 0) := by
            apply HasDerivWithinAt.continuousOn
            intro r hr
            exact hu_deriv r hr x
          exact hci.mono (Set.Icc_subset_Ici_self)
        have hBoundary : ‖(u 0).1 x‖ ≤ B 0 := by
          rw [hu_zero x, norm_zero]
          dsimp [B]
          have hpow : (2 * (c : ℝ) * 0) ^ (n + 1) = 0 := by
            rw [mul_zero, zero_pow (Nat.succ_ne_zero n)]
          rw [hpow, mul_zero, zero_div]
        have hB : ∀ r : ℝ, HasDerivAt B (B' r) r := by
          intro r
          have hlin : HasDerivAt (fun r : ℝ => 2 * (c : ℝ) * r) (2 * (c : ℝ)) r := by
            simpa using ((hasDerivAt_id r).const_mul (2 * (c : ℝ)))
          have hpow : HasDerivAt (fun r : ℝ => (2 * (c : ℝ) * r) ^ (n + 1))
              ((n + 1 : ℕ) * (2 * (c : ℝ) * r) ^ n * (2 * (c : ℝ))) r := by
            convert hlin.pow (n + 1) using 1
            rfl
          have h := hpow.const_mul (M / (n + 1).factorial)
          have hEq : (fun r : ℝ => (M / (n + 1).factorial) * (2 * (c : ℝ) * r) ^ (n + 1)) = B := by
            funext r
            dsimp [B]
            ring
          rw [hEq] at h
          convert h using 1
          dsimp [B']
          rw [Nat.factorial_succ]
          push_cast
          field_simp
        have hFW := image_norm_le_of_norm_deriv_right_le_deriv_boundary
          (f := fun r : ℝ => (u r).1 x)
          (f' := fun r : ℝ => (A (u r)).1 x)
          (B := B) (B' := B')
          hu_cont
          (fun r hr => (hu_deriv r hr.1 x).mono (Set.Ici_subset_Ici.mpr hr.1))
          hBoundary
          hB
          (fun r hr => by
            have hr0 : 0 ≤ r := hr.1
            have hC : 0 ≤ M * (2 * (c : ℝ) * r) ^ n / n.factorial := by
              apply div_nonneg
              · apply mul_nonneg hM_nonneg
                apply pow_nonneg
                have hc0 : (0 : ℝ) ≤ c := c.coe_nonneg
                positivity
              · exact Nat.cast_nonneg _
            have hgC : ∀ y, |(u r).1 y| ≤ M * (2 * (c : ℝ) * r) ^ n / n.factorial :=
              ih r (Set.Ico_subset_Icc_self hr)
            have h := abs_jumpGenerator_le α hc hC hgC x
            rw [Real.norm_eq_abs, hA (u r) x]
            exact h)
        have hres := hFW hs
        rw [Real.norm_eq_abs] at hres
        simpa [B] using hres
  intro s hs x
  have hlim : Tendsto (fun n : ℕ => M * (2 * (c : ℝ) * s) ^ n / n.factorial) atTop (𝓝 0) := by
    have h := FloorSemiring.tendsto_pow_div_factorial_atTop (2 * (c : ℝ) * s)
    have hconst : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
    have hm := hconst.mul h
    simpa [mul_div_assoc, mul_zero] using hm
  have hle : |(u s).1 x| ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards with n
    exact hbound n s hs x
  have habs : |(u s).1 x| = 0 := le_antisymm hle (abs_nonneg _)
  have hu_eq : (u s).1 x = 0 := abs_eq_zero.mp habs
  simpa [u] using hu_eq

/-- [kallenberg2021], Proposition 17.2: a uniformly bounded rate kernel defines a bounded generator
on bounded measurable functions, with operator-norm exponential equal to the transition semigroup.
-/
theorem transitionOp_eq_exp_of_hasOptionalRateKernel {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    {c : ℝ≥0} (hc : ∀ x, α x Set.univ ≤ c) :
    ∃ A : boundedMeasurable S →L[ℝ] boundedMeasurable S,
      (∀ f x, (A f).1 x = α.jumpGenerator (fun y => f.1 y) x) ∧
      ∀ (t : ℝ≥0) (f : boundedMeasurable S) (x : S),
        (expSemigroup A t f).1 x = (μ t).transitionOp (fun y => f.1 y) x := by
  have nodeIsFiniteKernel : IsFiniteKernel α := isFiniteKernel_of_bound hc
  have hts : Kernel.IsTransitionSemigroup μ := hα.1
  let hμ : ∀ t, IsMarkovKernel (μ t) := hts.isMarkovKernel
  let A : boundedMeasurable S →L[ℝ] boundedMeasurable S := jumpOp α c hc
  refine ⟨A, fun f x => jumpOp_apply α c hc f x, ?_⟩
  intro t f x
  have h := transitionOp_eq_exp_aux (μ := μ) (α := α) hα hc A
    (fun g x => jumpOp_apply α c hc g x) hμ f t (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩ x
  rw [Real.toNNReal_coe] at h
  have hEq : (transitionOpBounded μ f t (hμ t)).1 x = (NormedSpace.exp ((t : ℝ) • A) f).1 x := by
    simpa [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply, sub_eq_zero] using h
  rw [transitionOpBounded_apply] at hEq
  exact hEq.symm

set_option maxHeartbeats 400000 in -- uniform convergence of the exponential series is expensive to elaborate
/-- [kallenberg2021], Proposition 17.2: for a bounded measurable function, the exponential series of
iterated jump generators converges uniformly on the state space to the transition operator. -/
theorem tendstoUniformly_sum_jumpGenerator_of_hasOptionalRateKernel
    {S : Type v} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasOptionalRateKernel.{u, v} μ α) {c : ℝ≥0} (hc : ∀ x, α x Set.univ ≤ c)
    {f : S → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ x, |f x| ≤ C) (t : ℝ≥0) :
    TendstoUniformly
      (fun (N : ℕ) x ↦ ∑ n ∈ Finset.range N,
        (t : ℝ) ^ n / n.factorial * (α.jumpGenerator^[n] f) x)
      ((μ t).transitionOp f) atTop := by
  obtain ⟨A, hA, hAeq⟩ := transitionOp_eq_exp_of_hasOptionalRateKernel hα hc
  have nodeCompleteSpace : CompleteSpace (boundedMeasurable S) := completeSpace_boundedMeasurable
  let F : boundedMeasurable S := mkBoundedMeasurable f hf hfb
  have hF_apply : ∀ x, F.1 x = f x := fun x => mkBoundedMeasurable_apply f hf hfb x
  let partialSum : ℕ → boundedMeasurable S := fun N =>
    ∑ n ∈ Finset.range N, ((t : ℝ) ^ n / n.factorial) • (A ^ n) F
  have hA_pow_apply : ∀ (n : ℕ) (x : S), ((A ^ n) F).1 x = (α.jumpGenerator^[n] f) x := by
    intro n
    induction n with
    | zero =>
        intro x
        simp [hF_apply]
    | succ n ih =>
        intro x
        have hfun : (fun y => ((A ^ n) F).1 y) = α.jumpGenerator^[n] f := funext ih
        calc
          ((A ^ (n + 1)) F).1 x = (A ((A ^ n) F)).1 x := by
            rw [pow_succ', mul_apply_eq_comp]
          _ = α.jumpGenerator (fun y => ((A ^ n) F).1 y) x := hA _ x
          _ = α.jumpGenerator (α.jumpGenerator^[n] f) x := by rw [hfun]
          _ = (α.jumpGenerator^[n + 1] f) x := by rw [Function.iterate_succ_apply']
  have hpartial_apply (N : ℕ) (x : S) :
      (partialSum N).1 x =
        ∑ n ∈ Finset.range N, (t : ℝ) ^ n / n.factorial * (α.jumpGenerator^[n] f) x := by
    let ev : boundedMeasurable S →ₗ[ℝ] ℝ :=
      { toFun := fun G => G.1 x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change ev (partialSum N) = _
    dsimp [partialSum]
    rw [map_sum ev]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_smul ev, smul_eq_mul]
    change (t : ℝ) ^ n / n.factorial * ((A ^ n) F).1 x = _
    rw [hA_pow_apply n x]
  have hsumOp : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((t : ℝ) • A) ^ n)
      (expSemigroup A t) := by
    dsimp [expSemigroup]
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((t : ℝ) • A)
  let evalF : (boundedMeasurable S →L[ℝ] boundedMeasurable S) →L[ℝ] boundedMeasurable S :=
    ContinuousLinearMap.apply ℝ (boundedMeasurable S) F
  have hsumPartial : HasSum (fun n : ℕ => ((t : ℝ) ^ n / n.factorial) • ((A ^ n) F))
      (expSemigroup A t F) := by
    have hsmul_pow : ∀ n : ℕ, ((t : ℝ) • A) ^ n = (t : ℝ) ^ n • A ^ n := fun n =>
      smul_pow (t : ℝ) A n
    have h := hsumOp.mapL evalF
    have hEqFun : (fun n : ℕ => evalF (((n.factorial : ℝ)⁻¹) • ((t : ℝ) • A) ^ n)) =
        fun n : ℕ => ((t : ℝ) ^ n / n.factorial) • ((A ^ n) F) := by
      funext n
      dsimp [evalF]
      rw [hsmul_pow n, smul_smul]
      change (((n.factorial : ℝ)⁻¹ * (t : ℝ) ^ n) • A ^ n) F =
        ((t : ℝ) ^ n / n.factorial) • ((A ^ n) F)
      change (((n.factorial : ℝ)⁻¹ * (t : ℝ) ^ n) • ((A ^ n) F)) =
        ((t : ℝ) ^ n / n.factorial) • ((A ^ n) F)
      congr 1
      rw [div_eq_mul_inv, mul_comm]
    have hEqVal : evalF (expSemigroup A t) = expSemigroup A t F := by
      dsimp [evalF]
    rw [hEqFun, hEqVal] at h
    exact h
  have hsumTendsto : Tendsto partialSum atTop (𝓝 (expSemigroup A t F)) := by
    simpa [partialSum] using hsumPartial.tendsto_sum_nat
  have hunif : TendstoUniformly (fun N x => (partialSum N).1 x)
      (fun x => (expSemigroup A t F).1 x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hev : ∀ᶠ N in atTop, dist (expSemigroup A t F) (partialSum N) < ε := by
      have h := (Metric.tendsto_nhds.mp hsumTendsto) ε hε
      filter_upwards [h] with N hN
      rwa [dist_comm]
    filter_upwards [hev] with N hN
    intro x
    calc
      dist ((expSemigroup A t F).1 x) ((partialSum N).1 x)
          = |(expSemigroup A t F).1 x - (partialSum N).1 x| := by rw [Real.dist_eq]
      _ = |((expSemigroup A t F - partialSum N).1 x)| := by
            congr 1
      _ ≤ ‖expSemigroup A t F - partialSum N‖ := abs_apply_le_norm _ x
      _ = dist (expSemigroup A t F) (partialSum N) := by rw [dist_eq_norm]
      _ < ε := hN
  have hfun : (fun (N : ℕ) x => (partialSum N).1 x) =
      fun (N : ℕ) x => ∑ n ∈ Finset.range N, (t : ℝ) ^ n / n.factorial *
        (α.jumpGenerator^[n] f) x := by
    funext N x
    exact hpartial_apply N x
  have hright : (fun x => (expSemigroup A t F).1 x) = (μ t).transitionOp f := by
    funext x
    exact hAeq t F x
  rw [hfun, hright] at hunif
  exact hunif

end Main

end Kallenberg.Internal.PureJump
