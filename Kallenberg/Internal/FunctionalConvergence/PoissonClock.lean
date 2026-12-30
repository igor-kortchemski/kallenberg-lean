/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.PointProcesses.PoissonLaplaceMoments
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.PointProcesses.PoissonLaplaceMoments
import Kallenberg.Internal.PointProcesses.PoissonLaw
import Kallenberg.Internal.Feller.ExpSemigroup
import Kallenberg.Internal.Feller.ZeroAtInfty
import Kallenberg.Feller.Semigroup
import Kallenberg.Markov.ProcessLaws
import Kallenberg.Internal.Feller.PseudoPoissonExistence
import Kallenberg.Internal.FunctionalConvergence.MeshAverage
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Auxiliary results: Quantitative time change to a pseudo-Poisson chain

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.MarkovChainLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.FunctionalConvergence.PoissonClock

private lemma evalOnePointCLM_coe {S : Type*} [TopologicalSpace S] [R1Space S] (x : S) (f : C₀(S, ℝ)) :
    Kallenberg.Internal.Feller.evalOnePointCLM (x : OnePoint S) f = f x := by
  simp [Kallenberg.Internal.Feller.evalOnePointCLM]

private lemma standardBorelSpace_of_locallyCompactSpace {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] :
    StandardBorelSpace S := by
  have : PolishSpace S := Kallenberg.Internal.Measure.polishSpace_of_locallyCompact S
  infer_instance

/-- The powers of an operator whose action is given by the transition operator of a Markov kernel
act by the transition operators of the powers of the kernel. -/
theorem pow_apply_eq_transitionOp_pow {S : Type u} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hu : ∀ f x, U f x = κ.transitionOp f x) (n : ℕ) (f : C₀(S, ℝ)) :
    (U ^ n) f = fun x => (κ ^ n).transitionOp f x := by
  induction n with
  | zero =>
      funext x
      rw [pow_zero, pow_zero]
      change f x = (Kernel.id : Kernel S S).transitionOp f x
      rw [Kernel.transitionOp, Kernel.id_apply]
      exact (integral_dirac' (fun y : S => f y) x f.continuous.stronglyMeasurable).symm
  | succ n ih =>
      funext x
      have hcomp : κ ^ (n + 1) = (κ ^ n) ∘ₖ κ := by
        rw [pow_succ]
        rfl
      rw [pow_succ', mul_apply_eq_comp, hu, hcomp]
      have hpow : IsMarkovKernel (κ ^ n) := Kallenberg.Internal.JumpProcess.isMarkovKernel_pow κ n
      have hint : Integrable (fun y : S => f y) (((κ ^ n) ∘ₖ κ) x) := by
        refine Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ fun y => ?_)
        simpa [Real.norm_eq_abs] using Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f y
      unfold Kernel.transitionOp
      rw [ih, Kernel.integral_comp hint]
      rfl

private lemma integral_comp_eq_transitionOp {S : Type u} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} (hm : ∀ t, Measurable (X t)) {μ : ℝ≥0 → Kernel S S}
    (htrans : HasTransitionKernels X (Filtration.induced X hm) (fun s t ↦ μ (t - s)) P)
    {x : S} (h0 : P.map (X 0) = Measure.dirac x) (t : ℝ≥0) (f : C₀(S, ℝ)) :
    (∫ ω, f (X t ω) ∂P) = (μ t).transitionOp f x := by
  have hmap : P.map (X t) = μ t x := by
    have h := Kallenberg.map_eq_bind_initial (μ := μ) (X := X) (𝓕 := Filtration.induced X hm) (P := P) htrans t
    rw [h, h0]
    exact Measure.dirac_bind (μ t).measurable x
  unfold Kernel.transitionOp
  rw [← hmap]
  exact (integral_map (hm t).aemeasurable (f.continuous.aestronglyMeasurable)).symm

private lemma integral_eq_tsum_of_isPseudoPoisson {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hu : ∀ f x, U f x = κ.transitionOp f x) {h : ℝ≥0} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → S} {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ}
    (hm : ∀ t, Measurable (X t)) (hX : IsPseudoPoisson X Y N κ h⁻¹ P) {x : S}
    (h0 : HasLaw (X 0) (Measure.dirac x) P) (t : ℝ≥0) (f : C₀(S, ℝ)) :
    (∫ ω, f (X t ω) ∂P) = ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight (t / h) n * ((U ^ n) f x) := by
  let _hSB : StandardBorelSpace S := standardBorelSpace_of_locallyCompactSpace
  obtain ⟨μ, -, htrans, hseries⟩ :=
    Kallenberg.Internal.Feller.exists_semigroup_of_isPseudoPoisson (S := S) (P := P) hm hX
  have hInt := integral_comp_eq_transitionOp hm htrans h0.map_eq t f
  have hdivNN : ((t / h : ℝ≥0) : ℝ) = ((h⁻¹ : ℝ≥0) : ℝ) * (t : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_inv, div_eq_mul_inv, mul_comm]
  have hmu : HasSum (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight (t / h) n * ((U ^ n) f x))
      ((μ t).transitionOp f x) := by
    have hfbdd : ∃ C, ∀ x : S, |f x| ≤ C := ⟨‖f‖, fun y => by
      simpa [Real.norm_eq_abs] using Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f y⟩
    have hs := hseries t (fun y : S => f y) f.measurable hfbdd x
    refine hs.congr_fun (fun n => ?_)
    have hpow := congrFun (pow_apply_eq_transitionOp_pow hu n f) x
    simp only [Kallenberg.Internal.PointProcesses.poissonWeight, hdivNN, hpow]
  rw [hInt]
  exact hmu.tsum_eq.symm

private lemma norm_pow_sub_pow_le_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : E →L[ℝ] E) (hU : ‖U‖ ≤ 1) {h : ℝ} (B : E →L[ℝ] E) (hB : U - 1 = h • B)
    (f : E) {j k : ℕ} (hjk : j ≤ k) :
    ‖(U ^ k) f - (U ^ j) f‖ ≤ ((k - j : ℕ) : ℝ) * |h| * ‖B f‖ := by
  have hstep (n : ℕ) : (U ^ (n + 1)) f - (U ^ n) f = (U ^ n) ((U - 1) f) := by
    rw [pow_succ, mul_apply_eq_comp]
    rw [sub_apply, one_apply_eq_self, map_sub]
  have htel : (U ^ k) f - (U ^ j) f =
      ∑ i ∈ Finset.range (k - j), ((U ^ (j + i + 1)) f - (U ^ (j + i)) f) := by
    have h := Finset.sum_range_sub (fun i => (U ^ (j + i)) f) (k - j)
    rw [Nat.add_sub_of_le hjk, add_zero] at h
    simp_rw [← Nat.add_assoc] at h
    exact h.symm
  calc
    ‖(U ^ k) f - (U ^ j) f‖
        = ‖∑ i ∈ Finset.range (k - j), ((U ^ (j + i + 1)) f - (U ^ (j + i)) f)‖ := by rw [htel]
    _ ≤ ∑ i ∈ Finset.range (k - j), ‖(U ^ (j + i + 1)) f - (U ^ (j + i)) f‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (k - j), (|h| * ‖B f‖) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hstep (j + i)]
          calc
            ‖(U ^ (j + i)) ((U - 1) f)‖
                = ‖(U ^ (j + i)) ((h • B) f)‖ := by rw [hB]
            _ = ‖(U ^ (j + i)) (h • B f)‖ := by rw [smul_apply]
            _ = ‖h • (U ^ (j + i)) (B f)‖ := by rw [map_smul]
            _ = |h| * ‖(U ^ (j + i)) (B f)‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ |h| * ‖B f‖ := by
                  gcongr
                  calc
                    ‖(U ^ (j + i)) (B f)‖ ≤ ‖U ^ (j + i)‖ * ‖B f‖ :=
                      ContinuousLinearMap.le_opNorm _ _
                    _ ≤ 1 * ‖B f‖ := by gcongr; exact MeshAverage.norm_pow_le_one U hU (j + i)
                    _ = ‖B f‖ := one_mul _
    _ = ((k - j : ℕ) : ℝ) * (|h| * ‖B f‖) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((k - j : ℕ) : ℝ) * |h| * ‖B f‖ := by ring

private lemma norm_pow_sub_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : E →L[ℝ] E) (hU : ‖U‖ ≤ 1) {h : ℝ} (B : E →L[ℝ] E) (hB : U - 1 = h • B)
    (f : E) (j k : ℕ) :
    ‖(U ^ j) f - (U ^ k) f‖ ≤ |(j : ℝ) - (k : ℝ)| * |h| * ‖B f‖ := by
  rcases le_total j k with hjk | hkj
  · have h := norm_pow_sub_pow_le_of_le U hU B hB f hjk
    have hcast : ((k - j : ℕ) : ℝ) = |(j : ℝ) - (k : ℝ)| := by
      rw [Nat.cast_sub hjk, abs_sub_comm, abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast hjk)
    rw [norm_sub_rev, ← hcast]
    exact h
  · have h := norm_pow_sub_pow_le_of_le U hU B hB f hkj
    have hcast : ((j - k : ℕ) : ℝ) = |(j : ℝ) - (k : ℝ)| := by
      rw [Nat.cast_sub hkj, abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast hkj)
    rwa [hcast] at h

private lemma summable_poissonWeight_mul_sq_sub (r : ℝ≥0) :
    Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n * ((n : ℝ) - (r : ℝ)) ^ 2) := by
  have h1 := Kallenberg.Internal.PointProcesses.summable_poissonWeight_mul_sq r
  have h2 := (Kallenberg.Internal.PointProcesses.summable_poissonWeight_mul_id r).mul_left (2 * (r : ℝ))
  have h3 := (Kallenberg.Internal.PointProcesses.summable_poissonWeight r).mul_left ((r : ℝ) ^ 2)
  have h := (h1.sub h2).add h3
  convert h using 1
  funext n
  ring

private lemma tsum_poissonWeight_mul_sq_sub (r : ℝ≥0) :
    ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * ((n : ℝ) - (r : ℝ)) ^ 2 = (r : ℝ) := by
  have h1 := (Kallenberg.Internal.PointProcesses.summable_poissonWeight_mul_sq r).hasSum
  have h2 := (Kallenberg.Internal.PointProcesses.summable_poissonWeight_mul_id r).hasSum.mul_left (2 * (r : ℝ))
  have h3 := (Kallenberg.Internal.PointProcesses.hasSum_poissonWeight r).mul_left ((r : ℝ) ^ 2)
  have h := (h1.sub h2).add h3
  have hsum_eq : (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n * ((n : ℝ) - (r : ℝ)) ^ 2) =
      fun n => (Kallenberg.Internal.PointProcesses.poissonWeight r n * (n : ℝ) ^ 2 -
        (2 * (r : ℝ)) * (Kallenberg.Internal.PointProcesses.poissonWeight r n * (n : ℝ))) +
        (r : ℝ) ^ 2 * Kallenberg.Internal.PointProcesses.poissonWeight r n := by
    funext n
    ring
  rw [hsum_eq, h.tsum_eq]
  rw [Kallenberg.Internal.PointProcesses.tsum_poissonWeight_mul_sq,
    Kallenberg.Internal.PointProcesses.tsum_poissonWeight_mul_id]
  ring

private lemma summable_poissonWeight_mul_abs_sub (r : ℝ≥0) :
    Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n * |(n : ℝ) - (r : ℝ)|) := by
  have hbase : Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n * ((n : ℝ) - (r : ℝ))) := by
    have := (Kallenberg.Internal.PointProcesses.summable_poissonWeight_mul_id r).sub
      ((Kallenberg.Internal.PointProcesses.summable_poissonWeight r).mul_right (r : ℝ))
    convert this using 1
    funext n
    ring
  have habs := hbase.abs
  convert habs using 1
  funext n
  rw [abs_mul, abs_of_nonneg (Kallenberg.Internal.PointProcesses.poissonWeight_nonneg r n)]

private lemma tsum_poissonWeight_mul_abs_sub_le_sqrt (r : ℝ≥0) :
    ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * |(n : ℝ) - (r : ℝ)| ≤
      Real.sqrt (r : ℝ) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with h0 | hpos
  · subst r
    rw [tsum_eq_single 0]
    · simp [Kallenberg.Internal.PointProcesses.poissonWeight]
    · intro n hn
      rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
      simp [Kallenberg.Internal.PointProcesses.poissonWeight, pow_succ]
  · set s : ℝ := Real.sqrt (r : ℝ)
    have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
    have hsq : s ^ 2 = (r : ℝ) := Real.sq_sqrt (by positivity)
    have hpoint (n : ℕ) :
        Kallenberg.Internal.PointProcesses.poissonWeight r n * |(n : ℝ) - (r : ℝ)| ≤
          Kallenberg.Internal.PointProcesses.poissonWeight r n *
            ((((n : ℝ) - (r : ℝ)) ^ 2 + (r : ℝ)) / (2 * s)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Kallenberg.Internal.PointProcesses.poissonWeight_nonneg r n)
      have h := sq_nonneg (|(n : ℝ) - (r : ℝ)| - s)
      rw [sub_sq, sq_abs, hsq] at h
      rw [le_div_iff₀ (by positivity : 0 < 2 * s)]
      nlinarith
    have hs_sub : Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n *
        ((n : ℝ) - (r : ℝ)) ^ 2) := summable_poissonWeight_mul_sq_sub r
    have hs_r : Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n * (r : ℝ)) :=
      (Kallenberg.Internal.PointProcesses.summable_poissonWeight r).mul_right (r : ℝ)
    have hs_add : Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n *
        (((n : ℝ) - (r : ℝ)) ^ 2 + (r : ℝ))) := by
      convert hs_sub.add hs_r using 1
      funext n
      ring
    have hsum_abs : Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n *
        |(n : ℝ) - (r : ℝ)|) := summable_poissonWeight_mul_abs_sub r
    have hsum_major : Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n *
        ((((n : ℝ) - (r : ℝ)) ^ 2 + (r : ℝ)) / (2 * s))) := by
      have := hs_add.mul_right (1 / (2 * s))
      convert this using 1
      funext n
      field_simp [ne_of_gt hs]
    have hle := hsum_abs.tsum_le_tsum hpoint hsum_major
    have htsum_add : ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n *
        (((n : ℝ) - (r : ℝ)) ^ 2 + (r : ℝ)) = (r : ℝ) + (r : ℝ) := by
      have h2 : ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * (r : ℝ) = (r : ℝ) := by
        have := (Kallenberg.Internal.PointProcesses.hasSum_poissonWeight r).mul_right (r : ℝ)
        simpa using this.tsum_eq
      calc ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n *
            (((n : ℝ) - (r : ℝ)) ^ 2 + (r : ℝ))
          = ∑' n : ℕ, (Kallenberg.Internal.PointProcesses.poissonWeight r n * ((n : ℝ) - (r : ℝ)) ^ 2 +
              Kallenberg.Internal.PointProcesses.poissonWeight r n * (r : ℝ)) := by
                congr 1
                funext n
                ring
        _ = ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * ((n : ℝ) - (r : ℝ)) ^ 2 +
              ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * (r : ℝ) := hs_sub.tsum_add hs_r
        _ = (r : ℝ) + (r : ℝ) := by rw [tsum_poissonWeight_mul_sq_sub, h2]
    have htsum_major : ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n *
        ((((n : ℝ) - (r : ℝ)) ^ 2 + (r : ℝ)) / (2 * s)) = s := by
      calc ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n *
            ((((n : ℝ) - (r : ℝ)) ^ 2 + (r : ℝ)) / (2 * s))
          = ∑' n : ℕ, (1 / (2 * s)) * (Kallenberg.Internal.PointProcesses.poissonWeight r n *
              (((n : ℝ) - (r : ℝ)) ^ 2 + (r : ℝ))) := by
                congr 1
                funext n
                field_simp [ne_of_gt hs]
        _ = (1 / (2 * s)) * ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n *
              (((n : ℝ) - (r : ℝ)) ^ 2 + (r : ℝ)) := hs_add.tsum_mul_left (1 / (2 * s))
        _ = (1 / (2 * s)) * ((r : ℝ) + (r : ℝ)) := by rw [htsum_add]
        _ = s := by
              rw [← hsq]
              field_simp [ne_of_gt hs]
              ring
    rwa [htsum_major] at hle

/-- For a pseudo-Poisson process `X = Y ∘ N` with chain kernel `κ`, rate `h⁻¹` and initial law
`δ_x`, the expectation of `f (X t)` equals the value at `x` of
`expSemigroup ((h : ℝ)⁻¹ • (U - 1)) t f`, where `U` is the transition operator of `κ`. -/
theorem integral_eq_expSemigroup_of_isPseudoPoisson {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
    {U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hu : ∀ f x, U f x = κ.transitionOp f x)
    {h : ℝ≥0} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ}
    (hm : ∀ t, Measurable (X t)) (hX : IsPseudoPoisson X Y N κ h⁻¹ P)
    {x : S} (h0 : HasLaw (X 0) (Measure.dirac x) P) (t : ℝ≥0) (f : C₀(S, ℝ)) :
    (∫ ω, f (X t ω) ∂P) = expSemigroup ((h : ℝ)⁻¹ • (U - 1)) t f x := by
  have hIntTsum := integral_eq_tsum_of_isPseudoPoisson hu hm hX h0 t f
  have hdivR : ((t / h : ℝ≥0) : ℝ) = (h : ℝ)⁻¹ * (t : ℝ) := by
    rw [NNReal.coe_div, div_eq_mul_inv, mul_comm]
  have hexp : HasSum (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight (t / h) n * ((U ^ n) f x))
      (expSemigroup ((h : ℝ)⁻¹ • (U - 1)) t f x) := by
    have hs := Kallenberg.Internal.Feller.hasSum_expSemigroup_smul_sub_one (E := C₀(S, ℝ))
      (K := U) (c := (h : ℝ)⁻¹) (t := t) (F := f)
      (ell := Kallenberg.Internal.Feller.evalOnePointCLM ((x : S) : OnePoint S))
    have hRHS : Kallenberg.Internal.Feller.evalOnePointCLM ((x : S) : OnePoint S)
        (expSemigroup ((h : ℝ)⁻¹ • (U - 1)) t f) =
        expSemigroup ((h : ℝ)⁻¹ • (U - 1)) t f x := by
      simp [Kallenberg.Internal.Feller.evalOnePointCLM]
    rw [hRHS] at hs
    refine hs.congr_fun (fun n => ?_)
    simp only [Kallenberg.Internal.PointProcesses.poissonWeight, hdivR, evalOnePointCLM_coe]
  exact hIntTsum.trans hexp.tsum_eq

/-- Quantitative comparison between the pseudo-Poisson semigroup
`expSemigroup ((h : ℝ)⁻¹ • (U - 1)) t` and the deterministic power `U ^ ⌊t / h⌋₊`, with error at
most `(Real.sqrt ((t : ℝ) * h) + h) * ‖B f‖`. -/
theorem norm_expSemigroup_sub_pow_le {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
    {U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hu : ∀ f x, U f x = κ.transitionOp f x) (hb : ‖U‖ ≤ 1)
    {h : ℝ≥0} (hp : 0 < h) (t : ℝ≥0) (f : C₀(S, ℝ)) :
    let B := (h : ℝ)⁻¹ • (U - 1)
    ‖expSemigroup B t f - (U ^ ⌊t / h⌋₊) f‖ ≤ (Real.sqrt ((t : ℝ) * h) + h) * ‖B f‖ := by
  intro B
  have hC_nonneg : 0 ≤ (Real.sqrt ((t : ℝ) * (h : ℝ)) + (h : ℝ)) * ‖B f‖ := by positivity
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hC_nonneg]
  intro x
  rw [Real.norm_eq_abs]
  have hhpos : 0 < (h : ℝ) := by exact_mod_cast hp
  let r : ℝ≥0 := t / h
  let k : ℕ := ⌊r⌋₊
  have hB : U - 1 = (h : ℝ) • B := by
    dsimp [B]
    calc
      U - 1 = (1 : ℝ) • (U - 1) := (one_smul ℝ (U - 1)).symm
      _ = ((h : ℝ) * (h : ℝ)⁻¹) • (U - 1) := by rw [mul_inv_cancel₀ hhpos.ne']
      _ = (h : ℝ) • ((h : ℝ)⁻¹ • (U - 1)) :=
            (smul_smul (h : ℝ) (h : ℝ)⁻¹ (U - 1)).symm
  have hInvPos : (0 : ℝ≥0) < h⁻¹ := inv_pos.mpr hp
  obtain ⟨Ω, mΩ, P, X, Y, N, hP, hXpp, hm, h0law⟩ :=
    Kallenberg.Internal.Feller.exists_isPseudoPoisson_hasLaw (E := S) κ hInvPos (Measure.dirac x)
  have hExpInt : expSemigroup B t f x = ∫ ω, f (X t ω) ∂P :=
    (integral_eq_expSemigroup_of_isPseudoPoisson (S := S) hu hm hXpp h0law t f).symm
  have hIntTsum : (∫ ω, f (X t ω) ∂P) =
      ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * ((U ^ n) f x) :=
    integral_eq_tsum_of_isPseudoPoisson hu hm hXpp h0law t f
  have hExpTsum : expSemigroup B t f x =
      ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * ((U ^ n) f x) :=
    hExpInt.trans hIntTsum
  have hUbound (n : ℕ) : ‖(U ^ n) f‖ ≤ ‖f‖ := by
    calc ‖(U ^ n) f‖ ≤ ‖U ^ n‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖f‖ := by gcongr; exact MeshAverage.norm_pow_le_one U hb n
      _ = ‖f‖ := one_mul _
  have hsum_Ux : Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n * ((U ^ n) f x)) := by
    refine Summable.of_norm_bounded
      ((Kallenberg.Internal.PointProcesses.summable_poissonWeight r).mul_right ‖f‖) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Kallenberg.Internal.PointProcesses.poissonWeight_nonneg r n)]
    calc Kallenberg.Internal.PointProcesses.poissonWeight r n * |(U ^ n) f x|
        ≤ Kallenberg.Internal.PointProcesses.poissonWeight r n * ‖(U ^ n) f‖ :=
            mul_le_mul_of_nonneg_left (by
              simpa [Real.norm_eq_abs] using
                Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty ((U ^ n) f) x)
              (Kallenberg.Internal.PointProcesses.poissonWeight_nonneg r n)
      _ ≤ Kallenberg.Internal.PointProcesses.poissonWeight r n * ‖f‖ :=
            mul_le_mul_of_nonneg_left (hUbound n) (Kallenberg.Internal.PointProcesses.poissonWeight_nonneg r n)
  have hExpSum : HasSum (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n * ((U ^ n) f x))
      (expSemigroup B t f x) := by
    rw [hExpTsum]
    exact hsum_Ux.hasSum
  have hConstSum : HasSum (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n * ((U ^ k) f x))
      ((U ^ k) f x) := by
    have h := (Kallenberg.Internal.PointProcesses.hasSum_poissonWeight r).mul_right ((U ^ k) f x)
    simpa using h
  have hDiffSum : HasSum (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n *
        (((U ^ n) f x) - ((U ^ k) f x))) (expSemigroup B t f x - ((U ^ k) f x)) := by
    have h := hExpSum.sub hConstSum
    refine h.congr_fun (fun n => ?_)
    ring
  have hC_nonneg' : 0 ≤ (h : ℝ) * ‖B f‖ := by positivity
  have hterm (n : ℕ) : |Kallenberg.Internal.PointProcesses.poissonWeight r n *
        (((U ^ n) f x) - ((U ^ k) f x))| ≤
      Kallenberg.Internal.PointProcesses.poissonWeight r n * ((|(n : ℝ) - (r : ℝ)| + 1) * ((h : ℝ) * ‖B f‖)) := by
    rw [abs_mul, abs_of_nonneg (Kallenberg.Internal.PointProcesses.poissonWeight_nonneg r n)]
    have hpt : |((U ^ n) f x) - ((U ^ k) f x)| ≤ ‖(U ^ n) f - (U ^ k) f‖ := by
      simpa [Real.norm_eq_abs] using Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty
        ((U ^ n) f - (U ^ k) f) x
    have htel : ‖(U ^ n) f - (U ^ k) f‖ ≤ |(n : ℝ) - (k : ℝ)| * (h : ℝ) * ‖B f‖ := by
      simpa [abs_of_pos hhpos] using norm_pow_sub_pow_le U hb B hB f n k
    have hnk : |(n : ℝ) - (k : ℝ)| ≤ |(n : ℝ) - (r : ℝ)| + 1 := by
      have htriangle : |(n : ℝ) - (k : ℝ)| ≤ |(n : ℝ) - (r : ℝ)| + |(r : ℝ) - (k : ℝ)| := by
        calc |(n : ℝ) - (k : ℝ)| = |((n : ℝ) - (r : ℝ)) + ((r : ℝ) - (k : ℝ))| := by ring_nf
          _ ≤ |(n : ℝ) - (r : ℝ)| + |(r : ℝ) - (k : ℝ)| := abs_add_le _ _
      have hfloor : |(r : ℝ) - (k : ℝ)| ≤ 1 :=
        Nat.abs_sub_floor_le (a := (r : ℝ)) (NNReal.coe_nonneg r)
      linarith
    have hbound : |((U ^ n) f x) - ((U ^ k) f x)| ≤
        (|(n : ℝ) - (r : ℝ)| + 1) * ((h : ℝ) * ‖B f‖) := by
      calc |((U ^ n) f x) - ((U ^ k) f x)|
          ≤ |(n : ℝ) - (k : ℝ)| * (h : ℝ) * ‖B f‖ := hpt.trans htel
        _ = |(n : ℝ) - (k : ℝ)| * ((h : ℝ) * ‖B f‖) := by ring
        _ ≤ (|(n : ℝ) - (r : ℝ)| + 1) * ((h : ℝ) * ‖B f‖) :=
            mul_le_mul_of_nonneg_right hnk hC_nonneg'
    exact mul_le_mul_of_nonneg_left hbound (Kallenberg.Internal.PointProcesses.poissonWeight_nonneg r n)
  have hsum_major : Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n *
        ((|(n : ℝ) - (r : ℝ)| + 1) * ((h : ℝ) * ‖B f‖))) := by
    have h1 := summable_poissonWeight_mul_abs_sub r
    have h2 : Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n * (1 : ℝ)) :=
      (Kallenberg.Internal.PointProcesses.summable_poissonWeight r).mul_right 1
    have h3 : Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n *
        |(n : ℝ) - (r : ℝ)| + Kallenberg.Internal.PointProcesses.poissonWeight r n * 1) := h1.add h2
    have h4 := h3.mul_right ((h : ℝ) * ‖B f‖)
    convert h4 using 1
    funext n
    ring
  have hsum_term : Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n *
        (((U ^ n) f x) - ((U ^ k) f x))) := by
    refine Summable.of_norm_bounded hsum_major fun n => ?_
    simpa [Real.norm_eq_abs] using hterm n
  have hsum_term_abs : Summable (fun n : ℕ => |Kallenberg.Internal.PointProcesses.poissonWeight r n *
        (((U ^ n) f x) - ((U ^ k) f x))|) := hsum_term.abs
  have hsum_term_norm : Summable (fun n : ℕ => ‖Kallenberg.Internal.PointProcesses.poissonWeight r n *
        (((U ^ n) f x) - ((U ^ k) f x))‖) := by
    simpa [Real.norm_eq_abs] using hsum_term_abs
  have htsum_plus_one : ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n *
        (|(n : ℝ) - (r : ℝ)| + 1) =
      (∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * |(n : ℝ) - (r : ℝ)|) + 1 := by
    have h1 := summable_poissonWeight_mul_abs_sub r
    have h2 : Summable (fun n : ℕ => Kallenberg.Internal.PointProcesses.poissonWeight r n * (1 : ℝ)) :=
      (Kallenberg.Internal.PointProcesses.summable_poissonWeight r).mul_right 1
    have h1' : ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * (1 : ℝ) = 1 := by
      have := (Kallenberg.Internal.PointProcesses.hasSum_poissonWeight r).mul_right (1 : ℝ)
      simpa using this.tsum_eq
    calc ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * (|(n : ℝ) - (r : ℝ)| + 1)
        = ∑' n : ℕ, (Kallenberg.Internal.PointProcesses.poissonWeight r n * |(n : ℝ) - (r : ℝ)| +
            Kallenberg.Internal.PointProcesses.poissonWeight r n * 1) := by
              congr 1
              funext n
              ring
      _ = (∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * |(n : ℝ) - (r : ℝ)|) +
            ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * 1 := h1.tsum_add h2
      _ = (∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * |(n : ℝ) - (r : ℝ)|) + 1 := by rw [h1']
  have hsqrt_scale : Real.sqrt (r : ℝ) * (h : ℝ) = Real.sqrt ((t : ℝ) * (h : ℝ)) := by
    have hr : (r : ℝ) = (t : ℝ) / (h : ℝ) := by
      simp [r, NNReal.coe_div]
    have h1 : Real.sqrt (r : ℝ) * (h : ℝ) = Real.sqrt ((r : ℝ) * (h : ℝ) ^ 2) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (r : ℝ)), Real.sqrt_sq hhpos.le]
    rw [h1, hr]
    congr 1
    field_simp
  have hstep1 : |expSemigroup B t f x - ((U ^ k) f x)| ≤
      ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n *
        ((|(n : ℝ) - (r : ℝ)| + 1) * ((h : ℝ) * ‖B f‖)) := by
    calc |expSemigroup B t f x - ((U ^ k) f x)|
        = |∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n *
            (((U ^ n) f x) - ((U ^ k) f x))| := by rw [hDiffSum.tsum_eq]
      _ ≤ ∑' n : ℕ, ‖Kallenberg.Internal.PointProcesses.poissonWeight r n *
            (((U ^ n) f x) - ((U ^ k) f x))‖ :=
          norm_tsum_le_tsum_norm hsum_term_norm
      _ = ∑' n : ℕ, |Kallenberg.Internal.PointProcesses.poissonWeight r n *
            (((U ^ n) f x) - ((U ^ k) f x))| := by simp [Real.norm_eq_abs]
      _ ≤ ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n *
            ((|(n : ℝ) - (r : ℝ)| + 1) * ((h : ℝ) * ‖B f‖)) :=
          hsum_term_abs.tsum_le_tsum hterm hsum_major
  have hstep2 : ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n *
        ((|(n : ℝ) - (r : ℝ)| + 1) * ((h : ℝ) * ‖B f‖)) =
      ((∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * |(n : ℝ) - (r : ℝ)|) + 1) *
        ((h : ℝ) * ‖B f‖) := by
    calc ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n *
          ((|(n : ℝ) - (r : ℝ)| + 1) * ((h : ℝ) * ‖B f‖))
        = ∑' n : ℕ, (Kallenberg.Internal.PointProcesses.poissonWeight r n *
            (|(n : ℝ) - (r : ℝ)| + 1)) * ((h : ℝ) * ‖B f‖) := by
              congr 1
              funext n
              ring
      _ = (∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n *
            (|(n : ℝ) - (r : ℝ)| + 1)) * ((h : ℝ) * ‖B f‖) := tsum_mul_right
      _ = ((∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * |(n : ℝ) - (r : ℝ)|) + 1) *
            ((h : ℝ) * ‖B f‖) := by rw [htsum_plus_one]
  calc |expSemigroup B t f x - ((U ^ k) f x)|
      ≤ ∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n *
          ((|(n : ℝ) - (r : ℝ)| + 1) * ((h : ℝ) * ‖B f‖)) := hstep1
    _ = ((∑' n : ℕ, Kallenberg.Internal.PointProcesses.poissonWeight r n * |(n : ℝ) - (r : ℝ)|) + 1) *
          ((h : ℝ) * ‖B f‖) := hstep2
    _ ≤ (Real.sqrt (r : ℝ) + 1) * ((h : ℝ) * ‖B f‖) := by
          apply mul_le_mul_of_nonneg_right _ hC_nonneg'
          linarith [tsum_poissonWeight_mul_abs_sub_le_sqrt r]
    _ = (Real.sqrt ((t : ℝ) * (h : ℝ)) + (h : ℝ)) * ‖B f‖ := by
          rw [← hsqrt_scale]
          ring

end Kallenberg.Internal.FunctionalConvergence.PoissonClock
