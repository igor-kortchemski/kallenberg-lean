/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IteratedKernels
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.MalliavinCalculus.BrownianIntegration
public import Kallenberg.Internal.MalliavinCalculus.KernelPermutation
public import Kallenberg.Internal.MalliavinCalculus.OrderedNorm
public import Kallenberg.Internal.MalliavinCalculus.ProgressiveStep
public import Kallenberg.Internal.MalliavinCalculus.TupleShift
public import Kallenberg.WienerChaos.ChaosExpansion

/-! # Auxiliary results: Iteration over the remaining times

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IteratedIntegrals`.

The first variables of an ordered kernel are integrated one after the other, while the remaining
times stay as parameters. At each step the integral of the sections is replaced by its version that
is progressive jointly with the remaining times. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

local notation "L" => lebesgueNNReal
local notation "πₗ" => (fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ lebesgueNNReal)

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ≥0 m}

/-- The multiple integral of order zero of a constant is this constant. -/
theorem ChaosIteration.kernelIntegral_const (hζ : IsIsonormal ζ P) (c : ℝ) :
    hζ.kernelIntegral (fun _ : Fin 0 → ℝ≥0 ↦ c) =ᵐ[P] fun _ ↦ c := by
  have : IsProbabilityMeasure (πₗ 0) := ⟨by simp⟩
  have hc : MemLp (fun _ : Fin 0 → ℝ≥0 ↦ c) 2 (πₗ 0) := memLp_const c
  have h : tensorOfKernel L (fun _ : Fin 0 → ℝ≥0 ↦ c) = c • pureTensor (Fin.elim0 : Fin 0 → Lp ℝ 2 L) := by
    apply (hilbertTensorPowerLinearIsometryEquivLp (μ := L) 0).injective
    rw [KernelPermutation.equiv_tensorOfKernel hc, map_smul]
    apply Lp.ext
    filter_upwards [hc.coeFn_toLp,
      Lp.coeFn_smul c (hilbertTensorPowerLinearIsometryEquivLp (μ := L) 0 (pureTensor (Fin.elim0 : Fin 0 → Lp ℝ 2 L))),
      hilbertTensorPowerLinearIsometryEquivLp_pureTensor (μ := L) 0 (Fin.elim0 : Fin 0 → Lp ℝ 2 L)] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]
    simp
  unfold IsIsonormal.kernelIntegral
  rw [h]
  exact Kallenberg.multipleWienerItoIntegral_zero hζ c

/-- If `y` is a tuple whose first entries are strictly increasing and below the last one, then `y`
is strictly increasing. -/
private theorem strictMono_of_init {k : ℕ} {y : Fin (k + 1) → ℝ≥0} (h : StrictMono (Fin.init y : Fin k → ℝ≥0))
    (hl : ∀ i, (Fin.init y : Fin k → ℝ≥0) i < y (Fin.last k)) : StrictMono y := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => exact absurd hij (lt_irrefl _)
    | cast i => exact hl i
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd hij (not_lt.2 (Fin.le_last _))
    | cast i => exact h (Fin.castSucc_lt_castSucc_iff.1 hij)

/-- The iteration over the remaining times. The first `k` variables of the kernel `F` are
integrated, and `a s` is the section of `F` at the `r` remaining times `s`. If `U s` is a version of
the integral of `a s` for almost every `s`, then the multiple integral of `F` is an iterated
integral of `U`. -/
private theorem iterate (hζ : IsIsonormal ζ P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (hBc : ∀ᵐ ω ∂P, Continuous (B · ω)) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {n : ℕ} (F : (Fin n → ℝ≥0) → ℝ) (r : ℕ) :
    ∀ (k : ℕ) (e : k + r = n) (a : (Fin r → ℝ≥0) → (Fin k → ℝ≥0) → ℝ) (U : (Fin r → ℝ≥0) → Ω → ℝ),
      MemLp (Function.uncurry a) 2 ((πₗ r).prod (πₗ k)) →
      (∀ s x, a s x ≠ 0 → StrictMono x ∧ StrictMono s ∧ ∀ i j, x i < s j) →
      (∀ᵐ s ∂πₗ r, U s =ᵐ[P] hζ.kernelIntegral (a s)) →
      (∀ z : Fin n → ℝ≥0, a (fun j ↦ z ⟨k + j.val, by omega⟩) (fun i ↦ z ⟨i.val, by omega⟩) = F z) →
      IsIteratedItoIntegral 𝓕 P B U (hζ.kernelIntegral F) := by
  induction r with
  | zero =>
    intro k e a U _ _ hU hF
    obtain rfl : k = n := e
    have haF : a Fin.elim0 = F := by
      funext x
      rw [← hF x]
      congr 1
      exact Subsingleton.elim _ _
    have h0 : U Fin.elim0 =ᵐ[P] hζ.kernelIntegral (a Fin.elim0) := by
      have h1 := hU
      simp only [Measure.pi_of_empty (fun _ : Fin 0 ↦ lebesgueNNReal) Fin.elim0, ae_dirac_eq, eventually_pure] at h1
      exact h1
    rw [haF] at h0
    exact h0.symm
  | succ r ih =>
    intro k e a U ha hs hU hF
    let g : (Fin r → ℝ≥0) → (Fin (k + 1) → ℝ≥0) → ℝ := fun s y ↦
      a (Fin.cons (α := fun _ ↦ ℝ≥0) (y (Fin.last k)) s) (Fin.init (α := fun _ ↦ ℝ≥0) y)
    have hg : MemLp (Function.uncurry g) 2 ((πₗ r).prod (πₗ (k + 1))) := ha.comp_measurePreserving (TupleShift.move r k)
    have hgs : ∀ s y, g s y ≠ 0 → StrictMono y ∧ StrictMono s ∧ ∀ i j, y i < s j := by
      intro s y h
      obtain ⟨h1, h2, h3⟩ := hs _ _ h
      have h4 : ∀ i, (Fin.init y : Fin k → ℝ≥0) i < y (Fin.last k) := fun i ↦ by simpa using h3 i 0
      have h5 : ∀ j, y (Fin.last k) < s j := fun j ↦ by simpa using h2 (Fin.succ_pos j)
      refine ⟨strictMono_of_init h1 h4, fun i j hij ↦ by simpa using h2 (Fin.succ_lt_succ_iff.2 hij), fun i j ↦ ?_⟩
      induction i using Fin.lastCases with
      | last => exact h5 j
      | cast i => exact (h4 i).trans (h5 j)
    obtain ⟨V, hVp, hVj, hVt⟩ := ProgressiveStep.step hζ hBζ hBc h𝓕 hg fun s y h ↦ (hgs s y h).1
    refine ⟨fun z ↦ V (Fin.tail z) (z 0), fun s ↦ hζ.kernelIntegral (g s), ?_, ?_, ?_, ?_⟩
    · simpa only [Fin.tail_cons, Fin.cons_zero] using hVp
    · filter_upwards [(TupleShift.split r).quasiMeasurePreserving.ae hVj, hU] with z h1 h2
      have h3 : (fun x : Fin k → ℝ≥0 ↦ g (Fin.tail z) (Fin.snoc x (z 0))) = a z := by
        funext x
        simp only [g, Fin.snoc_last, Fin.init_snoc]
        rw [Fin.cons_self_tail]
      simp only [h3] at h1
      exact h1.trans h2.symm
    · filter_upwards [hVt] with s h
      simpa only [Fin.tail_cons, Fin.cons_zero] using h.2.2
    · refine ih (k + 1) (by omega) g _ hg hgs (Eventually.of_forall fun s ↦ EventuallyEq.rfl) fun z ↦ ?_
      rw [← hF z]
      change a _ _ = a _ _
      congr 1
      funext j
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [Fin.cons_succ]
        exact congrArg z (Fin.ext (by simp only [Fin.val_succ]; omega))

/-- [kallenberg2021], Theorem 19.16: let `B` be a Brownian motion generated by an isonormal process
`ζ` on `L²(λ)`, with complete induced filtration `𝓕`. For every kernel `f` in `L²(λⁿ)`, the multiple
integral `ζⁿ f` is an iterated Itô integral of the ordered kernel `f̂ = n! f̃ 1_{x₀ < ⋯ < xₙ₋₁}`. -/
theorem isIteratedItoIntegral_orderedKernel_kernelIntegral (hζ : IsIsonormal ζ P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (hBc : ∀ᵐ ω ∂P, Continuous (B · ω)) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) {n : ℕ} {f : (Fin n → ℝ≥0) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun _ : Fin n ↦ lebesgueNNReal)) :
    IsIteratedItoIntegral 𝓕 P B (fun x _ ↦ orderedKernel f x) (hζ.kernelIntegral f) := by
  have : IsProbabilityMeasure (πₗ 0) := ⟨by simp⟩
  rw [← OrderedNorm.integral hζ hf]
  refine iterate hζ hBζ hBc h𝓕 (orderedKernel f) n 0 (Nat.zero_add n) (fun s _ ↦ orderedKernel f s) _ ?_ ?_ ?_ ?_
  · exact (memLp_orderedKernel_and_symmetrizedKernel_ae_eq hf).1.comp_measurePreserving measurePreserving_fst
  · intro s x h
    exact ⟨fun i ↦ i.elim0, Set.mem_of_indicator_ne_zero h, fun i ↦ i.elim0⟩
  · exact Eventually.of_forall fun s ↦ (ChaosIteration.kernelIntegral_const hζ _).symm
  · intro z
    exact congrArg (orderedKernel f) (funext fun j ↦ congrArg z (Fin.ext (Nat.zero_add _)))

end Kallenberg.Internal.MalliavinCalculus
