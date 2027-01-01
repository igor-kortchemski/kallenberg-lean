/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.ProcessEnergy

/-! # Kernels on a space where every measurable set is null or conull -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.MalliavinCalculus.OneDimensionalDomain

variable {Ω T : Type*} {m : MeasurableSpace Ω} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]

/-- If every measurable set is null or conull, a permutation of the coordinates changes a measurable
set of the product space only on a null set. -/
theorem ae_mem_comp_perm_iff (hμ : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → μ A = 0 ∨ μ B = 0) {n : ℕ}
    (p : Equiv.Perm (Fin n)) {E : Set (Fin n → T)} (hE : MeasurableSet E) :
    ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ μ, x ∘ p ∈ E ↔ x ∈ E := by
  rw [MeasurableSpace.pi_eq_generateFrom_projections] at hE
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC E hE _ =>
    obtain ⟨i, A, hA, rfl⟩ := hE
    have hq (j : Fin n) : QuasiMeasurePreserving (Function.eval j) (Measure.pi fun _ : Fin n ↦ μ) μ :=
      Measure.quasiMeasurePreserving_eval (fun _ ↦ μ) j
    rcases hμ A Aᶜ hA hA.compl disjoint_compl_right with h | h
    · have h' := measure_eq_zero_iff_ae_notMem.1 h
      filter_upwards [(hq i).ae h', (hq (p i)).ae h'] with x h1 h2
      exact iff_of_false h2 h1
    · have h' := measure_eq_zero_iff_ae_notMem.1 h
      filter_upwards [(hq i).ae h', (hq (p i)).ae h'] with x h1 h2
      exact iff_of_true (not_not.1 h2) (not_not.1 h1)
  | empty => exact Filter.Eventually.of_forall fun x ↦ Iff.rfl
  | compl E _ ih =>
    filter_upwards [ih] with x hx
    exact not_congr hx
  | iUnion E _ ih =>
    filter_upwards [ae_all_iff.2 ih] with x hx
    simp only [Set.mem_iUnion, hx]

/-- If every measurable set is null or conull, every measurable kernel is symmetric. -/
theorem isSymmetricKernel (hμ : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → μ A = 0 ∨ μ B = 0) {n : ℕ}
    {f : (Fin n → T) → ℝ} (hf : Measurable f) : IsSymmetricKernel μ f := fun p ↦
  Filter.EventuallyEq.of_forall_separating_mem_iff MeasurableSet fun _ hU ↦ ae_mem_comp_perm_iff hμ p (hf hU)

omit [SigmaFinite μ] in
/-- The symmetrization of a symmetric kernel is almost everywhere the kernel itself. -/
theorem symmetrizedKernel_ae_eq {n : ℕ} {f : (Fin n → T) → ℝ} (hf : IsSymmetricKernel μ f) :
    symmetrizedKernel f =ᵐ[Measure.pi fun _ : Fin n ↦ μ] f := by
  filter_upwards [ae_all_iff.2 hf] with x hx
  unfold symmetrizedKernel
  rw [Finset.sum_congr rfl fun p _ ↦ hx p, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- If every measurable set is null or conull, every process version in the divergence domain is in
the process Sobolev domain: no symmetrization is lost, and the energy series `∑ₙ n n! ‖fₙ‖²` is at
most `∑ₙ (n + 1)! ‖fₙ‖²`. -/
theorem exists_memMalliavinSobolevProcess {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} (hζ : IsIsonormal ζ P)
    (hμ : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → μ A = 0 ∨ μ B = 0)
    {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} {γ : Ω → ℝ} (hX : IsLpProcessVersion ζ P X Y) (hY : HasDivergence ζ P Y γ) :
    ∃ W : T → T → Ω → ℝ, MemMalliavinSobolevProcess ζ P X Y W := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨f, hfm, _, hf⟩ := Kallenberg.exists_hasProcessChaosExpansion hζ hX
  have hs := (Kallenberg.exists_hasDivergence_iff_summable_symmetrizedKernel hζ hX hf).1.1 ⟨γ, hY⟩
  refine (ProcessEnergy.criterion hζ hX hf).2 (Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hs)
  have h : ∫ x, symmetrizedKernel (f n) x ^ 2 ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) =
      ∫ x, f n x ^ 2 ∂Measure.pi fun _ : Fin (n + 1) ↦ μ :=
    integral_congr_ae ((symmetrizedKernel_ae_eq (isSymmetricKernel hμ (hfm n).measurable)).fun_comp (· ^ 2))
  rw [h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  gcongr
  linarith

end Kallenberg.Internal.MalliavinCalculus.OneDimensionalDomain
