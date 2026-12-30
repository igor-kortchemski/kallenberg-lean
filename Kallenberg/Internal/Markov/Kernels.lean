/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.Definitions

/-! # Auxiliary results: kernels and definitions before 11.1–11.6

Lemmas for the proofs of the statements of `Kallenberg.Markov.Basic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Kallenberg.Internal.Markov

/-! ### Induced filtration and stationarity -/

section Processes

variable {Ω ι S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]

/-- The induced filtration is the smallest one to which the process is adapted. -/
theorem Filtration_induced_le_iff [Preorder ι] {X : ι → Ω → S} (hX : ∀ t, Measurable (X t))
    {𝓕 : Filtration ι m} : Filtration.induced X hX ≤ 𝓕 ↔ Adapted 𝓕 X := by
  refine ⟨fun h t ↦ measurable_iff_comap_le.2 (le_trans ?_ (h t)),
    fun h t ↦ iSup₂_le fun s hs ↦ (h s).comap_le.trans (𝓕.mono hs)⟩
  exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦ MeasurableSpace.comap (X s) inferInstance) t le_rfl

/-- The filtration induced by the coordinate process on `ι → S` is Mathlib's `Filtration.piLE`. -/
theorem Filtration_induced_eval_eq_piLE [Preorder ι] :
    Filtration.induced (fun (t : ι) (x : ι → S) ↦ x t) (fun t ↦ measurable_pi_apply t) =
      Filtration.piLE := by
  refine Filtration.ext (funext fun t ↦ ?_)
  change ⨆ s ≤ t, MeasurableSpace.comap (fun x : ι → S ↦ x s) inferInstance =
    MeasurableSpace.pi.comap (Preorder.restrictLe t)
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact (iSup_subtype' (p := fun s ↦ s ≤ t)
    (f := fun s _ ↦ MeasurableSpace.comap (fun x : ι → S ↦ x s) inferInstance))

/-- A process that does not depend on time is stationary. -/
theorem isStationaryProcess_const [Add ι] {ξ : Ω → S} (hξ : Measurable ξ) (P : Measure Ω) :
    IsStationaryProcess (fun _ : ι ↦ ξ) P :=
  fun _ ↦ IdentDistrib.refl (Measurable.of_eval fun _ ↦ hξ).aemeasurable

end Processes

/-! ### Products of kernels, transition systems and semigroups -/

section Kernels

open ProbabilityTheory.Kernel

variable {ι S : Type*} [MeasurableSpace S]

/-- Adding a first coordinate to a finite sequence is a measurable operation. -/
private theorem measurable_finCons {n : ℕ} :
    Measurable fun p : S × (Fin n → S) ↦ Fin.cons (α := fun _ ↦ S) p.1 p.2 := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.cons_zero] using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- A product of probability kernels is a probability kernel. -/
theorem isMarkovKernel_chainProd {n : ℕ} (κ : Fin n → Kernel S S) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (chainProd κ) := by
  induction n with
  | zero => rw [chainProd]; infer_instance
  | succ n ih =>
    have := ih fun i ↦ κ i.succ
    rw [chainProd]
    exact Kernel.IsMarkovKernel.map _ measurable_finCons

/-- [kallenberg2021], before Proposition 11.2: the defining formula of `μ ⊗ ν`, for `μ` followed by
a product of kernels. -/
theorem lintegral_chainProd_succ {n : ℕ} (κ : Fin (n + 1) → Kernel S S) [∀ i, IsMarkovKernel (κ i)]
    (x : S) {f : (Fin (n + 1) → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂chainProd κ x =
      ∫⁻ y, ∫⁻ z, f (Fin.cons (α := fun _ ↦ S) y z) ∂chainProd (fun i ↦ κ i.succ) y ∂κ 0 x := by
  have := isMarkovKernel_chainProd fun i ↦ κ i.succ
  rw [chainProd, Kernel.lintegral_map _ measurable_finCons _ hf]
  exact Kernel.lintegral_compProd _ _ _ (hf.comp measurable_finCons)

/-- [kallenberg2021], before Proposition 11.2: for two kernels, `chainProd` is the book's `μ ⊗ ν`,
that is `(μ ⊗ ν)(x, B) = ∫ μ(x, dy) ∫ ν(y, dz) 1_B(y, z)`. -/
theorem chainProd_two_apply (μ ν : Kernel S S) [IsMarkovKernel μ] [IsMarkovKernel ν] (x : S)
    {B : Set (Fin 2 → S)} (hB : MeasurableSet B) :
    chainProd ![μ, ν] x B = ∫⁻ y, ν y {z | ![y, z] ∈ B} ∂μ x := by
  have h : ∀ i, IsMarkovKernel (![μ, ν] i) := Fin.forall_fin_two.2 ⟨‹_›, ‹_›⟩
  have hf : Measurable (B.indicator (1 : (Fin 2 → S) → ℝ≥0∞)) := measurable_one.indicator hB
  rw [← lintegral_indicator_one hB, lintegral_chainProd_succ _ _ hf]
  refine lintegral_congr fun y ↦ ?_
  have hy : Measurable fun z : Fin 1 → S ↦ (Fin.cons (α := fun _ ↦ S) y z : Fin 2 → S) :=
    measurable_finCons.comp measurable_prodMk_left
  have hyz : Measurable fun z : S ↦ (![y, z] : Fin 2 → S) :=
    Measurable.of_eval fun i ↦ by
      refine Fin.cases measurable_const (fun j ↦ ?_) i
      exact Fin.cases measurable_id (fun k ↦ k.elim0) j
  refine (lintegral_chainProd_succ (fun i ↦ ![μ, ν] i.succ) y (hf.comp hy)).trans ?_
  change _ = ν y ((fun z ↦ ![y, z]) ⁻¹' B)
  rw [← lintegral_indicator_one (hyz hB)]
  refine lintegral_congr fun z ↦ ?_
  have hz : Measurable fun w : Fin 0 → S ↦ (Fin.cons (α := fun _ ↦ S) z w : Fin 1 → S) :=
    measurable_finCons.comp measurable_prodMk_left
  have h0 (η : Fin 0 → Kernel S S) : chainProd η z = Measure.dirac Fin.elim0 := by
    rw [chainProd, Kernel.const_apply]
  rw [h0]
  refine (lintegral_dirac' _ ((hf.comp hy).comp hz)).trans ?_
  have : (Fin.cons (α := fun _ ↦ S) y (Fin.cons (α := fun _ ↦ S) z Fin.elim0) : Fin 2 → S) =
      ![y, z] := by
    ext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    exact Fin.cases rfl (fun k ↦ k.elim0) j
  simp only [Function.comp_apply, this]
  rfl

/-- [kallenberg2021], before Proposition 11.6: a semigroup is a transition system
`μ s t = μ (t - s)`. The time sets `ℕ` and `ℝ≥0` are covered. -/
theorem isTransitionSystem_sub_iff [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]
    [CanonicallyOrderedAdd ι] [Sub ι] [OrderedSub ι] {μ : ι → Kernel S S} :
    IsTransitionSystem (fun s t ↦ μ (t - s)) ↔ IsTransitionSemigroup μ := by
  refine ⟨fun h ↦ ⟨fun t ↦ ?_, ?_, fun s t ↦ ?_⟩, fun h ↦ ⟨fun s t _ ↦ h.isMarkovKernel _,
    fun t ↦ ?_, fun s t v hst htv ↦ ?_⟩⟩
  · simpa only [tsub_zero] using h.isMarkovKernel (zero_le : 0 ≤ t)
  · simpa only [tsub_self] using h.refl 0
  · simpa only [tsub_zero, add_tsub_cancel_left] using
      h.comp (zero_le : 0 ≤ s) (le_self_add : s ≤ s + t)
  · simpa only [tsub_self] using h.zero
  · rw [← h.add, add_comm, tsub_add_tsub_cancel htv hst]

/-- The kernels built from one-step kernels are the identity when no time elapses. -/
private theorem ofSteps_of_le (κ : ℕ → Kernel S S) {m n : ℕ} (h : n ≤ m) :
    ofSteps κ m n = Kernel.id := by
  cases n with
  | zero => rfl
  | succ n => rw [ofSteps, ite_eq_right (by lia)]

/-- The recursion of the kernels built from one-step kernels, on the last time. -/
private theorem ofSteps_succ (κ : ℕ → Kernel S S) {m n : ℕ} (h : m ≤ n) :
    ofSteps κ m (n + 1) = κ n ∘ₖ ofSteps κ m n := by
  rw [ofSteps, ite_eq_left h]

/-- [kallenberg2021], before Theorem 11.4: in discrete time the exact relation (4) is no
restriction. Any one-step probability kernels are those of a transition system. -/
theorem isTransitionSystem_ofSteps (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] :
    IsTransitionSystem (ofSteps κ) ∧ ∀ n, ofSteps κ n (n + 1) = κ n := by
  refine ⟨⟨fun s t hst ↦ ?_, fun t ↦ ofSteps_of_le κ le_rfl, fun s t v hst htv ↦ ?_⟩, fun n ↦ ?_⟩
  · induction t, hst using Nat.le_induction with
    | base => rw [ofSteps_of_le κ le_rfl]; infer_instance
    | succ n hn ih => rw [ofSteps_succ κ hn]; infer_instance
  · induction v, htv using Nat.le_induction with
    | base => rw [ofSteps_of_le κ (le_refl t), Kernel.id_comp]
    | succ n hn ih => rw [ofSteps_succ κ (hst.trans hn), ofSteps_succ κ hn, ih, Kernel.comp_assoc]
  · rw [ofSteps_succ κ le_rfl, ofSteps_of_le κ le_rfl, Kernel.comp_id]

/-- [kallenberg2021], before Theorem 11.5: on a group acting on itself by left multiplication,
`Kernel.IsEquivariant` is the book's invariance `μ(r, B) = μ(1, r⁻¹ B)`. -/
theorem isEquivariant_self_iff {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    {κ : Kernel G G} :
    κ.IsEquivariant G ↔ ∀ r B, MeasurableSet B → κ r B = κ 1 {x | r * x ∈ B} := by
  refine ⟨fun h r B hB ↦ ?_, fun h r s ↦ Measure.ext fun B hB ↦ ?_⟩
  · have h1 := h r 1
    rw [smul_eq_mul, mul_one] at h1
    rw [h1]
    exact Measure.map_apply (measurable_const_mul r) hB
  · have hr : MeasurableSet {x | r * x ∈ B} := measurable_const_mul r hB
    refine Eq.trans ?_ (Measure.map_apply (measurable_const_mul r) hB).symm
    refine Eq.trans ?_ (h s _ hr).symm
    rw [smul_eq_mul, h _ B hB]
    simp only [mul_assoc, Set.mem_ofPred_eq]

end Kernels

end Kallenberg.Internal.Markov
