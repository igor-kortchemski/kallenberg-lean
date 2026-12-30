/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions

/-! # The path space of a stochastic equation

The filtration of the evaluations on `C(ℝ≥0, E)`, the paths stopped at a fixed time, variables that
are measurable up to null sets, and the norms and topologies of vectors and matrices. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticEquations

/-! ### Evaluations -/

section Evaluations

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The evaluation at `t` is measurable for the σ-field at `t` of the evaluations. -/
theorem comap_eval_le (t : ℝ≥0) : MeasurableSpace.comap (fun x : C(ℝ≥0, E) ↦ x t) inferInstance ≤ evalFiltration E t :=
  le_iSup₂ (f := fun r (_ : r ≤ t) ↦ MeasurableSpace.comap (fun x : C(ℝ≥0, E) ↦ x r) inferInstance) t le_rfl

/-- A random path that is adapted to `𝓕` is measurable from `𝓕 t` to the σ-field at `t` of the
evaluations. -/
theorem comap_evalFiltration_le {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {X : Ω → C(ℝ≥0, E)}
    (hX : Adapted 𝓕 fun t ω ↦ X ω t) (t : ℝ≥0) : (evalFiltration E t).comap X ≤ 𝓕 t := by
  change (⨆ s ≤ t, MeasurableSpace.comap (fun x : C(ℝ≥0, E) ↦ x s) inferInstance).comap X ≤ 𝓕 t
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup₂_le fun s hs ↦ (hX s).comap_le.trans (𝓕.mono hs)

/-- The evaluation map `(s, x) ↦ x s` on `[0, t] × C(ℝ≥0, E)` is measurable for the product with the
σ-field at `t` of the evaluations. -/
theorem measurable_eval_prod [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] {t : ℝ≥0} :
    Measurable[Subtype.instMeasurableSpace.prod (evalFiltration E t)] fun p : Set.Iic t × C(ℝ≥0, E) ↦ p.2 p.1 := by
  have h : Adapted (evalFiltration E) fun s (x : C(ℝ≥0, E)) ↦ x s := fun s ↦ measurable_iff_comap_le.2 (comap_eval_le s)
  exact (h.stronglyAdapted.isStronglyProgressive_of_continuous (fun x ↦ x.continuous) t).measurable

/-- The evaluation process is strongly progressive for the right-continuous version of the
filtration of the evaluations. -/
theorem isStronglyProgressive_eval_rightCont [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] :
    IsStronglyProgressive (evalFiltration E).rightCont fun (t : ℝ≥0) (x : C(ℝ≥0, E)) ↦ x t := by
  have h : Adapted (evalFiltration E).rightCont fun s (x : C(ℝ≥0, E)) ↦ x s := fun s ↦
    measurable_iff_comap_le.2 ((comap_eval_le s).trans ((evalFiltration E).le_rightCont s))
  exact h.stronglyAdapted.isStronglyProgressive_of_continuous fun x ↦ x.continuous

/-- A map into the path space is measurable as soon as its values at all times are. This is one half
of `ContinuousMap.measurable_iff_eval`, for a σ-field that is not given by an instance. -/
theorem measurable_of_measurable_eval [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] {Z : Type*}
    {mZ : MeasurableSpace Z} {g : Z → C(ℝ≥0, E)} (h : ∀ t, Measurable[mZ] fun z ↦ g z t) : Measurable[mZ] g :=
  ContinuousMap.measurable_iff_eval.2 h

end Evaluations

/-! ### Stopping a continuous path -/

section Stopped

variable {E : Type*} [TopologicalSpace E]

/-- The continuous path `x` stopped at time `T`: `s ↦ x (s ∧ T)`. -/
def stoppedPath (T : ℝ≥0) (x : C(ℝ≥0, E)) : C(ℝ≥0, E) :=
  ⟨fun s ↦ x (min s T), x.continuous.comp (continuous_id.min continuous_const)⟩

/-- The value at `s` of the path `x` stopped at `T` is `x (s ∧ T)`. -/
theorem stoppedPath_apply (T : ℝ≥0) (x : C(ℝ≥0, E)) (s : ℝ≥0) : stoppedPath T x s = x (min s T) := rfl

/-- Stopping a continuous path is jointly continuous in the stopping time and the path. -/
theorem continuous_stoppedPath : Continuous fun p : ℝ≥0 × C(ℝ≥0, E) ↦ stoppedPath p.1 p.2 := by
  let m : C(ℝ≥0, C(ℝ≥0, ℝ≥0)) :=
    ContinuousMap.curry ⟨fun p : ℝ≥0 × ℝ≥0 ↦ min p.2 p.1, continuous_snd.min continuous_fst⟩
  exact Continuous.compCM continuous_snd (m.continuous.comp continuous_fst)

/-- The path stopped at `T` is measurable for the σ-field at `T` of the evaluations. -/
theorem measurable_stoppedPath [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    (T : ℝ≥0) : Measurable[evalFiltration E T] (stoppedPath T : C(ℝ≥0, E) → C(ℝ≥0, E)) := by
  let past : MeasurableSpace C(ℝ≥0, E) := evalFiltration E T
  refine ContinuousMap.measurable_iff_eval.2 fun t ↦ ?_
  exact measurable_iff_comap_le.2 ((comap_eval_le (min t T)).trans ((evalFiltration E).mono (min_le_right t T)))

end Stopped

/-! ### Variables measurable up to null sets -/

/-- A σ-field that contains the null sets contains every set almost surely equal to one of its
events. -/
theorem measurableSet_of_ae_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓐 : MeasurableSpace Ω}
    (hnull : ∀ N, P N = 0 → MeasurableSet[𝓐] N) {A C : Set Ω} (hC : MeasurableSet[𝓐] C) (hAC : A =ᵐ[P] C) : MeasurableSet[𝓐] A := by
  obtain ⟨h1, h2⟩ := ae_eq_set.1 hAC
  have h3 : A = (C \ (C \ A)) ∪ (A \ C) := by
    ext ω
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  rw [h3]
  exact (hC.diff (hnull _ h2)).union (hnull _ h1)

/-- For a complete filtration, a function almost surely equal to an `𝓕 t`-measurable function is
`𝓕 t`-measurable. -/
theorem measurable_of_ae_eq_of_isCompleteFor {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : 𝓕.IsCompleteFor P) {t : ℝ≥0} [MeasurableSpace E] {f g : Ω → E} (hf : Measurable[𝓕 t] f) (hgf : g =ᵐ[P] f) : Measurable[𝓕 t] g :=
  fun _ hA ↦ measurableSet_of_ae_eq (fun N hN ↦ h𝓕.measurableSet_of_null t N hN) (hf hA) (hgf.preimage _)

/-- A map into a product is measurable as soon as its coordinates are. This is one half of
`measurable_pi_iff`, for a σ-field that is not given by an instance. -/
theorem measurable_pi_of_measurable_apply {α ι E : Type*} {mα : MeasurableSpace α} [MeasurableSpace E] {g : α → ι → E}
    (h : ∀ i, Measurable[mα] fun a ↦ g a i) : Measurable[mα] g := measurable_pi_iff.2 h

/-! ### Vectors and matrices -/

/-- The entries of a strongly progressive process of matrices are strongly progressive. -/
theorem isStronglyProgressive_entry {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {d r : ℕ}
    {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin r) ℝ} (hM : IsStronglyProgressive 𝓕 M) (i : Fin d) (j : Fin r) :
    IsStronglyProgressive 𝓕 fun t ω ↦ M t ω i j :=
  fun t ↦ (continuous_id.matrix_elem i j).comp_stronglyMeasurable (hM t)

/-- The supremum norm of a vector is at most every common bound of its coordinates. -/
theorem enorm_pi_le {d : ℕ} {x : Fin d → ℝ} {K : ℝ≥0∞} (h : ∀ i, ‖x i‖ₑ ≤ K) : ‖x‖ₑ ≤ K := by
  cases K with
  | top => exact le_top
  | coe K => exact enorm_le_coe.2 (pi_nnnorm_le_iff.2 fun i ↦ enorm_le_coe.1 (h i))

/-- The square of an entry of a matrix is at most the sum of the squares of its entries. -/
theorem sq_enorm_entry_le {d r : ℕ} (M : Matrix (Fin d) (Fin r) ℝ) (i : Fin d) (k : Fin r) : ‖M i k‖ₑ ^ 2 ≤ ∑ i, ∑ k, ‖M i k‖ₑ ^ 2 :=
  (Finset.single_le_sum_of_canonicallyOrdered (f := fun k ↦ ‖M i k‖ₑ ^ 2) (Finset.mem_univ k)).trans
    (Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ ∑ k, ‖M i k‖ₑ ^ 2) (Finset.mem_univ i))

/-- The topology of a space of real matrices is pseudometrizable. -/
theorem pseudoMetrizableSpace_matrix (m n : Type*) [Fintype m] [Fintype n] : TopologicalSpace.PseudoMetrizableSpace (Matrix m n ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (m → n → ℝ))

/-- The topology of a space of real matrices is second countable. -/
theorem secondCountableTopology_matrix (m n : Type*) [Fintype m] [Fintype n] : SecondCountableTopology (Matrix m n ℝ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℝ))

end Kallenberg.Internal.StochasticEquations
