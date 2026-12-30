/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.Markov.MarkovProperty
import Kallenberg.Internal.Markov.StrongMarkov
import Kallenberg.Internal.Feller.CanonicalFellerProcess

/-! # Auxiliary results: Law and deterministic transitions

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.DiffusionKernels`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Feller
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticGeometry

/-- Check of `killedProcess`: with the lifetime `∞` it is the process itself, seen in `OnePoint S`.
-/
theorem killedProcess_top {S Ω : Type*} (X : ℝ≥0 → Ω → S) :
    killedProcess (fun _ ↦ ⊤) X = fun t ω ↦ (X t ω : OnePoint S) := by
  funext t ω
  simp only [MeasureTheory.killedProcess]
  rw [ite_eq_left (WithTop.coe_lt_top t)]

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace (OnePoint S)]
  {κ : Kernel (OnePoint S) (FellerPath S)}

namespace DeterministicMarkov

/-- For a diffusion, the shifted process at each fixed time has the law obtained by the usual
Markov transition kernels `κ.map (y ↦ y.1 (t - s))`. -/
theorem transitions {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {Y : ℝ≥0 → Ω → OnePoint S} [IsMarkovKernel κ]
    (h : IsDiffusion κ 𝓕 P Y) :
    HasTransitionKernels Y 𝓕 (fun s t ↦ κ.map fun y ↦ y.1 (t - s)) P := by
  refine ⟨h.adapted, fun s t _ ↦ Kernel.IsMarkovKernel.map κ (measurable_fellerPath_eval (t - s)), ?_⟩
  intro s t hst B hB
  obtain ⟨hτ, hτamb⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 s
  have hsm : HasStrongMarkovAt Y (κ.map Subtype.val) (fun _ ↦ (s : WithTop ℝ≥0)) (𝓕 s) P := by
    simpa only [hτamb] using h.hasStrongMarkovAt (fun _ ↦ (s : WithTop ℝ≥0)) hτ
  have hshift := (Kallenberg.Internal.Markov.hasStrongMarkovAt_const_iff (Ω := Ω) (ι := ℝ≥0)
    (S := OnePoint S) (X := Y) (Q := κ.map Subtype.val) (P := P) (𝓖 := 𝓕 s) (s : ℝ≥0)).1 hsm
  have hB' : MeasurableSet {path : ℝ≥0 → OnePoint S | path (t - s) ∈ B} :=
    (measurable_pi_apply (t - s)) hB
  have hkey := hshift {path : ℝ≥0 → OnePoint S | path (t - s) ∈ B} hB'
  have hleft :
      (fun ω ↦ MeasureTheory.shiftPath s fun r ↦ Y r ω) ⁻¹'
          {path : ℝ≥0 → OnePoint S | path (t - s) ∈ B} = {ω | Y t ω ∈ B} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasureTheory.shiftPath]
    rw [tsub_add_cancel_of_le hst]
  have hright :
      (fun ω ↦ ((κ.map Subtype.val) (Y s ω)).real
          {path : ℝ≥0 → OnePoint S | path (t - s) ∈ B}) =
        fun ω ↦ ((κ.map fun y : FellerPath S ↦ y.1 (t - s)) (Y s ω)).real B := by
    funext ω
    rw [Kernel.map_apply κ measurable_subtype_coe (Y s ω),
      Kernel.map_apply κ (measurable_fellerPath_eval (t - s)) (Y s ω),
      map_measureReal_apply measurable_subtype_coe hB',
      map_measureReal_apply (measurable_fellerPath_eval (t - s)) hB]
    rfl
  rw [hleft, hright] at hkey
  exact hkey

end DeterministicMarkov

/-- Check of `IsDiffusion`: the law of a diffusion is determined by its laws `P_x` and its initial
law `μ`: it is `∫ P_x μ(dx)`. -/
theorem IsDiffusion_map_eq_bind {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {Y : ℝ≥0 → Ω → OnePoint S} [IsMarkovKernel κ]
    (h : IsDiffusion κ 𝓕 P Y) :
    P.map (fun ω t ↦ Y t ω) = (P.map (Y 0)).bind (κ.map Subtype.val) := by
  classical
  obtain ⟨h0, h0amb⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 (0 : ℝ≥0)
  have hsm0 : HasStrongMarkovAt Y (κ.map Subtype.val) (fun _ ↦ (0 : WithTop ℝ≥0)) (𝓕 0) P := by
    simpa only [h0amb] using h.hasStrongMarkovAt (fun _ ↦ (0 : WithTop ℝ≥0)) h0
  have hshift := (Kallenberg.Internal.Markov.hasStrongMarkovAt_const_iff (Ω := Ω) (ι := ℝ≥0)
    (S := OnePoint S) (X := Y) (Q := κ.map Subtype.val) (P := P) (𝓖 := 𝓕 0) (0 : ℝ≥0)).1 hsm0
  have hcond : ∀ ⦃B⦄, MeasurableSet B →
      P⟦(fun ω t ↦ Y t ω) ⁻¹' B | 𝓕 0⟧ =ᵐ[P]
        fun ω ↦ ((κ.map Subtype.val) (Y 0 ω)).real B := by
    intro B hB
    have hB' := hshift B hB
    have hpath : (fun ω ↦ MeasureTheory.shiftPath 0 fun s ↦ Y s ω) = fun ω t ↦ Y t ω := by
      funext ω t
      simp [MeasureTheory.shiftPath]
    rw [hpath] at hB'
    exact hB'
  have hη : Measurable (fun ω : Ω ↦ fun t : ℝ≥0 ↦ Y t ω) :=
    measurable_pi_iff.2 fun t ↦ (h.adapted t).mono (𝓕.le t) le_rfl
  have hξ : Measurable[𝓕 0] (fun ω : Ω ↦ Y 0 ω) := h.adapted 0
  have : IsMarkovKernel (κ.map Subtype.val) := Kernel.IsMarkovKernel.map κ measurable_subtype_coe
  have hmap := (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (𝓖 := 𝓕 0)
    (h𝓖 := fun _ hA ↦ (𝓕.le 0) _ hA) hξ hη (κ.map Subtype.val)).1 hcond
    Set.univ MeasurableSet.univ
  simpa [Measure.restrict_univ] using hmap

/-- Check of `IsDiffusionFamily`: the laws at time `t` form a transition semigroup, on `S ∪ {∞}`. -/
theorem IsDiffusionFamily_isTransitionSemigroup (h : IsDiffusionFamily κ) :
    Kernel.IsTransitionSemigroup fun t : ℝ≥0 ↦ κ.map fun y ↦ y.1 t := by
  have : IsMarkovKernel κ := h.isMarkovKernel
  refine ⟨fun t ↦ Kernel.IsMarkovKernel.map κ (measurable_fellerPath_eval t), ?_, ?_⟩
  · refine Kernel.ext fun x ↦ ?_
    rw [Kernel.map_apply κ (measurable_fellerPath_eval 0) x, Kernel.id_apply x]
    refine (Measure.map_congr (h.eval_zero x)).trans ?_
    rw [Measure.map_const]
    have : IsProbabilityMeasure (κ x) := h.isMarkovKernel.isProbabilityMeasure x
    simp
  · intro s t
    refine Kernel.ext fun x ↦ ?_
    rw [Kernel.comp_apply, Kernel.map_apply κ (measurable_fellerPath_eval (s + t)) x,
      Kernel.map_apply κ (measurable_fellerPath_eval s) x]
    have hD : IsDiffusion κ (fellerFiltration S) (κ x) (fun t y ↦ y.1 t) := by
      simpa [Measure.dirac_bind (Kernel.measurable κ) x] using
        h.isDiffusion (Measure.dirac x) inferInstance
    have hT := DeterministicMarkov.transitions hD
    have : IsProbabilityMeasure (κ x) := h.isMarkovKernel.isProbabilityMeasure x
    have : IsMarkovKernel (κ.map fun y ↦ y.1 t) :=
      Kernel.IsMarkovKernel.map κ (measurable_fellerPath_eval t)
    have hcond : ∀ ⦃B⦄, MeasurableSet B →
        (κ x)⟦(fun y : FellerPath S ↦ y.1 (s + t)) ⁻¹' B | fellerFiltration S s⟧ =ᵐ[κ x]
          fun y ↦ ((κ.map fun z ↦ z.1 t) (y.1 s)).real B := by
      intro B hB
      have hc := hT.condProb (s := s) (t := s + t) (le_add_right le_rfl) hB
      simpa [add_tsub_cancel_left] using hc
    have hξ : Measurable[fellerFiltration S s] (fun y : FellerPath S ↦ y.1 s) :=
      hD.adapted s
    have hη : Measurable (fun y : FellerPath S ↦ y.1 (s + t)) :=
      measurable_fellerPath_eval (s + t)
    have hmap := (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict
      (𝓖 := fellerFiltration S s) (h𝓖 := (fellerFiltration S).le s) hξ hη
      (κ.map fun z ↦ z.1 t)).1 hcond Set.univ MeasurableSet.univ
    simpa [Measure.restrict_univ] using hmap

end Kallenberg.Internal.StochasticGeometry
