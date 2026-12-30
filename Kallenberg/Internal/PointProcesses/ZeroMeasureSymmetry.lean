/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms

/-! # ZeroMeasureSymmetry

On a one-point space, the Dirac measure is a simple point process symmetric under the zero measure,
which is neither mixed Poisson nor mixed binomial and whose one-dimensional laws are not determined
by the measure of a set. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval Asymptotics

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] localizedSpace_unit

private lemma unit_dirac_isBoundedlyFinite : (Measure.dirac () : Measure Unit).IsBoundedlyFinite := by
  refine ⟨fun B _ => ?_⟩
  by_cases h : () ∈ B <;> simp [h]

private lemma unit_dirac_isPointMeasure : (Measure.dirac () : Measure Unit).IsPointMeasure := by
  intro B _ _
  by_cases h : () ∈ B
  · refine ⟨1, ?_⟩
    have hB : B = Set.univ := Set.eq_univ_of_forall fun x => by
      rw [Subsingleton.elim x ()]; exact h
    rw [hB]
    simp
  · refine ⟨0, ?_⟩
    have hB : B = ∅ := Set.eq_empty_of_forall_notMem fun x => by
      rw [Subsingleton.elim x ()]; exact h
    rw [hB]
    simp

private lemma unit_dirac_isPointProcess :
    IsPointProcess (fun _ : Unit ↦ (Measure.dirac () : Measure Unit)) (Measure.dirac ()) where
  measurable := measurable_const
  ae_isBoundedlyFinite := Filter.Eventually.of_forall fun _ => unit_dirac_isBoundedlyFinite
  ae_isPointMeasure := Filter.Eventually.of_forall fun _ => unit_dirac_isPointMeasure

private lemma unit_dirac_not_mixedPoisson (α : Unit → ℝ≥0) :
    ¬ IsMixedPoissonProcess (fun _ : Unit ↦ Measure.dirac ()) (0 : Measure Unit) α (Measure.dirac ()) := by
  intro h
  have hbf0 : (0 : Measure Unit).IsBoundedlyFinite := ⟨fun _ _ => by simp⟩
  have hκ : IsPoissonKernel (poissonKernel Unit) := (isPoissonKernel_poissonKernel (S := Unit)).1
  have hpois : IsPoissonProcess (fun m : Measure Unit => m) (0 : Measure Unit)
      (poissonKernel Unit 0) := hκ.isPoissonProcess 0 hbf0
  have hlaw := hpois.hasLaw_apply Set.univ MeasurableSet.univ (by simp)
  have hlaw0 : HasLaw (fun m : Measure Unit => m Set.univ)
      ((poissonMeasure (0 : ℝ≥0)).map (fun n : ℕ => (n : ℝ≥0∞))) (poissonKernel Unit 0) := by
    simpa using hlaw
  have hpm : ((poissonMeasure (0 : ℝ≥0)).map (fun n : ℕ => (n : ℝ≥0∞))) = Measure.dirac 0 := by
    have hp0 : poissonMeasure (0 : ℝ≥0) = Measure.dirac (0 : ℕ) := by
      apply Measure.ext_of_singleton
      intro n
      rw [poissonMeasure_singleton, Measure.dirac_apply]
      cases n <;> simp
    rw [hp0, Measure.map_dirac]
    simp
  rw [hpm] at hlaw0
  have hmap := h.isCoxProcess.hasCondDistrib.map_eq
  have hη : (fun ω : Unit => (α ω : ℝ≥0∞) • (0 : Measure Unit)) = fun _ => (0 : Measure Unit) := by
    funext ω; simp
  rw [hη] at hmap
  have hleft : (Measure.dirac () : Measure Unit).map
      (fun ω : Unit => ((0 : Measure Unit), (fun _ : Unit => Measure.dirac ()) ω)) =
      Measure.dirac ((0 : Measure Unit), Measure.dirac ()) := by
    rw [Measure.map_dirac' (measurable_const.prodMk measurable_const)]
  rw [hleft] at hmap
  rw [Measure.map_dirac' measurable_const] at hmap
  have hfin : IsFiniteKernel (poissonKernel Unit) :=
    ⟨⟨1, ENNReal.one_lt_top, fun a => by
      rw [(hκ.isMarkovKernel.isProbabilityMeasure a).measure_univ]⟩⟩
  have hsnd : (Measure.dirac ((0 : Measure Unit), Measure.dirac ())).snd = poissonKernel Unit 0 := by
    have h := congrArg Measure.snd hmap
    rw [Measure.snd_compProd] at h
    rw [Measure.snd, Measure.map_dirac' measurable_snd] at h
    rw [Measure.snd, Measure.map_dirac' measurable_snd]
    simpa [Measure.dirac_bind, Kernel.measurable] using h
  let E : Set (Measure Unit) := {m | m Set.univ = 1}
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const
  have hleftsnd : (Measure.dirac ((0 : Measure Unit), Measure.dirac ())).snd E = 1 := by
    rw [Measure.snd_apply hE, Measure.dirac_apply' _ (measurable_snd hE)]
    simp [E]
  have hrightval : poissonKernel Unit 0 E = 0 := by
    have hprobK : IsProbabilityMeasure (poissonKernel Unit 0) := hκ.isMarkovKernel.isProbabilityMeasure 0
    have h2 : HasLaw (fun m : Measure Unit => m Set.univ) (Measure.dirac 0) (poissonKernel Unit 0) := by
      simpa using hlaw0
    let Z : Set (Measure Unit) := {m | m Set.univ = 0}
    have hZ : MeasurableSet Z :=
      measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const
    have hprobZ : poissonKernel Unit 0 Z = 1 := by
      have h := h2.measure_eq (p := fun y : ℝ≥0∞ => y = 0) (by simp)
      simpa [Z] using h
    have hcompl : poissonKernel Unit 0 Zᶜ = 0 := by
      rw [measure_compl hZ (measure_ne_top _ _), hprobZ]
      simp
    have hsub : E ⊆ Zᶜ := by
      intro m hm
      simp only [E, Set.mem_ofPred_eq] at hm
      rw [Set.mem_compl_iff]
      intro hmem
      simp only [Z, Set.mem_ofPred_eq] at hmem
      rw [hm] at hmem
      exact one_ne_zero hmem
    exact measure_mono_null hsub hcompl
  have hcontra := congrArg (fun μ : Measure (Measure Unit) => μ E) hsnd
  rw [hleftsnd, hrightval] at hcontra
  norm_num at hcontra

private lemma unit_dirac_not_mixedBinomial (κ : Unit → ℕ) :
    ¬ IsMixedBinomialProcess (fun _ : Unit ↦ Measure.dirac ())
      (((0 : Measure Unit) Set.univ)⁻¹ • (0 : Measure Unit)) κ (Measure.dirac ()) := by
  intro h
  have hμ : IsProbabilityMeasure (((0 : Measure Unit) Set.univ)⁻¹ • (0 : Measure Unit)) := h.isProbabilityMeasure
  have huniv := hμ.measure_univ
  simp at huniv

private lemma unit_dirac_not_depends_only_on_measure :
    ¬ ∀ B B' : Set Unit, MeasurableSet B → MeasurableSet B' → (0 : Measure Unit) B = (0 : Measure Unit) B' →
      IdentDistrib (fun _ : Unit ↦ (Measure.dirac () : Measure Unit) B)
        (fun _ : Unit ↦ (Measure.dirac () : Measure Unit) B')
        (Measure.dirac ()) (Measure.dirac ()) := by
  intro h
  have hB := h Set.univ ∅ MeasurableSet.univ MeasurableSet.empty (by simp)
  have hmap := hB.map_eq
  have h1 : ((Measure.dirac () : Measure Unit) Set.univ) = 1 := by simp
  have h0 : ((Measure.dirac () : Measure Unit) ∅) = 0 := by simp
  rw [h1, h0] at hmap
  rw [Measure.map_dirac, Measure.map_dirac] at hmap
  have hcontra := congrArg (fun μ : Measure ℝ≥0∞ => μ {(1 : ℝ≥0∞)}) hmap
  simp at hcontra

/-- [kallenberg2021], Theorem 15.14: the statement does not hold for the zero measure, which is
diffuse. On a space with one point, the fixed point mass is a simple point process, symmetric under
the zero measure. It is not a mixed Poisson or mixed binomial process based on the zero measure, and
the law of its value on `B` does not depend only on the measure of `B`. -/
theorem isSymmetricUnder_zero_not_mixed :
    NullSingletonClass (0 : Measure Unit) ∧ IsPointProcess (fun _ : Unit ↦ Measure.dirac ()) (Measure.dirac ()) ∧
      (Measure.dirac () : Measure Unit).IsSimplePointMeasure ∧
      IsSymmetricUnder (fun _ : Unit ↦ Measure.dirac ()) (0 : Measure Unit) (Measure.dirac ()) ∧
      (∀ α : Unit → ℝ≥0, ¬ IsMixedPoissonProcess (fun _ : Unit ↦ Measure.dirac ()) (0 : Measure Unit) α (Measure.dirac ())) ∧
      (∀ κ : Unit → ℕ, ¬ IsMixedBinomialProcess (fun _ : Unit ↦ Measure.dirac ())
        (((0 : Measure Unit) Set.univ)⁻¹ • (0 : Measure Unit)) κ (Measure.dirac ())) ∧
      ¬ ∀ B B' : Set Unit, MeasurableSet B → MeasurableSet B' → (0 : Measure Unit) B = (0 : Measure Unit) B' →
        IdentDistrib (fun _ : Unit ↦ (Measure.dirac () : Measure Unit) B) (fun _ : Unit ↦ (Measure.dirac () : Measure Unit) B')
          (Measure.dirac ()) (Measure.dirac ()) := by
  refine ⟨⟨fun s => by simp⟩, unit_dirac_isPointProcess,
    ⟨unit_dirac_isPointMeasure, ?_⟩, ?_, unit_dirac_not_mixedPoisson,
    unit_dirac_not_mixedBinomial, unit_dirac_not_depends_only_on_measure⟩
  · intro s
    right
    simp
  · intro f hf
    have hf_eq : f = id := funext fun x => Subsingleton.elim (f x) x
    have hfun : (fun _ : Unit => (Measure.dirac () : Measure Unit).map f) =
        fun _ : Unit => (Measure.dirac () : Measure Unit) := by
      funext _
      rw [hf_eq]
      simp
    rw [hfun]
    exact IdentDistrib.refl measurable_const.aemeasurable

end Kallenberg.Internal.PointProcesses
