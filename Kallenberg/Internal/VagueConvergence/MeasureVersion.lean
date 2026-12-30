/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions

/-! # The versions of a measure in the spaces of boundedly finite and of finite measures

The maps `Measure.boundedlyFiniteVersion` and `Measure.finiteVersion` are measurable, and they do
not change a measure that is finite on bounded sets, respectively finite. The inclusion
`boundedlyFiniteOfFinite` of the finite measures in `𝓜_S` is injective, measurable, and continuous
from the weak to the vague topology. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

variable {S : Type*} [MeasurableSpace S]

/-! ### The version in `𝓜_S` -/

section BoundedlyFinite

variable [Bornology S]

/-- The version in `𝓜_S` of a measure that is finite on bounded sets, as an element of the subtype.
-/
theorem boundedlyFiniteVersion_eq_mk {μ : Measure S} (hμ : μ.IsBoundedlyFinite) : μ.boundedlyFiniteVersion = ⟨μ, hμ⟩ :=
  dite_eq_left hμ

/-- The version in `𝓜_S` of a measure that is finite on bounded sets is the measure itself. -/
theorem coe_boundedlyFiniteVersion_of_isBoundedlyFinite {μ : Measure S} (hμ : μ.IsBoundedlyFinite) :
    (μ.boundedlyFiniteVersion : Measure S) = μ :=
  congrArg BoundedlyFiniteMeasure.toMeasure (boundedlyFiniteVersion_eq_mk hμ)

/-- The version in `𝓜_S` of a Dirac mass is the Dirac mass. -/
theorem coe_boundedlyFiniteVersion_dirac (x : S) : ((Measure.dirac x).boundedlyFiniteVersion : Measure S) = Measure.dirac x :=
  coe_boundedlyFiniteVersion_of_isBoundedlyFinite inferInstance

/-- The version in `𝓜_S` of the zero measure is the zero measure. -/
theorem coe_boundedlyFiniteVersion_zero : ((0 : Measure S).boundedlyFiniteVersion : Measure S) = 0 :=
  coe_boundedlyFiniteVersion_of_isBoundedlyFinite inferInstance

/-- The version in `𝓜_S` of a measure depends measurably on the measure. -/
theorem measurable_boundedlyFiniteVersion [LocalizedSpace S] : Measurable (Measure.boundedlyFiniteVersion (S := S)) := by
  classical
  refine BoundedlyFiniteMeasure.measurableEmbedding_val.measurable_comp_iff.1 ?_
  have h : (fun μ : BoundedlyFiniteMeasure S ↦ μ.1) ∘ Measure.boundedlyFiniteVersion =
      fun μ : Measure S ↦ if μ.IsBoundedlyFinite then μ else 0 := by
    funext μ
    by_cases hμ : μ.IsBoundedlyFinite <;> simp [Measure.boundedlyFiniteVersion, hμ]
  rw [h]
  exact Measurable.ite BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite measurable_id measurable_const

end BoundedlyFinite

/-! ### The version in the space of the finite measures -/

/-- The version in `FiniteMeasure S` of a finite measure is the measure itself. -/
theorem coe_finiteVersion_of_isFiniteMeasure {μ : Measure S} (hμ : IsFiniteMeasure μ) : (μ.finiteVersion : Measure S) = μ := by
  simp [Measure.finiteVersion, hμ]

/-- The version in `FiniteMeasure S` of a measure depends measurably on the measure. -/
theorem measurable_finiteVersion : Measurable (Measure.finiteVersion : Measure S → FiniteMeasure S) := by
  classical
  refine (MeasurableEmbedding.subtype_coe FiniteMeasure.measurableSet_isFiniteMeasure).measurable_comp_iff.1 ?_
  have h : (fun μ : FiniteMeasure S ↦ (μ : Measure S)) ∘ Measure.finiteVersion =
      fun μ : Measure S ↦ if IsFiniteMeasure μ then μ else 0 := by
    funext μ
    by_cases hμ : IsFiniteMeasure μ <;> simp [Measure.finiteVersion, hμ]
  exact h ▸ Measurable.ite FiniteMeasure.measurableSet_isFiniteMeasure measurable_id measurable_const

/-! ### The inclusion of the finite measures in `𝓜_S` -/

section Inclusion

variable [Bornology S]

/-- The inclusion of the finite measures in the space `𝓜_S` of the measures that are finite on
bounded sets. -/
def boundedlyFiniteOfFinite (μ : FiniteMeasure S) : BoundedlyFiniteMeasure S :=
  ⟨(μ : Measure S), inferInstance⟩

/-- The inclusion of the finite measures in `𝓜_S` is injective. -/
theorem injective_boundedlyFiniteOfFinite : Function.Injective (boundedlyFiniteOfFinite (S := S)) :=
  fun _ _ h ↦ Subtype.ext (congrArg BoundedlyFiniteMeasure.toMeasure h)

/-- The inclusion of the finite measures in `𝓜_S` is measurable. -/
theorem measurable_boundedlyFiniteOfFinite : Measurable (boundedlyFiniteOfFinite (S := S)) :=
  Measurable.subtype_mk measurable_subtype_coe

/-- For a finite measure, the version in `𝓜_S` is the image of the version in `FiniteMeasure S`. -/
theorem boundedlyFiniteOfFinite_finiteVersion {μ : Measure S} (hμ : IsFiniteMeasure μ) :
    boundedlyFiniteOfFinite μ.finiteVersion = μ.boundedlyFiniteVersion := by
  have h : μ.finiteVersion = ⟨μ, hμ⟩ := dite_eq_left hμ
  rw [h, boundedlyFiniteVersion_eq_mk inferInstance]
  rfl

/-- The inclusion of the finite measures, with the weak topology, in `𝓜_S`, with the vague topology,
is continuous. -/
theorem continuous_boundedlyFiniteOfFinite [TopologicalSpace S] [OpensMeasurableSpace S] :
    Continuous (boundedlyFiniteOfFinite (S := S)) := by
  refine continuous_induced_rng.2 (continuous_pi fun f ↦ ?_)
  obtain ⟨C, hC⟩ := f.2.exists_le
  have hdist : ∀ x y, dist (f.1 x) (f.1 y) ≤ C := by
    intro x y
    have hx : (f.1 x : ℝ) ≤ C := by exact_mod_cast hC x
    have hy : (f.1 y : ℝ) ≤ C := by exact_mod_cast hC y
    rw [NNReal.dist_eq, abs_le]
    constructor <;> linarith [(f.1 x).coe_nonneg, (f.1 y).coe_nonneg]
  exact FiniteMeasure.continuous_iff_forall_continuous_lintegral.1 continuous_id
    (BoundedContinuousFunction.mkOfBound ⟨f.1, f.2.continuous⟩ C hdist)

end Inclusion

end Kallenberg.Internal.VagueConvergence
