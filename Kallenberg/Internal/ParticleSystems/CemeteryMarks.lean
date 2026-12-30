/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsNullArrays
public import Kallenberg.Internal.ParticleSystems.Retention
public import Mathlib.Probability.Independence.InfinitePi
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.Internal.PointProcesses.PointMeasure

/-! # Auxiliary results: Independent marks and deletion

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.TransformLaws`.

The transform by a kernel `ν` with masses at most `1` is described by independent marks in
`S ⊕ Unit`. The mark of a point is its new position if the point survives, and the extra point
`Sum.inr ()` if it is deleted. The map `live` sends a mark to the Dirac mass at the new position, or
to `0`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.ParticleSystems.CemeteryMarks

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-! ### The contribution of one mark -/

/-- The contribution of a mark to the transformed measure: the Dirac mass at a position of `S`, and
`0` for the extra point. -/
noncomputable def live : S ⊕ Unit → Measure S := Sum.elim Measure.dirac (fun _ ↦ 0)

/-- The contribution of a mark is a measurable function of the mark. -/
theorem measurable_live : Measurable (live (S := S)) :=
  Measure.measurable_dirac.sumElim measurable_const

/-- The map that forgets the mass at the extra point is measurable. -/
theorem measurable_drop : Measurable (fun y : Measure (S ⊕ Unit) ↦ y.comap (Sum.inl : S → S ⊕ Unit)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp_rw [Measure.comap_apply Sum.inl Sum.inl_injective (fun _ hs ↦ hs.inl_image) _ hA]
  exact Measure.measurable_coe hA.inl_image

private lemma live_apply_eq_zero_or_one (y : S ⊕ Unit) {A : Set S} (hA : MeasurableSet A) :
    live y A = 0 ∨ live y A = 1 := by
  rcases y with s | u
  · change Measure.dirac s A = 0 ∨ Measure.dirac s A = 1
    rw [Measure.dirac_apply' _ hA]
    by_cases hs : s ∈ A <;> simp [hs]
  · exact Or.inl rfl

private lemma isBoundedlyFinite_live [Bornology S] (y : S ⊕ Unit) : (live y).IsBoundedlyFinite := by
  rcases y with s | u
  · exact Measure.instIsBoundedlyFiniteDirac s
  · exact Measure.instIsBoundedlyFiniteZero

private lemma isPointMeasure_live [Bornology S] (y : S ⊕ Unit) : (live y).IsPointMeasure := by
  intro B hB _
  rcases live_apply_eq_zero_or_one y hB with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩

/-- The mean contribution of a mark with law `ν.withCemetery t` is `ν t`. The extra point
contributes nothing, whatever its mass. -/
theorem mean (ν : Kernel T S) (t : T) : (ν.withCemetery t).bind live = ν t := by
  ext A hA
  have hm : Measurable fun y : S ⊕ Unit ↦ live y A := (Measure.measurable_coe hA).comp measurable_live
  rw [Measure.bind_apply hA measurable_live.aemeasurable, show ν.withCemetery t =
    (ν t).map Sum.inl + (1 - ν t Set.univ) • Measure.dirac (Sum.inr ()) from rfl,
    lintegral_add_measure, lintegral_map hm measurable_inl, lintegral_smul_measure, lintegral_dirac' _ hm]
  change ∫⁻ s, Measure.dirac s A ∂ν t + (1 - ν t Set.univ) • (0 : Measure S) A = ν t A
  simp_rw [Measure.dirac_apply' _ hA]
  rw [lintegral_indicator_one hA]
  simp

/-! ### Independent marks -/

variable {ν : Kernel T S}

/-- For independent marks with laws `ν.withCemetery (s j)`, the contributions of the marks are
independent point processes with intensities `ν (s j)`, and each of them gives mass `0` or `1` to
every measurable set. -/
theorem row [Bornology S] (hν : ∀ t, ν t Set.univ ≤ 1) {J : Type} [Countable J] (s : J → T) :
    let Q := Measure.infinitePi fun j ↦ ν.withCemetery (s j)
    let X := fun j (y : J → S ⊕ Unit) ↦ live (y j)
    IsProbabilityMeasure Q ∧ (∀ j, IsPointProcess (X j) Q) ∧ iIndepFun X Q ∧ (∀ j, Q.bind (X j) = ν (s j)) ∧
      ∀ j y A, MeasurableSet A → X j y A = 0 ∨ X j y A = 1 := by
  intro Q X
  have : IsMarkovKernel ν.withCemetery := (Retention.isMarkovKernel_withCemetery_iff ν).2 hν
  refine ⟨inferInstance, fun j ↦ ?_, iIndepFun_infinitePi (X := fun _ : J ↦ live) fun _ ↦ measurable_live, fun j ↦ ?_,
    fun j y A hA ↦ live_apply_eq_zero_or_one (y j) hA⟩
  · exact ⟨⟨measurable_live.comp (measurable_pi_apply j), ae_of_all _ fun y ↦ isBoundedlyFinite_live (y j)⟩,
      ae_of_all _ fun y ↦ isPointMeasure_live (y j)⟩
  · rw [← mean ν (s j), ← Measure.infinitePi_map_eval (fun j ↦ ν.withCemetery (s j)) j,
      Measure.bind_map (measurable_pi_apply j).aemeasurable measurable_live.aemeasurable]

/-! ### The kernel of the transforms -/

variable [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]

/-- If the masses `ν t S` are at most `1`, the kernel of the `ν`-transforms is a probability kernel.
-/
theorem markov (hν : ∀ t, ν t Set.univ ≤ 1) : IsMarkovKernel (subMarkovTransformKernel ν) := by
  have : IsMarkovKernel ν.withCemetery := (Retention.isMarkovKernel_withCemetery_iff ν).2 hν
  have : IsMarkovKernel (transformKernel ν.withCemetery) :=
    (Kallenberg.isTransformKernel_transformKernel ν.withCemetery).1.isMarkovKernel
  exact Kernel.IsMarkovKernel.map _ measurable_drop

private lemma comap_inl_sum_dirac {J : Type*} (y : J → S ⊕ Unit) :
    (Measure.sum fun j ↦ Measure.dirac (y j)).comap (Sum.inl : S → S ⊕ Unit) = Measure.sum fun j ↦ live (y j) := by
  ext A hA
  rw [Measure.comap_apply Sum.inl Sum.inl_injective (fun _ hs ↦ hs.inl_image) _ hA,
    Measure.sum_apply _ hA.inl_image, Measure.sum_apply _ hA]
  refine tsum_congr fun j ↦ ?_
  rw [Measure.dirac_apply' _ hA.inl_image]
  rcases y j with s | u
  · change _ = Measure.dirac s A
    rw [Measure.dirac_apply' _ hA]
    by_cases hs : s ∈ A <;> simp [hs]
  · change _ = (0 : Measure S) A
    simp

/-- The law of the `ν`-transforms of `∑_j δ_{s_j}`, finite on bounded sets, for a kernel `ν` with
masses at most `1`: it is the law of the sum of the contributions of independent marks with laws
`ν.withCemetery (s j)`. -/
theorem law (hν : ∀ t, ν t Set.univ ≤ 1) {J : Type} [Countable J] (s : J → T)
    (hb : (Measure.sum fun j ↦ Measure.dirac (s j)).IsBoundedlyFinite) :
    subMarkovTransformKernel ν (Measure.sum fun j ↦ Measure.dirac (s j)) =
      (Measure.infinitePi fun j ↦ ν.withCemetery (s j)).map
        (fun y : J → S ⊕ Unit ↦ Measure.sum fun j ↦ live (y j)) := by
  have : IsMarkovKernel ν.withCemetery := (Retention.isMarkovKernel_withCemetery_iff ν).2 hν
  rw [subMarkovTransformKernel, Kernel.map_apply _ measurable_drop,
    (Kallenberg.isTransformKernel_transformKernel ν.withCemetery).1.apply_sum_dirac J s hb, transformLaw,
    Measure.map_map measurable_drop Kallenberg.Internal.PointProcesses.measurable_sum_dirac]
  exact congrArg (fun f ↦ Measure.map f _) (funext comap_inl_sum_dirac)

end Kallenberg.Internal.ParticleSystems.CemeteryMarks
