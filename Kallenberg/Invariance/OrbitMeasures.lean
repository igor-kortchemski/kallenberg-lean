/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Groups
public import Kallenberg.Kernel.Disintegration
public import Kallenberg.Measure.Localized
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.Real
public import Kallenberg.Internal.Measure.OrbitMeasures

/-! # Invariant measures as mixtures of orbit measures

[kallenberg2021], 3.12. -/

@[expose] public section

open scoped Classical ENNReal NNReal Topology MeasureTheory
open Set Filter Function
open MeasureTheory ProbabilityTheory
open ProbabilityTheory.Kernel

set_option linter.unusedSectionVars false

namespace MeasureTheory.Measure

variable {G S : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace S]
  [MulAction G S] [MeasurableSMul₂ G S]

/-- The range of the normalized orbit kernel, with its subtype (trace) measurable structure, for
[kallenberg2021], Theorem 3.12. -/
noncomputable abbrev OrbitMeasureRange (lam : Measure G) [SFinite lam] (g : S → ℝ≥0) :=
  Set.range (lam.orbitKernel g)

/-- The normalized orbit measure based at a point, viewed in the range subtype of
[kallenberg2021], Theorem 3.12. -/
noncomputable def orbitIndex (lam : Measure G) [SFinite lam] (g : S → ℝ≥0) (s : S) :
    OrbitMeasureRange lam g :=
  ⟨lam.orbitKernel g s, ⟨s, rfl⟩⟩

/-- Turn a mixing measure on the orbit-measure range into a measure on the state space,
as in [kallenberg2021], Theorem 3.12 (i). -/
noncomputable def mix (lam : Measure G) [SFinite lam] (g : S → ℝ≥0)
    (μ : Measure (OrbitMeasureRange lam g)) : Measure S :=
  μ.bind Subtype.val

/-- Recover the mixing measure on the orbit-measure range by weighting by the normalizing
function and pushing forward along `orbitIndex`, as in [kallenberg2021], Theorem 3.12 (ii). -/
noncomputable def unmix (lam : Measure G) [SFinite lam] (g : S → ℝ≥0) (ν : Measure S) :
    Measure (OrbitMeasureRange lam g) :=
  (ν.withDensity (fun s ↦ (g s : ℝ≥0∞))).map (orbitIndex lam g)

/-- A finite positive multiple of a Dirac measure, the nondegenerate-zero convention used for
[kallenberg2021], Theorem 3.12 (iv). -/
def FiniteDegenerate {X : Type*} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∃ (m : X) (c : ℝ≥0), 0 < c ∧ μ = c • Measure.dirac m

/-- Extremality of a nonzero invariant ray, in the convention used for [kallenberg2021], Theorem
3.12 (iv). Invariance of the ambient measure is supplied separately. -/
def IsExtremeInvariantRay (G : Type*) {S : Type*} [Group G] [MulAction G S]
    [MeasurableSpace S] (ν : Measure S) : Prop :=
  ν ≠ 0 ∧ ∀ ν₁ ν₂ : Measure S, SMulInvariantMeasure G S ν₁ →
    SMulInvariantMeasure G S ν₂ → ν = ν₁ + ν₂ →
    ∃ c₁ c₂ : ℝ≥0, ν₁ = c₁ • ν ∧ ν₂ = c₂ • ν

/-- Measurability of the range-valued orbit index used in [kallenberg2021], Theorem 3.12. -/
theorem measurable_orbitIndex (lam : Measure G) [SFinite lam] {g : S → ℝ≥0}
    : Measurable (orbitIndex lam g) :=
  Measurable.subtype_mk (lam.orbitKernel g).measurable

example (lam : Measure G) [SFinite lam] (g : S → ℝ≥0) (s : S) :
    (orbitIndex lam g s : Measure S) = lam.orbitKernel g s := rfl

example (lam : Measure G) [SFinite lam] (g : S → ℝ≥0) :
    mix lam g 0 = 0 := by simp [mix]

example (lam : Measure G) [SFinite lam] (g : S → ℝ≥0) :
    unmix lam g 0 = 0 := by simp [unmix]

example {X : Type*} [MeasurableSpace X] (x : X) : FiniteDegenerate (Measure.dirac x) := by
  exact ⟨x, 1, zero_lt_one, by simp⟩

example : ¬ IsExtremeInvariantRay G (0 : Measure S) := by
  simp [IsExtremeInvariantRay]

example {G S : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace S]
    [MulAction G S] [MeasurableSMul₂ G S] (lam : Measure G) [SFinite lam]
    (g : S → ℝ≥0) (s : S) : lam.orbitKernel g s ∈ OrbitMeasureRange lam g := ⟨s, rfl⟩

end MeasureTheory.Measure

namespace Kallenberg

open MeasureTheory.Measure

section InvariantMeasures

variable {G S T : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
  (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]
  {g : S → ℝ≥0} (hg : lam.IsNormalizing g)

include hg

/-- [kallenberg2021], Theorem 3.12 (i)–(ii): s-finite measures on the orbit range and
s-finite invariant measures on the state space correspond by `mix` and `unmix`. -/
theorem _root_.MeasureTheory.Measure.IsNormalizing.exists_equiv_mix_unmix :
    ∃ e : {μ : Measure (OrbitMeasureRange lam g) // SFinite μ} ≃
        {ν : Measure S // SFinite ν ∧ SMulInvariantMeasure G S ν},
      (∀ μ, ((e μ).1 : Measure S) = mix lam g μ.1) ∧
      (∀ ν, ((e.symm ν).1 : Measure (OrbitMeasureRange lam g)) = unmix lam g ν.1) := by
  refine ⟨{ toFun := fun μ ↦ ⟨mix lam g μ.1, ?_, ?_⟩
            invFun := fun ν ↦ ⟨unmix lam g ν.1, ?_⟩
            left_inv := fun μ ↦ Subtype.ext ?_
            right_inv := fun ν ↦ Subtype.ext ?_ }, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have := μ.2
    exact Kallenberg.Internal.Measure.sFinite_bind_val lam hg μ.1
  · exact Kallenberg.Internal.Measure.smulInvariantMeasure_bind_val lam hg μ.1
  · have := ν.2.1
    change SFinite ((ν.1.withDensity _).map _)
    infer_instance
  · exact Kallenberg.Internal.Measure.map_withDensity_bind_val lam hg μ.1
  · have := ν.2.1
    have := ν.2.2
    exact Kallenberg.Internal.Measure.bind_val_map_withDensity lam hg ν.1

/-- [kallenberg2021], Theorem 3.12 (i), ambient-mixture corollary: an s-finite invariant
measure is the join of its normalizing-weight pushforward along the orbit kernel. -/
theorem _root_.MeasureTheory.Measure.IsNormalizing.eq_join_map_withDensity_orbitKernel (ν : Measure S) [SFinite ν]
    [SMulInvariantMeasure G S ν] :
    ν = ((ν.withDensity (fun s ↦ (g s : ℝ≥0∞))).map (lam.orbitKernel g)).join := by
  exact Kallenberg.Internal.Measure.eq_join_map_orbitKernel lam hg ν

/-- [kallenberg2021], Theorem 3.12 (iii): the mixing and mixed measures are simultaneously
σ-finite. The range subtype is retained; no map/bind σ-finiteness shortcut is used. -/
theorem _root_.MeasureTheory.Measure.IsNormalizing.sigmaFinite_iff_sigmaFinite_mix (μ : Measure (OrbitMeasureRange lam g)) [SFinite μ] :
    SigmaFinite μ ↔ SigmaFinite (mix lam g μ) := by
  exact Kallenberg.Internal.Measure.sigmaFinite_iff_sigmaFinite_bind_val lam hg μ

/-- [kallenberg2021], Theorem 3.12 (iv), ergodic clause, in the standard-Borel, nonzero σ-finite
special case. -/
theorem _root_.MeasureTheory.Measure.IsNormalizing.isErgodicOnInvariantSets_iff_finiteDegenerate_of_eq_mix [StandardBorelSpace S]
    (μ : Measure (OrbitMeasureRange lam g)) [SigmaFinite μ] (hμ : μ ≠ 0)
    (ν : Measure S) (hν : SMulInvariantMeasure G S ν) (hνmix : ν = mix lam g μ) :
    ν.IsErgodicOnInvariantSets G ↔ FiniteDegenerate μ := by
  subst hνmix
  exact Kallenberg.Internal.Measure.isErgodicOnInvariantSets_bind_val_iff lam hg μ hμ

/-- [kallenberg2021], Theorem 3.12 (iv), extreme-ray clause, in the standard-Borel, nonzero σ-finite
special case. -/
theorem _root_.MeasureTheory.Measure.IsNormalizing.isExtremeInvariantRay_iff_finiteDegenerate_of_eq_mix [StandardBorelSpace S]
    (μ : Measure (OrbitMeasureRange lam g)) [SigmaFinite μ] (hμ : μ ≠ 0)
    (ν : Measure S) (hν : SMulInvariantMeasure G S ν) (hνmix : ν = mix lam g μ) :
    IsExtremeInvariantRay G ν ↔ FiniteDegenerate μ := by
  subst hνmix
  exact Kallenberg.Internal.Measure.isExtremeRay_bind_val_iff lam hg μ hμ

/-- [kallenberg2021], Theorem 3.12 (v): every s-finite invariant measure is equivalent to a
σ-finite invariant measure. -/
theorem _root_.MeasureTheory.Measure.IsNormalizing.exists_sigmaFinite_smulInvariantMeasure_equivalent (ν : Measure S) [SFinite ν]
    [SMulInvariantMeasure G S ν] :
    ∃ ν' : Measure S, SigmaFinite ν' ∧ SMulInvariantMeasure G S ν' ∧ ν' ≪ ν ∧ ν ≪ ν' := by
  exact Kallenberg.Internal.Measure.exists_sigmaFinite_invariant_equiv lam hg ν

end InvariantMeasures

end Kallenberg
