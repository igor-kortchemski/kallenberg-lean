/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosKernels
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
public import Kallenberg.Internal.MalliavinCalculus.PastProjection
import all Kallenberg.Internal.MalliavinCalculus.PastProjection -- private joint version of conditional expectations
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.RawGradient
import all Kallenberg.Internal.MalliavinCalculus.RawGradient -- private nested almost everywhere equality
public import Kallenberg.Internal.MalliavinCalculus.TensorSections
import all Kallenberg.Internal.MalliavinCalculus.TensorSections -- private general section L² lemma

/-! # Auxiliary results: Joint versions from Gaussian sections

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.KernelIntegrals`.

For a square integrable function of a parameter and a sample point, joint measurability up to null
sets for the parameter and the σ-field of an isonormal process is the same as measurability of
almost all sections for that σ-field: such a function is almost everywhere equal to a jointly
measurable version of the conditional expectations of its sections. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

section OneField

variable {Ω S : Type*} [MeasurableSpace S] {m₀ m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure S}
  [SigmaFinite ν]

/-- A square integrable function has a jointly measurable function for the parameter and `m₀` that
agrees with it on almost every section that is `m₀`-measurable up to null sets. -/
private theorem exists_joint_eq_on_sections (hm : m₀ ≤ m) {X : S → Ω → ℝ}
    (hx : MemLp (Function.uncurry X) 2 (ν.prod P)) :
    ∃ V : S × Ω → ℝ, StronglyMeasurable[(inferInstance : MeasurableSpace S).prod m₀] V ∧
      ∀ᵐ s ∂ν, AEStronglyMeasurable[m₀] (X s) P → ∀ᵐ ω ∂P, X s ω = V (s, ω) := by
  obtain ⟨V, hV, hVX⟩ := exists_section_condExp hm hx
  refine ⟨V, hV.stronglyMeasurable, ?_⟩
  filter_upwards [hVX, section_memLp_ae hx] with s hs hXs hsm
  have hc := condExp_of_aestronglyMeasurable' hm hsm (MemLp.integrable one_le_two hXs)
  filter_upwards [hs, hc] with ω h1 h2
  exact h2.symm.trans h1.symm

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
/-- A jointly measurable function for the parameter and a smaller σ-field is jointly measurable for
the ambient one. -/
private theorem aestronglyMeasurable_ambient (hm : m₀ ≤ m) {V : S × Ω → ℝ}
    (hV : StronglyMeasurable[(inferInstance : MeasurableSpace S).prod m₀] V) : AEStronglyMeasurable V (ν.prod P) :=
  (hV.mono (sup_le_sup_left (MeasurableSpace.comap_mono hm) _)).aestronglyMeasurable

/-- The section criterion for joint measurability up to null sets, for one σ-field. -/
private theorem joint_iff (hm : m₀ ≤ m) {X : S → Ω → ℝ} (hx : MemLp (Function.uncurry X) 2 (ν.prod P)) :
    AEStronglyMeasurable[(inferInstance : MeasurableSpace S).prod m₀] (Function.uncurry X) (ν.prod P) ↔
      ∀ᵐ s ∂ν, AEStronglyMeasurable[m₀] (X s) P := by
  constructor
  · rintro ⟨g, hg, hXg⟩
    filter_upwards [Measure.ae_ae_of_ae_prod hXg] with s hs
    exact ⟨fun ω ↦ g (s, ω), hg.comp_measurable (@measurable_prodMk_left S Ω _ m₀ s), hs⟩
  · intro h
    obtain ⟨V, hV, hVX⟩ := exists_joint_eq_on_sections hm hx
    refine ⟨V, hV, ?_⟩
    have hx' := hx.aestronglyMeasurable
    have hV' : AEStronglyMeasurable V (ν.prod P) := aestronglyMeasurable_ambient hm hV
    have hS : MeasurableSet {z | hx'.mk _ z = hV'.mk V z} :=
      measurableSet_eq_fun hx'.stronglyMeasurable_mk.measurable hV'.stronglyMeasurable_mk.measurable
    have hmk : hx'.mk _ =ᵐ[ν.prod P] hV'.mk V := by
      refine (Measure.ae_prod_iff_ae_ae hS).2 ?_
      filter_upwards [h, hVX, Measure.ae_ae_of_ae_prod hx'.ae_eq_mk, Measure.ae_ae_of_ae_prod hV'.ae_eq_mk]
        with s h1 h2 h3 h4
      filter_upwards [h2 h1, h3, h4] with ω h2 h3 h4
      exact h3.symm.trans (h2.trans h4)
    exact hx'.ae_eq_mk.trans (hmk.trans hV'.ae_eq_mk.symm)

end OneField

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {T : Type w} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ}

omit [SigmaFinite μ] in
/-- A square integrable function of a parameter and a sample point is jointly measurable up to null
sets, for the parameter and the σ-field of an isonormal process, exactly when almost all its
sections are measurable up to null sets for that σ-field. -/
theorem ProductFields.joint (hζ : IsIsonormal ζ P) {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    {X : S → Ω → ℝ} (hx : MemLp (Function.uncurry X) 2 (ν.prod P)) :
    AEStronglyMeasurable[(inferInstance : MeasurableSpace S).prod (processMeasurableSpace ζ)] (Function.uncurry X) (ν.prod P) ↔
      ∀ᵐ s ∂ν, AEStronglyMeasurable[processMeasurableSpace ζ] (X s) P := by
  have := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, -, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  rw [CoordinateVersions.prod e, joint_iff (processMeasurableSpace_le hZm) hx]
  exact eventually_congr (.of_forall fun s ↦ (CoordinateVersions.small e).symm)

/-- A square integrable process whose sections are, for almost all times, measurable up to null sets
for the σ-field of an isonormal process represents a random element of `L²(μ)`. -/
theorem ProductFields.bundle (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} (hx : MemLp (Function.uncurry X) 2 (μ.prod P))
    (hs : ∀ᵐ t ∂μ, AEStronglyMeasurable[processMeasurableSpace ζ] (X t) P) : ∃ Y, IsLpProcessVersion ζ P X Y := by
  have := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, -, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  have hj := (ProductFields.joint hζ hx).2 hs
  obtain ⟨Y, h1, -, h3, h4⟩ := ProcessRealization.bundle hZm hx ((CoordinateVersions.prod e).1 hj)
  exact ⟨Y, h1, hj, ⟨h3.1, (CoordinateVersions.small e).2 h3.2⟩, h4⟩

/-- A square integrable process whose sections have, for almost all times, the sections of a jointly
square integrable `W` as Malliavin derivatives is a process with the two-time Malliavin derivative
`W`. No joint measurability for the σ-field of the isonormal process is assumed. -/
theorem ProductFields.assemble (hζ : IsIsonormal ζ P) {X : T → Ω → ℝ} {W : T → T → Ω → ℝ}
    (hx : MemLp (Function.uncurry X) 2 (μ.prod P))
    (hw : MemLp (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2) 2 ((μ.prod μ).prod P))
    (hd : ∀ᵐ r ∂μ, HasMalliavinDerivativeProcess ζ P (X r) (fun s ↦ W s r)) :
    ∃ Y, MemMalliavinSobolevProcess ζ P X Y W := by
  have := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Y, hY⟩ := ProductFields.bundle hζ hx (hd.mono fun r ⟨_, hV, _⟩ ↦ hV.1.2)
  refine ⟨Y, hY, hw, ?_, hd⟩
  obtain ⟨Z, -, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  have hm := processMeasurableSpace_le hZm
  obtain ⟨V, hV, hVW⟩ := exists_joint_eq_on_sections (P := P) (X := fun p : T × T ↦ W p.1 p.2) hm hw
  refine (CoordinateVersions.prod e).2 ⟨V, hV, ?_⟩
  refine ae_eq_of_nested hw.aestronglyMeasurable (aestronglyMeasurable_ambient hm hV) ?_
  filter_upwards [hd, ae_ae_of_ae_prod_swap hVW] with r ⟨_, _, hU⟩ hr
  filter_upwards [(ProductFields.joint hζ hU.1).1 hU.2.1, hr] with s h1 h2
  exact h2 ((CoordinateVersions.small e).1 h1)

end Kallenberg.Internal.MalliavinCalculus
