/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions

/-! # Addition and subtraction of a Dirac mass

The maps `μ ↦ μ + δ_s` and `μ ↦ μ - δ_s` on measures, and the kernel
`addDiracKernel Q : s ↦ law of μ + δ_s`, where `μ` has the law `Q`. If `Q` is the law of a Poisson
process, this kernel gives its Palm measures. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.PalmMeasures

variable {S : Type*} [MeasurableSpace S]

/-! ### Subtraction of a Dirac mass -/

/-- Subtracting a Dirac mass leaves the mass outside its point unchanged and decreases its point
mass by one, with truncated subtraction. -/
theorem sub_dirac_eq_restrict_compl_add_smul [MeasurableSingletonClass S] (μ : Measure S) (s : S) :
    μ - Measure.dirac s = μ.restrict {s}ᶜ + (μ {s} - 1) • Measure.dirac s := by
  classical
  by_cases hc : 1 ≤ μ {s}
  · have hδ : Measure.dirac s ≤ μ := by
      rw [Measure.le_iff]
      intro A hA
      by_cases hs : s ∈ A
      · rw [Measure.dirac_apply_of_mem hs]
        exact hc.trans (measure_mono (Set.singleton_subset_iff.mpr hs))
      · rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem hs]
        simp
    ext A hA
    rw [Measure.sub_apply hA hδ, Measure.add_apply, Measure.restrict_apply hA,
      Measure.smul_apply, Measure.dirac_apply' _ hA]
    by_cases hs : s ∈ A
    · simp only [Set.indicator_of_mem hs, Pi.one_apply, smul_eq_mul, mul_one]
      have hdecomp := congrArg (fun ν : Measure S ↦ ν A)
        (Measure.restrict_compl_add_restrict (μ := μ) (measurableSet_singleton s))
      simp only [Measure.add_apply, Measure.restrict_apply hA] at hdecomp
      rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hs)] at hdecomp
      rw [← hdecomp]
      rw [add_comm (μ (A ∩ {s}ᶜ)) (μ {s}),
        ← ENNReal.sub_add_eq_add_sub hc ENNReal.one_ne_top,
        add_comm (μ {s} - 1) (μ (A ∩ {s}ᶜ))]
    · simp only [Set.indicator_of_notMem hs, smul_eq_mul, mul_zero, add_zero, tsub_zero]
      congr 1
      exact (Set.inter_eq_self_of_subset_left (Set.subset_compl_singleton_iff.mpr hs)).symm
  · have hc' : μ {s} ≤ 1 := le_of_not_ge hc
    rw [tsub_eq_zero_of_le hc', zero_smul, add_zero]
    apply le_antisymm
    · apply Measure.sub_le_of_le_add
      calc
        μ = μ.restrict {s}ᶜ + μ {s} • Measure.dirac s := by
          rw [← Measure.restrict_singleton]
          exact (Measure.restrict_compl_add_restrict (measurableSet_singleton s)).symm
        _ ≤ μ.restrict {s}ᶜ + (1 : ℝ≥0∞) • Measure.dirac s := by
          rw [Measure.le_iff]
          intro A hA
          simp only [Measure.add_apply, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul,
            one_mul]
          simpa only [one_mul] using add_le_add_right (mul_le_mul_left hc' ((Measure.dirac s) A))
            (μ (A ∩ {s}ᶜ))
        _ = μ.restrict {s}ᶜ + Measure.dirac s := by rw [one_smul]
    · have hr := Measure.restrict_sub_eq_restrict_sub_restrict
          (μ := μ) (ν := Measure.dirac s) (measurableSet_singleton s).compl
      have hδcompl : (Measure.dirac s).restrict {s}ᶜ = 0 := by
        rw [Measure.restrict_eq_zero]
        simp
      rw [hδcompl, Measure.sub_zero] at hr
      rw [← hr]
      exact Measure.restrict_le_self

/-- The subtraction of a fixed Dirac mass is measurable. -/
theorem measurable_sub_dirac [MeasurableSingletonClass S] (s : S) : Measurable fun μ : Measure S ↦ μ - Measure.dirac s := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp_rw [sub_dirac_eq_restrict_compl_add_smul, Measure.add_apply, Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul]
  exact (Measure.measurable_coe (hA.inter (measurableSet_singleton s).compl)).add
    (((Measure.measurable_coe (measurableSet_singleton s)).sub measurable_const).mul measurable_const)

/-! ### Addition of a Dirac mass -/

/-- The addition of a Dirac mass to a random measure is jointly measurable in the point and in `ω`.
-/
theorem measurable_add_dirac {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → Measure S} (hξ : Measurable ξ) :
    Measurable fun p : S × Ω ↦ ξ p.2 + Measure.dirac p.1 :=
  (hξ.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)

/-- The addition of a fixed Dirac mass is measurable. -/
theorem measurable_add_dirac_const (s : S) : Measurable fun μ : Measure S ↦ μ + Measure.dirac s :=
  measurable_id.add measurable_const

/-- The sum of a boundedly finite measure and of a Dirac mass is boundedly finite. -/
theorem isBoundedlyFinite_add_dirac [Bornology S] {μ : Measure S} (hμ : μ.IsBoundedlyFinite) (s : S) :
    (μ + Measure.dirac s).IsBoundedlyFinite :=
  ⟨fun _ hB ↦ ENNReal.add_lt_top.2 ⟨hμ.measure_lt_top_of_isBounded hB, measure_lt_top _ _⟩⟩

/-- The difference of a boundedly finite measure and of a Dirac mass is boundedly finite. -/
theorem isBoundedlyFinite_sub_dirac [Bornology S] {μ : Measure S} (hμ : μ.IsBoundedlyFinite) (s : S) :
    (μ - Measure.dirac s).IsBoundedlyFinite :=
  ⟨fun B hB ↦ (Measure.sub_le B).trans_lt (hμ.measure_lt_top_of_isBounded hB)⟩

/-- If the image of `R` in the space of measures is the law of `μ + δ_s`, where `μ` has the law `Q`,
then `Q` is the image of `R` under `μ ↦ μ - δ_s`. -/
theorem map_coe_sub_dirac_eq_of_map_coe_eq [MeasurableSingletonClass S] [Bornology S] {R : Measure (BoundedlyFiniteMeasure S)}
    {Q : Measure (Measure S)} {s : S}
    (h : (R.map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S)) = Q.map fun μ ↦ μ + Measure.dirac s) :
    (R.map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) - Measure.dirac s) = Q := by
  have hcoe : Measurable fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) := measurable_subtype_coe
  have h' := congrArg (Measure.map fun μ : Measure S ↦ μ - Measure.dirac s) h
  rw [Measure.map_map (measurable_sub_dirac s) hcoe, Measure.map_map (measurable_sub_dirac s) (measurable_add_dirac_const s)] at h'
  simpa only [Function.comp_def, Measure.add_sub_cancel, Measure.map_id'] using h'

/-! ### The kernel of the shifted laws -/

/-- The kernel `s ↦ law of μ + δ_s`, where the random measure `μ` has the law `Q`. -/
noncomputable def addDiracKernel (Q : Measure (Measure S)) [SFinite Q] : Kernel S (Measure S) :=
  ((Kernel.deterministic id measurable_id).prod (Kernel.const S Q)).map fun q : S × Measure S ↦ q.2 + Measure.dirac q.1

/-- The value at `s` of the kernel of the shifted laws is the law of `μ + δ_s`. -/
theorem addDiracKernel_apply (Q : Measure (Measure S)) [SFinite Q] (s : S) :
    addDiracKernel Q s = Q.map fun μ ↦ μ + Measure.dirac s := by
  have hadd : Measurable fun q : S × Measure S ↦ q.2 + Measure.dirac q.1 := measurable_add_dirac measurable_id
  rw [addDiracKernel, Kernel.map_apply _ hadd, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hadd measurable_prodMk_left]
  rfl

/-- For the law of a random measure `ξ`, the kernel of the shifted laws is `s ↦ law of ξ + δ_s`. -/
theorem addDiracKernel_map_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {ξ : Ω → Measure S} (hξ : Measurable ξ) (s : S) :
    addDiracKernel (P.map ξ) s = P.map fun ω ↦ ξ ω + Measure.dirac s := by
  rw [addDiracKernel_apply, Measure.map_map (measurable_add_dirac_const s) hξ]
  rfl

/-- The law of `ξ + δ_s` depends measurably on `s`. -/
theorem measurable_map_add_dirac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {ξ : Ω → Measure S} (hξ : Measurable ξ) :
    Measurable fun s ↦ P.map fun ω ↦ ξ ω + Measure.dirac s := by
  simp_rw [← addDiracKernel_map_apply hξ]
  exact (addDiracKernel (P.map ξ)).measurable

/-- The kernel of the shifted laws is s-finite. -/
theorem isSFiniteKernel_addDiracKernel (Q : Measure (Measure S)) [SFinite Q] : IsSFiniteKernel (addDiracKernel Q) := by
  unfold addDiracKernel
  infer_instance

/-- If the measures are almost surely boundedly finite, the shifted laws are also carried by the
boundedly finite measures. -/
theorem addDiracKernel_not_isBoundedlyFinite [Bornology S] [LocalizedSpace S] {Q : Measure (Measure S)} [SFinite Q]
    (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite) (s : S) : addDiracKernel Q s {μ | ¬ μ.IsBoundedlyFinite} = 0 := by
  rw [addDiracKernel_apply]
  refine (Measure.map_apply (measurable_add_dirac_const s) BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.compl).trans ?_
  exact measure_mono_null (fun μ hμ hb ↦ hμ (isBoundedlyFinite_add_dirac hb s)) (ae_iff.1 hQ)

/-- The integral with respect to a shifted law. -/
theorem lintegral_addDiracKernel (Q : Measure (Measure S)) [SFinite Q] (s : S) {f : Measure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ μ, f μ ∂(addDiracKernel Q s) = ∫⁻ μ, f (μ + Measure.dirac s) ∂Q := by
  rw [addDiracKernel_apply, lintegral_map hf (measurable_add_dirac_const s)]

end Kallenberg.Internal.PalmMeasures
