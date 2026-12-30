/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsNullArrays
public import Kallenberg.Internal.ParticleSystems.CemeteryMarks
public import Kallenberg.Internal.ParticleSystems.LaplaceOrder
public import Kallenberg.Internal.ParticleSystems.Retention
public import Kallenberg.PointProcesses.LaplaceTransforms
public import Kallenberg.Internal.PointProcesses.CoxProcessCounts
public import Kallenberg.Internal.PointProcesses.FixedSiteLaw
-- `import all` for the private `isPointMeasure_sum_of_zero_one`
import all Kallenberg.Internal.PointProcesses.FixedSiteLaw
public import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
-- `import all` for the private `lintegral_comap_inl`
import all Kallenberg.Internal.VagueConvergence.LaplaceConvergence
import Kallenberg.Internal.LimitTheorems.PoissonConvergence
-- `import all` for the private `abs_expNeg_le_one`
import all Kallenberg.Internal.PointProcesses.MixedPoissonCharacterization

/-! # Auxiliary results: Conditional Laplace characterization

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.TransformLaws`.

The Laplace transform of the law `subMarkovTransformKernel ν μ` is computed at every point measure
`μ` finite on bounded sets. A law on a product `α × Measure S` is determined by its first marginal
and by the Laplace transforms of the second coordinate on the events that depend on the first
coordinate. These two facts give the characterization of the `ν`-transforms by conditional Laplace
transforms. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.ParticleSystems

open Kallenberg.Internal.PointProcesses (measurable_expNeg measurable_negLog expNeg_nonneg expNeg_le_one expNeg_zero)

/-! ### Laplace functionals -/

private lemma measurable_laplace {S : Type*} [MeasurableSpace S] {f : S → ℝ≥0} (hf : Measurable f) :
    Measurable fun y : Measure S ↦ ENNReal.expNeg (∫⁻ s, f s ∂y) :=
  measurable_expNeg.comp (Measure.measurable_lintegral hf.coe_nnreal_ennreal)

section Kernel

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {ν : Kernel T S}

/-- The Laplace transform of the law `ν.withCemetery t` of a mark, for a function that vanishes at
the extra point. -/
theorem ConditionalMarks.integral_expNeg_withCemetery (hν : ∀ t, ν t Set.univ ≤ 1) {f : S → ℝ≥0} (hf : Measurable f) (t : T) :
    ∫ x, ENNReal.expNeg ((Sum.elim f (fun _ ↦ 0) x : ℝ≥0) : ℝ≥0∞) ∂ν.withCemetery t =
      1 - ∫ s, (1 - ENNReal.expNeg (f s)) ∂ν t := by
  have : IsMarkovKernel ν.withCemetery := (Retention.isMarkovKernel_withCemetery_iff ν).2 hν
  have : IsFiniteMeasure (ν t) := ⟨(hν t).trans_lt ENNReal.one_lt_top⟩
  have hg : Measurable fun x : S ⊕ Unit ↦ ((Sum.elim f (fun _ ↦ 0) x : ℝ≥0) : ℝ≥0∞) :=
    (hf.sumElim measurable_const).coe_nnreal_ennreal
  have hi := MeasureTheory.integrable_expNeg_comp (P := ν.withCemetery t) hg
  have hm : Measurable fun x : S ⊕ Unit ↦ 1 - ENNReal.expNeg ((Sum.elim f (fun _ ↦ 0) x : ℝ≥0) : ℝ≥0∞) :=
    measurable_const.sub (measurable_expNeg.comp hg)
  have hj : Integrable (fun x : S ⊕ Unit ↦ 1 - ENNReal.expNeg ((Sum.elim f (fun _ ↦ 0) x : ℝ≥0) : ℝ≥0∞))
      (ν.withCemetery t) := (integrable_const 1).sub hi
  have h1 : ∫ x, (1 - ENNReal.expNeg ((Sum.elim f (fun _ ↦ 0) x : ℝ≥0) : ℝ≥0∞)) ∂ν.withCemetery t =
      1 - ∫ x, ENNReal.expNeg ((Sum.elim f (fun _ ↦ 0) x : ℝ≥0) : ℝ≥0∞) ∂ν.withCemetery t := by
    rw [integral_sub (integrable_const _) hi]
    simp
  have h2 : ∫ x, (1 - ENNReal.expNeg ((Sum.elim f (fun _ ↦ 0) x : ℝ≥0) : ℝ≥0∞)) ∂ν.withCemetery t =
      ∫ s, (1 - ENNReal.expNeg (f s)) ∂ν t := by
    have he : ν.withCemetery t = (ν t).map Sum.inl + (1 - ν t Set.univ) • Measure.dirac (Sum.inr ()) := rfl
    rw [he] at hj ⊢
    rw [integral_add_measure hj.left_of_add_measure hj.right_of_add_measure,
      integral_map measurable_inl.aemeasurable hm.aestronglyMeasurable, integral_smul_measure,
      integral_dirac' _ _ hm.stronglyMeasurable]
    simp [expNeg_zero]
  linarith

/-- The exponent of the Laplace transform of a `ν`-transform is a measurable function of the
position. -/
theorem ConditionalMarks.measurable_negLog_one_sub_integral (ν : Kernel T S) {f : S → ℝ≥0} (hf : Measurable f) :
    Measurable fun t ↦ ENNReal.negLog (1 - ∫ s, (1 - ENNReal.expNeg (f s)) ∂ν t) := by
  have h : StronglyMeasurable fun s ↦ 1 - ENNReal.expNeg (f s) :=
    (measurable_const.sub (measurable_expNeg.comp hf.coe_nnreal_ennreal)).stronglyMeasurable
  exact measurable_negLog.comp (measurable_const.sub (StronglyMeasurable.integral_kernel h).measurable)

variable [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]

/-- The Laplace transform of the law of the `ν`-transforms of a point measure `μ` finite on bounded
sets, for a kernel `ν` with masses at most `1`. -/
theorem ConditionalMarks.integral_expNeg_subMarkovTransformKernel (hν : ∀ t, ν t Set.univ ≤ 1) {f : S → ℝ≥0} (hf : Measurable f)
    {μ : Measure T} (hb : μ.IsBoundedlyFinite) (hp : μ.IsPointMeasure) :
    ∫ y, ENNReal.expNeg (∫⁻ s, f s ∂y) ∂subMarkovTransformKernel ν μ =
      ENNReal.expNeg (∫⁻ t, ENNReal.negLog (1 - ∫ s, (1 - ENNReal.expNeg (f s)) ∂ν t) ∂μ) := by
  have : IsMarkovKernel ν.withCemetery := (Retention.isMarkovKernel_withCemetery_iff ν).2 hν
  have hg : Measurable fun x : S ⊕ Unit ↦ ((Sum.elim f (fun _ ↦ 0) x : ℝ≥0) : ℝ≥0∞) :=
    (hf.sumElim measurable_const).coe_nnreal_ennreal
  rw [subMarkovTransformKernel, Kernel.map_apply _ CemeteryMarks.measurable_drop,
    integral_map CemeteryMarks.measurable_drop.aemeasurable (measurable_laplace hf).aestronglyMeasurable]
  simp_rw [Kallenberg.Internal.VagueConvergence.lintegral_comap_inl]
  rw [Kallenberg.Internal.PointProcesses.integral_expNeg_transformKernel hg hb hp]
  simp_rw [ConditionalMarks.integral_expNeg_withCemetery hν hf]

/-- Under the law of the `ν`-transforms of a point measure `μ` finite on bounded sets, almost every
measure that is finite on bounded sets is a point measure. -/
theorem ConditionalMarks.ae_isPointMeasure_of_isBoundedlyFinite [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    (hν : ∀ t, ν t Set.univ ≤ 1) {μ : Measure T} (hb : μ.IsBoundedlyFinite) (hp : μ.IsPointMeasure) :
    ∀ᵐ y ∂subMarkovTransformKernel ν μ, y.IsBoundedlyFinite → y.IsPointMeasure := by
  obtain ⟨J, hJ, s, rfl⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hb hp
  have hm : Measurable fun y : J → S ⊕ Unit ↦ Measure.sum fun j ↦ CemeteryMarks.live (y j) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp_rw [Measure.sum_apply _ hB]
    exact Measurable.tsum fun j ↦
      (Measure.measurable_coe hB).comp (CemeteryMarks.measurable_live.comp (measurable_pi_apply j))
  rw [CemeteryMarks.law hν s hb, ae_map_iff hm.aemeasurable
    (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.imp Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure)]
  exact ae_of_all _ fun y hy ↦ Kallenberg.Internal.PointProcesses.isPointMeasure_sum_of_zero_one
    (fun j B hB _ ↦ (CemeteryMarks.row hν s).2.2.2.2 j y B hB) hy

end Kernel

/-! ### Joint laws -/

section Joint

variable {α S : Type*} [MeasurableSpace α] [MeasurableSpace S]

open Classical in
/-- The second coordinate, replaced by the zero measure if the first coordinate is not in `A`. -/
private noncomputable def mask (A : Set α) (z : α × Measure S) : Measure S := if z.1 ∈ A then z.2 else 0

private lemma measurable_mask {A : Set α} (hA : MeasurableSet A) : Measurable (mask (S := S) A) :=
  Measurable.ite (measurable_fst hA) measurable_snd measurable_const

private lemma integral_mask (R : Measure (α × Measure S)) [IsProbabilityMeasure R] {A : Set α} (hA : MeasurableSet A)
    {f : S → ℝ≥0} (hf : Measurable f) :
    ∫ z, ENNReal.expNeg (∫⁻ s, f s ∂mask A z) ∂R =
      ∫ z in Prod.fst ⁻¹' A, ENNReal.expNeg (∫⁻ s, f s ∂z.2) ∂R + (R.map Prod.fst).real Aᶜ := by
  have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (α × Measure S)) := measurable_fst hA
  have hi : Integrable (fun z ↦ ENNReal.expNeg (∫⁻ s, f s ∂mask A z)) R :=
    MeasureTheory.integrable_expNeg_comp ((Measure.measurable_lintegral hf.coe_nnreal_ennreal).comp (measurable_mask hA))
  rw [← integral_add_compl hA' hi]
  congr 1
  · refine setIntegral_congr_fun hA' fun z hz ↦ ?_
    have hz' : z.1 ∈ A := hz
    simp [mask, hz']
  · rw [setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) hA'.compl fun z hz ↦ ?_]
    · rw [setIntegral_const, smul_eq_mul, mul_one, map_measureReal_apply measurable_fst hA.compl]
      rfl
    · have hz' : z.1 ∉ A := hz
      simp [mask, hz', expNeg_zero]

private lemma map_mask_apply (R : Measure (α × Measure S)) {A : Set α} (hA : MeasurableSet A) {B : Set (Measure S)}
    (hB : MeasurableSet B) :
    R.map (mask A) B = R (A ×ˢ B) + (R.map Prod.fst) (Aᶜ ∩ {_a | (0 : Measure S) ∈ B}) := by
  have hC : MeasurableSet (Aᶜ ∩ {_a : α | (0 : Measure S) ∈ B}) := hA.compl.inter (MeasurableSet.const _)
  have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (α × Measure S)) := measurable_fst hA
  rw [Measure.map_apply (measurable_mask hA) hB, Measure.map_apply measurable_fst hC, ← measure_inter_add_sdiff _ hA']
  congr 2
  · ext z
    by_cases hz : z.1 ∈ A <;> simp [mask, hz]
  · ext z
    by_cases hz : z.1 ∈ A <;> simp [mask, hz]

/-- Two probability measures on `α × Measure S` agree if they have the same first marginal, if the
Laplace transforms of the second coordinate agree on all events that depend on the first coordinate,
and if under one of them the second coordinate is almost surely finite on bounded sets. -/
theorem ConditionalMarks.ext_of_setIntegral_expNeg [Bornology S] [LocalizedSpace S] {R R' : Measure (α × Measure S)}
    [IsProbabilityMeasure R] [IsProbabilityMeasure R'] (hb : ∀ᵐ z ∂R, z.2.IsBoundedlyFinite)
    (hfst : R.map Prod.fst = R'.map Prod.fst)
    (h : ∀ A : Set α, MeasurableSet A → ∀ f : S → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
      ∫ z in Prod.fst ⁻¹' A, ENNReal.expNeg (∫⁻ s, f s ∂z.2) ∂R = ∫ z in Prod.fst ⁻¹' A, ENNReal.expNeg (∫⁻ s, f s ∂z.2) ∂R') :
    R = R' := by
  have key : ∀ A : Set α, MeasurableSet A → R.map (mask A) = R'.map (mask A) := by
    intro A hA
    have hX : IsRandomMeasure (mask (S := S) A) R := by
      refine ⟨measurable_mask hA, ?_⟩
      filter_upwards [hb] with z hz
      by_cases hzA : z.1 ∈ A
      · simpa [mask, hzA] using hz
      · simpa [mask, hzA] using (Measure.instIsBoundedlyFiniteZero : (0 : Measure S).IsBoundedlyFinite)
    have hL : ∀ f : S → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
        ∫ z, ENNReal.expNeg (∫⁻ s, f s ∂mask A z) ∂R = ∫ z, ENNReal.expNeg (∫⁻ s, f s ∂mask A z) ∂R' := by
      intro f hf hfb
      rw [integral_mask R hA hf, integral_mask R' hA hf, h A hA f hf hfb, hfst]
    have hY : IsRandomMeasure (mask (S := S) A) R' :=
      LaplaceOrder.finite hX (measurable_mask hA) fun f hf hfb ↦ (hL f hf hfb).le
    exact (Kallenberg.identDistrib_of_integral_expNeg_eq hX hY hL).map_eq
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ (by simp)
  rintro _ ⟨A, hA, B, hB, rfl⟩
  have hAB := congrArg (fun M : Measure (Measure S) ↦ M B) (key A hA)
  simp only [map_mask_apply _ hA hB, hfst] at hAB
  have : IsProbabilityMeasure (R'.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  exact (ENNReal.add_left_inj (measure_ne_top _ _)).1 hAB

end Joint

/-! ### The characterization -/

section Characterization

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Bornology S] [LocalizedSpace S]

/-- Check of `IsSubMarkovTransform`: for processes that are finite on bounded sets, it is
characterized by the conditional Laplace transforms
`E(e^{-ζ f} | ξ) = exp (ξ log (1 - ν (1 - e^{-f})))`. -/
theorem isSubMarkovTransform_iff_condExp_expNeg [StandardBorelSpace S] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {ν : Kernel T S} (hν : ∀ t, ν t Set.univ ≤ 1) {ζ : Ω → Measure S} {ξ : Ω → Measure T} (hξ : IsPointProcess ξ P)
    (hζ : IsRandomMeasure ζ P) :
    IsSubMarkovTransform ζ ξ ν P ↔ ∀ f : S → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
      P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
        fun ω ↦ ENNReal.expNeg (∫⁻ t, ENNReal.negLog (1 - ∫ s, (1 - ENNReal.expNeg (f s)) ∂ν t) ∂ξ ω) := by
  have hK : IsMarkovKernel (subMarkovTransformKernel ν) := CemeteryMarks.markov hν
  have hvalid := Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_and_isPointMeasure_map hξ
  have hE : ∀ f : S → ℝ≥0, Measurable f →
      Measurable fun a : Measure T ↦ ∫⁻ t, ENNReal.negLog (1 - ∫ s, (1 - ENNReal.expNeg (f s)) ∂ν t) ∂a := fun f hf ↦
    Measure.measurable_lintegral (ConditionalMarks.measurable_negLog_one_sub_integral ν hf)
  have hint : ∀ f : S → ℝ≥0, Measurable f → ∀ᵐ a ∂P.map ξ, ∫ y, ENNReal.expNeg (∫⁻ s, f s ∂y) ∂subMarkovTransformKernel ν a =
      ENNReal.expNeg (∫⁻ t, ENNReal.negLog (1 - ∫ s, (1 - ENNReal.expNeg (f s)) ∂ν t) ∂a) := by
    intro f hf
    filter_upwards [hvalid] with a ha
    exact ConditionalMarks.integral_expNeg_subMarkovTransformKernel hν hf ha.1 ha.2
  constructor
  · intro h f hf _
    exact Kallenberg.Internal.PointProcesses.condExp_comp_ae_eq_of_hasCondDistrib hξ.measurable h.hasCondDistrib
      (F := fun y ↦ ENNReal.expNeg (∫⁻ s, f s ∂y))
      (H := fun a ↦ ENNReal.expNeg (∫⁻ t, ENNReal.negLog (1 - ∫ s, (1 - ENNReal.expNeg (f s)) ∂ν t) ∂a))
      (measurable_laplace hf) 1 (fun _ ↦ Kallenberg.Internal.PointProcesses.abs_expNeg_le_one _) (measurable_expNeg.comp (hE f hf))
      (MeasureTheory.integrable_expNeg_comp ((hE f hf).comp hξ.measurable)) (hint f hf)
  · intro h
    have : IsProbabilityMeasure (P.map ξ) :=
      (Measure.isProbabilityMeasure_map_iff hξ.measurable.aemeasurable).2 inferInstance
    have hpair : Measurable fun ω ↦ (ξ ω, ζ ω) := hξ.measurable.prodMk hζ.measurable
    have : IsProbabilityMeasure (P.map fun ω ↦ (ξ ω, ζ ω)) :=
      (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance
    have hbm : MeasurableSet {z : Measure T × Measure S | z.2.IsBoundedlyFinite} :=
      measurable_snd BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
    have hjoint : P.map (fun ω ↦ (ξ ω, ζ ω)) = P.map ξ ⊗ₘ subMarkovTransformKernel ν := by
      refine ConditionalMarks.ext_of_setIntegral_expNeg ((ae_map_iff hpair.aemeasurable hbm).2 hζ.ae_isBoundedlyFinite) ?_ ?_
      · rw [Measure.map_map measurable_fst hpair]
        exact (Measure.fst_compProd (P.map ξ) (subMarkovTransformKernel ν)).symm
      · intro A hA f hf hfb
        have hF := measurable_laplace hf
        have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (Measure T × Measure S)) := measurable_fst hA
        have hFi : Integrable (fun z : Measure T × Measure S ↦ ENNReal.expNeg (∫⁻ s, f s ∂z.2))
            (P.map ξ ⊗ₘ subMarkovTransformKernel ν) :=
          MeasureTheory.integrable_expNeg_comp ((Measure.measurable_lintegral hf.coe_nnreal_ennreal).comp measurable_snd)
        have hζi : Integrable (fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ζ ω)) P :=
          MeasureTheory.integrable_expNeg_comp ((Measure.measurable_lintegral hf.coe_nnreal_ennreal).comp hζ.measurable)
        have hH : Measurable fun a : Measure T ↦
            ENNReal.expNeg (∫⁻ t, ENNReal.negLog (1 - ∫ s, (1 - ENNReal.expNeg (f s)) ∂ν t) ∂a) :=
          measurable_expNeg.comp (hE f hf)
        calc ∫ z in Prod.fst ⁻¹' A, ENNReal.expNeg (∫⁻ s, f s ∂z.2) ∂P.map (fun ω ↦ (ξ ω, ζ ω))
            = ∫ ω in ξ ⁻¹' A, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P :=
              setIntegral_map hA' (hF.comp measurable_snd).aestronglyMeasurable hpair.aemeasurable
          _ = ∫ ω in ξ ⁻¹' A, (P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) | MeasurableSpace.comap ξ inferInstance]) ω ∂P :=
              (setIntegral_condExp hξ.measurable.comap_le hζi ⟨A, hA, rfl⟩).symm
          _ = ∫ ω in ξ ⁻¹' A, ENNReal.expNeg
                (∫⁻ t, ENNReal.negLog (1 - ∫ s, (1 - ENNReal.expNeg (f s)) ∂ν t) ∂ξ ω) ∂P :=
              integral_congr_ae (ae_restrict_of_ae (h f hf hfb))
          _ = ∫ a in A, ENNReal.expNeg
                (∫⁻ t, ENNReal.negLog (1 - ∫ s, (1 - ENNReal.expNeg (f s)) ∂ν t) ∂a) ∂P.map ξ :=
              (setIntegral_map hA hH.aestronglyMeasurable hξ.measurable.aemeasurable).symm
          _ = ∫ a in A, ∫ y, ENNReal.expNeg (∫⁻ s, f s ∂y) ∂subMarkovTransformKernel ν a ∂P.map ξ :=
              (integral_congr_ae (ae_restrict_of_ae (hint f hf))).symm
          _ = ∫ z in Prod.fst ⁻¹' A, ENNReal.expNeg (∫⁻ s, f s ∂z.2) ∂(P.map ξ ⊗ₘ subMarkovTransformKernel ν) := by
              rw [← Set.prod_univ, Measure.setIntegral_compProd hA MeasurableSet.univ hFi.integrableOn]
              simp
    have hpm : MeasurableSet {z : Measure T × Measure S | z.2.IsBoundedlyFinite → z.2.IsPointMeasure} :=
      measurable_snd (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.imp
        Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure)
    have hpt : ∀ᵐ z ∂P.map (fun ω ↦ (ξ ω, ζ ω)), z.2.IsBoundedlyFinite → z.2.IsPointMeasure := by
      rw [hjoint, Measure.ae_compProd_iff hpm]
      filter_upwards [hvalid] with a ha
      exact ConditionalMarks.ae_isPointMeasure_of_isBoundedlyFinite hν ha.1 ha.2
    refine ⟨hν, hξ, ⟨hζ, ?_⟩, ⟨hpair.aemeasurable, hjoint⟩⟩
    filter_upwards [(ae_map_iff hpair.aemeasurable hpm).1 hpt, hζ.ae_isBoundedlyFinite] with ω h1 h2
    exact h1 h2

end Characterization

end Kallenberg.Internal.ParticleSystems
