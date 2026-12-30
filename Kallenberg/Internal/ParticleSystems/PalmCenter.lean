/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureDensities
public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
public import Kallenberg.Internal.PalmMeasures.PalmDiracShift
public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Auxiliary results: Selection, deletion and size bias

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PalmTrees`: selection of a
point of a cluster, deletion of the selected point, and size bias.

The map `μ ↦ μ.map fun x ↦ (x, μ.translate (-x))` is only almost everywhere measurable. It is
replaced by a measurable version, built from the s-finite kernel `evalKernelVersion` and from the
shift `PalmCenter.shift` of the boundedly finite version. For a point measure, the centered measure
at a selected point is a countable sum of Dirac masses plus the Dirac mass at the origin, also when
points are repeated. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

variable {d : ℕ}

/-! ### The measurable version of the shift -/

/-- The shift by `x` of the boundedly finite version of `μ`. It is jointly measurable, and it is
`μ.translate x` if `μ` is finite on bounded sets. -/
noncomputable def PalmCenter.shift (x : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (μ.boundedlyFiniteVersion : Measure (EuclideanSpace ℝ (Fin d))).translate x

/-- The shift of the boundedly finite version is jointly measurable in the shift and in the measure.
-/
theorem PalmCenter.measurable_shift :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) ↦ PalmCenter.shift p.1 p.2) :=
  (Internal.ErgodicTheory.measurable_translate_boundedlyFiniteMeasure (d := d)).comp
    ((Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp measurable_snd).prodMk measurable_fst)

/-- On the measures that are finite on bounded sets, `PalmCenter.shift` is the translation. -/
theorem PalmCenter.shift_of_isBoundedlyFinite {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsBoundedlyFinite) (x : EuclideanSpace ℝ (Fin d)) :
    PalmCenter.shift x μ = μ.translate x := by
  rw [PalmCenter.shift, Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hμ]

/-- The map `(μ, x) ↦ (x, shift (-x) μ)` is measurable. -/
private theorem measurable_center :
    Measurable (fun p : Measure (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ (p.2, PalmCenter.shift (-p.2) p.1)) :=
  measurable_snd.prodMk (PalmCenter.measurable_shift.comp (measurable_snd.neg.prodMk measurable_fst))

/-- For a measure finite on bounded sets, the map `x ↦ (x, μ.translate (-x))` is measurable. -/
private theorem measurable_center_right {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsBoundedlyFinite) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, μ.translate (-x))) := by
  have h := (measurable_center (d := d)).comp (measurable_prodMk_left (x := μ))
  simpa only [Function.comp_def, PalmCenter.shift_of_isBoundedlyFinite hμ] using h

/-- The map defining `centeredPalmPair` is almost everywhere measurable. -/
private theorem aemeasurable_map_center {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite) :
    AEMeasurable (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.map fun x ↦ (x, μ.translate (-x))) Q := by
  have hK : IsSFiniteKernel (Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d))) := Internal.PalmMeasures.isSFiniteKernel_evalKernelVersion
  refine ⟨fun μ ↦ (Internal.PalmMeasures.evalKernelVersion μ).map fun x ↦ (x, PalmCenter.shift (-x) μ), ?_, ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have h := Kernel.measurable_kernel_prodMk_left (κ := Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d)))
      ((measurable_center (d := d)) hA)
    convert h using 1
    funext μ
    exact Measure.map_apply ((measurable_center (d := d)).comp measurable_prodMk_left) hA
  · filter_upwards [hQ] with μ hμ
    simp only [Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hμ, PalmCenter.shift_of_isBoundedlyFinite hμ]

/-! ### Selection of a point -/

/-- The integral with respect to the joint Palm law of the selected point and of the cluster seen
from it. -/
private theorem lintegral_centeredPalmPair_fst {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite)
    {f : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂centeredPalmPair Q = ∫⁻ μ, ∫⁻ x, f (x, μ.translate (-x)) ∂μ ∂Q := by
  rw [centeredPalmPair, Measure.lintegral_bind (aemeasurable_map_center hQ) hf.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hQ] with μ hμ
  exact lintegral_map hf (measurable_center_right hμ)

/-- The integrals with respect to `centeredPalmPair Q` and `centeredPalmLaw Q`: a point `x` of the
cluster `μ` is selected according to `μ`, and the cluster is seen from `x`. No finiteness of `Q` is
needed. -/
theorem lintegral_centeredPalmPair {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite)
    {f : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hf : Measurable f)
    {g : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, f p ∂centeredPalmPair Q = ∫⁻ μ, ∫⁻ x, f (x, μ.translate (-x)) ∂μ ∂Q ∧
      ∫⁻ μ, g μ ∂centeredPalmLaw Q = ∫⁻ μ, ∫⁻ x, g (μ.translate (-x)) ∂μ ∂Q := by
  refine ⟨lintegral_centeredPalmPair_fst hQ hf, ?_⟩
  rw [centeredPalmLaw, Measure.snd, lintegral_map hg measurable_snd]
  exact lintegral_centeredPalmPair_fst hQ (hg.comp measurable_snd)

/-- For an s-finite `Q`, the joint Palm law `centeredPalmPair Q` is the image of a composition
product with the kernel `evalKernelVersion`. In particular it is s-finite. -/
theorem PalmCenter.pair {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} [SFinite Q] (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite) :
    centeredPalmPair Q = (Q ⊗ₘ Kallenberg.Internal.PalmMeasures.evalKernelVersion).map (fun p ↦ (p.2, PalmCenter.shift (-p.2) p.1)) := by
  have hK : IsSFiniteKernel (Internal.PalmMeasures.evalKernelVersion (S := EuclideanSpace ℝ (Fin d))) := Internal.PalmMeasures.isSFiniteKernel_evalKernelVersion
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_centeredPalmPair_fst hQ hf, lintegral_map hf measurable_center,
    Measure.lintegral_compProd (f := fun p ↦ f (p.2, PalmCenter.shift (-p.2) p.1)) (hf.comp measurable_center)]
  refine lintegral_congr_ae ?_
  filter_upwards [hQ] with μ hμ
  simp only [Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hμ, PalmCenter.shift_of_isBoundedlyFinite hμ]

/-! ### Deletion of the selected point -/

/-- The deletion of the point at the origin is measurable on the pairs. -/
private theorem measurable_delete :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) ↦ (p.1, p.2 - Measure.dirac 0)) :=
  measurable_fst.prodMk ((Internal.PalmMeasures.measurable_sub_dirac 0).comp measurable_snd)

/-- The addition of a point at the origin is measurable on the pairs. -/
private theorem measurable_restore :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) ↦ (p.1, p.2 + Measure.dirac 0)) :=
  measurable_fst.prodMk ((Internal.PalmMeasures.measurable_add_dirac_const 0).comp measurable_snd)

/-- Seen from almost every point of a point measure `μ`, the measure `μ` is a countable sum of Dirac
masses, plus the Dirac mass at the origin. -/
private theorem ae_exists_translate_eq_sum_add_dirac {μ : Measure (EuclideanSpace ℝ (Fin d))} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure) :
    ∀ᵐ x ∂μ, ∃ (κ : Type) (_ : Countable κ) (t : κ → EuclideanSpace ℝ (Fin d)),
      μ.translate (-x) = Measure.sum (fun j ↦ Measure.dirac (t j)) + Measure.dirac 0 := by
  obtain ⟨ι, hι, s, rfl⟩ := Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
  refine Measure.ae_sum_iff.2 fun i ↦ ?_
  rw [ae_dirac_eq]
  refine ⟨({i}ᶜ : Set ι), inferInstance, fun j ↦ s j + -s i, ?_⟩
  have hsum : (Measure.sum fun k ↦ Measure.dirac (s k)).translate (-s i) = Measure.sum fun k ↦ Measure.dirac (s k + -s i) := by
    rw [Measure.translate, Measure.map_sum (measurable_add_const (-s i)).aemeasurable]
    simp_rw [Measure.map_dirac' (measurable_add_const (-s i))]
  rw [hsum, ← Measure.sum_add_sum_compl ({i} : Set ι), add_comm]
  congr 1
  rw [Measure.sum_fintype]
  simp

/-- The integral with respect to `reducedPalmPair Q`. -/
private theorem lintegral_reducedPalmPair_fst {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite)
    {f : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂reducedPalmPair Q = ∫⁻ μ, ∫⁻ x, f (x, μ.translate (-x) - Measure.dirac 0) ∂μ ∂Q := by
  rw [reducedPalmPair, lintegral_map hf measurable_delete]
  exact lintegral_centeredPalmPair_fst hQ (hf.comp measurable_delete)

/-- The joint reconstruction: if the point at the origin is added to the reduced cluster, then the
joint Palm law of the position of the selected point and of the cluster seen from it is recovered.
-/
theorem PalmCenter.restore {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite ∧ μ.IsPointMeasure) :
    (reducedPalmPair Q).map (fun p ↦ (p.1, p.2 + Measure.dirac 0)) = centeredPalmPair Q := by
  have hb : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite := hQ.mono fun _ h ↦ h.1
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_restore, lintegral_centeredPalmPair_fst hb hf,
    lintegral_reducedPalmPair_fst (f := fun p ↦ f (p.1, p.2 + Measure.dirac 0)) hb (hf.comp measurable_restore)]
  refine lintegral_congr_ae ?_
  filter_upwards [hQ] with μ hμ
  refine lintegral_congr_ae ?_
  filter_upwards [ae_exists_translate_eq_sum_add_dirac hμ.1 hμ.2] with x hx
  obtain ⟨κ, _, t, ht⟩ := hx
  simp only [ht, Measure.add_sub_cancel]

/-- The integral with respect to `reducedPalmPair Q`, where the selected point is deleted; the
position of the selected point has the law `Q.join`; and adding a point at the origin to the reduced
cluster gives the centered Palm law. -/
theorem lintegral_reducedPalmPair {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite ∧ μ.IsPointMeasure)
    {f : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂reducedPalmPair Q = ∫⁻ μ, ∫⁻ x, f (x, μ.translate (-x) - Measure.dirac 0) ∂μ ∂Q ∧ (reducedPalmPair Q).fst = Q.join ∧
      (reducedPalmLaw Q).map (fun μ ↦ μ + Measure.dirac 0) = centeredPalmLaw Q := by
  have hb : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite := hQ.mono fun _ h ↦ h.1
  refine ⟨lintegral_reducedPalmPair_fst hb hf, ?_, ?_⟩
  · refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    rw [Measure.fst, lintegral_map hg measurable_fst,
      lintegral_reducedPalmPair_fst (f := fun p ↦ g p.1) hb (hg.comp measurable_fst), Measure.lintegral_join hg.aemeasurable]
  · rw [centeredPalmLaw, ← PalmCenter.restore hQ, reducedPalmLaw, Measure.snd, Measure.snd,
      Measure.map_map (Internal.PalmMeasures.measurable_add_dirac_const 0) measurable_snd, Measure.map_map measurable_snd measurable_restore]
    rfl

/-- If `Q` is carried by the finite point measures, then so is the law of the reduced cluster. -/
theorem PalmCenter.support {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ᵐ μ ∂Q, IsFiniteMeasure μ ∧ μ.IsPointMeasure) :
    ∀ᵐ p ∂reducedPalmPair Q, IsFiniteMeasure p.2 ∧ p.2.IsPointMeasure := by
  have hb : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite := hQ.mono fun μ h ↦ by
    have := h.1
    infer_instance
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × Measure (EuclideanSpace ℝ (Fin d)) | IsFiniteMeasure p.2 ∧ p.2.IsPointMeasure} :=
    (FiniteMeasure.measurableSet_isFiniteMeasure.inter Internal.PointProcesses.measurableSet_isPointMeasure).preimage measurable_snd
  rw [ae_iff, ← Set.compl_ofPred, ← lintegral_indicator_one hS.compl, lintegral_reducedPalmPair_fst hb (measurable_one.indicator hS.compl)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hQ, hb] with μ hμ hμb
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_exists_translate_eq_sum_add_dirac hμb hμ.2] with x hx
  obtain ⟨κ, _, t, ht⟩ := hx
  have hfin : IsFiniteMeasure μ := hμ.1
  have htr : IsFiniteMeasure (μ.translate (-x)) := by
    rw [Measure.translate]
    infer_instance
  have hrem : IsFiniteMeasure (Measure.sum fun j ↦ Measure.dirac (t j)) :=
    isFiniteMeasure_of_le (μ.translate (-x)) (ht ▸ Measure.le_add_right le_rfl)
  refine Set.indicator_of_notMem (Set.notMem_compl_iff.2 ?_) _
  change IsFiniteMeasure (μ.translate (-x) - Measure.dirac 0) ∧ (μ.translate (-x) - Measure.dirac 0).IsPointMeasure
  rw [ht, Measure.add_sub_cancel]
  exact ⟨hrem, Internal.PointProcesses.isPointMeasure_sum_dirac t inferInstance⟩

/-! ### Size bias -/

/-- The size of the reduced cluster is size biased: the mass of `{‖μ‖ = k}` for the reduced Palm law
is `k + 1` times the mass of `{‖μ‖ = k + 1}` for `Q`. No finiteness of `Q` is needed. -/
theorem reducedPalmLaw_size_eq {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite ∧ μ.IsPointMeasure) (k : ℕ) :
    reducedPalmLaw Q {μ | μ Set.univ = k} = (k + 1 : ℝ≥0∞) * Q {μ | μ Set.univ = (k + 1 : ℝ≥0∞)} := by
  have hb : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite := hQ.mono fun _ h ↦ h.1
  have hm (c : ℝ≥0∞) : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ Set.univ = c} :=
    Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton c)
  have hone : Measurable ({μ : Measure (EuclideanSpace ℝ (Fin d)) | μ Set.univ = k}.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)) := measurable_one.indicator (hm k)
  rw [← lintegral_indicator_one (hm k), reducedPalmLaw, Measure.snd, lintegral_map hone measurable_snd,
    lintegral_reducedPalmPair_fst (f := fun p ↦ {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ Set.univ = k}.indicator 1 p.2) hb
      (hone.comp measurable_snd), ← lintegral_indicator_one (hm (k + 1)),
    ← lintegral_const_mul _ (measurable_one.indicator (hm (k + 1)))]
  refine lintegral_congr_ae ?_
  filter_upwards [hQ] with μ hμ
  have hx : ∀ᵐ x ∂μ, {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ Set.univ = k}.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (μ.translate (-x) - Measure.dirac 0) =
      {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ Set.univ = (k + 1 : ℝ≥0∞)}.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) μ := by
    filter_upwards [ae_exists_translate_eq_sum_add_dirac hμ.1 hμ.2] with x hx
    obtain ⟨κ, _, t, ht⟩ := hx
    have hmass : μ Set.univ = (Measure.sum fun j ↦ Measure.dirac (t j)) Set.univ + 1 := by
      have h := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦ ν Set.univ) ht
      simpa only [Measure.translate, Measure.map_apply (measurable_add_const (-x)) MeasurableSet.univ, Set.preimage_univ, Measure.add_apply,
        measure_univ] using h
    rw [ht, Measure.add_sub_cancel]
    refine Set.indicator_eq_indicator ?_ rfl
    change _ = (k : ℝ≥0∞) ↔ μ Set.univ = (k + 1 : ℝ≥0∞)
    rw [hmass, ENNReal.add_left_inj ENNReal.one_ne_top]
  refine (lintegral_congr_ae hx).trans ?_
  rw [lintegral_const]
  by_cases h : μ Set.univ = (k + 1 : ℝ≥0∞)
  · rw [h, mul_comm]
  · have h0 : {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ Set.univ = (k + 1 : ℝ≥0∞)}.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) μ = 0 :=
      Set.indicator_of_notMem (show μ ∉ {μ : Measure (EuclideanSpace ℝ (Fin d)) | μ Set.univ = (k + 1 : ℝ≥0∞)} from h) _
    rw [h0, zero_mul, mul_zero]

end Kallenberg.Internal.ParticleSystems
