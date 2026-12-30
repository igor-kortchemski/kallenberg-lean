/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.PairIteration
import Kallenberg.Internal.ParticleSystems.ClusterMarks
import Kallenberg.Internal.Measure.OrbitMeasures
import Kallenberg.Measure.Localized
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
import Kallenberg.Internal.ParticleSystems.PalmCenter
-- `import all` for the private `measurable_delete`
import all Kallenberg.Internal.ParticleSystems.PalmCenter
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results: Binary offspring counterexample

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PalmTrees`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

private abbrev E := EuclideanSpace ℝ (Fin 1)

private noncomputable def e : E := EuclideanSpace.single 0 1

private noncomputable def c : ℝ≥0∞ := 2⁻¹

private noncomputable def kfun (s : E) : Measure (Measure E) :=
  c • Measure.dirac (0 : Measure E) +
    c • Measure.dirac (Measure.dirac s + Measure.dirac (s + e))

private lemma kfun_measurable : Measurable kfun := by
  have h1 : Measurable fun s : E => Measure.dirac (Measure.dirac s + Measure.dirac (s + e)) := by
    refine Measure.measurable_dirac.comp ?_
    refine Measurable.add ?_ ?_
    · exact Measure.measurable_dirac.comp measurable_id
    · exact Measure.measurable_dirac.comp (measurable_add_const e)
  unfold kfun
  exact measurable_const.add ((Kallenberg.Internal.PointProcesses.measurable_smul_measure c).comp h1)

private noncomputable def kernel : Kernel E (Measure E) := ⟨kfun, kfun_measurable⟩

private lemma kernel_apply (s : E) : kernel s = c • Measure.dirac (0 : Measure E) +
    c • Measure.dirac (Measure.dirac s + Measure.dirac (s + e)) := rfl

private lemma c_ne_zero : c ≠ 0 := by unfold c; norm_num
private lemma two_c : c + c = 1 := by
  unfold c
  rw [← mul_two]
  exact ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)

private lemma cmul_two : c * 2 = 1 := by
  unfold c
  exact ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)

private lemma isProbabilityMeasure_kernel (s : E) : IsProbabilityMeasure (kernel s) := by
  refine ⟨?_⟩
  rw [kernel_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  rw [Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact two_c

private lemma ae_bf_kernel (s : E) : ∀ᵐ μ ∂kernel s, μ.IsBoundedlyFinite := by
  rw [kernel_apply, ae_add_measure_iff]
  constructor
  · rw [Measure.ae_ennreal_smul_measure_iff c_ne_zero]
    rw [ae_dirac_iff BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
    infer_instance
  · rw [Measure.ae_ennreal_smul_measure_iff c_ne_zero]
    rw [ae_dirac_iff BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
    infer_instance

private lemma ae_pt_kernel (s : E) : ∀ᵐ μ ∂kernel s, μ.IsPointMeasure := by
  classical
  rw [kernel_apply, ae_add_measure_iff]
  constructor
  · rw [Measure.ae_ennreal_smul_measure_iff c_ne_zero]
    rw [ae_dirac_iff Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure]
    intro B hB hb
    refine ⟨0, ?_⟩
    simp
  · rw [Measure.ae_ennreal_smul_measure_iff c_ne_zero]
    rw [ae_dirac_iff Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure]
    intro B hB hb
    refine ⟨(if s ∈ B then 1 else 0) + (if s + e ∈ B then 1 else 0), ?_⟩
    rw [Measure.add_apply, Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hB]
    by_cases h1 : s ∈ B
    · by_cases h2 : s + e ∈ B
      · simp [h1, h2]; norm_num
      · simp [h1, h2]
    · by_cases h2 : s + e ∈ B
      · simp [h1, h2]
      · simp [h1, h2]

private lemma crit_kernel (s : E) : ∫⁻ μ, μ Set.univ ∂kernel s = 1 := by
  rw [kernel_apply, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (Measure.measurable_coe MeasurableSet.univ),
    lintegral_dirac' _ (Measure.measurable_coe MeasurableSet.univ)]
  have h2 : (Measure.dirac s + Measure.dirac (s + e) : Measure E) Set.univ = 2 := by
    rw [Measure.add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Measure.dirac_apply' _ MeasurableSet.univ]
    simp
    norm_num
  rw [h2]
  simp only [Measure.coe_zero, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add]
  exact cmul_two

private lemma shift_kernel (s x : E) : kernel (s + x) = (kernel s).map (Measure.translate x) := by
  rw [kernel_apply, kernel_apply]
  have htr : Measurable (Measure.translate x : Measure E → Measure E) :=
    Kallenberg.Internal.ErgodicTheory.measurable_translate x
  rw [Measure.map_add _ _ htr, Measure.map_smul _ htr.aemeasurable, Measure.map_smul _ htr.aemeasurable]
  rw [Measure.map_dirac' htr, Measure.map_dirac' htr]
  unfold Measure.translate
  rw [Measure.map_zero, Measure.map_add _ _ (measurable_add_const x)]
  simp only [Measure.map_dirac]
  rw [show s + e + x = s + x + e by abel]

private lemma clusterKernel_kernel : IsClusterKernel kernel :=
  ⟨⟨isProbabilityMeasure_kernel⟩, ae_bf_kernel, ae_pt_kernel⟩

private lemma critical_kernel : IsCriticalCluster kernel := crit_kernel

private lemma shiftInvariant_kernel : IsShiftInvariantCluster kernel := shift_kernel

-- Now the age-one law
private noncomputable def mu0 : Measure E := 0
private noncomputable def mu2 : Measure E := Measure.dirac (0 : E) + Measure.dirac e

private lemma mu0_bf : mu0.IsBoundedlyFinite := by unfold mu0; infer_instance
private lemma mu2_bf : mu2.IsBoundedlyFinite := by unfold mu2; infer_instance

private lemma Q1_eq : clusterIterate kernel 1 0 = c • Measure.dirac mu0 + c • Measure.dirac mu2 := by
  have hMK : IsMarkovKernel kernel := ⟨isProbabilityMeasure_kernel⟩
  rw [(clusterIterate_zero_and_one kernel).2]
  rw [kernel_apply 0]
  simp only [zero_add, mu0, mu2]

private lemma Q1_bf : ∀ᵐ μ ∂clusterIterate kernel 1 0, μ.IsBoundedlyFinite := by
  rw [Q1_eq, ae_add_measure_iff]
  constructor
  · rw [Measure.ae_ennreal_smul_measure_iff c_ne_zero]
    rw [ae_dirac_iff BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
    exact mu0_bf
  · rw [Measure.ae_ennreal_smul_measure_iff c_ne_zero]
    rw [ae_dirac_iff BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
    exact mu2_bf

private lemma Q1_sfinite : SFinite (clusterIterate kernel 1 0) := by
  rw [Q1_eq]
  infer_instance

private lemma compProd_dirac_zero :
    (Measure.dirac (mu0 : Measure E) ⊗ₘ Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := E)) = 0 := by
  have hK : IsSFiniteKernel (Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := E)) :=
    Kallenberg.Internal.PalmMeasures.isSFiniteKernel_evalKernelVersion
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf]
  have hH : Measurable fun μ : Measure E => ∫⁻ y : E, f (μ, y)
      ∂(Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := E)) μ :=
    Measurable.lintegral_kernel_prod_right' (κ := Kallenberg.Internal.PalmMeasures.evalKernelVersion) hf
  rw [lintegral_dirac' _ hH]
  have h0 : Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := E) mu0 = 0 := by
    rw [Kallenberg.Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite (μ := mu0) mu0_bf]
    rfl
  rw [h0, lintegral_zero_measure, lintegral_zero_measure]

private lemma compProd_dirac_mu2 :
    (Measure.dirac (mu2 : Measure E) ⊗ₘ Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := E)) =
      Measure.dirac ((mu2, (0 : E))) + Measure.dirac ((mu2, e)) := by
  have hK : IsSFiniteKernel (Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := E)) :=
    Kallenberg.Internal.PalmMeasures.isSFiniteKernel_evalKernelVersion
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf]
  have hH : Measurable fun μ : Measure E => ∫⁻ y : E, f (μ, y)
      ∂(Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := E)) μ :=
    Measurable.lintegral_kernel_prod_right' (κ := Kallenberg.Internal.PalmMeasures.evalKernelVersion) hf
  rw [lintegral_dirac' _ hH]
  have hμ2 : Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := E) mu2 = mu2 := by
    rw [Kallenberg.Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite (μ := mu2) mu2_bf]
  rw [hμ2]
  have hlhs : ∫⁻ y : E, f (mu2, y) ∂mu2 = f (mu2, (0 : E)) + f (mu2, e) := by
    rw [mu2, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
  rw [hlhs, lintegral_add_measure, lintegral_dirac' _ hf, lintegral_dirac' _ hf]

private lemma compProd_Q1 :
    (clusterIterate kernel 1 0 ⊗ₘ Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := E)) =
      c • (Measure.dirac ((mu2, (0 : E))) + Measure.dirac ((mu2, e))) := by
  have hK : IsSFiniteKernel (Kallenberg.Internal.PalmMeasures.evalKernelVersion (S := E)) :=
    Kallenberg.Internal.PalmMeasures.isSFiniteKernel_evalKernelVersion
  rw [Q1_eq, Measure.compProd_add_left, Measure.compProd_smul_left, Measure.compProd_smul_left,
    compProd_dirac_zero, compProd_dirac_mu2, smul_zero, zero_add]

private lemma measurable_F :
    Measurable (fun p : Measure E × E =>
      (p.2, PalmCenter.shift (-p.2) p.1) : Measure E × E → E × Measure E) :=
  measurable_snd.prodMk
    (PalmCenter.measurable_shift.comp (measurable_snd.neg.prodMk measurable_fst))

private lemma shift_zero_of_bf {μ : Measure E} (hμ : μ.IsBoundedlyFinite) :
    PalmCenter.shift 0 μ = μ := by
  rw [PalmCenter.shift_of_isBoundedlyFinite hμ, Kallenberg.Internal.ErgodicTheory.translate_zero]

private lemma shift_neg_e_mu2 :
    PalmCenter.shift (-e) mu2 = Measure.dirac (-e) + Measure.dirac (0 : E) := by
  rw [PalmCenter.shift_of_isBoundedlyFinite mu2_bf]
  unfold mu2 Measure.translate
  rw [Measure.map_add _ _ (measurable_add_const (-e))]
  simp only [Measure.map_dirac]
  simp

private lemma centeredPalmPair_Q1 :
    centeredPalmPair (clusterIterate kernel 1 0) =
      c • (Measure.dirac ((0 : E), mu2) + Measure.dirac (e, Measure.dirac (-e) + Measure.dirac (0 : E))) := by
  have hQ1_sf : SFinite (clusterIterate kernel 1 0) := Q1_sfinite
  have hpair := PalmCenter.pair (Q := clusterIterate kernel 1 0) Q1_bf
  rw [hpair, compProd_Q1, Measure.map_smul _ measurable_F.aemeasurable]
  congr 1
  rw [Measure.map_add _ _ measurable_F, Measure.map_dirac' measurable_F, Measure.map_dirac' measurable_F]
  congr 1
  · simp only [neg_zero, shift_zero_of_bf mu2_bf]
  · simp only [shift_neg_e_mu2]

private lemma sub_dirac_mu2 : mu2 - Measure.dirac (0 : E) = Measure.dirac e := by
  unfold mu2
  rw [add_comm, Measure.add_sub_cancel]

private lemma sub_dirac_mu2' : (Measure.dirac (-e) + Measure.dirac (0 : E)) - Measure.dirac (0 : E) = Measure.dirac (-e) := by
  exact Measure.add_sub_cancel

private lemma reducedPalmPair_Q1 :
    reducedPalmPair (clusterIterate kernel 1 0) =
      c • (Measure.dirac ((0 : E), Measure.dirac e) + Measure.dirac (e, Measure.dirac (-e))) := by
  rw [reducedPalmPair, centeredPalmPair_Q1, Measure.map_smul _ measurable_delete.aemeasurable]
  congr 1
  rw [Measure.map_add _ _ measurable_delete, Measure.map_dirac' measurable_delete, Measure.map_dirac' measurable_delete]
  congr 1
  · simp only [sub_dirac_mu2]
  · simp only [sub_dirac_mu2']

private lemma reducedPalmLaw_Q1 :
    reducedPalmLaw (clusterIterate kernel 1 0) =
      c • (Measure.dirac (Measure.dirac e) + Measure.dirac (Measure.dirac (-e))) := by
  rw [reducedPalmLaw, reducedPalmPair_Q1, Measure.snd]
  rw [Measure.map_smul _ measurable_snd.aemeasurable]
  congr 1
  rw [Measure.map_add _ _ measurable_snd, Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd]

-- coordinate helpers
private lemma ext_coord {x y : E} (h : x 0 = y 0) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i
  simpa using h

private lemma neg_e_eq : -e = EuclideanSpace.single 0 (-1) := by
  apply ext_coord
  simp [e]

private lemma neg_e_add_neg_e : (-e) + (-e) = EuclideanSpace.single 0 (-2) := by
  rw [neg_e_eq, show (-2 : ℝ) = -1 + -1 by norm_num]
  simpa using (PiLp.single_add (β := fun _ : Fin 1 => ℝ) 2 0
    (a := (-1 : ℝ)) (b := (-1 : ℝ))).symm

private lemma c_mul_c_add : c * c + c * c = c := by
  rw [← mul_add, two_c, mul_one]

private lemma M1_eq :
    (clusterStepKernel (clusterIterate kernel 1) ∘ₘ reducedPalmLaw (clusterIterate kernel 1 0)) =
      c • Measure.dirac (0 : Measure E) +
        (c * c) • Measure.dirac (Measure.dirac e + Measure.dirac (e + e)) +
        (c * c) • Measure.dirac (Measure.dirac (-e) + Measure.dirac (0 : E)) := by
  have hMK : IsMarkovKernel kernel := ⟨isProbabilityMeasure_kernel⟩
  rw [reducedPalmLaw_Q1, (clusterIterate_zero_and_one kernel).2]
  have hstep : Measurable (⇑(clusterStepKernel kernel) : Measure E → Measure (Measure E)) :=
    (clusterStepKernel kernel).measurable
  rw [Measure.bind_smul _ _ hstep.aemeasurable, Kallenberg.Internal.Measure.bind_add_of_measurable _ _ hstep]
  rw [Measure.dirac_bind hstep, Measure.dirac_bind hstep, ClusterMarks.single e, ClusterMarks.single (-e)]
  rw [kernel_apply e, kernel_apply (-e)]
  have hneg : -e + e = (0 : E) := by abel
  rw [hneg]
  refine Measure.ext fun A hA => ?_
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA]
  set a : ℝ≥0∞ := A.indicator 1 (0 : Measure E)
  set b : ℝ≥0∞ := A.indicator 1 (Measure.dirac e + Measure.dirac (e + e))
  set d : ℝ≥0∞ := A.indicator 1 (Measure.dirac (-e) + Measure.dirac (0 : E))
  have halg : c * (c * a + c * b + (c * a + c * d)) =
      (c * c + c * c) * a + c * c * b + c * c * d := by
    simp only [mul_add, add_mul, mul_assoc]
    ac_rfl
  rw [halg, c_mul_c_add]

-- atoms for age 2 and pair
private noncomputable abbrev ev1 : Measure E := 0
private noncomputable abbrev ev2 : Measure E := Measure.dirac e + Measure.dirac (e + e)
private noncomputable abbrev ev3 : Measure E := Measure.dirac (-e) + Measure.dirac (0 : E)
private noncomputable abbrev pr1 : E × Measure E := (0, Measure.dirac e)
private noncomputable abbrev pr2 : E × Measure E := (e, Measure.dirac (-e))

private lemma hM1_bf :
    ∀ᵐ x ∂(clusterStepKernel (clusterIterate kernel 1) ∘ₘ reducedPalmLaw (clusterIterate kernel 1 0)),
      x.IsBoundedlyFinite := by
  rw [M1_eq, ae_add_measure_iff, ae_add_measure_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Measure.ae_ennreal_smul_measure_iff c_ne_zero]
    rw [ae_dirac_iff BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
    infer_instance
  · rw [Measure.ae_ennreal_smul_measure_iff (mul_ne_zero c_ne_zero c_ne_zero)]
    rw [ae_dirac_iff BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
    infer_instance
  · rw [Measure.ae_ennreal_smul_measure_iff (mul_ne_zero c_ne_zero c_ne_zero)]
    rw [ae_dirac_iff BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
    infer_instance

private noncomputable abbrev Fshift (p : Measure E × (E × Measure E)) : Measure E :=
  PalmCenter.shift (-p.2.1) p.1 + p.2.2

private noncomputable abbrev Fraw (p : Measure E × (E × Measure E)) : Measure E :=
  Measure.translate (-p.2.1) p.1 + p.2.2

private lemma measurable_Fshift : Measurable Fshift := by
  unfold Fshift
  exact (PalmCenter.measurable_shift.comp
      (measurable_snd.fst.neg.prodMk measurable_fst)).add measurable_snd.snd

private lemma Fraw_ae_Fshift :
    Fraw =ᵐ[((clusterStepKernel (clusterIterate kernel 1) ∘ₘ reducedPalmLaw (clusterIterate kernel 1 0)).prod
      (reducedPalmPair (clusterIterate kernel 1 0)))] Fshift := by
  have hsf : SFinite (reducedPalmPair (clusterIterate kernel 1 0)) := by
    rw [reducedPalmPair_Q1]
    infer_instance
  have hbf_prod : ∀ᵐ p ∂((clusterStepKernel (clusterIterate kernel 1) ∘ₘ reducedPalmLaw (clusterIterate kernel 1 0)).prod
      (reducedPalmPair (clusterIterate kernel 1 0))), p.1.IsBoundedlyFinite :=
    (Measure.quasiMeasurePreserving_fst
      (μ := clusterStepKernel (clusterIterate kernel 1) ∘ₘ reducedPalmLaw (clusterIterate kernel 1 0))
      (ν := reducedPalmPair (clusterIterate kernel 1 0))).ae hM1_bf
  filter_upwards [hbf_prod] with p hp
  unfold Fraw Fshift
  rw [PalmCenter.shift_of_isBoundedlyFinite hp]

-- coordinate and inequality helpers
private noncomputable abbrev s0 : E := EuclideanSpace.single 0 (-2)

private lemma ne_s0_of_coord {x : E} (h : x 0 ≠ -2) : x ≠ s0 := by
  intro hx
  apply h
  have := congrArg (fun z : E => z 0) hx
  simpa [s0] using this

private lemma zero_ne_s0 : (0 : E) ≠ s0 := ne_s0_of_coord (by norm_num)
private lemma e_ne_s0 : e ≠ s0 := ne_s0_of_coord (by norm_num [e])
private lemma neg_e_ne_s0 : -e ≠ s0 := ne_s0_of_coord (by norm_num [e])
private lemma two_e_ne_s0 : e + e ≠ s0 := ne_s0_of_coord (by norm_num [e])

-- values of g at the six atoms
private noncomputable abbrev g (p : Measure E × (E × Measure E)) : ℝ≥0∞ := (Fshift p) {s0}
private lemma g_ev1_pr1 : g (ev1, pr1) = 0 := by
  unfold g Fshift pr1 ev1
  simp only [neg_zero]
  rw [PalmCenter.shift_of_isBoundedlyFinite (by infer_instance : (0 : Measure E).IsBoundedlyFinite) 0]
  rw [Kallenberg.Internal.ErgodicTheory.translate_zero]
  rw [Measure.add_apply, Measure.coe_zero, Pi.zero_apply, zero_add,
    Measure.dirac_apply' _ (measurableSet_singleton s0)]
  simp [e_ne_s0]

private lemma g_ev1_pr2 : g (ev1, pr2) = 0 := by
  unfold g Fshift pr2 ev1
  have h0bf : (0 : Measure E).IsBoundedlyFinite := inferInstance
  rw [PalmCenter.shift_of_isBoundedlyFinite h0bf (-e)]
  rw [Measure.translate, Measure.map_zero]
  rw [Measure.add_apply, Measure.coe_zero, Pi.zero_apply, zero_add,
    Measure.dirac_apply' _ (measurableSet_singleton s0)]
  simp [neg_e_ne_s0]

private lemma g_ev2_pr1 : g (ev2, pr1) = 0 := by
  unfold g Fshift pr1 ev2
  simp only [neg_zero]
  have hbf : (Measure.dirac e + Measure.dirac (e + e) : Measure E).IsBoundedlyFinite := inferInstance
  rw [PalmCenter.shift_of_isBoundedlyFinite hbf 0]
  rw [Kallenberg.Internal.ErgodicTheory.translate_zero]
  simp only [Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton s0)]
  simp [e_ne_s0, two_e_ne_s0]

private lemma g_ev2_pr2 : g (ev2, pr2) = 0 := by
  unfold g Fshift pr2 ev2
  have hbf : (Measure.dirac e + Measure.dirac (e + e) : Measure E).IsBoundedlyFinite := inferInstance
  rw [PalmCenter.shift_of_isBoundedlyFinite hbf (-e)]
  unfold Measure.translate
  rw [Measure.map_add _ _ (measurable_add_const (-e))]
  rw [Measure.map_dirac, Measure.map_dirac]
  simp only [Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton s0)]
  have h1 : e + -e = (0 : E) := by abel
  have h2 : e + e + -e = e := by abel
  rw [h1, h2]
  simp [zero_ne_s0, e_ne_s0, neg_e_ne_s0]

private lemma g_ev3_pr1 : g (ev3, pr1) = 0 := by
  unfold g Fshift pr1 ev3
  simp only [neg_zero]
  have hbf : (Measure.dirac (-e) + Measure.dirac (0 : E) : Measure E).IsBoundedlyFinite := inferInstance
  rw [PalmCenter.shift_of_isBoundedlyFinite hbf 0]
  rw [Kallenberg.Internal.ErgodicTheory.translate_zero]
  simp only [Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton s0)]
  simp [zero_ne_s0, neg_e_ne_s0, e_ne_s0]

private lemma g_ev3_pr2 : g (ev3, pr2) = 1 := by
  unfold g Fshift pr2 ev3
  have hbf : (Measure.dirac (-e) + Measure.dirac (0 : E) : Measure E).IsBoundedlyFinite := inferInstance
  rw [PalmCenter.shift_of_isBoundedlyFinite hbf (-e)]
  unfold Measure.translate
  rw [Measure.map_add _ _ (measurable_add_const (-e))]
  rw [Measure.map_dirac, Measure.map_dirac]
  simp only [Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton s0)]
  have h1 : -e + -e = s0 := neg_e_add_neg_e
  have h2 : (0 : E) + -e = -e := by abel
  rw [h1, h2]
  simp [neg_e_ne_s0]

private lemma c_c_c : c * c * c = (8⁻¹ : ℝ≥0∞) := by
  unfold c
  rw [show (8 : ℝ≥0∞) = 2 * 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]

private lemma M1_eq' :
    clusterStepKernel (clusterIterate kernel 1) ∘ₘ reducedPalmLaw (clusterIterate kernel 1 0) =
      c • Measure.dirac ev1 + (c * c) • Measure.dirac ev2 + (c * c) • Measure.dirac ev3 := by
  simpa [ev1, ev2, ev3] using M1_eq

private lemma P1_eq :
    reducedPalmPair (clusterIterate kernel 1 0) =
      c • (Measure.dirac pr1 + Measure.dirac pr2) := by
  simpa [pr1, pr2] using reducedPalmPair_Q1

private lemma age2_integral :
    ∫⁻ μ, μ {s0} ∂reducedPalmLaw (clusterIterate kernel (1 + 1) 0) = 8⁻¹ := by
  rw [reducedPalmLaw_clusterIterate_add clusterKernel_kernel critical_kernel shiftInvariant_kernel 1 1]
  rw [Measure.map_congr Fraw_ae_Fshift]
  have hf : Measurable fun μ : Measure E => μ {s0} :=
    Measure.measurable_coe (measurableSet_singleton s0)
  rw [lintegral_map hf measurable_Fshift]
  rw [M1_eq', P1_eq]
  have hg : Measurable g := hf.comp measurable_Fshift
  rw [lintegral_prod (f := fun p : Measure E × (E × Measure E) => (Fshift p) {s0}) hg.aemeasurable]
  have hinner : ∀ x : Measure E,
      ∫⁻ y : E × Measure E, g (x, y) ∂(c • (Measure.dirac pr1 + Measure.dirac pr2)) =
        c * (g (x, pr1) + g (x, pr2)) := by
    intro x
    rw [lintegral_smul_measure, lintegral_add_measure,
      lintegral_dirac' (f := fun y : E × Measure E => g (x, y)) pr1
        (hg.comp (measurable_const.prodMk measurable_id)),
      lintegral_dirac' (f := fun y : E × Measure E => g (x, y)) pr2
        (hg.comp (measurable_const.prodMk measurable_id)), smul_eq_mul]
  rw [lintegral_congr hinner]
  have hHmeas : Measurable fun x : Measure E => c * (g (x, pr1) + g (x, pr2)) :=
    measurable_const.mul
      ((hg.comp (measurable_id.prodMk measurable_const)).add
        (hg.comp (measurable_id.prodMk measurable_const)))
  simp only [lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ hHmeas, smul_eq_mul]
  rw [g_ev1_pr1, g_ev1_pr2, g_ev2_pr1, g_ev2_pr2, g_ev3_pr1, g_ev3_pr2]
  simp only [add_zero, mul_zero, zero_add, mul_one]
  exact c_c_c

private lemma ev1_s0 : ev1 {s0} = 0 := by
  unfold ev1
  simp

private lemma ev2_s0 : ev2 {s0} = 0 := by
  unfold ev2
  rw [Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton s0),
    Measure.dirac_apply' _ (measurableSet_singleton s0)]
  simp [e_ne_s0, two_e_ne_s0]

private lemma ev3_s0 : ev3 {s0} = 0 := by
  unfold ev3
  rw [Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton s0),
    Measure.dirac_apply' _ (measurableSet_singleton s0)]
  simp [neg_e_ne_s0, zero_ne_s0]

private lemma conv_integral :
    ∫⁻ μ, μ {s0} ∂((reducedPalmLaw (clusterIterate kernel 1 0)).bind
      (clusterStepKernel (clusterIterate kernel 1)) ∗ reducedPalmLaw (clusterIterate kernel 1 0)) = 0 := by
  have hB_sf : SFinite (reducedPalmLaw (clusterIterate kernel 1 0)) := by
    rw [reducedPalmLaw_Q1]
    infer_instance
  have hf : Measurable fun μ : Measure E => μ {s0} :=
    Measure.measurable_coe (measurableSet_singleton s0)
  rw [Measure.lintegral_conv hf]
  have hinner : ∀ x : Measure E,
      ∫⁻ y : Measure E, (x + y) {s0} ∂reducedPalmLaw (clusterIterate kernel 1 0) = x {s0} := by
    intro x
    rw [reducedPalmLaw_Q1]
    have hmeas : Measurable fun y : Measure E => (x + y) {s0} := by
      have hfun : (fun y : Measure E => (x + y) {s0}) = fun y => x {s0} + y {s0} := by
        funext y
        rw [Measure.add_apply]
      rw [hfun]
      exact measurable_const.add (Measure.measurable_coe (measurableSet_singleton s0))
    rw [lintegral_smul_measure, lintegral_add_measure,
      lintegral_dirac' _ hmeas, lintegral_dirac' _ hmeas, smul_eq_mul]
    have hde : (Measure.dirac (e : E)) {s0} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton s0)]
      simp [e_ne_s0]
    have hdm : (Measure.dirac (-e : E)) {s0} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton s0)]
      simp [neg_e_ne_s0]
    rw [show (x + Measure.dirac (e : E)) {s0} = x {s0} + 0 by
        rw [Measure.add_apply, hde],
      show (x + Measure.dirac (-e : E)) {s0} = x {s0} + 0 by
        rw [Measure.add_apply, hdm]]
    simp only [add_zero]
    rw [← mul_two (x {s0}), mul_comm (x {s0}) (2 : ℝ≥0∞), ← mul_assoc, cmul_two, one_mul]
  rw [lintegral_congr fun x => hinner x]
  rw [show (reducedPalmLaw (clusterIterate kernel 1 0)).bind
      (clusterStepKernel (clusterIterate kernel 1)) =
        clusterStepKernel (clusterIterate kernel 1) ∘ₘ reducedPalmLaw (clusterIterate kernel 1 0) from rfl]
  rw [M1_eq']
  simp only [lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ hf, smul_eq_mul]
  rw [ev1_s0, ev2_s0, ev3_s0]
  simp

/-- A counterexample for the reading of [kallenberg2021], Lemma 30.24, in which the convolution uses
no shift by the selected point. On the line, let a particle at `s` have no child, or two children at
`s` and `s + 1`, with probability `1/2` each. This cluster kernel is critical and shift invariant.
For `m = n = 1`, the mean mass at `-2` is `1/8` for `ν_2^0` and `0` for `(ν_1^0 ∘ ν_1) ∗ ν_1^0`,
where `∗` is convolution under addition of measures. Thus the two laws differ. -/
theorem exists_reducedPalmLaw_ne_conv :
    ∃ ν : Kernel (EuclideanSpace ℝ (Fin 1)) (Measure (EuclideanSpace ℝ (Fin 1))),
      (∀ s, ν s = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (Measure.dirac s + Measure.dirac (s + EuclideanSpace.single 0 1))) ∧
      IsClusterKernel ν ∧ IsCriticalCluster ν ∧ IsShiftInvariantCluster ν ∧
      ∫⁻ μ, μ {EuclideanSpace.single 0 (-2)} ∂reducedPalmLaw (clusterIterate ν (1 + 1) 0) = 8⁻¹ ∧
      ∫⁻ μ, μ {EuclideanSpace.single 0 (-2)} ∂((reducedPalmLaw (clusterIterate ν 1 0)).bind (clusterStepKernel (clusterIterate ν 1)) ∗
        reducedPalmLaw (clusterIterate ν 1 0)) = 0 ∧
      reducedPalmLaw (clusterIterate ν (1 + 1) 0) ≠
        (reducedPalmLaw (clusterIterate ν 1 0)).bind (clusterStepKernel (clusterIterate ν 1)) ∗ reducedPalmLaw (clusterIterate ν 1 0) := by
  refine ⟨kernel, ?_, clusterKernel_kernel, critical_kernel, shiftInvariant_kernel, age2_integral, conv_integral, ?_⟩
  · intro s
    simpa [c, e] using kernel_apply s
  · intro heq
    have h := congrArg (fun (m : Measure (Measure E)) => ∫⁻ μ, μ {s0} ∂m) heq
    rw [age2_integral, conv_integral] at h
    have h8 : (8⁻¹ : ℝ≥0∞) ≠ 0 := by norm_num
    exact h8 h

end Kallenberg.Internal.ParticleSystems
