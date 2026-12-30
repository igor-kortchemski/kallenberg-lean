/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.StationaryLaws
public import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms
-- `import all` for the private `poissonKernel_integral_expNeg`
import all Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms
public import Kallenberg.Internal.PointProcesses.KernelTransformChecks
-- `import all` for the private `integral_comp_measure`
import all Kallenberg.Internal.PointProcesses.KernelTransformChecks
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.Internal.PointProcesses.PoissonLaw
import Kallenberg.Internal.PointProcesses.ExpNeg
import Kallenberg.Internal.PalmMeasures.StationaryTranslations
import Kallenberg.Internal.LimitTheorems.LindebergFeller
import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.Internal.Measure.AsymptoticInvariance
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-! # Auxiliary results: Poisson start and monotone Laplace functionals

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterStability`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.PoissonOrbit

/-- The Laplace functional of a law `Q` of random measures, at a test function `g`. -/
noncomputable def laplaceFunctional {d : ℕ} (Q : Measure (Measure (EuclideanSpace ℝ (Fin d))))
    (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) : ℝ :=
  ∫ m, ENNReal.expNeg (∫⁻ x, g x ∂m) ∂Q

/-- The law of the Poisson point process on `ℝ^d` with intensity `c` times Lebesgue measure. -/
noncomputable def poissonStart (d : ℕ) (c : ℝ≥0) : Measure (Measure (EuclideanSpace ℝ (Fin d))) :=
  poissonKernel (EuclideanSpace ℝ (Fin d)) ((c : ℝ≥0∞) • volume)

/-- The one-step loss test function associated with a cluster kernel and a test function `g`:
the exponent `-log` of the Laplace transform of one cluster at `g`. -/
private noncomputable def T {d : ℕ} (ν : Kernel (EuclideanSpace ℝ (Fin d))
    (Measure (EuclideanSpace ℝ (Fin d)))) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
  fun x => ENNReal.negLog (∫ m, ENNReal.expNeg (∫⁻ y, g y ∂m) ∂ν x)

/-- The function `T ν g` is measurable. -/
private lemma measurable_T {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d))
    (Measure (EuclideanSpace ℝ (Fin d)))} {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : Measurable g) : Measurable (T ν g) := by
  unfold T
  refine Kallenberg.Internal.PointProcesses.measurable_negLog.comp ?_
  exact (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
    (Measure.measurable_lintegral hg)).stronglyMeasurable.integral_kernel.measurable

/-- The loss of the one-step test function `T ν g` at `x` is the mean loss of `g` against the
cluster rooted at `x`. -/
private lemma oneSubExpNeg_T_eq {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d))
    (Measure (EuclideanSpace ℝ (Fin d)))} [IsMarkovKernel ν]
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g)
    (x : EuclideanSpace ℝ (Fin d)) :
    ENNReal.oneSubExpNeg (T ν g x) =
      ∫⁻ m, ENNReal.oneSubExpNeg (∫⁻ y, g y ∂m) ∂ν x := by
  have : IsProbabilityMeasure (ν x) :=
    (inferInstance : IsMarkovKernel ν).isProbabilityMeasure x
  let h : ℝ := ∫ m, ENNReal.expNeg (∫⁻ y, g y ∂m) ∂ν x
  have hmem : h ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact integral_nonneg fun m => Kallenberg.Internal.PointProcesses.expNeg_nonneg _
    · calc
        h ≤ ∫ _m, (1 : ℝ) ∂ν x := by
              refine integral_mono ?_ (integrable_const 1)
                (fun m => Kallenberg.Internal.PointProcesses.expNeg_le_one _)
              exact Kallenberg.Internal.LimitTheorems.Lind.integrable_expNeg_comp
                (Measure.measurable_lintegral hg)
        _ = 1 := by simp
  have hT_eq : ENNReal.oneSubExpNeg (T ν g x) = ENNReal.ofReal (1 - h) := by
    unfold T
    rw [Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal,
      (Kallenberg.negLog_expNeg_and_expNeg_negLog).2 h hmem]
  rw [hT_eq]
  exact (Kallenberg.Internal.VagueConvergence.lintegral_oneSubExpNeg_eq_ofReal_one_sub_integral
    (P := ν x) (X := fun m : Measure (EuclideanSpace ℝ (Fin d)) => ∫⁻ y, g y ∂m)
    (Measure.measurable_lintegral hg)).symm

/-- `1 - e^{-x}` is subadditive on finite sums. -/
private lemma oneSubExpNeg_finset_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) :
    ENNReal.oneSubExpNeg (∑ i ∈ s, x i) ≤ ∑ i ∈ s, ENNReal.oneSubExpNeg (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      calc
        ENNReal.oneSubExpNeg (x a + ∑ i ∈ s, x i)
            ≤ ENNReal.oneSubExpNeg (x a) + ENNReal.oneSubExpNeg (∑ i ∈ s, x i) :=
              Kallenberg.Internal.PointProcesses.oneSubExpNeg_add_le _ _
        _ ≤ ENNReal.oneSubExpNeg (x a) + ∑ i ∈ s, ENNReal.oneSubExpNeg (x i) :=
              add_le_add_right ih _
        _ = ∑ i ∈ insert a s, ENNReal.oneSubExpNeg (x i) := by
              rw [Finset.sum_insert ha]

/-- The coercion `ℝ≥0∞ → EReal` preserves nonempty suprema. -/
private lemma coe_iSup_ennreal_ereal {ι : Type*} [Nonempty ι] (a : ι → ℝ≥0∞) :
    ((⨆ i, a i : ℝ≥0∞) : EReal) = ⨆ i, (a i : EReal) := by
  apply le_antisymm
  · have hnonneg : (0 : EReal) ≤ ⨆ i, (a i : EReal) :=
      le_iSup_of_le (Classical.arbitrary ι) (EReal.coe_ennreal_nonneg (a _))
    let b : ℝ≥0∞ := (⨆ i, (a i : EReal)).toENNReal
    have hb : (b : EReal) = ⨆ i, (a i : EReal) := EReal.coe_toENNReal hnonneg
    have hab : ∀ i, a i ≤ b := by
      intro i
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff, hb]
      exact le_iSup (fun i => (a i : EReal)) i
    have hle : (⨆ i, a i : ℝ≥0∞) ≤ b := iSup_le hab
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle).trans_eq hb
  · refine iSup_le fun i => ?_
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup a i)

/-- `e^{-x}` takes nonempty suprema to infima, in the `ℝ≥0∞`-valued version. -/
private lemma expNegENN_iSup_general {ι : Type*} [Nonempty ι] (a : ι → ℝ≥0∞) :
    Kallenberg.Internal.PointProcesses.expNegENN (⨆ i, a i) =
      ⨅ i, Kallenberg.Internal.PointProcesses.expNegENN (a i) := by
  have hcoe := coe_iSup_ennreal_ereal a
  have hneg : -((⨆ i, a i : ℝ≥0∞) : EReal) = ⨅ i, -(a i : EReal) := by
    rw [hcoe]
    apply le_antisymm
    · refine le_iInf fun i => ?_
      exact EReal.neg_le_neg_iff.mpr (le_iSup (fun i => (a i : EReal)) i)
    · rw [← EReal.neg_le_neg_iff, neg_neg]
      refine iSup_le fun i => ?_
      simpa using EReal.neg_le_neg_iff.mpr (iInf_le (fun j => -(a j : EReal)) i)
  simp only [Kallenberg.Internal.PointProcesses.expNegENN]
  rw [hneg]
  exact EReal.expOrderIso.map_iInf (fun i => -(a i : EReal))

/-- `1 - e^{-x}` takes nonempty suprema to suprema. -/
private lemma oneSubExpNeg_iSup_general {ι : Type*} [Nonempty ι] (a : ι → ℝ≥0∞) :
    ENNReal.oneSubExpNeg (⨆ i, a i) = ⨆ i, ENNReal.oneSubExpNeg (a i) := by
  simp only [Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_expNegENN]
  rw [expNegENN_iSup_general a, ENNReal.sub_iInf]

/-- `1 - e^{-x}` is countably subadditive for an arbitrary index type. -/
private lemma oneSubExpNeg_tsum_le_general {ι : Type*} (x : ι → ℝ≥0∞) :
    ENNReal.oneSubExpNeg (∑' i, x i) ≤ ∑' i, ENNReal.oneSubExpNeg (x i) := by
  rw [ENNReal.tsum_eq_iSup_sum, oneSubExpNeg_iSup_general]
  refine iSup_le fun s => ?_
  exact (oneSubExpNeg_finset_sum_le s x).trans (ENNReal.sum_le_tsum s)

/-- The loss of a cluster is at most the sum of the individual losses. -/
private lemma oneSubExpNeg_lintegral_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g)
    {m : Measure (EuclideanSpace ℝ (Fin d))}
    (hbf : m.IsBoundedlyFinite) (hpt : m.IsPointMeasure) :
    ENNReal.oneSubExpNeg (∫⁻ y, g y ∂m) ≤
      ∫⁻ y, ENNReal.oneSubExpNeg (g y) ∂m := by
  obtain ⟨ι, hι, s, hs⟩ :=
    Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
  classical
  let _ : Countable ι := hι
  have hg_meas : Measurable fun y : EuclideanSpace ℝ (Fin d) =>
      ENNReal.oneSubExpNeg (g y) :=
    Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp hg
  have h1 : ∫⁻ y, g y ∂m = ∑' i, g (s i) := by
    rw [← hs, lintegral_sum_measure]
    exact tsum_congr fun i => lintegral_dirac' (s i) hg
  have h2 : ∫⁻ y, ENNReal.oneSubExpNeg (g y) ∂m =
      ∑' i, ENNReal.oneSubExpNeg (g (s i)) := by
    rw [← hs, lintegral_sum_measure]
    exact tsum_congr fun i => lintegral_dirac' (s i) hg_meas
  rw [h1, h2]
  exact oneSubExpNeg_tsum_le_general (fun i => g (s i))

/-- The mean measure of the cluster rooted at `x` is the shift by `x` of the mean measure of the
cluster rooted at the origin. -/
private lemma lintegral_join_cluster_eq {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    (hi : IsShiftInvariantCluster ν) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : Measurable f) (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, f y ∂(ν x).join = ∫⁻ y, f (y + x) ∂(ν 0).join := by
  have hx : ν x = (ν 0).map (Measure.translate x) := by simpa using hi 0 x
  have hfx : Measurable fun y : EuclideanSpace ℝ (Fin d) => f (y + x) :=
    hf.comp (measurable_add_const x)
  rw [Measure.lintegral_join hf.aemeasurable, hx,
    lintegral_map (Measure.measurable_lintegral hf)
      (Kallenberg.Internal.ErgodicTheory.measurable_translate x)]
  rw [Measure.lintegral_join hfx.aemeasurable]
  refine lintegral_congr fun m => ?_
  simp only [Measure.translate]
  rw [lintegral_map hf (measurable_add_const x)]

/-- The mean of the cluster loss of a critical, shift invariant cluster kernel is its loss at the
origin, integrated over `ℝ^d`. -/
private lemma lintegral_join_cluster_volume_eq {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, f y ∂(ν x).join ∂volume) = ∫⁻ y, f y ∂volume := by
  have : IsProbabilityMeasure ((ν 0).join) :=
    ⟨by rw [Measure.join_apply MeasurableSet.univ]; exact hc 0⟩
  have hshift : ∀ x, ∫⁻ y, f y ∂(ν x).join =
      ∫⁻ y, f (y + x) ∂(ν 0).join := fun x => lintegral_join_cluster_eq hi hf x
  calc
    (∫⁻ x, ∫⁻ y, f y ∂(ν x).join ∂volume)
        = ∫⁻ x, ∫⁻ y, f (y + x) ∂(ν 0).join ∂volume := lintegral_congr hshift
    _ = ∫⁻ y, ∫⁻ x, f (y + x) ∂volume ∂(ν 0).join := by
          refine lintegral_lintegral_swap ?_
          have hfun : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
              f (p.2 + p.1) := hf.comp (measurable_snd.add measurable_fst)
          exact hfun.aemeasurable
    _ = ∫⁻ y, ∫⁻ x, f x ∂volume ∂(ν 0).join := by
          refine lintegral_congr fun y => ?_
          exact lintegral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) f y
    _ = ∫⁻ y, f y ∂volume := by
          rw [lintegral_const, Measure.join_apply MeasurableSet.univ, hc 0, mul_one]

/-- For a critical, shift invariant cluster kernel, the integrated loss of `T ν g` is at most the
integrated loss of `g`. -/
private lemma lintegral_oneSubExpNeg_T_le {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, ENNReal.oneSubExpNeg (T ν g x) ∂volume) ≤
      ∫⁻ x, ENNReal.oneSubExpNeg (g x) ∂volume := by
  have hmark : IsMarkovKernel ν := hν.isMarkovKernel
  have hT_eq : ∀ x, ENNReal.oneSubExpNeg (T ν g x) =
      ∫⁻ m, ENNReal.oneSubExpNeg (∫⁻ y, g y ∂m) ∂ν x :=
    fun x => oneSubExpNeg_T_eq hg x
  have hbound : ∀ x, ∫⁻ m, ENNReal.oneSubExpNeg (∫⁻ y, g y ∂m) ∂ν x ≤
      ∫⁻ y, ENNReal.oneSubExpNeg (g y) ∂(ν x).join := by
    intro x
    calc
      ∫⁻ m, ENNReal.oneSubExpNeg (∫⁻ y, g y ∂m) ∂ν x
          ≤ ∫⁻ m, ∫⁻ y, ENNReal.oneSubExpNeg (g y) ∂m ∂ν x := by
            refine lintegral_mono_ae ?_
            filter_upwards [hν.ae_isBoundedlyFinite x, hν.ae_isPointMeasure x] with m hbf hpt
            exact oneSubExpNeg_lintegral_le hg hbf hpt
      _ = ∫⁻ y, ENNReal.oneSubExpNeg (g y) ∂(ν x).join := by
            exact (Measure.lintegral_join
              (Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp hg).aemeasurable).symm
  calc
    (∫⁻ x, ENNReal.oneSubExpNeg (T ν g x) ∂volume)
        = ∫⁻ x, ∫⁻ m, ENNReal.oneSubExpNeg (∫⁻ y, g y ∂m) ∂ν x ∂volume := by
            exact lintegral_congr hT_eq
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.oneSubExpNeg (g y) ∂(ν x).join ∂volume :=
          lintegral_mono hbound
    _ = ∫⁻ y, ENNReal.oneSubExpNeg (g y) ∂volume :=
          lintegral_join_cluster_volume_eq hc hi
            (Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp hg)

/-- The Laplace functional of the Poisson law at `g` is at most its value at `T ν g`. -/
private lemma L_start_le_L_start_T {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    (c : ℝ≥0) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    laplaceFunctional (poissonStart d c) g ≤ laplaceFunctional (poissonStart d c) (T ν g) := by
  have hmark : IsMarkovKernel ν := hν.isMarkovKernel
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := (c : ℝ≥0∞) • volume
  have hvol_bf : (volume : Measure E).IsBoundedlyFinite :=
    ⟨fun _B hB => hB.measure_lt_top⟩
  have hμ : μ.IsBoundedlyFinite :=
    Kallenberg.Internal.PointProcesses.isBoundedlyFinite_smul (c : ℝ≥0∞) ENNReal.coe_ne_top hvol_bf
  have hTg : Measurable (T ν g) := measurable_T hg
  have hLg : laplaceFunctional (poissonStart d c) g =
      ENNReal.expNeg ((c : ℝ≥0∞) * ∫⁻ x, ENNReal.oneSubExpNeg (g x) ∂volume) := by
    unfold laplaceFunctional poissonStart
    rw [Kallenberg.Internal.PointProcesses.poissonKernel_integral_expNeg hμ hg]
    congr 1
    rw [lintegral_smul_measure]
    congr 1
    exact lintegral_congr fun x =>
      (Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal (g x)).symm
  have hLTg : laplaceFunctional (poissonStart d c) (T ν g) =
      ENNReal.expNeg ((c : ℝ≥0∞) * ∫⁻ x, ENNReal.oneSubExpNeg (T ν g x) ∂volume) := by
    unfold laplaceFunctional poissonStart
    rw [Kallenberg.Internal.PointProcesses.poissonKernel_integral_expNeg hμ hTg]
    congr 1
    rw [lintegral_smul_measure]
    congr 1
    exact lintegral_congr fun x =>
      (Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal (T ν g x)).symm
  have hle : (c : ℝ≥0∞) * ∫⁻ x, ENNReal.oneSubExpNeg (T ν g x) ∂volume ≤
      (c : ℝ≥0∞) * ∫⁻ x, ENNReal.oneSubExpNeg (g x) ∂volume :=
    mul_le_mul_right (lintegral_oneSubExpNeg_T_le hν hc hi hg) (c : ℝ≥0∞)
  rw [hLg, hLTg]
  exact Kallenberg.Internal.PointProcesses.expNeg_anti hle

/-- One generation of the cluster process acts on the Laplace functional by replacing the test
function `g` with `T ν g`. -/
private lemma L_bind_clusterStepKernel {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    [IsMarkovKernel ν] {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQprob : IsProbabilityMeasure Q)
    (hQpt : ∀ᵐ μ ∂Q, μ.IsPointMeasure)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    laplaceFunctional (Q.bind (clusterStepKernel ν)) g = laplaceFunctional Q (T ν g) := by
  have hKmark : IsMarkovKernel (clusterStepKernel ν) :=
    (Kallenberg.Internal.ParticleSystems.isMarkovKernel_clusterStepKernel ν).1
  have hKprob : IsProbabilityMeasure (clusterStepKernel ν ∘ₘ Q) :=
    isProbabilityMeasure_bind (Kernel.measurable (clusterStepKernel ν)).aemeasurable
      (Eventually.of_forall fun μ => hKmark.isProbabilityMeasure μ)
  have hF_int : Integrable
      (fun m : Measure (EuclideanSpace ℝ (Fin d)) =>
        ENNReal.expNeg (∫⁻ x, g x ∂m))
      (clusterStepKernel ν ∘ₘ Q) :=
    Kallenberg.Internal.LimitTheorems.Lind.integrable_expNeg_comp
      (Measure.measurable_lintegral hg)
  have hcomp : ∫ m, ENNReal.expNeg (∫⁻ x, g x ∂m) ∂(Q.bind (clusterStepKernel ν)) =
      ∫ μ, ∫ m, ENNReal.expNeg (∫⁻ x, g x ∂m) ∂(clusterStepKernel ν μ) ∂Q :=
    Kallenberg.Internal.PointProcesses.integral_comp_measure (μ := Q)
      (κ := clusterStepKernel ν) hF_int
  have hae : ∀ᵐ μ ∂Q,
      (∫ m, ENNReal.expNeg (∫⁻ x, g x ∂m) ∂(clusterStepKernel ν μ)) =
        ENNReal.expNeg (∫⁻ x, T ν g x ∂μ) := by
    filter_upwards [hQpt] with μ hμ
    simpa [T] using Kallenberg.Internal.ParticleSystems.RegroupFamilies.laplace (ν := ν) hμ hg
  calc
    laplaceFunctional (Q.bind (clusterStepKernel ν)) g
        = ∫ μ, ∫ m, ENNReal.expNeg (∫⁻ x, g x ∂m) ∂(clusterStepKernel ν μ) ∂Q := hcomp
    _ = ∫ μ, ENNReal.expNeg (∫⁻ x, T ν g x ∂μ) ∂Q := integral_congr_ae hae
    _ = laplaceFunctional Q (T ν g) := rfl

/-- The law of the Poisson process with intensity `c` times Lebesgue measure is a stationary point
law, with intensity `c`. -/
theorem isStationaryPointLaw_poissonStart {d : ℕ} (c : ℝ≥0) :
    IsStationaryPointLaw (poissonStart d c) ∧ (poissonStart d c).join (euclideanCube 1) = c := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := (c : ℝ≥0∞) • volume
  let Q : Measure (Measure E) := poissonKernel E μ
  have hvol_bf : (volume : Measure E).IsBoundedlyFinite :=
    ⟨fun _B hB => hB.measure_lt_top⟩
  have hμ : μ.IsBoundedlyFinite :=
    Kallenberg.Internal.PointProcesses.isBoundedlyFinite_smul (c : ℝ≥0∞) ENNReal.coe_ne_top hvol_bf
  have hpoissonKernel : IsPoissonKernel (poissonKernel E) :=
    (Kallenberg.isPoissonKernel_poissonKernel (S := E)).1
  have hMarkov : IsMarkovKernel (poissonKernel E) := hpoissonKernel.isMarkovKernel
  have hprob : IsProbabilityMeasure Q := hMarkov.isProbabilityMeasure μ
  have hξ : IsPoissonProcess (fun m : Measure E => m) μ Q :=
    hpoissonKernel.isPoissonProcess μ hμ
  have hpoint : IsPointProcess (fun m : Measure E => m) Q :=
    Kallenberg.isPointProcess_of_isPoissonProcess hξ
  have hstat : IsStationaryRandomMeasure (fun m : Measure E => m) Q := by
    refine ⟨hpoint.toIsRandomMeasure, ?_⟩
    intro x
    have hvol_trans : (volume : Measure E).map (· + x) = volume := by
      have h := (Kallenberg.Internal.ErgodicTheory.translate_apply_and_translate_volume x volume
        MeasurableSet.univ).2
      simpa [Measure.translate] using h
    have hμtrans : μ.map (· + x) = μ := by
      change ((c : ℝ≥0∞) • (volume : Measure E)).map (· + x) = (c : ℝ≥0∞) • volume
      rw [Measure.map_smul (c := (c : ℝ≥0∞)) (measurable_add_const x).aemeasurable,
        hvol_trans]
    have : SigmaFinite (μ.map (fun y : E => y + x)) := by
      rw [hμtrans]
      exact Measure.sigmaFinite_of_isBoundedlyFinite μ
    have hξ' : IsPoissonProcess (fun m : Measure E => m.translate x)
        (μ.map (fun y : E => y + x)) Q :=
      Kallenberg.Internal.PointProcesses.isPoissonProcess_map_of_measurable (μ := μ)
        (g := fun y : E => y + x) (measurable_add_const x) hξ
    rw [hμtrans] at hξ'
    have hξ'' : IsPoissonProcess (fun m : Measure E => m.translate x) μ Q := by
      simpa [Measure.translate] using hξ'
    exact (Kallenberg.identDistrib_of_isPoissonProcess hξ hξ'').symm
  have hIsStationary : IsStationaryPointLaw Q :=
    { isProbabilityMeasure := hprob
      isPointProcess := hpoint
      isStationaryRandomMeasure := hstat }
  have hjoin : Q.join (euclideanCube 1) = (c : ℝ≥0∞) := by
    have hbind : Q.bind (fun m : Measure E => m) = μ :=
      Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hξ
    have hjoin_bind : Q.join = Q.bind (fun m : Measure E => m) := by
      rw [Measure.join_eq_bind]
      congr 1
    calc
      Q.join (Kallenberg.euclideanCube 1)
          = (Q.bind (fun m : Measure E => m)) (Kallenberg.euclideanCube 1) := by
              rw [hjoin_bind]
      _ = μ (Kallenberg.euclideanCube 1) := by rw [hbind]
      _ = ((c : ℝ≥0∞) • volume) (Kallenberg.euclideanCube 1) := rfl
      _ = (c : ℝ≥0∞) * volume (Kallenberg.euclideanCube 1) := by
            rw [Measure.smul_apply, smul_eq_mul]
      _ = (c : ℝ≥0∞) * 1 := by rw [Kallenberg.Internal.PalmMeasures.volume_euclideanCube_one d]
      _ = (c : ℝ≥0∞) := mul_one _
  exact ⟨hIsStationary, hjoin⟩

/-- For a critical, shift invariant cluster kernel `ν`, the Laplace functional of the generations
started from the Poisson law with intensity `c` is monotone in the generation. -/
theorem laplaceFunctional_mono {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d))
    (Measure (EuclideanSpace ℝ (Fin d)))}
    (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    (c : ℝ≥0) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    Monotone fun n => laplaceFunctional (clusterLaw ν (poissonStart d c) n) g := by
  let Q : Measure (Measure (EuclideanSpace ℝ (Fin d))) := poissonStart d c
  have hmark : IsMarkovKernel ν := hν.isMarkovKernel
  have hKmark : IsMarkovKernel (clusterStepKernel ν) :=
    (Kallenberg.Internal.ParticleSystems.isMarkovKernel_clusterStepKernel ν).1
  have hQ_init : IsStationaryPointLaw Q ∧ Q.join (euclideanCube 1) = c := isStationaryPointLaw_poissonStart c
  have hQfin : Q.join (euclideanCube 1) < ∞ := by
    rw [hQ_init.2]
    exact ENNReal.coe_lt_top
  have hStationary := Kallenberg.Internal.ParticleSystems.join_clusterLaw_eq_and_isVaguelyTight
    hν hc hi hQ_init.1 hQfin
  have hQn_stat : ∀ n, IsStationaryPointLaw (clusterLaw ν Q n) :=
    fun n => (hStationary.1 n).1
  have hQn_prob : ∀ n, IsProbabilityMeasure (clusterLaw ν Q n) :=
    fun n => (hQn_stat n).isProbabilityMeasure
  have hQn_pt : ∀ n, ∀ᵐ μ ∂clusterLaw ν Q n, μ.IsPointMeasure :=
    fun n => (hQn_stat n).isPointProcess.ae_isPointMeasure
  have hQn_eq : ∀ n, clusterLaw ν Q (n + 1) =
      (clusterLaw ν Q n).bind (clusterStepKernel ν) := by
    intro n
    unfold clusterLaw
    have hpow : clusterStepKernel ν ^ (n + 1) =
        (clusterStepKernel ν) ∘ₖ (clusterStepKernel ν ^ n) := by
      rw [add_comm n 1, Kernel.pow_add, pow_one]
    have hcomp_fun : ⇑(clusterStepKernel ν ∘ₖ (clusterStepKernel ν ^ n)) =
        fun a => ((clusterStepKernel ν ^ n) a).bind (clusterStepKernel ν) := by
      funext a
      rw [Kernel.comp_apply]
    rw [hpow, hcomp_fun]
    exact (Measure.bind_bind (Kernel.measurable (clusterStepKernel ν ^ n)).aemeasurable
      (Kernel.measurable (clusterStepKernel ν)).aemeasurable).symm
  have h_ind : ∀ n, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f →
      laplaceFunctional (clusterLaw ν Q n) f ≤ laplaceFunctional (clusterLaw ν Q n) (T ν f) := by
    intro n
    induction n with
    | zero =>
        intro f hf
        have h0 : clusterLaw ν Q 0 = Q := by
          unfold clusterLaw
          rw [pow_zero]
          change Q.bind Kernel.id = Q
          exact Measure.id_comp
        rw [h0]
        exact L_start_le_L_start_T hν hc hi c hf
    | succ n ih =>
        intro f hf
        have hfT : Measurable (T ν f) := measurable_T hf
        have h1 : laplaceFunctional (clusterLaw ν Q (n + 1)) f = laplaceFunctional (clusterLaw ν Q n) (T ν f) := by
          rw [hQn_eq n]
          exact L_bind_clusterStepKernel (hQn_prob n) (hQn_pt n) hf
        have h2 : laplaceFunctional (clusterLaw ν Q (n + 1)) (T ν f) =
            laplaceFunctional (clusterLaw ν Q n) (T ν (T ν f)) := by
          rw [hQn_eq n]
          exact L_bind_clusterStepKernel (hQn_prob n) (hQn_pt n) hfT
        rw [h1, h2]
        exact ih (T ν f) hfT
  show Monotone fun n => laplaceFunctional (clusterLaw ν Q n) g
  refine monotone_nat_of_le_succ fun n => ?_
  have h1 : laplaceFunctional (clusterLaw ν Q (n + 1)) g = laplaceFunctional (clusterLaw ν Q n) (T ν g) := by
    rw [hQn_eq n]
    exact L_bind_clusterStepKernel (hQn_prob n) (hQn_pt n) hg
  rw [h1]
  exact h_ind n g hg

end Kallenberg.Internal.ParticleSystems.PoissonOrbit
