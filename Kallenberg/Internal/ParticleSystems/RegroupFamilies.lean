/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.FamilyMoments
import Kallenberg.Measure.Localized
import Kallenberg.Internal.LimitTheorems.LindebergFeller
import Kallenberg.Internal.Markov.PathKernel
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.LaplaceTransforms
import Kallenberg.Internal.PointProcesses.ExpNeg
import Kallenberg.Internal.PointProcesses.ExtendedPoissonDirac
import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms
import Kallenberg.Internal.PointProcesses.PointMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Auxiliary results: Laplace factorization and regrouping by ancestor

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterProcesses`: the
Laplace transform of one generation, and the regrouping of a later generation by the ancestors. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  {ν : Kernel S (Measure S)}

/-! ### The Laplace transform of one generation -/

/-- The Laplace transform of one generation started from a point measure: the clusters of the
points are independent, so that the transform factorizes. -/
theorem RegroupFamilies.laplace [IsMarkovKernel ν] {μ : Measure S} (hp : μ.IsPointMeasure)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫ m, ENNReal.expNeg (∫⁻ y, f y ∂m) ∂clusterStepKernel ν μ) =
      ENNReal.expNeg (∫⁻ x, ENNReal.negLog (∫ m, ENNReal.expNeg (∫⁻ y, f y ∂m) ∂ν x) ∂μ) := by
  have hF : Measurable fun m : Measure S ↦ ∫⁻ y, f y ∂m := Measure.measurable_lintegral hf
  have hE : Measurable fun m : Measure S ↦ ENNReal.expNeg (∫⁻ y, f y ∂m) :=
    Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hF
  rw [clusterStepKernel, Kernel.map_apply _ Measure.measurable_join,
    integral_map Measure.measurable_join.aemeasurable hE.aestronglyMeasurable]
  simp_rw [Measure.lintegral_join hf.aemeasurable]
  exact Kallenberg.Internal.PointProcesses.integral_expNeg_transformKernel hF
    (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hp) hp

/-! ### One generation from a random population -/

/-- The iterates are probability kernels. -/
private lemma isMarkovKernel_iterate (ν : Kernel S (Measure S)) [IsMarkovKernel ν] (n : ℕ) :
    IsMarkovKernel (clusterIterate ν n) := by
  have : IsMarkovKernel (clusterStepKernel ν) := (isMarkovKernel_clusterStepKernel ν).1
  have := (Kallenberg.Internal.Markov.isTransitionSemigroup_pow (clusterStepKernel ν)).isMarkovKernel n
  exact Kernel.IsMarkovKernel.comap _ Measure.measurable_dirac

omit [StandardBorelSpace S] [LocalizedSpace S] in
/-- The next generation, from any population. -/
private lemma pow_succ_apply (ν : Kernel S (Measure S)) (n : ℕ) (μ : Measure S) :
    (clusterStepKernel ν ^ (n + 1)) μ = ((clusterStepKernel ν ^ n) μ).bind (clusterStepKernel ν) := by
  rw [add_comm, Kernel.pow_add, pow_one, Kernel.comp_apply]

omit [StandardBorelSpace S] [LocalizedSpace S] in
/-- The next iterate. -/
private lemma iterate_succ_apply (ν : Kernel S (Measure S)) (n : ℕ) (s : S) :
    clusterIterate ν (n + 1) s = (clusterIterate ν n s).bind (clusterStepKernel ν) := by
  simp only [clusterIterate, Kernel.comap_apply]
  exact pow_succ_apply ν n _

omit [StandardBorelSpace S] in
/-- A random measure whose mean measure is finite on bounded sets is almost surely finite on
bounded sets. -/
private lemma ae_isBoundedlyFinite_of_join {Q : Measure (Measure S)}
    (h : Q.join.IsBoundedlyFinite) : ∀ᵐ m ∂Q, m.IsBoundedlyFinite := by
  have h' : ∀ n, ∀ᵐ m ∂Q, m (LocalizedSpace.seq S n) < ∞ := fun n ↦ by
    refine ae_lt_top (Measure.measurable_coe (LocalizedSpace.measurableSet_seq n)) ?_
    rw [← Measure.join_apply (LocalizedSpace.measurableSet_seq n)]
    exact (h.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq n)).ne
  filter_upwards [ae_all_iff.2 h'] with m hm
  exact Measure.isBoundedlyFinite_iff_seq.2 hm

omit [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] in
/-- The mean measure of a cluster depends measurably on the root. -/
private lemma measurable_join_apply {B : Set S} (hB : MeasurableSet B) :
    Measurable fun x ↦ (ν x).join B :=
  (Measure.measurable_coe hB).comp (Measure.measurable_join.comp ν.measurable)

/-- The mean measure of one generation from a random point measure. -/
private lemma join_bind_step [IsMarkovKernel ν] {Q : Measure (Measure S)}
    (hQ : ∀ᵐ m ∂Q, m.IsPointMeasure) {B : Set S} (hB : MeasurableSet B) :
    (Q.bind (clusterStepKernel ν)).join B = ∫⁻ x, (ν x).join B ∂Q.join := by
  rw [Measure.join_apply hB, Measure.lintegral_bind (Kernel.aemeasurable _)
    (Measure.measurable_coe hB).aemeasurable,
    Measure.lintegral_join (measurable_join_apply hB).aemeasurable]
  refine lintegral_congr_ae (hQ.mono fun m hm ↦ ?_)
  have h := FamilyMoments.mean (ν := ν) hm hB
  rwa [Measure.join_apply hB] at h

/-- The Laplace transform of one generation from a random point measure. -/
private lemma integral_expNeg_bind_step [IsMarkovKernel ν] {Q : Measure (Measure S)}
    [IsProbabilityMeasure Q] (hQ : ∀ᵐ m ∂Q, m.IsPointMeasure) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫ m, ENNReal.expNeg (∫⁻ y, f y ∂m) ∂(Q.bind (clusterStepKernel ν)) =
      ∫ m, ENNReal.expNeg
        (∫⁻ x, ENNReal.negLog (∫ m', ENNReal.expNeg (∫⁻ y, f y ∂m') ∂ν x) ∂m) ∂Q := by
  have : IsMarkovKernel (clusterStepKernel ν) := (isMarkovKernel_clusterStepKernel ν).1
  have hcomp : (clusterStepKernel ν ∘ₖ Kernel.const Unit Q) () = Q.bind (clusterStepKernel ν) := by
    rw [Kernel.comp_apply, Kernel.const_apply]
  have hint : Integrable (fun m : Measure S ↦ ENNReal.expNeg (∫⁻ y, f y ∂m))
      ((clusterStepKernel ν ∘ₖ Kernel.const Unit Q) ()) :=
    Kallenberg.Internal.LimitTheorems.Lind.integrable_expNeg_comp (Measure.measurable_lintegral hf)
  rw [← hcomp, Kernel.integral_comp hint, Kernel.const_apply]
  exact integral_congr_ae (hQ.mono fun m hm ↦ RegroupFamilies.laplace hm hf)

/-! ### Clusters of a given age -/

/-- The iterates of a critical cluster kernel: the clusters are almost surely finite point
measures, with one point in the mean. -/
private lemma iterate_spec (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (n : ℕ) (s : S) :
    (clusterIterate ν n s).join Set.univ = 1 ∧
      ∀ᵐ m ∂clusterIterate ν n s, IsFiniteMeasure m ∧ m.IsPointMeasure := by
  have := hν.isMarkovKernel
  have hfin {Q : Measure (Measure S)} (h : Q.join Set.univ = 1) : ∀ᵐ m ∂Q, IsFiniteMeasure m := by
    rw [Measure.join_apply MeasurableSet.univ] at h
    filter_upwards [ae_lt_top (Measure.measurable_coe MeasurableSet.univ)
      (h.trans_ne ENNReal.one_ne_top)] with m hm
    exact ⟨hm⟩
  induction n with
  | zero =>
    have hset : MeasurableSet {m : Measure S | IsFiniteMeasure m ∧ m.IsPointMeasure} :=
      FiniteMeasure.measurableSet_isFiniteMeasure.inter
        Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure
    rw [(clusterIterate_zero_and_one ν).1 s]
    refine ⟨by simp [Measure.join_dirac], ?_⟩
    rw [ae_dirac_iff hset]
    exact ⟨inferInstance, Kallenberg.Internal.PointProcesses.dirac_isPointMeasure s⟩
  | succ n ih =>
    have hpt : ∀ᵐ m ∂clusterIterate ν n s, m.IsPointMeasure := ih.2.mono fun _ h ↦ h.2
    have hmean : (clusterIterate ν (n + 1) s).join Set.univ = 1 := by
      rw [iterate_succ_apply, join_bind_step hpt MeasurableSet.univ]
      have h1 : ∀ x, (ν x).join Set.univ = 1 := fun x ↦ by
        rw [Measure.join_apply MeasurableSet.univ]
        exact hc x
      simp only [h1, lintegral_one]
      exact ih.1
    refine ⟨hmean, ?_⟩
    have himp : ∀ᵐ m ∂clusterIterate ν (n + 1) s, m.IsBoundedlyFinite → m.IsPointMeasure := by
      have hset : MeasurableSet {m : Measure S | m.IsBoundedlyFinite → m.IsPointMeasure} := by
        simp only [imp_iff_not_or]
        exact BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.compl.union
          Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure
      rw [iterate_succ_apply]
      exact Measure.ae_comp_of_ae_ae hset (hpt.mono fun m hm ↦ FamilyMoments.points hν hm)
    filter_upwards [hfin hmean, himp] with m hm hmp
    exact ⟨hm, hmp inferInstance⟩

/-- The iterates of a critical cluster kernel are cluster kernels. -/
private lemma isClusterKernel_iterate (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (n : ℕ) :
    IsClusterKernel (clusterIterate ν n) := by
  have := hν.isMarkovKernel
  refine ⟨isMarkovKernel_iterate ν n, fun s ↦ ?_, fun s ↦ (iterate_spec hν hc n s).2.mono fun _ h ↦ h.2⟩
  exact (iterate_spec hν hc n s).2.mono fun _ h ↦
    Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure h.2

/-! ### Regrouping by the ancestors -/

/-- Regrouping by the ancestors: the generation `n` started from a point measure `μ` is the sum of
independent clusters of age `n` rooted at the points of `μ`, when the mean measures of these sums
are finite on bounded sets. -/
theorem RegroupFamilies.regroup (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) {μ : Measure S}
    (hp : μ.IsPointMeasure)
    (hb : ∀ j, ((clusterStepKernel (clusterIterate ν j) μ).join).IsBoundedlyFinite) (n : ℕ) :
    (clusterStepKernel ν ^ n) μ = clusterStepKernel (clusterIterate ν n) μ := by
  have := hν.isMarkovKernel
  have hI := isMarkovKernel_iterate ν
  have hstep : IsMarkovKernel (clusterStepKernel ν) := (isMarkovKernel_clusterStepKernel ν).1
  have hG := fun j ↦ (isMarkovKernel_clusterStepKernel (clusterIterate ν j)).1
  -- two laws with mean measures finite on bounded sets and equal Laplace transforms agree
  have key {Q Q' : Measure (Measure S)} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
      (hQ : Q.join.IsBoundedlyFinite) (hQ' : Q'.join.IsBoundedlyFinite)
      (h : ∀ f : S → ℝ≥0∞, Measurable f → ∫ m, ENNReal.expNeg (∫⁻ y, f y ∂m) ∂Q =
        ∫ m, ENNReal.expNeg (∫⁻ y, f y ∂m) ∂Q') : Q = Q' := by
    have hid := (Kallenberg.identDistrib_of_integral_expNeg_eq (ξ := fun m : Measure S ↦ m)
      (η := fun m : Measure S ↦ m) (P := Q) (P' := Q')
      ⟨measurable_id, ae_isBoundedlyFinite_of_join hQ⟩
      ⟨measurable_id, ae_isBoundedlyFinite_of_join hQ'⟩
      fun f hf _ ↦ h _ hf.coe_nnreal_ennreal).map_eq
    simpa using hid
  induction n with
  | zero =>
    have h0 : (clusterStepKernel ν ^ 0) μ = Measure.dirac μ := by
      rw [pow_zero]
      exact Kernel.id_apply μ
    rw [h0]
    refine key ?_ (hb 0) fun f hf ↦ ?_
    · rw [Measure.join_dirac]
      exact Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hp
    · have hF : Measurable fun m : Measure S ↦ ENNReal.expNeg (∫⁻ y, f y ∂m) :=
        Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hf)
      rw [RegroupFamilies.laplace hp hf, integral_dirac' _ _ hF.stronglyMeasurable]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      rw [(clusterIterate_zero_and_one ν).1 x, integral_dirac' _ _ hF.stronglyMeasurable,
        lintegral_dirac' x hf, (Kallenberg.negLog_expNeg_and_expNeg_negLog).1]
  | succ n ih =>
    have hpt : ∀ᵐ m ∂clusterStepKernel (clusterIterate ν n) μ, m.IsPointMeasure := by
      filter_upwards [ae_isBoundedlyFinite_of_join (hb n),
        FamilyMoments.points (isClusterKernel_iterate hν hc n) hp] with m h1 h2 using h2 h1
    have hptI : ∀ s, ∀ᵐ m ∂clusterIterate ν n s, m.IsPointMeasure := fun s ↦
      (iterate_spec hν hc n s).2.mono fun _ h ↦ h.2
    rw [pow_succ_apply, ih]
    -- the two mean measures agree
    have hjoin : ((clusterStepKernel (clusterIterate ν n) μ).bind (clusterStepKernel ν)).join =
        (clusterStepKernel (clusterIterate ν (n + 1)) μ).join := by
      have hmeas : Measurable fun s ↦ (clusterIterate ν n s).join :=
        Measure.measurable_join.comp (clusterIterate ν n).measurable
      have hbind : (clusterStepKernel (clusterIterate ν n) μ).join =
          μ.bind fun s ↦ (clusterIterate ν n s).join := by
        ext B hB
        rw [FamilyMoments.mean hp hB, Measure.bind_apply hB hmeas.aemeasurable]
      ext B hB
      rw [join_bind_step hpt hB, FamilyMoments.mean hp hB, hbind,
        Measure.lintegral_bind hmeas.aemeasurable (measurable_join_apply hB).aemeasurable]
      refine lintegral_congr fun s ↦ ?_
      rw [iterate_succ_apply, join_bind_step (hptI s) hB]
    have hprob : IsProbabilityMeasure
        ((clusterStepKernel (clusterIterate ν n) μ).bind (clusterStepKernel ν)) := by
      rw [← Kernel.comp_apply]
      infer_instance
    refine key (hjoin ▸ hb (n + 1)) (hb (n + 1)) fun f hf ↦ ?_
    have hg : Measurable fun x ↦
        ENNReal.negLog (∫ m, ENNReal.expNeg (∫⁻ y, f y ∂m) ∂ν x) :=
      Kallenberg.Internal.PointProcesses.measurable_negLog.comp
        (Kallenberg.Internal.PointProcesses.measurable_integral_expNeg_kernel (ν := ν)
          (f := fun m : Measure S ↦ ∫⁻ y, f y ∂m) (Measure.measurable_lintegral hf))
    rw [integral_expNeg_bind_step hpt hf, RegroupFamilies.laplace hp hg,
      RegroupFamilies.laplace hp hf]
    congr 1
    refine lintegral_congr fun s ↦ ?_
    rw [iterate_succ_apply, integral_expNeg_bind_step (hptI s) hf]

/-- In the setting before Lemma 30.24 of [kallenberg2021], every iterate `ν_n` of a critical cluster
kernel `ν` is a critical cluster kernel with almost surely finite clusters from each starting point.
The kernel `ν_{m + n}` is obtained by first sampling a cluster of age `m` and then replacing its
points by independent clusters of age `n`. It is not needed that the kernel be shift invariant or
that the state space be `ℝ^d`. From a finite initial population, every finite generation is almost
surely finite. -/
theorem clusterIterate_add {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ν : Kernel S (Measure S)}
    (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) :
    (∀ n, IsClusterKernel (clusterIterate ν n) ∧ IsCriticalCluster (clusterIterate ν n) ∧ ∀ s, ∀ᵐ μ ∂clusterIterate ν n s, IsFiniteMeasure μ) ∧
      ∀ m n, clusterIterate ν (m + n) = clusterStepKernel (clusterIterate ν n) ∘ₖ clusterIterate ν m := by
  have := hν.isMarkovKernel
  have hI := isMarkovKernel_iterate ν
  refine ⟨fun n ↦ ⟨isClusterKernel_iterate hν hcrit n, fun s ↦ ?_, fun s ↦
    (iterate_spec hν hcrit n s).2.mono fun _ h ↦ h.1⟩, fun m n ↦ Kernel.ext fun s ↦ ?_⟩
  · rw [← Measure.join_apply MeasurableSet.univ]
    exact (iterate_spec hν hcrit n s).1
  · rw [Kernel.comp_apply, clusterIterate, Kernel.comap_apply, add_comm m n, Kernel.pow_add,
      Kernel.comp_apply]
    refine Measure.bind_congr_right ?_
    filter_upwards [(iterate_spec hν hcrit m s).2] with μ hμ
    have := hμ.1
    refine RegroupFamilies.regroup hν hcrit hμ.2 (fun j ↦ ?_) n
    have hfin : IsFiniteMeasure (clusterStepKernel (clusterIterate ν j) μ).join := by
      refine ⟨?_⟩
      rw [FamilyMoments.mean hμ.2 MeasurableSet.univ]
      simp only [(iterate_spec hν hcrit j _).1, lintegral_one]
      exact measure_lt_top μ Set.univ
    infer_instance

end Kallenberg.Internal.ParticleSystems
