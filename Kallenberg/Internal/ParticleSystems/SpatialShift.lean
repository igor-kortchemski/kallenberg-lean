/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.ClusterMarks
import Kallenberg.Internal.Markov.PathKernel
import Kallenberg.Internal.Markov.PathLaws
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.Internal.PalmMeasures.StationaryTranslations
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure

/-! # Auxiliary results: Equivariance including the absorbing branch

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.StationaryClusters`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

/-! ### Translations of measures -/

private lemma translate_neg_translate {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (μ.translate x).translate (-x) = μ := by
  rw [Kallenberg.Internal.ErgodicTheory.translate_translate, add_neg_cancel,
    Kallenberg.Internal.ErgodicTheory.translate_zero]

private lemma isBoundedlyFinite_of_translate {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (x : EuclideanSpace ℝ (Fin d)) (h : (μ.translate x).IsBoundedlyFinite) :
    μ.IsBoundedlyFinite := by
  rw [← translate_neg_translate x μ]
  let : (μ.translate x).IsBoundedlyFinite := h
  exact Kallenberg.Internal.ErgodicTheory.isBoundedlyFinite_translate (μ.translate x) (-x)

private lemma isPointMeasure_of_translate {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (x : EuclideanSpace ℝ (Fin d)) (h : (μ.translate x).IsPointMeasure) :
    μ.IsPointMeasure := by
  rw [← translate_neg_translate x μ]
  simpa [Measure.translate, add_comm] using
    Kallenberg.Internal.PalmMeasures.isPointMeasure_map_add_left (μ := μ.translate x) h (-x)

private lemma not_isBoundedlyFinite_and_isPointMeasure_translate {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (x : EuclideanSpace ℝ (Fin d))
    (h : ¬ (μ.IsBoundedlyFinite ∧ μ.IsPointMeasure)) :
    ¬ ((μ.translate x).IsBoundedlyFinite ∧ (μ.translate x).IsPointMeasure) := by
  rintro ⟨h1, h2⟩
  exact h ⟨isBoundedlyFinite_of_translate x h1, isPointMeasure_of_translate x h2⟩

/-! ### One step and iterates -/

/-- The one-step cluster kernel commutes with spatial translations. -/
theorem SpatialShift.step {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    [IsMarkovKernel ν] (hi : IsShiftInvariantCluster ν)
    (x : EuclideanSpace ℝ (Fin d)) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    clusterStepKernel ν (μ.translate x) =
      (clusterStepKernel ν μ).map (Measure.translate x) := by
  by_cases hμ : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure
  · obtain ⟨ι, hcount, s, hs⟩ :=
      Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hμ.1 hμ.2
    have hμ_eq : μ = Measure.sum fun i => Measure.dirac (s i) := hs.symm
    have hbf_μ : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite :=
      hμ_eq ▸ hμ.1
    have hμx_eq : μ.translate x = Measure.sum fun i => Measure.dirac (s i + x) := by
      rw [hμ_eq]
      unfold Measure.translate
      rw [Measure.map_sum (measurable_add_const x).aemeasurable]
      simp only [Measure.map_dirac]
    have hbf_μx : (Measure.sum fun i => Measure.dirac (s i + x)).IsBoundedlyFinite := by
      rw [← hμx_eq]
      let : μ.IsBoundedlyFinite := hμ.1
      exact Kallenberg.Internal.ErgodicTheory.isBoundedlyFinite_translate μ x
    have hνx : (fun i => ν (s i + x)) = fun i => (ν (s i)).map (Measure.translate x) := by
      funext i
      exact hi (s i) x
    have hpi : (Measure.infinitePi fun i => ν (s i + x)) =
        (Measure.infinitePi fun i => ν (s i)).map
          (fun χ : ι → Measure (EuclideanSpace ℝ (Fin d)) => fun i => (χ i).translate x) := by
      rw [hνx]
      exact (Measure.infinitePi_map_pi (μ := fun i => ν (s i))
        (f := fun _ => Measure.translate x) (fun _ => (Kallenberg.Internal.ErgodicTheory.measurable_translate x))).symm
    have hmeas_pi : Measurable (fun χ : ι → Measure (EuclideanSpace ℝ (Fin d)) =>
        fun i => (χ i).translate x) :=
      Measurable.of_eval fun i => (Kallenberg.Internal.ErgodicTheory.measurable_translate x).comp (measurable_pi_apply i)
    calc
      clusterStepKernel ν (μ.translate x)
          = (Measure.infinitePi fun i => ν (s i + x)).map
              (fun χ : ι → Measure (EuclideanSpace ℝ (Fin d)) => Measure.sum χ) := by
            rw [hμx_eq]
            exact clusterStepKernel_sum_dirac (ν := ν) (s := fun i => s i + x) hbf_μx
      _ = ((Measure.infinitePi fun i => ν (s i)).map
              (fun χ : ι → Measure (EuclideanSpace ℝ (Fin d)) => fun i => (χ i).translate x)).map
              (fun χ : ι → Measure (EuclideanSpace ℝ (Fin d)) => Measure.sum χ) := by
            rw [hpi]
      _ = (Measure.infinitePi fun i => ν (s i)).map
              ((fun χ : ι → Measure (EuclideanSpace ℝ (Fin d)) => Measure.sum χ) ∘
                (fun χ : ι → Measure (EuclideanSpace ℝ (Fin d)) => fun i => (χ i).translate x)) := by
            rw [Measure.map_map (Kallenberg.Internal.PointProcesses.measurable_measure_sum fun i => measurable_pi_apply i) hmeas_pi]
      _ = (Measure.infinitePi fun i => ν (s i)).map
              ((Measure.translate x) ∘
                (fun χ : ι → Measure (EuclideanSpace ℝ (Fin d)) => Measure.sum χ)) := by
            congr 1
            funext χ
            unfold Measure.translate
            exact (Measure.map_sum (measurable_add_const x).aemeasurable).symm
      _ = ((Measure.infinitePi fun i => ν (s i)).map
              (fun χ : ι → Measure (EuclideanSpace ℝ (Fin d)) => Measure.sum χ)).map
              (Measure.translate x) := by
            rw [Measure.map_map (Kallenberg.Internal.ErgodicTheory.measurable_translate x)
              (Kallenberg.Internal.PointProcesses.measurable_measure_sum fun i => measurable_pi_apply i)]
      _ = (clusterStepKernel ν μ).map (Measure.translate x) := by
            rw [hμ_eq]
            exact congrArg (fun η => η.map (Measure.translate x))
              (clusterStepKernel_sum_dirac (ν := ν) (s := s) hbf_μ).symm
  · have hμinv := not_isBoundedlyFinite_and_isPointMeasure_translate x hμ
    have hTK : IsTransformKernel ν (transformKernel ν) :=
      (Kallenberg.Internal.PointProcesses.isTransformKernel_transformKernel ν).1
    have hzero : clusterStepKernel ν μ = Measure.dirac (0 : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [clusterStepKernel, Kernel.map_apply _ Measure.measurable_join]
      rw [hTK.eq_dirac_zero μ hμ]
      rw [Measure.map_dirac' Measure.measurable_join]
      congr 1
      ext B hB
      simp
    have hzero' : clusterStepKernel ν (μ.translate x) =
        Measure.dirac (0 : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [clusterStepKernel, Kernel.map_apply _ Measure.measurable_join]
      rw [hTK.eq_dirac_zero (μ.translate x) hμinv]
      rw [Measure.map_dirac' Measure.measurable_join]
      congr 1
      ext B hB
      simp
    rw [hzero, hzero', Measure.map_dirac' (Kallenberg.Internal.ErgodicTheory.measurable_translate x),
      Measure.translate, Measure.map_zero]

private lemma pow_translate_dirac {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    [IsMarkovKernel ν] (hi : IsShiftInvariantCluster ν) (n : ℕ)
    (s x : EuclideanSpace ℝ (Fin d)) :
    (clusterStepKernel ν ^ n) (Measure.dirac (s + x)) =
      ((clusterStepKernel ν ^ n) (Measure.dirac s)).map (Measure.translate x) := by
  induction n with
  | zero =>
      rw [pow_zero]
      change Kernel.id (Measure.dirac (s + x)) =
        (Kernel.id (Measure.dirac s)).map (Measure.translate x)
      rw [Kernel.id_apply, Kernel.id_apply,
        Measure.map_dirac' (Kallenberg.Internal.ErgodicTheory.measurable_translate x), Measure.translate,
        Measure.map_dirac]
  | succ n ih =>
      have hpow : clusterStepKernel ν ^ (n + 1) =
          clusterStepKernel ν ∘ₖ (clusterStepKernel ν ^ n) := by
        rw [add_comm, Kernel.pow_add, pow_one]
      rw [hpow, Kernel.comp_apply, ih, Measure.bind_map (Kallenberg.Internal.ErgodicTheory.measurable_translate x).aemeasurable
        (Kernel.measurable (clusterStepKernel ν)).aemeasurable]
      have hbind : (fun μ : Measure (EuclideanSpace ℝ (Fin d)) =>
          clusterStepKernel ν (μ.translate x)) =
          fun μ => (clusterStepKernel ν μ).map (Measure.translate x) := by
        funext μ
        exact SpatialShift.step hi x μ
      rw [hbind]
      rw [← Measure.map_bind (Kernel.measurable (clusterStepKernel ν)).aemeasurable
        (Kallenberg.Internal.ErgodicTheory.measurable_translate x).aemeasurable]
      rfl

/-- The cluster iterates are shift invariant when the one-step kernel is. -/
theorem SpatialShift.age {d : ℕ}
    {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    [IsMarkovKernel ν] (hi : IsShiftInvariantCluster ν) (n : ℕ) :
    IsShiftInvariantCluster (clusterIterate ν n) := by
  intro s x
  simp only [clusterIterate, Kernel.comap_apply]
  exact pow_translate_dirac hi n s x

/-- [kallenberg2021], before Theorem 30.20: if the cluster kernel is shift invariant and the initial
population is stationary, the whole branching process is stationary under spatial shifts. -/
theorem identDistrib_translate_of_isClusterProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}
    [IsMarkovKernel ν] (hinv : IsShiftInvariantCluster ν)
    {ξ : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))} {𝓕 : Filtration ℕ m}
    (hξ : IsClusterProcess ν ξ 𝓕 P) (h0 : IsStationaryRandomMeasure (ξ 0) P)
    (x : EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (fun ω n ↦ (ξ n ω).translate x) (fun ω n ↦ ξ n ω) P P := by
  let Y : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)) := fun n ω ↦ (ξ n ω).translate x
  have hmarkov : IsMarkovKernel (clusterStepKernel ν) :=
    (isMarkovKernel_clusterStepKernel ν).1
  have hX := hξ.hasTransitionKernels
  have hXone : ∀ n (B : Set (Measure (EuclideanSpace ℝ (Fin d)))), MeasurableSet B →
      P[(ξ (n + 1) ⁻¹' B).indicator (fun _ => 1) | 𝓕 n] =ᵐ[P]
        fun ω ↦ (clusterStepKernel ν (ξ n ω)).real B :=
    (@Kallenberg.Internal.Markov.hasTransitionKernels_pow_iff Ω
      (Measure (EuclideanSpace ℝ (Fin d))) m P inferInstance inferInstance ξ 𝓕
      (clusterStepKernel ν) hmarkov).1 hX |>.2
  have hYtrans : HasTransitionKernels Y 𝓕
      (fun i j ↦ clusterStepKernel ν ^ (j - i)) P := by
    refine (@Kallenberg.Internal.Markov.hasTransitionKernels_pow_iff Ω
      (Measure (EuclideanSpace ℝ (Fin d))) m P inferInstance inferInstance Y 𝓕
      (clusterStepKernel ν) hmarkov).2 ⟨?_, ?_⟩
    · intro n
      exact (Kallenberg.Internal.ErgodicTheory.measurable_translate x).comp (hX.adapted n)
    · intro n B hB
      have hB' : MeasurableSet ((Measure.translate x) ⁻¹' B) := (Kallenberg.Internal.ErgodicTheory.measurable_translate x) hB
      have hpre : Y (n + 1) ⁻¹' B =
          ξ (n + 1) ⁻¹' ((Measure.translate x) ⁻¹' B) := rfl
      have hXeq := hXone n ((Measure.translate x) ⁻¹' B) hB'
      have hreal : ∀ ω, (clusterStepKernel ν (ξ n ω)).real ((Measure.translate x) ⁻¹' B) =
          (clusterStepKernel ν (Y n ω)).real B := by
        intro ω
        have hstep := SpatialShift.step hinv x (ξ n ω)
        have hmap : (clusterStepKernel ν (ξ n ω)).map (Measure.translate x) B =
            (clusterStepKernel ν (ξ n ω)) ((Measure.translate x) ⁻¹' B) :=
          Measure.map_apply (Kallenberg.Internal.ErgodicTheory.measurable_translate x) hB
        rw [Measure.real_def, Measure.real_def, ← hmap, ← hstep]
      rw [hpre]
      filter_upwards [hXeq] with ω hω
      exact hω.trans (hreal ω)
  have hpath := Kallenberg.Internal.Markov.map_path_eq_of_hasTransitionKernels hYtrans hX
    (h0.identDistrib_translate x).map_eq
  refine ⟨?_, ?_, hpath⟩
  · exact (Measurable.of_eval fun n => hYtrans.adapted.measurable (i := n)).aemeasurable
  · exact (Measurable.of_eval fun n => hX.adapted.measurable (i := n)).aemeasurable

end Kallenberg.Internal.ParticleSystems
