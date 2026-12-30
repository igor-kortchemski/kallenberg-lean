/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
import Kallenberg.Internal.ParticleSystems.ChainLaws
import Kallenberg.Internal.ParticleSystems.FamilyMoments
import Kallenberg.Internal.ParticleSystems.OffspringCount
import Kallenberg.Internal.Markov.PathKernel
import Kallenberg.Internal.Markov.Recursion
import Kallenberg.JumpProcess.BienaymeDefinitions
import Kallenberg.Internal.PointProcesses.PointMeasure
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! # Auxiliary results: Changing the filtration for sizes

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

/-- From a point measure of mass `k`, the floor of the real mass of the next generation has law
`bienaymeKernel β k`. -/
private lemma map_clusterStepKernel_floor {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ν : Kernel S (Measure S)} [IsMarkovKernel ν] {β : Measure ℕ}
    (hβ : ∀ s, (ν s).map (fun μ ↦ μ Set.univ) = β.map fun k : ℕ ↦ (k : ℝ≥0∞))
    {μ : Measure S} (hμ : μ.IsPointMeasure) {k : ℕ} (hk : μ Set.univ = k) :
    (clusterStepKernel ν μ).map (fun μ' ↦ ⌊(μ' Set.univ).toReal⌋₊) = bienaymeKernel β k := by
  let e : Measure S → ℝ≥0∞ := fun μ' ↦ μ' Set.univ
  let c : ℕ → ℝ≥0∞ := fun j ↦ (j : ℝ≥0∞)
  let g : ℝ≥0∞ → ℕ := fun x ↦ ⌊x.toReal⌋₊
  have he_meas : Measurable e := Measure.measurable_coe MeasurableSet.univ
  have hc_meas : Measurable c := measurable_of_countable c
  have hg_meas : Measurable g := Nat.measurable_floor.comp ENNReal.measurable_toReal
  have hstep := map_clusterStepKernel_eq_bienaymeKernel (ν := ν) hβ hμ hk
  have hmap := congrArg (fun m : Measure ℝ≥0∞ ↦ m.map g) hstep
  change ((clusterStepKernel ν μ).map e).map g = ((bienaymeKernel β k).map c).map g at hmap
  rw [Measure.map_map hg_meas he_meas, Measure.map_map hg_meas hc_meas] at hmap
  have hgc : g ∘ c = id := funext fun j ↦ by
    simp [g, c, ENNReal.toReal_natCast, Nat.floor_natCast]
  rw [hgc, Measure.map_id] at hmap
  simpa [e, g, Function.comp_def] using hmap

/-- [kallenberg2021], before Theorem 30.20: if the law `β` of the size of the clusters does not
depend on the position of the parent, for instance if `ν` is shift invariant, and if the clusters
are almost surely finite, then the sizes `X_n = ‖ξ_n‖` of the generations started from one particle
form a Bienaymé process with offspring law `β`. -/
theorem isBienaymeProcess_of_isClusterProcess {S Ω : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Kernel S (Measure S)} (hν : IsClusterKernel ν) {β : Measure ℕ}
    (hβ : ∀ s, (ν s).map (fun μ ↦ μ Set.univ) = β.map fun k : ℕ ↦ (k : ℝ≥0∞)) {ξ : ℕ → Ω → Measure S} {𝓕 : Filtration ℕ m} (hξ : IsClusterProcess ν ξ 𝓕 P)
    (h0 : ∀ᵐ ω ∂P, ξ 0 ω Set.univ = 1) {X : ℕ → Ω → ℕ} (hX : ∀ n, Measurable (X n)) (hξX : ∀ n, ∀ᵐ ω ∂P, ξ n ω Set.univ = X n ω) :
    IsBienaymeProcess X β (Filtration.induced X hX) P := by
  have _ : IsMarkovKernel ν := hν.isMarkovKernel
  -- The space `S` is nonempty, because the initial population has mass one.
  have hnonempty : Nonempty S := by
    obtain ⟨ω, hω⟩ := h0.exists
    by_contra h
    have huniv : (Set.univ : Set S) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x _
      exact h ⟨x⟩
    rw [huniv] at hω
    simp at hω
  -- The offspring law `β` is a probability measure.
  have hβprob : IsProbabilityMeasure β := by
    obtain ⟨s⟩ := hnonempty
    have : IsProbabilityMeasure (ν s) := hν.isMarkovKernel.isProbabilityMeasure s
    refine ⟨?_⟩
    have h := congrArg (fun μ : Measure ℝ≥0∞ ↦ μ Set.univ) (hβ s)
    rw [Measure.map_apply (Measure.measurable_coe MeasurableSet.univ) MeasurableSet.univ,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.univ] at h
    simp only [Set.preimage_univ, measure_univ] at h
    exact h.symm
  -- The clusters are almost surely finite.
  have hf : ∀ s, ∀ᵐ m ∂ν s, IsFiniteMeasure m := by
    intro s
    let e : Measure S → ℝ≥0∞ := fun μ ↦ μ Set.univ
    let c : ℕ → ℝ≥0∞ := fun k ↦ (k : ℝ≥0∞)
    have he_meas : Measurable e := Measure.measurable_coe MeasurableSet.univ
    have hc_meas : Measurable c := measurable_of_countable c
    have hrange : MeasurableSet (Set.range c) := (Set.countable_range c).measurableSet
    have hpre : c ⁻¹' (Set.range c)ᶜ = ∅ := by
      ext k
      simp
    have hae_range : ∀ᵐ y ∂(ν s).map e, y ∈ Set.range c := by
      rw [ae_iff]
      change (Measure.map (fun μ : Measure S ↦ μ Set.univ) (ν s)) (Set.range c)ᶜ = 0
      rw [hβ s, Measure.map_apply hc_meas hrange.compl, hpre, measure_empty]
    have hae : ∀ᵐ m ∂ν s, e m ∈ Set.range c :=
      (ae_map_iff he_meas.aemeasurable hrange).1 hae_range
    filter_upwards [hae] with m hm
    obtain ⟨k, hk⟩ := hm
    have hmk : m Set.univ = (k : ℝ≥0∞) := hk.symm
    exact ⟨by rw [hmk]; exact ENNReal.coe_lt_top⟩
  have hξ_meas (n : ℕ) : Measurable (ξ n) :=
    (hξ.hasTransitionKernels.adapted n).mono (𝓕.le n) le_rfl
  have hmeas_set : MeasurableSet {μ : Measure S | μ.IsPointMeasure ∧ IsFiniteMeasure μ} :=
    Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure.inter
      FiniteMeasure.measurableSet_isFiniteMeasure
  -- At each generation the population is a finite point measure almost surely.
  have hpt : ∀ n, ∀ᵐ ω ∂P, (ξ n ω).IsPointMeasure ∧ IsFiniteMeasure (ξ n ω) := by
    intro n
    induction n with
    | zero =>
      filter_upwards [hξ.isPointProcess_zero.ae_isPointMeasure, h0] with ω hpt0 h0ω
      exact ⟨hpt0, ⟨by rw [h0ω]; exact ENNReal.one_lt_top⟩⟩
    | succ n ih =>
      have hmap_succ : P.map (ξ (n + 1)) = (P.map (ξ n)).bind (clusterStepKernel ν) := by
        calc P.map (ξ (n + 1))
            = (P.map (ξ 0)).bind (clusterStepKernel ν ^ (n + 1)) :=
                map_eq_clusterLaw_of_isClusterProcess hξ (n + 1)
          _ = (P.map (ξ 0)).bind ((clusterStepKernel ν) ∘ₖ (clusterStepKernel ν ^ n)) := by
                rw [show n + 1 = 1 + n from add_comm n 1, Kernel.pow_add, pow_one]
          _ = (P.map (ξ 0)).bind
                (fun a ↦ ((clusterStepKernel ν ^ n) a).bind (clusterStepKernel ν)) := by
                rfl
          _ = ((P.map (ξ 0)).bind (clusterStepKernel ν ^ n)).bind (clusterStepKernel ν) := by
                exact (Measure.bind_bind (m := P.map (ξ 0))
                  (f := ⇑(clusterStepKernel ν ^ n)) (g := ⇑(clusterStepKernel ν))
                  (clusterStepKernel ν ^ n).measurable.aemeasurable
                  (clusterStepKernel ν).measurable.aemeasurable).symm
          _ = (P.map (ξ n)).bind (clusterStepKernel ν) := by
                rw [map_eq_clusterLaw_of_isClusterProcess hξ n]
                simp only [clusterLaw]
      have hae_Q : ∀ᵐ μ ∂(P.map (ξ n)), μ.IsPointMeasure ∧ IsFiniteMeasure μ :=
        (ae_map_iff (hξ_meas n).aemeasurable hmeas_set).2 ih
      have hstep : ∀ᵐ μ ∂(P.map (ξ n)),
          ∀ᵐ m ∂clusterStepKernel ν μ, m.IsPointMeasure ∧ IsFiniteMeasure m := by
        filter_upwards [hae_Q] with μ hμ
        have : IsFiniteMeasure μ := hμ.2
        exact (Kallenberg.Internal.ParticleSystems.FamilyMoments.finiteStep hν hf hμ.1).mono
          fun m hm ↦ ⟨hm.2, hm.1⟩
      have hnext_bind : ∀ᵐ m ∂((P.map (ξ n)).bind (clusterStepKernel ν)),
          m.IsPointMeasure ∧ IsFiniteMeasure m :=
        Measure.ae_comp_of_ae_ae hmeas_set hstep
      rw [← hmap_succ] at hnext_bind
      exact (ae_map_iff (hξ_meas (n + 1)).aemeasurable hmeas_set).1 hnext_bind
  -- The decoded populations `Y n = g ∘ ξ n` are adapted to `𝓕`.
  let gS : Measure S → ℕ := fun μ ↦ ⌊(μ Set.univ).toReal⌋₊
  let Y : ℕ → Ω → ℕ := fun n ω ↦ gS (ξ n ω)
  have hgS_meas : Measurable gS :=
    Nat.measurable_floor.comp
      (ENNReal.measurable_toReal.comp (Measure.measurable_coe MeasurableSet.univ))
  have hY_adapted : Adapted 𝓕 Y := fun n ↦
    hgS_meas.comp (hξ.hasTransitionKernels.adapted n)
  -- The decoded populations have the transition kernels of the Bienaymé process.
  have hY_trans : HasTransitionKernels Y 𝓕 (fun s t ↦ bienaymeKernel β ^ (t - s)) P := by
    refine (Kallenberg.Internal.Markov.hasTransitionKernels_pow_iff (bienaymeKernel β)).2
      ⟨hY_adapted, ?_⟩
    intro n B hB
    have hcond := hξ.hasTransitionKernels.condProb (Nat.le_succ n) (hgS_meas hB)
    have hcond' : P⟦Y (n + 1) ⁻¹' B | 𝓕 n⟧ =ᵐ[P]
        fun ω ↦ (clusterStepKernel ν (ξ n ω)).real (gS ⁻¹' B) := by
      have hpre : Y (n + 1) ⁻¹' B = ξ (n + 1) ⁻¹' (gS ⁻¹' B) := rfl
      rw [hpre]
      simpa [Nat.add_sub_cancel_left, pow_one] using hcond
    have hval_ae : ∀ᵐ ω ∂P, (clusterStepKernel ν (ξ n ω)).real (gS ⁻¹' B) =
        (bienaymeKernel β (Y n ω)).real B := by
      filter_upwards [hpt n, hξX n] with ω hptn hξXn
      have hY : Y n ω = X n ω := by
        simp [Y, gS, hξXn, ENNReal.toReal_natCast]
      have hk : ξ n ω Set.univ = (Y n ω : ℝ≥0∞) := by
        rw [hξXn, hY]
      have hmap := map_clusterStepKernel_floor (ν := ν) hβ hptn.1 hk
      have hmeas : (clusterStepKernel ν (ξ n ω)) (gS ⁻¹' B) =
          (bienaymeKernel β (Y n ω)) B := by
        rw [← Measure.map_apply hgS_meas hB, hmap]
      simp only [Measure.real, hmeas]
    exact hcond'.trans hval_ae
  have hzeroX : ∀ᵐ ω ∂P, X 0 ω = 1 := by
    filter_upwards [h0, hξX 0] with ω h0ω hX0ω
    have h : (X 0 ω : ℝ≥0∞) = 1 := by
      rw [← hX0ω, h0ω]
    exact_mod_cast h
  have hjoint : P.map (fun ω n ↦ Y n ω) = P.map (fun ω n ↦ X n ω) := by
    refine Measure.map_congr ?_
    have hYX : ∀ᵐ ω ∂P, ∀ n, Y n ω = X n ω := by
      rw [ae_all_iff]
      intro n
      filter_upwards [hξX n] with ω hω
      simp [Y, gS, hω, ENNReal.toReal_natCast]
    filter_upwards [hYX] with ω hω
    funext n
    exact hω n
  refine ⟨?_, hzeroX⟩
  exact Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map_eq hY_trans hX hjoint

end Kallenberg.Internal.ParticleSystems
