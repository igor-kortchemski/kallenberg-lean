/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.NestedCharges
import Kallenberg.Internal.PotentialTheory.FiniteLastExit
import Kallenberg.Internal.PotentialTheory.RandomEvaluation
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.WithTop

/-! # Auxiliary results: Increasing conductors and weak tests

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.GreenCapacity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The last exit time from a subset is at most the last exit time from a larger set. -/
private lemma lastExitTime_mono {E : Type*} [TopologicalSpace E] {D K L : Set E} (hKL : K ⊆ L)
    (ω : ContinuousPath E) : lastExitTime D K ω ≤ lastExitTime D L ω := by
  unfold lastExitTime
  exact sSup_le_sSup (Set.image_mono fun t ht => ⟨ht.1, hKL ht.2⟩)

/-- The last exit time from a countable union is the supremum of the last exit times from the
sets of the union. -/
private lemma lastExitTime_iUnion {E : Type*} [TopologicalSpace E] (D : Set E) (K : ℕ → Set E)
    (ω : ContinuousPath E) : lastExitTime D (⋃ n, K n) ω = ⨆ n, lastExitTime D (K n) ω := by
  refine le_antisymm ?_ ?_
  · unfold lastExitTime
    refine sSup_le ?_
    rintro x ⟨t, ⟨htζ, htK⟩, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp htK
    have hle : (t : WithTop ℝ≥0) ≤ lastExitTime D (K n) ω :=
      le_sSup ⟨t, ⟨htζ, hn⟩, rfl⟩
    exact hle.trans (le_iSup (fun m => lastExitTime D (K m) ω) n)
  · exact iSup_le fun n => lastExitTime_mono (Set.subset_iUnion K n) ω

/-- If a property holds almost surely under every measure `f a`, it holds almost surely under the
mixture `m.bind f`. -/
private lemma ae_of_forall_ae_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} {f : α → Measure β} (hf : AEMeasurable f m) {p : β → Prop}
    (hp : MeasurableSet {b | ¬ p b}) (h : ∀ a, ∀ᵐ b ∂f a, p b) :
    ∀ᵐ b ∂m.bind f, p b := by
  rw [ae_iff]
  rw [Measure.bind_apply hp hf]
  have hzero : ∀ a, f a {b | ¬ p b} = 0 := fun a => ae_iff.mp (h a)
  simp [hzero]

namespace GrowingCompact

/-- For `K ⊆ B` in the class of compact sets with regular boundary, the integral of a bounded
continuous nonnegative function with respect to the equilibrium measure of `K` equals its integral
against the law of the position at the last exit time from `K`, starting from the equilibrium
measure of `B`. -/
theorem lintegral_equilibriumMeasure_eq_lintegral_lastExitTime (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hb : B ∈ regularCompacts Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) (hs : K ⊆ B)
    (f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ≥0) :
    (∫⁻ y, (f y : ℝ≥0∞) ∂equilibriumMeasure Q D K) =
      ∫⁻ ω in {ω | 0 < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤},
        (f (ω.1 ((lastExitTime D K ω).untopD 0)) : ℝ≥0∞) ∂(equilibriumMeasure Q D B).bind Q := by
  classical
  let μB := equilibriumMeasure Q D B
  let A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | 0 < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤}
  have hEq := (equilibriumMeasure_eq_bind_hittingKernel_and_eq_bind_quittingKernel
    hQ hD hG hK hb hs).2
  have hlast : Measurable (lastExitTime D K) := RandomEvaluation.last hD hK.1.isClosed
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const hlast).inter (measurableSet_lt hlast measurable_const)
  have hev : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      ω.1 ((lastExitTime D K ω).untopD 0) := RandomEvaluation.eval hlast
  have hf_meas : Measurable fun y : EuclideanSpace ℝ (Fin d) => (f y : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  have hcomp : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      (f (ω.1 ((lastExitTime D K ω).untopD 0)) : ℝ≥0∞) := hf_meas.comp hev
  have hlin : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ y, (f y : ℝ≥0∞) ∂quittingKernel Q D K x =
        ∫⁻ ω, A.indicator (fun ω => (f (ω.1 ((lastExitTime D K ω).untopD 0)) : ℝ≥0∞)) ω ∂Q x := by
    intro x
    rw [quittingKernel, dite_eq_left hA, Kernel.map_apply _ hev, lintegral_map hf_meas hev]
    exact (lintegral_indicator hA _).symm
  calc
    ∫⁻ y, (f y : ℝ≥0∞) ∂equilibriumMeasure Q D K
        = ∫⁻ y, (f y : ℝ≥0∞) ∂(μB.bind (quittingKernel Q D K)) := by rw [hEq]
    _ = ∫⁻ x, ∫⁻ y, (f y : ℝ≥0∞) ∂quittingKernel Q D K x ∂μB := by
          rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf_meas.aemeasurable]
    _ = ∫⁻ x, ∫⁻ ω, A.indicator (fun ω =>
          (f (ω.1 ((lastExitTime D K ω).untopD 0)) : ℝ≥0∞)) ω ∂Q x ∂μB := by
          exact lintegral_congr fun x => hlin x
    _ = ∫⁻ ω, A.indicator (fun ω =>
          (f (ω.1 ((lastExitTime D K ω).untopD 0)) : ℝ≥0∞)) ω ∂(μB.bind Q) := by
          rw [Measure.lintegral_bind (Kernel.aemeasurable Q) (hcomp.indicator hA).aemeasurable]
    _ = ∫⁻ ω in A, (f (ω.1 ((lastExitTime D K ω).untopD 0)) : ℝ≥0∞) ∂(μB.bind Q) := by
          rw [lintegral_indicator hA]

end GrowingCompact

/-- [kallenberg2021], Corollary 34.16 (ii), increasing case: let `K_n` increase, with union exactly
`K = ⋃ K_n`, all in the class of the compact subsets of `D` with regular boundary. Then
`μ_{K_n}^D → μ_K^D` weakly, as finite measures on `ℝ^d`. In particular `C_{K_n}^D → C_K^D`. It would
not be enough that `K` be the closure of the union. -/
theorem tendsto_equilibriumMeasure_of_monotone (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ n, K n ∈ regularCompacts Q D) (hmono : Monotone K)
    (hlim : (⋃ n, K n) ∈ regularCompacts Q D) :
    Tendsto (β := FiniteMeasure (EuclideanSpace ℝ (Fin d))) (fun n ↦ ⟨equilibriumMeasure Q D (K n), inferInstance⟩) atTop
      (𝓝 ⟨equilibriumMeasure Q D (⋃ n, K n), inferInstance⟩) := by
  classical
  refine (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto).2 ?_
  intro f
  let Ksup : Set (EuclideanSpace ℝ (Fin d)) := ⋃ n, K n
  let μB : Measure (EuclideanSpace ℝ (Fin d)) := equilibriumMeasure Q D Ksup
  let ν : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) := μB.bind Q
  let A : Set (EuclideanSpace ℝ (Fin d)) → Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    fun S => {ω | 0 < lastExitTime D S ω ∧ lastExitTime D S ω < ⊤}
  let F : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun n ω =>
    (A (K n)).indicator (fun ω =>
      (f (ω.1 ((lastExitTime D (K n) ω).untopD 0)) : ℝ≥0∞)) ω
  let Flim : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun ω =>
    (A Ksup).indicator (fun ω =>
      (f (ω.1 ((lastExitTime D Ksup ω).untopD 0)) : ℝ≥0∞)) ω
  have hA_meas : ∀ S, S ∈ regularCompacts Q D → MeasurableSet (A S) := by
    intro S hS
    have hlast : Measurable (lastExitTime D S) := RandomEvaluation.last hD hS.1.isClosed
    exact (measurableSet_lt measurable_const hlast).inter (measurableSet_lt hlast measurable_const)
  have hf_meas : Measurable fun y : EuclideanSpace ℝ (Fin d) => (f y : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  have htest : ∀ S (hS : S ∈ regularCompacts Q D), S ⊆ Ksup →
      ∫⁻ x, (f x : ℝ≥0∞) ∂equilibriumMeasure Q D S = ∫⁻ ω, (A S).indicator
        (fun ω => (f (ω.1 ((lastExitTime D S ω).untopD 0)) : ℝ≥0∞)) ω ∂ν := by
    intro S hS hSK
    rw [GrowingCompact.lintegral_equilibriumMeasure_eq_lintegral_lastExitTime hQ hD hG hlim hS hSK f]
    rw [← lintegral_indicator (hA_meas S hS)]
  have hF_meas : ∀ n, Measurable (F n) := by
    intro n
    have hlast : Measurable (lastExitTime D (K n)) := RandomEvaluation.last hD (hK n).1.isClosed
    have hev : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
        ω.1 ((lastExitTime D (K n) ω).untopD 0) := RandomEvaluation.eval hlast
    exact (hf_meas.comp hev).indicator (hA_meas (K n) (hK n))
  have hbound : ∀ n, F n ≤ᵐ[ν] fun _ => ((nndist 0 f : ℝ≥0) : ℝ≥0∞) := by
    intro n
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases hmem : ω ∈ A (K n)
    · simp only [F, Set.indicator_of_mem hmem]
      exact ENNReal.coe_le_coe.2 (f.apply_le_nndist_zero _)
    · simp only [F, Set.indicator_of_notMem hmem]
      exact zero_le
  have hν_univ : ν Set.univ ≠ ⊤ := by
    have hQm : IsMarkovKernel Q :=
      (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
    rw [show ν = μB.bind Q from rfl, Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable Q)]
    have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin d), Q x Set.univ ∂μB =
        ∫⁻ _ : EuclideanSpace ℝ (Fin d), 1 ∂μB :=
      lintegral_congr fun x => (hQm.isProbabilityMeasure x).measure_univ
    rw [h1, lintegral_one]
    exact measure_ne_top μB Set.univ
  have h_fin : ∫⁻ _ : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      ((nndist 0 f : ℝ≥0) : ℝ≥0∞) ∂ν ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hν_univ
  have hlim_ae : ∀ᵐ ω ∂ν, Tendsto (fun n => F n ω) atTop (𝓝 (Flim ω)) := by
    have hfin_ae : ∀ᵐ ω ∂ν, lastExitTime D Ksup ω < ⊤ := by
      apply ae_of_forall_ae_bind (f := Q) (Kernel.aemeasurable Q)
      · exact (measurableSet_lt (RandomEvaluation.last hD hlim.1.isClosed) measurable_const).compl
      · intro x
        exact ae_lastExitTime_lt_top hQ hD hG hlim.1 x
    filter_upwards [hfin_ae] with ω hω
    have hγ_eq : lastExitTime D Ksup ω = ⨆ n, lastExitTime D (K n) ω :=
      lastExitTime_iUnion D K ω
    have hγ_mono : Monotone fun n => lastExitTime D (K n) ω :=
      fun m n hmn => lastExitTime_mono (hmono hmn) ω
    have hγ_le : ∀ n, lastExitTime D (K n) ω ≤ lastExitTime D Ksup ω := by
      intro n
      rw [hγ_eq]
      exact le_iSup (fun m => lastExitTime D (K m) ω) n
    by_cases h0 : 0 < lastExitTime D Ksup ω
    · have hAsup : ω ∈ A Ksup := ⟨h0, hω⟩
      have hγne : lastExitTime D Ksup ω ≠ ⊤ := ne_of_lt hω
      have hγ_tendsto : Tendsto (fun n => lastExitTime D (K n) ω) atTop
          (𝓝 (lastExitTime D Ksup ω)) := by
        rw [hγ_eq]
        exact tendsto_atTop_iSup hγ_mono
      have h_untop : Tendsto (fun n => (lastExitTime D (K n) ω).untopD 0) atTop
          (𝓝 ((lastExitTime D Ksup ω).untopD 0)) :=
        (WithTop.tendsto_untopD (0 : ℝ≥0) hγne).comp hγ_tendsto
      have hpath : Tendsto (fun n => ω.1 ((lastExitTime D (K n) ω).untopD 0)) atTop
          (𝓝 (ω.1 ((lastExitTime D Ksup ω).untopD 0))) :=
        (ω.2.tendsto _).comp h_untop
      have hf_cont : Continuous fun y : EuclideanSpace ℝ (Fin d) => (f y : ℝ≥0∞) :=
        ENNReal.continuous_coe.comp f.continuous
      have hf_tendsto : Tendsto
          (fun n => (f (ω.1 ((lastExitTime D (K n) ω).untopD 0)) : ℝ≥0∞)) atTop
          (𝓝 (f (ω.1 ((lastExitTime D Ksup ω).untopD 0)) : ℝ≥0∞)) :=
        (hf_cont.tendsto _).comp hpath
      have hev : ∀ᶠ n in atTop, ω ∈ A (K n) := by
        obtain ⟨a, ⟨t, ⟨htζ, htK⟩, rfl⟩, ha0⟩ := lt_sSup_iff.1 h0
        have ht0 : 0 < t := WithTop.coe_lt_coe.1 ha0
        obtain ⟨n0, hn0⟩ := Set.mem_iUnion.mp htK
        refine eventually_atTop.mpr ⟨n0, fun n hn => ?_⟩
        have hpos : 0 < lastExitTime D (K n) ω := by
          have hmem : (t : WithTop ℝ≥0) ∈ (fun s : ℝ≥0 => (s : WithTop ℝ≥0)) ''
              {s | (s : WithTop ℝ≥0) < domainExitTime D ω ∧ ω.1 s ∈ K n} :=
            ⟨t, ⟨htζ, hmono hn hn0⟩, rfl⟩
          exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 ht0) (le_sSup hmem)
        exact ⟨hpos, lt_of_le_of_lt (hγ_le n) hω⟩
      have hev_eq : (fun n => F n ω) =ᶠ[atTop]
          (fun n => (f (ω.1 ((lastExitTime D (K n) ω).untopD 0)) : ℝ≥0∞)) := by
        filter_upwards [hev] with n hn
        simp only [F, Set.indicator_of_mem hn]
      have hFlim : Flim ω = (f (ω.1 ((lastExitTime D Ksup ω).untopD 0)) : ℝ≥0∞) := by
        simp only [Flim, Set.indicator_of_mem hAsup]
      rw [hFlim]
      exact hf_tendsto.congr' hev_eq.symm
    · have hγ_zero : lastExitTime D Ksup ω = 0 :=
        le_antisymm (le_of_not_gt h0) zero_le
      have hFn_zero : ∀ n, F n ω = 0 := by
        intro n
        have hγn : lastExitTime D (K n) ω = 0 :=
          le_antisymm ((hγ_le n).trans (le_of_eq hγ_zero)) zero_le
        have hnmem : ω ∉ A (K n) := fun hmem => h0 (lt_of_lt_of_le hmem.1 (hγ_le n))
        simp only [F, Set.indicator_of_notMem hnmem]
      have hFlim_zero : Flim ω = 0 := by
        have hmem : ω ∉ A Ksup := fun hmem => h0 hmem.1
        simp only [Flim, Set.indicator_of_notMem hmem]
      rw [hFlim_zero]
      simp [hFn_zero]
  have hgoal : Tendsto (fun n => ∫⁻ ω, F n ω ∂ν) atTop (𝓝 (∫⁻ ω, Flim ω ∂ν)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ => ((nndist 0 f : ℝ≥0) : ℝ≥0∞))
      hF_meas hbound h_fin hlim_ae
  have hleft : ∀ n, ∫⁻ x, (f x : ℝ≥0∞) ∂equilibriumMeasure Q D (K n) = ∫⁻ ω, F n ω ∂ν :=
    fun n => htest (K n) (hK n) (Set.subset_iUnion K n)
  have hright : ∫⁻ x, (f x : ℝ≥0∞) ∂equilibriumMeasure Q D (⋃ n, K n) =
      ∫⁻ ω, Flim ω ∂ν := htest Ksup hlim (Set.Subset.refl _)
  change Tendsto (fun n => ∫⁻ x, (f x : ℝ≥0∞) ∂equilibriumMeasure Q D (K n)) atTop
    (𝓝 (∫⁻ x, (f x : ℝ≥0∞) ∂equilibriumMeasure Q D (⋃ n, K n)))
  simp_rw [hleft]
  rw [hright]
  exact hgoal

end Kallenberg.Internal.PotentialTheory
