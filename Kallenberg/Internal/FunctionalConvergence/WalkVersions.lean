/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness
import Kallenberg.Internal.FunctionalConvergence.ChainModels
import Kallenberg.Internal.RandomWalk.Returns
import Kallenberg.Internal.RandomWalk.Walks
import Kallenberg.Feller.Characteristics
import Kallenberg.Internal.FunctionalConvergence.PathVersions
import Kallenberg.FunctionalConvergence.PathSpaceChecks
import Kallenberg.Internal.LevyProcesses.CadlagPaths

/-! # Auxiliary results: Measurable walks and fixed times of Lévy paths

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.WalkVersions

/-- For a random walk `Y` on `ℝᵈ` and a rate `r ≥ 0`, there is a random walk `W` whose
variables are measurable, equal to `Y` almost surely at all times together, and such that
`t ↦ W ⌊r * t⌋` is a measurable map into the space of càdlàg paths. -/
theorem exists_measurable_version {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hy : IsRandomWalk Y P) (r : ℝ≥0) :
    ∃ (W : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (V : Ω → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))),
      IsRandomWalk W P ∧ (∀ k, Measurable (W k)) ∧ (∀ᵐ ω ∂P, ∀ k, W k ω = Y k ω) ∧
        Measurable V ∧ ∀ ω t, V ω t = W ⌊r * t⌋₊ ω := by
  have hYmeas : ∀ k, AEMeasurable (Y k) P := fun k =>
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hy k
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k => (hYmeas k).mk (Y k)
  have hWmeas : ∀ k, Measurable (W k) := fun k => (hYmeas k).measurable_mk
  have hW_ae : ∀ᵐ ω ∂P, ∀ k, W k ω = Y k ω := by
    rw [ae_all_iff]
    intro k
    filter_upwards [(hYmeas k).ae_eq_mk] with ω hω
    exact hω.symm
  have hWwalk : IsRandomWalk W P := by
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hy.zero_ae, hW_ae] with ω h0 hW
      rw [hW 0, h0]
    · refine hy.iIndepFun_step.congr ?_
      intro n
      filter_upwards [hW_ae] with ω hW
      simp only [hW (n + 1), hW n]
    · intro n
      exact Kallenberg.Internal.RandomWalk.identDistrib_congr_ae (hy.identDistrib_step n)
        (by
          filter_upwards [hW_ae] with ω hW
          simp only [hW (n + 1), hW n])
        (by
          filter_upwards [hW_ae] with ω hW
          simp only [hW 1, hW 0])
  let V : Ω → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d)) :=
    fun ω => ⟨fun t : ℝ≥0 => W ⌊r * t⌋₊ ω,
      by simpa [div_inv_eq_mul, mul_comm] using
        Kallenberg.Internal.FunctionalConvergence.isCadlag_comp_floor_div (fun k => W k ω) r⁻¹⟩
  have hVmeas : Measurable V := by
    rw [Kallenberg.Internal.FunctionalConvergence.measurable_cadlagMap_iff]
    intro t
    simpa [V] using hWmeas ⌊r * t⌋₊
  exact ⟨W, V, hWwalk, hWmeas, hW_ae, hVmeas, fun _ _ => rfl⟩

/-- A Lévy process `Z` in `ℝᵈ`, viewed as a map into the space of càdlàg paths, is almost
everywhere measurable, and it is almost surely continuous at every fixed time. -/
theorem aemeasurable_and_ae_continuousAt_of_isLevyProcess {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))}
    (hz : IsLevyProcess (fun t ω => Z ω t) P) :
    AEMeasurable Z P ∧ ∀ t, ∀ᵐ ω ∂P, ContinuousAt (Z ω) t := by
  obtain ⟨_, hZmeas⟩ := Kallenberg.IsLevyProcess.isProbabilityMeasure_and_aemeasurable hz
  have hZcad : ∀ᵐ ω ∂P, IsCadlag fun t => Z ω t :=
    Eventually.of_forall fun ω => (Z ω).isCadlag
  obtain ⟨X, hXmeas, hXae⟩ :=
    Kallenberg.Internal.FunctionalConvergence.exists_measurable_cadlagMap_of_ae_isCadlag hZmeas hZcad
  have hXZ : ∀ᵐ ω ∂P, X ω = Z ω := by
    filter_upwards [hXae] with ω hω
    exact CadlagMap.ext fun t => hω t
  have hZ : AEMeasurable Z P := hXmeas.aemeasurable.congr hXZ
  refine ⟨hZ, fun t => ?_⟩
  by_cases ht : t = 0
  · subst ht
    filter_upwards [] with ω
    have hright : ContinuousWithinAt (fun s => Z ω s) (Set.Ici (0 : ℝ≥0)) 0 :=
      continuousWithinAt_Ioi_iff_Ici.1 ((Z ω).isCadlag.isRightContinuous 0)
    have hge : (𝓝[≥] (0 : ℝ≥0)) = 𝓝 (0 : ℝ≥0) := by simp
    rw [ContinuousAt]
    exact hge ▸ hright
  · have htpos : 0 < t := lt_of_le_of_ne t.2 (Ne.symm ht)
    have hlt : TendstoInMeasure P (fun s ω => Z ω s) (𝓝[<] t) (fun ω => Z ω t) := by
      intro ε hε
      exact (hz.tendstoInMeasure t ε hε).mono_left nhdsWithin_le_nhds
    have hne : (𝓝[<] t).NeBot := Kallenberg.Internal.LevyProcesses.nhdsLT_neBot_of_pos htpos
    obtain ⟨ns, hns, hae⟩ :=
      @MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae' _ _ _ _ _ _ _ hne _ _ _ hlt
    filter_upwards [hae] with ω hω
    have hleftEq : Function.leftLim (fun s => Z ω s) t = Z ω t := by
      refine tendsto_nhds_unique ?_ hω
      exact ((Z ω).isCadlag.tendsto_nhdsLT_leftLim t).comp hns
    have hleft : Tendsto (fun s => Z ω s) (𝓝[<] t) (𝓝 (Z ω t)) := by
      rw [← hleftEq]
      exact (Z ω).isCadlag.tendsto_nhdsLT_leftLim t
    have hright : Tendsto (fun s => Z ω s) (𝓝[≥] t) (𝓝 (Z ω t)) :=
      continuousWithinAt_Ioi_iff_Ici.1 ((Z ω).isCadlag.isRightContinuous t)
    rw [ContinuousAt, ← nhdsLT_sup_nhdsGE t, tendsto_sup]
    exact ⟨hleft, hright⟩

end Kallenberg.Internal.FunctionalConvergence.WalkVersions
