/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Internal.Brownian.FutureIncrements
public import Kallenberg.Internal.BrownianCalculus.StandardExtension
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Independence.Integration

/-! # The completed filtration of a Lévy process is right-continuous

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.SemimartingaleIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- An event of the right-continuation of the induced filtration is almost surely equal to an event
of the original induced filtration at the same time. -/
private theorem exists_measurableSet_ae_eq_of_mem_rightCont_induced [IsProbabilityMeasure P] {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℝ≥0 → Ω → E} (hXm : ∀ t, Measurable (X t))
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hFuture : HasIndepFutureIncrements X (Filtration.induced X hXm) P) (s : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[(Filtration.induced X hXm).rightCont s] A) :
    ∃ D, MeasurableSet[(Filtration.induced X hXm) s] D ∧ A =ᵐ[P] D := by
  let 𝓗 : Filtration ℝ≥0 m := Filtration.induced X hXm
  let F : MeasurableSpace Ω := 𝓗 s
  let I : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω (r : ℝ≥0) ↦ X (s + r) ω - X s ω) inferInstance
  let M : MeasurableSpace Ω := 𝓗.rightCont s
  let _ : MeasurableSpace Ω := m
  have hFle : F ≤ m := 𝓗.le s
  have hMle : M ≤ m := 𝓗.rightCont.le s
  have hFleM : F ≤ M := 𝓗.le_rightCont s
  have hIle : I ≤ m := by
    have hm : Measurable[m] (fun ω (r : ℝ≥0) ↦ X (s + r) ω - X s ω) :=
      measurable_pi_iff.2 fun r ↦ (hXm _).sub (hXm _)
    exact hm.comap_le
  have hMindepI : Indep M I P := by
    simpa only [M, I, 𝓗] using (hasIndepFutureIncrements_rightCont hrc hFuture).indep s |>.symm
  have hXle (u : ℝ≥0) : MeasurableSpace.comap (X u) inferInstance ≤ F ⊔ I := by
    by_cases hus : u ≤ s
    · have hu : Measurable[F] (X u) := (hFuture.adapted u).mono (𝓗.mono hus) le_rfl
      exact hu.comap_le.trans le_sup_left
    · have hsu : s < u := lt_of_not_ge hus
      have hXs : Measurable[F] (X s) := (hFuture.adapted s).mono le_rfl le_rfl
      have hinc : Measurable[I] (fun ω ↦ X u ω - X s ω) := by
        let shifted : Ω → (ℝ≥0 → E) := fun ω r ↦ X (s + r) ω - X s ω
        let eval : (ℝ≥0 → E) → E := fun y ↦ y (u - s)
        have heval : Measurable eval := measurable_pi_apply (u - s)
        have hcomp := heval.comp (comap_measurable shifted)
        have hfun : (fun ω ↦ X u ω - X s ω) = eval ∘ shifted := by
          funext ω
          simp only [Function.comp_apply, eval, shifted]
          rw [add_tsub_cancel_of_le hsu.le]
        rw [hfun]
        exact hcomp
      have hu : Measurable[F ⊔ I] (X u) := by
        have hadd := (hXs.mono le_sup_left le_rfl).add (hinc.mono le_sup_right le_rfl)
        convert hadd using 1
        ext ω
        simp
      exact hu.comap_le
  have hraw_le (u : ℝ≥0) : 𝓗 u ≤ F ⊔ I := by
    change (⨆ (r : ℝ≥0) (_ : r ≤ u), MeasurableSpace.comap (X r) inferInstance) ≤ F ⊔ I
    exact iSup₂_le fun r _ ↦ hXle r
  have hMleJoin : M ≤ F ⊔ I := by
    have hM_le : M ≤ 𝓗 (s + 1) := by
      change 𝓗.rightCont s ≤ 𝓗 (s + 1)
      rw [Filtration.rightCont_eq]
      exact iInf₂_le (s + 1) (lt_add_of_pos_right s zero_lt_one)
    exact hM_le.trans (hraw_le (s + 1))
  have hA_M : MeasurableSet[M] A := by simpa only [M, 𝓗] using hA
  have hA_join : MeasurableSet[F ⊔ I] A := hMleJoin A hA_M
  let ξ : Ω → ℝ := A.indicator fun _ ↦ 1
  have hξ_M : StronglyMeasurable[M] ξ := stronglyMeasurable_const.indicator hA_M
  have hξ_int : Integrable ξ P := (integrable_const (1 : ℝ)).indicator (hMle A hA_M)
  have hcond := Kallenberg.Internal.BrownianCalculus.condExp_sup_of_indep (𝓗 := F) (𝓐 := M) (𝓑 := I)
    hFleM hMle hIle hMindepI hξ_M hξ_int
  have hcond_A : P[ξ | F ⊔ I] = ξ :=
    condExp_of_stronglyMeasurable (sup_le hFle hIle) (hξ_M.mono hMleJoin) hξ_int
  have hAe : ξ =ᵐ[P] P[ξ | F] := by
    filter_upwards [hcond] with ω hω
    exact (congrFun hcond_A ω).symm.trans hω
  let D : Set Ω := {ω | P[ξ | F] ω = 1}
  have hD : MeasurableSet[F] D := stronglyMeasurable_condExp.measurable (measurableSet_singleton 1)
  have hAD : A =ᵐ[P] D := by
    filter_upwards [hAe] with ω hω
    by_cases hmem : ω ∈ A
    · have hg1 : P[ξ | F] ω = 1 := by simpa only [ξ, Set.indicator_of_mem hmem] using hω.symm
      exact propext ⟨fun _ ↦ hg1, fun _ ↦ hmem⟩
    · have hg0 : P[ξ | F] ω = 0 := by simpa only [ξ, Set.indicator_of_notMem hmem] using hω.symm
      have hg1 : P[ξ | F] ω ≠ 1 := by rw [hg0]; norm_num
      exact propext ⟨fun h ↦ absurd h hmem, fun h ↦ absurd h hg1⟩
  exact ⟨D, by simpa only [F, 𝓗] using hD, hAD⟩

/-- Independence from a filtration at time `s` implies independence from its completion at that
time, for the completed probability measure. -/
private theorem indep_completed_right {A : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 m} (s : ℝ≥0)
    (h : Indep A (𝓗 s) P) :
    @Indep (@NullMeasurableSpace Ω m P) A (𝓗.completed P s)
      (inferInstance : MeasurableSpace (@NullMeasurableSpace Ω m P)) (@Measure.completion Ω m P) := by
  let _ : MeasurableSpace Ω := m
  refine (Indep_iff _ _ _).2 ?_
  intro U V hU hV
  obtain ⟨D, hD, hVD⟩ := hV
  change P (U ∩ V) = P U * P V
  have hUV : (U ∩ V : Set Ω) =ᵐ[P] (U ∩ D : Set Ω) :=
    Filter.EventuallyEqSet.inter EventuallyEq.rfl hVD
  have hVmeasure : P V = P D := measure_congr hVD
  have hUVmeasure : P (U ∩ V) = P (U ∩ D) := measure_congr hUV
  rw [hVmeasure, hUVmeasure]
  exact (Indep_iff _ _ _).1 h U D hU hD

/-- [kallenberg2021], after Corollary 16.10: for a Lévy process with almost surely right-continuous
paths with left limits, the induced filtration, completed, is right-continuous, and `X` is a Lévy
process for it: the increments after `s` are independent of the σ-field at `s`. -/
theorem isRightContinuous_completed_induced_of_isLevyProcess [IsProbabilityMeasure P] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ((Filtration.induced X hXm).completed P).IsRightContinuous ∧
      HasIndepFutureIncrements (Ω := NullMeasurableSpace Ω P) X ((Filtration.induced X hXm).completed P) P.completion := by
  let 𝓗 : Filtration ℝ≥0 m := Filtration.induced X hXm
  have hFuture : HasIndepFutureIncrements X 𝓗 P := by
    simpa only [𝓗] using
      Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_of_hasIndepIncrements
        hXm hX.zero hX.hasIndepIncrements
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω :=
    hcadlag.mono fun _ hω ↦ hω.isRightContinuous
  constructor
  · refine ⟨fun s A hA ↦ ?_⟩
    have hAaug : MeasurableSet[𝓗.augmentation P s] A := by
      have heq : 𝓗.augmentation P s = (𝓗.completed P).rightCont s := by
        rw [(Kallenberg.augmentation_eq 𝓗 P s).2, Filtration.rightCont_eq]
      rw [heq]
      exact hA
    obtain ⟨B, hB, hAB⟩ := ((Kallenberg.augmentation_eq 𝓗 P s).1 A).1 hAaug
    have hBM : MeasurableSet[𝓗.rightCont s] B := by
      rw [Filtration.rightCont_eq]
      exact MeasurableSpace.measurableSet_iInf.2 fun u ↦
        MeasurableSpace.measurableSet_iInf.2 fun hu ↦ hB u hu
    obtain ⟨D, hD, hBD⟩ := exists_measurableSet_ae_eq_of_mem_rightCont_induced
      hXm hrc hFuture s (by simpa only [𝓗] using hBM)
    exact ⟨D, hD, hAB.trans hBD⟩
  · refine ⟨?_, fun s ↦ ?_⟩
    · intro t
      exact (hFuture.adapted t).mono (P.le_completionWithin (𝓗 t) (𝓗.le t)) le_rfl
    · exact indep_completed_right (Ω := Ω) (m := m) (P := P) (𝓗 := 𝓗) s (hFuture.indep s)

end Kallenberg.Internal.LevyProcesses
