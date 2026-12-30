/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.DensityProcessChecks
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Kallenberg.Internal.Semimartingales.RationalTimes

/-! # Existence of a density process; the filtration stopped at a finite horizon

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.ChangeOfMeasure`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

/-! ### The filtration stopped at a finite horizon -/

section Horizon

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The filtration stopped at the finite horizon `n`: `t ↦ 𝓕 (min t n)`, on the space `(Ω, 𝓕 n)`. -/
def horizonFiltration (𝓕 : Filtration ℝ≥0 m) (n : ℕ) :
    @Filtration Ω ℝ≥0 _ (𝓕 (n : ℝ≥0)) where
  seq t := 𝓕 (min t (n : ℝ≥0))
  mono' := fun s t hst ↦
    𝓕.mono' (show min s (n : ℝ≥0) ≤ min t (n : ℝ≥0) from min_le_min hst le_rfl)
  le' t := 𝓕.mono' (min_le_right t (n : ℝ≥0))

/-- The `t`-th σ-field of the horizon filtration is `𝓕 (min t n)`. -/
@[local simp]
theorem horizonFiltration_apply (𝓕 : Filtration ℝ≥0 m) (n : ℕ) (t : ℝ≥0) :
    horizonFiltration 𝓕 n t = 𝓕 (min t (n : ℝ≥0)) :=
  rfl

/-- The filtration stopped at a finite horizon is right-continuous. -/
theorem horizonFiltration_isRightContinuous [𝓕.IsRightContinuous] (n : ℕ) :
    (horizonFiltration 𝓕 n).IsRightContinuous := by
  constructor
  intro s
  rw [Filtration.rightCont_eq]
  by_cases hs : (n : ℝ≥0) ≤ s
  · have hmin_s : min s (n : ℝ≥0) = (n : ℝ≥0) := min_eq_right hs
    refine (iInf₂_le (s + 1) (lt_add_one s)).trans ?_
    simp [horizonFiltration, hmin_s, min_eq_right (hs.trans (le_add_right le_rfl))]
  · have hsn : s < (n : ℝ≥0) := lt_of_not_ge hs
    have hmin_s : min s (n : ℝ≥0) = s := min_eq_left hsn.le
    have h1 : (⨅ j, ⨅ (_ : s < j), (horizonFiltration 𝓕 n) j) ≤
        (⨅ j, ⨅ (_ : s < j), 𝓕 j) := by
      refine le_iInf₂ fun j hj ↦ ?_
      exact (iInf₂_le j hj).trans (𝓕.mono (min_le_left j (n : ℝ≥0)))
    have h2 : (⨅ j, ⨅ (_ : s < j), 𝓕 j) = 𝓕 s := by
      rw [← Filtration.rightCont_eq 𝓕 s]
      exact congrArg (fun g : Filtration ℝ≥0 m ↦ g s)
        (Filtration.IsRightContinuous.eq (𝓕 := 𝓕))
    calc (⨅ j, ⨅ (_ : s < j), (horizonFiltration 𝓕 n) j)
        ≤ (⨅ j, ⨅ (_ : s < j), 𝓕 j) := h1
      _ = 𝓕 s := h2
      _ = (horizonFiltration 𝓕 n) s := by rw [horizonFiltration_apply, hmin_s]

end Horizon

section HorizonComplete

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Completeness on finite horizons gives completeness of the horizon filtration for the trimmed
measure. -/
theorem horizonFiltration_isCompleteFor (h𝓕 : 𝓕.IsCompleteOnFiniteHorizons P) (n : ℕ) :
    (horizonFiltration 𝓕 n).IsCompleteFor (P.trim (𝓕.le (n : ℝ≥0))) := by
  let Pn : @Measure Ω (𝓕 (n : ℝ≥0)) := P.trim (𝓕.le (n : ℝ≥0))
  have key : ∀ A : Set Ω, Pn A = 0 → MeasurableSet[𝓕 0] A := by
    intro A hA
    let N : Set Ω := @toMeasurable Ω (𝓕 (n : ℝ≥0)) Pn A
    have hNmeas : MeasurableSet[𝓕 (n : ℝ≥0)] N :=
      @measurableSet_toMeasurable Ω (𝓕 (n : ℝ≥0)) Pn A
    have hNnull_Pn : Pn N = 0 := by
      rw [@measure_toMeasurable Ω (𝓕 (n : ℝ≥0)) Pn A, hA]
    have hNnull_P : P N = 0 := by
      have h := trim_measurableSet_eq (𝓕.le (n : ℝ≥0)) (μ := P) hNmeas
      rwa [h] at hNnull_Pn
    have hsubN : A ⊆ @toMeasurable Ω (𝓕 (n : ℝ≥0)) Pn A :=
      @subset_toMeasurable Ω (𝓕 (n : ℝ≥0)) Pn A
    have hsub : A ⊆ ⋃ k : ℕ, (if k = n then N else ∅) := by
      intro ω hω
      exact Set.mem_iUnion.2 ⟨n, by simpa [N] using hsubN hω⟩
    exact h𝓕 (fun k : ℕ ↦ if k = n then N else ∅) (by
      intro k
      by_cases hk : k = n
      · subst hk
        simp only [ite_true]
        exact ⟨hNmeas, hNnull_P⟩
      · simp [hk]) A hsub
  constructor
  · refine ⟨fun A hA ↦ ?_⟩
    exact (𝓕.mono (show (0 : ℝ≥0) ≤ (n : ℝ≥0) by positivity)) A (key A hA)
  · intro t A hA
    exact (𝓕.mono (show (0 : ℝ≥0) ≤ min t (n : ℝ≥0) by positivity)) A (key A hA)

end HorizonComplete

/-! ### Completeness and absolute continuity facts on finite horizons -/

section TrimMeasures

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- If `P`-null events of `𝓕 t` are `Q`-null for every `t > 0`, the trimmed measures on the horizon
`n > 0` satisfy `Q_n ≪ P_n`. -/
theorem trim_absolutelyContinuous_of_forall_measure_eq_zero
    (hQP : ∀ t : ℝ≥0, 0 < t → ∀ A : Set Ω, MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0)
    {n : ℕ} (hn : 0 < n) :
    Q.trim (𝓕.le (n : ℝ≥0)) ≪ P.trim (𝓕.le (n : ℝ≥0)) := by
  have hnpos : (0 : ℝ≥0) < n := by exact_mod_cast hn
  refine Measure.AbsolutelyContinuous.mk ?_
  intro A hA hPA
  rw [trim_measurableSet_eq (𝓕.le (n : ℝ≥0)) hA] at hPA
  rw [trim_measurableSet_eq (𝓕.le (n : ℝ≥0)) hA]
  exact hQP (n : ℝ≥0) hnpos A hA hPA

/-- Under completeness on finite horizons and `Q ≪ P` on `𝓕 t` for `t > 0`, a countable union of
`𝓕 n`-measurable `P`-null events is `𝓕 0`-measurable and `Q`-null, and so is each of its subsets. -/
theorem measurableSet_and_measure_eq_zero_iUnion_of_null
    (h𝓕 : 𝓕.IsCompleteOnFiniteHorizons P)
    (hQP : ∀ t : ℝ≥0, 0 < t → ∀ A : Set Ω, MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0)
    {N : ℕ → Set Ω} (hN : ∀ n : ℕ, MeasurableSet[𝓕 (n : ℝ≥0)] (N n) ∧ P (N n) = 0) :
    MeasurableSet[𝓕 0] (⋃ n, N n) ∧ Q (⋃ n, N n) = 0 ∧
      ∀ A ⊆ ⋃ n, N n, MeasurableSet[𝓕 0] A ∧ Q A = 0 := by
  have hQN : ∀ n : ℕ, Q (N n) = 0 := by
    intro n
    refine hQP ((n : ℝ≥0) + 1) (by positivity) (N n) ?_ (hN n).2
    exact (𝓕.mono (le_add_of_nonneg_right zero_le_one)) _ (hN n).1
  have hQunion : Q (⋃ n, N n) = 0 := measure_iUnion_null hQN
  refine ⟨h𝓕 N hN _ (Set.Subset.refl _), hQunion, fun A hA ↦ ?_⟩
  exact ⟨h𝓕 N hN A hA, measure_mono_null hA hQunion⟩

end TrimMeasures

/-! ### Martingales and the horizon filtration -/

section MartingaleTransfer

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

private lemma horizonFiltration_apply_min (𝓕 : Filtration ℝ≥0 m) (n : ℕ) (t : ℝ≥0) :
    horizonFiltration 𝓕 n (min t (n : ℝ≥0)) = 𝓕 (min t (n : ℝ≥0)) := by
  rw [horizonFiltration_apply, min_assoc, min_self]

/-- A martingale stopped at a finite horizon is a martingale for the horizon filtration, with the
measure trimmed to `𝓕 n`. -/
theorem martingale_horizonFiltration_of_martingale {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (n : ℕ) :
    Martingale (fun t ω ↦ M (min t (n : ℝ≥0)) ω) (horizonFiltration 𝓕 n)
      (P.trim (𝓕.le (n : ℝ≥0))) := by
  let Pn : @Measure Ω (𝓕 (n : ℝ≥0)) := P.trim (𝓕.le (n : ℝ≥0))
  let 𝒢 : @Filtration Ω ℝ≥0 _ (𝓕 (n : ℝ≥0)) := horizonFiltration 𝓕 n
  have hmeas : ∀ k : ℝ≥0,
      StronglyMeasurable[𝓕 (n : ℝ≥0)] (fun ω ↦ M (min k (n : ℝ≥0)) ω) := fun k ↦
    (hM.stronglyAdapted (min k (n : ℝ≥0))).mono (𝓕.mono (min_le_right k (n : ℝ≥0)))
  have hint : ∀ k : ℝ≥0, Integrable (fun ω ↦ M (min k (n : ℝ≥0)) ω) Pn := fun k ↦ by
    simpa only [Pn] using
      (hM.integrable (min k (n : ℝ≥0))).trim (𝓕.le (n : ℝ≥0)) (hmeas k)
  refine ⟨fun t ↦ ?_, fun i j hij ↦ ?_⟩
  · exact hM.stronglyAdapted (min t (n : ℝ≥0))
  · refine (ae_eq_condExp_of_forall_setIntegral_eq
      (μ := Pn) (m := 𝒢 i) (m₀ := 𝓕 (n : ℝ≥0)) (𝒢.le i) (hint j)
      (fun s _ _ ↦ (hint i).integrableOn) ?_ ?_).symm
    · intro s hs _
      have hsi : StronglyMeasurable[𝓕 (n : ℝ≥0)] (fun ω ↦ M (min i (n : ℝ≥0)) ω) := hmeas i
      have hsj : StronglyMeasurable[𝓕 (n : ℝ≥0)] (fun ω ↦ M (min j (n : ℝ≥0)) ω) := hmeas j
      have hsn : MeasurableSet[𝓕 (n : ℝ≥0)] s :=
        (𝓕.mono (min_le_right i (n : ℝ≥0))) s hs
      rw [show ∫ ω in s, (fun ω ↦ M (min i (n : ℝ≥0)) ω) ω ∂Pn =
            ∫ ω in s, M (min i (n : ℝ≥0)) ω ∂P from
            (setIntegral_trim (𝓕.le (n : ℝ≥0)) hsi hsn).symm]
      rw [show ∫ ω in s, (fun ω ↦ M (min j (n : ℝ≥0)) ω) ω ∂Pn =
            ∫ ω in s, M (min j (n : ℝ≥0)) ω ∂P from
            (setIntegral_trim (𝓕.le (n : ℝ≥0)) hsj hsn).symm]
      exact hM.setIntegral_eq (min_le_min hij le_rfl) hs
    · exact (hM.stronglyAdapted (min i (n : ℝ≥0))).aestronglyMeasurable

/-- A martingale for the horizon filtration, stopped at the horizon, is a martingale for the
original filtration. -/
theorem martingale_of_martingale_horizonFiltration {M : ℝ≥0 → Ω → ℝ} (n : ℕ)
    (hM : Martingale M (horizonFiltration 𝓕 n) (P.trim (𝓕.le (n : ℝ≥0)))) :
    Martingale (fun t ω ↦ M (min t (n : ℝ≥0)) ω) 𝓕 P := by
  let 𝒢 : @Filtration Ω ℝ≥0 _ (𝓕 (n : ℝ≥0)) := horizonFiltration 𝓕 n
  have hcomp : ∀ t : ℝ≥0,
      StronglyMeasurable[𝓕 (min t (n : ℝ≥0))] (fun ω ↦ M (min t (n : ℝ≥0)) ω) := by
    intro t
    have h := hM.stronglyAdapted (min t (n : ℝ≥0))
    rwa [show 𝒢 (min t (n : ℝ≥0)) = 𝓕 (min t (n : ℝ≥0)) from
      horizonFiltration_apply_min 𝓕 n t] at h
  have hstrong : ∀ t : ℝ≥0,
      StronglyMeasurable[𝓕 t] (fun ω ↦ M (min t (n : ℝ≥0)) ω) := fun t ↦
    (hcomp t).mono (𝓕.mono (min_le_left t (n : ℝ≥0)))
  have hintP : ∀ t : ℝ≥0, Integrable (fun ω ↦ M (min t (n : ℝ≥0)) ω) P := by
    intro t
    exact integrable_of_integrable_trim (𝓕.le (n : ℝ≥0))
      (f := fun ω ↦ M (min t (n : ℝ≥0)) ω)
      (hM.integrable (min t (n : ℝ≥0)))
  refine ⟨hstrong, fun i j hij ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    (μ := P) (m := 𝓕 i) (m₀ := m) (𝓕.le i) (hintP j)
    (fun s _ _ ↦ (hintP i).integrableOn) ?_ (hstrong i).aestronglyMeasurable).symm
  intro s hs _
  by_cases hni : (n : ℝ≥0) < i
  · have hmini : min i (n : ℝ≥0) = (n : ℝ≥0) := min_eq_right hni.le
    have hminj : min j (n : ℝ≥0) = (n : ℝ≥0) := min_eq_right (hni.le.trans hij)
    simp [hmini, hminj]
  · have hin : i ≤ (n : ℝ≥0) := le_of_not_gt hni
    have hmini : min i (n : ℝ≥0) = i := min_eq_left hin
    have hle : i ≤ min j (n : ℝ≥0) := le_min hij hin
    have hsG : MeasurableSet[𝒢 i] s := by
      change MeasurableSet[(horizonFiltration 𝓕 n) i] s
      rwa [show (horizonFiltration 𝓕 n) i = 𝓕 i from by
        rw [horizonFiltration_apply, min_eq_left hin]]
    have hsetPn := hM.setIntegral_eq hle hsG
    have hsi : StronglyMeasurable[𝓕 (n : ℝ≥0)] (fun ω ↦ M i ω) := by
      have h := hcomp i
      rw [hmini] at h
      exact h.mono (𝓕.mono hin)
    have hsj : StronglyMeasurable[𝓕 (n : ℝ≥0)] (fun ω ↦ M (min j (n : ℝ≥0)) ω) :=
      (hcomp j).mono (𝓕.mono (min_le_right j (n : ℝ≥0)))
    have hsn : MeasurableSet[𝓕 (n : ℝ≥0)] s := (𝓕.mono hin) s hs
    have hPtrim_i : ∫ ω in s, M i ω ∂(P.trim (𝓕.le (n : ℝ≥0))) =
        ∫ ω in s, M i ω ∂P :=
      (setIntegral_trim (𝓕.le (n : ℝ≥0)) hsi hsn).symm
    have hPtrim_j : ∫ ω in s, M (min j (n : ℝ≥0)) ω ∂(P.trim (𝓕.le (n : ℝ≥0))) =
        ∫ ω in s, M (min j (n : ℝ≥0)) ω ∂P :=
      (setIntegral_trim (𝓕.le (n : ℝ≥0)) hsj hsn).symm
    rw [hPtrim_i, hPtrim_j] at hsetPn
    rw [hmini]
    exact hsetPn

end MartingaleTransfer

/-! ### Optional times and the horizon filtration -/

section StoppingTimeTransfer

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A stopping time of the horizon filtration is a stopping time of the original filtration. -/
theorem isStoppingTime_of_isStoppingTime_horizonFiltration {n : ℕ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (horizonFiltration 𝓕 n) τ) : IsStoppingTime 𝓕 τ :=
  fun t ↦ (𝓕.mono (min_le_left t (n : ℝ≥0))) _ (hτ t)

/-- The restriction of an optional time to times below the horizon is optional for the horizon
filtration. -/
theorem isStoppingTime_restrictTime_horizonFiltration {n : ℕ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    IsStoppingTime (horizonFiltration 𝓕 n)
      (fun ω ↦ if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤) := by
  intro t
  by_cases htn : t < (n : ℝ≥0)
  · have hset : {ω | (if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤) ≤ t} = {ω | τ ω ≤ t} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hle
        by_cases h : τ ω < (n : WithTop ℝ≥0)
        · have hif : (if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤) = τ ω := by simp [h]
          rwa [hif] at hle
        · exfalso
          have hif : (if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤) = ⊤ := by simp [h]
          rw [hif] at hle
          exact WithTop.not_top_le_coe t hle
      · intro hle
        have h : τ ω < (n : WithTop ℝ≥0) :=
          lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr htn)
        have hif : (if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤) = τ ω := by simp [h]
        rwa [hif]
    rw [hset, horizonFiltration_apply, min_eq_left htn.le]
    exact hτ t
  · have hge : (n : ℝ≥0) ≤ t := le_of_not_gt htn
    have hset : {ω | (if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤) ≤ t} =
        {ω | τ ω < (n : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hle
        by_cases h : τ ω < (n : WithTop ℝ≥0)
        · exact h
        · exfalso
          have hif : (if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤) = ⊤ := by simp [h]
          rw [hif] at hle
          exact WithTop.not_top_le_coe t hle
      · intro h
        have hle : τ ω ≤ (t : WithTop ℝ≥0) :=
          h.le.trans (WithTop.coe_le_coe.mpr hge)
        have hif : (if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤) = τ ω := by simp [h]
        rwa [hif]
    rw [hset, horizonFiltration_apply, min_eq_right hge]
    exact hτ.measurableSet_lt (n : ℝ≥0)

/-- For a process constant after the horizon `n`, stopping at `τ` or at the restriction of `τ` to
`{τ < n}` gives the same path. -/
theorem stoppedProcess_restrictTime_eq (X : ℝ≥0 → Ω → ℝ) (n : ℕ) {τ : Ω → WithTop ℝ≥0}
    (hconst : ∀ ω, ∀ t : ℝ≥0, (n : ℝ≥0) ≤ t → X t ω = X (n : ℝ≥0) ω)
    (t : ℝ≥0) (ω : Ω) :
    stoppedProcess X (fun ω ↦ if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤) t ω =
      stoppedProcess X τ t ω := by
  by_cases h : τ ω < (n : WithTop ℝ≥0)
  · simp [stoppedProcess, h]
  · have hτge : (n : WithTop ℝ≥0) ≤ τ ω := le_of_not_gt h
    have hτ' : (if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤) = ⊤ := by simp [h]
    rw [Kallenberg.Internal.StochasticCalculus.stoppedProcess_congr_time (M := X)
      (σ := fun ω ↦ if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤)
      (τ := fun _ ↦ ⊤) hτ' t]
    simp only [stoppedProcess, min_top_right]
    change X t ω = X (min (t : WithTop ℝ≥0) (τ ω)).untopA ω
    have hle : min (t : WithTop ℝ≥0) (τ ω) ≤ (t : WithTop ℝ≥0) := min_le_left _ _
    have hfin : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
    have hcoe : (↑((min (t : WithTop ℝ≥0) (τ ω)).untopA) : WithTop ℝ≥0) =
        min (t : WithTop ℝ≥0) (τ ω) := by
      rw [WithTop.untopA_eq_untop hfin]
      exact WithTop.coe_untop _ hfin
    rcases le_total t (n : ℝ≥0) with htn | hnt
    · have hmin : min (t : WithTop ℝ≥0) (τ ω) = (t : WithTop ℝ≥0) :=
        min_eq_left (le_trans (WithTop.coe_le_coe.mpr htn) hτge)
      have : (min (t : WithTop ℝ≥0) (τ ω)).untopA = t :=
        WithTop.coe_injective (hcoe.trans hmin)
      rw [this]
    · have hmin_ge : (n : WithTop ℝ≥0) ≤
          (↑((min (t : WithTop ℝ≥0) (τ ω)).untopA) : WithTop ℝ≥0) := by
        rw [hcoe]
        exact le_min (WithTop.coe_le_coe.mpr hnt) hτge
      have hnt' : (n : ℝ≥0) ≤ (min (t : WithTop ℝ≥0) (τ ω)).untopA :=
        WithTop.coe_le_coe.mp hmin_ge
      rw [hconst ω _ hnt', hconst ω t hnt]

end StoppingTimeTransfer

/-! ### Existence and uniqueness of density processes on finite horizons -/

section DensityProcessExistence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

private lemma nonneg_of_isRightContinuous_of_rational_nonneg {f : ℝ≥0 → ℝ}
    (hf : IsRightContinuous f) (hq : ∀ q : ℚ≥0, 0 ≤ f (q : ℝ≥0)) (t : ℝ≥0) : 0 ≤ f t := by
  obtain ⟨u, -, -, hu_mem⟩ := exists_antitone_nnrat_tendsto_nhdsGT t
  have hftend : Tendsto f (𝓝[>] t) (𝓝 (f t)) := hf t
  have hft : Tendsto (fun n ↦ f (u n : ℝ≥0)) atTop (𝓝 (f t)) :=
    hftend.comp hu_mem
  exact ge_of_tendsto hft (Eventually.of_forall fun n ↦ hq (u n))

private lemma isCadlag_floorGlue (f : ℕ → ℝ≥0 → ℝ) (hf : ∀ k, IsCadlag (f k)) :
    IsCadlag (fun t : ℝ≥0 ↦ f (Nat.floor t) t) := by
  let g : ℝ≥0 → ℝ := fun t ↦ f (Nat.floor t) t
  have hmem_right : ∀ t0 : ℝ≥0, Set.Ioo t0 ((Nat.floor t0 : ℝ≥0) + 1) ∈ 𝓝[>] t0 := by
    intro t0
    have hlt : t0 < (Nat.floor t0 : ℝ≥0) + 1 := Nat.lt_floor_add_one t0
    have hIio : Set.Iio ((Nat.floor t0 : ℝ≥0) + 1) ∈ 𝓝 t0 :=
      (isOpen_Iio' _).mem_nhds hlt
    have hIioG : Set.Iio ((Nat.floor t0 : ℝ≥0) + 1) ∈ 𝓝[>] t0 :=
      mem_nhdsWithin_of_mem_nhds (t := Set.Ioi t0) hIio
    exact Filter.inter_mem self_mem_nhdsWithin hIioG
  constructor
  · intro t0
    have hev : g =ᶠ[𝓝[>] t0] f (Nat.floor t0) := by
      filter_upwards [hmem_right t0] with s hs
      have hle : (Nat.floor t0 : ℝ≥0) ≤ s :=
        (Nat.floor_le (by positivity)).trans hs.1.le
      have hfloor : Nat.floor s = Nat.floor t0 :=
        (Nat.floor_eq_iff (by positivity)).2 ⟨hle, hs.2⟩
      simp only [g, hfloor]
    have hft : Tendsto (f (Nat.floor t0)) (𝓝[>] t0) (𝓝 (f (Nat.floor t0) t0)) :=
      (hf (Nat.floor t0)).isRightContinuous t0
    have hgt : Tendsto g (𝓝[>] t0) (𝓝 (g t0)) := by
      have h0 : g t0 = f (Nat.floor t0) t0 := rfl
      rw [h0]
      exact hft.congr' hev.symm
    exact hgt
  · intro t0
    by_cases ht0 : t0 = 0
    · subst ht0
      refine ⟨0, ?_⟩
      have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
        rw [show Set.Iio (0 : ℝ≥0) = ∅ by ext x; simp]
        exact nhdsWithin_empty 0
      rw [hbot]
      exact tendsto_bot
    · have htpos : (0 : ℝ≥0) < t0 := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ t0) (Ne.symm ht0)
      by_cases hint : (Nat.floor t0 : ℝ≥0) < t0
      · let k0 := Nat.floor t0
        have hmt : (k0 : ℝ≥0) < t0 := hint
        have hm : Set.Ioo (k0 : ℝ≥0) t0 ∈ 𝓝[<] t0 := by
          have hIoi : Set.Ioi (k0 : ℝ≥0) ∈ 𝓝 t0 :=
            (isOpen_Ioi (a := (k0 : ℝ≥0))).mem_nhds hmt
          exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (t := Set.Iio t0) hIoi) self_mem_nhdsWithin
        have hev : f k0 =ᶠ[𝓝[<] t0] g := by
          filter_upwards [hm] with s hs
          have hle : (k0 : ℝ≥0) ≤ s := hs.1.le
          have hlt : s < (k0 : ℝ≥0) + 1 := by
            have := Nat.lt_floor_add_one t0
            simpa [k0] using hs.2.trans this
          have hfloor : Nat.floor s = k0 :=
            (Nat.floor_eq_iff (by positivity)).2 ⟨hle, hlt⟩
          simp only [g, hfloor]
        obtain ⟨l, hl⟩ := (hf k0).tendsto_nhdsLT t0
        exact ⟨l, hl.congr' hev⟩
      · have hkpos : 0 < Nat.floor t0 := by
          apply Nat.pos_of_ne_zero
          intro hzero
          have hfloor0 : (Nat.floor t0 : ℝ≥0) = 0 := by simp [hzero]
          have hle0 : (Nat.floor t0 : ℝ≥0) ≤ t0 := Nat.floor_le (by positivity)
          rw [hfloor0] at hle0
          have hlt0 : (Nat.floor t0 : ℝ≥0) < t0 := by
            rw [hfloor0]
            exact htpos
          exact hint hlt0
        have heq : t0 = (Nat.floor t0 : ℝ≥0) :=
          le_antisymm (le_of_not_gt hint) (Nat.floor_le (by positivity))
        let k1 := Nat.floor t0 - 1
        have hk1 : k1 + 1 = Nat.floor t0 := Nat.sub_add_cancel hkpos
        have hk1lt : k1 < Nat.floor t0 := Nat.sub_lt hkpos (by norm_num)
        have hmt : (k1 : ℝ≥0) < t0 := by
          rw [heq]
          exact_mod_cast hk1lt
        have hm : Set.Ioo (k1 : ℝ≥0) t0 ∈ 𝓝[<] t0 := by
          have hIoi : Set.Ioi (k1 : ℝ≥0) ∈ 𝓝 t0 :=
            (isOpen_Ioi (a := (k1 : ℝ≥0))).mem_nhds hmt
          exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (t := Set.Iio t0) hIoi) self_mem_nhdsWithin
        have hev : f k1 =ᶠ[𝓝[<] t0] g := by
          filter_upwards [hm] with s hs
          have hlt : s < (k1 : ℝ≥0) + 1 := by
            rw [show (k1 : ℝ≥0) + 1 = (Nat.floor t0 : ℝ≥0) by exact_mod_cast hk1]
            exact heq ▸ hs.2
          have hle : (k1 : ℝ≥0) ≤ s := hs.1.le
          have hfloor : Nat.floor s = k1 :=
            (Nat.floor_eq_iff (by positivity)).2 ⟨hle, hlt⟩
          simp only [g, hfloor]
        obtain ⟨l, hl⟩ := (hf k1).tendsto_nhdsLT t0
        exact ⟨l, hl.congr' hev⟩

private lemma ae_eq_of_forall_setLIntegral_eq_ofReal {s : MeasurableSpace Ω} (hs : s ≤ m)
    {Z Z' : Ω → ℝ} (hZmeas : Measurable[s] Z) (hZ'meas : Measurable[s] Z')
    (hZnn : 0 ≤ᵐ[P] Z) (hZ'nn : 0 ≤ᵐ[P] Z')
    (h : ∀ A : Set Ω, MeasurableSet[s] A →
      ∫⁻ ω in A, ENNReal.ofReal (Z ω) ∂P = ∫⁻ ω in A, ENNReal.ofReal (Z' ω) ∂P) :
    Z =ᵐ[P] Z' := by
  have hZmeas' : Measurable[s] (fun ω ↦ ENNReal.ofReal (Z ω)) := hZmeas.ennreal_ofReal
  have hZ'meas' : Measurable[s] (fun ω ↦ ENNReal.ofReal (Z' ω)) := hZ'meas.ennreal_ofReal
  have htrim : (fun ω ↦ ENNReal.ofReal (Z ω)) =ᵐ[P.trim hs]
      (fun ω ↦ ENNReal.ofReal (Z' ω)) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (μ := P.trim hs) hZmeas' hZ'meas' ?_
    intro A hA _
    rw [setLIntegral_trim hs hZmeas' hA, setLIntegral_trim hs hZ'meas' hA]
    exact h A hA
  have hOfReal : (fun ω ↦ ENNReal.ofReal (Z ω)) =ᵐ[P]
      (fun ω ↦ ENNReal.ofReal (Z' ω)) := ae_eq_of_ae_eq_trim htrim
  filter_upwards [hOfReal, hZnn, hZ'nn] with ω hω hZω hZ'ω
  exact (ENNReal.ofReal_eq_ofReal_iff hZω hZ'ω).mp hω

private theorem exists_densityProcessAtHorizon
    (h𝓕 : 𝓕.IsCompleteOnFiniteHorizons P)
    (hQP : ∀ t : ℝ≥0, 0 < t → ∀ A : Set Ω, MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0)
    (n : ℕ) (hn : 0 < n) :
    ∃ Z : ℝ≥0 → Ω → ℝ,
      StronglyAdapted (horizonFiltration 𝓕 n) Z ∧
      (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, 0 ≤ Z t ω) ∧
      (∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 (min t (n : ℝ≥0))] A →
        Q A = ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂P) := by
  classical
  let nR : ℝ≥0 := n
  let Pn : @Measure Ω (𝓕 nR) := P.trim (𝓕.le nR)
  let Qn : @Measure Ω (𝓕 nR) := Q.trim (𝓕.le nR)
  let 𝒢 : @Filtration Ω ℝ≥0 _ (𝓕 nR) := horizonFiltration 𝓕 n
  have h𝒢_rc : 𝒢.IsRightContinuous := horizonFiltration_isRightContinuous n
  have hPn_prob : IsProbabilityMeasure Pn := by
    refine ⟨?univ⟩
    change (P.trim (𝓕.le nR)) Set.univ = 1
    rw [trim_measurableSet_eq (𝓕.le nR) MeasurableSet.univ]
    exact measure_univ
  have h𝒢_complete : 𝒢.IsCompleteFor Pn := horizonFiltration_isCompleteFor h𝓕 n
  have hAC : Qn ≪ Pn := trim_absolutelyContinuous_of_forall_measure_eq_zero hQP hn
  let ζ : Ω → ℝ := fun ω ↦ (Measure.rnDeriv Qn Pn ω).toReal
  have hζ_int : Integrable ζ Pn := by
    simpa [ζ] using (Measure.integrable_toReal_rnDeriv (μ := Qn) (ν := Pn))
  have hζ_nn : 0 ≤ᵐ[Pn] ζ := Eventually.of_forall fun ω ↦ ENNReal.toReal_nonneg
  let M : ℝ≥0 → Ω → ℝ := fun t ↦ Pn[ζ | 𝒢 t]
  have hM_mart : Martingale M 𝒢 Pn := martingale_condExp ζ 𝒢 Pn
  obtain ⟨Z, -, hZcad, hZver, -⟩ := Kallenberg.martingale_exists_isCadlag_version hM_mart
  have hZstrong : StronglyAdapted 𝒢 Z := fun t ↦
    Kallenberg.Internal.StochasticCalculus.stronglyMeasurable_of_ae_eq (P := Pn) (𝓕 := 𝒢)
      h𝒢_complete (t := t) (f := M t) (g := Z t)
      (by simpa [M] using stronglyMeasurable_condExp (μ := Pn) (m := 𝒢 t) (f := ζ))
      (hZver t)
  have hZnn_Pn : ∀ t : ℝ≥0, 0 ≤ᵐ[Pn] Z t := fun t ↦ by
    have hMnn : 0 ≤ᵐ[Pn] M t := condExp_nonneg (μ := Pn) (m := 𝒢 t) (f := ζ) hζ_nn
    filter_upwards [hMnn, hZver t] with ω h1 h2
    rwa [← h2]
  have hZnn_P : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, 0 ≤ Z t ω :=
    fun t ↦ ae_of_ae_trim (𝓕.le nR) (hZnn_Pn t)
  have hQnM : ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝒢 t] A →
      Qn A = ∫⁻ ω in A, ENNReal.ofReal (M t ω) ∂Pn := by
    intro t A hA
    have hMint : Integrable (M t) Pn := integrable_condExp (μ := Pn) (m := 𝒢 t) (f := ζ)
    have hMnn : 0 ≤ᵐ[Pn] M t := condExp_nonneg (μ := Pn) (m := 𝒢 t) (f := ζ) hζ_nn
    have hreal : ∫ ω in A, M t ω ∂Pn = (Qn A).toReal := by
      rw [setIntegral_condExp (μ := Pn) (m := 𝒢 t) (𝒢.le t) hζ_int hA]
      exact Measure.setIntegral_toReal_rnDeriv hAC A
    have hli : ENNReal.ofReal (∫ ω in A, M t ω ∂Pn) =
        ∫⁻ ω in A, ENNReal.ofReal (M t ω) ∂Pn := by
      exact ofReal_integral_eq_lintegral_ofReal (μ := Pn.restrict A) (f := M t)
        (hMint.integrableOn) (ae_restrict_of_ae hMnn)
    calc
      Qn A = ENNReal.ofReal ((Qn A).toReal) :=
        (ENNReal.ofReal_toReal (measure_ne_top Qn A)).symm
      _ = ENNReal.ofReal (∫ ω in A, M t ω ∂Pn) := by rw [hreal]
      _ = ∫⁻ ω in A, ENNReal.ofReal (M t ω) ∂Pn := hli
  refine ⟨Z, hZstrong, hZcad, hZnn_P, ?_⟩
  intro t A hA
  have hA' : MeasurableSet[𝓕 nR] A := (𝓕.mono (min_le_right t nR)) A hA
  have hQ : Q A = Qn A := (trim_measurableSet_eq (𝓕.le nR) hA').symm
  have hQnM' : Qn A = ∫⁻ ω in A, ENNReal.ofReal (M t ω) ∂Pn := hQnM t A hA
  have hZMeq : ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂Pn =
      ∫⁻ ω in A, ENNReal.ofReal (M t ω) ∂Pn := by
    refine setLIntegral_congr_fun_ae hA' ?_
    filter_upwards [hZver t] with ω hω _
    rw [hω]
  have hmeasZ : Measurable[𝓕 nR] (fun ω ↦ ENNReal.ofReal (Z t ω)) := by
    have hZsm : StronglyMeasurable[𝓕 nR] (Z t) :=
      (hZstrong t).mono (𝓕.mono (min_le_right t nR))
    exact hZsm.measurable.ennreal_ofReal
  have hP : ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂P =
      ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂Pn :=
    (setLIntegral_trim (𝓕.le nR) hmeasZ hA').symm
  rw [hQ, hQnM', hP]
  exact hZMeq.symm

/-- [kallenberg2021], proof of Corollary 20.11: if `Q ≪ P` on every `𝓕 t`, `t > 0`, there is a
density process of `Q` with respect to `P`, and it is unique almost surely for `P`. It can be chosen
nonnegative, with regular paths, for every `ω`. -/
theorem exists_isDensityProcess_and_unique (h𝓕 : 𝓕.IsCompleteOnFiniteHorizons P)
    (hQP : ∀ t : ℝ≥0, 0 < t → ∀ A : Set Ω, MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0) :
    (∃ Z : ℝ≥0 → Ω → ℝ, IsDensityProcess 𝓕 P Q Z ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧ ∀ t ω, 0 ≤ Z t ω) ∧
      ∀ Z Z' : ℝ≥0 → Ω → ℝ, IsDensityProcess 𝓕 P Q Z → IsDensityProcess 𝓕 P Q Z' → Indistinguishable P Z Z' := by
  classical
  have hex : ∀ k : ℕ, ∃ Z : ℝ≥0 → Ω → ℝ,
      StronglyAdapted (horizonFiltration 𝓕 (k + 1)) Z ∧
      (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, 0 ≤ Z t ω) ∧
      (∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 (min t ((k + 1 : ℕ) : ℝ≥0))] A →
        Q A = ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂P) := fun k ↦
    exists_densityProcessAtHorizon h𝓕 hQP (k + 1) (Nat.succ_pos k)
  choose Zseq hZseq using hex
  let bad : ℕ → Set Ω := fun k ↦ ⋃ q : ℚ≥0, {ω | Zseq k (q : ℝ≥0) ω < 0}
  have hbad_meas : ∀ k : ℕ, MeasurableSet[𝓕 ((k + 1 : ℕ) : ℝ≥0)] (bad k) := by
    intro k
    refine MeasurableSet.iUnion fun q ↦ ?_
    have hmeas : Measurable[𝓕 (min (q : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0))] (Zseq k (q : ℝ≥0)) :=
      ((hZseq k).1 (q : ℝ≥0)).measurable
    have hset : MeasurableSet[𝓕 (min (q : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0))]
        {ω | Zseq k (q : ℝ≥0) ω < 0} := hmeas measurableSet_Iio
    exact (𝓕.mono (min_le_right (q : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0))) _ hset
  have hbad_null : ∀ k : ℕ, P (bad k) = 0 := by
    intro k
    refine measure_iUnion_null fun q ↦ ?_
    have hae : ∀ᵐ ω ∂P, ¬ Zseq k (q : ℝ≥0) ω < 0 := by
      filter_upwards [(hZseq k).2.2.1 (q : ℝ≥0)] with ω hω
      exact not_lt.mpr hω
    simpa using (ae_iff.mp hae)
  let N : ℕ → Set Ω := fun m ↦ if m = 0 then ∅ else bad (m - 1)
  have hN : ∀ m : ℕ, MeasurableSet[𝓕 (m : ℝ≥0)] (N m) ∧ P (N m) = 0 := by
    intro m
    cases m with
    | zero => simp [N]
    | succ k =>
      have hM : MeasurableSet[𝓕 ((k + 1 : ℕ) : ℝ≥0)] (bad k) := hbad_meas k
      have hP : P (bad k) = 0 := hbad_null k
      simpa [N] using ⟨hM, hP⟩
  let B : Set Ω := ⋃ m, N m
  have hBmeas : MeasurableSet[𝓕 0] B :=
    (measurableSet_and_measure_eq_zero_iUnion_of_null h𝓕 hQP hN).1
  have hBnull : P B = 0 := measure_iUnion_null fun m ↦ (hN m).2
  have hBae : ∀ᵐ ω ∂P, ω ∉ B := by
    rw [ae_iff]
    have hset : {ω : Ω | ¬ ω ∉ B} = B := by
      ext ω
      simp
    rw [hset]
    exact hBnull
  have hbad_subset_B : ∀ k : ℕ, bad k ⊆ B := by
    intro k ω hω
    exact Set.mem_iUnion.2 ⟨k + 1, by simpa [N] using hω⟩
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ B then 1 else Zseq (Nat.floor t) t ω
  have hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω := by
    intro ω
    by_cases hω : ω ∈ B
    · have hfun : (fun t : ℝ≥0 ↦ Z t ω) = fun _ ↦ (1 : ℝ) := by
        funext t
        simp [Z, hω]
      rw [hfun]
      exact IsCadlag.const
    · have hfun : (fun t : ℝ≥0 ↦ Z t ω) = fun t ↦ Zseq (Nat.floor t) t ω := by
        funext t
        simp [Z, hω]
      rw [hfun]
      exact isCadlag_floorGlue (fun k t ↦ Zseq k t ω) (fun k ↦ (hZseq k).2.1 ω)
  have hZnonneg : ∀ t ω, 0 ≤ Z t ω := by
    intro t ω
    by_cases hω : ω ∈ B
    · simp [Z, hω]
    · simp [Z, hω]
      let k := Nat.floor t
      have hnotbad : ω ∉ bad k := fun hmem ↦ hω (hbad_subset_B k hmem)
      have hq : ∀ q : ℚ≥0, 0 ≤ Zseq k (q : ℝ≥0) ω := by
        intro q
        have hmem : ω ∉ {ω | Zseq k (q : ℝ≥0) ω < 0} := by
          intro hmem'
          exact hnotbad (Set.mem_iUnion.2 ⟨q, hmem'⟩)
        exact le_of_not_gt hmem
      exact nonneg_of_isRightContinuous_of_rational_nonneg
        ((hZseq k).2.1 ω).isRightContinuous hq t
  have hZadapted : StronglyAdapted 𝓕 Z := by
    intro t
    let k := Nat.floor t
    have htlt : t < ((k + 1 : ℕ) : ℝ≥0) := by
      simpa [k] using (Nat.lt_floor_add_one t : t < (Nat.floor t : ℝ≥0) + 1)
    have hseq_meas : StronglyMeasurable[𝓕 t] (Zseq k t) := by
      have hmin_meas : 𝓕 (min t ((k + 1 : ℕ) : ℝ≥0)) = 𝓕 t :=
        congrArg 𝓕 (min_eq_left htlt.le)
      exact ((hZseq k).1 t).mono (le_of_eq hmin_meas)
    have hBmeas_t : MeasurableSet[𝓕 t] B :=
      (𝓕.mono (show (0 : ℝ≥0) ≤ t by positivity)) B hBmeas
    have hBset : MeasurableSet[𝓕 t] {ω | ω ∈ B} := hBmeas_t
    have h := @StronglyMeasurable.ite Ω ℝ (fun _ : Ω ↦ (1 : ℝ)) (Zseq k t) (𝓕 t) _
      (fun ω : Ω ↦ ω ∈ B) (Classical.decPred (fun ω : Ω ↦ ω ∈ B)) hBset
      (stronglyMeasurable_const : StronglyMeasurable[𝓕 t] (fun _ : Ω ↦ (1 : ℝ)))
      hseq_meas
    simpa [Z, k] using h
  have hZmeasure : ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A →
      Q A = ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂P := by
    intro t A hA
    let k := Nat.floor t
    have htlt : t < ((k + 1 : ℕ) : ℝ≥0) := by
      simpa [k] using (Nat.lt_floor_add_one t : t < (Nat.floor t : ℝ≥0) + 1)
    have hmin_meas : 𝓕 (min t ((k + 1 : ℕ) : ℝ≥0)) = 𝓕 t :=
      congrArg 𝓕 (min_eq_left htlt.le)
    have hAmin : MeasurableSet[𝓕 (min t ((k + 1 : ℕ) : ℝ≥0))] A := hmin_meas.symm ▸ hA
    have hseq_density := (hZseq k).2.2.2 t A hAmin
    have hZeq : (fun ω ↦ ENNReal.ofReal (Zseq k t ω)) =ᵐ[P]
        (fun ω ↦ ENNReal.ofReal (Z t ω)) := by
      filter_upwards [hBae] with ω hω
      simp [Z, k, hω]
    rw [hseq_density]
    exact setLIntegral_congr_fun_ae ((𝓕.le t) A hA) (hZeq.mono fun ω hω _ ↦ hω)
  have hZisDensity : IsDensityProcess 𝓕 P Q Z :=
    { toIsLocalDensity :=
        { stronglyAdapted := hZadapted
          nonneg := fun t ↦ Eventually.of_forall (hZnonneg t)
          measure_eq := hZmeasure }
      isCadlag := Eventually.of_forall hZcad }
  have hexists : ∃ Z : ℝ≥0 → Ω → ℝ,
      IsDensityProcess 𝓕 P Q Z ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧ ∀ t ω, 0 ≤ Z t ω :=
    ⟨Z, hZisDensity, hZcad, hZnonneg⟩
  have hunique : ∀ Z Z' : ℝ≥0 → Ω → ℝ, IsDensityProcess 𝓕 P Q Z → IsDensityProcess 𝓕 P Q Z' →
      Indistinguishable P Z Z' := by
    intro Z Z' hZ hZ'
    have htime : ∀ t : ℝ≥0, Z t =ᵐ[P] Z' t := by
      intro t
      have hZmeas : Measurable[𝓕 t] (Z t) := (hZ.toIsLocalDensity.stronglyAdapted t).measurable
      have hZ'meas : Measurable[𝓕 t] (Z' t) := (hZ'.toIsLocalDensity.stronglyAdapted t).measurable
      have hli : ∀ A : Set Ω, MeasurableSet[𝓕 t] A →
          ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂P = ∫⁻ ω in A, ENNReal.ofReal (Z' t ω) ∂P := by
        intro A hA
        rw [← hZ.toIsLocalDensity.measure_eq t A hA,
          ← hZ'.toIsLocalDensity.measure_eq t A hA]
      exact ae_eq_of_forall_setLIntegral_eq_ofReal (𝓕.le t) hZmeas hZ'meas
        (hZ.toIsLocalDensity.nonneg t) (hZ'.toIsLocalDensity.nonneg t) hli
    have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, Z (q : ℝ≥0) ω = Z' (q : ℝ≥0) ω := by
      rw [ae_all_iff]
      intro q
      exact htime (q : ℝ≥0)
    filter_upwards [hrat, hZ.isCadlag, hZ'.isCadlag] with ω hratω hZcadω hZ'cadω
    intro t
    obtain ⟨u, -, -, hu_mem⟩ := exists_antitone_nnrat_tendsto_nhdsGT t
    have hZtend : Tendsto (fun n ↦ Z (u n : ℝ≥0) ω) atTop (𝓝 (Z t ω)) := by
      have hrc : Tendsto (fun s : ℝ≥0 ↦ Z s ω) (𝓝[>] t) (𝓝 (Z t ω)) :=
        hZcadω.isRightContinuous t
      exact hrc.comp hu_mem
    have hZ'tend : Tendsto (fun n ↦ Z' (u n : ℝ≥0) ω) atTop (𝓝 (Z' t ω)) := by
      have hrc : Tendsto (fun s : ℝ≥0 ↦ Z' s ω) (𝓝[>] t) (𝓝 (Z' t ω)) :=
        hZ'cadω.isRightContinuous t
      exact hrc.comp hu_mem
    have heq_seq : (fun n ↦ Z (u n : ℝ≥0) ω) = fun n ↦ Z' (u n : ℝ≥0) ω :=
      funext fun n ↦ hratω (u n)
    rw [heq_seq] at hZtend
    exact tendsto_nhds_unique hZtend hZ'tend
  exact ⟨hexists, hunique⟩

end DensityProcessExistence

/-! ### Localizing sequences and local martingales on a finite horizon -/

section LocalizingSequenceTransfer

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- On a finite horizon, a `P`-almost sure property of an `𝓕 n`-measurable event is also
`P_n`-almost sure. -/
theorem ae_of_ae_trim_of_measurableSet {n : ℕ} {E : Set Ω}
    (hE : MeasurableSet[𝓕 (n : ℝ≥0)] E) (h : ∀ᵐ ω ∂P, ω ∈ E) :
    ∀ᵐ ω ∂(P.trim (𝓕.le (n : ℝ≥0))), ω ∈ E := by
  rw [ae_iff] at h ⊢
  have hEcompl : MeasurableSet[𝓕 (n : ℝ≥0)] {ω : Ω | ¬ ω ∈ E} := hE.compl
  rw [trim_measurableSet_eq (𝓕.le (n : ℝ≥0)) hEcompl]
  exact h

/-- Restricting a localizing sequence to times below the horizon gives a localizing sequence for
the horizon filtration and the trimmed measure. -/
theorem isLocalizingSequence_horizonFiltration {n : ℕ} {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence 𝓕 τ P) :
    IsLocalizingSequence (horizonFiltration 𝓕 n)
      (fun k ω ↦ if τ k ω < (n : WithTop ℝ≥0) then τ k ω else ⊤)
      (P.trim (𝓕.le (n : ℝ≥0))) where
  isStoppingTime k := isStoppingTime_restrictTime_horizonFiltration (hτ.isStoppingTime k)
  mono := by
    let τ' : ℕ → Ω → WithTop ℝ≥0 := fun k ω ↦
      if τ k ω < (n : WithTop ℝ≥0) then τ k ω else ⊤
    let E : Set Ω := {ω | Monotone fun k ↦ τ' k ω}
    have hτ' : ∀ k, IsStoppingTime (horizonFiltration 𝓕 n) (τ' k) :=
      fun k ↦ isStoppingTime_restrictTime_horizonFiltration (hτ.isStoppingTime k)
    have hEmeas : MeasurableSet[𝓕 (n : ℝ≥0)] E := by
      have hEq : E = ⋂ i : ℕ, ⋂ j : ℕ, ⋂ (_ : i ≤ j), {ω | τ' i ω ≤ τ' j ω} := by
        ext ω
        simp [E, Monotone]
      rw [hEq]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hij ↦ ?_
      exact (hτ' i).measurableSpace_le _ ((hτ' i).measurableSet_le_stopping_time (hτ' j))
    have hEP : ∀ᵐ ω ∂P, ω ∈ E := by
      filter_upwards [hτ.mono] with ω hω
      intro i j hij
      change τ' i ω ≤ τ' j ω
      by_cases hi : τ i ω < (n : WithTop ℝ≥0)
      · have hi' : τ' i ω = τ i ω := by simp [τ', hi]
        by_cases hj : τ j ω < (n : WithTop ℝ≥0)
        · have hj' : τ' j ω = τ j ω := by simp [τ', hj]
          rw [hi', hj']
          exact hω hij
        · have hj' : τ' j ω = ⊤ := by simp [τ', hj]
          rw [hi', hj']
          exact le_top
      · have hi' : τ' i ω = ⊤ := by simp [τ', hi]
        have hge : (n : WithTop ℝ≥0) ≤ τ i ω := le_of_not_gt hi
        have hjge : (n : WithTop ℝ≥0) ≤ τ j ω := hge.trans (hω hij)
        have hj' : τ' j ω = ⊤ := by
          have hnj : ¬ τ j ω < (n : WithTop ℝ≥0) := not_lt.mpr hjge
          simp [τ', hnj]
        rw [hi', hj']
    filter_upwards [ae_of_ae_trim_of_measurableSet hEmeas hEP] with ω hω
    exact hω
  tendsto_top := by
    let τ' : ℕ → Ω → WithTop ℝ≥0 := fun k ω ↦
      if τ k ω < (n : WithTop ℝ≥0) then τ k ω else ⊤
    let E : Set Ω := {ω | ∃ K : ℕ, ∀ k ≥ K, (n : WithTop ℝ≥0) ≤ τ k ω}
    have hEmeas : MeasurableSet[𝓕 (n : ℝ≥0)] E := by
      have hEq : E = ⋃ K : ℕ, ⋂ k : {k : ℕ // K ≤ k},
          {ω | ¬ τ k.1 ω < (n : WithTop ℝ≥0)} := by
        ext ω
        simp [E]
      rw [hEq]
      refine MeasurableSet.iUnion fun K ↦ MeasurableSet.iInter fun k ↦ ?_
      exact (hτ.isStoppingTime k.1).measurableSet_lt (n : ℝ≥0) |>.compl
    have hEP : ∀ᵐ ω ∂P, ω ∈ E := by
      filter_upwards [hτ.tendsto_top] with ω hω
      have hmem : Set.Ioi (n : WithTop ℝ≥0) ∈ 𝓝 (⊤ : WithTop ℝ≥0) :=
        (isOpen_Ioi (a := (n : WithTop ℝ≥0))).mem_nhds (show (⊤ : WithTop ℝ≥0) ∈ Set.Ioi (n : WithTop ℝ≥0) by simp)
      have hev : ∀ᶠ k in atTop, (n : WithTop ℝ≥0) < τ k ω := hω hmem
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
      exact ⟨K, fun k hk ↦ (hK k hk).le⟩
    filter_upwards [ae_of_ae_trim_of_measurableSet hEmeas hEP] with ω hω
    obtain ⟨K, hK⟩ := hω
    have hev : (fun k ↦ τ' k ω) =ᶠ[atTop] fun _ ↦ (⊤ : WithTop ℝ≥0) := by
      filter_upwards [Filter.eventually_atTop.mpr ⟨K, hK⟩] with k hk
      have hnk : ¬ τ k ω < (n : WithTop ℝ≥0) := not_lt.mpr hk
      simp [τ', hnk]
    exact (tendsto_const_nhds (x := (⊤ : WithTop ℝ≥0))).congr' hev.symm

/-- A localizing sequence for the horizon filtration is a localizing sequence for the original
filtration. -/
theorem isLocalizingSequence_of_horizonFiltration {n : ℕ} {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence (horizonFiltration 𝓕 n) τ (P.trim (𝓕.le (n : ℝ≥0)))) :
    IsLocalizingSequence 𝓕 τ P where
  isStoppingTime k := isStoppingTime_of_isStoppingTime_horizonFiltration (hτ.isStoppingTime k)
  mono := ae_of_ae_trim (𝓕.le (n : ℝ≥0)) hτ.mono
  tendsto_top := ae_of_ae_trim (𝓕.le (n : ℝ≥0)) hτ.tendsto_top

end LocalizingSequenceTransfer

section LocalMartingaleTransfer

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

private lemma horizonProcess_eq_stoppedProcess (M : ℝ≥0 → Ω → ℝ) (n : ℕ) :
    (fun t ω ↦ M (min t (n : ℝ≥0)) ω) =
      stoppedProcess M (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) := by
  funext t ω
  simp only [stoppedProcess, Kallenberg.Internal.StochasticCalculus.untopA_min_coe]

private lemma stoppedProcess_horizon_min_eq (M : ℝ≥0 → Ω → ℝ) (n : ℕ) (τ : Ω → WithTop ℝ≥0) :
    (fun t ω ↦ stoppedProcess M τ (min t (n : ℝ≥0)) ω) =
      stoppedProcess M (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) := by
  have hL : (fun t ω ↦ stoppedProcess M τ (min t (n : ℝ≥0)) ω) =
      stoppedProcess (stoppedProcess M τ) (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) := by
    funext t ω
    simp only [stoppedProcess, Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
  have h1 := stoppedProcess_stoppedProcess' (u := M) (τ := τ)
    (σ := fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0))
  have hmin : (fun ω ↦ min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)) =
      fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) := by
    funext ω
    exact min_comm _ _
  rw [hL, h1, hmin]

private lemma stoppedProcess_horizon_restrict_eq (M : ℝ≥0 → Ω → ℝ) (n : ℕ) (τ : Ω → WithTop ℝ≥0) :
    stoppedProcess (fun t ω ↦ M (min t (n : ℝ≥0)) ω)
      (fun ω ↦ if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤) =
    stoppedProcess M (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) := by
  rw [horizonProcess_eq_stoppedProcess M n, stoppedProcess_stoppedProcess']
  congr 1
  funext ω
  by_cases h : τ ω < (n : WithTop ℝ≥0)
  · have hmin : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = τ ω := min_eq_left h.le
    have hτ' : (if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤) = τ ω := by simp [h]
    rw [hτ', hmin]
  · have hmin : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = ((n : ℝ≥0) : WithTop ℝ≥0) :=
      min_eq_right (le_of_not_gt h)
    have hτ' : (if τ ω < (n : WithTop ℝ≥0) then τ ω else ⊤) = ⊤ := by simp [h]
    rw [hτ', hmin]
    exact min_eq_right le_top

/-- A local martingale stopped at the horizon is a local martingale for the horizon filtration. -/
theorem isLocalMartingale_horizonFiltration_of_isLocalMartingale {n : ℕ} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) :
    IsLocalMartingale (horizonFiltration 𝓕 n) (P.trim (𝓕.le (n : ℝ≥0)))
      (fun t ω ↦ M (min t (n : ℝ≥0)) ω) := by
  obtain ⟨τ, hτ, hmart⟩ := hM.exists_localizing
  refine ⟨?_, ?_⟩
  · intro t
    have h := hM.stronglyAdapted (min t (n : ℝ≥0))
    exact h.mono (le_of_eq (horizonFiltration_apply 𝓕 n t).symm)
  · refine ⟨fun k ω ↦ if τ k ω < (n : WithTop ℝ≥0) then τ k ω else ⊤,
      isLocalizingSequence_horizonFiltration hτ, fun k ↦ ?_⟩
    have hk := martingale_horizonFiltration_of_martingale (hmart k) n
    let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ M (min t (n : ℝ≥0)) ω
    have hfun : (fun t ω ↦ (fun s ω ↦ stoppedProcess M (τ k) s ω - M 0 ω) (min t (n : ℝ≥0)) ω) =
        fun t ω ↦ stoppedProcess N (fun ω ↦ if τ k ω < (n : WithTop ℝ≥0) then τ k ω else ⊤) t ω -
          N 0 ω := by
      funext t ω
      have h1 := congrFun (congrFun (stoppedProcess_horizon_min_eq M n (τ k)) t) ω
      have h2 := congrFun (congrFun (stoppedProcess_horizon_restrict_eq M n (τ k)) t) ω
      change stoppedProcess M (τ k) (min t (n : ℝ≥0)) ω - M 0 ω =
        stoppedProcess N (fun ω ↦ if τ k ω < (n : WithTop ℝ≥0) then τ k ω else ⊤) t ω - N 0 ω
      rw [h1, ← h2]
      simp [N]
    exact hfun ▸ hk

/-- A local martingale for the horizon filtration, stopped at the horizon, is a local martingale
for the original filtration. -/
theorem isLocalMartingale_of_isLocalMartingale_horizonFiltration {n : ℕ} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale (horizonFiltration 𝓕 n) (P.trim (𝓕.le (n : ℝ≥0))) M) :
    IsLocalMartingale 𝓕 P (fun t ω ↦ M (min t (n : ℝ≥0)) ω) := by
  obtain ⟨τ, hτ, hmart⟩ := hM.exists_localizing
  have hτ' : IsLocalizingSequence 𝓕 τ P := isLocalizingSequence_of_horizonFiltration hτ
  refine ⟨?_, τ, hτ', fun k ↦ ?_⟩
  · intro t
    have h := hM.stronglyAdapted (min t (n : ℝ≥0))
    exact (h.mono (le_of_eq (horizonFiltration_apply_min 𝓕 n t))).mono
      (𝓕.mono (min_le_left t (n : ℝ≥0)))
  · have hk := martingale_of_martingale_horizonFiltration n (hmart k)
    let N' : ℝ≥0 → Ω → ℝ := fun t ω ↦ M (min t (n : ℝ≥0)) ω
    have hNconst : ∀ ω : Ω, ∀ t : ℝ≥0, (n : ℝ≥0) ≤ t → N' t ω = N' (n : ℝ≥0) ω := by
      intro ω t ht
      simp only [N']
      rw [min_eq_right ht, min_eq_right le_rfl]
    have hfun : (fun t ω ↦ (fun s ω ↦ stoppedProcess M (τ k) s ω - M 0 ω) (min t (n : ℝ≥0)) ω) =
        fun t ω ↦ stoppedProcess N' (τ k) t ω - N' 0 ω := by
      funext t ω
      have h1 := congrFun (congrFun (stoppedProcess_horizon_min_eq M n (τ k)) t) ω
      have h2 : stoppedProcess N' (τ k) t ω =
          stoppedProcess M (fun ω ↦ min (τ k ω) ((n : ℝ≥0) : WithTop ℝ≥0)) t ω := by
        rw [← stoppedProcess_restrictTime_eq N' n hNconst t ω]
        exact congrFun (congrFun (stoppedProcess_horizon_restrict_eq M n (τ k)) t) ω
      change stoppedProcess M (τ k) (min t (n : ℝ≥0)) ω - M 0 ω =
        stoppedProcess N' (τ k) t ω - N' 0 ω
      rw [h1, h2]
      simp [N']
    exact hfun ▸ hk

end LocalMartingaleTransfer

end Kallenberg.Internal.Semimartingales
