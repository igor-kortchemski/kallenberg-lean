/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.CadlagDensity
public import Kallenberg.Internal.BrownianCalculus.DensityAtStoppingTimes
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Martingale.ContinuousTime

/-! # Auxiliary results: local martingales for the two measures

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.ChangeOfMeasure`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure Q] in
/-- For a filtration complete for `P` and `Q ≪ P`, a `Q`-local martingale is unchanged by modifying
it on a `P`-null set that is indistinguishable for every time. -/
private lemma isLocalMartingale_of_indistinguishable_of_isCompleteFor
    {M N : ℝ≥0 → Ω → ℝ} (h𝓕 : 𝓕.IsCompleteFor P) (hQP : Q ≪ P)
    (hM : IsLocalMartingale 𝓕 Q M) (hMN : Indistinguishable P M N)
    (hN_ad : Adapted 𝓕 N) (hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω) :
    IsLocalMartingale 𝓕 Q N := by
  have hN_strong : StronglyAdapted 𝓕 N := fun t ↦ (hN_ad t).stronglyMeasurable
  obtain ⟨τ, hτ, hmart⟩ := hM.exists_localizing
  refine ⟨hN_strong, τ, hτ, fun n ↦ ?_⟩
  have hNstop : StronglyAdapted 𝓕 (stoppedProcess N (τ n)) :=
    Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc h𝓕 hN_strong hNrc (hτ.isStoppingTime n)
  have hg_strong : StronglyAdapted 𝓕 (fun t ω ↦ stoppedProcess N (τ n) t ω - N 0 ω) :=
    fun t ↦ (hNstop t).sub ((hN_strong 0).mono (𝓕.mono zero_le))
  have h_eq : ∀ t, (fun ω ↦ stoppedProcess M (τ n) t ω - M 0 ω) =ᵐ[Q]
      (fun ω ↦ stoppedProcess N (τ n) t ω - N 0 ω) := by
    intro t
    have hP : ∀ᵐ ω ∂P, stoppedProcess M (τ n) t ω - M 0 ω =
        stoppedProcess N (τ n) t ω - N 0 ω := by
      filter_upwards [hMN] with ω hω
      simp only [stoppedProcess, hω]
    exact ae_iff.mpr (hQP (ae_iff.mp hP))
  exact (hmart n).congr hg_strong h_eq

/-- The left limit of a nonnegative function is nonnegative. -/
private lemma leftLim_nonneg {f : ℝ≥0 → ℝ} (h : ∀ t, 0 ≤ f t) (t : ℝ≥0) :
    0 ≤ Function.leftLim f t := by
  by_cases hbot : 𝓝[<] t = ⊥
  · rw [leftLim_eq_of_eq_bot f hbot]
    exact h t
  · have : (𝓝[<] t).NeBot := neBot_iff.mpr hbot
    by_cases hlim : ∃ y, Tendsto f (𝓝[<] t) (𝓝 y)
    · obtain ⟨y, hy⟩ := hlim
      rw [leftLim_eq_of_tendsto hy]
      exact ge_of_tendsto hy (Eventually.of_forall fun s => h s)
    · rw [leftLim_eq_of_not_tendsto f hlim]
      exact h t

/-- A right-continuous real function which is strictly positive on a dense subset is nonnegative. -/
private lemma nonneg_of_dense_pos_of_isRightContinuous {f : ℝ≥0 → ℝ} {D : Set ℝ≥0}
    (hDd : Dense D) (hrc : IsRightContinuous f) (hDpos : ∀ q ∈ D, 0 < f q) :
    ∀ t, 0 ≤ f t := by
  intro t
  by_contra hneg
  push Not at hneg
  have hmem : {s : ℝ≥0 | f s < 0} ∈ 𝓝[>] t :=
    (hrc t).eventually (isOpen_Iio.mem_nhds hneg)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  have hopen : IsOpen (Metric.ball t ε ∩ Set.Ioi t) := Metric.isOpen_ball.inter isOpen_Ioi
  let δ : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have hδpos : (0 : ℝ≥0) < δ := by
    change (0 : ℝ) < ε / 2
    positivity
  have hδlt : (δ : ℝ) < ε := by
    change ε / 2 < ε
    linarith
  have hne : (Metric.ball t ε ∩ Set.Ioi t).Nonempty := by
    refine ⟨t + δ, ?_, lt_add_of_pos_right t hδpos⟩
    rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg δ)]
    exact hδlt
  obtain ⟨q, hqD, hq⟩ := hDd.exists_mem_open hopen hne
  exact (not_lt_of_gt (hDpos q hqD)) (hsub hq)

/-- If `σ ω < τ ω` in `WithTop ℝ≥0`, there is `q` in a dense subset of `ℝ≥0` with `σ ω ≤ q < τ ω`.
-/
private lemma exists_dense_le_lt {σ τ : Ω → WithTop ℝ≥0} {D : Set ℝ≥0} (hDd : Dense D)
    {ω : Ω} (h : σ ω < τ ω) :
    ∃ q ∈ D, σ ω ≤ (q : WithTop ℝ≥0) ∧ (q : WithTop ℝ≥0) < τ ω := by
  have hσne : σ ω ≠ ⊤ := ne_top_of_lt h
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, σ ω = r := by
    cases hσ : σ ω with
    | top => exact absurd hσ hσne
    | coe r => exact ⟨r, rfl⟩
  cases hτ : τ ω with
  | top =>
      obtain ⟨q, hqD, hqgt⟩ := hDd.exists_mem_open isOpen_Ioi
        ⟨r + 1, lt_add_of_pos_right r zero_lt_one⟩
      refine ⟨q, hqD, ?_, ?_⟩
      · rw [hr]
        exact WithTop.coe_le_coe.2 (le_of_lt hqgt)
      · exact WithTop.coe_lt_top q
  | coe s =>
      have hrs : r < s := by
        rw [hr, hτ] at h
        exact WithTop.coe_lt_coe.mp h
      obtain ⟨x, hrx, hxs⟩ := exists_between hrs
      obtain ⟨q, hqD, hqIoo⟩ := hDd.exists_mem_open isOpen_Ioo ⟨x, hrx, hxs⟩
      refine ⟨q, hqD, ?_, ?_⟩
      · rw [hr]
        exact WithTop.coe_le_coe.2 (le_of_lt hqIoo.1)
      · exact WithTop.coe_lt_coe.2 hqIoo.2

set_option linter.unusedSectionVars false in
/-- Under `P ≪ Q` on every `𝓕 t`, a local density of `Q` with respect to `P` and right-continuous
paths is strictly positive for all times, almost surely for `P`. -/
private lemma ae_forall_pos_of_isLocalDensity_of_isRightContinuous
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalDensity 𝓕 P Q Z)
    (hPQ : ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A → Q A = 0 → P A = 0)
    (hZrc : ∀ ω, IsRightContinuous fun t ↦ Z t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < Z t ω := by
  have hPZ0 : ∀ t : ℝ≥0, P {ω | Z t ω = 0} = 0 := by
    intro t
    have hAmeas : MeasurableSet[𝓕 t] {ω | Z t ω = 0} :=
      (hZ.stronglyAdapted t).measurable (measurableSet_singleton 0)
    have hQ0 : Q {ω | Z t ω = 0} = 0 := by
      rw [hZ.measure_eq t _ hAmeas]
      have hcongr : Set.EqOn (fun ω ↦ ENNReal.ofReal (Z t ω)) (fun _ ↦ 0) {ω | Z t ω = 0} := by
        intro ω hω
        change ENNReal.ofReal (Z t ω) = 0
        rw [show Z t ω = 0 from hω]
        simp
      rw [setLIntegral_congr_fun ((𝓕.le t) _ hAmeas) hcongr]
      simp
    exact hPQ t _ hAmeas hQ0
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hDc.to_subtype
  have hDpos_ae : ∀ᵐ ω ∂P, ∀ q : D, 0 < Z q.1 ω := by
    rw [ae_all_iff]
    intro q
    have hne_ae : ∀ᵐ ω ∂P, Z q.1 ω ≠ 0 := by
      rw [ae_iff]
      simpa using hPZ0 q.1
    filter_upwards [hZ.nonneg q.1, hne_ae] with ω hnonneg hne
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hZsuper : Supermartingale Z 𝓕 P := (martingale_of_isLocalDensity hZ).supermartingale
  have habs : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      debut {p : ℝ≥0 × Ω | min (Z p.1 p.2) (Function.leftLim (fun s ↦ Z s p.2) p.1) = 0} ω ≤ t →
        Z t ω = 0 :=
    supermartingale_ae_eq_zero_of_debut_le hZsuper (Eventually.of_forall hZrc) hZ.nonneg
  filter_upwards [hDpos_ae, habs] with ω hDpos habsω
  have hnonneg : ∀ t : ℝ≥0, 0 ≤ Z t ω :=
    nonneg_of_dense_pos_of_isRightContinuous hDd (hZrc ω) (fun q hq => hDpos ⟨q, hq⟩)
  intro t
  by_contra hnot
  have hzero : Z t ω = 0 := le_antisymm (le_of_not_gt hnot) (hnonneg t)
  have hleft : 0 ≤ Function.leftLim (fun s ↦ Z s ω) t := leftLim_nonneg hnonneg t
  have hmin : min (Z t ω) (Function.leftLim (fun s ↦ Z s ω) t) = 0 := by
    rw [hzero]
    exact min_eq_left hleft
  have hdebut : debut {p : ℝ≥0 × Ω | min (Z p.1 p.2)
      (Function.leftLim (fun s ↦ Z s p.2) p.1) = 0} ω ≤ t := by
    unfold debut
    exact sInf_le ⟨t, hmin, rfl⟩
  obtain ⟨q, hqD, hqgt⟩ := hDd.exists_mem_open isOpen_Ioi
    ⟨t + 1, lt_add_of_pos_right t zero_lt_one⟩
  have hzero_q : Z q ω = 0 :=
    habsω q (le_trans hdebut (WithTop.coe_le_coe.2 (le_of_lt hqgt)))
  exact (ne_of_gt (hDpos ⟨q, hqD⟩)) hzero_q

end Helpers

section LocalMartingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}

set_option linter.unusedSectionVars false in
/-- [kallenberg2021], Lemma 19.18 (v), with no condition on the filtration: the paths of `Z` and `X`
are right-continuous for every `ω`. Here `Q` need not be absolutely continuous with respect to `P`
on the whole σ-field. -/
theorem isLocalMartingale_of_isLocalMartingale_mul_of_isRightContinuous (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZrc : ∀ ω, IsRightContinuous fun t ↦ Z t ω) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hXrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    (hXZ : IsLocalMartingale 𝓕 P fun t ω ↦ X t ω * Z t ω) : IsLocalMartingale 𝓕 Q X := by
  classical
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω * Z t ω
  have hN_strong : StronglyAdapted 𝓕 N :=
    fun t ↦ ((hX t).stronglyMeasurable).mul (hZ.stronglyAdapted t)
  obtain ⟨τ, hτ, hmart⟩ := hXZ.exists_localizing
  -- Sets `A n = {|X 0| ≤ n}` and times `σ n = τ n` on `A n`, `0` outside.
  let A : ℕ → Set Ω := fun n ↦ {ω | |X 0 ω| ≤ (n : ℝ)}
  have hA_meas (n : ℕ) : MeasurableSet[𝓕 0] (A n) :=
    (continuous_abs.measurable.comp (hX 0)) measurableSet_Iic
  have hA_mono (n : ℕ) : A n ⊆ A (n + 1) := by
    intro ω hω
    change |X 0 ω| ≤ (n : ℝ) at hω
    change |X 0 ω| ≤ ((n + 1 : ℕ) : ℝ)
    exact le_trans hω (Nat.cast_le.2 (Nat.le_succ n))
  have hA_event (ω : Ω) : ∀ᶠ n in atTop, ω ∈ A n := by
    obtain ⟨N0, hN0⟩ := exists_nat_ge |X 0 ω|
    filter_upwards [eventually_ge_atTop N0] with n hn
    exact le_trans hN0 (Nat.cast_le.2 hn)
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ if ω ∈ A n then τ n ω else 0
  have hσ_stop (n : ℕ) : IsStoppingTime 𝓕 (σ n) := by
    intro t
    have hset : {ω | σ n ω ≤ (t : WithTop ℝ≥0)} =
        (A n ∩ {ω | τ n ω ≤ (t : WithTop ℝ≥0)}) ∪ (A n)ᶜ := by
      ext ω
      by_cases hω : ω ∈ A n
      · simp only [σ, hω, ite_true, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        simp [hω]
      · simp only [σ, hω, Set.mem_union, Set.mem_inter_iff]
        simp [hω]
        exact WithTop.coe_le_coe.2 (zero_le : (0 : ℝ≥0) ≤ t)
    rw [hset]
    exact ((((𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)) _ (hA_meas n)).inter ((hτ.isStoppingTime n) t))).union
      (((𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)) _ (hA_meas n)).compl)
  -- For each `n`, the martingale property for `Q` of `(X - X_0)^{σ n}`.
  have hσ_mart (n : ℕ) :
      Martingale (fun t ω ↦ stoppedProcess X (σ n) t ω - X 0 ω) 𝓕 Q := by
    let ξ : Ω → ℝ := (A n).indicator (fun _ => (1 : ℝ))
    let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ ξ ω * (X t ω - X 0 ω)
    have hξ_meas : Measurable[𝓕 0] ξ := measurable_const.indicator (hA_meas n)
    have hW_ad : Adapted 𝓕 W := by
      intro t
      have hξt : Measurable[𝓕 t] ξ := hξ_meas.mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
      have hX0t : Measurable[𝓕 t] (X 0) := (hX 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
      exact hξt.mul ((hX t).sub hX0t)
    have hW_rc : ∀ ω, IsRightContinuous fun t ↦ W t ω := by
      intro ω
      have h1 : IsRightContinuous fun t ↦ X t ω - X 0 ω :=
        (hXrc ω).sub IsRightContinuous.const
      simpa only [W] using (IsRightContinuous.const (c := ξ ω)).continuous_comp₂ h1 continuous_mul
    let M1 : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess N (τ n) t ω - N 0 ω
    let M2 : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess Z (τ n) t ω - Z 0 ω
    have hM1_mart : Martingale M1 𝓕 P := hmart n
    have hZstop_mart : Martingale (stoppedProcess Z (τ n)) 𝓕 P := by
      have hiff := martingale_stoppedProcess_iff_of_isLocalDensity (hZ := hZ) (hZrc := hZrc)
        (X := fun _ _ ↦ (1 : ℝ)) (hX := fun _ => measurable_const)
        (hXrc := fun _ => IsRightContinuous.const) (τ := τ n) (hτ.isStoppingTime n)
      have hQ1 : Martingale (stoppedProcess (fun _ : ℝ≥0 => fun _ : Ω => (1 : ℝ)) (τ n)) 𝓕 Q := by
        simpa using martingale_const 𝓕 Q (1 : ℝ)
      simpa [one_mul] using hiff.mp hQ1
    have hZ0_mart : Martingale (fun t ω ↦ Z 0 ω) 𝓕 P := by
      refine ⟨fun t ↦ (hZ.stronglyAdapted 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)), fun i j _ => ?_⟩
      have hEq : P[Z 0 | 𝓕 i] = Z 0 := condExp_of_stronglyMeasurable (𝓕.le i)
        ((hZ.stronglyAdapted 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ i))) (hZ.integrable 0).1
      rw [hEq]
    have hM2_mart : Martingale M2 𝓕 P := hZstop_mart.sub hZ0_mart
    let ξ2 : Ω → ℝ := (A n).indicator (fun ω => X 0 ω)
    have hξ2_meas : Measurable[𝓕 0] ξ2 := (hX 0).indicator (hA_meas n)
    have hξ2_bound : ∀ᵐ ω ∂P, |ξ2 ω| ≤ (n : ℝ) := by
      refine Eventually.of_forall fun ω => ?_
      by_cases hω : ω ∈ A n
      · rw [show ξ2 ω = X 0 ω by simp [ξ2, hω]]
        exact hω
      · rw [show ξ2 ω = 0 by simp [ξ2, hω]]
        simp only [abs_zero]
        exact Nat.cast_nonneg n
    let P1 : ℝ≥0 → Ω → ℝ := fun t ω ↦ ξ ω * M1 t ω
    let P2 : ℝ≥0 → Ω → ℝ := fun t ω ↦ ξ2 ω * M2 t ω
    have hP1_mart : Martingale P1 𝓕 P :=
      Kallenberg.Internal.StochasticCalculus.martingale_mul_initial_of_bounded (hmart n) hξ_meas (C := 1)
        (Eventually.of_forall fun ω => by
          by_cases hω : ω ∈ A n <;> simp [ξ, hω])
    have hP2_mart : Martingale P2 𝓕 P :=
      Kallenberg.Internal.StochasticCalculus.martingale_mul_initial_of_bounded hM2_mart hξ2_meas hξ2_bound
    have hEq1 : stoppedProcess (fun t ω ↦ W t ω * Z t ω) (τ n) =
        fun t ω ↦ P1 t ω - P2 t ω := by
      funext t ω
      simp only [stoppedProcess, W, P1, P2, M1, M2, N, ξ, ξ2]
      by_cases hω : ω ∈ A n
      · simp only [Set.indicator_of_mem hω, one_mul]
        ring
      · simp only [Set.indicator_of_notMem hω, zero_mul, zero_sub]
        ring
    have hWZ_mart : Martingale (stoppedProcess (fun t ω ↦ W t ω * Z t ω) (τ n)) 𝓕 P := by
      rw [hEq1]
      exact hP1_mart.sub hP2_mart
    have hWQ_mart : Martingale (stoppedProcess W (τ n)) 𝓕 Q :=
      (martingale_stoppedProcess_iff_of_isLocalDensity (hZ := hZ) (hZrc := hZrc)
        (X := W) (hX := hW_ad) (hXrc := hW_rc) (τ := τ n) (hτ.isStoppingTime n)).mpr hWZ_mart
    have hEq2 : stoppedProcess W (τ n) =
        fun t ω ↦ stoppedProcess X (σ n) t ω - X 0 ω := by
      funext t ω
      simp only [stoppedProcess, W, σ]
      by_cases hω : ω ∈ A n
      · simp only [ξ, hω, ite_true, Set.indicator_of_mem hω, one_mul]
      · simp only [ξ, hω, ite_false, Set.indicator_of_notMem hω, zero_mul]
        rw [show min (t : WithTop ℝ≥0) (0 : WithTop ℝ≥0) = 0 by
          exact min_eq_right (WithTop.coe_le_coe.2 (zero_le : (0 : ℝ≥0) ≤ t))]
        simp
    rw [hEq2] at hWQ_mart
    exact hWQ_mart
  -- Step 3: `σ n` is a localizing sequence for `Q`.
  have hτlt_Q (n : ℕ) : Q {ω | τ (n + 1) ω < τ n ω} = 0 := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    have hsub : {ω | τ (n + 1) ω < τ n ω} ⊆
        ⋃ q ∈ D, ({ω | τ (n + 1) ω ≤ (q : WithTop ℝ≥0)} ∩ {ω | (q : WithTop ℝ≥0) < τ n ω}) := by
      intro ω hω
      obtain ⟨q, hqD, hq1, hq2⟩ := exists_dense_le_lt (σ := fun ω' ↦ τ (n + 1) ω') (τ := fun ω' ↦ τ n ω') hDd hω
      exact Set.mem_biUnion hqD ⟨hq1, hq2⟩
    have hQnull : Q (⋃ q ∈ D, ({ω | τ (n + 1) ω ≤ (q : WithTop ℝ≥0)} ∩ {ω | (q : WithTop ℝ≥0) < τ n ω})) = 0 := by
      rw [measure_biUnion_null_iff hDc]
      intro q _
      have hAmeas₁ : MeasurableSet[𝓕 q] {ω | τ (n + 1) ω ≤ (q : WithTop ℝ≥0)} :=
        (hτ.isStoppingTime (n + 1)).measurableSet_le q
      have hAmeas₂ : MeasurableSet[𝓕 q] {ω | (q : WithTop ℝ≥0) < τ n ω} := by
        have hcompl : {ω | (q : WithTop ℝ≥0) < τ n ω} = {ω | τ n ω ≤ (q : WithTop ℝ≥0)}ᶜ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
        rw [hcompl]
        exact ((hτ.isStoppingTime n).measurableSet_le q).compl
      have hAmeas : MeasurableSet[𝓕 q]
          ({ω | τ (n + 1) ω ≤ (q : WithTop ℝ≥0)} ∩ {ω | (q : WithTop ℝ≥0) < τ n ω}) :=
        hAmeas₁.inter hAmeas₂
      have hP0 : P ({ω | τ (n + 1) ω ≤ (q : WithTop ℝ≥0)} ∩ {ω | (q : WithTop ℝ≥0) < τ n ω}) = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp hτ.mono)
        intro ω hmem hmono
        have h1 : τ n ω ≤ τ (n + 1) ω := hmono (Nat.le_succ n)
        exact (not_lt_of_ge (le_trans h1 hmem.1)) hmem.2
      exact hZ.absolutelyContinuous_on hAmeas hP0
    exact measure_mono_null hsub hQnull
  have hσ_mono : ∀ᵐ ω ∂Q, Monotone fun n : ℕ => σ n ω := by
    have hσlt_Q (n : ℕ) : Q {ω | σ (n + 1) ω < σ n ω} = 0 := by
      refine measure_mono_null ?_ (hτlt_Q n)
      intro ω hω
      change σ (n + 1) ω < σ n ω at hω
      have hωA : ω ∈ A n := by
        by_contra hnot
        have hzero : σ n ω = 0 := by simp [σ, hnot]
        rw [hzero] at hω
        exact absurd hω (not_lt_of_ge (zero_le : (0 : WithTop ℝ≥0) ≤ σ (n + 1) ω))
      have hAnext : ω ∈ A (n + 1) := hA_mono n hωA
      have hn1 : σ n ω = τ n ω := by simp [σ, hωA]
      have hn2 : σ (n + 1) ω = τ (n + 1) ω := by simp [σ, hAnext]
      rw [hn1, hn2] at hω
      exact hω
    have hgood : ∀ᵐ ω ∂Q, ∀ n : ℕ, σ n ω ≤ σ (n + 1) ω := by
      rw [ae_all_iff]
      intro n
      rw [ae_iff]
      simpa only [not_le] using hσlt_Q n
    filter_upwards [hgood] with ω hω
    exact monotone_nat_of_le_succ hω
  have hσ_tendsto : ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ => σ n ω) atTop (𝓝 ⊤) := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    let Mbad : Set Ω := {ω | ¬ Monotone fun n : ℕ => τ n ω}
    have hMbad_Q : Q Mbad = 0 := by
      have hUnion : Q (⋃ n : ℕ, {ω | τ (n + 1) ω < τ n ω}) = 0 :=
        measure_iUnion_null hτlt_Q
      refine measure_mono_null ?_ hUnion
      intro ω hω
      by_contra hnot
      have hle : ∀ n : ℕ, τ n ω ≤ τ (n + 1) ω := by
        intro n
        by_contra hlt
        push Not at hlt
        exact hnot (Set.mem_iUnion.2 ⟨n, hlt⟩)
      exact hω (monotone_nat_of_le_succ hle)
    have hS_null (k : ℕ) : Q (⋂ n : ℕ, {ω | τ n ω ≤ (k : WithTop ℝ≥0)}) = 0 := by
      have hS_meas : MeasurableSet[𝓕 (k : ℝ≥0)]
          (⋂ n : ℕ, {ω | τ n ω ≤ (k : WithTop ℝ≥0)}) :=
        MeasurableSet.iInter fun n => (hτ.isStoppingTime n).measurableSet_le (k : ℝ≥0)
      have hP0 : P (⋂ n : ℕ, {ω | τ n ω ≤ (k : WithTop ℝ≥0)}) = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp hτ.tendsto_top)
        intro ω hω hTend
        have hev : ∀ᶠ n : ℕ in atTop, (k : WithTop ℝ≥0) < τ n ω :=
          (WithTop.tendsto_nhds_top_iff (fun n : ℕ => τ n ω)).1 hTend (k : ℝ≥0)
        obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hev
        exact not_lt_of_ge (Set.mem_iInter.1 hω N0) (hN0 N0 le_rfl)
      exact hZ.absolutelyContinuous_on hS_meas hP0
    have hsub : {ω | ¬ Tendsto (fun n : ℕ => τ n ω) atTop (𝓝 ⊤)} ⊆
        Mbad ∪ ⋃ k : ℕ, ⋂ n : ℕ, {ω | τ n ω ≤ (k : WithTop ℝ≥0)} := by
      intro ω hω
      change ¬ Tendsto (fun n : ℕ => τ n ω) atTop (𝓝 ⊤) at hω
      by_cases hmono : Monotone fun n : ℕ => τ n ω
      · right
        have hnot : ¬ Tendsto (fun n : ℕ => τ n ω) atTop (𝓝 ⊤) := hω
        rw [WithTop.tendsto_nhds_top_iff] at hnot
        push Not at hnot
        obtain ⟨t, ht⟩ := hnot
        have hfreq : ∃ᶠ n in atTop, τ n ω ≤ (t : WithTop ℝ≥0) := ht
        rw [Filter.frequently_atTop] at hfreq
        have hall : ∀ n, τ n ω ≤ (t : WithTop ℝ≥0) := by
          intro n
          obtain ⟨m, hnm, hm⟩ := hfreq n
          exact le_trans (hmono hnm) hm
        obtain ⟨k, hk⟩ := exists_nat_ge t
        refine Set.mem_iUnion.2 ⟨k, Set.mem_iInter.2 fun n => ?_⟩
        exact le_trans (hall n) (WithTop.coe_le_coe.2 hk)
      · exact Or.inl hmono
    have hbad_Q : Q {ω | ¬ Tendsto (fun n : ℕ => τ n ω) atTop (𝓝 ⊤)} = 0 :=
      measure_mono_null hsub (measure_union_null hMbad_Q (measure_iUnion_null hS_null))
    have hτ_good : ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ => τ n ω) atTop (𝓝 ⊤) :=
      ae_iff.mpr hbad_Q
    have hσ_event (ω : Ω) : ∀ᶠ n in atTop, σ n ω = τ n ω := by
      filter_upwards [hA_event ω] with n hn
      simp only [σ, hn, ite_true]
    filter_upwards [hτ_good] with ω hω
    exact (tendsto_congr' (hσ_event ω)).mpr hω
  have hσ_loc : IsLocalizingSequence 𝓕 σ Q :=
    { isStoppingTime := hσ_stop, tendsto_top := hσ_tendsto, mono := hσ_mono }
  exact ⟨fun t ↦ (hX t).stronglyMeasurable, σ, hσ_loc, hσ_mart⟩

set_option linter.unusedSectionVars false in
/-- [kallenberg2021], Lemma 19.18 (v), for a filtration complete for `P`: let the paths of `Z` and
of the adapted process `X` be right-continuous, almost surely for `P`. If `X Z` is a local
martingale for `P`, then `X` is a local martingale for `Q`. The converse can fail: see
`exists_isLocalMartingale_not_isLocalMartingale_mul`. The variable `X_0` need not be integrable. -/
theorem isLocalMartingale_of_isLocalMartingale_mul_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) (hXZ : IsLocalMartingale 𝓕 P fun t ω ↦ X t ω * Z t ω) :
    IsLocalMartingale 𝓕 Q X := by
  obtain ⟨hQP, -⟩ := absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity h𝓕 hZ
  obtain ⟨⟨Z', hZ'_ad, hZ'_rc, hZZ'⟩, -⟩ :=
    exists_isRightContinuous_indistinguishable h𝓕 (fun t ↦ (hZ.stronglyAdapted t).measurable) hZrc
  obtain ⟨⟨X', hX'_ad, hX'_rc, hXX'⟩, -⟩ :=
    exists_isRightContinuous_indistinguishable h𝓕 hX hXrc
  have hZ'loc : IsLocalDensity 𝓕 P Q Z' := by
    refine ⟨fun t ↦ (hZ'_ad t).stronglyMeasurable, ?_, ?_⟩
    · intro t
      filter_upwards [hZ.nonneg t, hZZ'.ae_eq_eval t] with ω hω hEq
      rw [← hEq]
      exact hω
    · intro t A hA
      rw [hZ.measure_eq t A hA]
      exact setLIntegral_congr_fun_ae ((𝓕.le t) A hA)
        ((hZZ'.ae_eq_eval t).mono fun ω hEq _ ↦ by rw [hEq])
  have h_indist : Indistinguishable P (fun t ω ↦ X t ω * Z t ω) (fun t ω ↦ X' t ω * Z' t ω) := by
    filter_upwards [hXX', hZZ'] with ω h1 h2 t
    rw [h1 t, h2 t]
  have hXZ' : IsLocalMartingale 𝓕 P fun t ω ↦ X' t ω * Z' t ω :=
    Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.congr_indistinguishable h𝓕 hXZ h_indist
  have hX'loc : IsLocalMartingale 𝓕 Q X' :=
    isLocalMartingale_of_isLocalMartingale_mul_of_isRightContinuous hZ'loc hZ'_rc hX'_ad hX'_rc hXZ'
  exact isLocalMartingale_of_indistinguishable_of_isCompleteFor h𝓕 hQP hX'loc hXX'.symm hX hXrc

set_option linter.unusedSectionVars false in
/-- [kallenberg2021], Lemma 19.18 (v), the equivalence of the book, under the further hypothesis
that `P ≪ Q` on every `𝓕 t`. The filtration is complete for `P`, and the paths are right-continuous
almost surely for `P`. -/
theorem isLocalMartingale_iff_isLocalMartingale_mul_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hPQ : ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A → Q A = 0 → P A = 0) (hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    IsLocalMartingale 𝓕 Q X ↔ IsLocalMartingale 𝓕 P fun t ω ↦ X t ω * Z t ω := by
  constructor
  · intro hXlm
    classical
    obtain ⟨hQP, -⟩ := absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity h𝓕 hZ
    obtain ⟨⟨Z', hZ'_ad, hZ'_rc, hZZ'⟩, -⟩ :=
      exists_isRightContinuous_indistinguishable h𝓕 (fun t ↦ (hZ.stronglyAdapted t).measurable) hZrc
    obtain ⟨⟨X', hX'_ad, hX'_rc, hXX'⟩, -⟩ :=
      exists_isRightContinuous_indistinguishable h𝓕 hX hXrc
    have hZ'loc : IsLocalDensity 𝓕 P Q Z' := by
      refine ⟨fun t ↦ (hZ'_ad t).stronglyMeasurable, ?_, ?_⟩
      · intro t
        filter_upwards [hZ.nonneg t, hZZ'.ae_eq_eval t] with ω hω hEq
        rw [← hEq]
        exact hω
      · intro t A hA
        rw [hZ.measure_eq t A hA]
        exact setLIntegral_congr_fun_ae ((𝓕.le t) A hA)
          ((hZZ'.ae_eq_eval t).mono fun ω hEq _ ↦ by rw [hEq])
    have hX'lm : IsLocalMartingale 𝓕 Q X' :=
      isLocalMartingale_of_indistinguishable_of_isCompleteFor h𝓕 hQP hXlm hXX' hX'_ad
        (Eventually.of_forall hX'_rc)
    have hZ'pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < Z' t ω :=
      ae_forall_pos_of_isLocalDensity_of_isRightContinuous hZ'loc hPQ hZ'_rc
    let B0 : Set Ω := {ω | ¬ ∀ t : ℝ≥0, 0 < Z' t ω}
    have hP_B0 : P B0 = 0 := ae_iff.mp hZ'pos
    have hB0_ae : ∀ᵐ ω ∂P, ω ∉ B0 := by
      rw [ae_iff]
      simpa using hP_B0
    have hB0_meas : MeasurableSet[𝓕 0] B0 := h𝓕.measurableSet_of_null 0 B0 hP_B0
    have hB0Q : Q B0 = 0 := hQP hP_B0
    have hB0Q_ae : ∀ᵐ ω ∂Q, ω ∉ B0 := by
      rw [ae_iff]
      simpa using hB0Q
    have hB0_good : ∀ ω, ω ∉ B0 → ∀ t : ℝ≥0, 0 < Z' t ω := by
      intro ω hω t
      have hnot : ¬ ¬ (∀ s : ℝ≥0, 0 < Z' s ω) := by
        simpa only [B0, Set.mem_ofPred_eq] using hω
      exact (not_not.mp hnot) t
    let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ B0 then 0 else (Z' t ω)⁻¹
    have hWrc : ∀ ω, IsRightContinuous fun t ↦ W t ω := by
      intro ω
      by_cases hω : ω ∈ B0
      · have hconst : (fun t ↦ W t ω) = fun _ ↦ (0 : ℝ) := by
          funext t
          simp [W, hω]
        rw [hconst]
        exact IsRightContinuous.const
      · have hpos := hB0_good ω hω
        have hinv : (fun t ↦ W t ω) = fun t ↦ (Z' t ω)⁻¹ := by
          funext t
          simp [W, hω]
        rw [hinv]
        simpa only [Pi.inv_def] using (hZ'_rc ω).inv₀ (fun t ↦ ne_of_gt (hpos t))
    have hW_strong : StronglyAdapted 𝓕 W := by
      intro t
      have hB0t : MeasurableSet[𝓕 t] B0 := (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)) B0 hB0_meas
      have hinv : Measurable[𝓕 t] (fun ω ↦ (Z' t ω)⁻¹) := (hZ'_ad t).inv
      have hpiece : Measurable[𝓕 t] (B0.piecewise (fun _ ↦ (0 : ℝ)) (fun ω ↦ (Z' t ω)⁻¹)) :=
        Measurable.piecewise hB0t measurable_const hinv
      have hEq : B0.piecewise (fun _ ↦ (0 : ℝ)) (fun ω ↦ (Z' t ω)⁻¹) = W t := by
        funext ω
        simp [W, Set.piecewise]
      rw [hEq] at hpiece
      exact hpiece.stronglyMeasurable
    have hW_nonneg : ∀ t : ℝ≥0, ∀ᵐ ω ∂Q, 0 ≤ W t ω := by
      intro t
      refine Eventually.of_forall fun ω => ?_
      by_cases hω : ω ∈ B0
      · simp [W, hω]
      · have hpos := hB0_good ω hω t
        have hnonneg : 0 ≤ (Z' t ω)⁻¹ := inv_nonneg.mpr (le_of_lt hpos)
        simpa [W, hω] using hnonneg
    have hPZ0' : ∀ t : ℝ≥0, P {ω | Z' t ω = 0} = 0 := by
      intro t
      have hAmeas : MeasurableSet[𝓕 t] {ω | Z' t ω = 0} :=
        (hZ'loc.stronglyAdapted t).measurable (measurableSet_singleton 0)
      have hQ0 : Q {ω | Z' t ω = 0} = 0 := by
        rw [hZ'loc.measure_eq t _ hAmeas]
        have hcongr : Set.EqOn (fun ω ↦ ENNReal.ofReal (Z' t ω)) (fun _ ↦ 0) {ω | Z' t ω = 0} := by
          intro ω hω
          change ENNReal.ofReal (Z' t ω) = 0
          rw [show Z' t ω = 0 from hω]
          simp
        rw [setLIntegral_congr_fun ((𝓕.le t) _ hAmeas) hcongr]
        simp
      exact hPQ t _ hAmeas hQ0
    have hWloc : IsLocalDensity 𝓕 Q P W := by
      refine ⟨hW_strong, hW_nonneg, ?_⟩
      intro t A hA
      have hW_ae : W t =ᵐ[Q] fun ω ↦ (Z' t ω)⁻¹ := by
        filter_upwards [hB0Q_ae] with ω hω
        simp [W, hω]
      have hLHS : ∫⁻ ω in A, ENNReal.ofReal (W t ω) ∂Q =
          ∫⁻ ω in A, ENNReal.ofReal ((Z' t ω)⁻¹) ∂Q := by
        refine setLIntegral_congr_fun_ae ((𝓕.le t) A hA) ?_
        filter_upwards [hW_ae] with ω hω _
        rw [hω]
      have hprod_one : ∀ᵐ ω ∂P,
          ENNReal.ofReal ((Z' t ω)⁻¹) * ENNReal.ofReal (Z' t ω) = 1 := by
        have hne_ae : ∀ᵐ ω ∂P, Z' t ω ≠ 0 := by
          rw [ae_iff]
          simpa using hPZ0' t
        filter_upwards [hZ'loc.nonneg t, hne_ae] with ω hnonneg hne
        have hpos : 0 < Z' t ω := lt_of_le_of_ne hnonneg (Ne.symm hne)
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hpos)),
          inv_mul_cancel₀ (ne_of_gt hpos)]
        simp
      let Y0 : Ω → ℝ≥0∞ := A.indicator fun ω ↦ ENNReal.ofReal ((Z' t ω)⁻¹)
      have hY0 : Measurable[𝓕 t] Y0 :=
        ((hZ'_ad t).inv.ennreal_ofReal).indicator hA
      have hYint : ∫⁻ ω, Y0 ω ∂Q = ∫⁻ ω in A, ENNReal.ofReal ((Z' t ω)⁻¹) ∂Q :=
        lintegral_indicator ((𝓕.le t) A hA) _
      have hYmul : (fun ω ↦ Y0 ω * ENNReal.ofReal (Z' t ω)) =
          A.indicator (fun ω ↦ ENNReal.ofReal ((Z' t ω)⁻¹) * ENNReal.ofReal (Z' t ω)) := by
        funext ω
        by_cases hω : ω ∈ A <;> simp [Y0, hω]
      have hRHS : ∫⁻ ω, Y0 ω * ENNReal.ofReal (Z' t ω) ∂P = P A := by
        rw [hYmul, lintegral_indicator ((𝓕.le t) A hA)]
        calc
          ∫⁻ ω in A, ENNReal.ofReal ((Z' t ω)⁻¹) * ENNReal.ofReal (Z' t ω) ∂P
              = ∫⁻ ω in A, (1 : ℝ≥0∞) ∂P := by
                refine setLIntegral_congr_fun_ae ((𝓕.le t) A hA) ?_
                filter_upwards [hprod_one] with ω hω _
                exact hω
          _ = P A := setLIntegral_one A
      have hstep := lintegral_eq_lintegral_mul_of_isLocalDensity hZ'loc t hY0
      rw [hLHS, ← hYint, hstep, hRHS]
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ X' t ω * Z' t ω
    have hY_ad : Adapted 𝓕 Y := fun t ↦ (hX'_ad t).mul (hZ'_ad t)
    have hYrc : ∀ ω, IsRightContinuous fun t ↦ Y t ω := by
      intro ω
      exact (hX'_rc ω).continuous_comp₂ (hZ'_rc ω) continuous_mul
    let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ X' t ω * Z' t ω * W t ω
    have hN_ad : Adapted 𝓕 N :=
      fun t ↦ ((hX'_ad t).mul (hZ'_ad t)).mul (hW_strong t).measurable
    have hN_rc : ∀ ω, IsRightContinuous fun t ↦ N t ω := by
      intro ω
      exact ((hX'_rc ω).continuous_comp₂ (hZ'_rc ω) continuous_mul).continuous_comp₂
        (hWrc ω) continuous_mul
    have h_ind : Indistinguishable P X' N := by
      filter_upwards [hB0_ae] with ω hω t
      have hpos := hB0_good ω hω t
      have hWval : W t ω = (Z' t ω)⁻¹ := by simp [W, hω]
      simp only [N]
      rw [hWval, mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one]
    have hN_lm : IsLocalMartingale 𝓕 Q N :=
      isLocalMartingale_of_indistinguishable_of_isCompleteFor h𝓕 hQP hX'lm h_ind hN_ad
        (Eventually.of_forall hN_rc)
    have hYZ_lm : IsLocalMartingale 𝓕 P Y :=
      isLocalMartingale_of_isLocalMartingale_mul_of_isRightContinuous (P := Q) (Q := P) (Z := W)
        hWloc hWrc hY_ad hYrc hN_lm
    have h_indXZ : Indistinguishable P (fun t ω ↦ X t ω * Z t ω) Y := by
      filter_upwards [hXX', hZZ'] with ω h1 h2 t
      simp only [Y]
      rw [h1 t, h2 t]
    exact Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.congr_indistinguishable h𝓕 hYZ_lm h_indXZ.symm
  · intro hXZlm
    exact isLocalMartingale_of_isLocalMartingale_mul_of_isLocalDensity h𝓕 hZ hZrc hX hXrc hXZlm

end LocalMartingale

end Kallenberg.Internal.BrownianCalculus
