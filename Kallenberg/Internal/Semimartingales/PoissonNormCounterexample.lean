/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.CompensatedPoissonBracket
public import Kallenberg.Internal.Semimartingales.PoissonQuadraticVariation
public import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales
public import Kallenberg.Internal.Semimartingales.StoppedCovariation
public import Kallenberg.Internal.Feller.PseudoPoissonExistence
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Internal.Brownian.FutureIncrements
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Independence.Integration
public import Kallenberg.Internal.BrownianCalculus.StoppedProcess
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.StoppedPaths

/-! # No norm comparison for p < 1, by a Poisson process

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.NormComparison`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### General helpers -/

/-- Almost everywhere measurability persists under completion. -/
private lemma aemeasurable_completion {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {f : Ω → β} (hf : AEMeasurable f P) :
    @AEMeasurable (NullMeasurableSpace Ω P) β _ NullMeasurableSpace.instMeasurableSpace f
      P.completion := by
  obtain ⟨g, hg, hfg⟩ := hf
  exact ⟨g, hg.nullMeasurable.measurable', hfg⟩

/-- Mapping an almost everywhere measurable function commutes with completion. -/
private lemma map_completion {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) {f : Ω → β} (hf : AEMeasurable f P) :
    @Measure.map (NullMeasurableSpace Ω P) β NullMeasurableSpace.instMeasurableSpace _ f
      P.completion = P.map f := by
  have hf' := aemeasurable_completion hf
  refine Measure.ext fun s hs ↦ ?_
  rw [@Measure.map_apply_of_aemeasurable (NullMeasurableSpace Ω P) β
      NullMeasurableSpace.instMeasurableSpace _ P.completion f hf' s hs,
    Measure.map_apply_of_aemeasurable hf hs]
  rfl

/-- If `Y n` is independent of the event `B` for every `n`, and `Y n → Z` almost surely, then `Z` is
independent of `B`. -/
private theorem measure_inter_of_tendsto_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Y : ℕ → Ω → E} {Z : Ω → E} (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Z ω))) {B : Set Ω}
    (hind : ∀ n C, MeasurableSet C → P (Y n ⁻¹' C ∩ B) = P (Y n ⁻¹' C) * P B)
    {C : Set E} (hC : MeasurableSet C) : P (Z ⁻¹' C ∩ B) = P (Z ⁻¹' C) * P B := by
  have hn (n : ℕ) : (P.restrict B).map (Y n) = P B • P.map (Y n) := by
    ext D hD
    rw [Measure.map_apply (hY n) hD, Measure.restrict_apply (hY n hD), Measure.smul_apply,
      Measure.map_apply (hY n) hD, hind n D hD, smul_eq_mul, mul_comm]
  have hfin : IsFiniteMeasure (P B • P.map Z) := Measure.smul_finite _ (measure_ne_top P B)
  have key : (P.restrict B).map Z = P B • P.map Z := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    have hconv (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Z ω))) :
        Tendsto (fun n ↦ ∫ ω, f (Y n ω) ∂μ) atTop (𝓝 (∫ ω, f (Z ω) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun n ↦ (f.continuous.measurable.comp (hY n)).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _) ?_
      filter_upwards [hμ] with ω hω using (f.continuous.tendsto _).comp hω
    have h1 := hconv (P.restrict B) (ae_restrict_of_ae hlim)
    have h2 := (hconv P hlim).const_mul (P B).toReal
    have h3 (n : ℕ) : ∫ ω, f (Y n ω) ∂(P.restrict B) = (P B).toReal * ∫ ω, f (Y n ω) ∂P := by
      rw [← integral_map (hY n).aemeasurable f.continuous.aestronglyMeasurable, hn n, integral_smul_measure,
        integral_map (hY n).aemeasurable f.continuous.aestronglyMeasurable, smul_eq_mul]
    simp only [h3] at h1
    rw [integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable, integral_smul_measure,
      integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable, smul_eq_mul]
    exact tendsto_nhds_unique h1 h2
  have h := congrArg (fun μ : Measure E ↦ μ C) key
  simp only [Measure.smul_apply, smul_eq_mul] at h
  rwa [Measure.map_apply hZ hC, Measure.restrict_apply (hZ hC), Measure.map_apply hZ hC, mul_comm] at h

/-- Independent future increments pass from a filtration to its right-continuation when the paths
are almost surely right-continuous. -/
private theorem hasIndepFutureIncrements_rightCont {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {𝓗 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) (h : HasIndepFutureIncrements X 𝓗 P) :
    HasIndepFutureIncrements X 𝓗.rightCont P := by
  obtain ⟨had, hinc⟩ := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.1 h
  have hm (t : ℝ≥0) : Measurable (X t) := (had t).mono (𝓗.le t) le_rfl
  refine (Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le).2 ⟨?_, ?_⟩
  · intro t
    exact (had t).mono (𝓗.le_rightCont t) le_rfl
  · intro s t hst
    refine (Indep_iff _ _ _).2 ?_
    rintro _ B ⟨C, hC, rfl⟩ hB
    have hB' (u : ℝ≥0) (hu : s < u) : MeasurableSet[𝓗 u] B := by
      have hle : 𝓗.rightCont s ≤ 𝓗 u := by
        rw [Filtration.rightCont_eq]
        exact iInf₂_le u hu
      exact hle B hB
    obtain ⟨v, -, hv, hv0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
    refine measure_inter_of_tendsto_ae (Y := fun n ω ↦ X (t + v n) ω - X (s + v n) ω)
      (fun n ↦ (hm _).sub (hm _)) ((hm t).sub (hm s)) ?_ (fun n D hD ↦ ?_) hC
    · filter_upwards [hrc] with ω hω
      have h1 (r : ℝ≥0) : Tendsto (fun n ↦ X (r + v n) ω) atTop (𝓝 (X r ω)) := by
        refine (hω r).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · simpa using hv0.const_add r
        · exact Eventually.of_forall fun n ↦ lt_add_of_pos_right r (hv n)
      exact (h1 t).sub (h1 s)
    · exact (Indep_iff _ _ _).1 (hinc (s + v n) (t + v n) (by gcongr)) _ B ⟨D, hD, rfl⟩
        (hB' _ (lt_add_of_pos_right s (hv n)))

/-- Independence from a filtration at time `s` implies independence from its completion at that
time, for the completed probability measure. -/
private theorem indep_completed_right {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {A : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 m} (s : ℝ≥0)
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

/-- For `0 < p < 1` and every constant `c`, there is `λ > 0` with `c λ < λ^p exp(-λ)`. -/
private lemma exists_pos_mul_lt_rpow_mul_exp {p : ℝ} (hp₁ : p < 1) (c : ℝ≥0) :
    ∃ r : ℝ≥0, 0 < r ∧ (c : ℝ) * (r : ℝ) < (r : ℝ) ^ p * Real.exp (-(r : ℝ)) := by
  have hlim₁ : Tendsto (fun x : ℝ => x ^ (p - 1)) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  have hlim₂ : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hneg : Tendsto (fun x : ℝ => -x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun x : ℝ => -x) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ))) := tendsto_id.neg
      simpa using h1.mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto (0 : ℝ)).comp hneg
  have hlim : Tendsto (fun x : ℝ => x ^ (p - 1) * Real.exp (-x)) (𝓝[>] (0 : ℝ)) atTop :=
    hlim₁.atTop_mul_pos zero_lt_one hlim₂
  have hev : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ),
      0 < x ∧ (c : ℝ) < x ^ (p - 1) * Real.exp (-x) := by
    filter_upwards [self_mem_nhdsWithin,
      hlim.eventually (eventually_gt_atTop (c : ℝ))] with x hx hlt
    exact ⟨hx, hlt⟩
  obtain ⟨x, hx0, hxgt⟩ := hev.exists
  let r : ℝ≥0 := Real.toNNReal x
  have hr : (r : ℝ) = x := Real.coe_toNNReal x hx0.le
  have hrpos : 0 < r := by
    rw [← NNReal.coe_pos, hr]
    exact hx0
  refine ⟨r, hrpos, ?_⟩
  have hrx : (0 : ℝ) < (r : ℝ) := by rwa [hr]
  have hp_eq : (r : ℝ) ^ p = (r : ℝ) * (r : ℝ) ^ (p - 1) := by
    have h : p = (1 : ℝ) + (p - 1) := by ring
    calc (r : ℝ) ^ p = (r : ℝ) ^ ((1 : ℝ) + (p - 1)) := by
          conv_lhs => rw [h]
      _ = (r : ℝ) ^ (1 : ℝ) * (r : ℝ) ^ (p - 1) := Real.rpow_add hrx 1 (p - 1)
      _ = (r : ℝ) * (r : ℝ) ^ (p - 1) := by rw [Real.rpow_one]
  calc (c : ℝ) * (r : ℝ) < ((r : ℝ) ^ (p - 1) * Real.exp (-(r : ℝ))) * (r : ℝ) := by
        rw [hr]
        exact mul_lt_mul_of_pos_right hxgt hx0
    _ = (r : ℝ) ^ p * Real.exp (-(r : ℝ)) := by rw [hp_eq]; ring

/-! ### A filtered Poisson counting process -/

/-- For every rate `c`, there exist a probability space with a right-continuous and complete
filtration and a homogeneous Poisson counting process `N` of rate `c`, whose real-valued future
increments are independent of the past. -/
theorem exists_isPoissonCounting_hasIndepFutureIncrements (c : ℝ≥0) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : ℝ≥0 → Ω → ℕ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧
        IsPoissonCounting N c P ∧ HasIndepFutureIncrements (fun t ω ↦ (N t ω : ℝ)) 𝓕 P := by
  obtain ⟨Ω₁, m₁, P₁, N, hP₁, hN⟩ := Kallenberg.Internal.Feller.exists_isPoissonCounting_type c
  let X : ℝ≥0 → Ω₁ → ℝ := fun t ω ↦ (N t ω : ℝ)
  have hXm : ∀ t, Measurable (X t) := fun t =>
    measurable_from_nat.comp (hN.measurable t)
  have hX0 : ∀ᵐ ω ∂P₁, X 0 ω = 0 := by
    filter_upwards [hN.zero_ae] with ω hω
    simp [X, hω]
  have hXind : HasIndepIncrements X P₁ := by
    intro n t ht
    have hnat := (hN.hasIndepIncrements n t ht).comp
      (fun _ : Fin n => (Nat.cast : ℕ → ℝ)) (fun _ => measurable_from_nat)
    refine hnat.congr fun i => ?_
    filter_upwards [hN.monotone_ae] with ω hmono
    change ((N (t i.succ) ω - N (t i.castSucc) ω : ℕ) : ℝ) =
      (N (t i.succ) ω : ℝ) - (N (t i.castSucc) ω : ℝ)
    rw [Nat.cast_sub (hmono (ht (Fin.castSucc_lt_succ (i := i)).le))]
  let 𝓕₀ : Filtration ℝ≥0 m₁ := Filtration.induced X hXm
  have hFuture : HasIndepFutureIncrements X 𝓕₀ P₁ :=
    Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_of_hasIndepIncrements hXm hX0 hXind
  have hrc : ∀ᵐ ω ∂P₁, IsRightContinuous fun t ↦ X t ω := by
    filter_upwards [hN.pureJump_ae] with ω hω
    exact (isCadlag_natCast_of_isPureJumpPath hω).isRightContinuous
  have hFutureRC : HasIndepFutureIncrements X 𝓕₀.rightCont P₁ :=
    hasIndepFutureIncrements_rightCont hrc hFuture
  have hAug := Kallenberg.augmentation_isLeast 𝓕₀ P₁
  have hP : IsProbabilityMeasure P₁.completion := by
    constructor
    exact (@Measure.completion_apply Ω₁ m₁ P₁ Set.univ).trans hP₁.measure_univ
  have hN' : IsPoissonCounting (fun t (ω : NullMeasurableSpace Ω₁ P₁) ↦ N t ω) c P₁.completion := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      exact (hN.measurable t).nullMeasurable.measurable'
    · exact hN.zero_ae
    · exact hN.monotone_ae
    · exact hN.pureJump_ae
    · intro s h
      refine ⟨?_, ?_⟩
      · change @AEMeasurable (NullMeasurableSpace Ω₁ P₁) ℕ
          Nat.instMeasurableSpace NullMeasurableSpace.instMeasurableSpace
          (fun ω : Ω₁ => N (s + h) ω - N s ω) P₁.completion
        exact aemeasurable_completion (hN.hasLaw_increment s h).aemeasurable
      · change @Measure.map (NullMeasurableSpace Ω₁ P₁) ℕ
          NullMeasurableSpace.instMeasurableSpace Nat.instMeasurableSpace
          (fun ω : Ω₁ => N (s + h) ω - N s ω) P₁.completion = poissonMeasure (c * h)
        rw [map_completion P₁ (hN.hasLaw_increment s h).aemeasurable,
          (hN.hasLaw_increment s h).map_eq]
    · intro n t ht
      exact hN.hasIndepIncrements n t ht
  have hFuture' : HasIndepFutureIncrements
      (fun t (ω : NullMeasurableSpace Ω₁ P₁) ↦ (N t ω : ℝ)) (𝓕₀.augmentation P₁) P₁.completion := by
    refine ⟨?_, ?_⟩
    · intro t
      exact (hFutureRC.adapted t).mono
        (P₁.le_completionWithin (𝓕₀.rightCont t) (𝓕₀.rightCont.le t)) le_rfl
    · intro s
      exact indep_completed_right (Ω := Ω₁) (m := m₁) (P := P₁) (𝓗 := 𝓕₀.rightCont) s
        (hFutureRC.indep s)
  exact ⟨NullMeasurableSpace Ω₁ P₁, NullMeasurableSpace.instMeasurableSpace, P₁.completion,
    𝓕₀.augmentation P₁, fun t ω ↦ N t ω, hP, hAug.1.1, hAug.1.2.1, hN', hFuture'⟩

/-! ### Failure of the first norm comparison for `p < 1` -/

/-- [kallenberg2021], before Theorem 20.12: for `0 < p < 1`, the first inequality fails for every
constant. -/
theorem not_exists_lintegral_totalSup_rpow_le_of_lt_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ¬ ∃ c : ℝ≥0, ∀ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P → ∀ M Q : ℝ≥0 → Ω → ℝ,
        IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) → (∀ᵐ ω ∂P, M 0 ω = 0) →
          IsOptionalCovariation 𝓕 P M M Q →
          ∫⁻ ω, totalSup M ω ^ p ∂P ≤ c * ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P := by
  rintro ⟨c, hc⟩
  obtain ⟨r, hrpos, hrgt⟩ := exists_pos_mul_lt_rpow_mul_exp hp₁ c
  obtain ⟨Ω, m, P, 𝓕, N, hP, h𝓕rc, h𝓕comp, hN, hFuture⟩ :=
    exists_isPoissonCounting_hasIndepFutureIncrements r
  have hPinst : IsProbabilityMeasure P := hP
  have h𝓕rcinst : 𝓕.IsRightContinuous := h𝓕rc
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ (N t ω : ℝ) - (r : ℝ) * (t : ℝ)
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)
  let M : ℝ≥0 → Ω → ℝ := stoppedProcess L τ
  let Q : ℝ≥0 → Ω → ℝ := stoppedProcess (fun t ω ↦ (N t ω : ℝ)) τ
  have hM_apply : ∀ (t : ℝ≥0) (ω : Ω), M t ω = L (min t 1) ω := by
    intro t ω
    simpa [M, τ] using Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply L 1 t ω
  have hQ_apply : ∀ (t : ℝ≥0) (ω : Ω), Q t ω = (N (min t 1) ω : ℝ) := by
    intro t ω
    simpa [Q, τ] using
      Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply (fun t ω => (N t ω : ℝ)) 1 t ω
  have hL2 : IsLocalL2Martingale 𝓕 P L :=
    (isPredictableCovariation_sub_of_isPoissonCounting hN hFuture).1
  have hLM : IsLocalMartingale 𝓕 P L :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕comp hL2 hL2).1.1
  have hLcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕comp hL2 hL2).1.2.1
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 (1 : ℝ≥0)
  have hMLM : IsLocalMartingale 𝓕 P M :=
    isLocalMartingale_stoppedProcess h𝓕comp hLM
      (hLcad.mono fun ω hω => hω.isRightContinuous) hτ
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := by
    filter_upwards [hLcad] with ω hω
    simpa [M, τ, stoppedProcess] using isCadlag_stoppedPath hω
  have hM0 : ∀ᵐ ω ∂P, M 0 ω = 0 := by
    filter_upwards [hN.zero_ae] with ω hω
    rw [hM_apply]
    simp [L, hω]
  have hQcov : IsOptionalCovariation 𝓕 P M M Q := by
    have hcovL : IsOptionalCovariation 𝓕 P L L (fun t ω ↦ (N t ω : ℝ)) :=
      isOptionalCovariation_sub_of_isPoissonCounting h𝓕comp hN hFuture
    simpa [M, Q, τ] using (isOptionalCovariation_stoppedProcess h𝓕comp hcovL hτ).2
  have hineq : ∫⁻ ω, totalSup M ω ^ p ∂P ≤
      (c : ℝ≥0∞) * ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P :=
    hc Ω m P 𝓕 h𝓕comp M Q hMLM hMcad hM0 hQcov
  have hLawN1 : HasLaw (fun ω : Ω ↦ N 1 ω) (poissonMeasure r) P := by
    have h := hN.hasLaw_increment 0 1
    rw [zero_add, mul_one] at h
    refine h.congr ?_
    filter_upwards [hN.zero_ae] with ω hω
    simp [hω]
  have hAmeas : MeasurableSet {ω : Ω | N 1 ω = 0} :=
    (hN.measurable 1) (measurableSet_singleton 0)
  have hAmeasure : P {ω : Ω | N 1 ω = 0} = ENNReal.ofReal (Real.exp (-(r : ℝ))) := by
    have h1 := hLawN1.measure_eq (p := fun n : ℕ ↦ n = 0) (measurableSet_singleton 0)
    rw [Set.ofPred_eq_eq_singleton, poissonMeasure_singleton] at h1
    simpa using h1
  have hpoint : ∀ᵐ ω ∂P, ω ∈ {ω : Ω | N 1 ω = 0} → (r : ℝ≥0∞) ^ p ≤ totalSup M ω ^ p := by
    filter_upwards with ω hω
    have hM1 : M 1 ω = -(r : ℝ) := by
      rw [hM_apply]
      simp [L, hω]
    have hnorm : (r : ℝ≥0∞) = ‖M 1 ω‖ₑ := by
      rw [hM1, Real.enorm_eq_ofReal_abs]
      simp
    have hle : (r : ℝ≥0∞) ≤ totalSup M ω := by
      rw [hnorm]
      exact le_iSup (fun t : ℝ≥0 => ‖M t ω‖ₑ) 1
    exact ENNReal.rpow_le_rpow hle hp₀.le
  have hI1lower : (r : ℝ≥0∞) ^ p * ENNReal.ofReal (Real.exp (-(r : ℝ))) ≤
      ∫⁻ ω, totalSup M ω ^ p ∂P := by
    calc (r : ℝ≥0∞) ^ p * ENNReal.ofReal (Real.exp (-(r : ℝ)))
        = ∫⁻ ω in {ω : Ω | N 1 ω = 0}, (r : ℝ≥0∞) ^ p ∂P := by
          rw [setLIntegral_const, hAmeasure]
      _ = ∫⁻ ω, ({ω : Ω | N 1 ω = 0}.indicator (fun _ => (r : ℝ≥0∞) ^ p)) ω ∂P := by
          rw [← lintegral_indicator hAmeas]
      _ ≤ ∫⁻ ω, totalSup M ω ^ p ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpoint] with ω hω
          by_cases hmem : ω ∈ {ω : Ω | N 1 ω = 0}
          · rw [Set.indicator_of_mem hmem]
            exact hω hmem
          · rw [Set.indicator_of_notMem hmem]
            exact zero_le
  have hterm : ∀ᵐ ω ∂P, terminalValue Q ω = (N 1 ω : ℝ≥0∞) := by
    filter_upwards [hN.monotone_ae] with ω hmono
    apply le_antisymm
    · refine iSup_le fun t => ?_
      rw [hQ_apply, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      exact_mod_cast hmono (min_le_right t 1)
    · have hle : ENNReal.ofReal (Q 1 ω) ≤ terminalValue Q ω :=
        le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (Q t ω)) 1
      rw [hQ_apply] at hle
      simpa using hle
  have hI2upper : ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P ≤ (r : ℝ≥0∞) := by
    have hpow_le : ∀ n : ℕ, (n : ℝ≥0∞) ^ (p / 2) ≤ (n : ℝ≥0∞) := by
      intro n
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0
        simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < p / 2)]
      · have h1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
        calc (n : ℝ≥0∞) ^ (p / 2) ≤ (n : ℝ≥0∞) ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le h1 (by linarith)
          _ = (n : ℝ≥0∞) := ENNReal.rpow_one _
    have hle : ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P ≤ ∫⁻ ω, (N 1 ω : ℝ≥0∞) ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [hterm] with ω hω
      rw [hω]
      exact hpow_le (N 1 ω)
    have hmean : ∫⁻ ω, (N 1 ω : ℝ≥0∞) ∂P = (r : ℝ≥0∞) := by
      calc ∫⁻ ω, (N 1 ω : ℝ≥0∞) ∂P
          = ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r :=
              hLawN1.lintegral_comp (f := fun n : ℕ => (n : ℝ≥0∞)) measurable_from_nat.aemeasurable
        _ = (r : ℝ≥0∞) := Kallenberg.Internal.PointProcesses.lintegral_natCast_poissonMeasure r
    exact hle.trans_eq hmean
  have hle_enn : (r : ℝ≥0∞) ^ p * ENNReal.ofReal (Real.exp (-(r : ℝ))) ≤
      (c : ℝ≥0∞) * (r : ℝ≥0∞) := by
    calc (r : ℝ≥0∞) ^ p * ENNReal.ofReal (Real.exp (-(r : ℝ)))
        ≤ ∫⁻ ω, totalSup M ω ^ p ∂P := hI1lower
      _ ≤ (c : ℝ≥0∞) * ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P := hineq
      _ ≤ (c : ℝ≥0∞) * (r : ℝ≥0∞) := mul_le_mul_right hI2upper _
  have hne_top : (c : ℝ≥0∞) * (r : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (by simp)
  have hreal := ENNReal.toReal_mono hne_top hle_enn
  have hreal' : (r : ℝ) ^ p * Real.exp (-(r : ℝ)) ≤ (c : ℝ) * (r : ℝ) := by
    have hp_rpow : ((r : ℝ≥0∞) ^ p).toReal = (r : ℝ) ^ p := by
      rw [← ENNReal.toReal_rpow, ENNReal.coe_toReal]
    simpa [ENNReal.toReal_mul, hp_rpow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.coe_toReal] using hreal
  exact not_lt_of_ge hreal' hrgt

end Kallenberg.Internal.Semimartingales
