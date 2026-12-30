/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.ComplexExponentialMartingale
public import Kallenberg.Internal.BrownianCalculus.BrownianPathChecks
public import Kallenberg.Internal.BrownianCalculus.RealExponentialMartingale
public import Kallenberg.Internal.StochasticCalculus.MartingaleExitEstimates
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Auxiliary results: the condition of Novikov

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Novikov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] in
/-- On a path with a terminal limit, evaluation at times tending to infinity converges to that
limit, including when some of the times are infinite. -/
private lemma tendsto_stoppedValueWithTop_of_tendsto_top_path {Z : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    {τ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω}
    (hlim : Tendsto (fun t ↦ Z t ω) atTop (𝓝 (ξ ω)))
    (hτ : Tendsto (τ · ω) atTop (𝓝 ⊤)) :
    Tendsto (fun n ↦ stoppedValueWithTop Z ξ (τ n) ω) atTop (𝓝 (ξ ω)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hlim ε hε
  filter_upwards [(WithTop.tendsto_nhds_top_iff _).1 hτ T] with n hn
  cases h : τ n ω with
  | top => simp [stoppedValueWithTop, h, hε]
  | coe t =>
      have hTt : T ≤ t := by
        rw [h] at hn
        exact_mod_cast hn.le
      simp only [stoppedValueWithTop, h, WithTop.map_coe, WithTop.untopD_coe]
      exact hT t hTt

omit [IsProbabilityMeasure P] in
/-- Almost-sure form of `tendsto_stoppedValueWithTop_of_tendsto_top_path`. -/
private lemma tendsto_stoppedValueWithTop_of_tendsto_top {Z : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    {τ : ℕ → Ω → WithTop ℝ≥0} (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Z t ω) atTop (𝓝 (ξ ω)))
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedValueWithTop Z ξ (τ n) ω) atTop (𝓝 (ξ ω)) := by
  filter_upwards [hlim, hτ] with ω hZ hτω
  exact tendsto_stoppedValueWithTop_of_tendsto_top_path hZ hτω

omit [𝓕.IsRightContinuous] in
/-- A local martingale with integrable initial value has stopped martingales along any of its
localizing sequences. -/
private lemma martingale_stoppedProcess_of_isLocalMartingale (h𝓕 : 𝓕.IsCompleteFor P)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalMartingale 𝓕 P Z) (hZ0 : Integrable (Z 0) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P)
    (hmart : ∀ n, Martingale (fun t ω ↦ stoppedProcess Z (τ n) t ω - Z 0 ω) 𝓕 P) (n : ℕ) :
    Martingale (stoppedProcess Z (τ n)) 𝓕 P := by
  have hconst : Martingale (fun _ : ℝ≥0 ↦ Z 0) 𝓕 P :=
    martingale_const_fun 𝓕 P (hZ.stronglyAdapted 0) hZ0
  refine ((hmart n).add hconst).congr ?_ ?_
  · exact stronglyAdapted_stoppedProcess_of_rc h𝓕 hZ.stronglyAdapted
      hrc (hτ.isStoppingTime n)
  · intro t
    filter_upwards with ω
    simp

omit [IsProbabilityMeasure P] in
/-- Along integer times, a stopped process converges to its value at the stopping time, using the
prescribed terminal value when the stopping time is infinite. -/
private lemma tendsto_stoppedProcess_nat {Z : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Z t ω) atTop (𝓝 (ξ ω)))
    (σ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ stoppedProcess Z σ (n : ℝ≥0) ω) atTop
      (𝓝 (stoppedValueWithTop Z ξ σ ω)) := by
  filter_upwards [hlim] with ω hZ
  cases hσ : σ ω with
  | top =>
      have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
      simpa only [stoppedProcess, hσ, untopA_min_top, stoppedValueWithTop,
        WithTop.map_top, WithTop.untopD_top, Function.comp_def] using hZ.comp hnat
  | coe t =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil (t : ℝ))] with n hn
      have htn_real : (t : ℝ) ≤ (n : ℝ) := Nat.ceil_le.1 hn
      have htn : t ≤ (n : ℝ≥0) := by exact_mod_cast htn_real
      have htn' : (t : WithTop ℝ≥0) ≤ (n : WithTop ℝ≥0) := WithTop.coe_le_coe.2 htn
      have hstop : stoppedProcess Z σ (n : ℝ≥0) ω = Z t ω := by
        rw [stoppedProcess_eq_of_ge (by rw [hσ]; exact htn'), hσ]
        rfl
      simp only [stoppedValueWithTop, hσ, WithTop.map_coe, WithTop.untopD_coe]
      exact hstop.symm

omit [IsProbabilityMeasure P] in
/-- The diagonal of the localized and optionally stopped processes converges to the prescribed
stopped value. -/
private lemma tendsto_stoppedProcess_stoppedProcess_nat {Z : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Z t ω) atTop (𝓝 (ξ ω)))
    (σ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ stoppedProcess (stoppedProcess Z (τ n)) σ (n : ℝ≥0) ω) atTop
      (𝓝 (stoppedValueWithTop Z ξ σ ω)) := by
  filter_upwards [hτ, hlim] with ω hτω hZ
  have heq : (fun n : ℕ ↦ stoppedProcess (stoppedProcess Z (τ n)) σ (n : ℝ≥0) ω) =
      (fun n : ℕ ↦ stoppedProcess Z (fun ω ↦ min (σ ω) (τ n ω)) (n : ℝ≥0) ω) := by
    funext n
    rw [stoppedProcess_stoppedProcess']
  rw [heq]
  cases hσ : σ ω with
  | top =>
      have hρ : Tendsto (fun n : ℕ ↦ (min ((n : ℝ≥0) : WithTop ℝ≥0) (τ n ω)).untopA) atTop atTop := by
        refine tendsto_atTop.2 fun t ↦ ?_
        have hn : ∀ᶠ n : ℕ in atTop, (t : WithTop ℝ≥0) < (n : WithTop ℝ≥0) :=
          (WithTop.tendsto_nhds_top_iff _).1
            (WithTop.tendsto_coe_atTop.comp tendsto_natCast_atTop_atTop) t
        have ht : ∀ᶠ n : ℕ in atTop, (t : WithTop ℝ≥0) < τ n ω :=
          (WithTop.tendsto_nhds_top_iff _).1 hτω t
        filter_upwards [hn, ht] with n hn ht
        rw [← WithTop.coe_le_coe, coe_untopA_min (n : ℝ≥0) (τ n ω)]
        exact (lt_min hn ht).le
      simpa only [hσ, min_eq_right le_top, stoppedProcess, stoppedValueWithTop, WithTop.map_top,
        WithTop.untopD_top, Function.comp_def] using hZ.comp hρ
  | coe t =>
      refine tendsto_const_nhds.congr' ?_
      have ht : ∀ᶠ n : ℕ in atTop, (t : WithTop ℝ≥0) < τ n ω :=
        (WithTop.tendsto_nhds_top_iff _).1 hτω t
      filter_upwards [ht, eventually_ge_atTop (Nat.ceil (t : ℝ))] with n hτn hn
      have htn_real : (t : ℝ) ≤ (n : ℝ) := Nat.ceil_le.1 hn
      have htn : t ≤ (n : ℝ≥0) := by exact_mod_cast htn_real
      have htn' : (t : WithTop ℝ≥0) ≤ (n : WithTop ℝ≥0) := WithTop.coe_le_coe.2 htn
      have hstop : stoppedProcess Z (fun ω ↦ min (σ ω) (τ n ω)) (n : ℝ≥0) ω = Z t ω := by
        rw [stoppedProcess_eq_of_ge (by rw [hσ, min_eq_left hτn.le]; exact htn')]
        rw [hσ, min_eq_left hτn.le]
        rfl
      simp only [stoppedValueWithTop, hσ, WithTop.map_coe, WithTop.untopD_coe]
      exact hstop.symm

/-- Fatou's lemma along a localizing sequence bounds every optionally stopped value of a
nonnegative continuous local martingale with initial value one, including its terminal value. -/
private lemma lintegral_stoppedValueWithTop_le_one (h𝓕 : 𝓕.IsCompleteFor P)
    {Z : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} (hZ : IsContinuousLocalMartingale 𝓕 P Z)
    (hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (hnonneg : ∀ t ω, 0 ≤ Z t ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Z t ω) atTop (𝓝 (ξ ω)))
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    (∫⁻ ω, ENNReal.ofReal (stoppedValueWithTop Z ξ σ ω) ∂P) ≤ 1 ∧
      AEStronglyMeasurable (stoppedValueWithTop Z ξ σ) P := by
  obtain ⟨τ, hτ, hmart⟩ := hZ.toIsLocalMartingale.exists_localizing
  have hZ0int : Integrable (Z 0) P := by
    refine (integrable_const (1 : ℝ)).congr' ?_ ?_
    · exact ((hZ.stronglyAdapted 0).mono (𝓕.le 0)).aestronglyMeasurable
    · filter_upwards [hZ0] with ω hω
      simp [hω]
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω :=
    hZ.continuous.mono fun ω h ↦ h.isRightContinuous
  have hstop (n : ℕ) : Martingale (stoppedProcess Z (τ n)) 𝓕 P :=
    martingale_stoppedProcess_of_isLocalMartingale h𝓕 hZ.toIsLocalMartingale hZ0int hrc hτ hmart n
  have hdouble (n : ℕ) : Martingale (stoppedProcess (stoppedProcess Z (τ n)) σ) 𝓕 P := by
    refine martingale_stoppedProcess_of_rc h𝓕 (hstop n) ?_ hσ
    filter_upwards [hrc] with ω hω
    exact isRightContinuous_stoppedProcess hω (τ n)
  have hdiag := tendsto_stoppedProcess_stoppedProcess_nat (P := P) hτ.tendsto_top hlim σ
  have hnonneg_double (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ stoppedProcess (stoppedProcess Z (τ n)) σ (n : ℝ≥0) ω := by
    exact .of_forall fun ω ↦ hnonneg _ _
  have hint_double (n : ℕ) :
      (∫⁻ ω, ENNReal.ofReal (stoppedProcess (stoppedProcess Z (τ n)) σ (n : ℝ≥0) ω) ∂P) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hdouble n).integrable _) (hnonneg_double n)]
    have hset := (hdouble n).setIntegral_eq (show (0 : ℝ≥0) ≤ (n : ℝ≥0) from zero_le)
      MeasurableSet.univ
    simp only [setIntegral_univ] at hset
    have hreal : (∫ ω, stoppedProcess (stoppedProcess Z (τ n)) σ (n : ℝ≥0) ω ∂P) = 1 := by
      calc
        (∫ ω, stoppedProcess (stoppedProcess Z (τ n)) σ (n : ℝ≥0) ω ∂P)
            = ∫ ω, stoppedProcess (stoppedProcess Z (τ n)) σ 0 ω ∂P := hset.symm
        _ = ∫ _ : Ω, (1 : ℝ) ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [hZ0] with ω hω
            simpa only [stoppedProcess_zero_time] using hω
        _ = 1 := by simp
    rw [hreal]
    simp
  refine ⟨?_, aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (((hdouble n).stronglyAdapted (n : ℝ≥0)).mono (𝓕.le _)).aestronglyMeasurable) hdiag⟩
  calc
    (∫⁻ ω, ENNReal.ofReal (stoppedValueWithTop Z ξ σ ω) ∂P)
        = ∫⁻ ω, liminf (fun n : ℕ ↦ ENNReal.ofReal
          (stoppedProcess (stoppedProcess Z (τ n)) σ (n : ℝ≥0) ω)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hdiag] with ω hω
          exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ ↦ ∫⁻ ω, ENNReal.ofReal
        (stoppedProcess (stoppedProcess Z (τ n)) σ (n : ℝ≥0) ω) ∂P) atTop := by
          refine lintegral_liminf_le' fun n ↦ ?_
          exact (((hdouble n).stronglyAdapted (n : ℝ≥0)).mono
            (𝓕.le _)).aemeasurable.ennreal_ofReal
    _ = liminf (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop := by
      congr 1
      funext n
      exact hint_double n
    _ = 1 := by simp

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- An almost-surely measurable nonnegative real variable whose `ofReal` lintegral is at most one
is integrable and has integral at most one. -/
private lemma integrable_and_integral_le_one_of_lintegral {X : Ω → ℝ}
    (hmeas : AEStronglyMeasurable X P) (hnonneg : 0 ≤ᵐ[P] X)
    (hbound : ∫⁻ ω, ENNReal.ofReal (X ω) ∂P ≤ 1) : Integrable X P ∧ ∫ ω, X ω ∂P ≤ 1 := by
  have hfin : HasFiniteIntegral X P := (hasFiniteIntegral_iff_ofReal hnonneg).2
    (hbound.trans_lt ENNReal.one_lt_top)
  have hint : Integrable X P := ⟨hmeas, hfin⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg] at hbound
  have hbound' : ENNReal.ofReal (∫ ω, X ω ∂P) ≤ ENNReal.ofReal 1 := by simpa using hbound
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hbound'

omit [𝓕.IsRightContinuous] in
/-- A set-integral comparison implies a comparison with the conditional expectation. -/
private lemma ae_le_condExp_of_forall_setIntegral_le {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable[m'] f P) (hfi : Integrable f P) (hg : Integrable g P)
    (h : ∀ A, MeasurableSet[m'] A → ∫ ω in A, f ω ∂P ≤ ∫ ω in A, g ω ∂P) :
    f ≤ᵐ[P] P[g | m'] := by
  have h1 : P[f | m'] ≤ᵐ[P] P[g | m'] := by
    refine ae_le_of_ae_le_trim (hm := hm) ?_
    refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm stronglyMeasurable_condExp)
      (integrable_condExp.trim hm stronglyMeasurable_condExp) fun A hA _ ↦ ?_
    rw [← setIntegral_trim hm stronglyMeasurable_condExp hA,
      ← setIntegral_trim hm stronglyMeasurable_condExp hA, setIntegral_condExp hm hfi hA,
      setIntegral_condExp hm hg hA]
    exact h A hA
  exact (condExp_of_aestronglyMeasurable' hm hf hfi).symm.le.trans h1

omit [𝓕.IsRightContinuous] in
/-- Conditional Fatou's lemma, with an integrable measurable majorant for the liminf of the
conditional expectations. -/
private lemma condExp_liminf_le_of_integrable {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    {X : ℕ → Ω → ℝ} {G : Ω → ℝ} (hXint : ∀ n, Integrable (X n) P)
    (hXnonneg : ∀ n ω, 0 ≤ X n ω) (hGint : Integrable G P)
    (hGmeas : StronglyMeasurable[m'] G) (hGnonneg : 0 ≤ᵐ[P] G)
    (hG_eq : G =ᵐ[P] fun ω ↦ liminf (fun n ↦ P[X n | m'] ω) atTop)
    (hGbound : ∀ᵐ ω ∂P, BddAbove (Set.range fun n ↦ P[X n | m'] ω))
    (hLint : Integrable (fun ω ↦ liminf (fun n ↦ X n ω) atTop) P)
    (hLnonneg : 0 ≤ᵐ[P] fun ω ↦ liminf (fun n ↦ X n ω) atTop) :
    P[fun ω ↦ liminf (fun n ↦ X n ω) atTop | m'] ≤ᵐ[P] G := by
  let L : Ω → ℝ := fun ω ↦ liminf (fun n ↦ X n ω) atTop
  let Y : ℕ → Ω → ℝ := fun N ω ↦ ⨅ n : {n : ℕ // N ≤ n}, X n.1 ω
  let Z : ℕ → Ω → ℝ := fun N ω ↦ min (Y N ω) (L ω)
  have hYbdd (N : ℕ) (ω : Ω) : BddBelow (Set.range fun n : {n : ℕ // N ≤ n} ↦ X n.1 ω) := by
    refine ⟨0, by rintro _ ⟨n, rfl⟩; exact hXnonneg n.1 ω⟩
  have hYle (N n : ℕ) (hn : N ≤ n) (ω : Ω) : Y N ω ≤ X n ω := by
    exact ciInf_le (hYbdd N ω) ⟨n, hn⟩
  have hYnonneg (N : ℕ) : 0 ≤ᵐ[P] Y N := by
    exact .of_forall fun ω ↦ le_ciInf fun n ↦ hXnonneg n.1 ω
  have hYmeas (N : ℕ) : AEMeasurable (Y N) P := by
    exact .iInf fun n ↦ (hXint n.1).aemeasurable
  have hYmono (ω : Ω) : Monotone fun N ↦ Y N ω := by
    intro N₁ N₂ hN
    exact le_ciInf fun n ↦ hYle N₁ n.1 (hN.trans n.2) ω
  have hYS (N : ℕ) (ω : Ω) : ∀ᶠ n : ℕ in atTop, Y N ω ≤ X n ω :=
    eventually_atTop.2 ⟨N, fun n hn ↦ hYle N n hn ω⟩
  have hYbound {a : ℝ} {ω : Ω} (ha : ∀ᶠ n : ℕ in atTop, a ≤ X n ω) :
      ∃ N : ℕ, a ≤ Y N ω := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ha
    exact ⟨N, le_ciInf fun n ↦ hN n.1 n.2⟩
  have hiSup (ω : Ω) : (⨆ N : ℕ, Y N ω) = L ω := by
    change (⨆ N : ℕ, Y N ω) = liminf (fun n ↦ X n ω) atTop
    rw [Filter.liminf_eq]
    by_cases hb : BddAbove (Set.range fun N ↦ Y N ω)
    · have hS : BddAbove {a : ℝ | ∀ᶠ n : ℕ in atTop, a ≤ X n ω} := by
        refine ⟨⨆ N : ℕ, Y N ω, fun a ha ↦ ?_⟩
        obtain ⟨N, hN⟩ := hYbound ha
        exact hN.trans (le_ciSup hb N)
      apply le_antisymm
      · exact ciSup_le fun N ↦ le_csSup hS (hYS N ω)
      · refine csSup_le ⟨0, Filter.Eventually.of_forall fun n ↦ hXnonneg n ω⟩ fun a ha ↦ ?_
        obtain ⟨N, hN⟩ := hYbound ha
        exact hN.trans (le_ciSup hb N)
    · rw [ciSup_of_not_bddAbove hb]
      symm
      apply csSup_of_not_bddAbove
      intro hS
      apply hb
      obtain ⟨C, hC⟩ := hS
      exact ⟨C, by rintro _ ⟨N, rfl⟩; exact hC (hYS N ω)⟩
  have hZle (N n : ℕ) (hn : N ≤ n) : Z N ≤ᵐ[P] X n :=
    .of_forall fun ω ↦ (min_le_left _ _).trans (hYle N n hn ω)
  have hZnonneg (N : ℕ) : 0 ≤ᵐ[P] Z N := by
    filter_upwards [hYnonneg N, hLnonneg] with ω hY hL
    exact le_min hY hL
  have hZmeas (N : ℕ) : AEMeasurable (Z N) P :=
    (hYmeas N).min hLint.aemeasurable
  have hZint (N : ℕ) : Integrable (Z N) P := by
    refine (hXint N).mono' (hZmeas N).aestronglyMeasurable ?_
    filter_upwards [hZnonneg N, Filter.Eventually.of_forall (hXnonneg N)] with ω hZ hX
    rw [Real.norm_eq_abs, abs_of_nonneg hZ]
    exact (min_le_left _ _).trans (hYle N N le_rfl ω)
  have hZcond (N : ℕ) : P[Z N | m'] ≤ᵐ[P] G := by
    filter_upwards [hGbound, hG_eq, ae_all_iff.2 (fun n : {n : ℕ // N ≤ n} ↦
      condExp_mono (m := m') (hZint N) (hXint n.1) (hZle N n.1 n.2))] with ω hω hGω hle
    rw [hGω]
    rw [Filter.liminf_eq]
    obtain ⟨B, hB⟩ := hω
    have hS : BddAbove {a : ℝ | ∀ᶠ n : ℕ in atTop, a ≤ P[X n | m'] ω} := by
      refine ⟨B, fun a ha ↦ ?_⟩
      obtain ⟨k, hk⟩ := eventually_atTop.1 ha
      exact (hk k le_rfl).trans (hB (Set.mem_range_self k))
    exact le_csSup hS (eventually_atTop.2 ⟨N, fun n hn ↦ hle ⟨n, hn⟩⟩)
  have hZlim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ Z N ω) atTop (𝓝 (L ω)) := by
    filter_upwards [ae_all_iff.2 hYnonneg] with ω hYnn
    by_cases hb : BddAbove (Set.range fun N ↦ Y N ω)
    · have hYL (N : ℕ) : Y N ω ≤ L ω := by
        rw [← hiSup ω]
        exact le_ciSup hb N
      have ht := tendsto_atTop_ciSup (hYmono ω) hb
      rw [hiSup ω] at ht
      simpa only [Z, min_eq_left (hYL _)] using ht
    · have hLzero : L ω = 0 := by
        rw [← hiSup ω, ciSup_of_not_bddAbove hb]
        exact Real.sSup_empty
      have hmin (N : ℕ) : min (Y N ω) (0 : ℝ) = 0 := by
        apply min_eq_right
        simpa only [Pi.zero_apply] using hYnn N
      simp only [Z, hLzero, hmin]
      exact tendsto_const_nhds
  have hset (A : Set Ω) (hA : MeasurableSet[m'] A) :
      (∫ ω in A, P[L | m'] ω ∂P) ≤ ∫ ω in A, G ω ∂P := by
    have hFatou : (∫⁻ ω in A, ENNReal.ofReal (L ω) ∂P) ≤
        liminf (fun N : ℕ ↦ ∫⁻ ω in A, ENNReal.ofReal (Z N ω) ∂P) atTop := by
      calc
        (∫⁻ ω in A, ENNReal.ofReal (L ω) ∂P)
            = ∫⁻ ω in A, liminf (fun N : ℕ ↦ ENNReal.ofReal (Z N ω)) atTop ∂P := by
              refine lintegral_congr_ae ?_
              filter_upwards [ae_restrict_of_ae hZlim] with ω hω
              exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm
        _ ≤ liminf (fun N : ℕ ↦ ∫⁻ ω in A, ENNReal.ofReal (Z N ω) ∂P) atTop := by
              exact lintegral_liminf_le' fun N ↦ (hZmeas N).ennreal_ofReal.restrict
    have hZN (N : ℕ) : (∫⁻ ω in A, ENNReal.ofReal (Z N ω) ∂P) ≤
        ∫⁻ ω in A, ENNReal.ofReal (G ω) ∂P := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hZint N).integrableOn
        (ae_restrict_of_ae (hZnonneg N)),
        ← ofReal_integral_eq_lintegral_ofReal hGint.integrableOn (ae_restrict_of_ae hGnonneg)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← setIntegral_condExp hm (hZint N) hA]
      exact integral_mono_ae integrable_condExp.integrableOn hGint.integrableOn
        (ae_restrict_of_ae (hZcond N))
    have hle := hFatou.trans (liminf_le_of_frequently_le' (.of_forall hZN))
    rw [← ofReal_integral_eq_lintegral_ofReal hLint.integrableOn (ae_restrict_of_ae hLnonneg),
      ← ofReal_integral_eq_lintegral_ofReal hGint.integrableOn (ae_restrict_of_ae hGnonneg)] at hle
    rw [setIntegral_condExp hm hLint hA]
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg_of_ae hGnonneg)).1 hle
  have hle : P[L | m'] ≤ᵐ[P] P[G | m'] := by
    refine ae_le_condExp_of_forall_setIntegral_le (f := P[L | m']) (g := G) hm
      stronglyMeasurable_condExp.aestronglyMeasurable integrable_condExp hGint hset
  exact hle.trans_eq (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm hGmeas hGint))

/-- If a nonnegative continuous local martingale starts at one, converges to an integrable terminal
variable of expectation one, then it is the uniformly integrable conditional-expectation martingale
of that terminal variable. -/
private theorem martingale_of_integral_terminal_eq_one (h𝓕 : 𝓕.IsCompleteFor P)
    {Z : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} (hZ : IsContinuousLocalMartingale 𝓕 P Z)
    (hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (hnonneg : ∀ t ω, 0 ≤ Z t ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Z t ω) atTop (𝓝 (ξ ω)))
    (hξint : Integrable ξ P) (hξnonneg : ∀ ω, 0 ≤ ξ ω) (hξone : ∫ ω, ξ ω ∂P = 1) :
    Martingale Z 𝓕 P ∧ UniformIntegrable Z 1 P := by
  have hbound {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :=
    lintegral_stoppedValueWithTop_le_one h𝓕 hZ hZ0 hnonneg hlim hσ
  have hnonneg_stop (σ : Ω → WithTop ℝ≥0) (ω : Ω) : 0 ≤ stoppedValueWithTop Z ξ σ ω := by
    cases h : σ ω with
    | top =>
        simpa only [stoppedValueWithTop, h, WithTop.map_top, WithTop.untopD_top] using hξnonneg ω
    | coe t =>
        simpa only [stoppedValueWithTop, h, WithTop.map_coe, WithTop.untopD_coe] using hnonneg t ω
  have hstopped {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
      Integrable (stoppedValueWithTop Z ξ σ) P ∧ ∫ ω, stoppedValueWithTop Z ξ σ ω ∂P ≤ 1 :=
    integrable_and_integral_le_one_of_lintegral (hbound hσ).2 (.of_forall (hnonneg_stop σ)) (hbound hσ).1
  have hconst (t : ℝ≥0) : stoppedValueWithTop Z ξ (fun _ ↦ (t : WithTop ℝ≥0)) = Z t := by
    funext ω
    rfl
  have hZt (t : ℝ≥0) : Integrable (Z t) P ∧ ∫ ω, Z t ω ∂P ≤ 1 := by
    have h := hstopped (isStoppingTime_const 𝓕 t)
    simpa only [hconst] using h
  obtain ⟨τ, hτ, hmart⟩ := hZ.toIsLocalMartingale.exists_localizing
  have hZ0int : Integrable (Z 0) P := by
    refine (integrable_const (1 : ℝ)).congr' ?_ ?_
    · exact ((hZ.stronglyAdapted 0).mono (𝓕.le 0)).aestronglyMeasurable
    · filter_upwards [hZ0] with ω hω
      simp [hω]
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω :=
    hZ.continuous.mono fun ω h ↦ h.isRightContinuous
  have hstop (n : ℕ) : Martingale (stoppedProcess Z (τ n)) 𝓕 P :=
    martingale_stoppedProcess_of_isLocalMartingale h𝓕 hZ.toIsLocalMartingale hZ0int hrc hτ hmart n
  have hstop_ad (n : ℕ) : StronglyAdapted 𝓕 (stoppedProcess Z (τ n)) :=
    stronglyAdapted_stoppedProcess_of_rc h𝓕 hZ.stronglyAdapted hrc (hτ.isStoppingTime n)
  have hcond_n (n : ℕ) (t : ℝ≥0) :
      P[stoppedValueWithTop Z ξ (τ n) | 𝓕 t] ≤ᵐ[P] stoppedProcess Z (τ n) t := by
    let X : ℕ → Ω → ℝ := fun k ↦ stoppedProcess Z (τ n) (k : ℝ≥0)
    let G : Ω → ℝ := stoppedProcess Z (τ n) t
    have hlimX := tendsto_stoppedProcess_nat (P := P) hlim (τ n)
    have hliminf : (fun ω ↦ liminf (fun k ↦ X k ω) atTop) =ᵐ[P] stoppedValueWithTop Z ξ (τ n) :=
      hlimX.mono fun ω hω ↦ hω.liminf_eq
    have hGtend : ∀ᵐ ω ∂P, Tendsto (fun k ↦ P[X k | 𝓕 t] ω) atTop (𝓝 (G ω)) := by
      have heq : ∀ᵐ ω ∂P, ∀ k : {k : ℕ // t ≤ (k : ℝ≥0)}, P[X k | 𝓕 t] ω = G ω := by
        refine ae_all_iff.2 fun k ↦ ?_
        exact (hstop n).condExp_ae_eq k.2
      filter_upwards [heq] with ω hω
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (t : ℝ)) ?_
      exact fun k hk ↦ hω ⟨k, by exact_mod_cast (Nat.ceil_le.1 hk : (t : ℝ) ≤ (k : ℝ))⟩
    have hG_eq : G =ᵐ[P] fun ω ↦ liminf (fun k ↦ P[X k | 𝓕 t] ω) atTop :=
      hGtend.mono fun ω hω ↦ hω.liminf_eq.symm
    have hc := condExp_liminf_le_of_integrable (P := P) (𝓕.le t)
      (X := X) (G := G) (fun k ↦ (hstop n).integrable _) (fun _ _ ↦ hnonneg _ _)
      (show Integrable G P from (hstop n).integrable t) ((hstop_ad n) t) (Filter.Eventually.of_forall fun _ ↦ hnonneg _ _)
      hG_eq (hGtend.mono fun ω hω ↦ hω.bddAbove_range)
      ((hstopped (hτ.isStoppingTime n)).1.congr hliminf.symm)
      (by filter_upwards [hliminf, Filter.Eventually.of_forall (hnonneg_stop (τ n))] with ω hω hnn; rw [hω]; exact hnn)
    exact (condExp_congr_ae hliminf.symm).trans_le hc
  have hUtend (t : ℝ≥0) : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ stoppedProcess Z (τ n) t ω) atTop (𝓝 (Z t ω)) := by
    filter_upwards [hτ.tendsto_top] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
    exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
  have hcond_le (t : ℝ≥0) : P[ξ | 𝓕 t] ≤ᵐ[P] Z t := by
    let Y : ℕ → Ω → ℝ := fun n ↦ stoppedValueWithTop Z ξ (τ n)
    let G : Ω → ℝ := fun ω ↦ liminf (fun n ↦ P[Y n | 𝓕 t] ω) atTop
    have hlimY := tendsto_stoppedValueWithTop_of_tendsto_top (P := P) hlim hτ.tendsto_top
    have hliminf : (fun ω ↦ liminf (fun n ↦ Y n ω) atTop) =ᵐ[P] ξ :=
      hlimY.mono fun ω hω ↦ hω.liminf_eq
    have hG_eq : G =ᵐ[P] fun ω ↦ liminf (fun n ↦ P[Y n | 𝓕 t] ω) atTop := EventuallyEq.rfl
    have hGbound : ∀ᵐ ω ∂P, BddAbove (Set.range fun n ↦ P[Y n | 𝓕 t] ω) := by
      filter_upwards [(hUtend t).mono (fun ω hω ↦ hω.bddAbove_range), ae_all_iff.2 (fun n ↦ hcond_n n t)] with ω hB hC
      obtain ⟨B, hB⟩ := hB
      refine ⟨B, by rintro _ ⟨n, rfl⟩; exact (hC n).trans (hB (Set.mem_range_self n))⟩
    have hGle : G ≤ᵐ[P] Z t := by
      filter_upwards [hGbound, hUtend t, ae_all_iff.2 (fun n ↦ hcond_n n t),
        ae_all_iff.2 (fun n ↦ condExp_nonneg (μ := P) (m := 𝓕 t) (f := Y n) (.of_forall (hnonneg_stop (τ n))))] with ω hB hU hC hnn
      obtain ⟨B, hB⟩ := hB
      rw [← hU.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall hC)
        (Filter.isBoundedUnder_of ⟨0, hnn⟩) hU.isCoboundedUnder_ge
    have hGmeas : StronglyMeasurable[𝓕 t] G :=
      (Measurable.liminf fun n ↦ stronglyMeasurable_condExp.measurable).stronglyMeasurable
    have hGnonneg : 0 ≤ᵐ[P] G := by
      filter_upwards [hGbound, ae_all_iff.2 (fun n ↦ condExp_nonneg (μ := P) (m := 𝓕 t) (f := Y n) (.of_forall (hnonneg_stop (τ n))))] with ω hB hnn
      obtain ⟨B, hB⟩ := hB
      exact le_liminf_of_le
        (isCoboundedUnder_ge_of_le atTop fun n ↦ hB (Set.mem_range_self n))
        (Eventually.of_forall hnn)
    have hGint : Integrable G P := by
      refine (hZt t).1.mono' (hGmeas.mono (𝓕.le t)).aestronglyMeasurable ?_
      filter_upwards [hGnonneg, hGle] with ω hnn hle
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
    have hc := condExp_liminf_le_of_integrable (P := P) (𝓕.le t)
      (X := Y) (G := G) (fun n ↦ (hstopped (hτ.isStoppingTime n)).1)
      (fun _ _ ↦ hnonneg_stop _ _) hGint hGmeas hGnonneg hG_eq hGbound
      (hξint.congr hliminf.symm)
      (by filter_upwards [hliminf, Filter.Eventually.of_forall hξnonneg] with ω hω hnn; rw [hω]; exact hnn)
    exact (condExp_congr_ae hliminf.symm).trans_le (hc.trans hGle)
  have hZt_one (t : ℝ≥0) : ∫ ω, Z t ω ∂P = 1 := by
    refine le_antisymm (hZt t).2 ?_
    have hge : (∫ ω, P[ξ | 𝓕 t] ω ∂P) ≤ ∫ ω, Z t ω ∂P :=
      integral_mono_ae integrable_condExp (hZt t).1 (hcond_le t)
    rw [integral_condExp (𝓕.le t), hξone] at hge
    exact hge
  have hZt_eq (t : ℝ≥0) : Z t =ᵐ[P] P[ξ | 𝓕 t] := by
    have hdiff_nonneg : 0 ≤ᵐ[P] fun ω ↦ Z t ω - P[ξ | 𝓕 t] ω :=
      (hcond_le t).mono fun ω hω ↦ sub_nonneg.2 hω
    have hdiff_zero : (∫ ω, (Z t ω - P[ξ | 𝓕 t] ω) ∂P) = 0 := by
      rw [integral_sub (hZt t).1 integrable_condExp, integral_condExp (𝓕.le t), hξone, hZt_one,
        sub_self]
    have hdiff := (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg
      ((hZt t).1.sub integrable_condExp)).1 hdiff_zero
    filter_upwards [hdiff] with ω hω
    exact sub_eq_zero.1 hω
  refine ⟨(martingale_condExp ξ 𝓕 P).congr hZ.stronglyAdapted fun t ↦ (hZt_eq t).symm, ?_⟩
  exact hξint.uniformIntegrable_condExp_filtration.ae_eq fun t ↦ (hZt_eq t).symm

omit [𝓕.IsRightContinuous] in
/-- A continuous local martingale whose values at all finite optional times form a uniformly
integrable family is a uniformly integrable martingale. -/
private theorem martingale_and_uniformIntegrable_of_stoppedValues (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsContinuousLocalMartingale 𝓕 P Z)
    (hui : UniformIntegrable (fun (τ : {τ : Ω → ℝ≥0 // IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)}) ω ↦
      Z (τ.1 ω) ω) 1 P) :
    Martingale Z 𝓕 P ∧ UniformIntegrable Z 1 P := by
  let T := {τ : Ω → ℝ≥0 // IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)}
  let c : ℝ≥0 → T := fun t ↦ ⟨fun _ ↦ t, isStoppingTime_const 𝓕 t⟩
  have hZint (t : ℝ≥0) : Integrable (Z t) P := memLp_one_iff_integrable.1 (hui.memLp (c t))
  refine ⟨⟨hZ.stronglyAdapted, fun i j hij ↦ ?_⟩, hui.1.comp c, ?_⟩
  swap
  · obtain ⟨C, hC⟩ := hui.2
    exact ⟨C, fun t ↦ hC (c t)⟩
  obtain ⟨τ, hτ, hmart⟩ := hZ.toIsLocalMartingale.exists_localizing
  have hstop (n : ℕ) : Martingale (stoppedProcess Z (τ n)) 𝓕 P :=
    martingale_stoppedProcess_of_isLocalMartingale h𝓕 hZ.toIsLocalMartingale (hZint 0)
      (hZ.continuous.mono fun ω h ↦ h.isRightContinuous) hτ hmart n
  have hset (t : ℝ≥0) (A : Set Ω) : Tendsto (fun n ↦ ∫ ω in A, stoppedProcess Z (τ n) t ω ∂P) atTop
      (𝓝 (∫ ω in A, Z t ω ∂P)) := by
    let ρ : ℕ → T := fun n ↦ ⟨fun ω ↦ (min (t : WithTop ℝ≥0) (τ n ω)).untopA, by
      simpa only [coe_untopA_min] using (isStoppingTime_const 𝓕 t).min (hτ.isStoppingTime n)⟩
    have hint (n : ℕ) : Integrable (stoppedProcess Z (τ n) t) P := (hstop n).integrable t
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedProcess Z (τ n) t ω) atTop (𝓝 (Z t ω)) := by
      filter_upwards [hτ.tendsto_top] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
      exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
    exact tendsto_setIntegral_of_L1' _ (.of_forall hint)
      (tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top (fun n ↦ (hint n).aestronglyMeasurable)
        (memLp_one_iff_integrable.2 (hZint t)) (hui.1.comp ρ) hlim) A
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le i) (hZint j) (fun _ _ _ ↦ (hZint i).integrableOn)
    (fun A hA _ ↦ ?_) (hZ.stronglyAdapted i).aestronglyMeasurable).symm
  exact tendsto_nhds_unique ((hset i A).congr fun n ↦ (hstop n).setIntegral_eq hij hA) (hset j A)

/-- Convexity of the exponential, with the weights `l`, `l (1 - l)` and `(1 - l) ^ 2`: the
exponential with parameter `l` is bounded by the exponential with parameter `1` and by
`exp (r / 2)`. -/
private lemma exp_interpolation_le {l c d : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hcd : l * (2 - l) * d + (1 - l) ^ 2 * c = 0) (x r : ℝ) :
    Real.exp (l * x - l ^ 2 * r / 2) ≤
      Real.exp c + Real.exp d * (Real.exp (x - r / 2) + Real.exp (r / 2)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = l * x - l ^ 2 * r / 2 := ⟨_, rfl⟩
  rw [← hz]
  have key (a : ℝ) : Real.exp z * (1 + a - z) ≤ Real.exp a := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - z)) (Real.exp_pos z).le
    rw [← Real.exp_add, add_sub_cancel] at h
    linarith
  have hw : 0 ≤ l * (1 - l) := mul_nonneg hl0 (sub_nonneg.2 hl1)
  have h1 := mul_le_mul_of_nonneg_left (key (d + (x - r / 2))) hl0
  have h2 := mul_le_mul_of_nonneg_left (key (d + r / 2)) hw
  have h3 := mul_le_mul_of_nonneg_left (key c) (sq_nonneg (1 - l))
  have h1' := mul_le_of_le_one_left (Real.exp_pos (d + (x - r / 2))).le hl1
  have h2' := mul_le_of_le_one_left (Real.exp_pos (d + r / 2)).le (show l * (1 - l) ≤ 1 by nlinarith)
  have h3' := mul_le_of_le_one_left (Real.exp_pos c).le (show (1 - l) ^ 2 ≤ 1 by nlinarith)
  have hsum : l * (Real.exp z * (1 + (d + (x - r / 2)) - z)) +
      l * (1 - l) * (Real.exp z * (1 + (d + r / 2) - z)) +
      (1 - l) ^ 2 * (Real.exp z * (1 + c - z)) = Real.exp z := by
    linear_combination Real.exp z * hcd - Real.exp z * hz
  rw [mul_add, ← Real.exp_add, ← Real.exp_add]
  linarith

omit [𝓕.IsRightContinuous] in
/-- If nonnegative variables of expectation one converge almost surely, and are bounded by a
constant plus a small multiple of variables with bounded expectations, then the limit has
expectation at least one. -/
private lemma one_le_integral_of_tendsto {Y W : ℕ → Ω → ℝ} {ξ : Ω → ℝ} {K : ℝ}
    (hY : ∀ n, Integrable (Y n) P) (hY0 : ∀ n ω, 0 ≤ Y n ω) (hY1 : ∀ n, ∫ ω, Y n ω ∂P = 1)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (ξ ω))) (hξ : Integrable ξ P)
    (hW : ∀ n, Integrable (W n) P) (hW0 : ∀ n ω, 0 ≤ W n ω) (hWK : ∀ n, ∫ ω, W n ω ∂P ≤ K)
    (hdom : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ᵐ ω ∂P, Y n ω ≤ C + δ * W n ω) :
    1 ≤ ∫ ω, ξ ω ∂P := by
  have hbound (δ : ℝ) (hδ : 0 < δ) : 1 - δ * K ≤ ∫ ω, ξ ω ∂P := by
    obtain ⟨C, hC, hdomC⟩ := hdom δ hδ
    have hmin (n : ℕ) : Integrable (fun ω ↦ min (Y n ω) C) P := (hY n).inf (integrable_const C)
    have hge (n : ℕ) : 1 - δ * K ≤ ∫ ω, min (Y n ω) C ∂P := by
      have h : ∫ ω, Y n ω ∂P ≤ ∫ ω, (min (Y n ω) C + δ * W n ω) ∂P := by
        refine integral_mono_ae (hY n) ((hmin n).add ((hW n).const_mul δ)) ?_
        filter_upwards [hdomC n] with ω hω
        rcases le_total (Y n ω) C with h | h
        · rw [min_eq_left h]
          linarith [mul_nonneg hδ.le (hW0 n ω)]
        · rw [min_eq_right h]
          exact hω
      rw [hY1, integral_add (hmin n) ((hW n).const_mul δ), integral_const_mul] at h
      linarith [mul_le_mul_of_nonneg_left (hWK n) hδ.le]
    have ht : Tendsto (fun n ↦ ∫ ω, min (Y n ω) C ∂P) atTop (𝓝 (∫ ω, min (ξ ω) C ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun n ↦ (hmin n).aestronglyMeasurable) (integrable_const C) (fun n ↦ .of_forall fun ω ↦ ?_)
        (hlim.mono fun ω h ↦ h.min tendsto_const_nhds)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hY0 n ω) hC)]
      exact min_le_right _ _
    exact (ge_of_tendsto' ht hge).trans
      (integral_mono_ae (hξ.inf (integrable_const C)) hξ (.of_forall fun ω ↦ min_le_left _ _))
  have ht : Tendsto (fun δ : ℝ ↦ 1 - δ * K) (𝓝[>] 0) (𝓝 (1 - 0 * K)) :=
    ((by fun_prop : Continuous fun δ : ℝ ↦ 1 - δ * K).tendsto 0).mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto ht (eventually_mem_nhdsWithin.mono hbound)
  simpa using h

omit [𝓕.IsRightContinuous] [IsProbabilityMeasure P] in
/-- A stopped process at time `t` is the value at the optional time `min t τ`. -/
private lemma stoppedValueWithTop_min_coe (Z : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    stoppedValueWithTop Z ξ (fun ω ↦ min (t : WithTop ℝ≥0) (τ ω)) = stoppedProcess Z τ t := by
  funext ω
  have h : min (t : WithTop ℝ≥0) (τ ω) = ((min (t : WithTop ℝ≥0) (τ ω)).untopA : WithTop ℝ≥0) :=
    (coe_untopA_min t (τ ω)).symm
  change ((min (t : WithTop ℝ≥0) (τ ω)).map fun s ↦ Z s ω).untopD (ξ ω) = _
  rw [h]
  rfl

/-- The terminal value of a nonnegative continuous local martingale with initial value one is
integrable, and its expectation is at most one. -/
private lemma integrable_terminal_and_integral_le_one (h𝓕 : 𝓕.IsCompleteFor P)
    {Z : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} (hZ : IsContinuousLocalMartingale 𝓕 P Z)
    (hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (hnonneg : ∀ t ω, 0 ≤ Z t ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Z t ω) atTop (𝓝 (ξ ω))) (hξ : ∀ ω, 0 ≤ ξ ω) :
    Integrable ξ P ∧ ∫ ω, ξ ω ∂P ≤ 1 := by
  have htop : IsStoppingTime 𝓕 (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := fun t ↦ by simp
  have h := lintegral_stoppedValueWithTop_le_one h𝓕 hZ hZ0 hnonneg hlim htop
  exact integrable_and_integral_le_one_of_lintegral h.2 (.of_forall hξ) h.1

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The exponential of a path that starts at zero, with a bracket that starts at zero, starts at
one. -/
private lemma realExponential_zero {M R : ℝ≥0 → Ω → ℝ} (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hR0 : ∀ᵐ ω ∂P, R 0 ω = 0) : ∀ᵐ ω ∂P, realExponential M R 0 ω = 1 := by
  filter_upwards [hM0, hR0] with ω h1 h2
  simp [realExponential, h1, h2]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The exponential converges when the path and its bracket converge. -/
private lemma tendsto_realExponential {M R : ℝ≥0 → Ω → ℝ} {L r : Ω → ℝ}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (L ω)))
    (hr : ∀ᵐ ω ∂P, Tendsto (fun t ↦ R t ω) atTop (𝓝 (r ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ realExponential M R t ω) atTop (𝓝 (Real.exp (L ω - r ω / 2))) := by
  filter_upwards [hL, hr] with ω h1 h2
  exact (Real.continuous_exp.tendsto _).comp (h1.sub (h2.div_const 2))

/-- For `0 < l < 1`, the exponential of `l M` has a terminal value of expectation one, if
`exp ([M]_∞ / 2)` is integrable. -/
private lemma integral_terminal_scaled_eq_one (h𝓕 : 𝓕.IsCompleteFor P) {M R : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hR : IsCovariation 𝓕 P M M R)
    {L r : Ω → ℝ} (hL : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (L ω)))
    (hr : ∀ᵐ ω ∂P, Tendsto (fun t ↦ R t ω) atTop (𝓝 (r ω))) (hle : ∀ᵐ ω ∂P, ∀ t, R t ω ≤ r ω)
    (hH : Integrable (fun ω ↦ Real.exp (r ω / 2)) P) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    Integrable (fun ω ↦ Real.exp (l * L ω - l ^ 2 * r ω / 2)) P ∧
      ∫ ω, Real.exp (l * L ω - l ^ 2 * r ω / 2) ∂P = 1 := by
  have hlM : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ l * M t ω) :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.const_mul hM l
  have hcov : IsCovariation 𝓕 P (fun t ω ↦ l * M t ω) (fun t ω ↦ l * M t ω) (fun t ω ↦ l ^ 2 * R t ω) := by
    have h1 := Kallenberg.Internal.StochasticCalculus.isCovariation_linear h𝓕 hM hM hM hR hR l 0
    simp only [zero_mul, add_zero] at h1
    have h2 := Kallenberg.Internal.StochasticCalculus.isCovariation_linear_right h𝓕 hlM hM hM h1 h1 l 0
    simp only [zero_mul, add_zero, ← mul_assoc, ← pow_two] at h2
    exact h2
  let Z : ℝ≥0 → Ω → ℝ := realExponential (fun t ω ↦ l * M t ω) (fun t ω ↦ l ^ 2 * R t ω)
  let E : ℝ≥0 → Ω → ℝ := realExponential M R
  let ξ : Ω → ℝ := fun ω ↦ Real.exp (l * L ω - l ^ 2 * r ω / 2)
  have hZ : IsContinuousLocalMartingale 𝓕 P Z := isContinuousLocalMartingale_realExponential h𝓕 hlM hcov
  have hE : IsContinuousLocalMartingale 𝓕 P E := isContinuousLocalMartingale_realExponential h𝓕 hM hR
  have hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 1 :=
    realExponential_zero (hM0.mono fun ω h ↦ by simp [h]) hcov.zero
  have hE0 : ∀ᵐ ω ∂P, E 0 ω = 1 := realExponential_zero hM0 hR.zero
  have hZpos : ∀ t ω, 0 ≤ Z t ω := fun _ _ ↦ (Real.exp_pos _).le
  have hEpos : ∀ t ω, 0 ≤ E t ω := fun _ _ ↦ (Real.exp_pos _).le
  have hZlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Z t ω) atTop (𝓝 (ξ ω)) :=
    tendsto_realExponential (hL.mono fun ω h ↦ h.const_mul l) (hr.mono fun ω h ↦ h.const_mul (l ^ 2))
  have hElim := tendsto_realExponential hL hr
  have hξ := integrable_terminal_and_integral_le_one h𝓕 hZ hZ0 hZpos hZlim fun ω ↦ (Real.exp_pos _).le
  refine ⟨hξ.1, le_antisymm hξ.2 ?_⟩
  obtain ⟨τ, hτ, hmart⟩ := hZ.toIsLocalMartingale.exists_localizing
  have hZ0int : Integrable (Z 0) P :=
    (integrable_const (1 : ℝ)).congr (hZ0.mono fun ω h ↦ h.symm)
  have hstop (n : ℕ) : Martingale (stoppedProcess Z (τ n)) 𝓕 P :=
    martingale_stoppedProcess_of_isLocalMartingale h𝓕 hZ.toIsLocalMartingale hZ0int
      (hZ.continuous.mono fun ω h ↦ h.isRightContinuous) hτ hmart n
  have hEstop (n : ℕ) : Integrable (stoppedProcess E (τ n) (n : ℝ≥0)) P ∧
      ∫ ω, stoppedProcess E (τ n) (n : ℝ≥0) ω ∂P ≤ 1 := by
    have h := lintegral_stoppedValueWithTop_le_one h𝓕 hE hE0 hEpos hElim
      ((isStoppingTime_const 𝓕 (n : ℝ≥0)).min (hτ.isStoppingTime n))
    rw [stoppedValueWithTop_min_coe] at h
    exact integrable_and_integral_le_one_of_lintegral h.2 (.of_forall fun ω ↦ hEpos _ _) h.1
  refine one_le_integral_of_tendsto (Y := fun n ↦ stoppedProcess Z (τ n) (n : ℝ≥0))
    (W := fun n ω ↦ stoppedProcess E (τ n) (n : ℝ≥0) ω + Real.exp (r ω / 2))
    (K := 1 + ∫ ω, Real.exp (r ω / 2) ∂P)
    (fun n ↦ (hstop n).integrable _) (fun n ω ↦ hZpos _ _) (fun n ↦ ?_) ?_ hξ.1
    (fun n ↦ (hEstop n).1.add hH) (fun n ω ↦ add_nonneg (hEpos _ _) (Real.exp_pos _).le) (fun n ↦ ?_) ?_
  · have hset := (hstop n).setIntegral_eq (show (0 : ℝ≥0) ≤ (n : ℝ≥0) from zero_le) MeasurableSet.univ
    simp only [setIntegral_univ] at hset
    rw [← hset]
    calc ∫ ω, stoppedProcess Z (τ n) 0 ω ∂P = ∫ _ : Ω, (1 : ℝ) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hZ0] with ω hω
          simpa only [stoppedProcess_zero_time] using hω
      _ = 1 := by simp
  · have h := tendsto_stoppedProcess_stoppedProcess_nat (P := P) hτ.tendsto_top hZlim (fun _ ↦ ⊤)
    have heq (X : ℝ≥0 → Ω → ℝ) : stoppedProcess X (fun _ ↦ ⊤) = X := by
      funext t ω
      change X (min (t : WithTop ℝ≥0) ⊤).untopA ω = X t ω
      rw [untopA_min_top]
    simp only [heq] at h
    exact h
  · rw [integral_add (hEstop n).1 hH]
    linarith [(hEstop n).2]
  · intro δ hδ
    have hne : (1 - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.2 hl1).ne'
    refine ⟨Real.exp (-(l * (2 - l) * Real.log δ) / (1 - l) ^ 2), (Real.exp_pos _).le, fun n ↦ ?_⟩
    filter_upwards [hle] with ω hω
    let s : ℝ≥0 := (min ((n : ℝ≥0) : WithTop ℝ≥0) (τ n ω)).untopA
    have h := exp_interpolation_le (c := -(l * (2 - l) * Real.log δ) / (1 - l) ^ 2) (d := Real.log δ)
      hl0.le hl1.le (by rw [mul_div_cancel₀ _ hne]; ring) (M s ω) (R s ω)
    rw [Real.exp_log hδ] at h
    have hmono : Real.exp (R s ω / 2) ≤ Real.exp (r ω / 2) := Real.exp_le_exp.2 (by linarith [hω s])
    change Real.exp (l * M s ω - l ^ 2 * R s ω / 2) ≤
      _ + δ * (Real.exp (M s ω - R s ω / 2) + Real.exp (r ω / 2))
    linarith [mul_le_mul_of_nonneg_left hmono hδ.le]

/-- [kallenberg2021], Theorem 19.24 (Novikov): let `M` be a real continuous local martingale with
`M_0 = 0` and `R = [M]`. If `E exp ([M]_∞ / 2) < ∞`, then `𝓔(M) = exp (M - [M] / 2)` is a uniformly
integrable martingale. The variable `[M]_∞` has values in `[0, ∞]`, and `exp ∞ = ∞`. -/
theorem martingale_and_uniformIntegrable_realExponential (h𝓕 : 𝓕.IsCompleteFor P) {M R : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hR : IsCovariation 𝓕 P M M R)
    (hint : ∫⁻ ω, halfExp (terminalValue R ω) ∂P < ∞) :
    Martingale (realExponential M R) 𝓕 P ∧ UniformIntegrable (realExponential M R) 1 P := by
  have hP : P.IsComplete := h𝓕.isComplete
  have hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ R t ω :=
    (Kallenberg.Internal.StochasticCalculus.isCovariation_self_monotone h𝓕 hM).1 R hR
  have hRad : StronglyAdapted 𝓕 R :=
    Kallenberg.Internal.StochasticCalculus.stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hR
  have hTmeas : AEMeasurable (terminalValue R) P :=
    aemeasurable_terminalValue_of_ae_mono (fun t ↦ ((hRad t).mono (𝓕.le t)).measurable.aemeasurable) hmono
  have hfin : ∀ᵐ ω ∂P, terminalValue R ω < ⊤ := by
    filter_upwards [ae_lt_top' (measurable_halfExp.comp_aemeasurable hTmeas) hint.ne] with ω hω
    refine lt_top_iff_ne_top.2 fun h ↦ hω.ne ?_
    rw [Function.comp_apply, h]
    exact halfExp_top_and_halfExp_coe.1
  let r : Ω → ℝ := fun ω ↦ (terminalValue R ω).toReal
  let L : Ω → ℝ := fun ω ↦ limUnder atTop fun t ↦ M t ω
  have hL : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (L ω)) := by
    filter_upwards [ae_tendsto_of_terminalValue_lt_top h𝓕 hM hR, hfin] with ω h1 h2
    exact tendsto_nhds_limUnder (h1 h2)
  have hle : ∀ᵐ ω ∂P, ∀ t, R t ω ≤ r ω := by
    filter_upwards [hfin] with ω hω t
    exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 (le_iSup (fun s ↦ ENNReal.ofReal (R s ω)) t)
  have hr : ∀ᵐ ω ∂P, Tendsto (fun t ↦ R t ω) atTop (𝓝 (r ω)) := by
    filter_upwards [hle, hmono, hR.zero] with ω h1 h2 h3
    refine tendsto_atTop_isLUB h2 ⟨by rintro _ ⟨t, rfl⟩; exact h1 t, fun b hb ↦ ?_⟩
    have hb' (t : ℝ≥0) : R t ω ≤ b := hb (Set.mem_range_self t)
    exact ENNReal.toReal_le_of_le_ofReal (h3 ▸ hb' 0)
      (iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (hb' t))
  have hH : Integrable (fun ω ↦ Real.exp (r ω / 2)) P := by
    refine ⟨(Real.measurable_exp.comp_aemeasurable (hTmeas.ennreal_toReal.div_const 2)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ (Real.exp_pos _).le)).2 (lt_of_le_of_lt ?_ hint)⟩
    exact lintegral_mono fun ω ↦ ofReal_exp_le_halfExp ENNReal.ofReal_toReal_le
  have hE : IsContinuousLocalMartingale 𝓕 P (realExponential M R) :=
    isContinuousLocalMartingale_realExponential h𝓕 hM hR
  have hE0 : ∀ᵐ ω ∂P, realExponential M R 0 ω = 1 := realExponential_zero hM0 hR.zero
  have hElim := tendsto_realExponential hL hr
  have hξ := (integrable_terminal_and_integral_le_one h𝓕 hE hE0 (fun _ _ ↦ (Real.exp_pos _).le) hElim
    fun ω ↦ (Real.exp_pos _).le).1
  refine martingale_of_integral_terminal_eq_one h𝓕 hE hE0 (fun _ _ ↦ (Real.exp_pos _).le) hElim hξ
    (fun ω ↦ (Real.exp_pos _).le) ?_
  let l : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hl0 (n : ℕ) : 0 < l n := by
    have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])
    exact sub_pos.2 this
  have hl1 (n : ℕ) : l n < 1 := sub_lt_self _ (by positivity)
  have hl : Tendsto l atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [sub_zero] using h.const_sub 1
  have hone (n : ℕ) := integral_terminal_scaled_eq_one h𝓕 hM hM0 hR hL hr hle hH (hl0 n) (hl1 n)
  have hconv : Tendsto (fun n ↦ ∫ ω, Real.exp (l n * L ω - l n ^ 2 * r ω / 2) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (L ω - r ω / 2) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ 1 + (Real.exp (L ω - r ω / 2) + Real.exp (r ω / 2)))
      (fun n ↦ (hone n).1.aestronglyMeasurable) ((integrable_const 1).add (hξ.add hH))
      (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simpa using exp_interpolation_le (c := 0) (d := 0) (hl0 n).le (hl1 n).le (by ring) (L ω) (r ω)
    · have hc : Continuous fun a : ℝ ↦ Real.exp (a * L ω - a ^ 2 * r ω / 2) := by fun_prop
      simpa only [Function.comp_def, one_mul, one_pow] using (hc.tendsto 1).comp hl
  simp only [(hone _).2] at hconv
  exact (tendsto_nhds_unique hconv tendsto_const_nhds)

end Kallenberg.Internal.BrownianCalculus
