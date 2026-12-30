/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.InverseClock
public import Kallenberg.Internal.BrownianCalculus.ComplexExponentialMartingale
public import Kallenberg.Internal.BrownianCalculus.IsotropicMartingales
public import Kallenberg.Internal.BrownianCalculus.LevyBrownianCriterion
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.UniformIntegrability
public import Kallenberg.Martingale.ContinuousTime

/-! # Auxiliary results

Time change of an isotropic local martingale, and the case of an infinite rate.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.TimeChange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

/-! ### Continuity of a path read along a continuous clock -/

/-- Let `c` be a continuous nondecreasing clock with `c 0 = 0` and let `w ∘ c = f` be continuous. If
`w` takes the value `L` at the levels that the clock does not reach, and `f` tends to `L` when there
are such levels, then `w` is continuous. -/
private lemma continuous_of_comp_clock {E : Type*} [TopologicalSpace E] [T2Space E] {c : ℝ≥0 → ℝ≥0} {f w : ℝ≥0 → E} {L : E}
    (hc : Continuous c) (hmono : Monotone c) (h0 : c 0 = 0) (hf : Continuous f) (hw : ∀ t, w (c t) = f t)
    (hL : ∀ s, (∀ t, c t ≠ s) → w s = L ∧ Tendsto f atTop (𝓝 L)) : Continuous w := by
  have hrange : ∀ T s, s ≤ c T → ∃ t ≤ T, c t = s := by
    intro T s hs
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ T) hc.continuousOn
      (show s ∈ Set.Icc (c 0) (c T) from ⟨by rw [h0]; exact zero_le, hs⟩)
    exact ⟨t, ht.2, hts⟩
  have hcpt : ∀ T, ContinuousOn w (Set.Iic (c T)) := by
    intro T
    rw [continuousOn_iff_isClosed]
    intro A hA
    refine ⟨c '' (Set.Icc 0 T ∩ f ⁻¹' A), ((isCompact_Icc.inter_right (hA.preimage hf)).image hc).isClosed, ?_⟩
    ext s
    constructor
    · rintro ⟨hsA, hs⟩
      obtain ⟨t, htT, rfl⟩ := hrange T s hs
      refine ⟨⟨t, ⟨⟨zero_le, htT⟩, ?_⟩, rfl⟩, hs⟩
      have hsA' : w (c t) ∈ A := hsA
      rwa [hw] at hsA'
    · rintro ⟨⟨t, ⟨-, htA⟩, rfl⟩, hs⟩
      refine ⟨?_, hs⟩
      have htA' : f t ∈ A := htA
      rwa [← hw] at htA'
  rw [continuous_iff_continuousAt]
  intro s₀
  by_cases hs₀ : ∃ T, s₀ < c T
  · obtain ⟨T, hT⟩ := hs₀
    exact (hcpt T).continuousAt (Iic_mem_nhds hT)
  push Not at hs₀
  obtain ⟨-, hflim⟩ := hL (s₀ + 1) fun t ht ↦ by
    have h1 := hs₀ t
    rw [ht] at h1
    exact absurd h1 (not_le.2 (lt_add_one s₀))
  have hclaim : ∀ U ∈ 𝓝 L, ∃ T, ∀ s, c T ≤ s → w s ∈ U := by
    intro U hU
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hflim.eventually hU)
    refine ⟨T, fun s hs ↦ ?_⟩
    by_cases hsr : ∃ t, c t = s
    · obtain ⟨t, rfl⟩ := hsr
      rcases le_total T t with h | h
      · rw [hw]
        exact hT t h
      · rw [le_antisymm (hmono h) hs, hw]
        exact hT T le_rfl
    · push Not at hsr
      rw [(hL s hsr).1]
      exact mem_of_mem_nhds hU
  have hws₀ : w s₀ = L := by
    by_contra hne
    obtain ⟨T, hT⟩ := hclaim {w s₀}ᶜ (isOpen_compl_singleton.mem_nhds fun h ↦ hne h.symm)
    exact hT s₀ (hs₀ T) rfl
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · by_cases hT : ∃ T, c T = s₀
    · obtain ⟨T, rfl⟩ := hT
      exact hcpt T (c T) Set.self_mem_Iic
    · push Not at hT
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, hws₀]
      intro U hU
      obtain ⟨T, h⟩ := hclaim U hU
      exact mem_map.2 (mem_of_superset (Ici_mem_nhds (lt_of_le_of_ne (hs₀ T) (hT T))) h)
  · rw [ContinuousWithinAt, hws₀]
    intro U hU
    obtain ⟨T, h⟩ := hclaim U hU
    exact mem_map.2 (mem_of_superset self_mem_nhdsWithin fun s hs ↦ h s ((hs₀ T).trans hs))

/-! ### Values at possibly infinite times -/

section Values

variable {Ω E : Type*}

/-- The value at a finite time. -/
private lemma stoppedValueWithTop_of_eq_coe {X : ℝ≥0 → Ω → E} {L : Ω → E} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0}
    (h : τ ω = t) : stoppedValueWithTop X L τ ω = X t ω := by
  rw [stoppedValueWithTop, h]
  rfl

/-- The value at an infinite time. -/
private lemma stoppedValueWithTop_of_eq_top {X : ℝ≥0 → Ω → E} {L : Ω → E} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : τ ω = ⊤) : stoppedValueWithTop X L τ ω = L ω := by
  simp [stoppedValueWithTop, h]

/-- A stopped path tends to the value at the time, when this value at infinity is the limit of the
path. -/
private lemma tendsto_stoppedProcess [TopologicalSpace E] {X : ℝ≥0 → Ω → E} {L : Ω → E} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : τ ω = ⊤ → Tendsto (fun t ↦ X t ω) atTop (𝓝 (L ω))) :
    Tendsto (fun t ↦ stoppedProcess X τ t ω) atTop (𝓝 (stoppedValueWithTop X L τ ω)) := by
  cases hτ : τ ω with
  | top =>
    rw [stoppedValueWithTop_of_eq_top hτ]
    refine (h hτ).congr fun t ↦ ?_
    rw [stoppedProcess_eq_of_le (by rw [hτ]; exact le_top)]
  | coe a =>
    rw [stoppedValueWithTop_of_eq_coe hτ]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop a] with t ht
    rw [stoppedProcess_eq_of_ge (by rw [hτ]; exact WithTop.coe_le_coe.2 ht), hτ, WithTop.untopA_coe_nnreal]

/-- Stopping at `τ` does not change the value at an earlier time `σ`, if the value at infinity is
the one at `τ`. -/
private lemma stoppedValueWithTop_stoppedProcess {X : ℝ≥0 → Ω → E} {L : Ω → E} {σ τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : σ ω ≤ τ ω) :
    stoppedValueWithTop (stoppedProcess X τ) (stoppedValueWithTop X L τ) σ ω = stoppedValueWithTop X L σ ω := by
  cases hσ : σ ω with
  | top =>
    rw [stoppedValueWithTop_of_eq_top hσ, stoppedValueWithTop_of_eq_top hσ, stoppedValueWithTop_of_eq_top]
    rw [hσ] at h
    exact top_le_iff.1 h
  | coe a =>
    rw [stoppedValueWithTop_of_eq_coe hσ, stoppedValueWithTop_of_eq_coe hσ, stoppedProcess_eq_of_le (by rwa [hσ] at h)]

end Values

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-! ### Optional sampling at possibly infinite times -/

section Sampling

/-- The positive parts of a family dominated by an integrable variable are uniformly integrable. -/
private lemma uniformIntegrable_posPart_of_dominated {X : ℝ≥0 → Ω → ℝ} {G : Ω → ℝ} (hG : Integrable G P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hb : ∀ᵐ ω ∂P, ∀ t, ‖X t ω‖ ≤ G ω) :
    UniformIntegrable (fun t ω ↦ (X t ω)⁺) 1 P := by
  have hmeas : ∀ t, AEStronglyMeasurable (fun ω ↦ (X t ω)⁺) P := fun t ↦
    continuous_posPart.comp_aestronglyMeasurable (hX t)
  refine uniformIntegrable_of (p := 1) le_rfl ENNReal.one_ne_top hmeas fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := (memLp_one_iff_integrable.2 hG).eLpNorm_indicator_norm_ge_le hε
  refine ⟨K.toNNReal, fun t ↦ le_trans (eLpNorm_mono_ae_real ?_ ?_) hK⟩
  · exact (hmeas t).indicator₀ (nullMeasurableSet_le aemeasurable_const (hmeas t).nnnorm.aemeasurable)
  · filter_upwards [hb] with ω hω
    have hG0 : 0 ≤ G ω := (norm_nonneg _).trans (hω t)
    have hle : ‖(X t ω)⁺‖ ≤ G ω := by
      rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _)]
      refine le_trans ?_ (hω t)
      rw [posPart_def]
      exact sup_le (le_abs_self _) (abs_nonneg _)
    by_cases h : K.toNNReal ≤ ‖(X t ω)⁺‖₊
    · have h1 : K ≤ ‖(X t ω)⁺‖ := Real.toNNReal_le_iff_le_coe.1 h
      have h2 : K ≤ (‖G ω‖₊ : ℝ) := by
        rw [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hG0]
        exact h1.trans hle
      rw [Set.indicator_of_mem (by exact h), Set.indicator_of_mem (by exact h2)]
      exact hle
    · rw [Set.indicator_of_notMem (by exact h), norm_zero]
      exact Set.indicator_apply_nonneg fun _ ↦ hG0

variable [𝓕.IsRightContinuous]

/-- Optional sampling at one possibly infinite time, for a continuous martingale dominated by an
integrable variable, with its limit as value at infinity. -/
private lemma condExp_limit_eq_stoppedValueWithTop {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X 𝓕 P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {G : Ω → ℝ} (hG : Integrable G P) (hb : ∀ᵐ ω ∂P, ∀ t, ‖X t ω‖ ≤ G ω)
    {ξ : Ω → ℝ} (hξ : ∀ᵐ ω ∂P, Tendsto (fun t ↦ X t ω) atTop (𝓝 (ξ ω))) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    P[ξ | hσ.ambientSpace] =ᵐ[P] stoppedValueWithTop X ξ σ := by
  have key : ∀ {Y : ℝ≥0 → Ω → ℝ}, Martingale Y 𝓕 P → (∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) →
      (∀ᵐ ω ∂P, ∀ t, ‖Y t ω‖ ≤ G ω) → ∀ {η : Ω → ℝ}, (∀ᵐ ω ∂P, Tendsto (fun t ↦ Y t ω) atTop (𝓝 (η ω))) →
      stoppedValueWithTop Y η σ ≤ᵐ[P] P[η | hσ.ambientSpace] := by
    intro Y hY hYc hYb η hη
    have hUI := uniformIntegrable_posPart_of_dominated hG (fun t ↦ (hY.integrable t).aestronglyMeasurable) hYb
    obtain ⟨ζ, -, hζ, hsample⟩ := ((Kallenberg.submartingale_uniformIntegrable_posPart_tfae hY.submartingale
      (hYc.mono fun ω h ↦ h.isRightContinuous)).out 1 2).1 hUI
    have hζη : ζ =ᵐ[P] η := by
      filter_upwards [hζ, hη] with ω h1 h2 using tendsto_nhds_unique h1 h2
    have htop : IsStoppingTime 𝓕 fun _ : Ω ↦ (⊤ : WithTop ℝ≥0) := (isLocalizingSequence_const_top 𝓕 P).isStoppingTime 0
    have h1 := (hsample σ (fun _ ↦ ⊤) hσ htop).2
    have h2 : stoppedValueWithTop Y ζ (fun _ ↦ ⊤) = ζ := by
      funext ω
      exact stoppedValueWithTop_of_eq_top rfl
    rw [h2] at h1
    filter_upwards [h1, condExp_congr_ae (m := hσ.ambientSpace) hζη, hζη] with ω h3 h4 h5
    rw [h4] at h3
    refine le_trans (le_of_eq ?_) h3
    simp [stoppedValueWithTop, h5]
  have h1 := key hX hc hb hξ
  have h2 := key hX.neg (hc.mono fun ω h ↦ h.neg) (hb.mono fun ω h t ↦ by simpa using h t)
    (η := -ξ) (hξ.mono fun ω h ↦ h.neg)
  filter_upwards [h1, h2, condExp_neg (μ := P) ξ hσ.ambientSpace] with ω h3 h4 h5
  refine le_antisymm ?_ h3
  rw [h5] at h4
  have h6 : stoppedValueWithTop (-X) (-ξ) σ ω = -stoppedValueWithTop X ξ σ ω := by
    cases h : σ ω with
    | top => rw [stoppedValueWithTop_of_eq_top h, stoppedValueWithTop_of_eq_top h]; rfl
    | coe a => rw [stoppedValueWithTop_of_eq_coe h, stoppedValueWithTop_of_eq_coe h]; rfl
  rw [h6] at h4
  exact neg_le_neg_iff.1 h4

/-- A process sampled along the inverse clock is a martingale for the filtration of the inverse
clock, if the processes stopped at the inverse clock are continuous martingales, each dominated by
an integrable variable, with the sampled variables as limits. -/
private lemma martingale_sampled (h𝓕 : 𝓕.IsCompleteFor P) {C X : ℝ≥0 → Ω → ℝ} {L : Ω → ℝ}
    (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hX : ∀ u : ℝ≥0, Martingale (stoppedProcess X (inverseRate C u)) 𝓕 P)
    (hb : ∀ u : ℝ≥0, ∃ G : Ω → ℝ, Integrable G P ∧ ∀ᵐ ω ∂P, ∀ t, ‖stoppedProcess X (inverseRate C u) t ω‖ ≤ G ω)
    (hL : ∀ u : ℝ≥0, ∀ᵐ ω ∂P, inverseRate C u ω = ⊤ → Tendsto (fun t ↦ X t ω) atTop (𝓝 (L ω))) :
    Martingale (fun (s : ℝ≥0) ↦ stoppedValueWithTop X L (inverseRate C s)) (inverseRateFiltration 𝓕 C hτ) P := by
  have key : ∀ s u : ℝ≥0, s ≤ u → P[stoppedValueWithTop X L (inverseRate C u) | inverseRateFiltration 𝓕 C hτ s] =ᵐ[P]
      stoppedValueWithTop X L (inverseRate C s) := by
    intro s u hsu
    obtain ⟨G, hG, hbG⟩ := hb u
    have h1 := condExp_limit_eq_stoppedValueWithTop (hX u)
      (hc.mono fun ω h ↦ continuous_stoppedProcess h _) hG hbG ((hL u).mono fun ω h ↦ tendsto_stoppedProcess h) (hτ s)
    refine h1.trans (.of_forall fun ω ↦ ?_)
    exact stoppedValueWithTop_stoppedProcess (monotone_inverseRate C ω (NNReal.coe_le_coe.2 hsu))
  refine ⟨fun s ↦ ?_, key⟩
  exact stronglyMeasurable_of_ae_eq (isCompleteFor_inverseRateFiltration h𝓕 hτ) stronglyMeasurable_condExp (key s s le_rfl)

end Sampling

/-! ### Flatness of a local martingale where its bracket is flat -/

section Flat

variable [𝓕.IsRightContinuous]

/-- A continuous local martingale started at `0` vanishes as long as its bracket vanishes. -/
private lemma ae_eq_zero_of_covariation_eq_zero (h𝓕 : 𝓕.IsCompleteFor P) {N Q : ℝ≥0 → Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hQ : IsCovariation 𝓕 P N N Q) :
    ∀ᵐ ω ∂P, ∀ t, Q t ω = 0 → N t ω = 0 := by
  have hmono := (isCovariation_self_monotone h𝓕 hN).1 Q hQ
  have hQad : Adapted 𝓕 Q := (stronglyAdapted_of_isCovariation hN.stronglyAdapted hN.stronglyAdapted hQ).adapted
  obtain ⟨hτ, hval⟩ := isStoppingTime_inverseRate h𝓕 hQad hQ.continuous hmono hQ.zero
  have hstop := isContinuousLocalMartingale_stoppedProcess h𝓕 hN (hτ 0)
  have hcov := (isCovariation_stoppedProcess h𝓕 hN hN hQ (hτ 0)).2
  have hQ0 : ∀ᵐ ω ∂P, ∀ t, stoppedProcess Q (inverseRate Q (0 : ℝ≥0)) t ω = 0 := by
    filter_upwards [hval, hmono, hQ.zero] with ω h1 h2 h3 t
    have hnn : ∀ r, 0 ≤ Q r ω := fun r ↦ by
      rw [← h3]
      exact h2 zero_le
    rcases le_total (inverseRate Q (0 : ℝ≥0) ω) t with h | h
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
      rw [stoppedProcess_eq_of_ge h, ← ha, WithTop.untopA_coe_nnreal, (h1 0).2 a ha.symm]
      rfl
    · rw [stoppedProcess_eq_of_le h]
      rcases h.lt_or_eq with h | h
      · refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (hnn t)
        exact absurd h (not_lt.2 (sInf_le ⟨t, by simpa using hlt, rfl⟩))
      · rw [(h1 0).2 t h.symm]
        rfl
  have hzero : ∀ t, stoppedProcess N (inverseRate Q (0 : ℝ≥0)) t =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    intro t
    have h1 := (lintegral_sq_le_of_covariation h𝓕 hstop (hN0.mono fun ω h ↦ by rw [stoppedProcess_zero_time, h]) hcov).1 t
    have h2 : ∫⁻ ω, ENNReal.ofReal (stoppedProcess Q (inverseRate Q (0 : ℝ≥0)) t ω) ∂P = 0 := by
      rw [lintegral_congr_ae (g := fun _ ↦ 0) (hQ0.mono fun ω h ↦ by
        beta_reduce
        rw [h t, ENNReal.ofReal_zero]), lintegral_zero]
    rw [h2, nonpos_iff_eq_zero, lintegral_eq_zero_iff'] at h1
    · filter_upwards [h1] with ω hω
      have h3 : stoppedProcess N (inverseRate Q (0 : ℝ≥0)) t ω ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
    · exact (((hstop.stronglyAdapted t).mono (𝓕.le t)).measurable.pow_const 2).ennreal_ofReal.aemeasurable
  filter_upwards [indistinguishable_of_forall_ae_eq hstop.continuous (.of_forall fun _ ↦ continuous_const) hzero, hmono]
    with ω h1 h2 t ht
  rw [← h1 t, stoppedProcess_eq_of_le]
  refine le_sInf ?_
  rintro _ ⟨r, hr, rfl⟩
  refine WithTop.coe_le_coe.2 (le_of_not_ge fun hrt ↦ ?_)
  have h3 : Q r ω ≤ Q t ω := h2 hrt
  have h4 : (0 : ℝ) < Q r ω := by simpa using hr
  linarith

/-- [kallenberg2021], Theorem 19.4: almost surely, a real continuous local martingale is constant on
every interval where its quadratic variation is constant. -/
theorem ae_flat_of_covariation_flat (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hQ : IsCovariation 𝓕 P M M Q) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → Q s ω = Q t ω → M s ω = M t ω := by
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ t, Real.toNNReal q ≤ t → Q t ω = Q (Real.toNNReal q) ω →
      M t ω = M (Real.toNNReal q) ω := by
    rw [ae_all_iff]
    intro q
    let c : ℝ≥0 := Real.toNNReal q
    let κ : Ω → WithTop ℝ≥0 := fun _ ↦ (c : WithTop ℝ≥0)
    have hκ : IsStoppingTime 𝓕 κ := isStoppingTime_const 𝓕 c
    have hMκ := isContinuousLocalMartingale_stoppedProcess h𝓕 hM hκ
    obtain ⟨h1, h2⟩ := isCovariation_stoppedProcess h𝓕 hM hM hQ hκ
    have hN : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ 1 * M t ω + (-1) * stoppedProcess M κ t ω :=
      IsContinuousLocalMartingale.add h𝓕 (IsContinuousLocalMartingale.const_mul hM 1)
        (IsContinuousLocalMartingale.const_mul hMκ (-1))
    have h3 := isCovariation_linear h𝓕 hM hMκ hM hQ h1 1 (-1)
    have h4 := isCovariation_linear h𝓕 hM hMκ hMκ (isCovariation_comm.1 h1) h2 1 (-1)
    have h5 := isCovariation_linear_right h𝓕 hN hM hMκ h3 h4 1 (-1)
    filter_upwards [ae_eq_zero_of_covariation_eq_zero h𝓕 hN (.of_forall fun ω ↦ by
      rw [stoppedProcess_zero_time]; ring) h5] with ω hω t hct hQt
    have hge : κ ω ≤ t := WithTop.coe_le_coe.2 hct
    have h6 : ∀ Y : ℝ≥0 → Ω → ℝ, stoppedProcess Y κ t ω = Y c ω := fun Y ↦ by
      rw [stoppedProcess_eq_of_ge hge, WithTop.untopA_coe_nnreal]
    have h7 := hω t (by rw [h6, hQt]; ring)
    rw [h6] at h7
    linarith
  filter_upwards [hrat, hM.continuous, (isCovariation_self_monotone h𝓕 hM).1 Q hQ] with ω h1 h2 h3 s t hst hQst
  by_contra hne
  have hlt : s < t := lt_of_le_of_ne hst fun h ↦ hne (by rw [h])
  have hev : ∀ᶠ r in 𝓝[>] s, M r ω ≠ M t ω :=
    (h2.continuousAt.eventually_ne hne).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hlt).1 hev
  obtain ⟨q, -, hsq, hq⟩ := (NNReal.lt_iff_exists_rat_btwn s (min b t)).1 (lt_min hb hlt)
  have hqt : Real.toNNReal q ≤ t := (hq.trans_le (min_le_right _ _)).le
  refine hsub ⟨hsq, hq.trans_le (min_le_left _ _)⟩ (h1 q t hqt ?_).symm
  exact le_antisymm (by rw [← hQst]; exact h3 hsq.le) (h3 hqt)

end Flat

/-! ### Stopping at the inverse clock -/

section Stopping

variable [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A nonnegative clock stopped at the inverse clock of the level `u` stays in `[0, u]`. -/
private lemma stoppedProcess_inverseRate_mem_Icc {C : ℝ≥0 → Ω → ℝ} {ω : Ω} {u : ℝ≥0} (hnn : ∀ t, 0 ≤ C t ω)
    (h : ∀ t : ℝ≥0, inverseRate C u ω = t → C t ω = u) (t : ℝ≥0) :
    stoppedProcess C (inverseRate C u) t ω ∈ Set.Icc (0 : ℝ) u := by
  refine ⟨hnn _, ?_⟩
  rcases le_total (inverseRate C (u : ℝ) ω) t with ht | ht
  · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
    rw [stoppedProcess_eq_of_ge ht, ← ha, WithTop.untopA_coe_nnreal, h a ha.symm]
  · rw [stoppedProcess_eq_of_le ht]
    rcases ht.lt_or_eq with ht | ht
    · exact not_lt.1 fun hlt ↦ absurd ht (not_lt.2 (sInf_le ⟨t, hlt, rfl⟩))
    · exact (h t ht.symm).le

/-- A continuous local martingale started at `0` and stopped at the inverse clock of its bracket is
dominated by a square integrable variable. -/
private lemma exists_memLp_bound (h𝓕 : 𝓕.IsCompleteFor P) {N C : ℝ≥0 → Ω → ℝ} (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hN0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hC : IsCovariation 𝓕 P N N C) {u : ℝ≥0} (hτ : IsStoppingTime 𝓕 (inverseRate C u))
    (hle : ∀ᵐ ω ∂P, ∀ t, stoppedProcess C (inverseRate C u) t ω ∈ Set.Icc (0 : ℝ) u) :
    ∃ G : Ω → ℝ, MemLp G 2 P ∧ ∀ᵐ ω ∂P, ∀ t, ‖stoppedProcess N (inverseRate C u) t ω‖ ≤ G ω := by
  let Y := stoppedProcess N (inverseRate C u)
  have hY : IsContinuousLocalMartingale 𝓕 P Y := isContinuousLocalMartingale_stoppedProcess h𝓕 hN hτ
  have hcov := (isCovariation_stoppedProcess h𝓕 hN hN hC hτ).2
  have hterm : ∫⁻ ω, terminalValue (stoppedProcess C (inverseRate C u)) ω ∂P ≤ u := by
    calc ∫⁻ ω, terminalValue (stoppedProcess C (inverseRate C u)) ω ∂P ≤ ∫⁻ _, (u : ℝ≥0∞) ∂P := by
          refine lintegral_mono_ae (hle.mono fun ω h ↦ iSup_le fun t ↦ ?_)
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (h t).2
      _ = u := by simp
  have hsq := (lintegral_sq_le_of_covariation h𝓕 hY
    (hN0.mono fun ω h ↦ (stoppedProcess_zero_time N _ ω).trans h) hcov).2
  have hfin : ∫⁻ ω, totalSup Y ω ^ 2 ∂P ≠ ⊤ :=
    (hsq.trans_lt (ENNReal.mul_lt_top (by simp) (hterm.trans_lt ENNReal.coe_lt_top))).ne
  have hmeas : AEMeasurable (totalSup Y) P := aemeasurable_totalSup Y
    (fun t ↦ ((hY.stronglyAdapted t).mono (𝓕.le t)).measurable.aemeasurable)
    (hY.continuous.mono fun ω h ↦ h.isRightContinuous)
  refine ⟨fun ω ↦ (totalSup Y ω).toReal, ?_, ?_⟩
  · refine (memLp_two_iff_integrable_sq hmeas.ennreal_toReal.aestronglyMeasurable).2 ?_
    simpa only [ENNReal.toReal_pow] using integrable_toReal_of_lintegral_ne_top (hmeas.pow_const 2) hfin
  · filter_upwards [ae_lt_top' (hmeas.pow_const 2) hfin] with ω hω t
    have hlt : totalSup Y ω ≠ ⊤ := fun h ↦ by simp [h] at hω
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hlt (le_iSup (fun t ↦ ‖Y t ω‖ₑ) t)

end Stopping

/-! ### The time change of an isotropic local martingale -/

section TimeChange

variable [𝓕.IsRightContinuous] {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → ℝ}

/-- The rate of an isotropic continuous local martingale in `ℝ^d`, `d ≥ 1`, is adapted and almost
surely continuous, nondecreasing and `0` at time `0`. -/
theorem IsIsotropicWithRate.rate_regular [NeZero d] (h𝓕 : 𝓕.IsCompleteFor P) (hM : IsIsotropicWithRate 𝓕 P M C) :
    Adapted 𝓕 C ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ C t ω) ∧ (∀ᵐ ω ∂P, Monotone fun t ↦ C t ω) ∧ ∀ᵐ ω ∂P, C 0 ω = 0 := by
  have h1 := (isContinuousLocalMartingale_euclidean_iff h𝓕).1 hM.isContinuousLocalMartingale 0
  have h2 := hM.isCovariation_self 0
  exact ⟨(stronglyAdapted_of_isCovariation h1.stronglyAdapted h1.stronglyAdapted h2).adapted, h2.continuous,
    (isCovariation_self_monotone h𝓕 h1).1 C h2, h2.zero⟩

/-- [kallenberg2021], Theorem 19.4: the time change of an isotropic continuous local martingale by
the inverse of its rate `C`, without assumption on `C_∞`. For the filtration `𝓖 s = 𝓕_{τ_s}` there
is an isotropic continuous local martingale `W`, `0` at time `0`, with rate `min (s, C_∞)`, such
that almost surely `W_s = M_{τ_s}` if `τ_s < ∞`, `W_s = lim_t M_t` if `τ_s = ∞`, and `M_t = W_{C_t}`
for all `t`. -/
theorem isIsotropicWithRate_timeChange [NeZero d] (h𝓕 : 𝓕.IsCompleteFor P) (hM : IsIsotropicWithRate 𝓕 P M C)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) :
    ∃ W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsIsotropicWithRate (inverseRateFiltration 𝓕 C hτ) P W (fun s ω ↦ (min (s : ℝ≥0∞) (terminalValue C ω)).toReal) ∧
        (∀ᵐ ω ∂P, W 0 ω = 0) ∧
          ∀ᵐ ω ∂P, (∀ s t : ℝ≥0, inverseRate C s ω = t → W s ω = M t ω) ∧
            (∀ s : ℝ≥0, inverseRate C s ω = ⊤ → Tendsto (fun t ↦ M t ω) atTop (𝓝 (W s ω))) ∧
              ∀ t, M t ω = W (C t ω).toNNReal ω := by
  obtain ⟨hCad, hCc, hCm, hC0⟩ := IsIsotropicWithRate.rate_regular h𝓕 hM
  have hspec := (isStoppingTime_inverseRate h𝓕 hCad hCc hCm hC0).2
  have hMi := (isContinuousLocalMartingale_euclidean_iff h𝓕).1 hM.isContinuousLocalMartingale
  have hMc := hM.isContinuousLocalMartingale.continuous
  have : (inverseRateFiltration 𝓕 C hτ).IsRightContinuous := isRightContinuous_inverseRateFiltration hτ
  have h𝓖 : (inverseRateFiltration 𝓕 C hτ).IsCompleteFor P := isCompleteFor_inverseRateFiltration h𝓕 hτ
  have hCnn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ C t ω := by
    filter_upwards [hCm, hC0] with ω h1 h2 t
    rw [← h2]
    exact h1 zero_le
  have hstopC : ∀ u : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, stoppedProcess C (inverseRate C u) t ω ∈ Set.Icc (0 : ℝ) u := fun u ↦ by
    filter_upwards [hspec, hCnn] with ω h1 h2
    exact stoppedProcess_inverseRate_mem_Icc h2 (h1 u).2
  -- the terminal variable
  let L : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ limUnder atTop fun t ↦ M t ω
  have htop : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, inverseRate C s ω = ⊤ → terminalValue C ω ≤ s := by
    filter_upwards [hspec] with ω h s hs
    exact not_lt.1 fun hlt ↦ ((h s).1.2 hlt).ne hs
  have hlim : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, inverseRate C s ω = ⊤ → Tendsto (fun t ↦ M t ω) atTop (𝓝 (L ω)) := by
    have h1 : ∀ᵐ ω ∂P, ∀ i, terminalValue C ω < ⊤ → ∃ l : ℝ, Tendsto (fun t ↦ M t ω i) atTop (𝓝 l) :=
      ae_all_iff.2 fun i ↦ ae_tendsto_of_terminalValue_lt_top h𝓕 (hMi i) (hM.isCovariation_self i)
    filter_upwards [h1, htop] with ω h1 h2 s hs
    choose l hl using fun i ↦ h1 i ((h2 s hs).trans_lt ENNReal.coe_lt_top)
    exact tendsto_nhds_limUnder ⟨WithLp.toLp 2 l,
      ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).tendsto l).comp (tendsto_pi_nhds.2 hl)⟩
  have hlimi : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, inverseRate C s ω = ⊤ → ∀ i, Tendsto (fun t ↦ M t ω i) atTop (𝓝 (L ω i)) := by
    filter_upwards [hlim] with ω h s hs i
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (L ω)).comp (h s hs)
  let W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ↦ stoppedValueWithTop M L (inverseRate C s)
  have hWi : ∀ i (s : ℝ≥0) ω, W s ω i = stoppedValueWithTop (fun t ω ↦ M t ω i) (fun ω ↦ L ω i) (inverseRate C s) ω := by
    intro i s ω
    cases h : inverseRate C (s : ℝ) ω with
    | top => rw [stoppedValueWithTop_of_eq_top h, show W s ω = L ω from stoppedValueWithTop_of_eq_top h]
    | coe a => rw [stoppedValueWithTop_of_eq_coe h, show W s ω = M a ω from stoppedValueWithTop_of_eq_coe h]
  -- the coordinates vanish at time `0`, and are dominated when stopped
  have hMi0 : ∀ i, ∀ᵐ ω ∂P, M 0 ω i = 0 := fun i ↦ hM0.mono fun ω h ↦ by rw [h]; rfl
  have hbd : ∀ (u : ℝ≥0) i, ∃ G : Ω → ℝ, MemLp G 2 P ∧
      ∀ᵐ ω ∂P, ∀ t, ‖stoppedProcess (fun t ω ↦ M t ω i) (inverseRate C u) t ω‖ ≤ G ω := fun u i ↦
    exists_memLp_bound h𝓕 (hMi i) (hMi0 i) (hM.isCovariation_self i) (hτ u) (hstopC u)
  have hbd1 : ∀ i (u : ℝ≥0), ∃ G : Ω → ℝ, Integrable G P ∧
      ∀ᵐ ω ∂P, ∀ t, ‖stoppedProcess (fun t ω ↦ M t ω i) (inverseRate C u) t ω‖ ≤ G ω := fun i u ↦ by
    obtain ⟨G, hG, h⟩ := hbd u i
    exact ⟨G, hG.integrable one_le_two, h⟩
  have hWmart : ∀ i, Martingale (fun s ω ↦ W s ω i) (inverseRateFiltration 𝓕 C hτ) P := by
    intro i
    have h1 := martingale_sampled h𝓕 (X := fun t ω ↦ M t ω i) (L := fun ω ↦ L ω i) hτ (hMi i).continuous
      (fun u ↦ by
        obtain ⟨G, hG, h⟩ := hbd1 i u
        exact martingale_of_isLocalMartingale_of_dominated h𝓕
          (isContinuousLocalMartingale_stoppedProcess h𝓕 (hMi i) (hτ u)) hG h)
      (hbd1 i) (fun u ↦ hlimi.mono fun ω h hu ↦ h u hu i)
    have h2 : (fun s ω ↦ W s ω i) =
        fun s : ℝ≥0 ↦ stoppedValueWithTop (fun t ω ↦ M t ω i) (fun ω ↦ L ω i) (inverseRate C s) := by
      funext s ω
      exact hWi i s ω
    rw [h2]
    exact h1
  -- paths
  have hWfin : ∀ (s t : ℝ≥0) ω, inverseRate C s ω = t → W s ω = M t ω := fun s t ω h ↦ stoppedValueWithTop_of_eq_coe h
  have hWtop : ∀ (s : ℝ≥0) ω, inverseRate C s ω = ⊤ → W s ω = L ω := fun s ω h ↦ stoppedValueWithTop_of_eq_top h
  have hflat : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, C s ω = C t ω → M s ω = M t ω := by
    have h1 : ∀ᵐ ω ∂P, ∀ i, ∀ s t : ℝ≥0, s ≤ t → C s ω = C t ω → M s ω i = M t ω i :=
      ae_all_iff.2 fun i ↦ ae_flat_of_covariation_flat h𝓕 (hMi i) (hM.isCovariation_self i)
    filter_upwards [h1] with ω h s t hst
    refine PiLp.ext fun i ↦ ?_
    rcases le_total s t with h2 | h2
    · exact h i s t h2 hst
    · exact (h i t s h2 hst.symm).symm
  have hcomp : ∀ᵐ ω ∂P, ∀ t, W (C t ω).toNNReal ω = M t ω := by
    filter_upwards [hflat, hspec, hlim, hCnn, hCm, htop] with ω h1 h2 h3 h4 h5 h6 t
    have hcoe : ((C t ω).toNNReal : ℝ) = C t ω := Real.coe_toNNReal _ (h4 t)
    cases h : inverseRate C ((C t ω).toNNReal : ℝ) ω with
    | coe a =>
      rw [hWfin _ a ω h]
      exact h1 a t (((h2 _).2 a h).trans hcoe)
    | top =>
      rw [hWtop _ ω h]
      refine tendsto_nhds_unique (h3 _ h) (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop t] with r hr
      refine h1 t r (le_antisymm (h5 hr) ?_)
      have h7 : ENNReal.ofReal (C r ω) ≤ ENNReal.ofReal (C t ω) :=
        (le_iSup (fun r ↦ ENNReal.ofReal (C r ω)) r).trans (h6 _ h)
      exact (ENNReal.ofReal_le_ofReal_iff (h4 t)).1 h7
  have hWc : ∀ᵐ ω ∂P, Continuous fun s ↦ W s ω := by
    filter_upwards [hcomp, hspec, hlim, hCnn, hCm, hCc, hC0, hMc] with ω h1 h2 h3 h4 h5 h6 h7 h8
    refine continuous_of_comp_clock (c := fun t ↦ (C t ω).toNNReal) (L := L ω) (continuous_real_toNNReal.comp h6)
      (fun s t hst ↦ Real.toNNReal_mono (h5 hst)) (by simp [h7]) h8 h1 fun s hs ↦ ?_
    have h9 : inverseRate C (s : ℝ) ω = ⊤ := by
      by_contra hne
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hne
      exact hs a (by simp [(h2 s).2 a ha.symm])
    exact ⟨hWtop s ω h9, h3 s h9⟩
  -- covariations
  let D : ℝ≥0 → Ω → ℝ := fun s ω ↦ (min (s : ℝ≥0∞) (terminalValue C ω)).toReal
  have hcov : ∀ i j, IsCovariation (inverseRateFiltration 𝓕 C hτ) P (fun s ω ↦ W s ω i) (fun s ω ↦ W s ω j)
      fun s ω ↦ if i = j then D s ω else 0 := by
    intro i j
    let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ if i = j then C t ω else 0
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω i * M t ω j - V t ω
    let LX : Ω → ℝ := fun ω ↦ L ω i * L ω j - if i = j then (terminalValue C ω).toReal else 0
    have hV : IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) V := by
      by_cases hij : i = j
      · subst hij
        simpa [V] using hM.isCovariation_self i
      · simpa [V, hij] using hM.isCovariation_of_ne i j hij
    have hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
      filter_upwards [(hMi i).continuous, (hMi j).continuous, hV.continuous] with ω h1 h2 h3
      exact (h1.mul h2).sub h3
    have hXb : ∀ u : ℝ≥0, ∃ G : Ω → ℝ, Integrable G P ∧
        ∀ᵐ ω ∂P, ∀ t, ‖stoppedProcess X (inverseRate C u) t ω‖ ≤ G ω := by
      intro u
      obtain ⟨G, hG, hGb⟩ := hbd u i
      obtain ⟨H, hH, hHb⟩ := hbd u j
      refine ⟨fun ω ↦ G ω * H ω + u, (hG.integrable_mul hH).add (integrable_const _), ?_⟩
      filter_upwards [hGb, hHb, hstopC u] with ω h1 h2 h3 t
      have h4 : ‖stoppedProcess V (inverseRate C u) t ω‖ ≤ u := by
        by_cases hij : i = j
        · have h5 : stoppedProcess V (inverseRate C u) t ω = stoppedProcess C (inverseRate C u) t ω := by
            simp [stoppedProcess, V, hij]
          rw [h5, Real.norm_eq_abs, abs_of_nonneg (h3 t).1]
          exact (h3 t).2
        · have h5 : stoppedProcess V (inverseRate C u) t ω = 0 := by simp [stoppedProcess, V, hij]
          rw [h5, norm_zero]
          exact u.coe_nonneg
      refine (norm_sub_le _ _).trans (add_le_add ?_ h4)
      rw [norm_mul]
      exact mul_le_mul (h1 t) (h2 t) (norm_nonneg _) ((norm_nonneg _).trans (h1 t))
    have hXm : ∀ u : ℝ≥0, Martingale (stoppedProcess X (inverseRate C u)) 𝓕 P := by
      intro u
      obtain ⟨G, hG, hGb⟩ := hXb u
      exact martingale_of_isLocalMartingale_of_dominated h𝓕
        ⟨(isCovariation_stoppedProcess h𝓕 (hMi i) (hMi j) hV (hτ u)).2.isLocalMartingale,
          hXc.mono fun ω h ↦ continuous_stoppedProcess h _⟩ hG hGb
    have hXl : ∀ u : ℝ≥0, ∀ᵐ ω ∂P, inverseRate C u ω = ⊤ → Tendsto (fun t ↦ X t ω) atTop (𝓝 (LX ω)) := by
      intro u
      filter_upwards [hlimi, htop, hCm, hCnn] with ω h1 h2 h3 h4 hu
      refine ((h1 u hu i).mul (h1 u hu j)).sub ?_
      by_cases hij : i = j
      · simp only [V, hij, ite_true]
        have h5 : Tendsto (fun t ↦ ENNReal.ofReal (C t ω)) atTop (𝓝 (terminalValue C ω)) :=
          tendsto_atTop_iSup fun s t hst ↦ ENNReal.ofReal_le_ofReal (h3 hst)
        refine ((ENNReal.tendsto_toReal ((h2 u hu).trans_lt ENNReal.coe_lt_top).ne).comp h5).congr fun t ↦ ?_
        exact ENNReal.toReal_ofReal (h4 t)
      · simp only [V, hij, ite_false]
        exact tendsto_const_nhds
    have hmart := martingale_sampled h𝓕 hτ hXc hXm hXb hXl
    refine ⟨?_, ?_, ?_, isLocalMartingale_of_martingale (Martingale.congr_ae h𝓖 hmart fun s ↦ ?_)⟩
    · refine .of_forall fun ω ↦ ?_
      by_cases hij : i = j
      · simp only [hij, ite_true, D]
        by_cases hT : terminalValue C ω = ⊤
        · simpa [hT] using NNReal.continuous_coe
        · have h1 : (fun s : ℝ≥0 ↦ (min (s : ℝ≥0∞) (terminalValue C ω)).toReal) =
              fun s : ℝ≥0 ↦ min (s : ℝ) (terminalValue C ω).toReal := by
            funext s
            rw [ENNReal.toReal_min ENNReal.coe_ne_top hT, ENNReal.coe_toReal]
          rw [h1]
          exact NNReal.continuous_coe.min continuous_const
      · simp only [hij, ite_false]
        exact continuous_const
    · exact .of_forall fun ω ↦ by simp [D]
    · refine .of_forall fun ω ↦ locallyBoundedVariationOn_of_monotone fun s t hst ↦ ?_
      by_cases hij : i = j
      · simp only [hij, ite_true, D]
        exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
          (min_le_min_right _ (ENNReal.coe_le_coe.2 hst))
      · simp [hij]
    · filter_upwards [hspec, htop] with ω h1 h2
      cases h : inverseRate C (s : ℝ) ω with
      | coe a =>
        have h3 : (s : ℝ≥0∞) < terminalValue C ω := (h1 s).1.1 (by rw [h]; exact WithTop.coe_lt_top a)
        rw [stoppedValueWithTop_of_eq_coe h, hWfin s a ω h]
        simp [X, V, D, (h1 s).2 a h, min_eq_left h3.le]
      | top =>
        rw [stoppedValueWithTop_of_eq_top h, hWtop s ω h]
        simp [LX, D, min_eq_right (h2 s h)]
  refine ⟨W, ⟨?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_, ?_⟩
  · refine (isContinuousLocalMartingale_euclidean_iff h𝓖).2 fun i ↦ ⟨isLocalMartingale_of_martingale (hWmart i), ?_⟩
    exact hWc.mono fun ω h ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h
  · simpa [D] using hcov i i
  · simpa [hij] using hcov i j
  · filter_upwards [hcomp, hC0, hM0] with ω h1 h2 h3
    have h4 := h1 0
    rwa [h2, Real.toNNReal_zero, h3] at h4
  · filter_upwards [hlim, hcomp] with ω h1 h2
    refine ⟨fun s t h ↦ hWfin s t ω h, fun s h ↦ ?_, fun t ↦ (h2 t).symm⟩
    rw [hWtop s ω h]
    exact h1 s h

end TimeChange

/-- [kallenberg2021], Theorem 19.4 when `[M^1]_∞ = ∞` almost surely: no extension is needed. The
process `B_s = M_{τ_s}` is a Brownian motion for the filtration `𝓖 s = 𝓕_{τ_s}` itself, and
`M_t = B_{C_t}`. -/
theorem exists_brownian_timeChange_of_terminalValue_eq_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} [NeZero d]
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hC : ∀ᵐ ω ∂P, terminalValue C ω = ∞) :
    ∃ (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsFiltrationBrownianVec (inverseRateFiltration 𝓕 C hτ) P B ∧
        ∀ᵐ ω ∂P, (∀ s : ℝ≥0, ∃ t : ℝ≥0, inverseRate C s ω = t ∧ B s ω = M t ω) ∧ ∀ t, M t ω = B (C t ω).toNNReal ω := by
  obtain ⟨hCad, hCc, hCm, hC0⟩ := IsIsotropicWithRate.rate_regular h𝓕 hM
  obtain ⟨hτ, hspec⟩ := isStoppingTime_inverseRate h𝓕 hCad hCc hCm hC0
  obtain ⟨W, hW, hW0, hWM⟩ := isIsotropicWithRate_timeChange h𝓕 hM hM0 hτ
  have : (inverseRateFiltration 𝓕 C hτ).IsRightContinuous := isRightContinuous_inverseRateFiltration hτ
  have h𝓖 : (inverseRateFiltration 𝓕 C hτ).IsCompleteFor P := isCompleteFor_inverseRateFiltration h𝓕 hτ
  refine ⟨hτ, W, (isFiltrationBrownianVec_iff_isCovariation h𝓖 hW.isContinuousLocalMartingale.continuous hW0).2
    ⟨hW.isContinuousLocalMartingale.toIsLocalMartingale, fun i j ↦ ?_⟩, ?_⟩
  · by_cases hij : i = j
    · subst hij
      refine IsCovariation.congr h𝓖 (hW.isCovariation_self i) (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) ?_
      filter_upwards [hC] with ω h s
      simp [h]
    · simpa [hij] using hW.isCovariation_of_ne i j hij
  · filter_upwards [hWM, hspec, hC] with ω h1 h2 h3
    refine ⟨fun s ↦ ?_, h1.2.2⟩
    have h4 : inverseRate C (s : ℝ) ω < ⊤ := (h2 s).1.2 (by rw [h3]; exact ENNReal.coe_lt_top)
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h4.ne
    exact ⟨t, ht.symm, h1.1 s t ht.symm⟩

end Kallenberg.Internal.BrownianCalculus
