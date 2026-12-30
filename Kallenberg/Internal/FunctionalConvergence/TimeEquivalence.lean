/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness
public import Kallenberg.Internal.FunctionalConvergence.DelayBound
public import Kallenberg.Internal.FunctionalConvergence.DelayAverage
public import Kallenberg.Internal.FunctionalConvergence.TimeRounding
-- `import all` for the private `measurable_eval`
import all Kallenberg.Internal.FunctionalConvergence.DelayAverage
-- `import all` for the private `isWeaklyOptional_of_isStoppingTime`
import all Kallenberg.Internal.Martingale.ContinuousTime
import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.TFAE

/-! # Auxiliary results: Six optional time conditions

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- Adding a positive constant to a weakly optional time gives a stopping time, whose coercion to
`ℝ≥0` is weakly optional. -/
private lemma isWeaklyOptional_add {Ω : Type*} {m : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0}
    (hτ : IsWeaklyOptional F (fun ω => (τ ω : WithTop ℝ≥0))) {r : ℝ≥0} (hr : 0 < r) :
    IsWeaklyOptional F (fun ω => ((τ ω + r : ℝ≥0) : WithTop ℝ≥0)) := by
  have h := Kallenberg.Internal.Martingale.isWeaklyOptional_of_isStoppingTime (hτ.isStoppingTime_add hr)
  convert h using 1
  ext ω
  exact WithTop.coe_add (τ ω) r

/-- Adding a positive constant to an optional time, viewed as a random time with values in `ℝ≥0`,
gives an optional time. -/
private lemma isStoppingTime_add_coe {Ω : Type*} {m : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) {r : ℝ≥0} (hr : 0 < r) :
    IsStoppingTime F (fun ω => ((τ ω + r : ℝ≥0) : WithTop ℝ≥0)) := by
  have h := (Kallenberg.Internal.Martingale.isWeaklyOptional_of_isStoppingTime hτ).isStoppingTime_add hr
  convert h using 1
  ext ω
  exact WithTop.coe_add (τ ω) r

/-- Adding a positive constant preserves finite range. -/
private lemma finite_range_add {Ω : Type*} {τ : Ω → ℝ≥0} (hτ : (Set.range τ).Finite) (r : ℝ≥0) :
    (Set.range (fun ω => τ ω + r)).Finite := by
  have hsub : Set.range (fun ω => τ ω + r) ⊆ (fun s : ℝ≥0 => s + r) '' Set.range τ := by
    rintro _ ⟨ω, rfl⟩
    exact ⟨τ ω, ⟨ω, rfl⟩, rfl⟩
  exact (hτ.image _).subset hsub

/-- The strict upper rounding to the dyadic grid is monotone. -/
private lemma dyadicRound_mono (q : ℕ) : Monotone (TimeRounding.dyadicRound q) := by
  intro s t hst
  unfold TimeRounding.dyadicRound
  have h2 : (0 : ℝ≥0) < (2 : ℝ≥0) ^ q := by positivity
  gcongr

/-- As `q → ∞`, the strict upper rounding of a nonnegative real tends to it from above. -/
private lemma tendsto_dyadicRound_nhdsGT (s : ℝ≥0) :
    Tendsto (fun q : ℕ => TimeRounding.dyadicRound q s) atTop (𝓝[>] s) := by
  have hpow : Tendsto (fun q : ℕ => (1 / 2 : ℝ≥0) ^ q) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hupper : Tendsto (fun q : ℕ => s + (1 / 2 : ℝ≥0) ^ q) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.add hpow
  have hround : Tendsto (fun q : ℕ => TimeRounding.dyadicRound q s) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun q => (TimeRounding.dyadicRound_bounds q s).1.le)
      (fun q => (TimeRounding.dyadicRound_bounds q s).2)
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hround (Filter.Eventually.of_forall fun q => (TimeRounding.dyadicRound_bounds q s).1)

/-- `AldousCondition` is monotone in the class of times. -/
private lemma aldousCondition_of_subset {Ω : ℕ → Type*} {S : Type*} {_m : ∀ n, MeasurableSpace (Ω n)}
    [PseudoEMetricSpace S] {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → CadlagMap ℝ≥0 S}
    {𝓣₁ 𝓣₂ : ∀ n, Set (Ω n → ℝ≥0)}
    (hsub : ∀ n, 𝓣₁ n ⊆ 𝓣₂ n) (ha : AldousCondition X P 𝓣₂) :
    AldousCondition X P 𝓣₁ := by
  intro τ hτ hbound h hh hlim ε hε
  exact ha τ (fun n => hsub n (hτ n)) hbound h hh hlim ε hε

/-- `IsEquicontinuousAtTimes` is monotone in the class of times. -/
private lemma isEquicontinuousAtTimes_of_subset {Ω : ℕ → Type*} {S : Type*}
    {_m : ∀ n, MeasurableSpace (Ω n)} [PseudoEMetricSpace S]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → CadlagMap ℝ≥0 S}
    {𝓣₁ 𝓣₂ : ∀ n, Set (Ω n → ℝ≥0)}
    (hsub : ∀ n, 𝓣₁ n ⊆ 𝓣₂ n) (h : IsEquicontinuousAtTimes X P 𝓣₂) :
    IsEquicontinuousAtTimes X P 𝓣₁ := by
  intro t ht
  have h2 := h t ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 ?_ ?_
  · intro h'
    exact zero_le
  · intro h'
    apply limsup_le_limsup (Filter.Eventually.of_forall fun n => ?_)
    refine iSup_le fun σ => iSup_le fun hσ => iSup_le fun τ => iSup_le fun hτ =>
      iSup_le fun hpair => ?_
    exact le_iSup_of_le σ (le_iSup_of_le (hsub n hσ)
      (le_iSup_of_le τ (le_iSup_of_le (hsub n hτ) (le_iSup_of_le hpair le_rfl))))

/-- Under equicontinuity at times in a class `𝓣` that is measurable and closed under adding
positive constants, Aldous's condition holds for `𝓣`. -/
private lemma aldousCondition_of_isEquicontinuousAtTimes
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {S : Type*}
    [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} (hx : ∀ n, Measurable (X n))
    {𝓣 : ∀ n, Set (Ω n → ℝ≥0)}
    (hc : IsEquicontinuousAtTimes X P 𝓣)
    (hmeas : ∀ n, ∀ ρ ∈ 𝓣 n, Measurable ρ)
    (hadd : ∀ n, ∀ ρ ∈ 𝓣 n, ∀ r : ℝ≥0, 0 < r → (fun ω => ρ ω + r) ∈ 𝓣 n) :
    AldousCondition X P 𝓣 := by
  intro τ hτ hbound h hh hlim ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  obtain ⟨u, hu⟩ := hbound
  let e : ℝ≥0∞ := min ε 1
  have he0 : 0 < e := lt_min hε zero_lt_one
  have he_le : e ≤ 1 := min_le_right _ _
  have he_ne_top : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top he_le
  have he_ne_zero : e ≠ 0 := he0.ne'
  let c : ℝ≥0∞ := e * a
  have hc0 : 0 < c := ENNReal.mul_pos he_ne_zero ha.ne'
  let T : ℝ≥0 := u + 1
  have hTpos : 0 < T := by dsimp [T]; positivity
  let Sfun : ℝ≥0 → ℕ → ℝ≥0∞ := fun d n =>
    ⨆ (σ ∈ 𝓣 n) (τ' ∈ 𝓣 n)
      (_ : ∀ ω, σ ω ≤ τ' ω ∧ τ' ω ≤ σ ω + d ∧ τ' ω ≤ T),
      ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (τ' ω))) 1 ∂P n
  have hlimT : Tendsto (fun d : ℝ≥0 => limsup (fun n => Sfun d n) atTop) (𝓝[>] 0) (𝓝 0) :=
    hc T hTpos
  have hmem : ∀ᶠ d in 𝓝[>] (0 : ℝ≥0), limsup (fun n => Sfun d n) atTop < c :=
    (tendsto_order.1 hlimT).2 c hc0
  rw [Filter.eventually_iff, mem_nhdsGT_iff_exists_Ioo_subset] at hmem
  obtain ⟨u0, hu0, hsub⟩ := hmem
  have hu0pos : 0 < u0 := hu0
  let d0 : ℝ≥0 := u0 / 2
  have hd0pos : 0 < d0 := by dsimp [d0]; exact half_pos hu0pos
  have hd0lt : d0 < u0 := by dsimp [d0]; exact half_lt_self hu0pos
  have hbdd : atTop.IsBoundedUnder (fun x1 x2 => x2 ≥ x1) (fun n => Sfun d0 n) :=
    ⟨⊤, Filter.Eventually.of_forall fun _ => le_top⟩
  have hevent : ∀ᶠ n in atTop, Sfun d0 n < c :=
    eventually_lt_of_limsup_lt (hsub ⟨hd0pos, hd0lt⟩) hbdd
  have hh_ev : ∀ᶠ n in atTop, h n < d0 := (tendsto_order.1 hlim).2 d0 hd0pos
  have hh_ev1 : ∀ᶠ n in atTop, h n < 1 := (tendsto_order.1 hlim).2 1 zero_lt_one
  filter_upwards [hevent, hh_ev, hh_ev1] with n hSn hhd hh1
  let σfun : Ω n → ℝ≥0 := τ n
  let ρfun : Ω n → ℝ≥0 := fun ω => τ n ω + h n
  have hσmem : σfun ∈ 𝓣 n := hτ n
  have hρmem : ρfun ∈ 𝓣 n := hadd n (τ n) (hτ n) (h n) (hh n)
  have hpair : ∀ ω, σfun ω ≤ ρfun ω ∧ ρfun ω ≤ σfun ω + d0 ∧ ρfun ω ≤ T := by
    intro ω
    refine ⟨?_, ?_, ?_⟩
    · dsimp [σfun, ρfun]; exact le_add_of_nonneg_right zero_le
    · dsimp [σfun, ρfun]; exact add_le_add_right hhd.le (τ n ω)
    · dsimp [σfun, ρfun, T]
      exact add_le_add (hu n ω) hh1.le
  have hinner : (∫⁻ ω, min (edist (X n ω (σfun ω)) (X n ω (ρfun ω))) 1 ∂P n) ≤ Sfun d0 n := by
    dsimp only [Sfun]
    exact le_iSup_of_le σfun (le_iSup_of_le hσmem
      (le_iSup_of_le ρfun (le_iSup_of_le hρmem (le_iSup_of_le hpair le_rfl))))
  let f : Ω n → ℝ≥0∞ := fun ω => min (edist (X n ω (σfun ω)) (X n ω (ρfun ω))) 1
  have hτmeas : Measurable (τ n) := hmeas n (τ n) (hτ n)
  have hρmeas : Measurable ρfun := hmeas n ρfun hρmem
  have hXτ : Measurable fun ω : Ω n => X n ω (τ n ω) := DelayAverage.measurable_eval (hx n) hτmeas
  have hXρ : Measurable fun ω : Ω n => X n ω (ρfun ω) := DelayAverage.measurable_eval (hx n) hρmeas
  have hfmeas : Measurable f := (hXτ.edist hXρ).min measurable_const
  have hmarkov : e * P n {ω | e ≤ f ω} ≤ ∫⁻ ω, f ω ∂P n :=
    mul_meas_ge_le_lintegral₀ hfmeas.aemeasurable e
  have hsub_event : {ω | ε ≤ edist (X n ω (τ n ω)) (X n ω (τ n ω + h n))} ⊆ {ω | e ≤ f ω} := by
    intro ω hω
    have hω' : ε ≤ edist (X n ω (τ n ω)) (X n ω (τ n ω + h n)) := hω
    dsimp only [f, e, σfun, ρfun]
    exact min_le_min hω' le_rfl
  have hbound_meas : e * P n {ω | ε ≤ edist (X n ω (τ n ω)) (X n ω (τ n ω + h n))} ≤ e * a := by
    calc e * P n {ω | ε ≤ edist (X n ω (τ n ω)) (X n ω (τ n ω + h n))}
        ≤ e * P n {ω | e ≤ f ω} := by gcongr
      _ ≤ ∫⁻ ω, f ω ∂P n := hmarkov
      _ ≤ Sfun d0 n := hinner
      _ ≤ c := hSn.le
      _ = e * a := rfl
  exact (ENNReal.mul_le_mul_iff_right he_ne_zero he_ne_top).mp hbound_meas

/-- Under Aldous's condition for finite-range optional times, the equicontinuity at weakly optional
times holds. -/
private lemma isEquicontinuousAtTimes_of_aldousCondition
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {S : Type*}
    [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} (hx : ∀ n, Measurable (X n))
    (hAld : AldousCondition X P
      (fun n => {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
        (fun ω => (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite})) :
    IsEquicontinuousAtTimes X P
      (fun n => {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hx n))
        (fun ω => (τ ω : WithTop ℝ≥0))}) := by
  intro t ht
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  let b : ℝ≥0∞ := min 1 (a / 4)
  have hb0 : 0 < b := lt_min zero_lt_one (ENNReal.div_pos_iff.mpr ⟨ha.ne', by simp⟩)
  have h3b_le : 3 * b ≤ a := by
    by_cases hatop : a = ⊤
    · simp [b, hatop]
    · have h4 : a / 4 = ((a.toNNReal / 4 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal hatop]
        norm_num [div_eq_mul_inv]
      have hx : (3 : ℝ≥0) * (a.toNNReal / 4) ≤ a.toNNReal := by
        have h4x : (4 : ℝ≥0) * (a.toNNReal / 4) = a.toNNReal := by
          rw [div_eq_mul_inv]
          rw [mul_comm a.toNNReal 4⁻¹, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
        calc (3 : ℝ≥0) * (a.toNNReal / 4) ≤ 4 * (a.toNNReal / 4) := by
              gcongr
              norm_num
          _ = a.toNNReal := h4x
      calc 3 * b ≤ 3 * (a / 4) := by gcongr; exact min_le_right _ _
        _ = ((3 * (a.toNNReal / 4) : ℝ≥0) : ℝ≥0∞) := by
            rw [h4]
            rw [show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by norm_num]
            rw [ENNReal.coe_mul]
        _ ≤ (a.toNNReal : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hx
        _ = a := ENNReal.coe_toNNReal hatop
  obtain ⟨d, hd0, hgood⟩ := DelayBound.exists_uniform_delay hx hAld (t + 1) hb0
  let δ : ℝ≥0 := min 1 (d / 4)
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  let 𝓣weak : ∀ n, Set (Ω n → ℝ≥0) := fun n =>
    {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hx n))
      (fun ω => (τ ω : WithTop ℝ≥0))}
  let Sweak : ℝ≥0 → ℕ → ℝ≥0∞ := fun h n =>
    ⨆ (σ ∈ 𝓣weak n) (τ ∈ 𝓣weak n)
      (_ : ∀ ω, σ ω ≤ τ ω ∧ τ ω ≤ σ ω + h ∧ τ ω ≤ t),
      ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (τ ω))) 1 ∂P n
  change ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), limsup (fun n => Sweak h n) atTop ≤ a
  have hδevent : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, 0 < h ∧ h < δ := by
    have hIio : Set.Iio δ ∈ 𝓝[>] (0 : ℝ≥0) :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hδ0)
    filter_upwards [hIio, self_mem_nhdsWithin] with h hhδ hhpos
    exact ⟨hhpos, hhδ⟩
  filter_upwards [hδevent] with h hhI
  rcases hhI with ⟨hhpos, hhδ⟩
  have hh_le_d4 : h ≤ d / 4 := le_of_lt (hhδ.trans_le (min_le_right _ _))
  have hh_le_one : h ≤ 1 := le_of_lt (hhδ.trans_le (min_le_left _ _))
  have h4h_le_d : 4 * h ≤ d := by
    calc 4 * h ≤ 4 * (d / 4) := by gcongr
      _ = d := by ring
  apply limsup_le_of_le (⟨0, fun _ _ => zero_le⟩)
  filter_upwards [hgood] with n hn
  change (⨆ (σ ∈ 𝓣weak n) (τ ∈ 𝓣weak n)
      (_ : ∀ ω, σ ω ≤ τ ω ∧ τ ω ≤ σ ω + h ∧ τ ω ≤ t),
      ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (τ ω))) 1 ∂P n) ≤ a
  refine iSup_le fun σ => iSup_le fun hσ => iSup_le fun τ => iSup_le fun hτ =>
    iSup_le fun hpair => ?_
  have hσ_le_t1 : ∀ ω, σ ω ≤ t + 1 := fun ω =>
    (le_trans (hpair ω).1 (hpair ω).2.2).trans (le_add_of_nonneg_right zero_le)
  have hτ_le_t1 : ∀ ω, τ ω ≤ t + 1 := fun ω =>
    (hpair ω).2.2.trans (le_add_of_nonneg_right zero_le)
  have hσ_le_t : ∀ ω, σ ω ≤ t := fun ω => le_trans (hpair ω).1 (hpair ω).2.2
  have hτ_le_t : ∀ ω, τ ω ≤ t := fun ω => (hpair ω).2.2
  let sigmaQ : ℕ → Ω n → ℝ≥0 := fun q ω => TimeRounding.dyadicRound q (σ ω)
  let tauQ : ℕ → Ω n → ℝ≥0 := fun q ω => TimeRounding.dyadicRound q (τ ω)
  have hσQ_stop : ∀ q, IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
      (fun ω => (sigmaQ q ω : WithTop ℝ≥0)) := fun q =>
    (TimeRounding.isStoppingTime_dyadicRound_and_finite_range q hσ hσ_le_t1).1
  have hσQ_range : ∀ q, (Set.range (sigmaQ q)).Finite := fun q =>
    (TimeRounding.isStoppingTime_dyadicRound_and_finite_range q hσ hσ_le_t1).2
  have hτQ_stop : ∀ q, IsStoppingTime (CadlagMap.inducedFiltration (X n) (hx n))
      (fun ω => (tauQ q ω : WithTop ℝ≥0)) := fun q =>
    (TimeRounding.isStoppingTime_dyadicRound_and_finite_range q hτ hτ_le_t1).1
  have hτQ_range : ∀ q, (Set.range (tauQ q)).Finite := fun q =>
    (TimeRounding.isStoppingTime_dyadicRound_and_finite_range q hτ hτ_le_t1).2
  have hσQ_meas : ∀ q, Measurable (sigmaQ q) := fun q =>
    TimeRounding.measurable_of_isWeaklyOptional
      (Kallenberg.Internal.Martingale.isWeaklyOptional_of_isStoppingTime (hσQ_stop q))
  have hτQ_meas : ∀ q, Measurable (tauQ q) := fun q =>
    TimeRounding.measurable_of_isWeaklyOptional
      (Kallenberg.Internal.Martingale.isWeaklyOptional_of_isStoppingTime (hτQ_stop q))
  let F : ℕ → Ω n → ℝ≥0∞ := fun q ω =>
    min (edist (X n ω (sigmaQ q ω)) (X n ω (tauQ q ω))) 1
  have hpow_tend : Tendsto (fun q : ℕ => (1 / 2 : ℝ≥0) ^ q) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hpow_event : ∀ᶠ q : ℕ in atTop, (1 / 2 : ℝ≥0) ^ q ≤ h :=
    ((tendsto_order.1 hpow_tend).2 h hhpos).mono fun q hq => hq.le
  have hF_meas : ∀ q, Measurable (F q) := by
    intro q
    have hXσQ : Measurable fun ω : Ω n => X n ω (sigmaQ q ω) :=
      DelayAverage.measurable_eval (hx n) (hσQ_meas q)
    have hXτQ : Measurable fun ω : Ω n => X n ω (tauQ q ω) :=
      DelayAverage.measurable_eval (hx n) (hτQ_meas q)
    exact (hXσQ.edist hXτQ).min measurable_const
  have hF_bound : ∀ q, ∀ᵐ ω ∂P n, F q ω ≤ 1 := fun q =>
    Filter.Eventually.of_forall fun ω => min_le_right _ _
  have hF_fin : ∫⁻ ω, (1 : ℝ≥0∞) ∂P n ≠ ⊤ := by
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.one_ne_top
  have hF_lim : ∀ᵐ ω ∂P n,
      Tendsto (fun q => F q ω) atTop
        (𝓝 (min (edist (X n ω (σ ω)) (X n ω (τ ω))) 1)) := by
    filter_upwards with ω
    have hσcont : Tendsto (fun t : ℝ≥0 => X n ω t) (𝓝[>] (σ ω))
        (𝓝 (X n ω (σ ω))) := (X n ω).isCadlag.isRightContinuous (σ ω)
    have hτcont : Tendsto (fun t : ℝ≥0 => X n ω t) (𝓝[>] (τ ω))
        (𝓝 (X n ω (τ ω))) := (X n ω).isCadlag.isRightContinuous (τ ω)
    have hσlim : Tendsto (fun q : ℕ => X n ω (sigmaQ q ω)) atTop
        (𝓝 (X n ω (σ ω))) :=
      Filter.Tendsto.comp hσcont (tendsto_dyadicRound_nhdsGT (σ ω))
    have hτlim : Tendsto (fun q : ℕ => X n ω (tauQ q ω)) atTop
        (𝓝 (X n ω (τ ω))) :=
      Filter.Tendsto.comp hτcont (tendsto_dyadicRound_nhdsGT (τ ω))
    exact (hσlim.edist hτlim).min tendsto_const_nhds
  have hDCT : Tendsto (fun q => ∫⁻ ω, F q ω ∂P n) atTop
      (𝓝 (∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (τ ω))) 1 ∂P n)) :=
    tendsto_lintegral_filter_of_dominated_convergence' (μ := P n) (l := atTop)
      (F := F) (f := fun ω => min (edist (X n ω (σ ω)) (X n ω (τ ω))) 1)
      (bound := fun _ => 1)
      (Filter.Eventually.of_forall fun q => (hF_meas q).aemeasurable)
      (Filter.Eventually.of_forall hF_bound)
      hF_fin hF_lim
  apply le_of_tendsto hDCT
  filter_upwards [hpow_event] with q hq
  have hσQ_le_t1 : ∀ ω, sigmaQ q ω ≤ t + 1 := fun ω => by
    calc sigmaQ q ω ≤ σ ω + (1 / 2 : ℝ≥0) ^ q := (TimeRounding.dyadicRound_bounds q (σ ω)).2
      _ ≤ t + h := by gcongr; exact hσ_le_t ω
      _ ≤ t + 1 := by gcongr
  have hτQ_le_t1 : ∀ ω, tauQ q ω ≤ t + 1 := fun ω => by
    calc tauQ q ω ≤ τ ω + (1 / 2 : ℝ≥0) ^ q := (TimeRounding.dyadicRound_bounds q (τ ω)).2
      _ ≤ t + h := by gcongr; exact hτ_le_t ω
      _ ≤ t + 1 := by gcongr
  have hpq : ∀ ω, sigmaQ q ω ≤ tauQ q ω ∧ tauQ q ω ≤ sigmaQ q ω + 2 * h := by
    intro ω
    refine ⟨dyadicRound_mono q (hpair ω).1, ?_⟩
    calc tauQ q ω ≤ τ ω + (1 / 2 : ℝ≥0) ^ q := (TimeRounding.dyadicRound_bounds q (τ ω)).2
      _ ≤ τ ω + h := by gcongr
      _ ≤ (σ ω + h) + h := by gcongr; exact (hpair ω).2.1
      _ = σ ω + 2 * h := by ring
      _ ≤ sigmaQ q ω + 2 * h := by gcongr; exact (TimeRounding.dyadicRound_bounds q (σ ω)).1.le
  have hd2 : 0 < 2 * h := by positivity
  have hu : ∀ ρ : Ω n → ℝ≥0, (ρ = sigmaQ q ∨ ρ = tauQ q) → ∀ u : ℝ≥0, u ≤ 2 * (2 * h) →
      (∫⁻ ω, min (edist (X n ω (ρ ω)) (X n ω (ρ ω + u))) 1 ∂P n) ≤ b := by
    intro ρ hρ u hu_le
    have hu_d : u ≤ d := by
      have h2 : 2 * (2 * h) = 4 * h := by ring
      calc u ≤ 2 * (2 * h) := hu_le
        _ = 4 * h := h2
        _ ≤ d := h4h_le_d
    rcases hρ with rfl | rfl
    · exact hn (sigmaQ q) (hσQ_stop q) (hσQ_range q) hσQ_le_t1 u hu_d
    · exact hn (tauQ q) (hτQ_stop q) (hτQ_range q) hτQ_le_t1 u hu_d
  have havg := DelayAverage.lintegral_min_edist_le_three_mul (hx n) (hσQ_meas q) (hτQ_meas q) hd2 hpq hu
  exact havg.trans h3b_le

section OptionalTimesTarget

variable {Ω : ℕ → Type*} {S : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {X : ∀ n, Ω n → CadlagMap ℝ≥0 S}

/-- [kallenberg2021], Lemma 23.12. -/
theorem aldousCondition_tfae_isEquicontinuousAtTimes (hX : ∀ n, Measurable (X n)) :
    [AldousCondition X P fun n ↦
        {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite},
      AldousCondition X P fun n ↦ {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)},
      AldousCondition X P fun n ↦ {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)},
      IsEquicontinuousAtTimes X P fun n ↦
        {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite},
      IsEquicontinuousAtTimes X P fun n ↦ {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)},
      IsEquicontinuousAtTimes X P fun n ↦
        {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)}].TFAE := by
  let 𝓣₁ : ∀ n, Set (Ω n → ℝ≥0) := fun n =>
    {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n))
      (fun ω => (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite}
  let 𝓣₂ : ∀ n, Set (Ω n → ℝ≥0) := fun n =>
    {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n))
      (fun ω => (τ ω : WithTop ℝ≥0))}
  let 𝓣₃ : ∀ n, Set (Ω n → ℝ≥0) := fun n =>
    {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hX n))
      (fun ω => (τ ω : WithTop ℝ≥0))}
  change [AldousCondition X P 𝓣₁, AldousCondition X P 𝓣₂, AldousCondition X P 𝓣₃,
    IsEquicontinuousAtTimes X P 𝓣₁, IsEquicontinuousAtTimes X P 𝓣₂,
    IsEquicontinuousAtTimes X P 𝓣₃].TFAE
  tfae_have 3 → 2 := by
    intro h3
    exact aldousCondition_of_subset
      (fun n τ hτ => Kallenberg.Internal.Martingale.isWeaklyOptional_of_isStoppingTime hτ) h3
  tfae_have 2 → 1 := by
    intro h2
    exact aldousCondition_of_subset (fun n τ hτ => hτ.1) h2
  tfae_have 6 → 5 := by
    intro h6
    exact isEquicontinuousAtTimes_of_subset
      (fun n τ hτ => Kallenberg.Internal.Martingale.isWeaklyOptional_of_isStoppingTime hτ) h6
  tfae_have 5 → 4 := by
    intro h5
    exact isEquicontinuousAtTimes_of_subset (fun n τ hτ => hτ.1) h5
  tfae_have 1 → 6 := by
    intro h1
    exact isEquicontinuousAtTimes_of_aldousCondition hX h1
  tfae_have 6 → 3 := by
    intro h6
    exact aldousCondition_of_isEquicontinuousAtTimes hX h6
      (fun n ρ hρ => TimeRounding.measurable_of_isWeaklyOptional hρ)
      (fun n ρ hρ r hr => isWeaklyOptional_add hρ hr)
  tfae_have 4 → 1 := by
    intro h4
    exact aldousCondition_of_isEquicontinuousAtTimes hX h4
      (fun n ρ hρ => TimeRounding.measurable_of_isWeaklyOptional
        (Kallenberg.Internal.Martingale.isWeaklyOptional_of_isStoppingTime hρ.1))
      (fun n ρ hρ r hr => ⟨isStoppingTime_add_coe hρ.1 hr, finite_range_add hρ.2 r⟩)
  tfae_finish

end OptionalTimesTarget

end Kallenberg.Internal.FunctionalConvergence
