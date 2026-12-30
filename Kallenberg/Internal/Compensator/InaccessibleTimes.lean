/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Internal.Compensator.Jumps
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Martingale.ContinuousTime
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # Auxiliary results ([kallenberg2021], 10.8 and 10.9)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.DoobMeyer`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 2200

namespace Kallenberg.Internal.Compensator

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Between two nonnegative reals there is a nonnegative rational. -/
private lemma exists_nnrat_between {a b : ℝ≥0} (h : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, hq0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using hq0
  have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    ext
    have h3 : ((q : ℝ≥0) : ℝ) = (q : ℝ) := map_nnratCast NNReal.toRealHom q
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 q.coe_nonneg), h3]
    simp
  rw [hq] at h1 h2
  exact ⟨q, h1, h2⟩

/-- There is a sequence of nonnegative rationals above `t` tending to `t`. -/
private lemma exists_antitone_nnrat_gt (t : ℝ≥0) :
    ∃ u : ℕ → ℚ≥0, (∀ n, t < (u n : ℝ≥0)) ∧
      Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝 t) := by
  have hd : DenseRange fun q : ℚ≥0 ↦ (q : ℝ≥0) :=
    dense_of_exists_between fun a b hab ↦ by
      obtain ⟨q, h1, h2⟩ := exists_nnrat_between hab
      exact ⟨(q : ℝ≥0), ⟨q, rfl⟩, h1, h2⟩
  obtain ⟨u, -, htu, hut⟩ := hd.exists_seq_strictAnti_tendsto NNRat.cast_mono t
  exact ⟨u, fun n ↦ htu n, by simpa [Function.comp_def] using hut⟩

/-- Two right-continuous real functions agreeing at the nonnegative rational times agree
everywhere. -/
private lemma eq_of_isRightContinuous_eq_on_rationals {f g : ℝ≥0 → ℝ}
    (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    (h : ∀ q : ℚ≥0, f (q : ℝ≥0) = g (q : ℝ≥0)) : f = g := by
  funext t
  obtain ⟨u, hgt, hlim⟩ := exists_antitone_nnrat_gt t
  have hu : Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hgt⟩
  have hf_t : Tendsto (fun n ↦ f (u n : ℝ≥0)) atTop (𝓝 (f t)) :=
    (show Tendsto f (𝓝[>] t) (𝓝 (f t)) from hf t).comp hu
  have hg_t : Tendsto (fun n ↦ g (u n : ℝ≥0)) atTop (𝓝 (g t)) :=
    (show Tendsto g (𝓝[>] t) (𝓝 (g t)) from hg t).comp hu
  have heq : (fun n ↦ f (u n : ℝ≥0)) = fun n ↦ g (u n : ℝ≥0) := by
    funext n
    exact h (u n)
  rw [heq] at hf_t
  exact tendsto_nhds_unique hf_t hg_t

/-- Two functions equal almost surely and one of them measurable in a σ-field containing the null
sets: the other is measurable there too. -/
private lemma measurable_of_ae_eq_of_complete (h𝓕 : 𝓕.IsCompleteFor P) {f g : Ω → ℝ} {t : ℝ≥0}
    (hf : Measurable[𝓕 t] f) (h : f =ᵐ[P] g) : Measurable[𝓕 t] g := by
  have hnull : P {ω | f ω ≠ g ω} = 0 := ae_iff.1 h
  intro B hB
  have hBf : MeasurableSet[𝓕 t] (f ⁻¹' B) := hf hB
  have hdiff : MeasurableSet[𝓕 t] {ω | f ω ≠ g ω} :=
    h𝓕.measurableSet_of_null t _ hnull
  have hpart : MeasurableSet[𝓕 t] (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) :=
    h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right hnull)
  have hdecomp : g ⁻¹' B = (f ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases hω : f ω = g ω
    · simp [hω]
    · simp [hω]
  rw [hdecomp]
  exact (hBf.diff hdiff).union hpart

/-- A step function `t ↦ 1 {a ≤ t}` is right-continuous. -/
private lemma isRightContinuous_indicator_le_time (a : ℝ≥0) :
    IsRightContinuous fun t : ℝ≥0 ↦ (if a ≤ t then (1 : ℝ) else 0) := by
  intro t
  rw [ContinuousWithinAt]
  by_cases hat : a ≤ t
  · have hev : ∀ᶠ s in 𝓝[>] t, a ≤ s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hat.trans (le_of_lt hs)
    have hfun : (fun s : ℝ≥0 ↦ (if a ≤ s then (1 : ℝ) else 0)) =ᶠ[𝓝[>] t]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hev] with s hs
      simp [hs]
    simpa [hat] using Tendsto.congr' hfun.symm (tendsto_const_nhds (x := (1 : ℝ)))
  · have hat' : t < a := lt_of_not_ge hat
    have hev : ∀ᶠ s in 𝓝[>] t, ¬ a ≤ s := by
      filter_upwards [Ioo_mem_nhdsGT hat'] with s hs
      exact not_le.2 hs.2
    have hfun : (fun s : ℝ≥0 ↦ (if a ≤ s then (1 : ℝ) else 0)) =ᶠ[𝓝[>] t]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev] with s hs
      simp [hs]
    simpa [hat] using Tendsto.congr' hfun.symm (tendsto_const_nhds (x := (0 : ℝ)))

/-- For a random time `τ`, the intersection of `{τ ≤ r}` over `r > s` is `{τ ≤ s}`. -/
private lemma iInter_Ioi_le_eq {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (s : ℝ≥0) :
    (⋂ r > s, {ω | τ ω ≤ (r : WithTop ℝ≥0)}) = {ω | τ ω ≤ (s : WithTop ℝ≥0)} := by
  ext ω
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra hnot
    have hgt : (s : WithTop ℝ≥0) < τ ω := lt_of_not_ge hnot
    cases hτtop : τ ω with
    | top =>
      have hle := h (s + 1) (lt_add_one s)
      rw [hτtop] at hle
      exact WithTop.not_top_le_coe (s + 1) hle
    | coe a =>
      have hsa : s < a := WithTop.coe_lt_coe.1 (hτtop ▸ hgt)
      let r : ℝ≥0 := (s + a) / 2
      have hsr : s < r := by
        dsimp [r]
        rw [lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
        calc s * 2 = s + s := by ring
          _ < s + a := add_lt_add_of_le_of_lt (le_refl s) hsa
      have hra : r < a := by
        dsimp [r]
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
        calc s + a < a + a := add_lt_add_of_lt_of_le hsa (le_refl a)
          _ = a * 2 := by ring
      have hle : (a : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) := by
        simpa [hτtop] using (h r hsr)
      exact absurd (WithTop.coe_le_coe.1 hle) (not_le.2 hra)
  · intro h r hr
    exact h.trans (WithTop.coe_le_coe.2 (le_of_lt hr))

/-- For `A ⊆ B`, the indicator of `A` is pointwise at most the indicator of `B`. -/
private lemma indicator_one_subset {Ω : Type*} {A B : Set Ω} (h : A ⊆ B) :
    (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω) ≤
      fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) ω := by
  intro ω
  change A.indicator (fun _ ↦ (1 : ℝ)) ω ≤ B.indicator (fun _ ↦ (1 : ℝ)) ω
  by_cases hω : ω ∈ A
  · have hωB : ω ∈ B := h hω
    rw [Set.indicator_of_mem hω, Set.indicator_of_mem hωB]
  · rw [Set.indicator_of_notMem hω]
    by_cases hωB : ω ∈ B
    · rw [Set.indicator_of_mem hωB]
      norm_num
    · rw [Set.indicator_of_notMem hωB]

/-- A one-indicator is pointwise at most one. -/
private lemma indicator_one_le_one {Ω : Type*} (A : Set Ω) :
    (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ fun _ ↦ (1 : ℝ) := by
  intro ω
  change A.indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω]
  · rw [Set.indicator_of_notMem hω]
    norm_num

/-- A one-indicator is pointwise nonnegative. -/
private lemma zero_le_indicator_one {Ω : Type*} (A : Set Ω) :
    0 ≤ fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω := by
  intro ω
  change (0 : ℝ) ≤ A.indicator (fun _ ↦ (1 : ℝ)) ω
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω]
    norm_num
  · rw [Set.indicator_of_notMem hω]

/-- If two right-continuous real functions satisfy `f ≤ g` at all nonnegative rational times,
they satisfy it everywhere. -/
private lemma le_of_forall_rational_le_of_isRightContinuous {f g : ℝ≥0 → ℝ}
    (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    (h : ∀ q : ℚ≥0, f (q : ℝ≥0) ≤ g (q : ℝ≥0)) : ∀ t, f t ≤ g t := by
  intro t
  obtain ⟨u, hgt, hlim⟩ := exists_antitone_nnrat_gt t
  have hu : Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hgt⟩
  have hf_t : Tendsto (fun n ↦ f (u n : ℝ≥0)) atTop (𝓝 (f t)) :=
    (show Tendsto f (𝓝[>] t) (𝓝 (f t)) from hf t).comp hu
  have hg_t : Tendsto (fun n ↦ g (u n : ℝ≥0)) atTop (𝓝 (g t)) :=
    (show Tendsto g (𝓝[>] t) (𝓝 (g t)) from hg t).comp hu
  exact le_of_tendsto_of_tendsto hf_t hg_t (Eventually.of_forall fun n ↦ h (u n))

/-- The indicator path `t ↦ 1 {τ ≤ t}` of a fixed random time is right-continuous. -/
private lemma isRightContinuous_indicator_le_time' {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    IsRightContinuous fun t : ℝ≥0 ↦ {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  cases hτ : τ ω with
  | top =>
    have hfun : (fun t : ℝ≥0 ↦ {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        fun _ ↦ (0 : ℝ) := by
      funext t
      have hnot : ω ∉ {ω' : Ω | τ ω' ≤ t} := by
        simpa [hτ] using (WithTop.not_top_le_coe t)
      rw [Set.indicator_of_notMem hnot]
    rw [hfun]
    exact IsRightContinuous.const
  | coe a =>
    have hfun : (fun t : ℝ≥0 ↦ {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        fun t : ℝ≥0 ↦ if a ≤ t then (1 : ℝ) else 0 := by
      funext t
      by_cases hat : a ≤ t
      · have hmem : ω ∈ {ω' : Ω | τ ω' ≤ t} := by
          simp only [Set.mem_ofPred_eq, hτ]
          exact WithTop.coe_le_coe.2 hat
        rw [Set.indicator_of_mem hmem]
        simp [hat]
      · have hnot : ω ∉ {ω' : Ω | τ ω' ≤ t} := by
          simp only [Set.mem_ofPred_eq, hτ]
          intro hle
          exact hat (WithTop.coe_le_coe.1 hle)
        rw [Set.indicator_of_notMem hnot]
        simp [hat]
    rw [hfun]
    exact isRightContinuous_indicator_le_time a

/-- The dyadic floor is below the time. -/
private lemma dyadicFloor_le (n : ℕ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    dyadicFloor n τ ω ≤ τ ω := by
  cases hτ : τ ω with
  | top => simp [dyadicFloor, hτ]
  | coe t =>
    simp only [dyadicFloor, hτ, WithTop.map_coe, WithTop.coe_le_coe]
    rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < 2 ^ n)]
    calc ((⌊2 ^ n * t⌋₊ : ℕ) : ℝ≥0) ≤ 2 ^ n * t := by
          exact_mod_cast Nat.floor_le (show 0 ≤ 2 ^ n * t by positivity)
      _ = t * 2 ^ n := by ring

/-- The dyadic floors increase with the level. -/
private lemma dyadicFloor_mono (n : ℕ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    dyadicFloor n τ ω ≤ dyadicFloor (n + 1) τ ω := by
  cases hτ : τ ω with
  | top => simp [dyadicFloor, hτ]
  | coe t =>
    simp only [dyadicFloor, hτ, WithTop.map_coe, WithTop.coe_le_coe]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ≥0) < 2 ^ n)
      (by positivity : (0 : ℝ≥0) < 2 ^ (n + 1))]
    have hfloor_nat : 2 * ⌊2 ^ n * t⌋₊ ≤ ⌊2 ^ (n + 1) * t⌋₊ := by
      rw [Nat.le_floor_iff (show (0 : ℝ≥0) ≤ 2 ^ (n + 1) * t by positivity)]
      push_cast
      have hle : (⌊2 ^ n * t⌋₊ : ℝ≥0) ≤ 2 ^ n * t :=
        Nat.floor_le (show 0 ≤ 2 ^ n * t by positivity)
      calc (2 : ℝ≥0) * (⌊2 ^ n * t⌋₊ : ℝ≥0) ≤ 2 * (2 ^ n * t) := by gcongr
        _ = 2 ^ (n + 1) * t := by ring
    have hfloor : (2 : ℝ≥0) * (⌊2 ^ n * t⌋₊ : ℝ≥0) ≤ (⌊2 ^ (n + 1) * t⌋₊ : ℝ≥0) := by
      exact_mod_cast hfloor_nat
    calc ((⌊2 ^ n * t⌋₊ : ℝ≥0)) * 2 ^ (n + 1)
        = 2 * (⌊2 ^ n * t⌋₊ : ℝ≥0) * 2 ^ n := by ring
      _ ≤ (⌊2 ^ (n + 1) * t⌋₊ : ℝ≥0) * 2 ^ n := by gcongr

/-- The dyadic floor of a finite time tends to it. -/
private lemma tendsto_dyadicFloor_coe (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (⌊2 ^ n * t⌋₊ : ℝ≥0) / 2 ^ n) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  let m : ℕ → ℝ := fun n ↦ ((⌊2 ^ n * t⌋₊ : ℝ≥0) / 2 ^ n : ℝ≥0)
  change Tendsto m atTop (𝓝 (t : ℝ))
  have hm : ∀ n, m n = (((⌊2 ^ n * t⌋₊ : ℝ≥0) : ℝ) / (2 : ℝ) ^ n) := by
    intro n
    dsimp [m]
  have hlow : ∀ n, (t : ℝ) - (1 / 2 : ℝ) ^ n ≤ m n := by
    intro n
    rw [hm n]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hlt : ((2 ^ n * t : ℝ≥0) : ℝ) < (((⌊2 ^ n * t⌋₊ : ℝ≥0) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_floor_add_one (2 ^ n * t)
    have hlt' : (t : ℝ) * (2 : ℝ) ^ n < (((⌊2 ^ n * t⌋₊ : ℝ≥0) : ℝ) + 1) := by
      simpa [NNReal.coe_mul, NNReal.coe_pow, mul_comm] using hlt
    have hpow2 : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    rw [le_div_iff₀ hpow]
    have heq : ((t : ℝ) - (1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n =
        (t : ℝ) * (2 : ℝ) ^ n - 1 := by
      rw [sub_mul, hpow2]
    rw [heq]
    linarith
  have hup : ∀ n, m n ≤ (t : ℝ) := by
    intro n
    rw [hm n]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    rw [div_le_iff₀ hpow]
    have hle : (((⌊2 ^ n * t⌋₊ : ℝ≥0) : ℝ)) ≤ (t : ℝ) * (2 : ℝ) ^ n := by
      have hle0 := Nat.floor_le (show 0 ≤ 2 ^ n * t by positivity)
      have hleR : (((⌊2 ^ n * t⌋₊ : ℝ≥0) : ℝ)) ≤ ((2 ^ n * t : ℝ≥0) : ℝ) := by
        exact_mod_cast hle0
      simpa [NNReal.coe_mul, NNReal.coe_pow, mul_comm] using hleR
    exact hle
  have hpow0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlow_t : Tendsto (fun n : ℕ ↦ (t : ℝ) - (1 / 2 : ℝ) ^ n) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub hpow0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_t tendsto_const_nhds hlow hup

/-- The dyadic floor tends to the random time. -/
private lemma tendsto_dyadicFloor {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Tendsto (fun n : ℕ ↦ dyadicFloor n τ ω) atTop (𝓝 (τ ω)) := by
  cases hτ : τ ω with
  | top => simp [dyadicFloor, hτ]
  | coe t =>
    simp only [dyadicFloor, hτ, WithTop.map_coe]
    exact (WithTop.continuous_coe.tendsto t).comp (tendsto_dyadicFloor_coe t)

/-- The dyadic floor preserves the top value. -/
private lemma dyadicFloor_top {Ω : Type*} (n : ℕ) (τ : Ω → WithTop ℝ≥0) {ω : Ω}
    (h : τ ω = ⊤) : dyadicFloor n τ ω = ⊤ := by
  simp [dyadicFloor, h]

/-- The dyadic floor of a measurable random time is measurable. -/
private lemma measurable_dyadicFloor {Ω : Type*} {m : MeasurableSpace Ω}
    {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) (n : ℕ) :
    Measurable (dyadicFloor n τ) := by
  unfold dyadicFloor
  have hg : Measurable fun t : ℝ≥0 ↦ (⌊2 ^ n * t⌋₊ : ℝ≥0) / 2 ^ n := by
    have h1 : Measurable fun t : ℝ≥0 ↦ (⌊2 ^ n * t⌋₊ : ℕ) :=
      Nat.measurable_floor.comp (measurable_id.const_mul (2 ^ n : ℝ≥0))
    have h2 : Measurable fun k : ℕ ↦ (k : ℝ≥0) :=
      (continuous_of_discreteTopology : Continuous fun k : ℕ ↦ (k : ℝ≥0)).measurable
    exact (continuous_id.div_const (2 ^ n : ℝ≥0)).measurable.comp (h2.comp h1)
  have hmap : Measurable (WithTop.map (fun t : ℝ≥0 ↦ (⌊2 ^ n * t⌋₊ : ℝ≥0) / 2 ^ n)) := by
    apply WithTop.measurable_of_measurable_comp_coe
    have : (fun p : ℝ≥0 ↦ WithTop.map (fun t : ℝ≥0 ↦ (⌊2 ^ n * t⌋₊ : ℝ≥0) / 2 ^ n) ↑p) =
        fun p : ℝ≥0 ↦ ↑((⌊2 ^ n * p⌋₊ : ℝ≥0) / 2 ^ n) := by
      funext p
      rw [WithTop.map_coe]
    rw [this]
    exact WithTop.measurable_coe.comp hg
  simpa [Function.comp_def] using hmap.comp hτ

/-- [kallenberg2021], Lemma 10.8, the existence implicit in its statement: for every random time
`τ`, the conditional probabilities `P(τ ≤ t | 𝓕 t)` have an adapted version with right-continuous
paths. -/
theorem exists_isRightContinuous_condExp_le [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0}
    (hτ : Measurable τ) :
    ∃ X : ℝ≥0 → Ω → ℝ, Adapted 𝓕 X ∧ (∀ ω, IsRightContinuous fun t ↦ X t ω) ∧
      ∀ t : ℝ≥0, X t =ᵐ[P] P[{ω | τ ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t] := by
  classical
  let A : ℝ≥0 → Set Ω := fun t ↦ {ω | τ ω ≤ t}
  have hAm (t : ℝ≥0) : MeasurableSet (A t) := hτ (measurableSet_Iic (a := (t : WithTop ℝ≥0)))
  let cont : ℝ≥0 → Ω → ℝ := fun t ↦ P[(A t).indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t]
  have hInt : ∀ t : ℝ≥0, Integrable ((A t).indicator (fun _ ↦ (1 : ℝ))) P := fun t ↦
    (integrable_const (μ := P) (1 : ℝ)).indicator (hAm t)
  have hcontInt (t : ℝ≥0) : Integrable (cont t) P := integrable_condExp
  have hcontm (t : ℝ≥0) : Measurable[𝓕 t] (cont t) := stronglyMeasurable_condExp.measurable
  have hStrong : StronglyAdapted 𝓕 cont := fun t ↦ stronglyMeasurable_condExp
  have hSub : Submartingale cont 𝓕 P := by
    refine ⟨hStrong, fun i j hij ↦ ?_, hcontInt⟩
    have hle : (A i).indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[P]
        (A j).indicator (fun _ ↦ (1 : ℝ)) := by
      refine Eventually.of_forall fun ω ↦ ?_
      by_cases hωi : ω ∈ A i
      · have hωj : ω ∈ A j := by
          dsimp [A] at hωi ⊢
          exact hωi.trans (WithTop.coe_le_coe.2 hij)
        rw [Set.indicator_of_mem hωi, Set.indicator_of_mem hωj]
      · rw [Set.indicator_of_notMem hωi]
        by_cases hωj : ω ∈ A j
        · rw [Set.indicator_of_mem hωj]
          exact zero_le_one
        · rw [Set.indicator_of_notMem hωj]
    have hmono := condExp_mono (m := 𝓕 i) (hInt i) (hInt j) hle
    have htower : P[cont j | 𝓕 i] =ᵐ[P] P[(A j).indicator (fun _ ↦ (1 : ℝ)) | 𝓕 i] :=
      (condExp_congr_ae (EventuallyEq.rfl : cont j =ᵐ[P]
        P[(A j).indicator (fun _ ↦ (1 : ℝ)) | 𝓕 j])).trans
        (condExp_condExp_of_le (𝓕.mono hij) (𝓕.le j))
    filter_upwards [hmono, htower,
      (EventuallyEq.rfl : cont i =ᵐ[P] P[(A i).indicator (fun _ ↦ (1 : ℝ)) | 𝓕 i])]
      with ω h1 h2 h3
    rw [h3, h2]
    exact h1
  have hmean_eq : (fun t : ℝ≥0 ↦ ∫ ω, cont t ω ∂P) =
      fun t : ℝ≥0 ↦ P.real (A t) := by
    funext t
    calc ∫ ω, cont t ω ∂P = ∫ ω, (A t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
          integral_condExp (𝓕.le t)
      _ = P.real (A t) := integral_indicator_one (hAm t)
  have hmean : IsRightContinuous fun t : ℝ≥0 ↦ ∫ ω, cont t ω ∂P := by
    rw [hmean_eq]
    intro s
    have hmono : ∀ i j : ℝ≥0, s < i → i ≤ j → A i ⊆ A j := by
      intro i j _ hij ω hω
      dsimp [A] at hω ⊢
      exact hω.trans (WithTop.coe_le_coe.2 hij)
    have hne : ∀ r > s, P (A r) ≠ ∞ := fun r _ ↦ measure_ne_top P _
    have hmeas := tendsto_measure_biInter_gt (μ := P) (s := A) (a := s)
      (fun r _ ↦ (hAm r).nullMeasurableSet) hmono ⟨s + 1, lt_add_one s, hne _ (lt_add_one s)⟩
    have hinter : (⋂ r > s, A r) = A s := by
      simpa [A] using iInter_Ioi_le_eq τ s
    rw [hinter] at hmeas
    exact (ENNReal.continuousAt_toReal (measure_ne_top P (A s))).tendsto.comp hmeas
  obtain ⟨Z, hZmeas, hZcad, hZver, -⟩ :=
    ((submartingale_exists_isCadlag_version_tfae (𝓕 := 𝓕) (P := P) hSub).out 3 1).mp hmean
  have hZad : Adapted 𝓕 Z := fun t ↦
    measurable_of_ae_eq_of_complete h𝓕 (hcontm t) (hZver t)
  exact ⟨Z, hZad, fun ω ↦ (hZcad ω).isRightContinuous, fun t ↦ (hZver t).symm⟩

/-- The σ-field at an optional time is monotone in the time. -/
private lemma ambientSpace_mono' {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (h : ∀ ω, σ ω ≤ τ ω) :
    hσ.ambientSpace ≤ hτ.ambientSpace := by
  intro A hA
  refine ⟨hA.1, fun t ↦ ?_⟩
  have hset : A ∩ {ω | τ ω ≤ t} = (A ∩ {ω | σ ω ≤ t}) ∩ {ω | τ ω ≤ t} := by
    ext ω
    constructor
    · rintro ⟨hAω, hτt⟩
      exact ⟨⟨hAω, (h ω).trans hτt⟩, hτt⟩
    · rintro ⟨⟨hAω, _⟩, hτt⟩
      exact ⟨hAω, hτt⟩
  rw [hset]
  exact (hA.2 t).inter (hτ t)

/-- An adapted right-continuous process is progressively measurable. -/
private lemma isProgressive_of_adapted_isRightContinuous' {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    IsProgressive 𝓕 X := by
  intro t
  let mt : MeasurableSpace (Set.Iic t) := Subtype.instMeasurableSpace
  let mprod : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (𝓕 t)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ≥0,
      ∀ k n, c k n = min t (((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨a, ham, ha⟩ : ∃ a : ℕ → ℝ≥0 → ℕ, (∀ k, Measurable (a k)) ∧
      ∀ k s, a k s = ⌊((k : ℝ≥0) + 1) * s⌋₊ :=
    ⟨fun k s ↦ ⌊((k : ℝ≥0) + 1) * s⌋₊,
      fun k ↦ Nat.measurable_floor.comp (measurable_id.const_mul _), fun _ _ ↦ rfl⟩
  have h1 (k : ℕ) : @Measurable (Set.Iic t × Ω) ℝ mprod inferInstance
      fun p : Set.Iic t × Ω ↦ X (c k (a k p.1)) p.2 := by
    have h : @Measurable (ℕ × Ω) ℝ (MeasurableSpace.prod inferInstance (𝓕 t)) inferInstance
        fun q : ℕ × Ω ↦ X (c k q.1) q.2 := by
      apply measurable_from_prod_countable_right
      intro n
      exact (hX (c k n)).mono (𝓕.mono ((hc k n).trans_le (min_le_left _ _))) le_rfl
    have h' : @Measurable (Set.Iic t × Ω) (ℕ × Ω) mprod
        (MeasurableSpace.prod inferInstance (𝓕 t))
        fun p : Set.Iic t × Ω ↦ (a k p.1, p.2) := by
      refine @Measurable.prodMk (Set.Iic t × Ω) mprod ℕ Ω inferInstance (𝓕 t)
        (fun p : Set.Iic t × Ω ↦ a k p.1) (fun p : Set.Iic t × Ω ↦ p.2) ?_ ?_
      · have hfst : @Measurable (Set.Iic t × Ω) (Set.Iic t) mprod mt Prod.fst :=
          @measurable_fst (Set.Iic t) Ω mt (𝓕 t)
        have hval : @Measurable (Set.Iic t) ℝ≥0 mt inferInstance Subtype.val :=
          measurable_subtype_coe
        exact (ham k).comp (hval.comp hfst)
      · exact @measurable_snd (Set.Iic t) Ω mt (𝓕 t)
    exact h.comp h'
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨⟨s, hs⟩, ω⟩ := p
  have hs' : s ≤ t := hs
  change Tendsto (fun k ↦ X (c k (a k s)) ω) atTop (𝓝 (X s ω))
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    rw [hc, ha]
    refine le_min hs' ((le_div_iff₀ (by positivity)).2 ?_)
    rw [mul_comm]
    exact (Nat.lt_floor_add_one _).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    rw [hc, ha]
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity), add_mul s, one_div_mul_cancel hk, mul_comm s]
    exact add_le_add (Nat.floor_le zero_le) le_rfl
  have h4 : Tendsto (fun k ↦ c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, Filter.Eventually.of_forall h2⟩)

/-- An adapted right-continuous real process is strongly progressive. -/
private lemma isStronglyProgressive_of_adapted_rightContinuous' {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    IsStronglyProgressive 𝓕 X :=
  (isProgressive_of_adapted_isRightContinuous' hX hrc).isStronglyProgressive

/-! ### Optional sampling at countable and general optional times -/

/-- The book's σ-field at an optional time is contained in the ambient σ-field. -/
private lemma ambientSpace_le' {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    hσ.ambientSpace ≤ m := fun _ hA ↦ hA.1

/-- On the atom `{σ = i}`, the book's σ-field at `σ` and the filtration at `i` have the same trace.
-/
private lemma measurableSet_eq_inter_iff' {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    (i : ℝ≥0) (B : Set Ω) :
    MeasurableSet[hσ.ambientSpace] ({ω | σ ω = (i : WithTop ℝ≥0)} ∩ B) ↔
      MeasurableSet[𝓕 i] ({ω | σ ω = (i : WithTop ℝ≥0)} ∩ B) := by
  constructor
  · intro h
    have h' := h.2 i
    have he : {ω | σ ω = (i : WithTop ℝ≥0)} ∩ B ∩ {ω | σ ω ≤ i} =
        {ω | σ ω = (i : WithTop ℝ≥0)} ∩ B :=
      Set.inter_eq_left.2 fun ω hω ↦ le_of_eq hω.1
    rwa [he] at h'
  · intro h
    refine ⟨(𝓕.le i) _ h, fun t ↦ ?_⟩
    by_cases hit : i ≤ t
    · have he : {ω | σ ω = (i : WithTop ℝ≥0)} ∩ B ∩ {ω | σ ω ≤ t} =
          {ω | σ ω = (i : WithTop ℝ≥0)} ∩ B :=
        Set.inter_eq_left.2 fun ω hω ↦
          (le_of_eq hω.1).trans (WithTop.coe_le_coe.2 hit)
      rw [he]
      exact 𝓕.mono hit _ h
    · convert @MeasurableSet.empty Ω (𝓕 t) using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨h1, -⟩ h2
      rw [h1] at h2
      exact hit (WithTop.coe_le_coe.1 h2)

/-- Almost-sure statements indexed by a countable range may be tested at each value. -/
private lemma ae_of_forall_eq' {σ : Ω → WithTop ℝ≥0} (hc : (Set.range σ).Countable)
    {p : Ω → Prop} (h : ∀ x ∈ Set.range σ, ∀ᵐ ω ∂P, σ ω = x → p ω) : ∀ᵐ ω ∂P, p ω := by
  filter_upwards [(ae_ball_iff hc).2 h] with ω hω
  exact hω (σ ω) ⟨ω, rfl⟩ rfl

/-- The event `{σ < ∞}` is measurable in the ambient σ-field. -/
private lemma measurableSet_lt_top_of_isStoppingTime' {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) : MeasurableSet {ω | σ ω < ⊤} := by
  have hset : {ω | σ ω < ⊤} = ⋃ n : ℕ, {ω | σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      cases hω : σ ω with
      | top => simp [hω] at h
      | coe a =>
        obtain ⟨n, hn⟩ := exists_nat_ge a
        exact ⟨n, WithTop.coe_le_coe.2 hn⟩
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt hn (WithTop.coe_lt_top (n : ℝ≥0))
  rw [hset]
  exact MeasurableSet.iUnion fun n ↦ (𝓕.le n) _ (hσ.measurableSet_le n)

/-- Evaluating `stoppedValue` at a finite constant value. -/
private lemma stoppedValue_coe_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) {σ : Ω → WithTop ℝ≥0} {ω : Ω}
    {i : ℝ≥0} (h : σ ω = (i : WithTop ℝ≥0)) : stoppedValue X σ ω = X i ω := by
  simp only [stoppedValue, h]
  rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top (a := i))]
  rfl

/-- At a finite hitting time of an open set by a right-continuous path, the path is at least the
threshold defining the open set. -/
private lemma le_at_hittingPos_of_isRightContinuous {f : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hf : IsRightContinuous fun t ↦ f t ω) {ε : ℝ}
    (hfin : hittingPos f (Set.Ioi ε) ω < ⊤) :
    ε ≤ f (hittingPos f (Set.Ioi ε) ω).untopA ω := by
  set κ := hittingPos f (Set.Ioi ε) ω with hκdef
  have hκtop : κ ≠ ⊤ := ne_of_lt hfin
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hκtop
  have hκk : κ = (k : WithTop ℝ≥0) := hk.symm
  have hvalu : κ.untopA = k := by
    rw [hκk]
    rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top (a := k))]
    rfl
  rw [show (hittingPos f (Set.Ioi ε) ω).untopA = k by simpa [hκdef] using hvalu]
  by_contra hnot
  have hlt : f k ω < ε := lt_of_not_ge hnot
  have hev : ∀ᶠ s in 𝓝[>] k, f s ω < ε :=
    (show Tendsto (fun t : ℝ≥0 ↦ f t ω) (𝓝[>] k) (𝓝 (f k ω)) from hf k).eventually
      (Iio_mem_nhds hlt)
  obtain ⟨u, hku, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := k)).1 hev
  have hltu : κ < (u : WithTop ℝ≥0) := by
    rw [hκk]
    exact WithTop.coe_lt_coe.2 hku
  obtain ⟨r, hr0, hrε, hru⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1 hltu
  have hκle : κ ≤ (r : WithTop ℝ≥0) := sInf_le ⟨r, ⟨hr0, hrε⟩, rfl⟩
  have hkr : k ≤ r := by
    rw [hκk] at hκle
    exact WithTop.coe_le_coe.1 hκle
  have hru' : r < u := WithTop.coe_lt_coe.1 hru
  have hkr_ne : k ≠ r := by
    intro he
    rw [he] at hlt
    exact not_lt_of_ge (le_of_lt hrε) hlt
  have hfr_lt : f r ω < ε := hsub ⟨lt_of_le_of_ne hkr hkr_ne, hru'⟩
  exact not_lt_of_ge (le_of_lt hrε) hfr_lt

/-- A bounded martingale indexed by continuous time has an everywhere càdlàg version, whose limit at
infinity is the indicator of the terminal event. -/
private lemma exists_isCadlag_version_condExp_event [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    {B : Set Ω} (hB : MeasurableSet B) (hBsup : MeasurableSet[⨆ t : ℝ≥0, 𝓕 t] B) :
    ∃ Z : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Z t)) ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
      (∀ t, Z t =ᵐ[P] P[B.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t]) ∧
      ∀ᵐ ω ∂P, ω ∉ B → Tendsto (fun t : ℝ≥0 ↦ Z t ω) atTop (𝓝 0) := by
  classical
  let ξ : Ω → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hξint : Integrable ξ P := (integrable_const (μ := P) (1 : ℝ)).indicator hB
  let M : ℝ≥0 → Ω → ℝ := fun t ↦ P[ξ | 𝓕 t]
  have hM : Martingale M 𝓕 P := by
    refine ⟨fun t ↦ stronglyMeasurable_condExp, fun i j hij ↦ ?_⟩
    exact condExp_condExp_of_le (𝓕.mono hij) (𝓕.le j)
  obtain ⟨Z, hZm, hZcad, hZver, -⟩ :=
    Kallenberg.martingale_exists_isCadlag_version (𝓕 := 𝓕) (P := P) hM
  refine ⟨Z, hZm, hZcad, fun t ↦ (hZver t : M t =ᵐ[P] Z t).symm, ?_⟩
  let 𝓕Q : Filtration ℚ≥0 m :=
    { seq := fun q ↦ 𝓕 (q : ℝ≥0)
      mono' := fun i j hij A hA ↦ 𝓕.mono (NNRat.cast_le.2 hij) A hA
      le' := fun q A hA ↦ 𝓕.le (q : ℝ≥0) A hA }
  have hsup_eq : (⨆ q : ℚ≥0, 𝓕Q q) = ⨆ t : ℝ≥0, 𝓕 t := by
    refine le_antisymm (iSup_le fun q ↦ le_iSup (fun t : ℝ≥0 ↦ 𝓕 t) (q : ℝ≥0)) ?_
    refine iSup_le fun t ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have htq : t ≤ (((n : ℚ≥0) : ℝ≥0)) := le_of_lt (by exact_mod_cast hn)
    exact (𝓕.mono htq) |>.trans (le_iSup (fun q : ℚ≥0 ↦ 𝓕Q q) (n : ℚ≥0))
  have hlim_q := (Kallenberg.tendsto_condExp_atTop (P := P) 𝓕Q hξint).1
  have hle_sup : (⨆ q : ℚ≥0, 𝓕Q q) ≤ m := iSup_le fun q ↦ 𝓕.le (q : ℝ≥0)
  have hξsm : StronglyMeasurable[⨆ q : ℚ≥0, 𝓕Q q] ξ := by
    have hm : Measurable[⨆ q : ℚ≥0, 𝓕Q q] ξ := by
      refine Measurable.indicator (measurable_const (a := (1 : ℝ))) ?_
      rwa [hsup_eq]
    exact hm.stronglyMeasurable
  have hcondsup : P[ξ | ⨆ q : ℚ≥0, 𝓕Q q] =ᵐ[P] ξ := by
    rw [condExp_of_stronglyMeasurable hle_sup hξsm hξint]
  have hMrat : ∀ᵐ ω ∂P, Tendsto (fun q : ℚ≥0 ↦ M (q : ℝ≥0) ω) atTop (𝓝 (ξ ω)) := by
    filter_upwards [hlim_q, hcondsup] with ω h1 h2
    rw [h2] at h1
    simpa [M, 𝓕Q] using h1
  have hZrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, Z (q : ℝ≥0) ω = M (q : ℝ≥0) ω :=
    ae_all_iff.2 fun q ↦ (hZver (q : ℝ≥0)).symm
  have hZtend : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ Z t ω) atTop (𝓝 (ξ ω)) := by
    filter_upwards [hMrat, hZrat] with ω hMlim hZq
    rw [tendsto_order]
    constructor
    · intro a ha
      let c := (a + ξ ω) / 2
      have hac : a < c := by dsimp [c]; linarith
      have hcξ : c < ξ ω := by dsimp [c]; linarith
      have hevM : ∀ᶠ q : ℚ≥0 in atTop, c < M (q : ℝ≥0) ω :=
        hMlim.eventually (Ioi_mem_nhds hcξ)
      obtain ⟨q0, hq0⟩ := eventually_atTop.1 hevM
      filter_upwards [eventually_ge_atTop (q0 : ℝ≥0)] with t ht
      obtain ⟨u, hgt, hulim⟩ := exists_antitone_nnrat_gt t
      have hu_nhds : Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝[>] t) :=
        tendsto_nhdsWithin_iff.2 ⟨hulim, .of_forall hgt⟩
      have hZlim : Tendsto (fun n ↦ Z (u n : ℝ≥0) ω) atTop (𝓝 (Z t ω)) :=
        (show Tendsto (fun s : ℝ≥0 ↦ Z s ω) (𝓝[>] t) (𝓝 (Z t ω)) from
          (hZcad ω).isRightContinuous t).comp hu_nhds
      have hge_c : ∀ n, c ≤ Z (u n : ℝ≥0) ω := by
        intro n
        have hut : (q0 : ℝ≥0) ≤ (u n : ℝ≥0) := ht.trans (le_of_lt (hgt n))
        have hqu : q0 ≤ u n := by exact_mod_cast hut
        have hMc : c < M (u n : ℝ≥0) ω := hq0 (u n) hqu
        rw [hZq (u n)]
        exact le_of_lt hMc
      have hcZ : c ≤ Z t ω := ge_of_tendsto hZlim (Eventually.of_forall hge_c)
      exact lt_of_lt_of_le hac hcZ
    · intro b hb
      let c := (ξ ω + b) / 2
      have hξc : ξ ω < c := by dsimp [c]; linarith
      have hcb : c < b := by dsimp [c]; linarith
      have hevM : ∀ᶠ q : ℚ≥0 in atTop, M (q : ℝ≥0) ω < c :=
        hMlim.eventually (Iio_mem_nhds hξc)
      obtain ⟨q0, hq0⟩ := eventually_atTop.1 hevM
      filter_upwards [eventually_ge_atTop (q0 : ℝ≥0)] with t ht
      obtain ⟨u, hgt, hulim⟩ := exists_antitone_nnrat_gt t
      have hu_nhds : Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝[>] t) :=
        tendsto_nhdsWithin_iff.2 ⟨hulim, .of_forall hgt⟩
      have hZlim : Tendsto (fun n ↦ Z (u n : ℝ≥0) ω) atTop (𝓝 (Z t ω)) :=
        (show Tendsto (fun s : ℝ≥0 ↦ Z s ω) (𝓝[>] t) (𝓝 (Z t ω)) from
          (hZcad ω).isRightContinuous t).comp hu_nhds
      have hle_c : ∀ n, Z (u n : ℝ≥0) ω ≤ c := by
        intro n
        have hut : (q0 : ℝ≥0) ≤ (u n : ℝ≥0) := ht.trans (le_of_lt (hgt n))
        have hqu : q0 ≤ u n := by exact_mod_cast hut
        have hMc : M (u n : ℝ≥0) ω < c := hq0 (u n) hqu
        rw [hZq (u n)]
        exact le_of_lt hMc
      have hZc : Z t ω ≤ c := le_of_tendsto hZlim (Eventually.of_forall hle_c)
      exact lt_of_le_of_lt hZc hcb
  filter_upwards [hZtend] with ω hω hnotB
  simpa [ξ, Set.indicator_of_notMem hnotB] using hω

/-- The value at an optional time of an adapted right-continuous real process is measurable with
respect to the book's σ-field at that time. -/
private lemma measurable_stoppedValue_ambientSpace {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) :
    Measurable[hρ.ambientSpace] (stoppedValue X ρ) := by
  have hprog := isStronglyProgressive_of_adapted_rightContinuous' hX hrc
  have hmeas : Measurable[hρ.measurableSpace] (stoppedValue X ρ) :=
    measurable_stoppedValue hprog hρ
  have hle : hρ.measurableSpace ≤ hρ.ambientSpace := by
    rw [measurableSpace_eq_ambientSpace_inf]
    exact inf_le_left
  exact Measurable.mono hmeas hle le_rfl

/-- The event `{ρ < ∞}` belongs to the book's σ-field at `ρ`. -/
private lemma measurableSet_lt_top_ambientSpace {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) :
    MeasurableSet[hρ.ambientSpace] {ω | ρ ω < ⊤} := by
  refine ⟨measurableSet_lt_top_of_isStoppingTime' hρ, fun t ↦ ?_⟩
  have hset : {ω | ρ ω < ⊤} ∩ {ω | ρ ω ≤ t} = {ω | ρ ω ≤ t} := by
    ext ω
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨lt_of_le_of_lt h (WithTop.coe_lt_top t), h⟩
  rw [hset]
  exact hρ t

/-- Optional sampling at a stopping time with countably many values, for a process equal to the
conditional probability `P(τ' ≤ t | 𝓕 t)` at each deterministic time. -/
private lemma stoppedValue_ae_eq_condExp_of_countable_range' [IsProbabilityMeasure P]
    {τ' : Ω → WithTop ℝ≥0} (hτ'm : Measurable τ')
    {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ t : ℝ≥0, X t =ᵐ[P] P[{ω | τ' ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t])
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hc : (Set.range σ).Countable) :
    ∀ᵐ ω ∂P, σ ω < ⊤ → stoppedValue X σ ω =
      (P[({ω | τ' ω ≤ σ ω} ∩ {ω | σ ω < ⊤}).indicator (fun _ ↦ (1 : ℝ)) |
        hσ.ambientSpace]) ω := by
  classical
  let E : Set Ω := {ω | τ' ω ≤ σ ω} ∩ {ω | σ ω < ⊤}
  have hσm : Measurable σ :=
    (measurable_ambientSpace hσ).mono (ambientSpace_le' hσ) le_rfl
  have hEm : MeasurableSet E :=
    (measurableSet_le hτ'm hσm).inter (measurableSet_lt_top_of_isStoppingTime' hσ)
  have hEint : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (μ := P) (1 : ℝ)).indicator hEm
  refine ae_of_forall_eq' hc (p := fun ω ↦ σ ω < ⊤ → stoppedValue X σ ω =
      (P[E.indicator (fun _ ↦ (1 : ℝ)) | hσ.ambientSpace]) ω) fun x hx ↦ ?_
  cases x with
  | top =>
    filter_upwards with ω hω hfin
    rw [hω] at hfin
    simp at hfin
  | coe i =>
    let A : Set Ω := {ω | σ ω = (i : WithTop ℝ≥0)}
    have hAi : MeasurableSet[𝓕 i] A := hσ.measurableSet_eq_of_countable_range hc i
    have hAeq : ({ω | σ ω = (i : WithTop ℝ≥0)} ∩ Set.univ) = A := by
      ext ω
      simp [A]
    have hAamb : MeasurableSet[hσ.ambientSpace] A := by
      have h := (measurableSet_eq_inter_iff' hσ i Set.univ).2 (hAeq ▸ hAi)
      rwa [hAeq] at h
    have hAam : MeasurableSet A := (𝓕.le i) _ hAi
    have hτ'i : MeasurableSet {ω | τ' ω ≤ (i : WithTop ℝ≥0)} :=
      hτ'm (measurableSet_Iic (a := (i : WithTop ℝ≥0)))
    have hξint : Integrable ({ω | τ' ω ≤ (i : WithTop ℝ≥0)}.indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (μ := P) (1 : ℝ)).indicator hτ'i
    have hfields : ∀ B, MeasurableSet[𝓕 i] (A ∩ B) ↔
        MeasurableSet[hσ.ambientSpace] (A ∩ B) := fun B ↦
      (measurableSet_eq_inter_iff' hσ i B).symm
    have hvars : ({ω | τ' ω ≤ (i : WithTop ℝ≥0)}.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[P.restrict A]
        E.indicator (fun _ ↦ (1 : ℝ)) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hAam]
      refine Eventually.of_forall fun ω hω ↦ ?_
      have hσi : σ ω = (i : WithTop ℝ≥0) := hω
      by_cases h : τ' ω ≤ (i : WithTop ℝ≥0)
      · have hτσ : τ' ω ≤ σ ω := by simpa [hσi] using h
        have hfin : σ ω < ⊤ := by
          simpa [hσi] using (WithTop.coe_lt_top i)
        have hE : ω ∈ E := ⟨hτσ, hfin⟩
        have hmem : ω ∈ {ω' : Ω | τ' ω' ≤ (i : WithTop ℝ≥0)} := h
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hE]
      · have hτσ : ¬ τ' ω ≤ σ ω := by simpa [hσi] using h
        have hE : ω ∉ E := fun hE ↦ hτσ hE.1
        have hmem : ω ∉ {ω' : Ω | τ' ω' ≤ (i : WithTop ℝ≥0)} := h
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hE]
    have hcond := Internal.Conditioning.condExp_ae_eq_restrict_of_eq_on (P := P)
      (𝓕 := 𝓕 i) (𝓖 := hσ.ambientSpace) (𝓕.le i) (ambientSpace_le' hσ)
      hξint hEint hAi hAamb hfields hvars
    have hXi : X i =ᵐ[P.restrict A] P[{ω | τ' ω ≤ (i : WithTop ℝ≥0)}.indicator
        (fun _ ↦ (1 : ℝ)) | 𝓕 i] := (hX i).filter_mono ae_restrict_le
    have hres : X i =ᵐ[P.restrict A] (P[E.indicator (fun _ ↦ (1 : ℝ)) | hσ.ambientSpace]) :=
      hXi.trans hcond
    have hglob : ∀ᵐ ω ∂P, ω ∈ A → X i ω =
        (P[E.indicator (fun _ ↦ (1 : ℝ)) | hσ.ambientSpace]) ω :=
      (ae_restrict_iff' hAam).1 hres
    filter_upwards [hglob] with ω hω hσeq hfin
    have hωA : ω ∈ A := hσeq
    rw [stoppedValue_coe_eq X hσeq, hω hωA]

/-- For a right-continuous filtration, an optional time is weakly optional. -/
private lemma isWeaklyOptional_of_isStoppingTime' [𝓕.IsRightContinuous]
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) : IsWeaklyOptional 𝓕 ρ := by
  apply (isWeaklyOptional_iff (𝓕 := 𝓕) (τ := ρ)).2
  rwa [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)]

/-- Along a decreasing sequence of stopping times converging to `ρ`, the stopped values of a
right-continuous process converge to the value at `ρ` (with the value `0` at infinity). -/
private lemma tendsto_indicator_stoppedValue_of_antitone_tendsto {X : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    {σ : ℕ → Ω → WithTop ℝ≥0} {ρ : Ω → WithTop ℝ≥0}
    (hanti : ∀ ω, Antitone fun n ↦ σ n ω)
    (htend : ∀ ω, Tendsto (fun n ↦ σ n ω) atTop (𝓝 (ρ ω))) (ω : Ω) :
    Tendsto (fun n ↦ {ω' | σ n ω' < ⊤}.indicator (stoppedValue X (σ n)) ω) atTop
      (𝓝 ({ω' | ρ ω' < ⊤}.indicator (stoppedValue X ρ) ω)) := by
  by_cases htop : ρ ω = ⊤
  · have hge : ∀ n, ρ ω ≤ σ n ω := by
      intro n
      exact le_of_tendsto (htend ω) (by
        filter_upwards [eventually_ge_atTop n] with m hm
        exact hanti ω hm)
    have hall : ∀ n, σ n ω = ⊤ := fun n ↦ by
      have h := hge n
      rw [htop] at h
      exact top_le_iff.1 h
    have hfun : (fun n ↦ {ω' | σ n ω' < ⊤}.indicator (stoppedValue X (σ n)) ω) =
        fun _ ↦ (0 : ℝ) := by
      funext n
      have hnot : ω ∉ {ω' : Ω | σ n ω' < ⊤} := by simp [hall n]
      rw [Set.indicator_of_notMem hnot]
    have h0 : ({ω' | ρ ω' < ⊤}.indicator (stoppedValue X ρ) ω) = 0 := by
      have hnot : ω ∉ {ω' : Ω | ρ ω' < ⊤} := by simp [htop]
      rw [Set.indicator_of_notMem hnot]
    rw [hfun, h0]
    exact tendsto_const_nhds
  · obtain ⟨r, hρr⟩ := WithTop.ne_top_iff_exists.mp htop
    have hρr' : ρ ω = (r : WithTop ℝ≥0) := hρr.symm
    have hge : ∀ n, (r : WithTop ℝ≥0) ≤ σ n ω := by
      intro n
      have h := le_of_tendsto (htend ω) (by
        filter_upwards [eventually_ge_atTop n] with m hm
        exact hanti ω hm)
      simpa [hρr'] using h
    have hfin_ev : ∀ᶠ n in atTop, σ n ω < ⊤ := by
      have hmem : Set.Iio ((r + 1 : ℝ≥0) : WithTop ℝ≥0) ∈ 𝓝 (ρ ω) := by
        rw [hρr']
        exact Iio_mem_nhds (WithTop.coe_lt_coe.2 (lt_add_one r))
      filter_upwards [(htend ω).eventually hmem] with n hn
      exact lt_of_lt_of_le hn le_top
    let u : ℕ → ℝ≥0 := fun n ↦ (σ n ω).untopA
    have hun : ∀ᶠ n in atTop, σ n ω = ((u n : ℝ≥0) : WithTop ℝ≥0) := by
      filter_upwards [hfin_ev] with n hn
      cases h : σ n ω with
      | top => exact absurd h (ne_of_lt hn)
      | coe v =>
        simp only [u, h]
        rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top (a := v))]
        rfl
    have hu_tend : Tendsto u atTop (𝓝 r) := by
      rw [tendsto_order]
      constructor
      · intro a ha
        have hmem : Set.Ioi (a : WithTop ℝ≥0) ∈ 𝓝 (ρ ω) := by
          rw [hρr']
          exact IsOpen.mem_nhds isOpen_Ioi (WithTop.coe_lt_coe.2 ha)
        filter_upwards [(htend ω).eventually hmem, hun] with n hn hσu
        rw [hσu] at hn
        exact WithTop.coe_lt_coe.1 hn
      · intro b hb
        have hmem : Set.Iio (b : WithTop ℝ≥0) ∈ 𝓝 (ρ ω) := by
          rw [hρr']
          exact IsOpen.mem_nhds isOpen_Iio (WithTop.coe_lt_coe.2 hb)
        filter_upwards [(htend ω).eventually hmem, hun] with n hn hσu
        rw [hσu] at hn
        exact WithTop.coe_lt_coe.1 hn
    have hstop_eq (n : ℕ) (hn : σ n ω = ((u n : ℝ≥0) : WithTop ℝ≥0)) :
        stoppedValue X (σ n) ω = X (u n) ω := by
      simp only [stoppedValue]
      rw [hn]
      rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top (a := u n))]
      rfl
    have htarget : ({ω' | ρ ω' < ⊤}.indicator (stoppedValue X ρ) ω) = X r ω := by
      have hmem : ω ∈ {ω' : Ω | ρ ω' < ⊤} := by
        change ρ ω < ⊤
        rw [hρr']
        exact WithTop.coe_lt_top r
      rw [Set.indicator_of_mem hmem]
      exact stoppedValue_coe_eq X hρr'
    by_cases hex : ∃ n0, σ n0 ω = (r : WithTop ℝ≥0)
    · obtain ⟨n0, hn0⟩ := hex
      have hev : (fun n ↦ {ω' | σ n ω' < ⊤}.indicator (stoppedValue X (σ n)) ω) =ᶠ[atTop]
          fun _ ↦ X r ω := by
        filter_upwards [eventually_ge_atTop n0] with n hn
        have hσn : σ n ω = (r : WithTop ℝ≥0) := by
          refine le_antisymm ?_ (hge n)
          rw [← hn0]
          exact hanti ω hn
        have hmem : ω ∈ {ω' : Ω | σ n ω' < ⊤} := by
          change σ n ω < ⊤
          rw [hσn]
          exact WithTop.coe_lt_top r
        rw [Set.indicator_of_mem hmem]
        simpa using stoppedValue_coe_eq X hσn
      rw [htarget]
      exact Tendsto.congr' hev.symm tendsto_const_nhds
    · have hgt_ev : ∀ᶠ n in atTop, r < u n := by
        filter_upwards [hun] with n hσu
        have h := hge n
        rw [hσu] at h
        have hne : u n ≠ r := by
          intro he
          exact hex ⟨n, by rw [hσu, he]⟩
        exact lt_of_le_of_ne (WithTop.coe_le_coe.1 h) hne.symm
      have hu_nhds : Tendsto u atTop (𝓝[>] r) :=
        tendsto_nhdsWithin_iff.2 ⟨hu_tend, hgt_ev⟩
      have hXlim : Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (X r ω)) :=
        (show Tendsto (fun t : ℝ≥0 ↦ X t ω) (𝓝[>] r) (𝓝 (X r ω)) from hrc ω r).comp hu_nhds
      have hfeq : (fun n ↦ {ω' | σ n ω' < ⊤}.indicator (stoppedValue X (σ n)) ω) =ᶠ[atTop]
          fun n ↦ X (u n) ω := by
        filter_upwards [hun] with n hσu
        have hmem : ω ∈ {ω' : Ω | σ n ω' < ⊤} := by
          change σ n ω < ⊤
          rw [hσu]
          exact WithTop.coe_lt_top (u n)
        rw [Set.indicator_of_mem hmem, hstop_eq n hσu]
      rw [htarget]
      exact Tendsto.congr' hfeq.symm hXlim

/-- For a bounded right-continuous process equal to `P(τ' ≤ t | 𝓕 t)` at deterministic times, the
expectation of the stopped value at an optional time equals the probability of `{τ' ≤ ρ < ∞}`. -/
private lemma integral_stoppedValue_eq_measure_real [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    {τ' : Ω → WithTop ℝ≥0} (hτ'm : Measurable τ')
    {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ t : ℝ≥0, X t =ᵐ[P] P[{ω | τ' ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t])
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    (hbdd : ∀ᵐ ω ∂P, ∀ t, |X t ω| ≤ 1)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    ∫ ω in {ω | ρ ω < ⊤}, stoppedValue X ρ ω ∂P =
      P.real {ω | τ' ω ≤ ρ ω ∧ ρ ω < ⊤} := by
  classical
  obtain ⟨σ, hσopt, hσcnt, hσprop⟩ :=
    exists_isStoppingTime_antitone (isWeaklyOptional_of_isStoppingTime' hρ)
  let An : ℕ → Set Ω := fun n ↦ {ω | σ n ω < ⊤}
  let En : ℕ → Set Ω := fun n ↦ {ω | τ' ω ≤ σ n ω} ∩ An n
  let A : Set Ω := {ω | ρ ω < ⊤}
  let E : Set Ω := {ω | τ' ω ≤ ρ ω} ∩ A
  have hAnm (n : ℕ) : MeasurableSet (An n) :=
    measurableSet_lt_top_of_isStoppingTime' (hσopt n)
  have hAm : MeasurableSet A := measurableSet_lt_top_of_isStoppingTime' hρ
  have hρm : Measurable ρ :=
    (measurable_ambientSpace hρ).mono (ambientSpace_le' hρ) le_rfl
  have hEm : MeasurableSet E := (measurableSet_le hτ'm hρm).inter hAm
  have hσnm (n : ℕ) : Measurable (σ n) :=
    (measurable_ambientSpace (hσopt n)).mono (ambientSpace_le' (hσopt n)) le_rfl
  have hEnm (n : ℕ) : MeasurableSet (En n) :=
    (measurableSet_le hτ'm (hσnm n)).inter (hAnm n)
  have hEnint (n : ℕ) : Integrable ((En n).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (μ := P) (1 : ℝ)).indicator (hEnm n)
  have hAnG (n : ℕ) : MeasurableSet[(hσopt n).ambientSpace] (An n) := by
    refine ⟨hAnm n, fun t ↦ ?_⟩
    have hset : An n ∩ {ω | σ n ω ≤ (t : WithTop ℝ≥0)} = {ω | σ n ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨lt_of_le_of_lt h (WithTop.coe_lt_top t), h⟩
    rw [hset]
    exact hσopt n t
  let fn : ℕ → Ω → ℝ := fun n ↦ (An n).indicator (stoppedValue X (σ n))
  have hInt_n (n : ℕ) : ∫ ω, fn n ω ∂P = P.real (En n) := by
    have hdis := stoppedValue_ae_eq_condExp_of_countable_range' hτ'm hX (hσopt n) (hσcnt n)
    have h1 : ∫ ω, fn n ω ∂P = ∫ ω in An n, stoppedValue X (σ n) ω ∂P :=
      integral_indicator (hAnm n)
    have h2 : ∫ ω in An n, stoppedValue X (σ n) ω ∂P =
        ∫ ω in An n, (P[(En n).indicator (fun _ ↦ (1 : ℝ)) | (hσopt n).ambientSpace]) ω ∂P :=
      setIntegral_congr_ae (hAnm n) hdis
    have h3 : ∫ ω in An n, (P[(En n).indicator (fun _ ↦ (1 : ℝ)) |
          (hσopt n).ambientSpace]) ω ∂P =
        ∫ ω in An n, (En n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
      setIntegral_condExp (ambientSpace_le' (hσopt n)) (hEnint n) (hAnG n)
    have h4 : ∫ ω in An n, (En n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (En n) := by
      rw [← integral_indicator (hAnm n)]
      have hind_eq : (An n).indicator ((En n).indicator (fun _ ↦ (1 : ℝ))) =
          (En n).indicator (fun _ ↦ (1 : ℝ)) := by
        funext ω
        by_cases hω : ω ∈ En n
        · have hωA : ω ∈ An n := hω.2
          simp only [Set.indicator_of_mem hω, Set.indicator_of_mem hωA]
        · have hzero : (En n).indicator (fun _ ↦ (1 : ℝ)) ω = 0 := by
            simp [Set.indicator_of_notMem hω]
          by_cases hωA : ω ∈ An n
          · rw [Set.indicator_of_mem hωA, hzero]
          · rw [Set.indicator_of_notMem hωA, hzero]
      rw [hind_eq]
      exact integral_indicator_one (hEnm n)
    exact h1.trans (h2.trans (h3.trans h4))
  have hge : ∀ (ω : Ω) (n : ℕ), ρ ω ≤ σ n ω := by
    intro ω n
    exact le_of_tendsto (hσprop ω).2 (by
      filter_upwards [eventually_ge_atTop n] with m hm
      exact (hσprop ω).1 hm)
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ fn n ω) atTop
      (𝓝 (A.indicator (stoppedValue X ρ) ω)) :=
    Eventually.of_forall fun ω ↦
      tendsto_indicator_stoppedValue_of_antitone_tendsto hrc (fun ω ↦ (hσprop ω).1)
        (fun ω ↦ (hσprop ω).2) ω
  have hfn_meas (n : ℕ) : AEStronglyMeasurable (fn n) P := by
    let g : Ω → ℝ := (An n).indicator (P[(En n).indicator (fun _ ↦ (1 : ℝ)) |
      (hσopt n).ambientSpace])
    have hgm : Measurable (P[(En n).indicator (fun _ ↦ (1 : ℝ)) |
        (hσopt n).ambientSpace]) :=
      (stronglyMeasurable_condExp.mono (ambientSpace_le' (hσopt n))).measurable
    have hga : AEStronglyMeasurable g P :=
      (hgm.indicator (hAnm n)).aestronglyMeasurable
    have hdis := stoppedValue_ae_eq_condExp_of_countable_range' hτ'm hX (hσopt n) (hσcnt n)
    have heq : fn n =ᵐ[P] g := by
      filter_upwards [hdis] with ω hω
      by_cases hωA : ω ∈ An n
      · simp only [fn, g, Set.indicator_of_mem hωA]
        exact hω hωA
      · simp only [fn, g, Set.indicator_of_notMem hωA]
    exact hga.congr heq.symm
  have hfn_bound (n : ℕ) : ∀ᵐ ω ∂P, ‖fn n ω‖ ≤ 1 := by
    filter_upwards [hbdd] with ω hω
    by_cases hωA : ω ∈ An n
    · simp only [fn, Set.indicator_of_mem hωA]
      cases hσn : σ n ω with
      | top => exact absurd hσn (ne_of_lt hωA)
      | coe v =>
        simp only [stoppedValue]
        rw [hσn, WithTop.untopA_eq_untop (WithTop.coe_ne_top (a := v))]
        change ‖X v ω‖ ≤ 1
        simpa [Real.norm_eq_abs] using hω v
    · simp only [fn, Set.indicator_of_notMem hωA, norm_zero]
      norm_num
  have hf_bound : ∀ᵐ ω ∂P, ‖A.indicator (stoppedValue X ρ) ω‖ ≤ 1 := by
    filter_upwards [hbdd] with ω hω
    by_cases hωA : ω ∈ A
    · simp only [Set.indicator_of_mem hωA]
      cases hρtop : ρ ω with
      | top => exact absurd hρtop (ne_of_lt hωA)
      | coe r =>
        rw [stoppedValue_coe_eq X hρtop]
        simpa [Real.norm_eq_abs] using hω r
    · simp only [Set.indicator_of_notMem hωA, norm_zero]
      norm_num
  have hf_meas : AEStronglyMeasurable (A.indicator (stoppedValue X ρ)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hfn_meas hlim_ae
  have hIntInt : Tendsto (fun n ↦ ∫ ω, fn n ω ∂P) atTop
      (𝓝 (∫ ω, A.indicator (stoppedValue X ρ) ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hfn_meas
      (integrable_const (μ := P) (1 : ℝ)) hfn_bound hlim_ae
  have hIntTend : Tendsto (fun n ↦ P.real (En n)) atTop
      (𝓝 (∫ ω in A, stoppedValue X ρ ω ∂P)) := by
    have h := hIntInt
    rw [integral_indicator hAm] at h
    exact Tendsto.congr' (Eventually.of_forall fun n ↦ hInt_n n) h
  have hmeasure_tend : Tendsto (fun n ↦ P.real (En n)) atTop (𝓝 (P.real E)) := by
    have hind : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ En n ↔ ω ∈ E := by
      refine Eventually.of_forall fun ω ↦ ?_
      by_cases htop : ρ ω = ⊤
      · have hall : ∀ n, σ n ω = ⊤ := fun n ↦ by
          have h := hge ω n
          rw [htop] at h
          exact top_le_iff.1 h
        filter_upwards with n
        have h1 : ω ∉ An n := by simp [An, hall n]
        have h2 : ω ∉ A := by simp [A, htop]
        simp [En, E, h1, h2]
      · have hρfin : ρ ω < ⊤ := lt_top_iff_ne_top.mpr htop
        have hfin_ev : ∀ᶠ n in atTop, σ n ω < ⊤ := by
          cases hρr : ρ ω with
          | top => exact absurd hρr htop
          | coe r =>
            have hmem : Set.Iio ((r + 1 : ℝ≥0) : WithTop ℝ≥0) ∈ 𝓝 (ρ ω) := by
              rw [hρr]
              exact Iio_mem_nhds (WithTop.coe_lt_coe.2 (lt_add_one r))
            filter_upwards [(hσprop ω).2.eventually hmem] with n hn
            exact lt_of_lt_of_le hn le_top
        by_cases hωE : ω ∈ E
        · have hτle : τ' ω ≤ ρ ω := hωE.1
          filter_upwards [hfin_ev] with n hn
          have hτle' : τ' ω ≤ σ n ω := hτle.trans (hge ω n)
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, En, An, E, A]
          exact Iff.intro (fun _ ↦ ⟨hτle, hρfin⟩) (fun _ ↦ ⟨hτle', hn⟩)
        · have hτgt : ¬ τ' ω ≤ ρ ω := by
            intro hle
            exact hωE ⟨hle, hρfin⟩
          have hgt_ev : ∀ᶠ n in atTop, ¬ τ' ω ≤ σ n ω := by
            cases hτ'top : τ' ω with
            | top =>
              filter_upwards [hfin_ev] with n hn hle
              exact (not_le_of_gt hn) hle
            | coe a =>
              have hρlt : ρ ω < (a : WithTop ℝ≥0) := by
                by_contra hle
                exact hτgt (by simpa [hτ'top] using le_of_not_gt hle)
              have hmem : Set.Iio (a : WithTop ℝ≥0) ∈ 𝓝 (ρ ω) :=
                IsOpen.mem_nhds isOpen_Iio hρlt
              filter_upwards [(hσprop ω).2.eventually hmem] with n hn hle
              exact (not_le_of_gt hn) hle
          filter_upwards [hgt_ev] with n hn
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, En, An, E, A]
          exact iff_of_false (fun h ↦ hn h.1) (fun h ↦ hτgt h.1)
    have hmeas := MeasureTheory.tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
      (μ := P) (L := atTop) (A := E) (As := En) hEm hEnm hind
    exact (ENNReal.continuousAt_toReal (measure_ne_top P E)).tendsto.comp hmeas
  exact tendsto_nhds_unique hIntTend hmeasure_tend

/-- Setwise version of the optional-sampling identity: the stopped value integrates to the
probability of `{τ' ≤ ρ < ∞}` on every event of the σ-field at `ρ`. -/
private lemma setIntegral_indicator_stoppedValue_eq_measure_real [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] {τ' : Ω → WithTop ℝ≥0} (hτ'm : Measurable τ')
    {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ t : ℝ≥0, X t =ᵐ[P] P[{ω | τ' ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t])
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    (hbdd : ∀ᵐ ω ∂P, ∀ t, |X t ω| ≤ 1)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    ∀ s, MeasurableSet[hρ.ambientSpace] s →
      ∫ ω in s, {ω' | ρ ω' < ⊤}.indicator (stoppedValue X ρ) ω ∂P =
        P.real (s ∩ {ω' | τ' ω' ≤ ρ ω' ∧ ρ ω' < ⊤}) := by
  classical
  obtain ⟨σ, hσopt, hσcnt, hσprop⟩ :=
    exists_isStoppingTime_antitone (isWeaklyOptional_of_isStoppingTime' hρ)
  let An : ℕ → Set Ω := fun n ↦ {ω | σ n ω < ⊤}
  let En : ℕ → Set Ω := fun n ↦ {ω | τ' ω ≤ σ n ω} ∩ An n
  let A : Set Ω := {ω | ρ ω < ⊤}
  let E : Set Ω := {ω | τ' ω ≤ ρ ω} ∩ A
  have hAnm (n : ℕ) : MeasurableSet (An n) :=
    measurableSet_lt_top_of_isStoppingTime' (hσopt n)
  have hEm : MeasurableSet E :=
    (measurableSet_le hτ'm (measurable_ambientSpace hρ |>.mono (ambientSpace_le' hρ) le_rfl)).inter
      (measurableSet_lt_top_of_isStoppingTime' hρ)
  have hσnm (n : ℕ) : Measurable (σ n) :=
    (measurable_ambientSpace (hσopt n)).mono (ambientSpace_le' (hσopt n)) le_rfl
  have hEnm (n : ℕ) : MeasurableSet (En n) :=
    (measurableSet_le hτ'm (hσnm n)).inter (hAnm n)
  have hEnint (n : ℕ) : Integrable ((En n).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (μ := P) (1 : ℝ)).indicator (hEnm n)
  have hAnG (n : ℕ) : MeasurableSet[(hσopt n).ambientSpace] (An n) := by
    refine ⟨hAnm n, fun t ↦ ?_⟩
    have hset : An n ∩ {ω | σ n ω ≤ (t : WithTop ℝ≥0)} = {ω | σ n ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨lt_of_le_of_lt h (WithTop.coe_lt_top t), h⟩
    rw [hset]
    exact hσopt n t
  have hge : ∀ (ω : Ω) (n : ℕ), ρ ω ≤ σ n ω := by
    intro ω n
    exact le_of_tendsto (hσprop ω).2 (by
      filter_upwards [eventually_ge_atTop n] with m hm
      exact (hσprop ω).1 hm)
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (An n).indicator (stoppedValue X (σ n)) ω) atTop
      (𝓝 (A.indicator (stoppedValue X ρ) ω)) :=
    Eventually.of_forall fun ω ↦
      tendsto_indicator_stoppedValue_of_antitone_tendsto hrc (fun ω ↦ (hσprop ω).1)
        (fun ω ↦ (hσprop ω).2) ω
  have hfn_meas (n : ℕ) : AEStronglyMeasurable ((An n).indicator (stoppedValue X (σ n))) P := by
    let g : Ω → ℝ := (An n).indicator (P[(En n).indicator (fun _ ↦ (1 : ℝ)) |
      (hσopt n).ambientSpace])
    have hgm : Measurable (P[(En n).indicator (fun _ ↦ (1 : ℝ)) |
        (hσopt n).ambientSpace]) :=
      (stronglyMeasurable_condExp.mono (ambientSpace_le' (hσopt n))).measurable
    have hga : AEStronglyMeasurable g P := (hgm.indicator (hAnm n)).aestronglyMeasurable
    have hdis := stoppedValue_ae_eq_condExp_of_countable_range' hτ'm hX (hσopt n) (hσcnt n)
    have heq : (An n).indicator (stoppedValue X (σ n)) =ᵐ[P] g := by
      filter_upwards [hdis] with ω hω
      by_cases hωA : ω ∈ An n
      · simp only [g, Set.indicator_of_mem hωA]
        exact hω hωA
      · simp only [g, Set.indicator_of_notMem hωA]
    exact hga.congr heq.symm
  have hfn_bound (n : ℕ) : ∀ᵐ ω ∂P, ‖(An n).indicator (stoppedValue X (σ n)) ω‖ ≤ 1 := by
    filter_upwards [hbdd] with ω hω
    by_cases hωA : ω ∈ An n
    · simp only [Set.indicator_of_mem hωA]
      cases hσn : σ n ω with
      | top => exact absurd hσn (ne_of_lt hωA)
      | coe v =>
        simp only [stoppedValue]
        rw [hσn, WithTop.untopA_eq_untop (WithTop.coe_ne_top (a := v))]
        change ‖X v ω‖ ≤ 1
        simpa [Real.norm_eq_abs] using hω v
    · simp only [Set.indicator_of_notMem hωA, norm_zero]
      norm_num
  intro s hs
  have hs_am : MeasurableSet s := (ambientSpace_le' hρ) _ hs
  have hInt_s (n : ℕ) : ∫ ω in s, (An n).indicator (stoppedValue X (σ n)) ω ∂P =
      P.real (s ∩ En n) := by
    have hdis := stoppedValue_ae_eq_condExp_of_countable_range' hτ'm hX (hσopt n) (hσcnt n)
    have hsGn : MeasurableSet[(hσopt n).ambientSpace] s :=
      ambientSpace_mono' hρ (hσopt n) (fun ω ↦ hge ω n) s hs
    have h1 : ∫ ω in s, (An n).indicator (stoppedValue X (σ n)) ω ∂P =
        ∫ ω in s ∩ An n, stoppedValue X (σ n) ω ∂P :=
      setIntegral_indicator (f := stoppedValue X (σ n)) (s := s) (t := An n) (hAnm n)
    have h2 : ∫ ω in s ∩ An n, stoppedValue X (σ n) ω ∂P =
        ∫ ω in s ∩ An n, (P[(En n).indicator (fun _ ↦ (1 : ℝ)) |
          (hσopt n).ambientSpace]) ω ∂P := by
      refine setIntegral_congr_ae (hs_am.inter (hAnm n)) ?_
      filter_upwards [hdis] with x hx hxmem
      exact hx hxmem.2
    have h3 : ∫ ω in s ∩ An n, (P[(En n).indicator (fun _ ↦ (1 : ℝ)) |
          (hσopt n).ambientSpace]) ω ∂P =
        ∫ ω in s ∩ An n, (En n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
      setIntegral_condExp (ambientSpace_le' (hσopt n)) (hEnint n)
        (hsGn.inter (hAnG n))
    have h4 : ∫ ω in s ∩ An n, (En n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        P.real (s ∩ En n) := by
      rw [setIntegral_indicator (f := fun _ ↦ (1 : ℝ)) (s := s ∩ An n) (t := En n) (hEnm n)]
      have hset : (s ∩ An n) ∩ En n = s ∩ En n := by
        ext ω
        constructor
        · rintro ⟨⟨hsω, _⟩, hEω⟩
          exact ⟨hsω, hEω⟩
        · rintro ⟨hsω, hEω⟩
          exact ⟨⟨hsω, hEω.2⟩, hEω⟩
      rw [hset]
      change ∫ x in s ∩ En n, (1 : Ω → ℝ) x ∂P = P.real (s ∩ En n)
      rw [← integral_indicator (hs_am.inter (hEnm n))]
      exact integral_indicator_one (hs_am.inter (hEnm n))
    exact h1.trans (h2.trans (h3.trans h4))
  have hIntTend : Tendsto (fun n ↦ P.real (s ∩ En n)) atTop
      (𝓝 (∫ ω in s, A.indicator (stoppedValue X ρ) ω ∂P)) := by
    let Fn : ℕ → Ω → ℝ := fun n ↦ s.indicator ((An n).indicator (stoppedValue X (σ n)))
    let F : Ω → ℝ := s.indicator (A.indicator (stoppedValue X ρ))
    have hFn_meas (n : ℕ) : AEStronglyMeasurable (Fn n) P :=
      (hfn_meas n).indicator hs_am
    have hFn_bound (n : ℕ) : ∀ᵐ ω ∂P, ‖Fn n ω‖ ≤ 1 := by
      filter_upwards [hfn_bound n] with ω hω
      by_cases hωs : ω ∈ s
      · simp only [Fn, Set.indicator_of_mem hωs]
        simpa [Real.norm_eq_abs] using hω
      · simp [Fn, Set.indicator_of_notMem hωs]
    have hlimF : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Fn n ω) atTop (𝓝 (F ω)) := by
      filter_upwards [hlim_ae] with ω hω
      by_cases hωs : ω ∈ s
      · simpa [Fn, F, Set.indicator_of_mem hωs] using hω
      · simp [Fn, F, Set.indicator_of_notMem hωs]
    have hF_meas : AEStronglyMeasurable F P :=
      aestronglyMeasurable_of_tendsto_ae atTop hFn_meas hlimF
    have hlimInt := tendsto_integral_of_dominated_convergence
      (fun _ ↦ (1 : ℝ)) hFn_meas (integrable_const (μ := P) (1 : ℝ)) hFn_bound hlimF
    rw [integral_indicator hs_am] at hlimInt
    exact Tendsto.congr' (Eventually.of_forall fun n ↦ by
      simp only [Fn, integral_indicator hs_am]; exact hInt_s n) hlimInt
  have hmeasure_tend : Tendsto (fun n ↦ P.real (s ∩ En n)) atTop
      (𝓝 (P.real (s ∩ E))) := by
    have hind_all : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ En n ↔ ω ∈ E := by
      refine Eventually.of_forall fun ω ↦ ?_
      by_cases htop : ρ ω = ⊤
      · have hall : ∀ n, σ n ω = ⊤ := fun n ↦ by
          have h := hge ω n
          rw [htop] at h
          exact top_le_iff.1 h
        filter_upwards with n
        have h1 : ω ∉ An n := by simp [An, hall n]
        have h2 : ω ∉ A := by simp [A, htop]
        simp [En, E, h1, h2]
      · have hρfin : ρ ω < ⊤ := lt_top_iff_ne_top.mpr htop
        have hfin_ev : ∀ᶠ n in atTop, σ n ω < ⊤ := by
          cases hρr : ρ ω with
          | top => exact absurd hρr htop
          | coe r =>
            have hmem : Set.Iio ((r + 1 : ℝ≥0) : WithTop ℝ≥0) ∈ 𝓝 (ρ ω) := by
              rw [hρr]
              exact Iio_mem_nhds (WithTop.coe_lt_coe.2 (lt_add_one r))
            filter_upwards [(hσprop ω).2.eventually hmem] with n hn
            exact lt_of_lt_of_le hn le_top
        by_cases hωE : ω ∈ E
        · have hτle : τ' ω ≤ ρ ω := hωE.1
          filter_upwards [hfin_ev] with n hn
          have hτle' : τ' ω ≤ σ n ω := hτle.trans (hge ω n)
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, En, An, E, A]
          exact Iff.intro (fun _ ↦ ⟨hτle, hρfin⟩) (fun _ ↦ ⟨hτle', hn⟩)
        · have hτgt : ¬ τ' ω ≤ ρ ω := by
            intro hle
            exact hωE ⟨hle, hρfin⟩
          have hgt_ev : ∀ᶠ n in atTop, ¬ τ' ω ≤ σ n ω := by
            cases hτ'top : τ' ω with
            | top =>
              filter_upwards [hfin_ev] with n hn hle
              exact (not_le_of_gt hn) hle
            | coe a =>
              have hρlt : ρ ω < (a : WithTop ℝ≥0) := by
                by_contra hle
                exact hτgt (by simpa [hτ'top] using le_of_not_gt hle)
              have hmem : Set.Iio (a : WithTop ℝ≥0) ∈ 𝓝 (ρ ω) :=
                IsOpen.mem_nhds isOpen_Iio hρlt
              filter_upwards [(hσprop ω).2.eventually hmem] with n hn hle
              exact (not_le_of_gt hn) hle
          filter_upwards [hgt_ev] with n hn
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, En, An, E, A]
          exact iff_of_false (fun h ↦ hn h.1) (fun h ↦ hτgt h.1)
    have hmeas := MeasureTheory.tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
      (μ := P) (L := atTop) (A := s ∩ E) (As := fun n ↦ s ∩ En n)
      (hs_am.inter hEm) (fun n ↦ hs_am.inter (hEnm n))
      (by
        filter_upwards [hind_all] with ω hω
        filter_upwards [hω] with n hn
        simp only [Set.mem_inter_iff]
        exact and_congr_right (fun _ ↦ hn))
    exact (ENNReal.continuousAt_toReal (measure_ne_top P (s ∩ E))).tendsto.comp hmeas
  exact tendsto_nhds_unique hIntTend hmeasure_tend

/-- Optional sampling for a bounded right-continuous process equal to `P(τ' ≤ t | 𝓕 t)` at
deterministic times: almost surely, its value at an optional time `ρ` is the conditional
expectation of `1 {τ' ≤ ρ < ∞}` given the σ-field at `ρ`. -/
private lemma stoppedValue_ae_eq_condExp_ambientSpace [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] {τ' : Ω → WithTop ℝ≥0} (hτ'm : Measurable τ')
    {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ t : ℝ≥0, X t =ᵐ[P] P[{ω | τ' ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t])
    (hXad : Adapted 𝓕 X) (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    (hbdd : ∀ᵐ ω ∂P, ∀ t, |X t ω| ≤ 1)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    ∀ᵐ ω ∂P, ρ ω < ⊤ → stoppedValue X ρ ω =
      (P[({ω | τ' ω ≤ ρ ω} ∩ {ω | ρ ω < ⊤}).indicator (fun _ ↦ (1 : ℝ)) |
        hρ.ambientSpace]) ω := by
  classical
  let A : Set Ω := {ω | ρ ω < ⊤}
  let E : Set Ω := {ω | τ' ω ≤ ρ ω} ∩ A
  let g : Ω → ℝ := A.indicator (stoppedValue X ρ)
  have hAm : MeasurableSet A := measurableSet_lt_top_of_isStoppingTime' hρ
  have hAamb : MeasurableSet[hρ.ambientSpace] A := measurableSet_lt_top_ambientSpace hρ
  have hρm : Measurable ρ :=
    (measurable_ambientSpace hρ).mono (ambientSpace_le' hρ) le_rfl
  have hEm : MeasurableSet E := (measurableSet_le hτ'm hρm).inter hAm
  have hEint : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (μ := P) (1 : ℝ)).indicator hEm
  have hg_measG : Measurable[hρ.ambientSpace] g :=
    (measurable_stoppedValue_ambientSpace hXad hrc hρ).indicator hAamb
  have hg_meas : Measurable g := hg_measG.mono (ambientSpace_le' hρ) le_rfl
  have hg_bound : ∀ᵐ ω ∂P, ‖g ω‖ ≤ 1 := by
    filter_upwards [hbdd] with ω hω
    by_cases hωA : ω ∈ A
    · simp only [g, Set.indicator_of_mem hωA]
      cases hρtop : ρ ω with
      | top => exact absurd hρtop (ne_of_lt hωA)
      | coe r =>
        rw [stoppedValue_coe_eq X hρtop]
        simpa [Real.norm_eq_abs] using hω r
    · simp [g, Set.indicator_of_notMem hωA]
  have hg_int : Integrable g P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 hg_bound
  have hset (s : Set Ω) (hs : MeasurableSet[hρ.ambientSpace] s) :
      ∫ ω in s, g ω ∂P = ∫ ω in s, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    have hs_am : MeasurableSet s := (ambientSpace_le' hρ) _ hs
    have hleft := setIntegral_indicator_stoppedValue_eq_measure_real hτ'm hX hrc hbdd hρ s hs
    have h1 : ∫ ω in s, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in s ∩ E, (1 : ℝ) ∂P :=
      setIntegral_indicator (f := fun _ ↦ (1 : ℝ)) (s := s) (t := E) hEm
    have h2 : ∫ ω in s ∩ E, (1 : ℝ) ∂P = P.real (s ∩ E) := by
      change ∫ ω in s ∩ E, (1 : Ω → ℝ) ω ∂P = P.real (s ∩ E)
      rw [← integral_indicator (hs_am.inter hEm)]
      exact integral_indicator_one (hs_am.inter hEm)
    rw [hleft, h1, h2]
    congr 1
  have hcond := ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (m := hρ.ambientSpace)
    (m₀ := m) (ambientSpace_le' hρ) (f := E.indicator (fun _ ↦ (1 : ℝ))) (g := g) hEint
    (fun s _ _ ↦ hg_int.integrableOn)
    (fun s hs _ ↦ hset s hs)
    hg_measG.aestronglyMeasurable
  filter_upwards [hcond] with ω hω hfin
  have hmem : ω ∈ A := hfin
  simpa [g, Set.indicator_of_mem hmem, E, A] using hω

/-- A weakly optional time is optional when the filtration is right-continuous. -/
private lemma isStoppingTime_of_isWeaklyOptional' [𝓕.IsRightContinuous]
    {ρ : Ω -> WithTop ℝ≥0} (hρ : IsWeaklyOptional 𝓕 ρ) : IsStoppingTime 𝓕 ρ := by
  have h := (isWeaklyOptional_iff (𝓕 := 𝓕) (τ := ρ)).1 hρ
  rwa [Filtration.IsRightContinuous.eq] at h

/-- If the hitting time of an open upper ray is infinite, then the acting point is not below the
threshold. -/
private lemma hittingPos_top_le_zero {f : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hf : IsRightContinuous fun t ↦ f t ω) {ε : ℝ}
    (htop : hittingPos f (Set.Ioi ε) ω = ⊤) :
    f 0 ω ≤ ε := by
  by_contra hnot
  have hεf : ε < f 0 ω := lt_of_not_ge hnot
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ε < f s ω :=
    (show Tendsto (fun t : ℝ≥0 ↦ f t ω) (𝓝[>] (0 : ℝ≥0)) (𝓝 (f 0 ω)) from hf 0).eventually
      (Ioi_mem_nhds hεf)
  obtain ⟨u, h0u, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ≥0))).1 hev
  have h0u' : (0 : ℝ≥0) < u := h0u
  let r : ℝ≥0 := u / 2
  have hr0 : 0 < r := by
    dsimp [r]
    exact div_pos h0u' (by norm_num)
  have hru : r < u := by
    dsimp [r]
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
    calc u = u * 1 := (mul_one u).symm
      _ < u * 2 := mul_lt_mul_of_pos_left (by norm_num) h0u' 
  have hrI : ε < f r ω := hsub ⟨hr0, hru⟩
  have hlt : hittingPos f (Set.Ioi ε) ω < ⊤ :=
    Kallenberg.Internal.Martingale.hittingPos_lt_iff.2 ⟨r, hr0, hrI, WithTop.coe_lt_top r⟩
  rw [htop] at hlt
  exact not_top_lt hlt

/-- If the hitting time of an open upper ray is infinite, then the process stays below the
threshold at all positive times. -/
private lemma le_of_hittingPos_eq_top {f : ℝ≥0 → Ω → ℝ} {ω : Ω} {ε : ℝ}
    (htop : hittingPos f (Set.Ioi ε) ω = ⊤) {t : ℝ≥0} (ht : 0 < t) :
    f t ω ≤ ε := by
  by_contra hnot
  have htI : ε < f t ω := lt_of_not_ge hnot
  have hlt : hittingPos f (Set.Ioi ε) ω < ⊤ :=
    Kallenberg.Internal.Martingale.hittingPos_lt_iff.2 ⟨t, ht, htI, WithTop.coe_lt_top t⟩
  rw [htop] at hlt
  exact not_top_lt hlt

/-- If the processes decrease with the index, their hitting times of an open upper ray increase. -/
private lemma hittingPos_mono_of_antitone {f : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω} {ε : ℝ}
    (hanti : ∀ n t, f (n + 1) t ω ≤ f n t ω) :
    Monotone fun n ↦ hittingPos (f n) (Set.Ioi ε) ω := by
  apply monotone_nat_of_le_succ
  intro n
  refine le_sInf ?_
  rintro y ⟨t, ⟨ht0, htB⟩, rfl⟩
  have hBm : ε < f n t ω := lt_of_lt_of_le (show ε < f (n + 1) t ω from htB) (hanti n t)
  exact sInf_le ⟨t, ⟨ht0, hBm⟩, rfl⟩

/-- For a monotone sequence of random times, the minimum with `n` still tends to the supremum. -/
private lemma tendsto_min_nat_of_monotone_iSup {a : ℕ → WithTop ℝ≥0}
    (hmono : Monotone a) :
    Tendsto (fun n : ℕ ↦ min (a n) (n : WithTop ℝ≥0)) atTop (𝓝 (⨆ n, a n)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have hex : ∃ n0, b < a n0 := by
      by_contra h
      push Not at h
      exact not_lt_of_ge (iSup_le h) hb
    obtain ⟨n0, hn0⟩ := hex
    have hb_top : b < ⊤ := lt_of_lt_of_le hn0 le_top
    obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hb_top)
    obtain ⟨n1, hn1⟩ := exists_nat_gt r
    refine (eventually_ge_atTop (max n0 n1)).mono fun n hn ↦ ?_
    have hn0' : n0 ≤ n := le_trans (le_max_left _ _) hn
    have hn1' : n1 ≤ n := le_trans (le_max_right _ _) hn
    have ha : (r : WithTop ℝ≥0) < a n := lt_of_lt_of_le hn0 (hmono hn0')
    have hrn : r < (n : ℝ≥0) := lt_of_lt_of_le hn1 (by exact_mod_cast hn1')
    have hnb : (r : WithTop ℝ≥0) < (n : WithTop ℝ≥0) := by exact_mod_cast hrn
    exact lt_min ha hnb
  · intro b hb
    by_cases htop : b = ⊤
    · subst htop
      refine Eventually.of_forall fun n ↦ ?_
      exact lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top (n : ℝ≥0))
    · refine Eventually.of_forall fun n ↦ ?_
      have han : a n ≤ ⨆ n, a n := le_iSup a n
      exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt han hb)

/-- At an optional time `ρ`, the decreasing process `Y^n - 1 {τ ≤ ·}` tends almost surely to zero
on `{ρ < ∞}`, for versions `Y^n` of `P(dyadicFloor n τ ≤ · | 𝓕 ·)`. -/
private lemma tendsto_D_at_stoppingTime [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsTotallyInaccessibleTime 𝓕 P τ)
    {Y : ℕ → ℝ≥0 → Ω → ℝ}
    (hYad : ∀ n, Adapted 𝓕 (Y n))
    (hYrc : ∀ n ω, IsRightContinuous fun t ↦ Y n t ω)
    (hYver : ∀ n (t : ℝ≥0),
      Y n t =ᵐ[P] P[{ω | dyadicFloor n τ ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t])
    (hgood : ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0), 0 ≤ Y n t ω ∧ Y n t ω ≤ 1 ∧
      {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω ≤ Y n t ω ∧
      Y (n + 1) t ω ≤ Y n t ω)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    ∀ᵐ ω ∂P, ρ ω < ⊤ → Tendsto
      (fun n ↦ Y n (ρ ω).untopA ω - {ω' | τ ω' ≤ ρ ω}.indicator (fun _ ↦ (1 : ℝ)) ω)
      atTop (𝓝 0) := by
  classical
  have hτm : Measurable τ :=
    (measurable_ambientSpace hτ.isStoppingTime).mono (ambientSpace_le' hτ.isStoppingTime) le_rfl
  have hρm : Measurable ρ :=
    (measurable_ambientSpace hρ).mono (ambientSpace_le' hρ) le_rfl
  let A : Set Ω := {ω | ρ ω < ⊤}
  let E : Set Ω := {ω | τ ω ≤ ρ ω} ∩ A
  let En : ℕ → Set Ω := fun n ↦ {ω | dyadicFloor n τ ω ≤ ρ ω} ∩ A
  have hAm : MeasurableSet A := measurableSet_lt_top_of_isStoppingTime' hρ
  have hEm : MeasurableSet E := (measurableSet_le hτm hρm).inter hAm
  have hEnm (n : ℕ) : MeasurableSet (En n) :=
    (measurableSet_le (measurable_dyadicFloor hτm n) hρm).inter hAm
  let ζ : ℕ → Ω → ℝ := fun n ↦ A.indicator (stoppedValue (Y n) ρ)
  let F : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hζ_meas (n : ℕ) : AEStronglyMeasurable (ζ n) P := by
    have h1 : Measurable (stoppedValue (Y n) ρ) :=
      (measurable_stoppedValue_ambientSpace (hYad n) (hYrc n) hρ).mono
        (ambientSpace_le' hρ) le_rfl
    exact (h1.indicator hAm).aestronglyMeasurable
  have hζ_bound (n : ℕ) : ∀ᵐ ω ∂P, ‖ζ n ω‖ ≤ 1 := by
    filter_upwards [hgood] with ω hω
    by_cases hA : ω ∈ A
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (show ρ ω < ⊤ from hA))
      have hζeq : ζ n ω = Y n r ω := by
        simp only [ζ, Set.indicator_of_mem hA]
        exact stoppedValue_coe_eq (Y n) hr.symm
      rw [hζeq, Real.norm_eq_abs]
      have h1 := hω n r
      exact abs_le.mpr ⟨by linarith [h1.1], h1.2.1⟩
    · have hζ0 : ζ n ω = 0 := by simp [ζ, Set.indicator_of_notMem hA]
      rw [hζ0, norm_zero]
      norm_num
  have hζ_int (n : ℕ) : Integrable (ζ n) P :=
    Integrable.of_bound (hζ_meas n) 1 (hζ_bound n)
  have hF_int : Integrable F P :=
    (integrable_const (μ := P) (1 : ℝ)).indicator hEm
  have hζ_eq (n : ℕ) : ∫ ω, ζ n ω ∂P = P.real (En n) := by
    have hbdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |Y n t ω| ≤ 1 := by
      filter_upwards [hgood] with ω hω t
      have h1 := hω n t
      exact abs_le.mpr ⟨by linarith [h1.1], h1.2.1⟩
    have h := integral_stoppedValue_eq_measure_real (P := P) (𝓕 := 𝓕)
      (τ' := fun ω => dyadicFloor n τ ω) (X := Y n) (ρ := ρ)
      (measurable_dyadicFloor hτm n) (hYver n) (hYrc n) hbdd hρ
    have hleft : ∫ ω, ζ n ω ∂P = ∫ ω in A, stoppedValue (Y n) ρ ω ∂P := by
      simp only [ζ]
      exact integral_indicator hAm
    have hset : {ω | dyadicFloor n τ ω ≤ ρ ω ∧ ρ ω < ⊤} = En n := by
      ext ω
      simp [En, A, Set.inter_def]
    rw [hleft, h, hset]
  have hF_eq : ∫ ω, F ω ∂P = P.real E := by
    exact integral_indicator_one hEm
  have hτmono : ∀ ω, Monotone fun n ↦ dyadicFloor n τ ω := fun ω ↦
    monotone_nat_of_le_succ fun n ↦ dyadicFloor_mono n τ ω
  have hAntiEn : Antitone En := by
    intro m n hmn ω hω
    exact ⟨((hτmono ω) hmn).trans hω.1, hω.2⟩
  have hInterEn : ⋂ n, En n = E := by
    ext ω
    constructor
    · intro hω
      have hmem : ∀ n, dyadicFloor n τ ω ≤ ρ ω := fun n ↦ (Set.mem_iInter.1 hω n).1
      have hτle : τ ω ≤ ρ ω := le_of_tendsto' (tendsto_dyadicFloor τ ω) hmem
      have hfin : ρ ω < ⊤ := (Set.mem_iInter.1 hω 0).2
      exact ⟨hτle, hfin⟩
    · rintro ⟨hτle, hfin⟩
      rw [Set.mem_iInter]
      intro n
      exact ⟨(dyadicFloor_le n τ ω).trans hτle, hfin⟩
  have hreal_tend : Tendsto (fun n ↦ P.real (En n)) atTop (𝓝 (P.real E)) := by
    have hmeas_tend : Tendsto (fun n ↦ P (En n)) atTop (𝓝 (P E)) := by
      have h := tendsto_measure_iInter_atTop (μ := P) (s := En)
        (fun n ↦ (hEnm n).nullMeasurableSet) hAntiEn ⟨0, measure_ne_top P (En 0)⟩
      rwa [hInterEn] at h
    exact (ENNReal.continuousAt_toReal (measure_ne_top P E)).tendsto.comp hmeas_tend
  have hint : Tendsto (fun n ↦ ∫ ω, ζ n ω ∂P) atTop (𝓝 (∫ ω, F ω ∂P)) := by
    simp_rw [hζ_eq]
    rw [hF_eq]
    exact hreal_tend
  have hζ_anti : ∀ᵐ ω ∂P, Antitone fun n ↦ ζ n ω := by
    filter_upwards [hgood] with ω hω
    apply antitone_nat_of_succ_le
    intro n
    by_cases hA : ω ∈ A
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (show ρ ω < ⊤ from hA))
      have hζn : ζ n ω = Y n r ω := by
        simp only [ζ, Set.indicator_of_mem hA]
        exact stoppedValue_coe_eq (Y n) hr.symm
      have hζs : ζ (n + 1) ω = Y (n + 1) r ω := by
        simp only [ζ, Set.indicator_of_mem hA]
        exact stoppedValue_coe_eq (Y (n + 1)) hr.symm
      rw [hζn, hζs]
      exact (hω n r).2.2.2
    · simp [ζ, Set.indicator_of_notMem hA]
  have hF_le : ∀ᵐ ω ∂P, ∀ n, F ω ≤ ζ n ω := by
    filter_upwards [hgood] with ω hω n
    by_cases hA : ω ∈ A
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (show ρ ω < ⊤ from hA))
      have hζn : ζ n ω = Y n r ω := by
        simp only [ζ, Set.indicator_of_mem hA]
        exact stoppedValue_coe_eq (Y n) hr.symm
      rw [hζn]
      by_cases hEω : ω ∈ E
      · have hF1 : F ω = 1 := by simp [F, Set.indicator_of_mem hEω]
        rw [hF1]
        have hτr : τ ω ≤ (r : WithTop ℝ≥0) := by
          have hle : τ ω ≤ ρ ω := hEω.1
          rwa [← hr] at hle
        have hmemr : ω ∈ {ω' : Ω | τ ω' ≤ r} := hτr
        have hind : {ω' : Ω | τ ω' ≤ r}.indicator (fun _ ↦ (1 : ℝ)) ω = 1 :=
          Set.indicator_of_mem hmemr _
        rw [← hind]
        exact (hω n r).2.2.1
      · have hF0 : F ω = 0 := by simp [F, Set.indicator_of_notMem hEω]
        rw [hF0]
        exact (hω n r).1
    · have hF0 : F ω = 0 := by
        have hnot : ω ∉ E := fun h ↦ hA h.2
        simp [F, Set.indicator_of_notMem hnot]
      rw [hF0]
      simp [ζ, Set.indicator_of_notMem hA]
  have hζ_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ζ n ω) atTop (𝓝 (F ω)) :=
    MeasureTheory.tendsto_of_integral_tendsto_of_antitone hζ_int hF_int hint hζ_anti hF_le
  filter_upwards [hζ_lim, hgood] with ω hlim hω hfin
  have hA : ω ∈ A := hfin
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
  have hρr : ρ ω = (r : WithTop ℝ≥0) := hr.symm
  have huntop : (ρ ω).untopA = r := by
    rw [hρr, WithTop.untopA_eq_untop (WithTop.coe_ne_top (a := r))]
    rfl
  have hζn : ∀ n, ζ n ω = Y n r ω := fun n ↦ by
    simp only [ζ, Set.indicator_of_mem hA]
    exact stoppedValue_coe_eq (Y n) hρr
  have hFω : F ω = {ω' | τ ω' ≤ ρ ω}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    by_cases hEω : ω ∈ E
    · have hmem : ω ∈ {ω' | τ ω' ≤ ρ ω} := hEω.1
      simp [F, Set.indicator_of_mem hEω, Set.indicator_of_mem hmem]
    · have hnot : ω ∉ {ω' | τ ω' ≤ ρ ω} := fun h ↦ hEω ⟨h, hA⟩
      simp [F, Set.indicator_of_notMem hEω, Set.indicator_of_notMem hnot]
  have hlim' : Tendsto (fun n ↦ Y n r ω) atTop
      (𝓝 ({ω' | τ ω' ≤ ρ ω}.indicator (fun _ ↦ (1 : ℝ)) ω)) := by
    rw [← hFω]
    simpa only [hζn] using hlim
  rw [huntop]
  have hsub := hlim'.sub (tendsto_const_nhds (x := {ω' | τ ω' ≤ ρ ω}.indicator (fun _ ↦ (1 : ℝ)) ω))
  simpa [sub_self] using hsub

/-- For a fixed threshold `ε > 0`, almost surely the process `Y^k` is within `ε` of the indicator
`1 {τ ≤ ·}` uniformly in time for all large `k`, when `τ` is totally inaccessible. -/
private lemma ae_exists_bound_of_totallyInaccessible [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsTotallyInaccessibleTime 𝓕 P τ)
    {Y : ℕ → ℝ≥0 → Ω → ℝ}
    (hYad : ∀ n, Adapted 𝓕 (Y n))
    (hYrc : ∀ n ω, IsRightContinuous fun t ↦ Y n t ω)
    (hYver : ∀ n (t : ℝ≥0),
      Y n t =ᵐ[P] P[{ω | dyadicFloor n τ ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t])
    (hgood : ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0), 0 ≤ Y n t ω ∧ Y n t ω ≤ 1 ∧
      {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω ≤ Y n t ω ∧
      Y (n + 1) t ω ≤ Y n t ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ m : ℕ, ∀ k ≥ m, ∀ t : ℝ≥0,
      |Y k t ω - {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ ε := by
  classical
  let D : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦
    Y n t ω - {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω
  let σn : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ hittingPos (D n) (Set.Ioi ε)
  let σ : Ω → WithTop ℝ≥0 := fun ω ↦ ⨆ n, σn n ω
  have hτm : Measurable τ :=
    (measurable_ambientSpace hτ.isStoppingTime).mono (ambientSpace_le' hτ.isStoppingTime) le_rfl
  have hIad : Adapted 𝓕 (fun t ω ↦ {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω) := fun t ↦ by
    have hconst : Measurable[𝓕 t] fun _ : Ω ↦ (1 : ℝ) := measurable_const
    exact hconst.indicator (hτ.isStoppingTime t)
  have hDad (n : ℕ) : Adapted 𝓕 (D n) := (hYad n).sub hIad
  have hDrc (n : ℕ) (ω : Ω) : IsRightContinuous fun t ↦ D n t ω :=
    (hYrc n ω).sub (isRightContinuous_indicator_le_time' τ ω)
  have hσnst (n : ℕ) : IsStoppingTime 𝓕 (σn n) := by
    apply isStoppingTime_of_isWeaklyOptional'
    exact isWeaklyOptional_hittingPos_of_isOpen (hDad n) (hDrc n) measurableSet_Ioi isOpen_Ioi
  have hσst : IsStoppingTime 𝓕 σ := Kallenberg.isStoppingTime_iSup hσnst
  have hσn_meas (n : ℕ) : Measurable (σn n) :=
    (measurable_ambientSpace (hσnst n)).mono (ambientSpace_le' (hσnst n)) le_rfl
  have hσn_mono : ∀ᵐ ω ∂P, Monotone fun n ↦ σn n ω := by
    filter_upwards [hgood] with ω hω
    exact hittingPos_mono_of_antitone (ε := ε) fun n t ↦ by
      dsimp [D]
      have h := (hω n t).2.2.2
      linarith
  have hD_lim := tendsto_D_at_stoppingTime hτ hYad hYrc hYver hgood hσst
  have hlt_sigma : ∀ᵐ ω ∂P, σ ω < ⊤ → ∀ n, σn n ω < σ ω := by
    filter_upwards [hgood, hσn_mono, hD_lim] with ω hω hmono hDlim hfin n
    by_contra hnot
    have hσn_le : σn n ω ≤ σ ω := le_iSup (fun k ↦ σn k ω) n
    have hσn_eq : σn n ω = σ ω := le_antisymm hσn_le (le_of_not_gt hnot)
    have hσm_eq : ∀ m, n ≤ m → σn m ω = σ ω := by
      intro m hnm
      refine le_antisymm (le_iSup (fun k ↦ σn k ω) m) ?_
      rw [← hσn_eq]
      exact hmono hnm
    have hDge : ∀ k, n ≤ k → ε ≤ D k (σ ω).untopA ω := by
      intro k hnk
      have hσk : σn k ω = σ ω := hσm_eq k hnk
      have hfin_k : σn k ω < ⊤ := by rwa [hσk]
      have hh : hittingPos (D k) (Set.Ioi ε) ω = (hittingPos (D k) (Set.Ioi ε) ω) := rfl
      have hle := le_at_hittingPos_of_isRightContinuous (f := D k) (ω := ω) (hDrc k ω)
        (ε := ε) (by simpa [σn] using hfin_k)
      have huntop : (hittingPos (D k) (Set.Ioi ε) ω).untopA = (σ ω).untopA := by
        have h1 : hittingPos (D k) (Set.Ioi ε) ω = σn k ω := rfl
        rw [h1, hσk]
      rw [huntop] at hle
      exact hle
    have hDlim' : Tendsto (fun k ↦ D k (σ ω).untopA ω) atTop (𝓝 0) := by
      have hfun : (fun k ↦ D k (σ ω).untopA ω) =
          fun k ↦ Y k (σ ω).untopA ω - {ω' | τ ω' ≤ σ ω}.indicator (fun _ ↦ (1 : ℝ)) ω := by
        funext k
        dsimp [D]
        congr 1
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
        have hσr : (σ ω).untopA = r := by
          rw [← hr, WithTop.untopA_eq_untop (WithTop.coe_ne_top (a := r))]
          rfl
        rw [hσr]
        have hset : {ω' : Ω | τ ω' ≤ (r : WithTop ℝ≥0)} = {ω' : Ω | τ ω' ≤ σ ω} := by
          ext ω'
          rw [hr]
        change {ω' : Ω | τ ω' ≤ (r : WithTop ℝ≥0)}.indicator (fun _ ↦ (1 : ℝ)) ω =
          {ω' : Ω | τ ω' ≤ σ ω}.indicator (fun _ ↦ (1 : ℝ)) ω
        rw [hset]
      rw [hfun]
      exact hDlim hfin
    have hle0 : ε ≤ (0 : ℝ) :=
      ge_of_tendsto hDlim' (eventually_atTop.2 ⟨n, hDge⟩)
    linarith
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (σn n ω) (n : WithTop ℝ≥0)
  have hρst (n : ℕ) : IsStoppingTime 𝓕 (ρ n) := by
    have h := (isStoppingTime_max_and_min (hσnst n)
      (isStoppingTime_const 𝓕 (n : ℝ≥0))).2
    simpa [ρ] using h
  have hρ_mono : ∀ᵐ ω ∂P, Monotone fun n ↦ ρ n ω := by
    filter_upwards [hσn_mono] with ω hmono m n hmn
    exact min_le_min (hmono hmn) (by exact_mod_cast hmn)
  have hρ_tend : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ρ n ω) atTop (𝓝 (σ ω)) := by
    filter_upwards [hσn_mono] with ω hmono
    exact tendsto_min_nat_of_monotone_iSup hmono
  have hρ_lt : ∀ᵐ ω ∂P, 0 < σ ω → ∀ n, ρ n ω < σ ω := by
    filter_upwards [hlt_sigma] with ω hlt hpos n
    by_cases hfin : σ ω < ⊤
    · exact lt_of_le_of_lt (min_le_left _ _) (hlt hfin n)
    · have htop : σ ω = ⊤ := by
        by_contra hne
        exact hfin (lt_top_iff_ne_top.2 hne)
      rw [htop]
      exact lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top (n : ℝ≥0))
  have hσpred : IsPredictableTime 𝓕 P σ :=
    ⟨ρ, ⟨hρst, hρ_mono, hρ_tend, hρ_lt⟩⟩
  have hN_zero : P {ω | σ ω = τ ω ∧ τ ω < ⊤} = 0 := hτ.measure_eq_zero σ hσpred
  let Gn : ℕ → Set Ω := fun n ↦ {ω | σn n ω < ⊤}
  let Fn : ℕ → Set Ω := fun n ↦
    {ω | dyadicFloor n τ ω ≤ σn n ω ∧ σn n ω < ⊤}
  have hGn_meas (n : ℕ) : MeasurableSet (Gn n) :=
    measurableSet_lt_top_of_isStoppingTime' (hσnst n)
  have hFn_meas (n : ℕ) : MeasurableSet (Fn n) :=
    (measurableSet_le (measurable_dyadicFloor hτm n) (hσn_meas n)).inter (hGn_meas n)
  have hineq (n : ℕ) : ε * P.real (Gn n) ≤ P.real (Fn n) := by
    have hval : ∀ᵐ ω ∂P, ω ∈ Gn n → ε ≤ stoppedValue (Y n) (σn n) ω := by
      filter_upwards [hgood] with ω hω hfin
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (show σn n ω < ⊤ from hfin))
      have hσnr : σn n ω = (r : WithTop ℝ≥0) := hr.symm
      have hstop : stoppedValue (Y n) (σn n) ω = Y n r ω :=
        stoppedValue_coe_eq (Y n) hσnr
      rw [hstop]
      have hh : hittingPos (D n) (Set.Ioi ε) ω = (r : WithTop ℝ≥0) := by
        simpa [σn] using hσnr
      have hle := le_at_hittingPos_of_isRightContinuous (f := D n) (ω := ω) (hDrc n ω)
        (ε := ε) (by rw [hh]; exact WithTop.coe_lt_top r)
      have huntop : ((r : WithTop ℝ≥0)).untopA = r := by
        rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top (a := r))]
        rfl
      rw [hh, huntop] at hle
      dsimp [D] at hle
      have ha_nonneg : 0 ≤ {ω' : Ω | τ ω' ≤ (r : WithTop ℝ≥0)}.indicator (fun _ ↦ (1 : ℝ)) ω :=
        zero_le_indicator_one (A := {ω' : Ω | τ ω' ≤ (r : WithTop ℝ≥0)}) ω
      exact hle.trans (sub_le_self _ ha_nonneg)
    have hstop_meas : Measurable (stoppedValue (Y n) (σn n)) :=
      (measurable_stoppedValue_ambientSpace (hYad n) (hYrc n) (hσnst n)).mono
        (ambientSpace_le' (hσnst n)) le_rfl
    have hstop_bound : ∀ᵐ ω ∂P, ‖stoppedValue (Y n) (σn n) ω‖ ≤ 1 := by
      filter_upwards [hgood] with ω hω
      have h1 := hω n ((σn n ω).untopA)
      change |Y n (σn n ω).untopA ω| ≤ 1
      exact abs_le.mpr ⟨by linarith [h1.1], h1.2.1⟩
    have hstop_int : Integrable (stoppedValue (Y n) (σn n)) P :=
      Integrable.of_bound hstop_meas.aestronglyMeasurable 1 hstop_bound
    have hmono_int : ∫ ω in Gn n, (fun _ ↦ ε) ω ∂P ≤
        ∫ ω in Gn n, stoppedValue (Y n) (σn n) ω ∂P :=
      setIntegral_mono_on_ae (integrable_const (μ := P) ε).integrableOn hstop_int.integrableOn
        (hGn_meas n) hval
    have hconst : ∫ ω in Gn n, (fun _ ↦ ε) ω ∂P = ε * P.real (Gn n) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hbdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |Y n t ω| ≤ 1 := by
      filter_upwards [hgood] with ω hω t
      have h1 := hω n t
      exact abs_le.mpr ⟨by linarith [h1.1], h1.2.1⟩
    have hstop_eq : ∫ ω in Gn n, stoppedValue (Y n) (σn n) ω ∂P = P.real (Fn n) := by
      simpa [Gn, Fn] using integral_stoppedValue_eq_measure_real (P := P) (𝓕 := 𝓕)
        (τ' := fun ω ↦ dyadicFloor n τ ω) (X := Y n) (ρ := σn n)
        (measurable_dyadicFloor hτm n) (hYver n) (hYrc n) hbdd (hσnst n)
    rw [hconst] at hmono_int
    rw [hstop_eq] at hmono_int
    exact hmono_int
  have hτmono : ∀ ω, Monotone fun n ↦ dyadicFloor n τ ω := fun ω ↦
    monotone_nat_of_le_succ fun n ↦ dyadicFloor_mono n τ ω
  have hFn_lt_pt : ∀ ω, (∀ (n : ℕ) (t : ℝ≥0), 0 ≤ Y n t ω ∧ Y n t ω ≤ 1 ∧
      {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω ≤ Y n t ω ∧
      Y (n + 1) t ω ≤ Y n t ω) → ∀ n, ω ∈ Fn n → σn n ω < τ ω := by
    intro ω hω n hFn
    have hfin : σn n ω < ⊤ := hFn.2
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
    have hσnr : σn n ω = (r : WithTop ℝ≥0) := hr.symm
    have hh : hittingPos (D n) (Set.Ioi ε) ω = (r : WithTop ℝ≥0) := by
      simpa [σn] using hσnr
    have hle := le_at_hittingPos_of_isRightContinuous (f := D n) (ω := ω) (hDrc n ω)
      (ε := ε) (by rw [hh]; exact WithTop.coe_lt_top r)
    have huntop : ((r : WithTop ℝ≥0)).untopA = r := by
      rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top (a := r))]
      rfl
    rw [hh, huntop] at hle
    dsimp [D] at hle
    by_contra hnot
    have hτle : τ ω ≤ σn n ω := le_of_not_gt hnot
    have hτr : τ ω ≤ (r : WithTop ℝ≥0) := by
      rwa [hσnr] at hτle
    have ha1 : {ω' : Ω | τ ω' ≤ (r : WithTop ℝ≥0)}.indicator (fun _ ↦ (1 : ℝ)) ω = 1 := by
      have hmem : ω ∈ {ω' : Ω | τ ω' ≤ (r : WithTop ℝ≥0)} := hτr
      exact Set.indicator_of_mem hmem _
    change ε ≤ Y n r ω - {ω' : Ω | τ ω' ≤ (r : WithTop ℝ≥0)}.indicator (fun _ ↦ (1 : ℝ)) ω
      at hle
    rw [ha1] at hle
    have hY1 : Y n r ω ≤ 1 := (hω n r).2.1
    linarith
  have hFn_lt : ∀ n, ∀ᵐ ω ∂P, ω ∈ Fn n → σn n ω < τ ω := by
    intro n
    filter_upwards [hgood] with ω hω
    exact hFn_lt_pt ω hω n
  have hlimsup : ∀ᵐ ω ∂P, (∃ᶠ n in atTop, ω ∈ Fn n) → ω ∈ {ω | σ ω = τ ω ∧ τ ω < ⊤} := by
    filter_upwards [hgood, hσn_mono] with ω hω hmono hfreq
    have hFn_lt_pt' : ∀ n, ω ∈ Fn n → σn n ω < τ ω := fun n hn ↦ hFn_lt_pt ω hω n hn
    have hτle : τ ω ≤ σ ω := by
      refine le_of_tendsto' (tendsto_dyadicFloor τ ω) fun m ↦ ?_
      obtain ⟨n, hn, hmn⟩ := (hfreq.and_eventually (eventually_ge_atTop m)).exists
      have hdy : dyadicFloor m τ ω ≤ dyadicFloor n τ ω := (hτmono ω) hmn
      exact hdy.trans (hn.1.trans (le_iSup (fun k ↦ σn k ω) n))
    have hσle : σ ω ≤ τ ω := by
      refine iSup_le fun m ↦ ?_
      obtain ⟨n, hn, hmn⟩ := (hfreq.and_eventually (eventually_ge_atTop m)).exists
      exact le_of_lt (lt_of_le_of_lt (hmono hmn) (hFn_lt_pt' n hn))
    refine ⟨le_antisymm hσle hτle, ?_⟩
    obtain ⟨n, hn, -⟩ := (hfreq.and_eventually (eventually_ge_atTop 0)).exists
    by_contra hnotfin
    have htop : τ ω = ⊤ := by
      by_contra hne
      exact hnotfin (lt_top_iff_ne_top.2 hne)
    have hd : dyadicFloor n τ ω = ⊤ := dyadicFloor_top n τ htop
    have h1 : dyadicFloor n τ ω ≤ σn n ω := hn.1
    rw [hd] at h1
    exact (not_le_of_gt hn.2) h1
  have hnotlim : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ Fn n := by
    have hN_ae : ∀ᵐ ω ∂P, ω ∉ {ω | σ ω = τ ω ∧ τ ω < ⊤} := by
      rw [ae_iff]
      convert hN_zero using 2
      ext ω
      simp
    filter_upwards [hN_ae, hlimsup] with ω hnotN hlimN
    exact Filter.not_frequently.mp fun hfreq ↦ hnotN (hlimN hfreq)
  have hFtend_meas : Tendsto (fun n ↦ P (Fn n)) atTop (𝓝 0) := by
    have hevent : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ Fn n ↔ ω ∈ (∅ : Set Ω) := by
      filter_upwards [hnotlim] with ω hω
      exact hω.mono fun n hn ↦ by simp [hn]
    have h := MeasureTheory.tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
      (μ := P) Filter.atTop (A := (∅ : Set Ω)) (As := Fn)
      (MeasurableSet.empty : MeasurableSet (∅ : Set Ω)) hFn_meas hevent
    simpa using h
  have hFtend : Tendsto (fun n ↦ P.real (Fn n)) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal (by simp : (0 : ENNReal) ≠ ⊤)).tendsto.comp hFtend_meas
    simpa [Measure.real, Function.comp_def] using h
  have hGbound : ∀ n, P.real (Gn n) ≤ P.real (Fn n) / ε := by
    intro n
    rw [le_div_iff₀ hε]
    have h := hineq n
    rwa [mul_comm] at h
  have hGtend : Tendsto (fun n ↦ P.real (Gn n)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n ↦ P.real (Fn n) / ε) atTop (𝓝 0) := by
      simpa using hFtend.div_const ε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun n ↦ measureReal_nonneg) hGbound
  have hInterG_zero : P (⋂ n, Gn n) = 0 := by
    set m := P (⋂ n, Gn n)
    have hm_le : ∀ n, m ≤ P (Gn n) := fun n ↦ measure_mono (Set.iInter_subset _ n)
    have hm_le_seq : ∀ n, m ≤ ENNReal.ofReal (P.real (Gn n)) := by
      intro n
      calc m ≤ P (Gn n) := hm_le n
        _ = ENNReal.ofReal (P.real (Gn n)) :=
          (ENNReal.ofReal_toReal (measure_ne_top P (Gn n))).symm
    have hseq : Tendsto (fun n ↦ ENNReal.ofReal (P.real (Gn n))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal hGtend
      simpa using this
    have hm_le0 : m ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hseq (Eventually.of_forall hm_le_seq)
    exact le_antisymm hm_le0 bot_le
  have hEventuallyTop : ∀ᵐ ω ∂P, ∃ n, σn n ω = ⊤ := by
    have hae : ∀ᵐ ω ∂P, ω ∉ ⋂ n, Gn n := by
      rw [ae_iff]
      have hset : {ω : Ω | ¬ ω ∉ ⋂ n, Gn n} = ⋂ n, Gn n := by
        ext ω
        simp
      rw [hset]
      exact hInterG_zero
    filter_upwards [hae] with ω hω
    have hnotall : ¬ ∀ n, ω ∈ Gn n := by simpa [Set.mem_iInter] using hω
    push Not at hnotall
    obtain ⟨n, hn⟩ := hnotall
    have hn' : ¬ σn n ω < ⊤ := hn
    have htop : σn n ω = ⊤ := by
      by_contra hne
      exact hn' (lt_top_iff_ne_top.2 hne)
    exact ⟨n, htop⟩
  filter_upwards [hgood, hσn_mono, hEventuallyTop] with ω hω hmono htop
  obtain ⟨n, hn⟩ := htop
  refine ⟨n, fun k hnk t ↦ ?_⟩
  have hσnk_top : σn k ω = ⊤ := by
    have hle : σn n ω ≤ σn k ω := hmono hnk
    rw [hn] at hle
    exact top_le_iff.1 hle
  have hpos : hittingPos (D k) (Set.Ioi ε) ω = ⊤ := by simpa [σn] using hσnk_top
  have hDk_le : D k t ω ≤ ε := by
    by_cases ht : (0 : ℝ≥0) < t
    · exact le_of_hittingPos_eq_top (f := D k) (ω := ω) (ε := ε) hpos ht
    · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      subst ht0
      exact hittingPos_top_le_zero (f := D k) (ω := ω) (hDrc k ω) hpos
  have hnonneg : 0 ≤ D k t ω := by
    dsimp [D]
    exact sub_nonneg.mpr (hω k t).2.2.1
  have hDk_eq : Y k t ω - {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω = D k t ω := rfl
  rw [hDk_eq, abs_of_nonneg hnonneg]
  exact hDk_le

/-- [kallenberg2021], Lemma 10.8, formula (3): let `τ` be totally inaccessible, `τ_n = 2⁻ⁿ [2ⁿ τ]`,
and let `X^n` be any almost surely right-continuous version of `P(τ_n ≤ t | 𝓕 t)`. Then, almost
surely, `X^n_t` converges to `1 {τ ≤ t}`, uniformly over all `t ≥ 0`. The supremum is taken in
`[0, ∞]`. -/
theorem tendsto_iSup_condExp_dyadicFloor [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsTotallyInaccessibleTime 𝓕 P τ) {X : ℕ → ℝ≥0 → Ω → ℝ}
    (hX : ∀ n (t : ℝ≥0), X n t =ᵐ[P] P[{ω | dyadicFloor n τ ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) | 𝓕 t])
    (hrc : ∀ n, ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X n t ω) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ⨆ t : ℝ≥0, ENNReal.ofReal |X n t ω - {ω | τ ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω|)
      atTop (𝓝 0) := by
  classical
  have hτm : Measurable τ :=
    (measurable_ambientSpace hτ.isStoppingTime).mono (ambientSpace_le' hτ.isStoppingTime) le_rfl
  choose Y hYad hYrc hYver using fun n ↦
    exists_isRightContinuous_condExp_le (𝓕 := 𝓕) (P := P) h𝓕 (measurable_dyadicFloor hτm n)
  have hXY (n : ℕ) (t : ℝ≥0) : X n t =ᵐ[P] Y n t :=
    (hX n t).trans (hYver n t).symm
  have hXY_rat : ∀ᵐ ω ∂P, ∀ (n : ℕ) (q : ℚ≥0), X n (q : ℝ≥0) ω = Y n (q : ℝ≥0) ω := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro q
    exact hXY n (q : ℝ≥0)
  have hrc_all : ∀ᵐ ω ∂P, ∀ n, IsRightContinuous fun t ↦ X n t ω := by
    rw [ae_all_iff]
    exact hrc
  have hXY_path : ∀ᵐ ω ∂P, ∀ n t, X n t ω = Y n t ω := by
    filter_upwards [hXY_rat, hrc_all] with ω hrat hrcX n t
    have hfun : (fun s : ℝ≥0 ↦ X n s ω) = fun s : ℝ≥0 ↦ Y n s ω :=
      eq_of_isRightContinuous_eq_on_rationals (hrcX n) (hYrc n ω) (fun q ↦ hrat n q)
    exact congrFun hfun t
  have hrat_bounds : ∀ᵐ ω ∂P, ∀ (n : ℕ) (q : ℚ≥0),
      0 ≤ Y n (q : ℝ≥0) ω ∧ Y n (q : ℝ≥0) ω ≤ 1 ∧
      {ω' : Ω | τ ω' ≤ ((q : ℝ≥0) : WithTop ℝ≥0)}.indicator (fun _ ↦ (1 : ℝ)) ω ≤
        Y n (q : ℝ≥0) ω ∧
      Y (n + 1) (q : ℝ≥0) ω ≤ Y n (q : ℝ≥0) ω := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro q
    let t : ℝ≥0 := (q : ℝ≥0)
    let A : Set Ω := {ω' : Ω | τ ω' ≤ (t : WithTop ℝ≥0)}
    let ind : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
    let B : Set Ω := {ω' : Ω | dyadicFloor n τ ω' ≤ (t : WithTop ℝ≥0)}
    let indn : Ω → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
    have hAm : MeasurableSet A := hτm (measurableSet_Iic (a := (t : WithTop ℝ≥0)))
    have hBm : MeasurableSet B :=
      (measurable_dyadicFloor hτm n) (measurableSet_Iic (a := (t : WithTop ℝ≥0)))
    have hIndInt : Integrable ind P :=
      (integrable_const (μ := P) (1 : ℝ)).indicator hAm
    have hIndnInt : Integrable indn P :=
      (integrable_const (μ := P) (1 : ℝ)).indicator hBm
    have hIndStrong : StronglyMeasurable[𝓕 t] ind :=
      (stronglyMeasurable_const : StronglyMeasurable[𝓕 t] fun _ : Ω ↦ (1 : ℝ)).indicator
        (hτ.isStoppingTime t)
    have hcond_ind : P[ind | 𝓕 t] = ind :=
      condExp_of_stronglyMeasurable (𝓕.le t) hIndStrong hIndInt
    have h0 : 0 ≤ᵐ[P] Y n t := by
      filter_upwards [condExp_nonneg (μ := P) (m := 𝓕 t) (f := indn)
        (Eventually.of_forall (zero_le_indicator_one B)), hYver n t] with ω hc hY
      rw [hY]
      simpa [B, indn] using hc
    have h1 : Y n t ≤ᵐ[P] (fun _ ↦ (1 : ℝ)) := by
      have hmono := condExp_mono (μ := P) (m := 𝓕 t) hIndnInt
        (integrable_const (μ := P) (1 : ℝ))
        (Eventually.of_forall (indicator_one_le_one B))
      have hconst : P[(fun _ : Ω ↦ (1 : ℝ)) | 𝓕 t] = fun _ : Ω ↦ (1 : ℝ) :=
        condExp_const (𝓕.le t) (1 : ℝ)
      filter_upwards [hmono, hYver n t] with ω hm hY
      rw [hY]
      simpa [B, indn, hconst] using hm
    have h2 : ind ≤ᵐ[P] Y n t := by
      have hAB : A ⊆ B := by
        intro ω' hω'
        exact (dyadicFloor_le n τ ω').trans hω'
      have hle_ind : ind ≤ indn := indicator_one_subset hAB
      have hmono := condExp_mono (μ := P) (m := 𝓕 t) hIndInt hIndnInt
        (Eventually.of_forall hle_ind)
      filter_upwards [hmono, hYver n t] with ω hm hY
      rw [hcond_ind] at hm
      rw [hY]
      simpa [B, indn] using hm
    have h3 : Y (n + 1) t ≤ᵐ[P] Y n t := by
      let C : Set Ω := {ω' : Ω | dyadicFloor (n + 1) τ ω' ≤ (t : WithTop ℝ≥0)}
      let inds : Ω → ℝ := C.indicator (fun _ ↦ (1 : ℝ))
      have hsub : C ⊆ B := by
        intro ω' hω'
        exact (dyadicFloor_mono n τ ω').trans hω'
      have hle_ind : inds ≤ indn := indicator_one_subset hsub
      have hCm : MeasurableSet C :=
        (measurable_dyadicFloor hτm (n + 1)) (measurableSet_Iic (a := (t : WithTop ℝ≥0)))
      have hInts : Integrable inds P :=
        (integrable_const (μ := P) (1 : ℝ)).indicator hCm
      have hmono := condExp_mono (μ := P) (m := 𝓕 t) hInts hIndnInt
        (Eventually.of_forall hle_ind)
      filter_upwards [hmono, hYver (n + 1) t, hYver n t] with ω hm hYs hYn
      rw [hYs, hYn]
      simpa [B, C, indn, inds] using hm
    filter_upwards [h0, h1, h2, h3] with ω a b c d
    exact ⟨a, b, c, d⟩
  have hgood : ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0), 0 ≤ Y n t ω ∧ Y n t ω ≤ 1 ∧
      {ω' : Ω | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω ≤ Y n t ω ∧
      Y (n + 1) t ω ≤ Y n t ω := by
    filter_upwards [hrat_bounds] with ω hω n t
    have h0 : 0 ≤ Y n t ω :=
      le_of_forall_rational_le_of_isRightContinuous (f := fun _ ↦ (0 : ℝ))
        (g := fun s ↦ Y n s ω) IsRightContinuous.const (hYrc n ω)
        (fun q ↦ (hω n q).1) t
    have h1 : Y n t ω ≤ 1 :=
      le_of_forall_rational_le_of_isRightContinuous (f := fun s ↦ Y n s ω)
        (g := fun _ ↦ (1 : ℝ)) (hYrc n ω) IsRightContinuous.const
        (fun q ↦ (hω n q).2.1) t
    have h2 : {ω' : Ω | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω ≤ Y n t ω :=
      le_of_forall_rational_le_of_isRightContinuous
        (f := fun s ↦ {ω' : Ω | τ ω' ≤ s}.indicator (fun _ ↦ (1 : ℝ)) ω)
        (g := fun s ↦ Y n s ω) (isRightContinuous_indicator_le_time' τ ω) (hYrc n ω)
        (fun q ↦ (hω n q).2.2.1) t
    have h3 : Y (n + 1) t ω ≤ Y n t ω :=
      le_of_forall_rational_le_of_isRightContinuous (f := fun s ↦ Y (n + 1) s ω)
        (g := fun s ↦ Y n s ω) (hYrc (n + 1) ω) (hYrc n ω)
        (fun q ↦ (hω n q).2.2.2) t
    exact ⟨h0, h1, h2, h3⟩
  have hstep : ∀ j : ℕ, ∀ᵐ ω ∂P, ∃ m : ℕ, ∀ k ≥ m, ∀ t : ℝ≥0,
      |Y k t ω - {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤
        (1 : ℝ) / ((j : ℝ) + 1) := fun j ↦
    ae_exists_bound_of_totallyInaccessible hτ hYad hYrc hYver hgood (by positivity)
  have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, ∃ m : ℕ, ∀ k ≥ m, ∀ t : ℝ≥0,
      |Y k t ω - {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤
        (1 : ℝ) / ((j : ℝ) + 1) := by
    rw [ae_all_iff]
    exact hstep
  filter_upwards [hall, hXY_path] with ω hω hXYω
  have hF : Tendsto (fun n ↦ ⨆ t : ℝ≥0,
      ENNReal.ofReal |Y n t ω - {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω|) atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro b hb
      exact absurd hb (not_lt_of_ge bot_le)
    · intro b hb
      have hreal : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hgtend : Tendsto (fun j : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / ((j : ℝ) + 1)))
          atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal hreal
      have hb_eventually : ∀ᶠ j : ℕ in atTop,
          ENNReal.ofReal ((1 : ℝ) / ((j : ℝ) + 1)) < b :=
        (tendsto_order.1 hgtend).2 b hb
      obtain ⟨j, hj⟩ := hb_eventually.exists
      obtain ⟨m, hm⟩ := hω j
      filter_upwards [eventually_ge_atTop m] with n hn
      have hle : (⨆ t : ℝ≥0,
          ENNReal.ofReal |Y n t ω - {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω|) ≤
          ENNReal.ofReal ((1 : ℝ) / ((j : ℝ) + 1)) := by
        refine iSup_le fun t ↦ ?_
        exact ENNReal.ofReal_le_ofReal (hm n hn t)
      exact lt_of_le_of_lt hle hj
  have hseq_eq : (fun n ↦ ⨆ t : ℝ≥0,
        ENNReal.ofReal |X n t ω - {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω|) =
      fun n ↦ ⨆ t : ℝ≥0,
        ENNReal.ofReal |Y n t ω - {ω' | τ ω' ≤ t}.indicator (fun _ ↦ (1 : ℝ)) ω| := by
    funext n
    apply iSup_congr
    intro t
    rw [hXYω n t]
  rw [hseq_eq]
  exact hF

/-- [kallenberg2021], Lemma 10.9: a natural increasing process has almost surely no jump at a
totally inaccessible time `τ`, where `τ` is finite. -/
theorem ae_pathJump_eq_zero_of_isNatural [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsNatural 𝓕 P A) {τ : Ω → WithTop ℝ≥0} (hτ : IsTotallyInaccessibleTime 𝓕 P τ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = t → pathJump (fun s ↦ A s ω) t = 0 :=
  ae_pathJump_eq_zero_of_isNatural_of_tendsto h𝓕 hA hτ
    fun _ hX hrc ↦ tendsto_iSup_condExp_dyadicFloor h𝓕 hτ hX hrc

end Helpers

end Kallenberg.Internal.Compensator
