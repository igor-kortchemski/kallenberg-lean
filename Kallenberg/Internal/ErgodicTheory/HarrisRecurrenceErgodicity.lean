/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Internal.ErgodicTheory.SupportingMeasureDensities
public import Kallenberg.Internal.ErgodicTheory.CadlagPathShift
public import Kallenberg.Internal.ErgodicTheory.FellerKernelMeasurability
public import Kallenberg.Internal.ErgodicTheory.ConservativeFellerMarkov
public import Kallenberg.Internal.ErgodicTheory.StrongErgodicityMarkov
public import Kallenberg.Internal.ErgodicTheory.SpaceTimeMartingales
public import Kallenberg.Internal.Feller.DynkinFormula
public import Kallenberg.Internal.LevyProcesses.RationalTimes
public import Mathlib.Probability.CondVar

/-! # Auxiliary results: Harris recurrent processes are strongly ergodic

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SpaceTimeInvariance`.

Let `f` be a bounded space-time invariant function. Along the rational times, the conditional
variances of the martingales `f(X_s, h + s)` tend to `0`. At the visits to a relatively compact open
set, where the densities are bounded below, this forces the limits for `h = 0` and `h > 0` to be
equal, so that `f` does not depend on the time. Then `f` is a continuous function of the state, and
it is constant since the process visits every open set at arbitrarily large rational times. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Visits at rational times -/

/-- A right-continuous path which spends an infinite time in an open set is in this set at
arbitrarily large rational times. -/
theorem frequently_mem_of_lintegral_indicator_eq_top {S : Type*} [TopologicalSpace S] {w : ℝ≥0 → S} (hw : IsRightContinuous w) {U : Set S}
    (hU : IsOpen U) (h : ∫⁻ t, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w t) ∂lebesgueNNReal = ∞) : ∃ᶠ q : ℚ≥0 in atTop, w q ∈ U := by
  rw [frequently_atTop]
  intro a
  by_contra! hcon
  have hout (t : ℝ≥0) (hat : (a : ℝ≥0) ≤ t) : w t ∉ U := by
    intro ht
    have h1 : ∀ᶠ u in 𝓝[>] t, w u ∈ U := (hw t).tendsto.eventually (hU.mem_nhds ht)
    obtain ⟨u, htu, hu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t)).1 h1
    obtain ⟨q, hq1, hq2⟩ := Kallenberg.Internal.LevyProcesses.exists_nnrat_btwn htu
    exact hcon q (NNRat.cast_le.1 (hat.trans hq1.le)) (hu ⟨hq1, hq2⟩)
  have hle : ∫⁻ t, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w t) ∂lebesgueNNReal ≤ lebesgueNNReal (Set.Iic (a : ℝ≥0)) := by
    rw [← lintegral_indicator_one measurableSet_Iic]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ≤ a
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 ht)]
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le) _
    · rw [Set.indicator_of_notMem (hout t (not_le.1 ht).le)]
      exact zero_le
  rw [h] at hle
  exact (Kallenberg.Internal.Feller.lebesgueNNReal_Iic_lt_top (a : ℝ≥0)).not_ge hle

/-! ### Bounded martingales along the rational times -/

section Martingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}

/-- Lévy's convergence theorem along the rational times, for a filtration that generates the
σ-field. -/
private theorem ae_tendsto_condExp_nnrat (h𝓕 : ⨆ t, 𝓕 t = m) {η : Ω → ℝ} (hη : Integrable η Q) :
    ∀ᵐ ω ∂Q, Tendsto (fun q : ℚ≥0 ↦ (Q[η | 𝓕 (q : ℝ≥0)]) ω) atTop (𝓝 (η ω)) := by
  let 𝓖 : Filtration ℚ≥0 m :=
    { seq := fun q ↦ 𝓕 (q : ℝ≥0)
      mono' := fun i j hij A hA ↦ 𝓕.mono (NNRat.cast_le.2 hij) A hA
      le' := fun q A hA ↦ 𝓕.le (q : ℝ≥0) A hA }
  have hsup : (⨆ q : ℚ≥0, 𝓖 q) = m := by
    refine le_antisymm (iSup_le fun q ↦ 𝓕.le (q : ℝ≥0)) ?_
    conv_lhs => rw [← h𝓕]
    refine iSup_le fun t ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have htq : t ≤ ((n : ℚ≥0) : ℝ≥0) := le_of_lt (by exact_mod_cast hn)
    exact (𝓕.mono htq).trans (le_iSup (fun q : ℚ≥0 ↦ 𝓖 q) (n : ℚ≥0))
  have hlim := (Kallenberg.tendsto_condExp_atTop (P := Q) 𝓖 hη).1
  have hcond : Q[η | ⨆ q : ℚ≥0, 𝓖 q] =ᵐ[Q] η := by
    refine condExp_of_aestronglyMeasurable' (iSup_le fun q ↦ 𝓖.le q) ?_ hη
    rw [hsup]
    exact hη.aestronglyMeasurable
  filter_upwards [hlim, hcond] with ω h1 h2
  rw [h2] at h1
  exact h1

/-- A bounded martingale is closed by a variable `ξ` in `L²`; along the rational times, it tends to
`ξ`, and `E[ξ² | 𝓕_t]` tends to `ξ²`. -/
private theorem exists_closing_variable (h𝓕 : ⨆ t, 𝓕 t = m) {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 Q) {C : ℝ} (hC : ∀ t ω, |M t ω| ≤ C) :
    ∃ ξ : Ω → ℝ, MemLp ξ 2 Q ∧ (∀ t, M t =ᵐ[Q] Q[ξ | 𝓕 t]) ∧ (∀ᵐ ω ∂Q, Tendsto (fun q : ℚ≥0 ↦ M q ω) atTop (𝓝 (ξ ω))) ∧
      ∀ᵐ ω ∂Q, Tendsto (fun q : ℚ≥0 ↦ (Q[ξ ^ 2 | 𝓕 (q : ℝ≥0)]) ω) atTop (𝓝 (ξ ω ^ 2)) := by
  have hmeas (t : ℝ≥0) : AEStronglyMeasurable (M t) Q := (hM.integrable t).aestronglyMeasurable
  have hbdd : (⨆ t, eLpNorm (M t) 2 Q) < ∞ := by
    refine (iSup_le fun t ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
    refine (eLpNorm_le_of_ae_bound (hmeas t) (Eventually.of_forall fun ω ↦ hC t ω)).trans ?_
    simp
  obtain ⟨ξ, hξ, hlim⟩ := (Kallenberg.martingale_exists_tendsto_eLpNorm_iff hM (p := 2) (by norm_num) (by norm_num)).2 hbdd
  have hξ1 : Integrable ξ Q := hξ.integrable one_le_two
  have hlim1 : Tendsto (fun t ↦ eLpNorm (M t - ξ) 1 Q) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) fun t ↦
      eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have hclose := (Kallenberg.martingale_uniformIntegrable_tfae hM).2 ξ hξ1 hlim1
  refine ⟨ξ, hξ, hclose, ?_, ?_⟩
  · filter_upwards [ae_tendsto_condExp_nnrat h𝓕 hξ1, ae_all_iff.2 fun q : ℚ≥0 ↦ hclose (q : ℝ≥0)] with ω h1 h2
    exact h1.congr fun q ↦ (h2 q).symm
  · exact ae_tendsto_condExp_nnrat h𝓕 hξ.integrable_sq

/-- The square of a conditional expectation is at most the conditional expectation of the square. -/
private theorem sq_condExp_le {ξ : Ω → ℝ} (hξ : MemLp ξ 2 Q) (t : ℝ≥0) : ∀ᵐ ω ∂Q, (Q[ξ | 𝓕 t]) ω ^ 2 ≤ (Q[ξ ^ 2 | 𝓕 t]) ω := by
  have h0 : 0 ≤ᵐ[Q] Var[ξ; Q | 𝓕 t] := condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _)
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp (𝓕.le t) hξ, h0] with ω h1 h2
  rw [h1] at h2
  simpa using h2

end Martingale

/-! ### The conditional variances of the martingales of an invariant function -/

section Invariant

variable {S : Type*} [MeasurableSpace S]

/-- The variance of a bounded function for a probability measure. -/
private theorem integral_sub_integral_sq_eq {ν : Measure S} [IsProbabilityMeasure ν] {g : S → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) : ∫ y, (g y - ∫ z, g z ∂ν) ^ 2 ∂ν = ∫ y, g y ^ 2 ∂ν - (∫ y, g y ∂ν) ^ 2 := by
  have hL : MemLp g 2 ν := MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)
  have h1 := variance_eq_integral (μ := ν) hg.aemeasurable
  have h2 := variance_eq_sub (μ := ν) hL
  rw [← h1, h2]
  rfl

/-- For a bounded space-time invariant function `f`, the martingale `f(X_t, h + t)` has a limit
along the rational times, and its conditional variances over a time `r` tend to `0`. -/
private theorem exists_limit_of_isSpaceTimeInvariant {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → S} {κ : ℝ≥0 → Kernel S S} (h𝓕 : ⨆ t, 𝓕 t = m)
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ κ (t - s)) Q) {f : S × ℝ≥0 → ℝ} (hf : IsSpaceTimeInvariant κ f) (h : ℝ≥0)
    (hM : Martingale (fun t ω ↦ f (X t ω, h + t)) 𝓕 Q) :
    ∃ ξ : Ω → ℝ, ∫ ω, ξ ω ∂Q = ∫ ω, f (X 0 ω, h) ∂Q ∧ (∀ᵐ ω ∂Q, Tendsto (fun q : ℚ≥0 ↦ f (X q ω, h + q)) atTop (𝓝 (ξ ω))) ∧
      ∀ r : ℝ≥0, ∀ᵐ ω ∂Q,
        Tendsto (fun q : ℚ≥0 ↦ ∫ u, (f (u, h + q + r) - f (X q ω, h + q)) ^ 2 ∂κ r (X q ω)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf.exists_le
  obtain ⟨ξ, hξ, hclose, hlim, hlim2⟩ := exists_closing_variable h𝓕 hM fun t ω ↦ hC _
  refine ⟨ξ, ?_, hlim, fun r ↦ ?_⟩
  · have h1 : ∫ ω, f (X 0 ω, h + 0) ∂Q = ∫ ω, (Q[ξ | 𝓕 0]) ω ∂Q := integral_congr_ae (hclose 0)
    rw [integral_condExp (𝓕.le 0), add_zero] at h1
    exact h1.symm
  have hfm (t : ℝ≥0) : Measurable fun y ↦ f (y, t) := hf.measurable.comp (measurable_id.prodMk measurable_const)
  have hbound (s : ℝ≥0) : ∀ᵐ ω ∂Q, ∫ u, (f (u, h + s + r) - f (X s ω, h + s)) ^ 2 ∂κ r (X s ω) ≤
      (Q[ξ ^ 2 | 𝓕 s]) ω - f (X s ω, h + s) ^ 2 := by
    have hsub : s + r - s = r := add_tsub_cancel_left s r
    have hκr : IsMarkovKernel (κ r) := by
      have h1 := hX.isMarkovKernel (le_add_of_nonneg_right zero_le : s ≤ s + r)
      rwa [hsub] at h1
    have hsq : Measurable fun y ↦ f (y, h + s + r) ^ 2 := (hfm _).pow_const 2
    have hsqb (y : S) : |f (y, h + s + r) ^ 2| ≤ C ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2
    have h1 := condExp_comp_eq_integral hX (le_add_of_nonneg_right zero_le : s ≤ s + r) hsq ⟨C ^ 2, hsqb⟩
    have hint : Integrable (fun ω ↦ f (X (s + r) ω, h + s + r) ^ 2) Q :=
      Integrable.of_bound (hsq.comp ((hX.adapted (s + r)).mono (𝓕.le _) le_rfl)).aestronglyMeasurable (C ^ 2)
        (Eventually.of_forall fun ω ↦ hsqb _)
    have h2 : (fun ω ↦ f (X (s + r) ω, h + s + r) ^ 2) ≤ᵐ[Q] Q[ξ ^ 2 | 𝓕 (s + r)] := by
      filter_upwards [hclose (s + r), sq_condExp_le (𝓕 := 𝓕) hξ (s + r)] with ω h3 h4
      rw [← h3, ← add_assoc] at h4
      exact h4
    have h3 := condExp_mono (m := 𝓕 s) hint integrable_condExp h2
    have h4 : Q[Q[ξ ^ 2 | 𝓕 (s + r)] | 𝓕 s] =ᵐ[Q] Q[ξ ^ 2 | 𝓕 s] :=
      condExp_condExp_of_le (𝓕.mono (le_add_of_nonneg_right zero_le)) (𝓕.le _)
    filter_upwards [h1, h3, h4] with ω h1 h3 h4
    rw [h4, h1, hsub] at h3
    have h5 := integral_sub_integral_sq_eq (ν := κ r (X s ω)) (hfm (h + s + r)) fun y ↦ hC _
    rw [← hf.eq_integral (X s ω) (h + s) r] at h5
    rw [h5]
    linarith
  filter_upwards [hlim, hlim2, ae_all_iff.2 fun q : ℚ≥0 ↦ hbound (q : ℝ≥0)] with ω h1 h2 h3
  have h4 := h2.sub (h1.pow 2)
  rw [sub_self] at h4
  exact squeeze_zero (fun q ↦ integral_nonneg fun u ↦ sq_nonneg _) h3 h4

/-- If two finite measures are minorized by multiples of `η`, then the mean square distances of one
function to `a` and to `b` bound the distance from `a` to `b`. -/
private theorem mul_sub_sq_le {ν₁ ν₂ η : Measure S} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure η] {ε₁ ε₂ : ℝ≥0}
    (h₁ : (ε₁ : ℝ≥0∞) • η ≤ ν₁) (h₂ : (ε₂ : ℝ≥0∞) • η ≤ ν₂) {φ : S → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) (a b : ℝ) :
    (min ε₁ ε₂ : ℝ≥0) * η.real Set.univ * (a - b) ^ 2 ≤ 2 * (∫ y, (φ y - a) ^ 2 ∂ν₁ + ∫ y, (φ y - b) ^ 2 ∂ν₂) := by
  have hint (ν : Measure S) [IsFiniteMeasure ν] (c : ℝ) : Integrable (fun y ↦ (φ y - c) ^ 2) ν := by
    refine Integrable.of_bound ((hφ.sub_const c).pow_const 2).aestronglyMeasurable ((C + |c|) ^ 2) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left (hC y) _)) 2
  have hstep {ν : Measure S} [IsFiniteMeasure ν] {ε : ℝ≥0} (hle : (ε : ℝ≥0∞) • η ≤ ν) (hε : min ε₁ ε₂ ≤ ε) (c : ℝ) :
      (min ε₁ ε₂ : ℝ≥0) * ∫ y, (φ y - c) ^ 2 ∂η ≤ ∫ y, (φ y - c) ^ 2 ∂ν := by
    have h1 := integral_mono_measure hle (Eventually.of_forall fun y ↦ sq_nonneg (φ y - c)) (hint ν c)
    rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] at h1
    exact (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hε) (integral_nonneg fun y ↦ sq_nonneg _)).trans h1
  have h3 : η.real Set.univ * (a - b) ^ 2 ≤ 2 * (∫ y, (φ y - a) ^ 2 ∂η + ∫ y, (φ y - b) ^ 2 ∂η) := by
    rw [← integral_add (hint η a) (hint η b), ← integral_const_mul, ← smul_eq_mul, ← integral_const]
    refine integral_mono (integrable_const _) (((hint η a).add (hint η b)).const_mul 2) fun y ↦ ?_
    change (a - b) ^ 2 ≤ 2 * ((φ y - a) ^ 2 + (φ y - b) ^ 2)
    nlinarith [sq_nonneg ((φ y - a) + (φ y - b))]
  have h4 := mul_le_mul_of_nonneg_left h3 (min ε₁ ε₂).coe_nonneg
  have h5 := hstep h₁ (min_le_left _ _) a
  have h6 := hstep h₂ (min_le_right _ _) b
  linarith

end Invariant

/-! ### Harris recurrent processes -/

section Harris

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}

/-- Step for [kallenberg2021], Theorem 26.12: for a supporting measure `ρ`, there is a nonempty open
set `B` with `0 < ρ B < ∞` such that, for every `t > 0`, the measures `κ t y` with `y ∈ B` are
bounded below by one positive multiple of the restriction of `ρ` to `B`. -/
theorem exists_isOpen_forall_smul_restrict_le [Nonempty S] (hκ : IsFellerTransitionSemigroup κ) (hρ : HasContinuousPositiveDensity κ ρ) :
    ∃ B : Set S, IsOpen B ∧ ρ B ≠ 0 ∧ ρ B ≠ ∞ ∧ ∀ t, 0 < t → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ y ∈ B, (ε : ℝ≥0∞) • ρ.restrict B ≤ κ t y := by
  have := isOpenPosMeasure_of_hasContinuousPositiveDensity hκ hρ
  have := hρ.isLocallyFiniteMeasure
  obtain ⟨p, hp_cont, hp_pos, hp_eq⟩ := hρ.exists_density
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds (Classical.arbitrary S)
  have hne : (interior K).Nonempty := ⟨_, mem_interior_iff_mem_nhds.2 hKx⟩
  refine ⟨interior K, isOpen_interior, (isOpen_interior.measure_pos ρ hne).ne',
    ((measure_mono interior_subset).trans_lt hK.measure_lt_top).ne, fun t ht ↦ ?_⟩
  have hcont : Continuous fun q : S × S ↦ p t q.1 q.2 :=
    hp_cont.comp_continuous (f := fun q : S × S ↦ (q.1, q.2, t)) (by fun_prop) fun _ ↦ ht
  have hKne : K.Nonempty := hne.mono interior_subset
  obtain ⟨z, -, hz⟩ := (hK.prod hK).exists_isMinOn (hKne.prod hKne) hcont.continuousOn
  refine ⟨p t z.1 z.2, hp_pos t _ _ ht, fun y hy ↦ Measure.le_iff.2 fun A hA ↦ ?_⟩
  rw [Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul, hp_eq t y ht, withDensity_apply _ hA, ← setLIntegral_const]
  calc ∫⁻ _ in A ∩ interior K, (p t z.1 z.2 : ℝ≥0∞) ∂ρ
      ≤ ∫⁻ u in A ∩ interior K, (p t y u : ℝ≥0∞) ∂ρ :=
        setLIntegral_mono' (hA.inter isOpen_interior.measurableSet) fun u hu ↦
          ENNReal.coe_le_coe.2 (hz (Set.mk_mem_prod (interior_subset hy) (interior_subset hu.2)))
    _ ≤ ∫⁻ u in A, (p t y u : ℝ≥0∞) ∂ρ := lintegral_mono_set Set.inter_subset_left

/-- Step for [kallenberg2021], Theorem 26.12: almost surely, a Harris recurrent process visits a
nonempty open set at arbitrarily large rational times. -/
theorem ae_frequently_mem_of_isHarrisRecurrent (h : IsHarrisRecurrent κ P ρ) (x : S) {U : Set S} (hU : IsOpen U) (hne : U.Nonempty) :
    ∀ᵐ ω ∂P x, ∃ᶠ q : ℚ≥0 in atTop, ω.1 q ∈ U := by
  have := isOpenPosMeasure_of_hasContinuousPositiveDensity h.isConservativeFellerFamily.isFellerTransitionSemigroup h.hasContinuousPositiveDensity
  filter_upwards [h.ae_lintegral_eq_top x hU.measurableSet (hU.measure_pos ρ hne).ne'] with ω hω
  exact frequently_mem_of_lintegral_indicator_eq_top ω.2.isRightContinuous hU hω

/-- The coordinate process of a conservative Feller family has the transition kernels `κ (t - s)`
for the right-continuous filtration. -/
theorem hasTransitionKernels_of_isConservativeFellerFamily (hP : IsConservativeFellerFamily κ P) (x : S) :
    HasTransitionKernels (fun t (ω : CadlagPath S) ↦ ω.1 t) (Filtration.pathRightCont IsCadlag) (fun s t ↦ κ (t - s)) (P x) := by
  obtain ⟨hM, hκ⟩ := isMarkovFamily_of_isConservativeFellerFamily hP
  have heval (t : ℝ≥0) : Measurable fun ω : CadlagPath S ↦ ω.1 t := (measurable_pi_apply t).comp measurable_subtype_coe
  refine ⟨hM.adapted, fun s t _ ↦ hP.isFellerTransitionSemigroup.isTransitionSemigroup.isMarkovKernel _, fun s t hst B hB ↦ ?_⟩
  have h1 := hM.condProb_shift x s (heval (t - s) hB)
  have h2 : CadlagPath.shift s ⁻¹' ((fun ω : CadlagPath S ↦ ω.1 (t - s)) ⁻¹' B) = (fun ω : CadlagPath S ↦ ω.1 t) ⁻¹' B := by
    ext ω
    change ω.1 (t - s + s) ∈ B ↔ ω.1 t ∈ B
    rw [tsub_add_cancel_of_le hst]
  rw [h2] at h1
  refine h1.trans (Eventually.of_forall fun ω ↦ ?_)
  change (P (ω.1 s)).real _ = (κ (t - s) (ω.1 s)).real B
  rw [hκ (t - s), Kernel.map_apply _ (heval _), map_measureReal_apply (heval _) hB]

/-- For a conservative Feller family and a bounded space-time invariant function, the limits of
`f(X_t, h + t)` along the rational times, started at `x`: their mean is `f(x, h)`, and the
conditional variances tend to `0`. -/
private theorem exists_limit_of_isConservativeFellerFamily (hP : IsConservativeFellerFamily κ P) {f : S × ℝ≥0 → ℝ}
    (hf : IsSpaceTimeInvariant κ f) (x : S) (h : ℝ≥0) :
    ∃ ξ : CadlagPath S → ℝ, ∫ ω, ξ ω ∂P x = f (x, h) ∧
      (∀ᵐ ω ∂P x, Tendsto (fun q : ℚ≥0 ↦ f (ω.1 q, h + q)) atTop (𝓝 (ξ ω))) ∧
      ∀ r : ℝ≥0, ∀ᵐ ω ∂P x,
        Tendsto (fun q : ℚ≥0 ↦ ∫ u, (f (u, h + q + r) - f (ω.1 q, h + q)) ^ 2 ∂κ r (ω.1 q)) atTop (𝓝 0) := by
  have hM := (isMarkovFamily_of_isConservativeFellerFamily hP).1
  have := hM.isMarkovKernel
  have h0 (y : S) : (P y).map (fun ω : CadlagPath S ↦ ω.1 0) = Measure.dirac y := by
    rw [Measure.map_congr (hM.ae_eval_zero y), Measure.map_const, measure_univ, one_smul]
  have hmart := (isSpaceTimeInvariant_iff_forall_martingale h0
    (hasTransitionKernels_of_isConservativeFellerFamily hP) hf.measurable hf.exists_le).1 hf (Measure.dirac x) h
  rw [Measure.dirac_bind P.measurable] at hmart
  obtain ⟨ξ, h1, h2, h3⟩ := exists_limit_of_isSpaceTimeInvariant measurable_eval_and_shift_cadlagPath.2.2.2
    (hasTransitionKernels_of_isConservativeFellerFamily hP x) hf h hmart
  refine ⟨ξ, ?_, h2, h3⟩
  rw [h1, integral_congr_ae ((hM.ae_eval_zero x).mono fun ω hω ↦ by rw [hω] : _ =ᵐ[P x] fun _ ↦ f (x, h))]
  simp

/-- First step for [kallenberg2021], Theorem 26.12: for a Harris recurrent process, a bounded
space-time invariant function does not depend on the time. -/
theorem eq_zero_time_of_isHarrisRecurrent (h : IsHarrisRecurrent κ P ρ) {f : S × ℝ≥0 → ℝ} (hf : IsSpaceTimeInvariant κ f) (x : S) (t : ℝ≥0) :
    f (x, t) = f (x, 0) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rfl
  have ht : 0 < t := pos_iff_ne_zero.2 ht0
  have : Nonempty S := ⟨x⟩
  have hP := h.isConservativeFellerFamily
  have hκ := hP.isFellerTransitionSemigroup
  have hκM := hκ.isTransitionSemigroup.isMarkovKernel
  obtain ⟨C, hC⟩ := hf.exists_le
  obtain ⟨B, hBo, hB0, hBt, hB⟩ := exists_isOpen_forall_smul_restrict_le hκ h.hasContinuousPositiveDensity
  obtain ⟨ε₁, hε₁, hB₁⟩ := hB (t + t) (add_pos ht ht)
  obtain ⟨ε₂, hε₂, hB₂⟩ := hB t ht
  have hfin : IsFiniteMeasure (ρ.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hBt.lt_top⟩
  obtain ⟨ξ, hξ, hlim, hvar⟩ := exists_limit_of_isConservativeFellerFamily hP hf x 0
  obtain ⟨ζ, hζ, hlim', hvar'⟩ := exists_limit_of_isConservativeFellerFamily hP hf x t
  have hc : 0 < (min ε₁ ε₂ : ℝ≥0) * (ρ.restrict B).real Set.univ := by
    refine mul_pos (NNReal.coe_pos.2 (lt_min hε₁ hε₂)) ?_
    rw [Measure.real, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos hB0 hBt
  have hne : B.Nonempty := nonempty_of_measure_ne_zero hB0
  have hae : ζ =ᵐ[P x] ξ := by
    filter_upwards [hlim, hlim', hvar (t + t), hvar' t, ae_frequently_mem_of_isHarrisRecurrent h x hBo hne] with ω h1 h2 h3 h4 h5
    have h6 := ((h1.sub h2).pow 2).const_mul ((min ε₁ ε₂ : ℝ≥0) * (ρ.restrict B).real Set.univ)
    have h7 := h6.sub ((h3.add h4).const_mul 2)
    have h8 := le_of_tendsto_of_frequently h7 (b := 0) (h5.mono fun q hq ↦ by
      have h9 := mul_sub_sq_le (hB₁ _ hq) (hB₂ _ hq) (φ := fun u ↦ f (u, 0 + q + (t + t)))
        (hf.measurable.comp (measurable_id.prodMk measurable_const)) (fun u ↦ hC _) (f (ω.1 q, 0 + q)) (f (ω.1 q, t + q))
      have h10 : (0 : ℝ≥0) + q + (t + t) = t + q + t := by ring
      rw [sub_nonpos]
      refine h9.trans (le_of_eq ?_)
      rw [← h10])
    have h9 : (ξ ω - ζ ω) ^ 2 ≤ 0 := by
      rw [add_zero, mul_zero, sub_zero] at h8
      exact nonpos_of_mul_nonpos_right h8 hc
    have h10 : ξ ω - ζ ω = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h9 (sq_nonneg _))
    linarith
  rw [← hξ, ← hζ]
  exact integral_congr_ae hae

/-- Step for [kallenberg2021], Theorem 26.12, property (iii): for a Harris recurrent process, every
bounded space-time invariant function is a constant. -/
theorem exists_eq_const_of_isHarrisRecurrent (h : IsHarrisRecurrent κ P ρ) {f : S × ℝ≥0 → ℝ} (hf : IsSpaceTimeInvariant κ f) :
    ∃ c, ∀ p, f p = c := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun p ↦ (hS.false p.1).elim⟩
  have hP := h.isConservativeFellerFamily
  have hκM := hP.isFellerTransitionSemigroup.isTransitionSemigroup.isMarkovKernel
  have hPM := (isMarkovFamily_of_isConservativeFellerFamily hP).1.isMarkovKernel
  have htime := eq_zero_time_of_isHarrisRecurrent h hf
  let g : S → ℝ := fun y ↦ f (y, 0)
  have hgm : Measurable g := hf.measurable.comp (measurable_id.prodMk measurable_const)
  have hgeq (y : S) : (κ 1).transitionOp g y = g y := by
    change ∫ z, f (z, 0) ∂κ 1 y = f (y, 0)
    rw [hf.eq_integral y 0 1]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ (htime z _).symm)
  have hgc : Continuous g := by
    have h1 := continuousOn_transitionOp h.hasContinuousPositiveDensity hκM hgm (hf.exists_le.imp fun C hC y ↦ hC _)
    have h2 : Continuous fun y : S ↦ (κ 1).transitionOp g y :=
      h1.comp_continuous (f := fun y : S ↦ ((1 : ℝ≥0), y)) (by fun_prop) fun _ ↦ (zero_lt_one : (0 : ℝ≥0) < 1)
    simpa only [hgeq] using h2
  obtain ⟨ξ, -, hlim, -⟩ := exists_limit_of_isConservativeFellerFamily hP hf x₀ 0
  have hclose (y : S) (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ ω ∂P x₀, |ξ ω - g y| ≤ δ := by
    have hU : IsOpen {z | |g z - g y| < δ} := isOpen_lt (hgc.sub continuous_const).abs continuous_const
    filter_upwards [hlim, ae_frequently_mem_of_isHarrisRecurrent h x₀ hU ⟨y, by simpa using hδ⟩] with ω h1 h2
    refine le_of_tendsto_of_frequently (h1.sub_const (g y)).abs (h2.mono fun q hq ↦ ?_)
    rw [htime]
    exact le_of_lt hq
  refine ⟨g x₀, fun ⟨y, s⟩ ↦ ?_⟩
  rw [htime y s]
  change g y = g x₀
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun δ hδ ↦ ?_))
  obtain ⟨ω, h1, h2⟩ := ((hclose y (δ / 2) (half_pos hδ)).and (hclose x₀ (δ / 2) (half_pos hδ))).exists
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- [kallenberg2021], Theorem 26.12 (Orey): a Harris recurrent Feller process is strongly ergodic:
it has all four properties of Theorem 26.10. The first one listed is (iv), then come (i), (ii) and
(iii). -/
theorem isStronglyErgodic_of_isHarrisRecurrent (h : IsHarrisRecurrent κ P ρ) :
    IsStronglyErgodic CadlagPath.shift P ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ] (A : Set (CadlagPath S)),
        MeasurableSet[MeasurableSpace.shiftTail (CadlagPath.shift : ℝ≥0 → CadlagPath S → CadlagPath S)] A →
          (μ.bind P) A = 0 ∨ (μ.bind P) A = 1) ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ], IsShiftMixing CadlagPath.shift (μ.bind P)) ∧
      ∀ f : S × ℝ≥0 → ℝ, IsSpaceTimeInvariant κ f → ∃ c, ∀ p, f p = c := by
  have hP := h.isConservativeFellerFamily
  obtain ⟨hM, hκ⟩ := isMarkovFamily_of_isConservativeFellerFamily hP
  have heval (t : ℝ≥0) : Measurable fun ω : CadlagPath S ↦ ω.1 t := (measurable_pi_apply t).comp measurable_subtype_coe
  obtain ⟨-, -, hsurj, hsup⟩ := measurable_eval_and_shift_cadlagPath (S := S)
  have hmeas (B : Set S) (hB : MeasurableSet B) : Measurable fun p : ℝ≥0 × S ↦ P p.2 {ω : CadlagPath S | ω.1 p.1 ∈ B} := by
    convert measurable_uncurry_of_isFellerTransitionSemigroup hP.isFellerTransitionSemigroup hB using 1
    funext p
    rw [hκ p.1, Kernel.map_apply _ (heval _), Measure.map_apply (heval _) hB]
    rfl
  have hiii : ∀ f : S × ℝ≥0 → ℝ, IsSpaceTimeInvariant κ f → ∃ c, ∀ p, f p = c := fun f hf ↦ exists_eq_const_of_isHarrisRecurrent h hf
  have htfae := isStronglyErgodic_of_isMarkovFamily_tfae hM hsup hsurj hmeas
  have h3 : ∀ f : S × ℝ≥0 → ℝ, IsSpaceTimeInvariant (fun t ↦ P.map fun ω : CadlagPath S ↦ ω.1 t) f → ∃ c, ∀ p, f p = c := by
    rw [← funext hκ]
    exact hiii
  exact ⟨(htfae.out 3 4).1 h3, (htfae.out 3 1).1 h3, (htfae.out 3 2).1 h3, hiii⟩

/-- Consequence of the strong ergodicity in [kallenberg2021], Theorem 26.12: for a Harris recurrent
process, the probability of a tail event does not depend on the initial distribution. -/
theorem measure_bind_eq_of_shiftTail (h : IsHarrisRecurrent κ P ρ) {A : Set (CadlagPath S)}
    (hA : MeasurableSet[MeasurableSpace.shiftTail (CadlagPath.shift : ℝ≥0 → CadlagPath S → CadlagPath S)] A) (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : (μ.bind P) A = (ν.bind P) A := by
  have := (isMarkovFamily_of_isConservativeFellerFamily h.isConservativeFellerFamily).1.isMarkovKernel
  have key (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : (μ.bind P) A ≤ (ν.bind P) A := by
    have hle (t : ℝ≥0) : (μ.bind P) A ≤ (ν.bind P) A +
        etvDist ((μ.bind P).map (CadlagPath.shift t)) ((ν.bind P).map (CadlagPath.shift t)) := by
      obtain ⟨B, hB, hBA⟩ :=
        (iInf_le (fun s : ℝ≥0 ↦ (inferInstance : MeasurableSpace (CadlagPath S)).comap (CadlagPath.shift s)) t) A hA
      have hle := Kallenberg.Internal.Measure.apply_le_add_etvDist (μ := (μ.bind P).map (CadlagPath.shift t))
        (ν := (ν.bind P).map (CadlagPath.shift t)) hB
      rwa [Measure.map_apply (measurable_shift_cadlagPath t) hB, Measure.map_apply (measurable_shift_cadlagPath t) hB, hBA] at hle
    have hlim := (tendsto_const_nhds (x := (ν.bind P) A)).add ((isStronglyErgodic_of_isHarrisRecurrent h).1 μ ν)
    rw [add_zero] at hlim
    exact ge_of_tendsto hlim (Eventually.of_forall hle)
  exact le_antisymm (key μ ν) (key ν μ)

end Harris

end Kallenberg.Internal.ErgodicTheory
