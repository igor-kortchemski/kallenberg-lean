/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.ProbabilityIntegralChecks
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExponential
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # PoissonMoments

Elementary moments and characteristic functions of Poisson integrals: variance bounds, Laplace
transforms, and the characteristic function of an elementary Poisson integral. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Complex

namespace Kallenberg.Internal.PointProcesses

private lemma memLp_two_of_lintegral_ofReal_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P)
    (h : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P < ∞) : MemLp X 2 P := by
  have heq : (∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℕ) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P := by
    apply lintegral_congr
    intro ω
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg (X ω)), sq_abs]
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num)
    hX.aestronglyMeasurable
  norm_num at hpow
  rw [heq] at hpow
  apply lt_top_iff_ne_top.2
  intro htop
  have hcontra : (∞ : ℝ≥0∞) ^ (2 : ℕ) = ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P := by
    rw [← hpow, htop]
  norm_num at hcontra
  exact h.ne hcontra.symm

private lemma isElementaryAbsLE_sq_self {S : Type*} [MeasurableSpace S] [Bornology S]
    {f g : S → ℝ} (hg : IsElementaryAbsLE f g) : IsElementaryAbsLE (fun s => g s ^ 2) (fun s => g s ^ 2) := by
  obtain ⟨C, hC⟩ := hg.exists_abs_le
  refine ⟨hg.measurable.pow_const 2, ⟨C ^ 2, fun s => ?_⟩, ?_, fun s => le_rfl⟩
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC s) 2
  · apply hg.isBounded_support.subset
    intro s hs
    simp only [Function.mem_support] at hs ⊢
    intro hgs
    exact hs (by simp [hgs])

private lemma poisson_moments_elementary_nonneg {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω} {ξ : Ω → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] {f g : S → ℝ} (hξ : IsPoissonProcess ξ μ P)
    (hg : IsElementaryAbsLE f g) (hg0 : ∀ s, 0 ≤ g s) :
    MemLp (fun ω => ∫ s, g s ∂ξ ω) 2 P ∧
      (∫ ω, ∫ s, g s ∂ξ ω ∂P) = ∫ s, g s ∂μ ∧
      (∫ ω, (∫ s, g s ∂ξ ω) ^ 2 ∂P) =
        (∫ s, g s ^ 2 ∂μ) + (∫ s, g s ∂μ) ^ 2 := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  let X : Ω → ℝ := fun ω => ∫ s, g s ∂ξ ω
  let F : S → ℝ≥0∞ := fun s => ENNReal.ofReal (g s)
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp hg.measurable
  have hgμ : Integrable g μ := integrable_of_isElementaryAbsLE (μ := μ) ‹_› hg
  have hgμsq : Integrable (fun s => g s ^ 2) μ :=
    integrable_of_isElementaryAbsLE (μ := μ) ‹_› (isElementaryAbsLE_sq_self hg)
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have h0b : ∀ᵐ ω ∂P, ((0 : Measure S)).IsBoundedlyFinite := by
    filter_upwards [] with ω
    exact ⟨fun B _ => by simp⟩
  have hinfo := aemeasurable_elementaryIntegral hξ.measurable measurable_const hξb h0b hg
  have hX : AEMeasurable X P := by
    apply hinfo.1.congr
    filter_upwards [] with ω
    simp [X, elementaryIntegral]
  have hXint : ∀ᵐ ω ∂P, Integrable g (ξ ω) := by
    filter_upwards [hinfo.2] with ω hω
    exact hω.1
  have hX0 (ω : Ω) : 0 ≤ X ω := integral_nonneg hg0
  have hFμ : (∫⁻ s, F s ∂μ) = ENNReal.ofReal (∫ s, g s ∂μ) := by
    exact (ofReal_integral_eq_lintegral_ofReal hgμ (Filter.Eventually.of_forall hg0)).symm
  have hFμsq : (∫⁻ s, F s ^ 2 ∂μ) = ENNReal.ofReal (∫ s, g s ^ 2 ∂μ) := by
    calc
      (∫⁻ s, F s ^ 2 ∂μ) = ∫⁻ s, ENNReal.ofReal (g s ^ 2) ∂μ := by
        apply lintegral_congr
        intro s
        exact (ENNReal.ofReal_pow (hg0 s) 2).symm
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hgμsq
        (Filter.Eventually.of_forall fun s => sq_nonneg (g s))).symm
  have hFξ : ∀ᵐ ω ∂P, (∫⁻ s, F s ∂ξ ω) = ENNReal.ofReal (X ω) := by
    filter_upwards [hXint] with ω hω
    exact (ofReal_integral_eq_lintegral_ofReal hω (Filter.Eventually.of_forall hg0)).symm
  have hfirst_of : (∫⁻ ω, ENNReal.ofReal (X ω) ∂P) = ENNReal.ofReal (∫ s, g s ∂μ) := by
    calc
      _ = ∫⁻ ω, ∫⁻ s, F s ∂ξ ω ∂P := lintegral_congr_ae (hFξ.mono fun ω hω => hω.symm)
      _ = ∫⁻ s, F s ∂μ := lintegral_lintegral_of_isPoissonProcess hξ hFm
      _ = _ := hFμ
  have hsecond_of : (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P) =
      ENNReal.ofReal ((∫ s, g s ^ 2 ∂μ) + (∫ s, g s ∂μ) ^ 2) := by
    calc
      _ = ∫⁻ ω, (∫⁻ s, F s ∂ξ ω) ^ 2 ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hFξ] with ω hω
        rw [hω, ENNReal.ofReal_pow (hX0 ω)]
      _ = (∫⁻ s, F s ^ 2 ∂μ) + (∫⁻ s, F s ∂μ) ^ 2 := lintegral_sq_poisson hξ hFm
      _ = ENNReal.ofReal (∫ s, g s ^ 2 ∂μ) + ENNReal.ofReal (∫ s, g s ∂μ) ^ 2 := by
        rw [hFμsq, hFμ]
      _ = _ := by
        rw [← ENNReal.ofReal_pow (integral_nonneg hg0), ENNReal.ofReal_add
          (integral_nonneg fun s => sq_nonneg (g s)) (sq_nonneg _)]
  have hfin : (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P) < ∞ := by
    rw [hsecond_of]
    exact ENNReal.ofReal_lt_top
  have hMem : MemLp X 2 P := memLp_two_of_lintegral_ofReal_sq hX hfin
  have hIntX : Integrable X P := hMem.integrable one_le_two
  have hmean : (∫ ω, X ω ∂P) = ∫ s, g s ∂μ := by
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hX0) (integral_nonneg hg0)).1
    rw [ofReal_integral_eq_lintegral_ofReal hIntX (Filter.Eventually.of_forall hX0)]
    exact hfirst_of
  have hsecond : (∫ ω, X ω ^ 2 ∂P) = (∫ s, g s ^ 2 ∂μ) + (∫ s, g s ∂μ) ^ 2 := by
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ω => sq_nonneg (X ω))
      (add_nonneg (integral_nonneg fun s => sq_nonneg (g s)) (sq_nonneg _))).1
    rw [ofReal_integral_eq_lintegral_ofReal hMem.integrable_sq
      (Filter.Eventually.of_forall fun ω => sq_nonneg (X ω))]
    exact hsecond_of
  exact ⟨hMem, hmean, hsecond⟩

private lemma isElementaryAbsLE_pos {S : Type*} [MeasurableSpace S] [Bornology S]
    {f g : S → ℝ} (hg : IsElementaryAbsLE f g) :
    IsElementaryAbsLE f (fun s => max (g s) 0) := by
  obtain ⟨C, hC⟩ := hg.exists_abs_le
  have hle (s : S) : |max (g s) 0| ≤ |g s| := by
    by_cases hs : 0 ≤ g s
    · simp [max_eq_left hs]
    · simp [max_eq_right (le_of_not_ge hs)]
  refine ⟨hg.measurable.max measurable_const, ⟨C, fun s => (hle s).trans (hC s)⟩, ?_, ?_⟩
  · apply hg.isBounded_support.subset
    intro s hs
    simp only [Function.mem_support] at hs ⊢
    intro hgs
    exact hs (by simp [hgs])
  · exact fun s => (hle s).trans (hg.abs_le_abs s)

private lemma isElementaryAbsLE_neg {S : Type*} [MeasurableSpace S] [Bornology S]
    {f g : S → ℝ} (hg : IsElementaryAbsLE f g) :
    IsElementaryAbsLE f (fun s => max (-g s) 0) := by
  obtain ⟨C, hC⟩ := hg.exists_abs_le
  have hle (s : S) : |max (-g s) 0| ≤ |g s| := by
    by_cases hs : g s ≤ 0
    · simp [max_eq_left (neg_nonneg.mpr hs), abs_of_nonpos hs]
    · simp [max_eq_right (neg_nonpos.mpr (le_of_not_ge hs))]
  refine ⟨hg.measurable.neg.max measurable_const, ⟨C, fun s => (hle s).trans (hC s)⟩, ?_, ?_⟩
  · apply hg.isBounded_support.subset
    intro s hs
    simp only [Function.mem_support] at hs ⊢
    intro hgs
    exact hs (by simp [hgs])
  · exact fun s => (hle s).trans (hg.abs_le_abs s)

private lemma isElementaryAbsLE_abs {S : Type*} [MeasurableSpace S] [Bornology S]
    {f g : S → ℝ} (hg : IsElementaryAbsLE f g) : IsElementaryAbsLE f (fun s => |g s|) := by
  obtain ⟨C, hC⟩ := hg.exists_abs_le
  refine ⟨by simpa only [Real.norm_eq_abs] using hg.measurable.norm,
    ⟨C, fun s => by simpa using hC s⟩, ?_, ?_⟩
  · apply hg.isBounded_support.subset
    intro s hs
    simp only [Function.mem_support] at hs ⊢
    intro hgs
    exact hs (by simp [hgs])
  · exact fun s => by simpa using hg.abs_le_abs s

/-- For an elementary bound `g` of `f`, the compensated elementary integral of `g` is in `L²` and
its second moment is `∫ g² dμ`. -/
lemma integral_sq_compensated_elementary {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
    {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {f g : S → ℝ}
    (hξ : IsPoissonProcess ξ μ P) (hg : IsElementaryAbsLE f g) :
    MemLp (fun ω => (∫ s, g s ∂ξ ω) - ∫ s, g s ∂μ) 2 P ∧
      (∫ ω, ((∫ s, g s ∂ξ ω) - ∫ s, g s ∂μ) ^ 2 ∂P) = ∫ s, g s ^ 2 ∂μ := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  let gp : S → ℝ := fun s => max (g s) 0
  let gn : S → ℝ := fun s => max (-g s) 0
  let A : Ω → ℝ := fun ω => ∫ s, gp s ∂ξ ω
  let B : Ω → ℝ := fun ω => ∫ s, gn s ∂ξ ω
  let a : ℝ := ∫ s, gp s ∂μ
  let b : ℝ := ∫ s, gn s ∂μ
  have hgp : IsElementaryAbsLE f gp := isElementaryAbsLE_pos hg
  have hgn : IsElementaryAbsLE f gn := isElementaryAbsLE_neg hg
  have hp : MemLp A 2 P ∧ (∫ ω, A ω ∂P) = a ∧
      (∫ ω, A ω ^ 2 ∂P) = (∫ s, gp s ^ 2 ∂μ) + a ^ 2 := by
    simpa only [A, a, gp] using poisson_moments_elementary_nonneg hξ hgp
      (fun s => le_max_right _ _)
  have hn : MemLp B 2 P ∧ (∫ ω, B ω ∂P) = b ∧
      (∫ ω, B ω ^ 2 ∂P) = (∫ s, gn s ^ 2 ∂μ) + b ^ 2 := by
    simpa only [B, b, gn] using poisson_moments_elementary_nonneg hξ hgn
      (fun s => le_max_right _ _)
  have ha := poisson_moments_elementary_nonneg hξ (isElementaryAbsLE_abs hg)
    (fun s => abs_nonneg (g s))
  have hgpμ : Integrable gp μ := integrable_of_isElementaryAbsLE (μ := μ) ‹_› hgp
  have hgnμ : Integrable gn μ := integrable_of_isElementaryAbsLE (μ := μ) ‹_› hgn
  have hgpμsq : Integrable (fun s => gp s ^ 2) μ :=
    integrable_of_isElementaryAbsLE (μ := μ) ‹_› (isElementaryAbsLE_sq_self hgp)
  have hgnμsq : Integrable (fun s => gn s ^ 2) μ :=
    integrable_of_isElementaryAbsLE (μ := μ) ‹_› (isElementaryAbsLE_sq_self hgn)
  have hga (s : S) : gp s + gn s = |g s| := by
    by_cases hs : 0 ≤ g s
    · simp [gp, gn, max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), abs_of_nonneg hs]
    · have hs' : g s ≤ 0 := le_of_not_ge hs
      simp [gp, gn, max_eq_right hs', max_eq_left (neg_nonneg.mpr hs'), abs_of_nonpos hs']
  have hgsub (s : S) : gp s - gn s = g s := by
    by_cases hs : 0 ≤ g s
    · simp [gp, gn, max_eq_left hs, max_eq_right (neg_nonpos.mpr hs)]
    · have hs' : g s ≤ 0 := le_of_not_ge hs
      simp [gp, gn, max_eq_right hs', max_eq_left (neg_nonneg.mpr hs')]
  have hg_sq (s : S) : g s ^ 2 = gp s ^ 2 + gn s ^ 2 := by
    by_cases hs : 0 ≤ g s
    · simp [gp, gn, max_eq_left hs, max_eq_right (neg_nonpos.mpr hs)]
    · have hs' : g s ≤ 0 := le_of_not_ge hs
      simp [gp, gn, max_eq_right hs', max_eq_left (neg_nonneg.mpr hs'), sq]
  have hmean_g : (∫ s, g s ∂μ) = a - b := by
    calc
      _ = ∫ s, (gp s - gn s) ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun s => (hgsub s).symm)
      _ = _ := by rw [integral_sub hgpμ hgnμ]
  have hmean_abs : (∫ s, |g s| ∂μ) = a + b := by
    calc
      _ = ∫ s, (gp s + gn s) ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun s => (hga s).symm)
      _ = _ := by rw [integral_add hgpμ hgnμ]
  have hsq_g : (∫ s, g s ^ 2 ∂μ) = (∫ s, gp s ^ 2 ∂μ) + ∫ s, gn s ^ 2 ∂μ := by
    calc
      _ = ∫ s, (gp s ^ 2 + gn s ^ 2) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun s => by rw [hg_sq])
      _ = _ := integral_add hgpμsq hgnμsq
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have h0b : ∀ᵐ ω ∂P, ((0 : Measure S)).IsBoundedlyFinite := by
    filter_upwards [] with ω
    exact ⟨fun B _ => by simp⟩
  have hpinfo := aemeasurable_elementaryIntegral hξ.measurable measurable_const hξb h0b hgp
  have hninfo := aemeasurable_elementaryIntegral hξ.measurable measurable_const hξb h0b hgn
  have hpint : ∀ᵐ ω ∂P, Integrable gp (ξ ω) := hpinfo.2.mono fun ω hω => hω.1
  have hnint : ∀ᵐ ω ∂P, Integrable gn (ξ ω) := hninfo.2.mono fun ω hω => hω.1
  have hXeq : (fun ω => ∫ s, g s ∂ξ ω) =ᵐ[P] A - B := by
    filter_upwards [hpint, hnint] with ω hpω hnω
    change (∫ s, g s ∂ξ ω) = A ω - B ω
    calc
      _ = ∫ s, (gp s - gn s) ∂ξ ω := integral_congr_ae (Filter.Eventually.of_forall fun s => (hgsub s).symm)
      _ = _ := by rw [integral_sub hpω hnω]
  have habs_eq : (fun ω => ∫ s, |g s| ∂ξ ω) =ᵐ[P] A + B := by
    filter_upwards [hpint, hnint] with ω hpω hnω
    change (∫ s, |g s| ∂ξ ω) = A ω + B ω
    calc
      _ = ∫ s, (gp s + gn s) ∂ξ ω := integral_congr_ae (Filter.Eventually.of_forall fun s => (hga s).symm)
      _ = _ := by rw [integral_add hpω hnω]
  have hmeanAB : (∫ ω, A ω + B ω ∂P) = a + b := by
    rw [integral_add (hp.1.integrable one_le_two) (hn.1.integrable one_le_two), hp.2.1, hn.2.1]
  have hmeanSub : (∫ ω, (A - B) ω ∂P) = a - b := by
    change (∫ ω, A ω - B ω ∂P) = a - b
    rw [integral_sub (hp.1.integrable one_le_two) (hn.1.integrable one_le_two), hp.2.1, hn.2.1]
  have hsecondAB : (∫ ω, (A ω + B ω) ^ 2 ∂P) =
      (∫ s, (gp s + gn s) ^ 2 ∂μ) + (a + b) ^ 2 := by
    calc
      _ = ∫ ω, (∫ s, |g s| ∂ξ ω) ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [habs_eq] with ω hω
        simpa only [Pi.add_apply] using congrArg (fun x : ℝ => x ^ 2) hω.symm
      _ = (∫ s, |g s| ^ 2 ∂μ) + (∫ s, |g s| ∂μ) ^ 2 := ha.2.2
      _ = _ := by
        rw [hmean_abs]
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun s =>
          (congrArg (fun x : ℝ => x ^ 2) (hga s)).symm)
  have hcov : cov[A, B; P] = 0 := by
    have hv := variance_add hp.1 hn.1
    rw [variance_eq_sub hp.1, variance_eq_sub hn.1, variance_eq_sub (hp.1.add hn.1)] at hv
    simp only [Pi.add_apply, Pi.pow_apply] at hv
    rw [hmeanAB, hsecondAB, hp.2.1, hp.2.2, hn.2.1, hn.2.2] at hv
    have hsq : (∫ s, (gp s + gn s) ^ 2 ∂μ) =
        (∫ s, gp s ^ 2 ∂μ) + (∫ s, gn s ^ 2 ∂μ) := by
      calc
        _ = ∫ s, |g s| ^ 2 ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun s =>
          congrArg (fun x : ℝ => x ^ 2) (hga s))
        _ = (∫ s, g s ^ 2 ∂μ) := integral_congr_ae (Filter.Eventually.of_forall fun s => sq_abs (g s))
        _ = _ := hsq_g
    rw [hsq] at hv
    nlinarith
  have hvar : variance (A - B) P = ∫ s, g s ^ 2 ∂μ := by
    have hv := variance_sub hp.1 hn.1
    rw [variance_eq_sub hp.1, variance_eq_sub hn.1, hcov, hp.2.1, hn.2.1] at hv
    simp only [Pi.pow_apply] at hv
    rw [hp.2.2, hn.2.2] at hv
    rw [hsq_g]
    nlinarith
  have hcenter := variance_eq_integral (hp.1.sub hn.1).aemeasurable
  rw [hmeanSub] at hcenter
  have htargetMem : MemLp (fun ω => (∫ s, g s ∂ξ ω) - ∫ s, g s ∂μ) 2 P := by
    apply ((hp.1.sub hn.1).sub (memLp_const (a - b))).ae_eq
    filter_upwards [hXeq] with ω hω
    change (A ω - B ω) - (a - b) = (∫ s, g s ∂ξ ω) - ∫ s, g s ∂μ
    rw [hω, hmean_g]
    rfl
  refine ⟨htargetMem, ?_⟩
  calc
    _ = ∫ ω, ((A - B) ω - (a - b)) ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards [hXeq] with ω hω
      rw [hmean_g]
      rw [hω]
    _ = variance (A - B) P := hcenter.symm
    _ = _ := hvar

/-- For an elementary bound `g` of `f`, the symmetrized elementary integral of `g` is in `L²` and
its second moment is at most `4 ∫ g² dμ`. -/
lemma integral_sq_symmetrized_elementary_le {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
    {ξ ξ' : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {f g : S → ℝ}
    (hξ : IsPoissonProcess ξ μ P) (hξ' : IsPoissonProcess ξ' μ P)
    (hg : IsElementaryAbsLE f g) :
    MemLp (elementaryIntegral ξ ξ' g) 2 P ∧
      (∫ ω, (elementaryIntegral ξ ξ' g ω) ^ 2 ∂P) ≤ 4 * ∫ s, g s ^ 2 ∂μ := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  let X : Ω → ℝ := fun ω => (∫ s, g s ∂ξ ω) - ∫ s, g s ∂μ
  let Y : Ω → ℝ := fun ω => (∫ s, g s ∂ξ' ω) - ∫ s, g s ∂μ
  have hX := integral_sq_compensated_elementary hξ hg
  have hY := integral_sq_compensated_elementary hξ' hg
  have hmem : MemLp (elementaryIntegral ξ ξ' g) 2 P := by
    apply (hX.1.sub hY.1).ae_eq
    filter_upwards [] with ω
    dsimp [X, Y, elementaryIntegral]
    ring
  refine ⟨hmem, ?_⟩
  have hleft : (fun ω => (elementaryIntegral ξ ξ' g ω) ^ 2) =
      fun ω => (X ω - Y ω) ^ 2 := by
    funext ω
    dsimp [X, Y, elementaryIntegral]
    ring
  rw [hleft]
  calc
    _ ≤ ∫ ω, (2 * X ω ^ 2 + 2 * Y ω ^ 2) ∂P := by
      apply integral_mono (hX.1.sub hY.1).integrable_sq
        ((hX.1.integrable_sq.const_mul 2).add (hY.1.integrable_sq.const_mul 2))
      intro ω
      change (X ω - Y ω) ^ 2 ≤ 2 * X ω ^ 2 + 2 * Y ω ^ 2
      nlinarith [sq_nonneg (X ω + Y ω)]
    _ = 2 * (∫ ω, X ω ^ 2 ∂P) + 2 * ∫ ω, Y ω ^ 2 ∂P := by
      rw [integral_add (hX.1.integrable_sq.const_mul 2) (hY.1.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ = 4 * ∫ s, g s ^ 2 ∂μ := by
      dsimp [X, Y]
      rw [hX.2, hY.2]
      ring

/-- The Laplace transform of the elementary integral of `g` against a Poisson process is the
exponential of the intensity integral of `e^{i r g} - 1`. -/
lemma integral_cexp_poisson_elementary {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] {P : Measure Ω} {ξ : Ω → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] {f g : S → ℝ} (hξ : IsPoissonProcess ξ μ P)
    (hg : IsElementaryAbsLE f g) (r : ℝ) :
    (∫ ω, cexp ((r * (∫ s, g s ∂ξ ω) : ℝ) * Complex.I) ∂P) =
      cexp (∫ s, (cexp ((r * g s : ℝ) * Complex.I) - 1) ∂μ) := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  let A : Set S := Function.support g
  let F : S → EuclideanSpace ℝ (Fin 1) := fun s => toEuclideanOne (g s)
  let u : EuclideanSpace ℝ (Fin 1) := toEuclideanOne r
  have hA : MeasurableSet A := measurableSet_support hg.measurable
  have hμbf : μ.IsBoundedlyFinite := ‹_›
  have hμA : μ A ≠ ∞ := (hμbf.measure_lt_top_of_isBounded hg.isBounded_support).ne
  have hFm : Measurable F := by
    apply Measurable.comp _ hg.measurable
    exact (Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ))
      (continuous_single (A := fun _ : Fin 1 => ℝ) 0)).measurable
  have h := Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson hξ hA hμA hFm u
  have hset (ν : Measure S) : (∫ s in A, g s ∂ν) = ∫ s, g s ∂ν := by
    rw [← integral_indicator hA, Set.indicator_eq_self.2 (Set.Subset.refl _)]
  have hleft : (fun ω => cexp ((r * (∫ s, g s ∂ξ ω) : ℝ) * Complex.I)) =ᵐ[P]
      fun ω => cexp (inner ℝ u (∫ s in A, F s ∂ξ ω) * Complex.I) := by
    filter_upwards [h.2.1] with ω hω
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm
      (μ := (ξ ω).restrict A) (φ := F) hω
    have hvec : (∫ s in A, F s ∂ξ ω) = toEuclideanOne (∫ s in A, g s ∂ξ ω) := by
      ext i
      fin_cases i
      simpa [F, toEuclideanOne] using hp.symm
    rw [hvec, hset]
    simp [u, toEuclideanOne, EuclideanSpace.inner_single_left]
  have hright : (∫ s in A, (cexp (inner ℝ u (F s) * Complex.I) - 1) ∂μ) =
      ∫ s, (cexp ((r * g s : ℝ) * Complex.I) - 1) ∂μ := by
    rw [← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [] with s
    by_cases hs : s ∈ A
    · simp only [Set.indicator_of_mem hs]
      simp [u, F, toEuclideanOne, EuclideanSpace.inner_single_left]
    · have hgs : g s = 0 := by
        by_contra hne
        exact hs hne
      simp [Set.indicator_of_notMem hs, u, F, toEuclideanOne, hgs,
        EuclideanSpace.inner_single_left]
  calc
    _ = ∫ ω, cexp (inner ℝ u (∫ s in A, F s ∂ξ ω) * Complex.I) ∂P :=
      integral_congr_ae hleft
    _ = cexp (∫ s in A, (cexp (inner ℝ u (F s) * Complex.I) - 1) ∂μ) := h.2.2
    _ = _ := by rw [hright]

end Kallenberg.Internal.PointProcesses
