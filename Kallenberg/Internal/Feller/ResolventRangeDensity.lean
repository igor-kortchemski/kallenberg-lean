/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.ResolventEquation
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

/-! # Auxiliary results

[kallenberg2021], 17.4 (i) and (ii): contraction, injectivity, density of the range.

Lemmas for the proofs of the statements of `Kallenberg.Feller.Generator`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty CompactlySupported Pointwise

universe u

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

private lemma norm_fellerResolvent_le (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) :
    ‖fellerResolvent T lam‖ ≤ lam⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le)
  intro f
  rw [(fellerResolvent_eq_integral hT hlam f).2]
  calc
    ‖∫ t : ℝ≥0, Real.exp (-lam * t) • T t f ∂lebesgueNNReal‖ ≤
        ∫ t : ℝ≥0, ‖f‖ * Real.exp (-lam * t) ∂lebesgueNNReal := by
      apply norm_integral_le_of_norm_le ((integrable_exp_weight hlam).const_mul ‖f‖)
      filter_upwards with t
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (norm_semigroup_le hT f t) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
    _ = lam⁻¹ * ‖f‖ := by rw [integral_const_mul, integral_exp_weight hlam, mul_comm]

private lemma norm_smul_fellerResolvent_le (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) :
    ‖lam • fellerResolvent T lam‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
  calc
    lam * ‖fellerResolvent T lam‖ ≤ lam * lam⁻¹ :=
      mul_le_mul_of_nonneg_left (norm_fellerResolvent_le hT hlam) hlam.le
    _ = 1 := mul_inv_cancel₀ hlam.ne'

private lemma smul_fellerResolvent_nonneg (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (f : C₀(S, ℝ)) (hf : ∀ x, 0 ≤ f x) (x : S) : 0 ≤ (lam • fellerResolvent T lam) f x := by
  change 0 ≤ lam * fellerResolvent T lam f x
  rw [(fellerResolvent_apply hT hlam f x).2.2]
  apply mul_nonneg hlam.le
  apply integral_nonneg
  intro t
  exact mul_nonneg (Real.exp_pos _).le (hT.nonneg t f hf x)

private lemma fellerResolvent_eq_apply_add (hT : IsFellerSemigroup T) {lam nu : ℝ}
    (hlam : 0 < lam) (hnu : 0 < nu) (f : C₀(S, ℝ)) :
    fellerResolvent T lam f = fellerResolvent T nu (f + (nu - lam) • fellerResolvent T lam f) := by
  have hsub := congrArg (fun L : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) ↦ L f)
    (fellerResolvent_sub hT hlam hnu).1
  have hcomm := congrArg (fun L : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) ↦ L f)
    (fellerResolvent_sub hT hlam hnu).2.1
  change fellerResolvent T lam f - fellerResolvent T nu f =
    (nu - lam) • fellerResolvent T lam (fellerResolvent T nu f) at hsub
  change fellerResolvent T lam (fellerResolvent T nu f) =
    fellerResolvent T nu (fellerResolvent T lam f) at hcomm
  rw [map_add, map_smul, ← hcomm, ← hsub]
  abel

private lemma range_fellerResolvent_eq (hT : IsFellerSemigroup T) {lam nu : ℝ}
    (hlam : 0 < lam) (hnu : 0 < nu) :
    Set.range (fellerResolvent T lam) = Set.range (fellerResolvent T nu) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨f, rfl⟩
    exact ⟨f + (nu - lam) • fellerResolvent T lam f, (fellerResolvent_eq_apply_add hT hlam hnu f).symm⟩
  · rintro _ ⟨f, rfl⟩
    exact ⟨f + (lam - nu) • fellerResolvent T nu f, (fellerResolvent_eq_apply_add hT hnu hlam f).symm⟩

private lemma tendsto_smul_fellerResolvent_on_range (hT : IsFellerSemigroup T)
    {f : C₀(S, ℝ)} (hf : f ∈ Set.range (fellerResolvent T 1)) :
    Tendsto (fun lam : ℝ ↦ lam • fellerResolvent T lam f) atTop (𝓝 f) := by
  obtain ⟨g, rfl⟩ := hf
  have hid (lam : ℝ) (hlam : 0 < lam) :
      lam • fellerResolvent T lam (fellerResolvent T 1 g) - fellerResolvent T 1 g =
        fellerResolvent T lam (fellerResolvent T 1 g - g) := by
    have hsub := congrArg (fun L : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) ↦ L g)
      (fellerResolvent_sub hT hlam zero_lt_one).1
    change fellerResolvent T lam g - fellerResolvent T 1 g =
      (1 - lam) • fellerResolvent T lam (fellerResolvent T 1 g) at hsub
    rw [map_sub]
    have hcomm := congrArg (fun L : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) ↦ L g)
      (fellerResolvent_sub hT hlam zero_lt_one).2.1
    change fellerResolvent T lam (fellerResolvent T 1 g) =
      fellerResolvent T 1 (fellerResolvent T lam g) at hcomm
    have hsub' := eq_add_of_sub_eq hsub
    rw [hsub']
    simp only [sub_smul, one_smul]
    abel
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _
    (by simpa using tendsto_inv_atTop_zero.mul_const (‖fellerResolvent T 1 g‖ + ‖g‖))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [hid lam hlam]
  calc
    ‖fellerResolvent T lam (fellerResolvent T 1 g - g)‖ ≤
        lam⁻¹ * ‖fellerResolvent T 1 g - g‖ :=
      (fellerResolvent T lam).le_of_opNorm_le (norm_fellerResolvent_le hT hlam) _
    _ ≤ lam⁻¹ * (‖fellerResolvent T 1 g‖ + ‖g‖) := by
      gcongr
      exact norm_sub_le _ _

private lemma integrable_scaled_exp {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun t : ℝ≥0 ↦ lam * Real.exp (-lam * t)) lebesgueNNReal :=
  (integrable_exp_weight hlam).const_mul lam

private lemma integral_scaled_exp {lam : ℝ} (hlam : 0 < lam) :
    (∫ t : ℝ≥0, lam * Real.exp (-lam * t) ∂lebesgueNNReal) = 1 := by
  rw [integral_const_mul, integral_exp_weight hlam, mul_inv_cancel₀ hlam.ne']

private lemma smul_fellerResolvent_apply_sub (hT : IsFellerSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) (f : C₀(S, ℝ)) (x : S) :
    (lam • fellerResolvent T lam) f x - f x =
      ∫ t : ℝ≥0, lam * Real.exp (-lam * t) * (T t f x - f x) ∂lebesgueNNReal := by
  have h₁ := integrable_weighted_semigroup_apply hT hlam f x
  have h₀ : Integrable (fun t : ℝ≥0 ↦ Real.exp (-lam * t) * f x) lebesgueNNReal :=
    (integrable_exp_weight hlam).mul_const (f x)
  change lam * fellerResolvent T lam f x - f x = _
  rw [(fellerResolvent_apply hT hlam f x).2.2]
  rw [show (fun t : ℝ≥0 ↦ lam * Real.exp (-lam * t) * (T t f x - f x)) =
      fun (t : ℝ≥0) ↦ lam * (Real.exp (-lam * t) * T t f x - Real.exp (-lam * t) * f x) by
    funext (t : ℝ≥0); ring]
  rw [integral_const_mul, integral_sub h₁ h₀, integral_mul_const, integral_exp_weight hlam,
    mul_sub, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]

private lemma dist_smul_fellerResolvent_apply_le (hT : IsFellerSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) (f : C₀(S, ℝ)) (x : S) {ε δ : ℝ} (hε : 0 < ε)
    (hnear : ∀ t : ℝ≥0, dist t 0 < δ → dist (T t f x) (f x) < ε) :
    dist ((lam • fellerResolvent T lam) f x) (f x) ≤
      ε + 4 * ‖f‖ * Real.exp (-lam * δ / 2) := by
  let C : ℝ := 4 * ‖f‖ * Real.exp (-lam * δ / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmajor : Integrable (fun t : ℝ≥0 ↦
      ε * (lam * Real.exp (-lam * t)) +
        C * ((lam / 2) * Real.exp (-(lam / 2) * t))) lebesgueNNReal :=
    ((integrable_scaled_exp hlam).const_mul ε).add
      ((integrable_scaled_exp (half_pos hlam)).const_mul C)
  rw [dist_eq_norm, smul_fellerResolvent_apply_sub hT hlam]
  calc
    ‖∫ t : ℝ≥0, lam * Real.exp (-lam * t) * (T t f x - f x) ∂lebesgueNNReal‖ ≤
        ∫ t : ℝ≥0, ε * (lam * Real.exp (-lam * t)) +
          C * ((lam / 2) * Real.exp (-(lam / 2) * t)) ∂lebesgueNNReal := by
      apply norm_integral_le_of_norm_le hmajor
      filter_upwards with t
      have hweight : 0 ≤ lam * Real.exp (-lam * (t : ℝ)) := by positivity
      have hweight₂ : 0 ≤ (lam / 2) * Real.exp (-(lam / 2) * (t : ℝ)) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hlam (Real.exp_pos _))]
      by_cases ht : dist t 0 < δ
      · calc
          lam * Real.exp (-lam * (t : ℝ)) * |T t f x - f x| ≤
              lam * Real.exp (-lam * (t : ℝ)) * ε := by
            apply mul_le_mul_of_nonneg_left _ hweight
            simpa only [Real.dist_eq] using (hnear t ht).le
          _ = ε * (lam * Real.exp (-lam * (t : ℝ))) := mul_comm _ _
          _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hC hweight₂)
      · have ht' : δ ≤ (t : ℝ) := by
          have := le_of_not_gt ht
          simpa only [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg] using this
        have hexp : Real.exp (-lam * (t : ℝ)) ≤
            Real.exp (-lam * δ / 2) * Real.exp (-(lam / 2) * (t : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg hlam.le (sub_nonneg.mpr ht')]
        have hw : lam * Real.exp (-lam * (t : ℝ)) ≤
            2 * Real.exp (-lam * δ / 2) * ((lam / 2) * Real.exp (-(lam / 2) * (t : ℝ))) := by
          calc
            lam * Real.exp (-lam * (t : ℝ)) ≤ lam *
                (Real.exp (-lam * δ / 2) * Real.exp (-(lam / 2) * (t : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp hlam.le
            _ = _ := by ring
        have hdiff : |T t f x - f x| ≤ 2 * ‖f‖ := by
          calc
            |T t f x - f x| ≤ |T t f x| + |f x| := abs_sub _ _
            _ ≤ ‖f‖ + ‖f‖ := add_le_add (abs_semigroup_apply_le hT f t x)
              (f.toBCF.norm_coe_le_norm x)
            _ = 2 * ‖f‖ := by ring
        calc
          lam * Real.exp (-lam * (t : ℝ)) * |T t f x - f x| ≤
              lam * Real.exp (-lam * (t : ℝ)) * (2 * ‖f‖) :=
            mul_le_mul_of_nonneg_left hdiff hweight
          _ ≤ (2 * Real.exp (-lam * δ / 2) *
              ((lam / 2) * Real.exp (-(lam / 2) * (t : ℝ)))) * (2 * ‖f‖) :=
            mul_le_mul_of_nonneg_right hw (by positivity)
          _ = C * ((lam / 2) * Real.exp (-(lam / 2) * (t : ℝ))) := by dsimp [C]; ring
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hε.le hweight)
    _ = ε + C := by
      rw [integral_add ((integrable_scaled_exp hlam).const_mul ε)
        ((integrable_scaled_exp (half_pos hlam)).const_mul C)]
      simp only [integral_const_mul, integral_scaled_exp hlam,
        integral_scaled_exp (half_pos hlam), mul_one]
    _ = ε + 4 * ‖f‖ * Real.exp (-lam * δ / 2) := rfl

private lemma tendsto_smul_fellerResolvent_apply (hT : IsFellerSemigroup T)
    (f : C₀(S, ℝ)) (x : S) :
    Tendsto (fun lam : ℝ ↦ (lam • fellerResolvent T lam) f x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := (Metric.tendsto_nhds_nhds.1 (hT.tendsto_zero f x))
    (ε / 2) (half_pos hε)
  have hlin : Tendsto (fun lam : ℝ ↦ lam * (δ / 2)) atTop atTop :=
    tendsto_id.atTop_mul_const (half_pos hδ)
  have hexp : Tendsto (fun lam : ℝ ↦ Real.exp (-lam * δ / 2)) atTop (𝓝 0) := by
    apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr'
    filter_upwards with lam
    simp only [Function.comp_apply]
    congr 1
    ring
  have hbound : Tendsto (fun lam : ℝ ↦
      ε / 2 + 4 * ‖f‖ * Real.exp (-lam * δ / 2)) atTop (𝓝 (ε / 2)) := by
    convert tendsto_const_nhds.add (tendsto_const_nhds.mul hexp) using 1; simp
  have hevent : ∀ᶠ lam : ℝ in atTop, ε / 2 + 4 * ‖f‖ * Real.exp (-lam * δ / 2) < ε :=
    hbound.eventually (gt_mem_nhds (by linarith))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hevent] with lam hlam hlamε
  exact (dist_smul_fellerResolvent_apply_le hT hlam f x (half_pos hε) hnear).trans_lt hlamε

private lemma smul_fellerResolvent_injective (hT : IsFellerSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) : Function.Injective (lam • fellerResolvent T lam) := by
  intro f g hfg
  rw [← sub_eq_zero]
  let d := f - g
  have hd : fellerResolvent T lam d = 0 := by
    change lam • fellerResolvent T lam f = lam • fellerResolvent T lam g at hfg
    have h := congrArg (fun y : C₀(S, ℝ) ↦ lam⁻¹ • y) hfg
    simp only [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul] at h
    dsimp [d]
    rw [map_sub, h, sub_self]
  have hzero (nu : ℝ) (hnu : 0 < nu) : fellerResolvent T nu d = 0 := by
    have hsub := congrArg (fun L : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) ↦ L d)
      (fellerResolvent_sub hT hlam hnu).1
    have hcomm := congrArg (fun L : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) ↦ L d)
      (fellerResolvent_sub hT hlam hnu).2.1
    change fellerResolvent T lam d - fellerResolvent T nu d =
      (nu - lam) • fellerResolvent T lam (fellerResolvent T nu d) at hsub
    change fellerResolvent T lam (fellerResolvent T nu d) =
      fellerResolvent T nu (fellerResolvent T lam d) at hcomm
    rw [hcomm, hd, map_zero, smul_zero, zero_sub, neg_eq_zero] at hsub
    exact hsub
  ext x
  have hlim := tendsto_smul_fellerResolvent_apply hT d x
  have hzero_lim : Tendsto (fun nu : ℝ ↦ (nu • fellerResolvent T nu) d x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with nu hnu
    change 0 = nu * fellerResolvent T nu d x
    rw [hzero nu hnu]
    simp
  exact tendsto_nhds_unique hlim hzero_lim

section FunctionalVariation

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private noncomputable def functionalVariationSet (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C_c(K, ℝ≥0)) : Set ℝ :=
  {r : ℝ | ∃ g : C(K, ℝ), (∀ x, |g x| ≤ (f x : ℝ)) ∧ r = φ g}

omit [CompactSpace K] in
private lemma functionalVariationSet_nonempty (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C_c(K, ℝ≥0)) :
    (functionalVariationSet φ f).Nonempty := by
  refine ⟨0, 0, by simp, (map_zero φ).symm⟩

private lemma functionalVariationSet_bddAbove (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C_c(K, ℝ≥0)) :
    BddAbove (functionalVariationSet φ f) := by
  refine ⟨‖φ‖ * ‖f.toReal.toContinuousMap‖, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  calc
    φ g ≤ |φ g| := le_abs_self _
    _ = ‖φ g‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ‖ * ‖g‖ := φ.le_opNorm g
    _ ≤ ‖φ‖ * ‖f.toReal.toContinuousMap‖ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg φ)
      apply (ContinuousMap.norm_le g (norm_nonneg _)).2
      intro x
      rw [Real.norm_eq_abs]
      exact (hg x).trans (by simpa using f.toReal.toContinuousMap.norm_coe_le_norm x)

omit [CompactSpace K] in
private lemma functionalVariationSet_zero_mem (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C_c(K, ℝ≥0)) :
    (0 : ℝ) ∈ functionalVariationSet φ f := by
  refine ⟨0, by simp, (map_zero φ).symm⟩

private lemma functionalVariationSet_sup_nonneg (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C_c(K, ℝ≥0)) :
    0 ≤ sSup (functionalVariationSet φ f) :=
  le_csSup (functionalVariationSet_bddAbove φ f) (functionalVariationSet_zero_mem φ f)

private noncomputable def functionalVariation (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C_c(K, ℝ≥0)) : ℝ≥0 :=
  Real.toNNReal (sSup (functionalVariationSet φ f))

private lemma coe_functionalVariation (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C_c(K, ℝ≥0)) :
    (functionalVariation φ f : ℝ) = sSup (functionalVariationSet φ f) :=
  Real.coe_toNNReal _ (functionalVariationSet_sup_nonneg φ f)

omit [CompactSpace K] in
private lemma functionalVariation_zero (φ : C(K, ℝ) →L[ℝ] ℝ) : functionalVariation φ 0 = 0 := by
  have hset : functionalVariationSet φ 0 = {0} := by
    ext r
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hg0 : g = 0 := by
        ext x
        exact abs_eq_zero.mp (le_antisymm (by simpa using hg x) (abs_nonneg _))
      simp [hg0]
    · intro hr
      rw [Set.mem_singleton_iff] at hr
      rw [hr]
      exact functionalVariationSet_zero_mem φ 0
  simp [functionalVariation, hset]

private lemma functionalVariation_add (φ : C(K, ℝ) →L[ℝ] ℝ) (f₁ f₂ : C_c(K, ℝ≥0)) :
    functionalVariation φ (f₁ + f₂) = functionalVariation φ f₁ + functionalVariation φ f₂ := by
  apply NNReal.eq
  simp only [coe_functionalVariation, NNReal.coe_add]
  apply le_antisymm
  · apply csSup_le (functionalVariationSet_nonempty φ (f₁ + f₂))
    rintro r ⟨g, hg, rfl⟩
    let a : C(K, ℝ) := f₁.toReal.toContinuousMap
    let g₁ : C(K, ℝ) := (-a) ⊔ (g ⊓ a)
    let g₂ : C(K, ℝ) := g - g₁
    have hg₁ (x : K) : |g₁ x| ≤ (f₁ x : ℝ) := by
      rw [abs_le]
      dsimp [g₁, a]
      simp only [CompactlySupportedContinuousMap.toReal_apply]
      constructor <;> rw [max_def, min_def] <;> split_ifs <;> simp_all
    have hg₂ (x : K) : |g₂ x| ≤ (f₂ x : ℝ) := by
      rw [abs_le]
      have hbound := abs_le.mp (hg x)
      dsimp [g₂, g₁, a]
      simp only [CompactlySupportedContinuousMap.toReal_apply,
        CompactlySupportedContinuousMap.coe_add, Pi.add_apply, NNReal.coe_add] at hbound ⊢
      constructor <;> rw [max_def, min_def] <;> split_ifs <;> simp_all <;> linarith
    have hgg : g = g₁ + g₂ := by
      ext x
      dsimp [g₂]
      simp
    rw [hgg, map_add]
    exact add_le_add
      (le_csSup (functionalVariationSet_bddAbove φ f₁) ⟨g₁, hg₁, rfl⟩)
      (le_csSup (functionalVariationSet_bddAbove φ f₂) ⟨g₂, hg₂, rfl⟩)
  · rw [← csSup_add (functionalVariationSet_nonempty φ f₁) (functionalVariationSet_bddAbove φ f₁)
      (functionalVariationSet_nonempty φ f₂) (functionalVariationSet_bddAbove φ f₂)]
    apply csSup_le_csSup (s := functionalVariationSet φ f₁ + functionalVariationSet φ f₂)
      (t := functionalVariationSet φ (f₁ + f₂)) (functionalVariationSet_bddAbove φ (f₁ + f₂))
      ((functionalVariationSet_nonempty φ f₁).add (functionalVariationSet_nonempty φ f₂))
    apply Set.image2_subset_iff.2
    intro a ha b hb
    rcases ha with ⟨g₁, hg₁, rfl⟩
    rcases hb with ⟨g₂, hg₂, rfl⟩
    refine ⟨g₁ + g₂, ?_, (map_add φ g₁ g₂).symm⟩
    intro x
    calc
      |(g₁ + g₂) x| = |g₁ x + g₂ x| := rfl
      _ ≤ |g₁ x| + |g₂ x| := abs_add_le _ _
      _ ≤ (f₁ x : ℝ) + (f₂ x : ℝ) := add_le_add (hg₁ x) (hg₂ x)
      _ = ((f₁ + f₂) x : ℝ) := by simp

private lemma functionalVariation_smul (φ : C(K, ℝ) →L[ℝ] ℝ) (a : ℝ≥0) (f : C_c(K, ℝ≥0)) :
    functionalVariation φ (a • f) = a * functionalVariation φ f := by
  rcases eq_or_ne a 0 with rfl | ha₀
  · simp [functionalVariation_zero]
  have ha : 0 < (a : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ha₀)
  have hset : functionalVariationSet φ (a • f) =
      (fun r : ℝ ↦ (a : ℝ) * r) '' functionalVariationSet φ f := by
    ext r
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨φ ((a : ℝ)⁻¹ • g), ⟨(a : ℝ)⁻¹ • g, ?_, rfl⟩, ?_⟩
      · intro x
        change |(a : ℝ)⁻¹ * g x| ≤ (f x : ℝ)
        rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]
        calc
          (a : ℝ)⁻¹ * |g x| ≤ (a : ℝ)⁻¹ * ((a : ℝ) * (f x : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
            simpa [NNReal.smul_def] using hg x
          _ = (f x : ℝ) := by field_simp
      · simp [map_smul, smul_eq_mul, ha.ne']
    · rintro ⟨r, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨(a : ℝ) • g, ?_, by simp [map_smul, smul_eq_mul]⟩
      intro x
      change |(a : ℝ) * g x| ≤ ((a • f) x : ℝ)
      rw [abs_mul, abs_of_pos ha]
      simpa [NNReal.smul_def] using mul_le_mul_of_nonneg_left (hg x) ha.le
  apply NNReal.eq
  simp only [coe_functionalVariation, NNReal.coe_mul]
  rw [hset]
  exact ((OrderIso.mulLeft₀ (a : ℝ) ha).map_csSup'
    (functionalVariationSet_nonempty φ f) (functionalVariationSet_bddAbove φ f)).symm

private noncomputable def functionalVariationLinearMap (φ : C(K, ℝ) →L[ℝ] ℝ) :
    C_c(K, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun := functionalVariation φ
  map_add' := functionalVariation_add φ
  map_smul' := functionalVariation_smul φ

end FunctionalVariation

/-- Every bounded real functional on continuous functions on a compact space is dominated by
integration against a finite Borel measure. -/
theorem exists_finiteMeasure_abs_le {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] (φ : C(K, ℝ) →L[ℝ] ℝ) :
    ∃ m : Measure K, IsFiniteMeasure m ∧ ∀ g : C(K, ℝ), |φ g| ≤ ∫ x, |g x| ∂m := by
  let Λ := functionalVariationLinearMap φ
  let m := NNRealRMK.rieszMeasure Λ
  let _ : IsFiniteMeasure m := by dsimp [m]; infer_instance
  refine ⟨m, inferInstance, fun g ↦ ?_⟩
  let gc : C_c(K, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv g
  let f : C_c(K, ℝ≥0) := gc.nnrealPart + (-gc).nnrealPart
  have hf (x : K) : (f x : ℝ) = |g x| := by
    change ((Real.toNNReal (g x) + Real.toNNReal (-g x) : ℝ≥0) : ℝ) = |g x|
    rw [NNReal.coe_add, Real.coe_toNNReal', Real.coe_toNNReal']
    rcases le_total 0 (g x) with hx | hx
    · rw [abs_of_nonneg hx]
      simp [hx]
    · rw [abs_of_nonpos hx]
      simp [hx, neg_nonneg.mpr hx]
  have hφg : |φ g| ≤ sSup (functionalVariationSet φ f) := by
    rw [abs_le]
    constructor
    · have hmem : φ (-g) ∈ functionalVariationSet φ f := by
        refine ⟨-g, ?_, rfl⟩
        intro x
        simpa only [ContinuousMap.neg_apply, abs_neg, hf] using (le_refl |g x|)
      have hle := le_csSup (functionalVariationSet_bddAbove φ f) hmem
      rw [map_neg] at hle
      linarith
    · exact le_csSup (functionalVariationSet_bddAbove φ f)
        ⟨g, fun x ↦ (hf x).ge, rfl⟩
  rw [← coe_functionalVariation φ f] at hφg
  calc
    |φ g| ≤ (functionalVariation φ f : ℝ) := hφg
    _ = ∫ x, (f x : ℝ) ∂m := (NNRealRMK.integral_rieszMeasure Λ f).symm
    _ = ∫ x, |g x| ∂m := by apply integral_congr_ae; filter_upwards with x; exact hf x

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
private lemma toZeroAtInfty_toOnePoint (f : C₀(S, ℝ)) :
    f.toOnePoint.toZeroAtInfty = f := by
  ext x
  simp

private lemma norm_nat_smul_fellerResolvent_sub_le (hT : IsFellerSemigroup T)
    (v : C₀(S, ℝ)) (n : ℕ) :
    ‖((n : ℝ) • fellerResolvent T (n : ℝ)) v - v‖ ≤ 2 * ‖v‖ := by
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, zero_smul, zero_apply, zero_sub, norm_neg]
    linarith [norm_nonneg v]
  · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    calc
      ‖((n : ℝ) • fellerResolvent T (n : ℝ)) v - v‖ ≤
          ‖((n : ℝ) • fellerResolvent T (n : ℝ)) v‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ 1 * ‖v‖ + ‖v‖ := by
        gcongr
        exact ((n : ℝ) • fellerResolvent T (n : ℝ)).le_of_opNorm_le
          (norm_smul_fellerResolvent_le hT hnpos) v
      _ = 2 * ‖v‖ := by ring

private lemma dense_range_fellerResolvent_one (hT : IsFellerSemigroup T) :
    Dense (Set.range (fellerResolvent T 1)) := by
  let V : Submodule ℝ C₀(S, ℝ) := LinearMap.range (fellerResolvent T 1).toLinearMap
  change Dense (V : Set C₀(S, ℝ))
  rw [dense_iff_closure_eq]
  by_contra hcl
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem _).mp hcl
  obtain ⟨χ, u, hvu, hbound⟩ := geometric_hahn_banach_point_closed
    V.convex.closure isClosed_closure hv
  have hχ (w : C₀(S, ℝ)) (hw : w ∈ V) : χ w = 0 := by
    by_contra hw₀
    let r : ℝ := (u - 1) / χ w
    have hrw : r • w ∈ V := V.smul_mem r hw
    have hlt := hbound (r • w) (subset_closure hrw)
    have heq : χ (r • w) = u - 1 := by
      simp only [ContinuousLinearMap.map_smul, smul_eq_mul]
      dsimp [r]
      field_simp
    linarith
  let ψ : C₀(S, ℝ) →L[ℝ] ℝ := -χ
  have hψ (w : C₀(S, ℝ)) (hw : w ∈ V) : ψ w = 0 := by
    dsimp [ψ]
    rw [neg_apply, hχ w hw, neg_zero]
  have hψv : 0 < ψ v := by
    have hvu' := hvu.trans (hbound 0 (subset_closure V.zero_mem))
    simp only [map_zero] at hvu'
    dsimp [ψ]
    simp only [neg_apply]
    linarith
  let φ : C(OnePoint S, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    (ψ.toLinearMap.comp (ContinuousMap.toZeroAtInftyLinearMap S ℝ ℝ)) (2 * ‖ψ‖) fun g ↦ by
      calc
        ‖ψ g.toZeroAtInfty‖ ≤ ‖ψ‖ * ‖g.toZeroAtInfty‖ := ψ.le_opNorm _
        _ ≤ ‖ψ‖ * (2 * ‖g‖) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg ψ)
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          apply (BoundedContinuousFunction.norm_le (by positivity)).2
          intro x
          change |g x - g OnePoint.infty| ≤ 2 * ‖g‖
          calc
            |g x - g OnePoint.infty| ≤ |g x| + |g OnePoint.infty| := abs_sub _ _
            _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm x) (g.norm_coe_le_norm OnePoint.infty)
            _ = 2 * ‖g‖ := by ring
        _ = 2 * ‖ψ‖ * ‖g‖ := by ring
  let _ : SecondCountableTopology (OnePoint S) :=
    Internal.Measure.secondCountableTopology_onePoint S
  borelize (OnePoint S)
  obtain ⟨m, hm, hmeasure⟩ := exists_finiteMeasure_abs_le φ
  let _ : IsFiniteMeasure m := hm
  let g : ℕ → C(OnePoint S, ℝ) := fun n ↦
    (((n : ℝ) • fellerResolvent T (n : ℝ)) v - v).toOnePoint
  have hmem (n : ℕ) (hn : 0 < n) : ((n : ℝ) • fellerResolvent T (n : ℝ)) v ∈ V := by
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hr : fellerResolvent T (n : ℝ) v ∈ V := by
      change fellerResolvent T (n : ℝ) v ∈ Set.range (fellerResolvent T 1)
      rw [← range_fellerResolvent_eq hT hnpos zero_lt_one]
      exact Set.mem_range_self v
    exact V.smul_mem _ hr
  have hψg (n : ℕ) (hn : 0 < n) : ψ (g n).toZeroAtInfty = -ψ v := by
    change ψ (((((n : ℝ) • fellerResolvent T (n : ℝ)) v - v).toOnePoint).toZeroAtInfty) = -ψ v
    rw [toZeroAtInfty_toOnePoint, map_sub, hψ _ (hmem n hn), zero_sub]
  have hg_bound (n : ℕ) (y : OnePoint S) : |g n y| ≤ 2 * ‖v‖ := by
    induction y using OnePoint.rec with
    | infty => simp [g]
    | coe x =>
        change |(((n : ℝ) • fellerResolvent T (n : ℝ)) v - v) x| ≤ 2 * ‖v‖
        calc
          |(((n : ℝ) • fellerResolvent T (n : ℝ)) v - v) x| ≤
              ‖((n : ℝ) • fellerResolvent T (n : ℝ)) v - v‖ := by
            simpa [Real.norm_eq_abs] using
              (((n : ℝ) • fellerResolvent T (n : ℝ)) v - v).toBCF.norm_coe_le_norm x
          _ ≤ 2 * ‖v‖ := norm_nat_smul_fellerResolvent_sub_le hT v n
  have hg_lim (y : OnePoint S) : Tendsto (fun n ↦ g n y) atTop (𝓝 0) := by
    induction y using OnePoint.rec with
    | infty => simp [g]
    | coe x =>
        have hlim := (tendsto_smul_fellerResolvent_apply hT v x).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
        have hsub := hlim.sub_const (v x)
        simpa [g] using hsub
  have hint : Tendsto (fun n ↦ ∫ y, |g n y| ∂m) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (μ := m) (fun _ ↦ 2 * ‖v‖)
      (fun n ↦ (g n).continuous.abs.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hg_bound n y)
      (Eventually.of_forall fun y ↦ (hg_lim y).abs)
    simpa using hdom
  have hψlim : Tendsto (fun n ↦ |ψ (g n).toZeroAtInfty|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n ↦ abs_nonneg _) _ hint
    exact Eventually.of_forall fun n ↦ hmeasure (g n)
  have hconst : Tendsto (fun n ↦ |ψ (g n).toZeroAtInfty|) atTop (𝓝 |ψ v|) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hψg n hn, abs_neg]
  have hz : |ψ v| = 0 := tendsto_nhds_unique hconst hψlim
  exact (ne_of_gt hψv) (abs_eq_zero.mp hz)

private lemma tendsto_smul_fellerResolvent (hT : IsFellerSemigroup T) (f : C₀(S, ℝ)) :
    Tendsto (fun lam : ℝ ↦ lam • fellerResolvent T lam f) atTop (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hgV⟩ := Metric.dense_iff.1 (dense_range_fellerResolvent_one hT) f (ε / 3)
    (by positivity)
  have hgdist : dist f g < ε / 3 := by rw [dist_comm]; exact hg
  have hlim := tendsto_smul_fellerResolvent_on_range hT hgV
  have hev : ∀ᶠ lam : ℝ in atTop, dist ((lam • fellerResolvent T lam) g) g < ε / 3 :=
    Metric.tendsto_nhds.1 hlim (ε / 3) (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with lam hlam hlamg
  rw [dist_eq_norm]
  calc
    ‖(lam • fellerResolvent T lam) f - f‖ ≤
        ‖(lam • fellerResolvent T lam) (f - g)‖ + ‖(lam • fellerResolvent T lam) g - g‖ +
          ‖g - f‖ := by
      rw [show (lam • fellerResolvent T lam) f - f =
        (lam • fellerResolvent T lam) (f - g) + ((lam • fellerResolvent T lam) g - g) + (g - f) by
          rw [map_sub]; abel]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖f - g‖ + ‖(lam • fellerResolvent T lam) g - g‖ + ‖g - f‖ := by
      gcongr
      simpa using (lam • fellerResolvent T lam).le_of_opNorm_le
        (norm_smul_fellerResolvent_le hT hlam) (f - g)
    _ = 2 * dist f g + dist ((lam • fellerResolvent T lam) g) g := by
      rw [dist_comm f g]
      simp only [dist_eq_norm]
      rw [norm_sub_rev f g]
      ring
    _ < ε := by linarith

/-- [kallenberg2021], Theorem 17.4 (i): positive resolvent multiples are injective contractions and
form an approximate identity in norm. -/
theorem smul_fellerResolvent_injective_contraction_tendsto (hT : IsFellerSemigroup T) :
    (∀ lam : ℝ, 0 < lam → Function.Injective (lam • fellerResolvent T lam) ∧
        ‖lam • fellerResolvent T lam‖ ≤ 1 ∧
        ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (lam • fellerResolvent T lam) f x) ∧
      ∀ f : C₀(S, ℝ), Tendsto (fun lam : ℝ ↦ lam • fellerResolvent T lam f) atTop (𝓝 f) := by
  refine ⟨fun lam hlam ↦ ⟨smul_fellerResolvent_injective hT hlam,
    norm_smul_fellerResolvent_le hT hlam, smul_fellerResolvent_nonneg hT hlam⟩,
    tendsto_smul_fellerResolvent hT⟩

/-- [kallenberg2021], Theorem 17.4 (ii): all positive-rate resolvents have the same dense range. -/
theorem range_fellerResolvent_eq_and_dense (hT : IsFellerSemigroup T) :
    (∀ lam nu : ℝ, 0 < lam → 0 < nu → Set.range (fellerResolvent T lam) =
      Set.range (fellerResolvent T nu)) ∧
      ∀ lam : ℝ, 0 < lam → Dense (Set.range (fellerResolvent T lam)) := by
  refine ⟨fun lam nu hlam hnu ↦ range_fellerResolvent_eq hT hlam hnu, fun lam hlam ↦ ?_⟩
  rw [range_fellerResolvent_eq hT hlam zero_lt_one]
  exact dense_range_fellerResolvent_one hT

end Kallenberg.Internal.Feller
