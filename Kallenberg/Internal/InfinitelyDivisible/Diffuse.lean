/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Auxiliary results ([kallenberg2021], 7.16)

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.NullArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-- A measure with the characteristics of a Lévy triple is a probability measure. -/
theorem isProbabilityMeasure_of_hasCharacteristics
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {T : LevyTriple d}
    (h : HasCharacteristics μ T) : IsProbabilityMeasure μ := by
  rcases h with ⟨Ω, mΩ, P, ζ, Z, η, hP, hζ, hη, hindep, hZ, hlaw⟩
  constructor
  rw [← hlaw.map_eq]
  rw [Measure.map_apply_of_aemeasurable hlaw.aemeasurable MeasurableSet.univ]
  simp

/-- The measure of a singleton under a convolution, as a lower Lebesgue integral of the singleton
masses of one factor against the other. -/
private lemma conv_singleton_eq_lintegral {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSingletonClass E] (μ ν : Measure E) [SFinite μ] [SFinite ν]
    (x : E) : (μ ∗ ν) {x} = ∫⁻ s, μ {x - s} ∂ν := by
  have hf : Measurable (({x} : Set E).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_singleton x)
  have hL : (μ ∗ ν) {x} =
      ∫⁻ z, ({x} : Set E).indicator (fun _ => (1 : ℝ≥0∞)) z ∂(ν ∗ μ) := by
    rw [Measure.conv_comm μ ν, lintegral_indicator (measurableSet_singleton x)]
    simp
  rw [hL, Measure.lintegral_conv (μ := ν) (ν := μ) hf]
  refine lintegral_congr fun b => ?_
  have hpre : (fun a : E => b + a) ⁻¹' ({x} : Set E) = {x - b} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  have hpre_meas : MeasurableSet ((fun a : E => b + a) ⁻¹' ({x} : Set E)) :=
    (measurable_const.add measurable_id) (measurableSet_singleton x)
  have hfun : (fun a : E => ({x} : Set E).indicator (fun _ => (1 : ℝ≥0∞)) (b + a)) =
      ((fun a : E => b + a) ⁻¹' ({x} : Set E)).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext a
    by_cases ha : b + a = x
    · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr ha),
        Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr ha))]
    · rw [Set.indicator_of_notMem (by simpa using ha),
        Set.indicator_of_notMem (by simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact ha)]
  rw [hfun, lintegral_indicator hpre_meas, hpre]
  simp

/-- A nonzero positive semidefinite matrix has a positive diagonal entry. -/
private lemma exists_diag_pos_of_posSemidef_ne_zero {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hne : S ≠ 0) : ∃ i, 0 < S i i := by
  by_contra h
  push Not at h
  apply hne
  have hsym : ∀ i j : Fin d, S i j = S j i := by
    intro i j
    have hh := congrFun (congrFun hS.1 i) j
    simpa using hh.symm
  ext i j
  have hii : S i i = 0 := le_antisymm (h i) hS.diag_nonneg
  have hcol : S.mulVec (Pi.single i (1 : ℝ) : Fin d → ℝ) = 0 := by
    rw [← hS.dotProduct_mulVec_zero_iff]
    have hsingle : (Pi.single i (1 : ℝ) : Fin d → ℝ) = fun k => if k = i then 1 else 0 := by
      funext k
      by_cases hk : k = i <;> simp [hk]
    rw [hsingle]
    have hstar : star (fun k : Fin d => if k = i then (1 : ℝ) else 0) =
        (fun k : Fin d => if k = i then (1 : ℝ) else 0) := by
      ext k
      simp
    rw [hstar]
    have hsum : dotProduct (fun k : Fin d => if k = i then (1 : ℝ) else 0)
        (S.mulVec (fun k : Fin d => if k = i then (1 : ℝ) else 0)) = S i i := by
      simp only [dotProduct, Matrix.mulVec]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k hk hki
        simp [hki]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, hii]
  have hji : S j i = 0 := by
    have hh := congrFun hcol j
    rw [Matrix.mulVec, Pi.zero_apply] at hh
    simpa [Pi.single_apply] using hh
  calc S i j = S j i := hsym i j
    _ = 0 := hji

/-- A nondegenerate multivariate Gaussian measure has no atoms. -/
private lemma multivariateGaussian_singleton_eq_zero {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hne : S ≠ 0) (a : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S {a} = 0 := by
  obtain ⟨i, hi⟩ := exists_diag_pos_of_posSemidef_ne_zero hS hne
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d)))
    hS (i := i)
  have hv : (S i i).toNNReal ≠ 0 := by
    intro hzero
    have hcoe : ((S i i).toNNReal : ℝ) = S i i := Real.coe_toNNReal _ hi.le
    rw [← hcoe, hzero] at hi
    simp at hi
  have hno : NullSingletonClass (gaussianReal ((0 : EuclideanSpace ℝ (Fin d)) i) (S i i).toNNReal) :=
    nullSingletonClass_gaussianReal hv
  have hle : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S {a} ≤
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S {x | x i = a i} := by
    refine measure_mono ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    simp [hx]
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' ({a i} : Set ℝ) = {x | x i = a i} := rfl
  have hzero : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S {x | x i = a i} = 0 := by
    rw [← hpre, ← Measure.map_apply hmp.measurable (measurableSet_singleton (a i)), hmp.map_eq]
    exact hno.measure_singleton (a i)
  exact le_antisymm (le_trans hle (le_of_eq hzero)) zero_le

/-- A convolution of a measure with no atoms with a finite measure has no atoms. -/
private lemma conv_singleton_eq_zero_of_noAtoms {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSingletonClass E] (μ ν : Measure E) [SFinite μ] [SFinite ν]
    (hμ : ∀ a, μ {a} = 0) (x : E) : (μ ∗ ν) {x} = 0 := by
  rw [conv_singleton_eq_lintegral]
  simp [hμ]

/-- Convolution powers of a measure supported in an additive half-space stay supported in it. -/
private lemma convPower_compl_halfspace_eq_zero
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite ρ] {i : Fin d} {σ : ℝ}
    (hadd : ∀ x y : EuclideanSpace ℝ (Fin d), 0 < σ * x i → 0 < σ * y i →
      0 < σ * (x + y) i)
    (hsupp : ρ {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i}ᶜ = 0) :
    ∀ n : ℕ, n ≠ 0 → (ρ.convPower n) {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i}ᶜ = 0 := by
  have hmeasH : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i} := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) => σ * x i :=
      continuous_const.mul (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) i)
    exact (isOpen_lt continuous_const hcont).measurableSet
  intro n
  induction n with
  | zero => intro hn; exact absurd rfl hn
  | succ k ih =>
    intro _
    cases k with
    | zero =>
      simpa [Measure.convPower] using hsupp
    | succ k =>
      have hprev : (ρ.convPower (k + 1)) {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i}ᶜ = 0 :=
        ih (Nat.succ_ne_zero k)
      rw [show ρ.convPower (k + 2) = (ρ.convPower (k + 1)).conv ρ from rfl, Measure.conv]
      rw [Measure.map_apply measurable_add hmeasH.compl]
      refine le_antisymm ?_ zero_le
      have hsub : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2) ⁻¹'
          {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i}ᶜ ⊆
          ({x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i} ×ˢ
            {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i})ᶜ := by
        intro p hp
        change ¬ 0 < σ * (p.1 + p.2) i at hp
        change ¬ (0 < σ * p.1 i ∧ 0 < σ * p.2 i)
        intro hmem
        exact hp (hadd p.1 p.2 hmem.1 hmem.2)
      refine le_trans (measure_mono hsub) ?_
      have hcompl : ({x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i} ×ˢ
            {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i})ᶜ ⊆
          ({x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i}ᶜ ×ˢ Set.univ) ∪
            (Set.univ ×ˢ {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i}ᶜ) := by
        intro p hp
        change ¬ (0 < σ * p.1 i ∧ 0 < σ * p.2 i) at hp
        by_cases h1 : 0 < σ * p.1 i
        · right
          exact ⟨trivial, fun h2 => hp ⟨h1, h2⟩⟩
        · left
          exact ⟨h1, trivial⟩
      refine le_trans (measure_mono hcompl) ?_
      refine le_trans (measure_union_le _ _) ?_
      rw [Measure.prod_prod, Measure.prod_prod, hsupp, hprev, zero_mul, mul_zero, add_zero]

/-- A convolution power of positive order has no mass at the origin when the measure is supported
in an additive half-space not containing the origin. -/
private lemma convPower_singleton_zero_of_support_halfspace
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite ρ] {i : Fin d} {σ : ℝ}
    (hadd : ∀ x y : EuclideanSpace ℝ (Fin d), 0 < σ * x i → 0 < σ * y i →
      0 < σ * (x + y) i)
    (hsupp : ρ {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i}ᶜ = 0) :
    ∀ n : ℕ, n ≠ 0 → (ρ.convPower n) {0} = 0 := by
  intro n hn
  have hsuppn := convPower_compl_halfspace_eq_zero hadd hsupp n hn
  have hsub : ({0} : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i}ᶜ := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp
  exact le_antisymm (le_trans (measure_mono hsub) (le_of_eq hsuppn)) zero_le

/-- The mass at the origin of a compound Poisson law whose intensity is supported in an additive
half-space not containing the origin. -/
private lemma compoundPoisson_singleton_zero_of_support_halfspace
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ] {i : Fin d} {σ : ℝ}
    (hadd : ∀ x y : EuclideanSpace ℝ (Fin d), 0 < σ * x i → 0 < σ * y i →
      0 < σ * (x + y) i)
    (hsupp : ρ {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i}ᶜ = 0) :
    ρ.compoundPoisson {0} = ENNReal.ofReal (Real.exp (-ρ.real Set.univ)) := by
  have hterm : ∀ n : ℕ, ((Nat.factorial n : ℝ≥0∞)⁻¹) * ((ρ.convPower n) {0}) =
      if n = 0 then 1 else 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Measure.convPower]
    · have hn' : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
      rw [show (if n = 0 then (1 : ℝ≥0∞) else 0) = 0 from by simp [hn']]
      rw [convPower_singleton_zero_of_support_halfspace hadd hsupp n hn', mul_zero]
  have htsum : (∑' n : ℕ, (if n = 0 then (1 : ℝ≥0∞) else 0)) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro b hb; simp [hb]
  rw [Measure.compoundPoisson, Measure.smul_apply,
    Measure.sum_apply _ (measurableSet_singleton 0)]
  simp only [Measure.smul_apply, smul_eq_mul]
  have hsum : (∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞)⁻¹) * ((ρ.convPower n) {0})) = 1 := by
    rw [tsum_congr hterm, htsum]
  rw [hsum, mul_one]

/-- The exponential integrand is integrable against a finite measure. -/
private lemma integrable_cexp_sub_one_of_finiteMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (ν : Measure E)
    [IsFiniteMeasure ν] (u : E) :
    Integrable (fun x : E => cexp (⟪u, x⟫ * I) - 1) ν := by
  have hcont : Continuous fun x : E => cexp (⟪u, x⟫ * I) - 1 := by
    have h1 : Continuous fun x : E => (⟪u, x⟫ : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
    exact (Complex.continuous_exp.comp (h1.mul continuous_const)).sub continuous_const
  refine Integrable.of_bound hcont.aestronglyMeasurable 2 (ae_of_all _ fun x => ?_)
  calc ‖cexp (⟪u, x⟫ * I) - 1‖ ≤ ‖cexp (⟪u, x⟫ * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by
      have hnorm : ‖cexp (((⟪u, x⟫ : ℝ) : ℂ) * I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I (⟪u, x⟫ : ℝ)
      rw [hnorm, norm_one]
      norm_num

/-- The Lévy–Khinchin exponent of a finite Lévy measure with zero covariance is the exponent of a
compound Poisson law up to a drift. -/
private lemma levyExponent_eq_cov_zero_of_finiteMeasure {T : LevyTriple d}
    (hcov : T.cov = 0) [IsFiniteMeasure T.levy] (u : EuclideanSpace ℝ (Fin d)) :
    levyExponent T u =
      ⟪T.drift - ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy, u⟫ * I +
        ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy := by
  have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hsB : {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖} =
      {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}ᶜ := by
    ext x; simp
  have hcov0 : (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) = 0 := by simp [hcov]
  have hcov0' : ((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) / 2 = 0 := by
    rw [hcov0]
    simp
  have hint_cexp : Integrable (fun x : EuclideanSpace ℝ (Fin d) => cexp (⟪u, x⟫ * I) - 1) T.levy :=
    integrable_cexp_sub_one_of_finiteMeasure T.levy u
  have hid_ball : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (T.levy.restrict {x | ‖x‖ ≤ 1}) :=
    memLp_id_two_restrict_unit_ball_of_levyMeasure T.isLevyMeasure
  have hint_id : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (T.levy.restrict {x | ‖x‖ ≤ 1}) := integrable_id_of_memLp_id_two hid_ball
  have hint_inner : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ⟪u, x⟫)
      (T.levy.restrict {x | ‖x‖ ≤ 1}) := hint_id.const_inner u
  have hint_inner_C : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) => ((⟪u, x⟫ : ℝ) : ℂ) * I)
      (T.levy.restrict {x | ‖x‖ ≤ 1}) := (hint_inner.ofReal).mul_const I
  have hint_cexp_ball : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) => cexp (⟪u, x⟫ * I) - 1)
      (T.levy.restrict {x | ‖x‖ ≤ 1}) := hint_cexp.restrict
  have hsplit_ball : ∫ x in {x | ‖x‖ ≤ 1},
        (cexp (⟪u, x⟫ * I) - 1 - ((⟪u, x⟫ : ℝ) : ℂ) * I) ∂T.levy =
      (∫ x in {x | ‖x‖ ≤ 1}, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy) -
        (∫ x in {x | ‖x‖ ≤ 1}, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂T.levy) := by
    rw [integral_sub hint_cexp_ball hint_inner_C]
  have hinner_ball : ∫ x in {x | ‖x‖ ≤ 1}, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂T.levy =
      ((⟪u, ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy⟫ : ℝ) : ℂ) * I := by
    rw [integral_mul_const, integral_complex_ofReal]
    congr 1
    simpa using integral_inner hint_id u
  have hglobal : (∫ x in {x | ‖x‖ ≤ 1}, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy) +
        ∫ x in {x | ‖x‖ ≤ 1}ᶜ, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy =
      ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy :=
    integral_add_compl hs hint_cexp
  have hmain : ∫ x in {x | ‖x‖ ≤ 1},
        (cexp (⟪u, x⟫ * I) - 1 - ((⟪u, x⟫ : ℝ) : ℂ) * I) ∂T.levy +
      ∫ x in {x | 1 < ‖x‖}, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy =
      (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy) -
        ((⟪u, ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy⟫ : ℝ) : ℂ) * I := by
    rw [hsB, hsplit_ball, hinner_ball]
    calc (∫ x in {x | ‖x‖ ≤ 1}, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy -
            ((⟪u, ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy⟫ : ℝ) : ℂ) * I) +
          ∫ x in {x | ‖x‖ ≤ 1}ᶜ, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy
        = (∫ x in {x | ‖x‖ ≤ 1}, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy +
            ∫ x in {x | ‖x‖ ≤ 1}ᶜ, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy) -
            ((⟪u, ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy⟫ : ℝ) : ℂ) * I := by abel
      _ = (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy) -
            ((⟪u, ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy⟫ : ℝ) : ℂ) * I := by rw [hglobal]
  have hdrift : ((⟪T.drift - ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy, u⟫ : ℝ) : ℂ) * I =
      ((⟪u, T.drift⟫ - ⟪u, ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy⟫ : ℝ) : ℂ) * I := by
    rw [real_inner_comm, inner_sub_right]
  rw [levyExponent, hcov0', sub_zero, integral_levyExponent_split T.isLevyMeasure u, hdrift, hmain]
  have hcast : ((⟪u, T.drift⟫ - ⟪u, ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy⟫ : ℝ) : ℂ) =
      ((⟪u, T.drift⟫ : ℝ) : ℂ) - ((⟪u, ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy⟫ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, sub_mul]
  abel

/-- If the covariance vanishes and the Lévy measure is finite, the law has an atom. -/
private lemma exists_singleton_ne_zero_of_cov_eq_zero_and_finite
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {T : LevyTriple d}
    (h : HasCharacteristics μ T) (hcov : T.cov = 0) (hfin : T.levy Set.univ ≠ ∞) :
    ∃ x, μ {x} ≠ 0 := by
  have hμprob := isProbabilityMeasure_of_hasCharacteristics h
  have hfin' : IsFiniteMeasure T.levy := ⟨lt_top_iff_ne_top.mpr hfin⟩
  let c : EuclideanSpace ℝ (Fin d) :=
    T.drift - ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy
  let ρ : Measure (EuclideanSpace ℝ (Fin d)) := T.levy.compoundPoisson
  have hρprob : IsProbabilityMeasure ρ := isProbabilityMeasure_compoundPoisson T.levy
  let κ : Measure (EuclideanSpace ℝ (Fin d)) := Measure.dirac c ∗ ρ
  have hκprob : IsProbabilityMeasure κ := inferInstance
  have hchar : ∀ u, charFun μ u = charFun κ u := by
    intro u
    rw [charFun_eq_cexp_levyExponent h u, charFun_conv, charFun_dirac, charFun_compoundPoisson]
    change cexp (levyExponent T u) =
      cexp (⟪c, u⟫ * I) * cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂T.levy)
    rw [levyExponent_eq_cov_zero_of_finiteMeasure hcov u, Complex.exp_add]
  have hμκ : μ = κ := Measure.ext_of_charFun (funext hchar)
  have hκc : κ {c} = ρ {0} := by
    rw [show κ = Measure.dirac c ∗ ρ from rfl, conv_singleton_eq_lintegral]
    have hfun : ∀ s : EuclideanSpace ℝ (Fin d),
        (Measure.dirac c : Measure (EuclideanSpace ℝ (Fin d))) {c - s} =
          ({0} : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ => (1 : ℝ≥0∞)) s := by
      intro s
      have hsub : c - s = c ↔ s = 0 := by
        rw [sub_eq_iff_eq_add]
        constructor
        · intro h
          have h2 : c + 0 = c + s := by simpa using h
          exact (add_left_cancel h2).symm
        · intro h
          rw [h, add_zero]
      by_cases hs : s = 0
      · subst hs
        simp
      · simp [hsub, hs]
    simp_rw [hfun]
    rw [lintegral_indicator (measurableSet_singleton 0)]
    simp
  have hρ0 : ρ {0} ≠ 0 := by
    have ht : ENNReal.ofReal (Real.exp (-T.levy.real Set.univ)) ≤ ρ {0} := by
      rw [show ρ = T.levy.compoundPoisson from rfl, Measure.compoundPoisson, Measure.smul_apply,
        Measure.sum_apply _ (measurableSet_singleton 0)]
      simp only [Measure.smul_apply, smul_eq_mul]
      have hterm0 : ((Nat.factorial 0 : ℝ≥0∞)⁻¹) * ((T.levy.convPower 0) {0}) = 1 := by
        simp [Measure.convPower]
      have hle : ((Nat.factorial 0 : ℝ≥0∞)⁻¹) * ((T.levy.convPower 0) {0}) ≤
          ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞)⁻¹) * ((T.levy.convPower n) {0}) :=
        ENNReal.le_tsum (f := fun n : ℕ =>
          ((Nat.factorial n : ℝ≥0∞)⁻¹) * ((T.levy.convPower n) {0})) 0
      rw [hterm0] at hle
      calc ENNReal.ofReal (Real.exp (-T.levy.real Set.univ))
          = ENNReal.ofReal (Real.exp (-T.levy.real Set.univ)) * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal (Real.exp (-T.levy.real Set.univ)) *
              ∑' n : ℕ, ((Nat.factorial n : ℝ≥0∞)⁻¹) * ((T.levy.convPower n) {0}) :=
            mul_le_mul_of_nonneg_left hle zero_le
    have hpos : ENNReal.ofReal (Real.exp (-T.levy.real Set.univ)) ≠ 0 := by
      simp [Real.exp_pos]
    exact fun hzero => hpos (le_antisymm (le_trans ht (le_of_eq hzero)) zero_le)
  refine ⟨c, ?_⟩
  rw [hμκ, hκc]
  exact hρ0

/-- The characteristic function of a centered multivariate Gaussian with covariance `T.cov`. -/
private lemma charFun_multivariateGaussian_eq_cexp_quadratic {T : LevyTriple d}
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) T.cov) u =
      cexp (-(((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) / 2)) := by
  rw [charFun_multivariateGaussian T.posSemidef u, dotProduct_mulVec_eq_sum T.cov u]
  simp

/-- The characteristic function of a law with characteristics `T` factors as the product of the
characteristic function of the Gaussian part and the characteristic function of a law with zero
covariance and the same drift and Lévy measure. -/
private lemma charFun_eq_multivariateGaussian_conv {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : LevyTriple d} (h : HasCharacteristics μ T) :
    ∃ μ' : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure μ' ∧
      μ = multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) T.cov ∗ μ' := by
  have hμprob := isProbabilityMeasure_of_hasCharacteristics h
  let T₀ : LevyTriple d :=
    { cov := 0, drift := T.drift, levy := T.levy,
      posSemidef := Matrix.PosSemidef.zero, isLevyMeasure := T.isLevyMeasure }
  obtain ⟨μ', hμ'prob, hμ'char⟩ := exists_hasCharacteristics T₀
  refine ⟨μ', hμ'prob, ?_⟩
  have hchar : ∀ u, charFun μ u =
      charFun (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) T.cov ∗ μ') u := by
    intro u
    rw [charFun_eq_cexp_levyExponent h u, charFun_conv,
      charFun_multivariateGaussian_eq_cexp_quadratic, charFun_eq_cexp_levyExponent hμ'char u]
    set J : ℂ := ∫ x, (cexp (⟪u, x⟫ * I) - 1 -
      {x | ‖x‖ ≤ 1}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I) x) ∂T.levy with hJ
    have hT0 : levyExponent T₀ u = ⟪u, T.drift⟫ * I + J := by
      rw [hJ]
      simp [levyExponent, T₀]
    have hT : levyExponent T u = ⟪u, T.drift⟫ * I -
        (((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) : ℂ) / 2) + J := by
      rw [hJ]
      simp [levyExponent]
    rw [hT0, hT, ← Complex.exp_add]
    congr 1
    ring
  exact Measure.ext_of_charFun (funext hchar)

/-- A law with nonzero covariance has no atoms. -/
private lemma forall_singleton_eq_zero_of_cov_ne_zero
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {T : LevyTriple d}
    (h : HasCharacteristics μ T) (hcov : T.cov ≠ 0) :
    ∀ x, μ {x} = 0 := by
  obtain ⟨μ', hμ'prob, hconv⟩ := charFun_eq_multivariateGaussian_conv h
  have hγ : ∀ a, multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) T.cov {a} = 0 :=
    fun a => multivariateGaussian_singleton_eq_zero T.posSemidef hcov a
  intro x
  rw [hconv]
  exact conv_singleton_eq_zero_of_noAtoms _ μ' hγ x

/-- The Lévy measure of the complement of an open ball of positive radius is finite. -/
private lemma levy_measure_ge_radius_lt_top {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {r : ℝ} (hr : 0 < r) :
    ν {x : EuclideanSpace ℝ (Fin d) | r ≤ ‖x‖} < ∞ := by
  let c : ℝ≥0∞ := ENNReal.ofReal ((min r 1) ^ 2)
  have hr1pos : 0 < min r 1 := lt_min hr zero_lt_one
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
  refine measure_lt_top_of_lintegral_le (c := c) hc ?_ ?_ hν.lintegral_lt_top
  · exact (isClosed_le continuous_const continuous_norm).measurableSet
  · intro x hx
    have hxr : r ≤ ‖x‖ := hx
    have hmin : min r 1 ≤ ‖x‖ := le_trans (min_le_left _ _) hxr
    have hmin1 : min r 1 ≤ 1 := min_le_right _ _
    have hsq : (min r 1) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hr1pos.le hmin 2
    have hsq1 : (min r 1) ^ 2 ≤ 1 := by
      have hnonneg : 0 ≤ min r 1 := hr1pos.le
      nlinarith
    have hle_enorm : c ≤ ‖x‖ₑ ^ 2 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x)]
      exact ENNReal.ofReal_le_ofReal hsq
    have hle_one : c ≤ 1 := by
      simpa [c, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hsq1
    exact le_min hle_enorm hle_one

/-- If the Lévy measure has infinite total mass, some coordinate half-space has infinite
mass. -/
private lemma exists_coord_sign_levy_halfspace_infinite
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure)
    (hinf : ν Set.univ = ∞) :
    ∃ (i : Fin d) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      ν {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i} = ∞ := by
  have hcompl : ν ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ = ∞ := by
    rw [measure_compl (measurableSet_singleton 0) (by simp [hν.zero])]
    simp [hν.zero, hinf]
  have hcover : ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ ⊆
      ⋃ i : Fin d, ({x : EuclideanSpace ℝ (Fin d) | 0 < x i} ∪ {x | x i < 0}) := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists] at h
    apply hx
    ext i
    have hi := h i
    exact le_antisymm (not_lt.mp hi.1) (not_lt.mp hi.2)
  by_contra hnone
  push Not at hnone
  have hfin : ∀ i : Fin d,
      ν ({x : EuclideanSpace ℝ (Fin d) | 0 < x i} ∪ {x | x i < 0}) < ∞ := by
    intro i
    have h1 : ν {x : EuclideanSpace ℝ (Fin d) | 0 < x i} < ∞ := by
      have hpos := hnone i 1 (Or.inl rfl)
      have hset : {x : EuclideanSpace ℝ (Fin d) | 0 < (1 : ℝ) * x i} = {x | 0 < x i} := by
        ext x; simp
      rw [hset] at hpos
      exact lt_top_iff_ne_top.mpr hpos
    have h2 : ν {x : EuclideanSpace ℝ (Fin d) | x i < 0} < ∞ := by
      have hneg := hnone i (-1) (Or.inr rfl)
      have hset : {x : EuclideanSpace ℝ (Fin d) | 0 < (-1 : ℝ) * x i} = {x | x i < 0} := by
        ext x
        constructor <;> intro hx
        · simp only [Set.mem_ofPred_eq] at hx ⊢; linarith
        · simp only [Set.mem_ofPred_eq] at hx ⊢; linarith
      rw [← hset]
      exact lt_top_iff_ne_top.mpr hneg
    exact lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)
  have hfin_union : ν (⋃ i : Fin d,
      ({x : EuclideanSpace ℝ (Fin d) | 0 < x i} ∪ {x | x i < 0})) < ∞ := by
    refine lt_of_le_of_lt (measure_iUnion_le _) ?_
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun i _ => hfin i)
  exact (ne_of_lt (lt_of_le_of_lt (measure_mono hcover) hfin_union)) hcompl

/-- For a half-space of infinite Lévy mass and a positive radius, the intersection with the open
ball has infinite mass. -/
private lemma levy_halfspace_inter_ball_eq_top {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {i : Fin d} {σ : ℝ}
    (hHinf : ν {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i} = ∞)
    {r : ℝ} (hr : 0 < r) :
    ν ({x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i} ∩ {x | ‖x‖ < r}) = ∞ := by
  let H : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 < σ * x i}
  let S : Set (EuclideanSpace ℝ (Fin d)) := H ∩ {x | ‖x‖ < r}
  have hHmeas : MeasurableSet H := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) => σ * x i :=
      continuous_const.mul (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) i)
    exact (isOpen_lt continuous_const hcont).measurableSet
  have hSmeas : MeasurableSet S :=
    hHmeas.inter (isOpen_lt continuous_norm continuous_const).measurableSet
  have hdiff_lt : ν (H \ S) < ∞ := by
    have hsub : H \ S ⊆ {x : EuclideanSpace ℝ (Fin d) | r ≤ ‖x‖} := by
      intro x hx
      rcases hx with ⟨hxH, hxnotS⟩
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and] at hxnotS
      exact not_lt.mp (hxnotS hxH)
    exact lt_of_le_of_lt (measure_mono hsub) (levy_measure_ge_radius_lt_top hν hr)
  have hHsplit : ν H = ν S + ν (H \ S) := by
    have hunion : S ∪ (H \ S) = H := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact hx.1
        · exact hx.1
      · intro hx
        by_cases hxS : x ∈ S
        · exact Or.inl hxS
        · exact Or.inr ⟨hx, hxS⟩
    have hdisj : Disjoint S (H \ S) := by
      rw [Set.disjoint_left]
      intro x hxS hxdiff
      exact hxdiff.2 hxS
    calc ν H = ν (S ∪ (H \ S)) := by rw [hunion]
      _ = ν S + ν (H \ S) := measure_union hdisj (hHmeas.diff hSmeas)
  by_contra hne
  have hfinS : ν S < ∞ := lt_top_iff_ne_top.mpr hne
  have hfinH : ν H < ∞ := by
    rw [hHsplit]
    exact ENNReal.add_lt_top.mpr ⟨hfinS, hdiff_lt⟩
  exact ne_of_lt hfinH hHinf

/-- A measure dominated by a Lévy measure is again a Lévy measure. -/
private lemma isLevyMeasure_sub {ν ν' : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) : (ν - ν').IsLevyMeasure := by
  refine ⟨?_, ?_⟩
  · have h0 : (ν - ν') {0} ≤ ν {0} := Measure.le_iff'.mp Measure.sub_le {0}
    exact le_antisymm (by simpa [hν.zero] using h0) zero_le
  · have hmono : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂(ν - ν') ≤ ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν :=
      lintegral_mono' Measure.sub_le le_rfl
    exact lt_of_le_of_lt hmono hν.lintegral_lt_top

/-- Under a σ-finite measure, every set of infinite mass has a measurable subset of finite mass
at least any prescribed positive number. -/
private lemma exists_measurable_subset_measure_ge {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [SigmaFinite ν] {s : Set α} (hs : MeasurableSet s) (hinf : ν s = ∞)
    (c : ℝ) :
    ∃ B : Set α, B ⊆ s ∧ MeasurableSet B ∧ c ≤ (ν B).toReal ∧ ν B < ∞ := by
  let A : ℕ → Set α := fun k => s ∩ spanningSets ν k
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    hs.inter (measurableSet_spanningSets ν k)
  have hmono : Monotone A := fun i j hij =>
    Set.inter_subset_inter (subset_refl s) (monotone_spanningSets ν hij)
  have hunion : (⋃ k, A k) = s := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
      exact hk.1
    · intro hx
      have hx_univ : x ∈ ⋃ k, spanningSets ν k := by
        rw [iUnion_spanningSets]
        simp
      rcases Set.mem_iUnion.mp hx_univ with ⟨k, hk⟩
      exact Set.mem_iUnion.mpr ⟨k, ⟨hx, hk⟩⟩
  have hbound : ¬ ∀ k : ℕ, (ν (A k)).toReal < c := by
    intro hlt
    have hle : ν s ≤ ENNReal.ofReal c := by
      rw [← hunion, hmono.measure_iUnion]
      refine iSup_le fun k => ?_
      have hfin_k : ν (A k) < ∞ :=
        lt_of_le_of_lt (measure_mono Set.inter_subset_right)
          (measure_spanningSets_lt_top ν k)
      have hk : (ν (A k)).toReal < c := hlt k
      rw [← ENNReal.ofReal_toReal hfin_k.ne]
      exact ENNReal.ofReal_le_ofReal hk.le
    rw [hinf] at hle
    exact not_lt_of_ge hle ENNReal.ofReal_lt_top
  push Not at hbound
  obtain ⟨k, hk⟩ := hbound
  refine ⟨A k, Set.inter_subset_left, hAm k, hk, ?_⟩
  exact lt_of_le_of_lt (measure_mono Set.inter_subset_right)
    (measure_spanningSets_lt_top ν k)

/-- The compensated exponential integrand of the Lévy–Khinchin exponent is integrable against any
Lévy measure. -/
private lemma integrable_levyExponent_integrand {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      cexp (⟪u, x⟫ * I) - 1 - {x | ‖x‖ ≤ 1}.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x) ν := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < ‖x‖}
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun x =>
    cexp ((inner ℝ u x : ℝ) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I
  let h : EuclideanSpace ℝ (Fin d) → ℂ := fun x => cexp ((inner ℝ u x : ℝ) * I) - 1
  have hs : MeasurableSet s := (isClosed_le continuous_norm continuous_const).measurableSet
  have hB : MeasurableSet B := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hg_int : Integrable g (ν.restrict s) := integrable_compensated_exp_restrict_unit_ball hν u
  have hBfin : ν B < ∞ := lt_top_iff_ne_top.mpr (levy_measure_gt_one_ne_top hν)
  have hh_int : Integrable h (ν.restrict B) := by
    have hfinB : IsFiniteMeasure (ν.restrict B) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hBfin⟩
    have hbounded : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => (2 : ℝ)) (ν.restrict B) :=
      integrable_const 2
    refine hbounded.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hB] with x hx
    have hnorm : ‖cexp ((inner ℝ u x : ℝ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hle : ‖h x‖ ≤ 2 := by
      calc ‖cexp ((inner ℝ u x : ℝ) * I) - 1‖
          ≤ ‖cexp ((inner ℝ u x : ℝ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hnorm, norm_one]; norm_num
    simpa using hle
  have hsplit_point : (fun x : EuclideanSpace ℝ (Fin d) =>
      cexp (⟪u, x⟫ * I) - 1 - s.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x) =
      fun x => s.indicator g x + B.indicator h x := by
    funext x
    by_cases hx : x ∈ s
    · have hxB : x ∉ B := by
        simp only [B, Set.mem_ofPred_eq, not_lt]
        exact hx
      simp [s, g, h, hx, hxB]
    · have hxnorm : 1 < ‖x‖ := lt_of_not_ge (by simpa [s] using hx)
      have hxB : x ∈ B := hxnorm
      simp [s, g, h, hx, hxB]
  rw [hsplit_point]
  have hint_s : Integrable (s.indicator g) ν := (integrable_indicator_iff hs).mpr hg_int
  have hint_B : Integrable (B.indicator h) ν := (integrable_indicator_iff hB).mpr hh_int
  exact hint_s.add hint_B

/-- A set whose complement has measure zero holds almost everywhere. -/
private lemma ae_mem_of_compl_eq_zero {α : Type*} [MeasurableSpace α] {ν : Measure α} {s : Set α}
    (hs : ν sᶜ = 0) : ∀ᵐ x ∂ν, x ∈ s := by
  rw [ae_iff]
  have hset : {x : α | ¬ x ∈ s} = sᶜ := by ext x; simp
  rw [hset]
  exact hs

/-- On a finite measure supported in the unit ball, the complexified inner product is integrable. -/
private lemma integrable_complex_inner_mul_I_of_support_ball
    {ν' : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν']
    (hsupp : ν' {x | ‖x‖ ≤ 1}ᶜ = 0) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ((⟪u, x⟫ : ℝ) : ℂ) * I) ν' := by
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) => ((⟪u, x⟫ : ℝ) : ℂ) * I := by
    fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable ‖u‖ ?_
  filter_upwards [ae_mem_of_compl_eq_zero hsupp] with x hx
  have hinner : ‖⟪u, x⟫‖ ≤ ‖u‖ := by
    calc ‖⟪u, x⟫‖ ≤ ‖u‖ * ‖x‖ := norm_inner_le_norm u x
      _ ≤ ‖u‖ * 1 := by gcongr
      _ = ‖u‖ := mul_one _
  rw [norm_mul, norm_I, mul_one, Complex.norm_real]
  exact hinner

/-- On a finite measure supported in the unit ball, the compensated exponential is integrable. -/
private lemma integrable_levyExponent_integrand_of_support_ball
    {ν' : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν']
    (hsupp : ν' {x | ‖x‖ ≤ 1}ᶜ = 0) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      cexp (⟪u, x⟫ * I) - 1 - {x | ‖x‖ ≤ 1}.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x) ν' := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  have hs : MeasurableSet s := (isClosed_le continuous_norm continuous_const).measurableSet
  have hsupp_s : ν' sᶜ = 0 := hsupp
  have hinner_cont : Continuous fun x : EuclideanSpace ℝ (Fin d) => (⟪u, x⟫ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
  have hcexp_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) =>
      cexp (⟪u, x⟫ * I) - 1 :=
    ((Complex.continuous_exp.comp (hinner_cont.mul continuous_const)).sub
      continuous_const).measurable
  have hind_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) =>
      s.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x :=
    (hinner_cont.mul continuous_const).measurable.indicator hs
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) =>
      cexp (⟪u, x⟫ * I) - 1 - s.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x :=
    hcexp_meas.sub hind_meas
  change Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      cexp (⟪u, x⟫ * I) - 1 - s.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x) ν'
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 + ‖u‖) ?_
  filter_upwards [ae_mem_of_compl_eq_zero hsupp_s] with x hx
  have hcexp_norm : ‖cexp (⟪u, x⟫ * I)‖ = 1 := by simp
  have hterm1 : ‖cexp (⟪u, x⟫ * I) - 1‖ ≤ 2 := by
    calc ‖cexp (⟪u, x⟫ * I) - 1‖ ≤ ‖cexp (⟪u, x⟫ * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hcexp_norm, norm_one]; norm_num
  have hinner : ‖((⟪u, x⟫ : ℝ) : ℂ) * I‖ ≤ ‖u‖ := by
    rw [norm_mul, norm_I, mul_one, Complex.norm_real]
    have hx' : ‖x‖ ≤ 1 := hx
    calc ‖⟪u, x⟫‖ ≤ ‖u‖ * ‖x‖ := norm_inner_le_norm u x
      _ ≤ ‖u‖ * 1 := by gcongr
      _ = ‖u‖ := mul_one _
  have hmem : s.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x = ((⟪u, x⟫ : ℝ) : ℂ) * I :=
    Set.indicator_of_mem hx _
  rw [hmem]
  calc ‖cexp (⟪u, x⟫ * I) - 1 - ((⟪u, x⟫ : ℝ) : ℂ) * I‖
      ≤ ‖cexp (⟪u, x⟫ * I) - 1‖ + ‖((⟪u, x⟫ : ℝ) : ℂ) * I‖ := norm_sub_le _ _
    _ ≤ 2 + ‖u‖ := add_le_add hterm1 hinner

/-- Integral of the complexified inner product on a finite measure supported in the unit ball. -/
private lemma integral_complex_inner_mul_I_of_support_ball
    {ν' : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν']
    (hsupp : ν' {x | ‖x‖ ≤ 1}ᶜ = 0) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂ν' =
      ((⟪u, ∫ x in {x | ‖x‖ ≤ 1}, x ∂ν'⟫ : ℝ) : ℂ) * I := by
  have hae := ae_mem_of_compl_eq_zero hsupp
  have hrestrict : ν'.restrict {x | ‖x‖ ≤ 1} = ν' := Measure.restrict_eq_self_of_ae_mem hae
  rw [← hrestrict]
  rw [integral_mul_const, integral_complex_ofReal]
  congr 1
  have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hid : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (ν'.restrict {x | ‖x‖ ≤ 1}) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    simpa using hx
  have h := integral_inner (𝕜 := ℝ) hid u
  simpa [Measure.restrict_restrict_of_subset (subset_refl {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1})]
    using h

/-- The characteristic triple with covariance unchanged and a Lévy measure reduced by `ν'`. -/
private noncomputable def residualTriple (T : LevyTriple d)
    (ν' : Measure (EuclideanSpace ℝ (Fin d))) : LevyTriple d :=
  { cov := T.cov, drift := T.drift - ∫ x in {x | ‖x‖ ≤ 1}, x ∂ν',
    levy := T.levy - ν', posSemidef := T.posSemidef,
    isLevyMeasure := isLevyMeasure_sub T.isLevyMeasure }

/-- Removing a finite Lévy measure supported in the unit ball from a characteristic triple adds the
compound Poisson exponent to the Lévy–Khinchin exponent and adjusts the drift. -/
private lemma levyExponent_eq_residual_add {T : LevyTriple d}
    {ν' : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν']
    (hle : ν' ≤ T.levy) (hsupp : ν' {x | ‖x‖ ≤ 1}ᶜ = 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    levyExponent T u = levyExponent (residualTriple T ν') u +
      ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν' := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun x =>
    cexp (⟪u, x⟫ * I) - 1 - s.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x
  have hf_ν : Integrable f T.levy := integrable_levyExponent_integrand T.isLevyMeasure u
  have hf_res : Integrable f (T.levy - ν') := hf_ν.mono_measure Measure.sub_le
  have hf_ν' : Integrable f ν' := integrable_levyExponent_integrand_of_support_ball hsupp u
  have hcexp_ν' : Integrable (fun x : EuclideanSpace ℝ (Fin d) => cexp (⟪u, x⟫ * I) - 1) ν' :=
    integrable_cexp_sub_one_of_finiteMeasure ν' u
  have hinner_ν' : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ((⟪u, x⟫ : ℝ) : ℂ) * I) ν' :=
    integrable_complex_inner_mul_I_of_support_ball hsupp u
  have hsupp_s : ν' sᶜ = 0 := hsupp
  have hf_ν'_eq : ∫ x, f x ∂ν' =
      (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν') -
        ((⟪u, ∫ x in s, x ∂ν'⟫ : ℝ) : ℂ) * I := by
    have hfun : f =ᵐ[ν'] fun x => (cexp (⟪u, x⟫ * I) - 1) - ((⟪u, x⟫ : ℝ) : ℂ) * I := by
      filter_upwards [ae_mem_of_compl_eq_zero hsupp_s] with x hx
      simp [f, s, Set.indicator_of_mem hx]
    rw [integral_congr_ae hfun]
    rw [integral_sub hcexp_ν' hinner_ν']
    rw [integral_complex_inner_mul_I_of_support_ball hsupp u]
  set A : ℂ := ⟪u, T.drift⟫ * I with hA
  set Q : ℂ := (((∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 : ℝ) : ℂ) with hQ
  set F : ℂ := ∫ x, f x ∂T.levy with hF
  set F' : ℂ := ∫ x, f x ∂(T.levy - ν') with hF'
  set E : ℂ := ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν' with hE
  set Iu : ℂ := ((⟪u, ∫ x in s, x ∂ν'⟫ : ℝ) : ℂ) * I with hIu
  have hlevy : levyExponent T u = A - Q + F := by
    rw [levyExponent, hA, hQ, hF]
    push_cast
    rfl
  have hlevy' : levyExponent (residualTriple T ν') u = (A - Iu) - Q + F' := by
    have hdrift : ((⟪u, T.drift - ∫ x in s, x ∂ν'⟫ : ℝ) : ℂ) * I = A - Iu := by
      rw [inner_sub_right, hA, hIu]
      push_cast
      ring
    rw [levyExponent, hQ, hF']
    change ((⟪u, T.drift - ∫ x in s, x ∂ν'⟫ : ℝ) : ℂ) * I -
      ↑(∑ i, ∑ j, u i * T.cov i j * u j : ℝ) / 2 + F' = (A - Iu) - Q + F'
    rw [hdrift]
    congr 2
    rw [hQ]
    push_cast
    rfl
  have hsplitF : F = F' + ∫ x, f x ∂ν' := by
    have h1 : T.levy = (T.levy - ν') + ν' := (Measure.sub_add_cancel_of_le hle).symm
    calc F = ∫ x, f x ∂T.levy := hF
      _ = ∫ x, f x ∂((T.levy - ν') + ν') := congrArg (fun m => ∫ x, f x ∂m) h1
      _ = ∫ x, f x ∂(T.levy - ν') + ∫ x, f x ∂ν' := integral_add_measure hf_res hf_ν'
      _ = F' + ∫ x, f x ∂ν' := by rw [hF']
  have hF_eq : F = F' + (E - Iu) := by
    rw [hsplitF, hf_ν'_eq]
  rw [hlevy, hlevy', hF_eq]
  ring

/-- A real convergence bound: a constant bounded by `a / 2 + b` with `b → 0` and
`a n ≤ A + ε` eventually for every `ε > 0` is bounded by `A / 2`. -/
private lemma real_le_half_of_le_add_tendsto_zero {a b : ℕ → ℝ} {c A : ℝ}
    (h : ∀ n, c ≤ (1 / 2) * a n + b n)
    (ha : ∀ ε > 0, ∀ᶠ n in atTop, a n ≤ A + ε)
    (hb : Tendsto b atTop (𝓝 0)) :
    c ≤ (1 / 2) * A := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hA : ∀ᶠ n in atTop, a n ≤ A + ε / 2 := ha (ε / 2) (by positivity)
  have hb' : ∀ᶠ n in atTop, b n ≤ ε / 4 := by
    rw [Metric.tendsto_atTop] at hb
    obtain ⟨N, hN⟩ := hb (ε / 4) (by positivity)
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    exact le_of_lt (abs_lt.mp hdist).2
  rcases (hA.and hb').exists with ⟨n, hAn, hbn⟩
  have hc := h n
  linarith

/-- If `μ = μn ∗ μ'` with `μ' {0} = 1/2`, the mass of a singleton is bounded by half the mass of a
closed ball plus the tail mass of `μ'`. -/
private lemma conv_singleton_le_half_closedBall_add_tail
    {μ μn μ' : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsProbabilityMeasure μ) (hμn : IsProbabilityMeasure μn)
    (hμ' : IsProbabilityMeasure μ')
    (hconv : μ = μn ∗ μ') (hmass0 : μ' {0} = (2 : ℝ≥0∞)⁻¹)
    {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 < ε) :
    μ {x} ≤ (2 : ℝ≥0∞)⁻¹ * μn (Metric.closedBall x ε) + μ' {s | ε < ‖s‖} := by
  have hμi : IsProbabilityMeasure μ := hμ
  have hμni : IsProbabilityMeasure μn := hμn
  have hμ'i : IsProbabilityMeasure μ' := hμ'
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun s => μn {x - s}
  let A0 : Set (EuclideanSpace ℝ (Fin d)) := {0}
  let A1 : Set (EuclideanSpace ℝ (Fin d)) := {s | s ≠ 0 ∧ ‖s‖ ≤ ε}
  let A2 : Set (EuclideanSpace ℝ (Fin d)) := {s | ε < ‖s‖}
  have hA0m : MeasurableSet A0 := measurableSet_singleton 0
  have hA2m : MeasurableSet A2 := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hA1m : MeasurableSet A1 := by
    have h : A1 = A0ᶜ ∩ A2ᶜ := by
      ext s; simp [A1, A0, A2, not_lt]
    rw [h]
    exact hA0m.compl.inter hA2m.compl
  have hconv_mass : μ {x} = ∫⁻ s, f s ∂μ' := by
    rw [hconv]
    exact conv_singleton_eq_lintegral μn μ' x
  have hA0_sub : A0 ⊆ A2ᶜ := by
    intro s hs
    simp only [A0, Set.mem_singleton_iff] at hs
    subst hs
    simp only [A2, Set.mem_compl_iff, Set.mem_ofPred_eq, norm_zero]
    linarith
  have hA1eq : A0ᶜ ∩ A2ᶜ = A1 := by
    ext s; simp [A0, A1, A2]
  have hcompA2 : ∫⁻ s in A2, f s ∂μ' + ∫⁻ s in A2ᶜ, f s ∂μ' = ∫⁻ s, f s ∂μ' :=
    lintegral_add_compl f hA2m
  have hcompA0 : ∫⁻ s in A0, f s ∂(μ'.restrict A2ᶜ) +
      ∫⁻ s in A0ᶜ, f s ∂(μ'.restrict A2ᶜ) = ∫⁻ s, f s ∂(μ'.restrict A2ᶜ) :=
    lintegral_add_compl f hA0m
  have hrestrictA0 : ∫⁻ s in A0, f s ∂(μ'.restrict A2ᶜ) = ∫⁻ s in A0, f s ∂μ' := by
    rw [Measure.restrict_restrict hA0m, Set.inter_eq_left.mpr hA0_sub]
  have hrestrictA0c : ∫⁻ s in A0ᶜ, f s ∂(μ'.restrict A2ᶜ) = ∫⁻ s in A1, f s ∂μ' := by
    rw [Measure.restrict_restrict hA0m.compl, hA1eq]
  have hA2c_eq : ∫⁻ s, f s ∂(μ'.restrict A2ᶜ) = ∫⁻ s in A2ᶜ, f s ∂μ' := rfl
  have hsplit1 : ∫⁻ s in A0, f s ∂μ' + ∫⁻ s in A1, f s ∂μ' =
      ∫⁻ s in A2ᶜ, f s ∂μ' := by
    rw [← hrestrictA0, ← hrestrictA0c, ← hA2c_eq]
    exact hcompA0
  have hsplit2 : ∫⁻ s, f s ∂μ' =
      ∫⁻ s in A0, f s ∂μ' + (∫⁻ s in A1, f s ∂μ' + ∫⁻ s in A2, f s ∂μ') := by
    rw [← hcompA2]
    have h1 : ∫⁻ s in A2ᶜ, f s ∂μ' = ∫⁻ s in A0, f s ∂μ' + ∫⁻ s in A1, f s ∂μ' :=
      hsplit1.symm
    rw [h1]
    abel
  have hA0_bound : ∫⁻ s in A0, f s ∂μ' = (2 : ℝ≥0∞)⁻¹ * μn {x} := by
    have hconst : ∫⁻ s in A0, f s ∂μ' = ∫⁻ s in A0, f 0 ∂μ' := by
      refine setLIntegral_congr_fun hA0m ?_
      intro s hs
      rw [Set.mem_singleton_iff.mp hs]
    rw [hconst, setLIntegral_const]
    have hf0 : f 0 = μn {x} := by simp [f]
    rw [hf0, hmass0]
    rw [mul_comm]
  have hA1_bound : ∫⁻ s in A1, f s ∂μ' ≤
      μn (Metric.closedBall x ε \ {x}) * μ' A1 := by
    have hpoint : ∀ s ∈ A1, f s ≤ μn (Metric.closedBall x ε \ {x}) := by
      intro s hs
      have hsne : s ≠ 0 := hs.1
      have hsnorm : ‖s‖ ≤ ε := hs.2
      have hmemC : x - s ∈ Metric.closedBall x ε := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : x - s - x = -s := by abel
        rw [hsub, norm_neg]
        exact hsnorm
      have hne : x - s ≠ x := by
        intro h
        apply hsne
        have h' : x + 0 = x + s := by
          have h1 : x - s + s = x + s := by rw [h]
          simpa using h1
        exact (add_left_cancel h').symm
      have hsub : ({x - s} : Set (EuclideanSpace ℝ (Fin d))) ⊆
          Metric.closedBall x ε \ {x} := by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨hmemC, hne⟩
      exact measure_mono hsub
    calc ∫⁻ s in A1, f s ∂μ' ≤
          ∫⁻ s in A1, μn (Metric.closedBall x ε \ {x}) ∂μ' :=
          setLIntegral_mono' hA1m hpoint
      _ = μn (Metric.closedBall x ε \ {x}) * μ' A1 := setLIntegral_const _ _
  have hA2_bound : ∫⁻ s in A2, f s ∂μ' ≤ μ' A2 := by
    have hpoint : ∀ s ∈ A2, f s ≤ 1 := by
      intro s hs
      have h1 : μn {x - s} ≤ μn Set.univ := measure_mono (Set.subset_univ _)
      simpa only [measure_univ] using h1
    calc ∫⁻ s in A2, f s ∂μ' ≤ ∫⁻ s in A2, (1 : ℝ≥0∞) ∂μ' :=
          setLIntegral_mono' hA2m hpoint
      _ = μ' A2 := by simp
  have hA1_le_half : μ' A1 ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hsub : A1 ⊆ ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by
      intro s hs
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact hs.1
    have hmono : μ' A1 ≤ μ' ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ :=
      measure_mono hsub
    have hcompl : μ' ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ = (2 : ℝ≥0∞)⁻¹ := by
      rw [measure_compl (measurableSet_singleton 0) (by simp), measure_univ, hmass0]
      norm_num
    exact le_trans hmono (le_of_eq hcompl)
  have hCsplit : μn (Metric.closedBall x ε) =
      μn {x} + μn (Metric.closedBall x ε \ {x}) := by
    have hxsub : ({x} : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall x ε := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [Metric.mem_closedBall, dist_self]
      linarith
    have hunion : Metric.closedBall x ε = {x} ∪ (Metric.closedBall x ε \ {x}) := by
      ext y
      constructor
      · intro hy
        by_cases hyx : y = x
        · exact Or.inl (Set.mem_singleton_iff.mpr hyx)
        · exact Or.inr ⟨hy, fun h => hyx (Set.mem_singleton_iff.mp h)⟩
      · rintro (hy | hy)
        · exact hxsub hy
        · exact hy.1
    have hdisj : Disjoint ({x} : Set (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall x ε \ {x}) := by
      rw [Set.disjoint_left]
      intro y hy hy'
      exact hy'.2 hy
    nth_rewrite 1 [hunion]
    exact measure_union hdisj (Metric.isClosed_closedBall.measurableSet.diff
      (measurableSet_singleton x))
  have hA1_le : ∫⁻ s in A1, f s ∂μ' ≤
      (2 : ℝ≥0∞)⁻¹ * μn (Metric.closedBall x ε \ {x}) := by
    calc ∫⁻ s in A1, f s ∂μ' ≤ μn (Metric.closedBall x ε \ {x}) * μ' A1 := hA1_bound
      _ = μ' A1 * μn (Metric.closedBall x ε \ {x}) := mul_comm _ _
      _ ≤ (2 : ℝ≥0∞)⁻¹ * μn (Metric.closedBall x ε \ {x}) := by gcongr
  calc μ {x} = ∫⁻ s, f s ∂μ' := hconv_mass
    _ = ∫⁻ s in A0, f s ∂μ' +
          (∫⁻ s in A1, f s ∂μ' + ∫⁻ s in A2, f s ∂μ') := hsplit2
    _ ≤ (2 : ℝ≥0∞)⁻¹ * μn {x} +
          ((2 : ℝ≥0∞)⁻¹ * μn (Metric.closedBall x ε \ {x}) + μ' A2) := by
        rw [hA0_bound]
        gcongr
    _ = (2 : ℝ≥0∞)⁻¹ * (μn {x} + μn (Metric.closedBall x ε \ {x})) + μ' A2 := by ring
    _ = (2 : ℝ≥0∞)⁻¹ * μn (Metric.closedBall x ε) + μ' {s | ε < ‖s‖} := by
        rw [← hCsplit]

/-- A measure of total mass `log 2` supported in an additive half-space not containing the origin
has a compound Poisson law with mass `1/2` at the origin. -/
private lemma compoundPoisson_singleton_zero_of_halfspace_mass_log_two
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ] {i : Fin d} {σ : ℝ}
    (hadd : ∀ x y : EuclideanSpace ℝ (Fin d), 0 < σ * x i → 0 < σ * y i →
      0 < σ * (x + y) i)
    (hsupp : ρ {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i}ᶜ = 0)
    (hmass : ρ Set.univ = ENNReal.ofReal (Real.log 2)) :
    ρ.compoundPoisson {0} = (2 : ℝ≥0∞)⁻¹ := by
  rw [compoundPoisson_singleton_zero_of_support_halfspace hadd hsupp]
  have hreal : ρ.real Set.univ = Real.log 2 := by
    rw [Measure.real, hmass, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  rw [hreal]
  have hexp : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hexp]
  have h2 : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  exact h2

/-- A sequence of finite measures with mass `log 2` supported in shrinking balls has compound
Poisson laws whose characteristic functions converge to `1`. -/
private lemma tendsto_charFun_compoundPoisson_one_of_support_radius
    (ρ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    (hρfin : ∀ n, IsFiniteMeasure (ρ n))
    (hρsupp : ∀ n, ρ n {x : EuclideanSpace ℝ (Fin d) | 1 / ((n : ℝ) + 1) ≤ ‖x‖} = 0)
    (hmass : ∀ n, ρ n Set.univ = ENNReal.ofReal (Real.log 2))
    (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n => charFun (ρ n).compoundPoisson u) atTop (𝓝 1) := by
  have hz_bound : ∀ n : ℕ, ‖∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ρ n‖ ≤
      (‖u‖ / ((n : ℝ) + 1)) * Real.log 2 := by
    intro n
    have hfin : IsFiniteMeasure (ρ n) := hρfin n
    have hsupp_ae : ∀ᵐ x ∂ρ n, ‖x‖ ≤ 1 / ((n : ℝ) + 1) := by
      have hzero : ρ n ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ < 1 / ((n : ℝ) + 1)})ᶜ = 0 := by
        have hset : ({x : EuclideanSpace ℝ (Fin d) | ‖x‖ < 1 / ((n : ℝ) + 1)})ᶜ =
            {x : EuclideanSpace ℝ (Fin d) | 1 / ((n : ℝ) + 1) ≤ ‖x‖} := by
          ext x; simp [not_lt]
        rw [hset]
        exact hρsupp n
      filter_upwards [ae_mem_of_compl_eq_zero hzero] with x hx
      exact le_of_lt hx
    have hbound_ae : ∀ᵐ x ∂ρ n, ‖cexp (⟪u, x⟫ * I) - 1‖ ≤ ‖u‖ / ((n : ℝ) + 1) := by
      filter_upwards [hsupp_ae] with x hx
      have h1 : ‖cexp (⟪u, x⟫ * I) - 1‖ ≤ |⟪u, x⟫| := by
        have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (⟪u, x⟫ : ℝ))
        simpa [mul_comm] using h
      calc ‖cexp (⟪u, x⟫ * I) - 1‖ ≤ |⟪u, x⟫| := h1
        _ ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
        _ ≤ ‖u‖ * (1 / ((n : ℝ) + 1)) := by gcongr
        _ = ‖u‖ / ((n : ℝ) + 1) := by ring
    calc ‖∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ρ n‖
        ≤ (‖u‖ / ((n : ℝ) + 1)) * (ρ n).real Set.univ :=
          norm_integral_le_of_norm_le_const hbound_ae
      _ = (‖u‖ / ((n : ℝ) + 1)) * Real.log 2 := by
          congr 1
          rw [Measure.real, hmass n, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  have hz_tendsto : Tendsto (fun n : ℕ =>
      ‖∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ρ n‖) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun n : ℕ => (‖u‖ * Real.log 2) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop := by
        refine tendsto_atTop.2 fun b => ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (b + 1)
        refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
        have hn' : b + 1 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
        linarith
      exact tendsto_bdd_div_atTop_nhds_zero
        (f := fun _ : ℕ => ‖u‖ * Real.log 2) (g := fun n : ℕ => ((n : ℝ) + 1))
        (b := ‖u‖ * Real.log 2) (B := ‖u‖ * Real.log 2)
        (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl) hden
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
      calc ‖∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ρ n‖
          ≤ (‖u‖ / ((n : ℝ) + 1)) * Real.log 2 := hz_bound n
        _ = ‖u‖ * Real.log 2 / ((n : ℝ) + 1) := by ring) hcomp
  have hz : Tendsto (fun n : ℕ => ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ρ n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hz_tendsto
  have hchar_eq : ∀ n : ℕ, charFun (ρ n).compoundPoisson u =
      cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ρ n) := by
    intro n
    have hfin : IsFiniteMeasure (ρ n) := hρfin n
    exact charFun_compoundPoisson (ρ n) u
  have h1 : Tendsto (fun n : ℕ => cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ρ n))
      atTop (𝓝 1) := by
    have := (Complex.continuous_exp.tendsto (0 : ℂ)).comp hz
    simpa [Function.comp_def] using this
  have hchar_eq' : (fun n : ℕ => charFun (ρ n).compoundPoisson u) =
      fun n : ℕ => cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ρ n) := funext hchar_eq
  rw [hchar_eq']
  exact h1

/-- Closed balls of radii `1/(n+1)` around a point converge in measure to its singleton. -/
private lemma tendsto_measure_closedBall_inv_nat {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ => μ (Metric.closedBall x (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (μ {x})) := by
  let C : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n =>
    Metric.closedBall x (1 / ((n : ℝ) + 1))
  have hCmeas : ∀ n, NullMeasurableSet (C n) μ := fun n =>
    (Metric.isClosed_closedBall).measurableSet.nullMeasurableSet
  have hCanti : Antitone C := by
    intro m n hmn y hy
    rw [Metric.mem_closedBall] at hy ⊢
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hden_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hden_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ hden_n hden_m]
      linarith
    exact le_trans hy hle
  have hCinter : (⋂ n : ℕ, C n) = {x} := by
    ext y
    constructor
    · intro hy
      rw [Set.mem_iInter] at hy
      have hdist_zero : dist y x = 0 := by
        by_contra hne
        have hpos : 0 < dist y x := by
          rw [dist_pos]
          intro hyx
          exact hne (by rw [hyx, dist_self])
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / dist y x)
        have hN' : (1 : ℝ) / dist y x < (N : ℝ) + 1 := by linarith
        have hmul : (1 : ℝ) < ((N : ℝ) + 1) * dist y x := (div_lt_iff₀ hpos).mp hN'
        have hlt : 1 / ((N : ℝ) + 1) < dist y x := by
          rw [div_lt_iff₀ (by positivity)]
          linarith
        have hyC := hy N
        rw [Metric.mem_closedBall] at hyC
        linarith
      exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp hdist_zero)
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [Set.mem_iInter]
      intro n
      rw [Metric.mem_closedBall, dist_self]
      positivity
  have hCfin : ∃ n, μ (C n) ≠ ∞ := ⟨0, measure_ne_top μ _⟩
  have ht : Tendsto (fun n => μ (C n)) atTop (𝓝 (μ {x})) := by
    have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := C) hCmeas hCanti hCfin
    have h2 : Tendsto (fun n => μ (C n)) atTop (𝓝 (μ (⋂ n, C n))) := by
      simpa [Function.comp_def] using h1
    rwa [hCinter] at h2
  change Tendsto (fun n : ℕ => μ (Metric.closedBall x (1 / ((n : ℝ) + 1)))) atTop (𝓝 (μ {x}))
  exact ht

/-- If the Lévy measure has infinite total mass, the law has no atoms. -/
private lemma forall_singleton_eq_zero_of_levy_univ_eq_top
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {T : LevyTriple d}
    (h : HasCharacteristics μ T) (hinf : T.levy Set.univ = ∞) :
    ∀ x, μ {x} = 0 := by
  have hμprob : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasCharacteristics h
  have hν : T.levy.IsLevyMeasure := T.isLevyMeasure
  have hsig : SigmaFinite T.levy := sigmaFinite_of_isLevyMeasure hν
  obtain ⟨i, σ, hσsign, hHinf⟩ := exists_coord_sign_levy_halfspace_infinite hν hinf
  have hHmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i} := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) => σ * x i :=
      continuous_const.mul (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) i)
    exact (isOpen_lt continuous_const hcont).measurableSet
  have hadd : ∀ x y : EuclideanSpace ℝ (Fin d), 0 < σ * x i → 0 < σ * y i →
      0 < σ * (x + y) i := by
    intro x y hx hy
    simp only [PiLp.add_apply]
    nlinarith
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n =>
    {x | 0 < σ * x i} ∩ {x | ‖x‖ < r n}
  have hrpos : ∀ n, 0 < r n := fun n => by unfold r; positivity
  have hrmono : ∀ n, r n ≤ 1 := fun n => by
    unfold r
    rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hSmeas : ∀ n, MeasurableSet (S n) := fun n =>
    hHmeas.inter (isOpen_lt continuous_norm continuous_const).measurableSet
  have hSinf : ∀ n, T.levy (S n) = ∞ := fun n =>
    levy_halfspace_inter_ball_eq_top hν hHinf (hrpos n)
  choose B hBsub hBmeas hBge hBfin using fun n : ℕ =>
    exists_measurable_subset_measure_ge (hSmeas n) (hSinf n) (Real.log 2)
  let α : ℕ → ℝ := fun n => Real.log 2 / (T.levy (B n)).toReal
  let ν' : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun n =>
    ENNReal.ofReal (α n) • T.levy.restrict (B n)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htpos : ∀ n, 0 < (T.levy (B n)).toReal := fun n =>
    lt_of_lt_of_le hlog2pos (hBge n)
  have hαpos : ∀ n, 0 < α n := fun n => div_pos hlog2pos (htpos n)
  have hαle : ∀ n, α n ≤ 1 := by
    intro n
    unfold α
    rw [div_le_one (htpos n)]
    exact hBge n
  have hν'fin : ∀ n, IsFiniteMeasure (ν' n) := by
    intro n
    constructor
    unfold ν'
    rw [Measure.smul_apply, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hBfin n)
  have hν'mass : ∀ n, ν' n Set.univ = ENNReal.ofReal (Real.log 2) := by
    intro n
    have htne : (T.levy (B n)).toReal ≠ 0 := (htpos n).ne'
    have hBreal : T.levy (B n) = ENNReal.ofReal ((T.levy (B n)).toReal) :=
      (ENNReal.ofReal_toReal (ne_of_lt (hBfin n))).symm
    unfold ν'
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    rw [hBreal, ← ENNReal.ofReal_mul (hαpos n).le]
    congr 1
    unfold α
    field_simp [htne]
  have hν'le : ∀ n, ν' n ≤ T.levy := by
    intro n
    refine le_trans ?_ (Measure.restrict_le_self (s := B n))
    unfold ν'
    rw [Measure.le_iff']
    intro t
    rw [Measure.smul_apply, smul_eq_mul]
    have hc : ENNReal.ofReal (α n) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hαle n)
    calc ENNReal.ofReal (α n) * (T.levy.restrict (B n)) t
        ≤ 1 * (T.levy.restrict (B n)) t := by gcongr
      _ = (T.levy.restrict (B n)) t := one_mul _
  have hν'suppH : ∀ n, ν' n {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i}ᶜ = 0 := by
    intro n
    unfold ν'
    rw [Measure.smul_apply, smul_eq_mul]
    have hzero : (T.levy.restrict (B n)) {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i}ᶜ = 0 := by
      rw [Measure.restrict_apply hHmeas.compl]
      have hempty : B n ∩ {x : EuclideanSpace ℝ (Fin d) | 0 < σ * x i}ᶜ = ∅ := by
        ext x
        constructor
        · rintro ⟨hxB, hxH⟩
          exact hxH (hBsub n hxB).1
        · intro h; simp at h
      rw [Set.inter_comm, hempty, measure_empty]
    rw [hzero, mul_zero]
  have hballmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hν'ball : ∀ n, ν' n {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}ᶜ = 0 := by
    intro n
    unfold ν'
    rw [Measure.smul_apply, smul_eq_mul]
    have hzero : (T.levy.restrict (B n)) {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}ᶜ = 0 := by
      rw [Measure.restrict_apply hballmeas.compl]
      have hempty : B n ∩ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}ᶜ = ∅ := by
        ext x
        constructor
        · rintro ⟨hxB, hxBc⟩
          have hlt : ‖x‖ < r n := (hBsub n hxB).2
          exact hxBc (le_trans hlt.le (hrmono n))
        · intro h; simp at h
      rw [Set.inter_comm, hempty, measure_empty]
    rw [hzero, mul_zero]
  have hge_meas : ∀ n, MeasurableSet {x : EuclideanSpace ℝ (Fin d) | r n ≤ ‖x‖} := fun n =>
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hν'suppr : ∀ n, ν' n {x : EuclideanSpace ℝ (Fin d) | r n ≤ ‖x‖} = 0 := by
    intro n
    unfold ν'
    rw [Measure.smul_apply, smul_eq_mul]
    have hzero : (T.levy.restrict (B n)) {x : EuclideanSpace ℝ (Fin d) | r n ≤ ‖x‖} = 0 := by
      rw [Measure.restrict_apply (hge_meas n)]
      have hempty : B n ∩ {x : EuclideanSpace ℝ (Fin d) | r n ≤ ‖x‖} = ∅ := by
        ext x
        constructor
        · rintro ⟨hxB, hxr⟩
          have hlt : ‖x‖ < r n := (hBsub n hxB).2
          exact (not_lt_of_ge hxr) hlt
        · intro h; simp at h
      rw [Set.inter_comm, hempty, measure_empty]
    rw [hzero, mul_zero]
  -- the approximating laws
  choose μn hμn using fun n : ℕ => exists_hasCharacteristics (residualTriple T (ν' n))
  let μn' : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun n => (ν' n).compoundPoisson
  have hμn_prob : ∀ n, IsProbabilityMeasure (μn n) := fun n => (hμn n).1
  have hμn_char : ∀ n, HasCharacteristics (μn n) (residualTriple T (ν' n)) := fun n => (hμn n).2
  have hμn'_prob : ∀ n, IsProbabilityMeasure (μn' n) := by
    intro n
    have hfin := hν'fin n
    exact isProbabilityMeasure_compoundPoisson (ν' n)
  have hμn'_0 : ∀ n, μn' n {0} = (2 : ℝ≥0∞)⁻¹ := by
    intro n
    have hfin := hν'fin n
    exact compoundPoisson_singleton_zero_of_halfspace_mass_log_two hadd (hν'suppH n) (hν'mass n)
  have hconv : ∀ n, μ = μn n ∗ μn' n := by
    intro n
    have hμn_prob_n := hμn_prob n
    have hμn'_prob_n := hμn'_prob n
    have hν'f := hν'fin n
    have hchar : ∀ u, charFun μ u = charFun (μn n ∗ μn' n) u := by
      intro u
      rw [charFun_eq_cexp_levyExponent h u, charFun_conv, charFun_eq_cexp_levyExponent (hμn_char n) u,
        charFun_compoundPoisson, ← Complex.exp_add]
      congr 1
      exact levyExponent_eq_residual_add (T := T) (ν' := ν' n) (hν'le n) (hν'ball n) u
    exact Measure.ext_of_charFun (funext hchar)
  have hμn'_char : ∀ u, Tendsto (fun n => charFun (μn' n) u) atTop (𝓝 1) := fun u =>
    tendsto_charFun_compoundPoisson_one_of_support_radius ν' hν'fin
      (fun n => by simpa [r] using hν'suppr n) hν'mass u
  have hμn_char_tendsto : ∀ u, Tendsto (fun n => charFun (μn n) u) atTop (𝓝 (charFun μ u)) := by
    intro u
    have hμn'_u : Tendsto (fun n => charFun (μn' n) u) atTop (𝓝 1) := hμn'_char u
    have hnorm1 : Tendsto (fun n => ‖1 - charFun (μn' n) u‖) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n => (1 : ℂ) - charFun (μn' n) u) atTop (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub hμn'_u
      have h := hsub.norm
      simpa using h
    have hdiff : Tendsto (fun n => ‖charFun (μn n) u - charFun μ u‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => norm_nonneg _) ?_ hnorm1
      intro n
      have hμn_prob_n := hμn_prob n
      have hprod : charFun μ u = charFun (μn n) u * charFun (μn' n) u := by
        rw [hconv n, charFun_conv]
      have hre : charFun (μn n) u - charFun μ u =
          charFun (μn n) u * (1 - charFun (μn' n) u) := by
        rw [hprod]; ring
      rw [hre, norm_mul]
      have hle1 : ‖charFun (μn n) u‖ ≤ 1 := norm_charFun_le_one u
      calc ‖charFun (μn n) u‖ * ‖1 - charFun (μn' n) u‖
          ≤ 1 * ‖1 - charFun (μn' n) u‖ := by gcongr
        _ = ‖1 - charFun (μn' n) u‖ := one_mul _
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hdiff
  let μP : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := Measure.toProbabilityMeasure μ
  let μnP : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun n => Measure.toProbabilityMeasure (μn n)
  let μn'P : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun n => Measure.toProbabilityMeasure (μn' n)
  let diracP : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    Measure.toProbabilityMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
  have hμn_weak : Tendsto μnP atTop (𝓝 μP) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun u => ?_
    change Tendsto (fun n => charFun (μn n) u) atTop (𝓝 (charFun μ u))
    exact hμn_char_tendsto u
  have hμn'_weak : Tendsto μn'P atTop (𝓝 diracP) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun u => ?_
    change Tendsto (fun n => charFun (μn' n) u) atTop
      (𝓝 (charFun (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) u))
    simpa [charFun_dirac] using hμn'_char u
  have hμn'_tail : ∀ ε > 0, Tendsto (fun n => μn' n {s : EuclideanSpace ℝ (Fin d) | ε < ‖s‖})
      atTop (𝓝 0) := by
    intro ε hε
    let F : Set (EuclideanSpace ℝ (Fin d)) := {s | ε ≤ ‖s‖}
    have hFclosed : IsClosed F := isClosed_le continuous_const continuous_norm
    have hport : atTop.limsup (fun n => μn' n F) ≤
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) F := by
      have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμn'_weak hFclosed
      simpa [μn'P, diracP] using h
    have hdiracF : (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) F = 0 := by
      rw [Measure.dirac_apply]
      have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ F := by
        simp only [F, Set.mem_ofPred_eq, norm_zero]
        linarith
      simp [h0]
    have hlimsupF : atTop.limsup (fun n => μn' n F) ≤ 0 := by
      rwa [hdiracF] at hport
    have hleF : ∀ n, μn' n {s : EuclideanSpace ℝ (Fin d) | ε < ‖s‖} ≤ μn' n F := by
      intro n
      refine measure_mono ?_
      intro s hs
      simp only [F, Set.mem_ofPred_eq] at hs ⊢
      exact le_of_lt hs
    have hlimsup_b : atTop.limsup
        (fun n => μn' n {s : EuclideanSpace ℝ (Fin d) | ε < ‖s‖}) ≤ 0 := by
      refine le_trans ?_ hlimsupF
      refine Filter.limsup_le_limsup (Eventually.of_forall hleF)
        ⟨0, fun a _ => zero_le⟩
        ⟨⊤, Eventually.of_forall fun _ => le_top⟩
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    have hcob : atTop.IsCoboundedUnder (· ≤ ·)
        (fun n => μn' n {s : EuclideanSpace ℝ (Fin d) | ε < ‖s‖}) :=
      ⟨0, fun a _ => zero_le⟩
    have hbdd : atTop.IsBoundedUnder (· ≤ ·)
        (fun n => μn' n {s : EuclideanSpace ℝ (Fin d) | ε < ‖s‖}) :=
      ⟨⊤, Eventually.of_forall fun _ => le_top⟩
    exact (Filter.limsup_le_iff' hcob hbdd).mp hlimsup_b η hη
  have hkey : ∀ x (ε : ℝ), 0 < ε →
      μ {x} ≤ (2 : ℝ≥0∞)⁻¹ * μ (Metric.closedBall x ε) := by
    intro x ε hε
    let C : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x ε
    have hCne : μ C ≠ ∞ := measure_ne_top μ C
    have hineq : ∀ n, μ {x} ≤ (2 : ℝ≥0∞)⁻¹ * μn n C + μn' n {s | ε < ‖s‖} := by
      intro n
      exact conv_singleton_le_half_closedBall_add_tail hμprob (hμn_prob n) (hμn'_prob n)
        (hconv n) (hμn'_0 n) hε
    have hineq_real : ∀ n, (μ {x}).toReal ≤
        (1 / 2) * (μn n C).toReal + (μn' n {s | ε < ‖s‖}).toReal := by
      intro n
      have hprodne : (2 : ℝ≥0∞)⁻¹ * μn n C ≠ ∞ :=
        ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
      have htailne : μn' n {s : EuclideanSpace ℝ (Fin d) | ε < ‖s‖} ≠ ∞ :=
        measure_ne_top _ _
      have hsumne : (2 : ℝ≥0∞)⁻¹ * μn n C + μn' n {s | ε < ‖s‖} ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨hprodne, htailne⟩
      have h1 := ENNReal.toReal_mono hsumne (hineq n)
      rw [ENNReal.toReal_add hprodne htailne, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h1
      norm_num at h1
      exact h1
    have ha_eventually : ∀ δ > 0, ∀ᶠ n in atTop,
        (μn n C).toReal ≤ (μ C).toReal + δ := by
      intro δ hδ
      have hCclosed : IsClosed C := Metric.isClosed_closedBall
      have hlim : atTop.limsup (fun n => μn n C) ≤ μ C := by
        have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμn_weak hCclosed
        simpa [μnP, μP] using h
      have hcob : atTop.IsCoboundedUnder (· ≤ ·) (fun n => μn n C) :=
        ⟨0, fun a _ => zero_le⟩
      have hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun n => μn n C) :=
        ⟨⊤, Eventually.of_forall fun _ => le_top⟩
      have hy : μ C < ENNReal.ofReal ((μ C).toReal + δ) := by
        calc μ C = ENNReal.ofReal (μ C).toReal := (ENNReal.ofReal_toReal hCne).symm
          _ < ENNReal.ofReal ((μ C).toReal + δ) :=
              (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < (μ C).toReal + δ)).mpr
                (by linarith)
      have hev := (Filter.limsup_le_iff' hcob hbdd).mp hlim
        (ENNReal.ofReal ((μ C).toReal + δ)) hy
      filter_upwards [hev] with n hn
      have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
      rwa [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (μ C).toReal + δ)] at hfin
    have hb_real : Tendsto (fun n => (μn' n {s : EuclideanSpace ℝ (Fin d) | ε < ‖s‖}).toReal)
        atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _)
        ENNReal.zero_ne_top).mpr (hμn'_tail ε hε)
    have hreal_le : (μ {x}).toReal ≤ (1 / 2) * (μ C).toReal :=
      real_le_half_of_le_add_tendsto_zero hineq_real ha_eventually hb_real
    have hprod_fin : (2 : ℝ≥0∞)⁻¹ * μ C ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) hCne
    have hprod_real : ((2 : ℝ≥0∞)⁻¹ * μ C).toReal = (1 / 2) * (μ C).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    have hreal_le' : (μ {x}).toReal ≤ ((2 : ℝ≥0∞)⁻¹ * μ C).toReal := by
      rwa [hprod_real]
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ {x}) hprod_fin).mp hreal_le'
  intro x
  have hhalf : μ {x} ≤ (2 : ℝ≥0∞)⁻¹ * μ {x} := by
    let C : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n =>
      Metric.closedBall x (1 / ((n : ℝ) + 1))
    have hrpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hle_n : ∀ n, μ {x} ≤ (2 : ℝ≥0∞)⁻¹ * μ (C n) := fun n => hkey x _ (hrpos n)
    have hC_tendsto : Tendsto (fun n => μ (C n)) atTop (𝓝 (μ {x})) :=
      tendsto_measure_closedBall_inv_nat x
    have hC_real_tendsto : Tendsto (fun n => (μ (C n)).toReal) atTop (𝓝 (μ {x}).toReal) :=
      (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top μ _) (measure_ne_top μ {x})).mpr
        hC_tendsto
    have ha_ev : ∀ δ > 0, ∀ᶠ n in atTop, (μ (C n)).toReal ≤ (μ {x}).toReal + δ := by
      intro δ hδ
      rw [Metric.tendsto_atTop] at hC_real_tendsto
      obtain ⟨N, hN⟩ := hC_real_tendsto δ hδ
      refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
      have hdist := hN n hn
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).2]
    have hineq_n : ∀ n, (μ {x}).toReal ≤ (1 / 2) * (μ (C n)).toReal + 0 := by
      intro n
      have h := hle_n n
      have hprodne : (2 : ℝ≥0∞)⁻¹ * μ (C n) ≠ ∞ :=
        ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ _)
      have ht := ENNReal.toReal_mono hprodne h
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at ht
      norm_num at ht
      simpa using ht
    have hreal_half : (μ {x}).toReal ≤ (1 / 2) * (μ {x}).toReal :=
      real_le_half_of_le_add_tendsto_zero hineq_n ha_ev tendsto_const_nhds
    have hprod_fin : (2 : ℝ≥0∞)⁻¹ * μ {x} ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ {x})
    have hprod_real : ((2 : ℝ≥0∞)⁻¹ * μ {x}).toReal = (1 / 2) * (μ {x}).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    have hreal_half' : (μ {x}).toReal ≤ ((2 : ℝ≥0∞)⁻¹ * μ {x}).toReal := by
      rw [hprod_real]
      exact hreal_half
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ {x}) hprod_fin).mp hreal_half'
  have hreal_half : (μ {x}).toReal ≤ (1 / 2) * (μ {x}).toReal := by
    have hprod_fin : (2 : ℝ≥0∞)⁻¹ * μ {x} ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ {x})
    have ht := ENNReal.toReal_mono hprod_fin hhalf
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at ht
    norm_num at ht
    exact ht
  have hreal_zero : (μ {x}).toReal = 0 := by
    linarith [ENNReal.toReal_nonneg (a := μ {x})]
  rcases (ENNReal.toReal_eq_zero_iff (μ {x})).mp hreal_zero with hzero | htop
  · exact hzero
  · exact absurd htop (measure_ne_top μ {x})

/-- [kallenberg2021], Proposition 7.16. -/
theorem HasCharacteristics.forall_singleton_eq_zero_iff {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T : LevyTriple d} (h : HasCharacteristics μ T) :
    (∀ x, μ {x} = 0) ↔ T.cov ≠ 0 ∨ T.levy Set.univ = ∞ := by
  constructor
  · intro hzero
    by_contra hnot
    push Not at hnot
    obtain ⟨hcov, hfin⟩ := hnot
    obtain ⟨x, hx⟩ := exists_singleton_ne_zero_of_cov_eq_zero_and_finite h hcov hfin
    exact hx (hzero x)
  · rintro (hcov | hinf)
    · exact forall_singleton_eq_zero_of_cov_ne_zero h hcov
    · exact forall_singleton_eq_zero_of_levy_univ_eq_top h hinf

end Kallenberg.Internal.InfinitelyDivisible
