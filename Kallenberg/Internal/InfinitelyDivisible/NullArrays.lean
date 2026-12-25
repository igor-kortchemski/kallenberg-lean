/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Kallenberg.Internal.InfinitelyDivisible.Approximation
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
public import Kallenberg.Internal.InfinitelyDivisible.Closure
public import Kallenberg.Internal.InfinitelyDivisible.Necessity
public import Mathlib.Probability.HasLawExists

/-! # Auxiliary results ([kallenberg2021], 7.11, 7.13 and 7.14)

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.NullArrays`. -/

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.style.longFile 0

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg
open scoped Topology ENNReal NNReal RealInnerProductSpace Nat

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-! ### Compound Poisson rows -/

/-- The Lévy triple of a sum of independent compound Poisson laws with finite characteristic
measures `ν j`: zero Gaussian covariance, drift the integral of `x` over the unit ball against
`∑ j, ν j`, and Lévy measure `∑ j, ν j` restricted off the origin. -/
noncomputable def null_rowLevyTriple {k : ℕ}
    (ν : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (hν : ∀ j, IsFiniteMeasure (ν j))
    (b : EuclideanSpace ℝ (Fin d)) : LevyTriple d where
  cov := 0
  drift := b + ∫ x in {x | ‖x‖ ≤ 1}, x ∂(Measure.sum ν)
  levy := (Measure.sum ν).restrict {0}ᶜ
  posSemidef := Matrix.PosSemidef.zero
  isLevyMeasure := by
    haveI : ∀ j, IsFiniteMeasure (ν j) := hν
    haveI : IsFiniteMeasure (Measure.sum ν) := by
      constructor
      rw [Measure.sum_fintype, Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr (fun j _ => measure_lt_top (ν j) Set.univ)
    constructor
    · rw [Measure.restrict_apply (measurableSet_singleton 0)]
      simp
    · have h1 : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂((Measure.sum ν).restrict {0}ᶜ) ≤
          ∫⁻ _x, (1 : ℝ≥0∞) ∂((Measure.sum ν).restrict {0}ᶜ) :=
        lintegral_mono fun x => min_le_right _ _
      have h2 : ∫⁻ _x, (1 : ℝ≥0∞) ∂((Measure.sum ν).restrict {0}ᶜ) =
          (Measure.sum ν) {0}ᶜ := by
        rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
      refine lt_of_le_of_lt h1 ?_
      rw [h2]
      exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top _ _)

private lemma null_integral_restrict_compl_zero {E F : Type*} [MeasurableSpace E] [Zero E]
    [MeasurableSingletonClass E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure E} [IsFiniteMeasure μ]
    {f : E → F} (hf0 : f 0 = 0) :
    ∫ x, f x ∂(μ.restrict {0}ᶜ) = ∫ x, f x ∂μ := by
  calc
    ∫ x, f x ∂(μ.restrict {0}ᶜ) = ∫ x in {0}ᶜ, f x ∂μ := rfl
    _ = ∫ x, Set.indicator ({0}ᶜ : Set E) f x ∂μ := by
      rw [integral_indicator (measurableSet_singleton (0 : E)).compl]
    _ = ∫ x, f x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x = 0
      · simp [hx, hf0]
      · simp [hx]

private lemma null_integrable_id_restrict_norm_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] {R : ℝ} (_hR : 0 ≤ R) :
    Integrable (id : E → E) (μ.restrict {x | ‖x‖ ≤ R}) := by
  refine Integrable.of_bound continuous_id.aestronglyMeasurable R ?_
  filter_upwards [ae_restrict_mem
    (measurableSet_le continuous_norm.measurable measurable_const)] with x hx
  simpa using hx

/-- The Lévy–Khinchin exponent of a row of translated compound Poisson laws is the translated
integral of the compound Poisson exponent. -/
theorem null_levyExponent_rowLevyTriple {k : ℕ}
    (ν : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (hν : ∀ j, IsFiniteMeasure (ν j))
    (b u : EuclideanSpace ℝ (Fin d)) :
    levyExponent (null_rowLevyTriple ν hν b) u =
      ⟪u, b⟫ * I + ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂(Measure.sum ν) := by
  haveI : ∀ j, IsFiniteMeasure (ν j) := hν
  haveI : IsFiniteMeasure (Measure.sum ν) := by
    constructor
    rw [Measure.sum_fintype, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun j _ => measure_lt_top (ν j) Set.univ)
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  have hA : MeasurableSet A := (isClosed_le continuous_norm continuous_const).measurableSet
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      cexp (⟪u, x⟫ * I) - 1) (Measure.sum ν) := by
    refine Integrable.of_bound (by fun_prop) 2 ?_
    refine ae_of_all _ fun x => ?_
    have hnorm : ‖cexp (⟪u, x⟫ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    calc ‖cexp (⟪u, x⟫ * I) - 1‖ ≤ ‖cexp (⟪u, x⟫ * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hnorm, norm_one]; norm_num
  have hgA : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ((⟪u, x⟫ : ℝ) : ℂ) * I)
      ((Measure.sum ν).restrict A) := by
    refine Integrable.of_bound (by fun_prop) ‖u‖ ?_
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
    exact (abs_real_inner_le_norm u x).trans
      (mul_le_of_le_one_right (norm_nonneg u) hx)
  have hgint : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      A.indicator (fun y => ((⟪u, y⟫ : ℝ) : ℂ) * I) x) (Measure.sum ν) := by
    rw [integrable_indicator_iff hA]
    exact hgA
  have hint_id := null_integrable_id_restrict_norm_le (Measure.sum ν) (R := 1) zero_le_one
  have hdrift_int : ((⟪u, ∫ x in A, x ∂(Measure.sum ν)⟫ : ℝ) : ℂ) * I =
      ∫ x in A, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂(Measure.sum ν) := by
    have h := complex_inner_integral_eq_integral (A := {x | ‖x‖ ≤ 1}) hint_id u
    rw [real_inner_comm]
    calc ((⟪∫ x in A, x ∂(Measure.sum ν), u⟫ : ℝ) : ℂ) * I
        = ∫ x in A, ((⟪x, u⟫ : ℝ) : ℂ) * I ∂(Measure.sum ν) := by
          simpa [A] using h
      _ = ∫ x in A, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂(Measure.sum ν) := by
          refine setIntegral_congr_fun hA fun x _ => ?_
          rw [real_inner_comm]
  have hker : ∫ x, (cexp (⟪u, x⟫ * I) - 1 -
        A.indicator (fun y => ((⟪u, y⟫ : ℝ) : ℂ) * I) x) ∂(Measure.sum ν).restrict {0}ᶜ =
      ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂(Measure.sum ν) -
        ∫ x in A, ((⟪u, x⟫ : ℝ) : ℂ) * I ∂(Measure.sum ν) := by
    have hzero : (fun x : EuclideanSpace ℝ (Fin d) => cexp (⟪u, x⟫ * I) - 1 -
        A.indicator (fun y => ((⟪u, y⟫ : ℝ) : ℂ) * I) x) 0 = 0 := by
      simp [A]
    rw [null_integral_restrict_compl_zero hzero,
      integral_sub h1 hgint, integral_indicator hA]
  rw [show levyExponent (null_rowLevyTriple ν hν b) u =
      ((⟪u, b + ∫ x in A, x ∂(Measure.sum ν)⟫ : ℝ) : ℂ) * I +
        ∫ x, (cexp (⟪u, x⟫ * I) - 1 -
          A.indicator (fun y => ((⟪u, y⟫ : ℝ) : ℂ) * I) x) ∂
            (null_rowLevyTriple ν hν b).levy by
    unfold levyExponent
    simp [null_rowLevyTriple, A]]
  change ((⟪u, b + ∫ x in A, x ∂(Measure.sum ν)⟫ : ℝ) : ℂ) * I +
      ∫ x, (cexp (⟪u, x⟫ * I) - 1 -
        A.indicator (fun y => ((⟪u, y⟫ : ℝ) : ℂ) * I) x) ∂(Measure.sum ν).restrict {0}ᶜ = _
  rw [hker]
  have hsplit : ((⟪u, b + ∫ x in A, x ∂(Measure.sum ν)⟫ : ℝ) : ℂ) * I =
      (⟪u, b⟫ : ℂ) * I + ((⟪u, ∫ x in A, x ∂(Measure.sum ν)⟫ : ℝ) : ℂ) * I := by
    rw [inner_add_right]
    push_cast
    ring
  rw [hsplit, hdrift_int]
  ring

/-- The truncated covariance of the row triple is the sum of the covariance integrals. -/
theorem null_truncCov_rowLevyTriple {k : ℕ}
    (ν : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (hν : ∀ j, IsFiniteMeasure (ν j))
    (b : EuclideanSpace ℝ (Fin d)) (h : ℝ) (i k' : Fin d) :
    (null_rowLevyTriple ν hν b).truncCov h i k' =
      ∫ x in {x | ‖x‖ ≤ h}, x i * x k' ∂(Measure.sum ν) := by
  haveI : ∀ j, IsFiniteMeasure (ν j) := hν
  haveI : IsFiniteMeasure (Measure.sum ν) := by
    constructor
    rw [Measure.sum_fintype, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun j _ => measure_lt_top (ν j) Set.univ)
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h}
  have hA : MeasurableSet A := (isClosed_le continuous_norm continuous_const).measurableSet
  have h0 : (fun x : EuclideanSpace ℝ (Fin d) =>
      A.indicator (fun y => y i * y k') x) 0 = 0 := by
    simp [A]
  rw [LevyTriple.truncCov, null_rowLevyTriple]
  simp only [Matrix.zero_apply, zero_add]
  change ∫ x in A, x i * x k' ∂(Measure.sum ν).restrict {0}ᶜ =
    ∫ x in A, x i * x k' ∂(Measure.sum ν)
  rw [← integral_indicator hA, ← integral_indicator hA]
  exact null_integral_restrict_compl_zero h0

/-- The truncated drift of a row triple is the drift `b` plus the sum of the truncated drift
integrals. -/
theorem null_truncDrift_rowLevyTriple {k : ℕ}
    (ν : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (hν : ∀ j, IsFiniteMeasure (ν j))
    (b : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    (null_rowLevyTriple ν hν b).truncDrift h =
      b + ∫ x in {x | ‖x‖ ≤ h}, x ∂(Measure.sum ν) := by
  haveI : ∀ j, IsFiniteMeasure (ν j) := hν
  haveI : IsFiniteMeasure (Measure.sum ν) := by
    constructor
    rw [Measure.sum_fintype, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun j _ => measure_lt_top (ν j) Set.univ)
  let A1 : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  let A2 : Set (EuclideanSpace ℝ (Fin d)) := {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}
  let A3 : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}
  let Ah : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h}
  have hA1 : MeasurableSet A1 := (isClosed_le continuous_norm continuous_const).measurableSet
  have hA2 : MeasurableSet A2 :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hA3 : MeasurableSet A3 :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hAh : MeasurableSet Ah := (isClosed_le continuous_norm continuous_const).measurableSet
  have hlevy : ∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S →
      ∫ x in S, x ∂(null_rowLevyTriple ν hν b).levy =
        ∫ x in S, x ∂(Measure.sum ν) := by
    intro S hS
    have h0 : (S.indicator (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) 0 = 0 := by
      simp
    rw [← integral_indicator hS, ← integral_indicator hS]
    exact null_integral_restrict_compl_zero h0
  have hR : (0 : ℝ) ≤ max 1 h := le_trans zero_le_one (le_max_left 1 h)
  have hint1 : IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) A1
      (Measure.sum ν) :=
    (null_integrable_id_restrict_norm_le (Measure.sum ν) (R := max 1 h) hR).mono_measure
      (Measure.restrict_mono (by intro x hx; exact le_trans hx (le_max_left 1 h)) le_rfl)
  have hinth : IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) Ah
      (Measure.sum ν) :=
    (null_integrable_id_restrict_norm_le (Measure.sum ν) (R := max 1 h) hR).mono_measure
      (Measure.restrict_mono (by intro x hx; exact le_trans hx (le_max_right 1 h)) le_rfl)
  have hint2 : IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) A2
      (Measure.sum ν) := hint1.mono_set (by intro x hx; exact hx.2)
  have hint3 : IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) A3
      (Measure.sum ν) := hinth.mono_set (by intro x hx; exact hx.2)
  have hlevy2 := hlevy A2 hA2
  have hlevy3 := hlevy A3 hA3
  -- rewrite the LevyTriple definition
  have hmain : (null_rowLevyTriple ν hν b).truncDrift h =
      b + (∫ x in A1, x ∂(Measure.sum ν)) -
        (∫ x in A2, x ∂(null_rowLevyTriple ν hν b).levy) +
        (∫ x in A3, x ∂(null_rowLevyTriple ν hν b).levy) := rfl
  rw [hmain, hlevy2, hlevy3]
  have hcalc : (∫ x in A1, x ∂(Measure.sum ν)) -
        (∫ x in A2, x ∂(Measure.sum ν)) + (∫ x in A3, x ∂(Measure.sum ν)) =
      ∫ x in Ah, x ∂(Measure.sum ν) := by
    rcases le_total h 1 with hle | hle
    · have hunion : A1 = Ah ∪ A2 := by
        ext x
        simp only [A1, Ah, A2, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro hx
          by_cases hxh : ‖x‖ ≤ h
          · exact Or.inl hxh
          · exact Or.inr ⟨lt_of_not_ge hxh, hx⟩
        · rintro (hx | hx)
          · exact hx.trans hle
          · exact hx.2
      have hdisj : Disjoint Ah A2 := by
        rw [Set.disjoint_left]
        intro x hx hx2
        exact not_lt_of_ge hx hx2.1
      have hAhInt : IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          Ah (Measure.sum ν) := hinth
      have hA2Int : IntegrableOn (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          A2 (Measure.sum ν) := hint2
      have hsum := setIntegral_union hdisj hA2 hAhInt hA2Int
      rw [← hunion] at hsum
      have hsum' : ∫ x in A1, x ∂(Measure.sum ν) =
          ∫ x in Ah, x ∂(Measure.sum ν) + ∫ x in A2, x ∂(Measure.sum ν) := by
        simpa only [id] using hsum
      have hA3empty : A3 = ∅ := by
        ext x
        simp only [A3, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx1, hx2⟩
        linarith
      rw [hA3empty, setIntegral_empty, hsum', add_sub_cancel_right, add_zero]
    · have hunion : Ah = A1 ∪ A3 := by
        ext x
        simp only [Ah, A1, A3, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro hx
          by_cases hx1 : ‖x‖ ≤ 1
          · exact Or.inl hx1
          · exact Or.inr ⟨lt_of_not_ge hx1, hx⟩
        · rintro (hx | hx)
          · exact hx.trans hle
          · exact hx.2
      have hdisj : Disjoint A1 A3 := by
        rw [Set.disjoint_left]
        intro x hx hx3
        exact not_lt_of_ge hx hx3.1
      have hsum := setIntegral_union hdisj hA3 hint1 hint3
      rw [← hunion] at hsum
      have hsum' : ∫ x in Ah, x ∂(Measure.sum ν) =
          ∫ x in A1, x ∂(Measure.sum ν) + ∫ x in A3, x ∂(Measure.sum ν) := by
        simpa only [id] using hsum
      have hA2empty : A2 = ∅ := by
        ext x
        simp only [A2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx1, hx2⟩
        linarith
      rw [hA2empty, setIntegral_empty, sub_zero]
      exact hsum'.symm
  have hAh_eq : Ah = {x | ‖x‖ ≤ h} := rfl
  have hfin : b + (∫ x in A1, x ∂(Measure.sum ν)) -
        (∫ x in A2, x ∂(Measure.sum ν)) + (∫ x in A3, x ∂(Measure.sum ν)) =
      b + ∫ x in Ah, x ∂(Measure.sum ν) := by
    calc
      b + (∫ x in A1, x ∂(Measure.sum ν)) - (∫ x in A2, x ∂(Measure.sum ν)) +
          (∫ x in A3, x ∂(Measure.sum ν))
          = b + ((∫ x in A1, x ∂(Measure.sum ν)) - (∫ x in A2, x ∂(Measure.sum ν)) +
              (∫ x in A3, x ∂(Measure.sum ν))) := by abel
      _ = b + ∫ x in Ah, x ∂(Measure.sum ν) :=
          congrArg (fun v : EuclideanSpace ℝ (Fin d) => b + v) hcalc
  simpa [hAh_eq] using hfin

/-- Characteristic function of a finite sum of shifted, independent compound Poisson vectors. -/
theorem null_charFun_sum_compoundPoisson {k : ℕ}
    (ν : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (hν : ∀ j, IsFiniteMeasure (ν j))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin d)} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) ((ν j).compoundPoisson) P)
    (b : Fin k → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map fun ω ↦ ∑ j, (X j ω + b j)) u =
      cexp (levyExponent (null_rowLevyTriple ν hν (∑ j, b j)) u) := by
  haveI : ∀ j, IsFiniteMeasure (ν j) := hν
  haveI : IsFiniteMeasure (Measure.sum ν) := by
    constructor
    rw [Measure.sum_fintype, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun j _ => measure_lt_top (ν j) Set.univ)
  let Y : Fin k → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦ X j ω + b j
  have hYindep : iIndepFun Y P :=
    hindep.comp (fun j x => x + b j) (fun j => by fun_prop)
  have hYae : ∀ j, AEMeasurable (Y j) P := fun j =>
    (hlaw j).aemeasurable.add aemeasurable_const
  have hchar_prod := congrFun (iIndepFun.charFun_map_fun_sum_eq_prod hYae hYindep) u
  have hfac : ∀ j : Fin k,
      charFun (P.map (Y j)) u =
        cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν j) * cexp ((⟪u, b j⟫ : ℂ) * I) := by
    intro j
    change charFun (P.map fun ω => X j ω + b j) u =
      cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν j) * cexp ((⟪u, b j⟫ : ℂ) * I)
    rw [charFun_map_fun_add_const (hlaw j).aemeasurable (b j) u, (hlaw j).map_eq,
      charFun_compoundPoisson]
    congr 2
    rw [real_inner_comm]
  have hprod : ∏ j : Fin k, charFun (P.map (Y j)) u =
      ∏ j : Fin k, (cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν j) *
        cexp ((⟪u, b j⟫ : ℂ) * I)) :=
    Finset.prod_congr rfl fun j _ => hfac j
  have hint_eq : ∑ j : Fin k, ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν j =
      ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂(Measure.sum ν) := by
    have hInt : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        Integrable (fun x : EuclideanSpace ℝ (Fin d) => cexp (⟪u, x⟫ * I) - 1) (ν j) := by
      intro j _
      refine Integrable.of_bound (by fun_prop) 2 ?_
      refine ae_of_all _ fun x => ?_
      have hnorm : ‖cexp (⟪u, x⟫ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      calc ‖cexp (⟪u, x⟫ * I) - 1‖ ≤ ‖cexp (⟪u, x⟫ * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hnorm, norm_one]; norm_num
    rw [Measure.sum_fintype]
    exact (integral_finsetSum_measure hInt).symm
  have hsum_scalar : ∑ j : Fin k, (⟪u, b j⟫ : ℂ) * I = (⟪u, ∑ j, b j⟫ : ℂ) * I := by
    rw [inner_sum]
    rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [hchar_prod, Fintype.prod_apply u (fun i => charFun (P.map (Y i))), hprod,
    Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
  rw [hint_eq, hsum_scalar, ← Complex.exp_add]
  rw [show levyExponent (null_rowLevyTriple ν hν (∑ j, b j)) u =
      (⟪u, ∑ j, b j⟫ : ℂ) * I +
        ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂(Measure.sum ν) from
    null_levyExponent_rowLevyTriple ν hν (∑ j, b j) u]
  congr 1
  ring

/-! ### Corollary 7.13 -/

/-- [kallenberg2021], Corollary 7.13, with the parts supplied by the limit-exponent theorem and
the null-array comparison theorem taken as hypotheses: a limit in distribution of the row sums of
a null array is infinitely divisible. -/
theorem IsNullArray.isInfinitelyDivisible_of_tendstoInDistribution_of
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P)
    (h : TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P')
    (hlevy : ∀ {d : ℕ} {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
      {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {T : ℕ → LevyTriple d},
      (∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u =
        cexp (levyExponent (T n) u)) →
      Tendsto μ atTop (𝓝 μ₀) →
      ∃ T₀ : LevyTriple d, ∀ u,
        charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (levyExponent T₀ u))
    (hsubseq : ∀ {Ω'' : Type} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
      {ξ' : (n : ℕ) → Fin (m n) → Ω'' → EuclideanSpace ℝ (Fin d)}
      {μ μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {h : ℝ},
      IsNullArray ξ P → 0 < h →
      (∀ n, iIndepFun (ξ' n) P'') →
      (∀ n j, HasLaw (ξ' n j)
        (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j).compoundPoisson P'') →
      (∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P) →
      (∀ n, HasLaw (fun ω ↦ ∑ j, (ξ' n j ω + truncMean ξ P h n j)) (μ' n) P'') →
      SubseqEquiv μ μ') :
    (P'.map Z).IsInfinitelyDivisible := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let b : (n : ℕ) → Fin (m n) → E := fun n j => truncMean ξ P 1 n j
  let ν : (n : ℕ) → Fin (m n) → Measure E :=
    fun n j => P.map fun ω => ξ n j ω - b n j
  let ρ : (n : ℕ) × Fin (m n) → Measure E :=
    fun p => (ν p.1 p.2).compoundPoisson
  haveI hρprob : ∀ p : (n : ℕ) × Fin (m n), IsProbabilityMeasure (ρ p) :=
    fun p => isProbabilityMeasure_compoundPoisson (ν p.1 p.2)
  obtain ⟨Ω'', mΩ'', P'', X, hXmeas, hXlaw, hXindep, hP''⟩ :=
    exists_hasLaw_indepFun (fun _ : (n : ℕ) × Fin (m n) => E) ρ
  letI : MeasurableSpace Ω'' := mΩ''
  haveI : IsProbabilityMeasure P'' := hP''
  let ξ' : (n : ℕ) → Fin (m n) → Ω'' → E := fun n j ω => X ⟨n, j⟩ ω
  have hindep : ∀ n, iIndepFun (ξ' n) P'' := by
    intro n
    exact hXindep.precomp (g := fun j : Fin (m n) => (⟨n, j⟩ : (n : ℕ) × Fin (m n)))
      (by intro j₁ j₂ hj; cases hj; rfl)
  have hlaw' : ∀ n j, HasLaw (ξ' n j)
      (P.map fun ω ↦ ξ n j ω - truncMean ξ P 1 n j).compoundPoisson P'' := by
    intro n j
    exact hXlaw ⟨n, j⟩
  let μ : ℕ → ProbabilityMeasure E :=
    fun n => ⟨P.map fun ω => ∑ j, ξ n j ω, inferInstance⟩
  let μ' : ℕ → ProbabilityMeasure E :=
    fun n => ⟨P''.map fun ω => ∑ j, (ξ' n j ω + b n j), inferInstance⟩
  have hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P := by
    intro n
    have hme : Measurable (fun ω => ∑ j, ξ n j ω) :=
      Finset.measurable_fun_sum _ fun j _ => hnull.measurable n j
    simpa [μ] using hasLaw_map hme.aemeasurable
  have hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, (ξ' n j ω + b n j)) (μ' n) P'' := by
    intro n
    have hme : Measurable (fun ω => ∑ j, (ξ' n j ω + b n j)) :=
      Finset.measurable_fun_sum _ fun j _ => (hXmeas ⟨n, j⟩).add_const (b n j)
    simpa [μ', ξ'] using hasLaw_map hme.aemeasurable
  have hsub : SubseqEquiv μ μ' :=
    hsubseq (Ω'' := Ω'') (P'' := P'') (ξ' := ξ') (μ := μ) (μ' := μ') (h := 1)
      hnull one_pos hindep hlaw' hμ hμ'
  let μ₀ : ProbabilityMeasure E := ⟨P'.map Z, inferInstance⟩
  have hμlim : Tendsto μ atTop (𝓝 μ₀) := by
    simpa [μ, μ₀, E] using h.tendsto
  have hμ'lim : Tendsto μ' atTop (𝓝 μ₀) := by
    have := (hsub id strictMono_id μ₀).mp (by simpa [Function.comp_def] using hμlim)
    simpa [Function.comp_def] using this
  have hfin : ∀ n j, IsFiniteMeasure (ν n j) := fun n j => inferInstance
  let T' : ℕ → LevyTriple d := fun n => null_rowLevyTriple (ν n) (hfin n) (∑ j, b n j)
  have hchar' : ∀ n u, charFun (μ' n : Measure E) u = cexp (levyExponent (T' n) u) := by
    intro n u
    have hrow := null_charFun_sum_compoundPoisson (ν n) (hfin n) (hindep n)
      (fun j => hlaw' n j) (b n) u
    simpa [μ', T', E, b, ξ'] using hrow
  obtain ⟨T₀, hT₀⟩ := hlevy (μ := μ') (μ₀ := μ₀) (T := T') hchar' hμ'lim
  have hchar₀ : ∀ u, charFun (P'.map Z) u = cexp (levyExponent T₀ u) := by
    intro u
    simpa [μ₀, E] using hT₀ u
  exact (isInfinitelyDivisible_iff_exists_hasCharacteristics_of hlevy (P'.map Z)).mpr
    ⟨T₀, hasCharacteristics_of_charFun_eq hchar₀⟩

/-! ### Null-array estimates -/

/-- A truncated mean is bounded by the truncated first-moment integral. -/
private lemma null_norm_truncMean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P) {h : ℝ} (_hh : 0 < h) (n : ℕ) (j : Fin (m n)) :
    ‖truncMean ξ P h n j‖ ≤
      max 1 h * (∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal := by
  let A : Set Ω := {ω | ‖ξ n j ω‖ ≤ h}
  have hA : MeasurableSet A :=
    measurableSet_le (hnull.measurable n j).norm measurable_const
  have hintA : Integrable (ξ n j) (P.restrict A) := by
    refine Integrable.of_bound ((hnull.measurable n j).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) h ?_
    filter_upwards [ae_restrict_mem hA] with ω hω
    simpa [A] using hω
  have hintmin : Integrable (fun ω => min ‖ξ n j ω‖ 1) P := by
    refine Integrable.of_bound ((hnull.measurable n j).norm.min measurable_const).aestronglyMeasurable
      1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have hpoint : ∀ ω ∈ A, ‖ξ n j ω‖ ≤ max 1 h * min ‖ξ n j ω‖ 1 := by
    intro ω hω
    have hnorm : ‖ξ n j ω‖ ≤ h := hω
    rcases le_or_gt ‖ξ n j ω‖ 1 with h1 | h1
    · rw [min_eq_left h1]
      have hle : (1 : ℝ) ≤ max 1 h := le_max_left 1 h
      nlinarith [norm_nonneg (ξ n j ω)]
    · rw [min_eq_right h1.le]
      have hle : h ≤ max 1 h := le_max_right 1 h
      nlinarith [norm_nonneg (ξ n j ω)]
  calc
    ‖truncMean ξ P h n j‖ = ‖∫ ω in A, ξ n j ω ∂P‖ := rfl
    _ ≤ ∫ ω in A, ‖ξ n j ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω in A, max 1 h * min ‖ξ n j ω‖ 1 ∂P := by
        refine integral_mono_ae hintA.norm (hintmin.integrableOn.const_mul _) ?_
        filter_upwards [ae_restrict_mem hA] with ω hω
        exact hpoint ω hω
    _ = max 1 h * ∫ ω in A, min ‖ξ n j ω‖ 1 ∂P := by rw [integral_const_mul]
    _ ≤ max 1 h * ∫ ω, min ‖ξ n j ω‖ 1 ∂P := by
        refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (le_max_left 1 h))
        exact setIntegral_le_integral hintmin
          (ae_of_all _ fun ω => le_min (norm_nonneg _) zero_le_one)
    _ = max 1 h * (∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal := by
        rw [show (∫ ω, min ‖ξ n j ω‖ 1 ∂P) =
          (∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal from
          Kallenberg.Internal.LimitTheorems.MeasureTheory.integral_min_norm_one_eq_toReal
            (hnull.measurable n j).aemeasurable]

/-- The supremum of the truncated means of a null array tends to zero. -/
private lemma null_tendsto_iSup_norm_truncMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P) {h : ℝ} (_hh : 0 < h) :
    Tendsto (fun n => ⨆ j : Fin (m n), ‖truncMean ξ P h n j‖) atTop (𝓝 0) := by
  have hsup_le_one : ∀ n, (⨆ j : Fin (m n), ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) ≤ 1 := by
    intro n
    refine iSup_le fun j => ?_
    calc
      (∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P :=
        lintegral_mono fun ω => min_le_right _ _
      _ = 1 := by simp
  have hsup_ne_top : ∀ n, (⨆ j : Fin (m n), ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) ≠ ∞ :=
    fun n => ne_of_lt (lt_of_le_of_lt (hsup_le_one n) ENNReal.one_lt_top)
  have hreal : Tendsto (fun n => (⨆ j : Fin (m n), ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal)
      atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff hsup_ne_top).mpr hnull.tendsto_iSup_lintegral
  have hbound_tendsto : Tendsto (fun n =>
      max 1 h * (⨆ j : Fin (m n), ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal) atTop (𝓝 0) := by
    simpa using hreal.const_mul (max 1 h)
  refine squeeze_zero' (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun n => ?_) hbound_tendsto
  · exact Real.iSup_nonneg fun j => norm_nonneg _
  · refine Real.iSup_le (fun j => ?_)
      (mul_nonneg (le_trans zero_le_one (le_max_left 1 h)) ENNReal.toReal_nonneg)
    calc
      ‖truncMean ξ P h n j‖ ≤
          max 1 h * (∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal :=
        null_norm_truncMean_le hnull _hh n j
      _ ≤ max 1 h * (⨆ j : Fin (m n), ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal := by
        refine mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (le_max_left 1 h))
        exact ENNReal.toReal_mono (hsup_ne_top n)
          (le_iSup (fun j : Fin (m n) => (∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P : ℝ≥0∞)) j)

private lemma null_levy_measure_norm_ge_lt_top {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ.IsLevyMeasure) {r : ℝ} (hr : 0 < r) :
    μ {x | r ≤ ‖x‖} < ∞ := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | r ≤ ‖x‖}
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_norm.measurable
  let c : ℝ≥0∞ := min (ENNReal.ofReal (r ^ 2)) 1
  have hc : 0 < c := by
    refine lt_min (ENNReal.ofReal_pos.mpr (by positivity)) zero_lt_one
  refine measure_lt_top_of_lintegral_le (A := A) (f := fun x => min (‖x‖ₑ ^ 2) 1)
    hc hA ?_ hμ.lintegral_lt_top
  intro x hx
  have hxr : r ≤ ‖x‖ := hx
  have h1 : ENNReal.ofReal (r ^ 2) ≤ ‖x‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hxr 2)
  have hc_le : c ≤ min (‖x‖ₑ ^ 2) 1 := by
    by_cases hr2 : r ^ 2 ≤ 1
    · have h2 : ENNReal.ofReal (r ^ 2) ≤ 1 := by
        simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr2
      rw [show c = ENNReal.ofReal (r ^ 2) by dsimp [c]; exact min_eq_left h2]
      exact le_min h1 h2
    · have hr1 : 1 ≤ r := by nlinarith [sq_nonneg r]
      have hxr' : r ≤ ‖x‖ := hx
      have hx1 : (1 : ℝ) ≤ ‖x‖ := hr1.trans hxr'
      have h1' : (1 : ℝ≥0∞) ≤ ‖x‖ₑ ^ 2 := by
        have hsq : (1 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x)]
        simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hsq
      have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ 2) := by
        simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_of_lt (not_le.mp hr2))
      have hc1 : c = 1 := by
        dsimp [c]
        rw [min_eq_right hge1]
      rw [hc1, min_eq_right h1']
  exact hc_le

private lemma null_lintegral_restrict_compl_zero_ofReal_eq {E : Type*} [MeasurableSpace E]
    [Zero E] [MeasurableSingletonClass E] (μ : Measure E) {f : E → ℝ} (hf0 : f 0 = 0) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(μ.restrict {0}ᶜ) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have hs : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton 0).compl
  calc
    ∫⁻ x, ENNReal.ofReal (f x) ∂(μ.restrict {0}ᶜ)
        = ∫⁻ x, ({0}ᶜ : Set E).indicator (fun x => ENNReal.ofReal (f x)) x ∂μ := by
          rw [← lintegral_indicator hs]
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
          refine lintegral_congr fun x => ?_
          by_cases hx : x = 0
          · simp [hx, hf0]
          · simp [hx]

private lemma null_lintegral_ofReal_sum_map {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin k → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ j, Measurable (X j))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ x, 0 ≤ f x) {C : ℝ} (_hC : 0 ≤ C) (hf_le : ∀ x, f x ≤ C) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(∑ j : Fin k, P.map (X j)) =
      ENNReal.ofReal (∑ j : Fin k, ∫ ω, f (X j ω) ∂P) := by
  rw [← Measure.sum_fintype (fun j : Fin k => P.map (X j)), lintegral_sum_measure]
  have hterm : ∀ j : Fin k, ∫⁻ x, ENNReal.ofReal (f x) ∂(P.map (X j)) =
      ENNReal.ofReal (∫ ω, f (X j ω) ∂P) := by
    intro j
    rw [lintegral_map (g := X j) (f := fun x => ENNReal.ofReal (f x))
      (by fun_prop) (hX j)]
    have hint : Integrable (fun ω => f (X j ω)) P := by
      refine Integrable.of_bound ((hf_cont.measurable.comp (hX j)).aestronglyMeasurable) C ?_
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]
      exact hf_le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => hf_nonneg _)]
  simp_rw [hterm]
  rw [tsum_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun ω => hf_nonneg _]

/-- A continuous bump equal to zero near the origin and to one outside a fixed radius. -/
private noncomputable def null_tailTest (δ : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => max 0 (min 1 ((‖x‖ - δ / 2) / (δ / 2)))

private lemma null_tailTest_props {δ : ℝ} (hδ : 0 < δ) :
    IsPuncturedTest (null_tailTest (d := d) δ) ∧
      (∀ x, null_tailTest (d := d) δ x ≤ 1) ∧
      (∀ x, δ ≤ ‖x‖ → null_tailTest (d := d) δ x = 1) ∧
      (∀ x, ‖x‖ < δ / 2 → null_tailTest (d := d) δ x = 0) := by
  have hδ2 : 0 < δ / 2 := by positivity
  have hcont : Continuous (null_tailTest (d := d) δ) := by
    unfold null_tailTest
    fun_prop
  have hnonneg : ∀ x, 0 ≤ null_tailTest (d := d) δ x := fun x => le_max_left _ _
  have hnear0 : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), null_tailTest (d := d) δ x = 0 := by
    refine Metric.eventually_nhds_iff.mpr ⟨δ / 2, hδ2, fun x hx => ?_⟩
    have hx' : ‖x‖ < δ / 2 := by simpa using hx
    have hnum : ‖x‖ - δ / 2 < 0 := by linarith
    have hdiv : (‖x‖ - δ / 2) / (δ / 2) < 0 := div_neg_of_neg_of_pos hnum hδ2
    have hmin : min (1 : ℝ) ((‖x‖ - δ / 2) / (δ / 2)) = (‖x‖ - δ / 2) / (δ / 2) :=
      min_eq_right (hdiv.le.trans zero_le_one)
    have hmax : max (0 : ℝ) ((‖x‖ - δ / 2) / (δ / 2)) = 0 := max_eq_left hdiv.le
    change max 0 (min 1 ((‖x‖ - δ / 2) / (δ / 2))) = 0
    rw [hmin, hmax]
  have hinfty : Tendsto (null_tailTest (d := d) δ) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    have hev : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cocompact _, δ ≤ ‖x‖ := by
      refine Metric.mem_cocompact_of_closedBall_compl_subset (0 : EuclideanSpace ℝ (Fin d)) ?_
      refine ⟨δ, ?_⟩
      intro x hx
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hev] with x hx
    have hge : (1 : ℝ) ≤ (‖x‖ - δ / 2) / (δ / 2) := by
      rw [le_div_iff₀ hδ2]
      linarith
    have hmin : min (1 : ℝ) ((‖x‖ - δ / 2) / (δ / 2)) = 1 := min_eq_left hge
    have hmax : max (0 : ℝ) (1 : ℝ) = 1 := max_eq_right zero_le_one
    change (1 : ℝ) = max 0 (min 1 ((‖x‖ - δ / 2) / (δ / 2)))
    rw [hmin, hmax]
  refine ⟨⟨hcont, hnonneg, hnear0, ⟨1, hinfty⟩⟩, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact max_le (by norm_num) (min_le_left _ _)
  · have hge : (1 : ℝ) ≤ (‖x‖ - δ / 2) / (δ / 2) := by
      rw [le_div_iff₀ hδ2]
      linarith
    have hmin : min (1 : ℝ) ((‖x‖ - δ / 2) / (δ / 2)) = 1 := min_eq_left hge
    have hmax : max (0 : ℝ) (1 : ℝ) = 1 := max_eq_right zero_le_one
    change max 0 (min 1 ((‖x‖ - δ / 2) / (δ / 2))) = 1
    rw [hmin, hmax]
  · have hnum : ‖x‖ - δ / 2 < 0 := by linarith
    have hdiv : (‖x‖ - δ / 2) / (δ / 2) < 0 := div_neg_of_neg_of_pos hnum hδ2
    have hmin : min (1 : ℝ) ((‖x‖ - δ / 2) / (δ / 2)) = (‖x‖ - δ / 2) / (δ / 2) :=
      min_eq_right (hdiv.le.trans zero_le_one)
    have hmax : max (0 : ℝ) ((‖x‖ - δ / 2) / (δ / 2)) = 0 := max_eq_left hdiv.le
    change max 0 (min 1 ((‖x‖ - δ / 2) / (δ / 2))) = 0
    rw [hmin, hmax]

private lemma null_exists_bound_of_tendsto_real {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto a atTop (𝓝 L)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |a n| ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h 1 zero_lt_one
  let C : ℝ := (∑ n ∈ Finset.range N, |a n|) + |L| + 1
  have hC : 0 ≤ C := by
    have h1 : 0 ≤ ∑ n ∈ Finset.range N, |a n| :=
      Finset.sum_nonneg fun n _ => abs_nonneg (a n)
    have h2 : 0 ≤ |L| := abs_nonneg L
    dsimp [C]
    linarith
  refine ⟨C, hC, fun n => ?_⟩
  by_cases hn : n < N
  · have hle : |a n| ≤ ∑ m ∈ Finset.range N, |a m| :=
      Finset.single_le_sum (fun m _ => abs_nonneg (a m)) (Finset.mem_range.mpr hn)
    linarith [abs_nonneg L]
  · have hNn : N ≤ n := le_of_not_gt hn
    have hclose := hN n hNn
    rw [Real.dist_eq] at hclose
    have htriangle : |a n| ≤ |L| + 1 := by
      calc |a n| = |(a n - L) + L| := by rw [sub_add_cancel]
        _ ≤ |a n - L| + |L| := abs_add_le _ _
        _ ≤ |L| + 1 := by linarith [hclose]
    dsimp [C]
    linarith [Finset.sum_nonneg (s := Finset.range N) (fun m _ => abs_nonneg (a m)),
      abs_nonneg L]

/-- Punctured convergence gives a uniform bound on the total mass outside every fixed ball. -/
private lemma null_exists_bound_sum_measure_norm_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {X : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n j, Measurable (X n j))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsLevyMeasure)
    (hconv : TendstoPunctured (fun n => ∑ j : Fin (m n), P.map (X n j)) atTop μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (∑ j : Fin (m n), P {ω | δ < ‖X n j ω‖}).toReal ≤ C := by
  obtain ⟨htest, hle1, hone, hzero⟩ := null_tailTest_props (d := d) hδ
  let f : EuclideanSpace ℝ (Fin d) → ℝ := null_tailTest (d := d) δ
  have hconv := hconv f htest
  have hseq : ∀ n, ∫⁻ x, ENNReal.ofReal (f x) ∂(∑ j : Fin (m n), P.map (X n j)) =
      ENNReal.ofReal (∑ j : Fin (m n), ∫ ω, f (X n j ω) ∂P) :=
    fun n => null_lintegral_ofReal_sum_map (P := P) (X := X n) (hX n) htest.continuous
      htest.nonneg zero_le_one hle1
  have hfin_bound : μ {x | δ / 2 ≤ ‖x‖} < ∞ :=
    null_levy_measure_norm_ge_lt_top hμ (by positivity)
  have hL_ne_top : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞ := by
    have hle : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ μ {x | δ / 2 ≤ ‖x‖} := by
      calc
        ∫⁻ x, ENNReal.ofReal (f x) ∂μ
            ≤ ∫⁻ x, ({x | δ / 2 ≤ ‖x‖} : Set _).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
              refine lintegral_mono fun x => ?_
              by_cases hx : δ / 2 ≤ ‖x‖
              · simp only [Set.indicator_of_mem (s := {y : EuclideanSpace ℝ (Fin d) | δ / 2 ≤ ‖y‖}) hx]
                exact ENNReal.ofReal_le_one.mpr (by linarith [htest.nonneg x, hle1 x])
              · have hx' : x ∉ {y : EuclideanSpace ℝ (Fin d) | δ / 2 ≤ ‖y‖} := hx
                rw [Set.indicator_of_notMem hx']
                simp only [f]
                rw [hzero x (lt_of_not_ge hx)]
                simp
        _ = μ {x | δ / 2 ≤ ‖x‖} := by
              rw [lintegral_indicator (measurableSet_le measurable_const continuous_norm.measurable)]
              simp
    exact ne_of_lt (lt_of_le_of_lt hle hfin_bound)
  have hreal_conv : Tendsto (fun n => ∑ j : Fin (m n), ∫ ω, f (X n j ω) ∂P)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal) := by
    have hconv' : Tendsto (fun n => ENNReal.ofReal (∑ j : Fin (m n), ∫ ω, f (X n j ω) ∂P))
        atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)) := by
      simpa [hseq] using hconv
    have hterm_ne : ∀ n, ENNReal.ofReal (∑ j : Fin (m n), ∫ ω, f (X n j ω) ∂P) ≠ ∞ :=
      fun n => ENNReal.ofReal_ne_top
    have hto := (ENNReal.tendsto_toReal_iff hterm_ne hL_ne_top).mpr hconv'
    refine hto.congr fun n => ?_
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => integral_nonneg fun ω => htest.nonneg _)]
  obtain ⟨C, hC, hbound⟩ := null_exists_bound_of_tendsto_real hreal_conv
  refine ⟨C, hC, fun n => ?_⟩
  have hineq : ∑ j : Fin (m n), P {ω | δ < ‖X n j ω‖} ≤
      ENNReal.ofReal (∑ j : Fin (m n), ∫ ω, f (X n j ω) ∂P) := by
    rw [← hseq n]
    rw [← Measure.sum_fintype (fun j : Fin (m n) => P.map (X n j))]
    rw [lintegral_sum_measure]
    rw [tsum_fintype]
    refine Finset.sum_le_sum fun j _ => ?_
    have hmap := lintegral_map (μ := P) (g := X n j) (f := fun x => ENNReal.ofReal (f x))
      ((ENNReal.continuous_ofReal.comp htest.continuous).measurable) (hX n j)
    rw [hmap]
    have hs : MeasurableSet {ω | δ < ‖X n j ω‖} :=
      measurableSet_lt measurable_const (hX n j).norm
    have h_eq : P {ω | δ < ‖X n j ω‖} =
        ∫⁻ ω, ({ω | δ < ‖X n j ω‖} : Set Ω).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
      rw [lintegral_indicator hs]
      simp
    rw [h_eq]
    refine lintegral_mono fun ω => ?_
    by_cases hω : δ < ‖X n j ω‖
    · have hmem : ω ∈ {y : Ω | δ < ‖X n j y‖} := hω
      rw [Set.indicator_of_mem hmem]
      have hge : δ ≤ ‖X n j ω‖ := hω.le
      have hfval : f (X n j ω) = 1 := hone _ hge
      rw [hfval]
      simp
    · have hnot : ω ∉ {y : Ω | δ < ‖X n j y‖} := hω
      rw [Set.indicator_of_notMem hnot]
      exact zero_le
  have hle_real : (∑ j : Fin (m n), P {ω | δ < ‖X n j ω‖}).toReal ≤
      ∑ j : Fin (m n), ∫ ω, f (X n j ω) ∂P := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hineq
    rwa [ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun j _ => integral_nonneg fun ω => htest.nonneg _)] at hto
  exact hle_real.trans (le_trans (le_abs_self _) (hbound n))

private lemma null_puncturedTest_uniformContinuous {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPuncturedTest f) : UniformContinuous f := by
  obtain ⟨l, hl⟩ := hf.tendsto_cocompact
  exact hf.continuous.uniformContinuous_of_tendsto_cocompact hl

private lemma null_puncturedTest_bounded {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsPuncturedTest f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨l, hl⟩ := hf.tendsto_cocompact
  have hmem : f ⁻¹' Set.Icc (l - 1) (l + 1) ∈ cocompact (EuclideanSpace ℝ (Fin d)) :=
    hl (Icc_mem_nhds (by linarith) (by linarith))
  rw [Filter.mem_cocompact] at hmem
  obtain ⟨K, hK, hKsub⟩ := hmem
  have hbdd : Bornology.IsBounded (f '' K) := (hK.image hf.continuous).isBounded
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)] at hbdd
  obtain ⟨R, hR⟩ := hbdd
  refine ⟨max R (|l| + 1), by positivity, fun x => ?_⟩
  by_cases hx : x ∈ K
  · have hfx : f x ∈ f '' K := ⟨x, hx, rfl⟩
    have hmemR := hR hfx
    rw [Metric.mem_closedBall, dist_zero_right] at hmemR
    exact hmemR.trans (le_max_left _ _)
  · have hmemI := hKsub (by simpa using hx)
    have h1 : |f x - l| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hmemI.1], by linarith [hmemI.2]⟩
    have h2 : |f x| ≤ |l| + 1 := by
      calc |f x| = |(f x - l) + l| := by rw [sub_add_cancel]
        _ ≤ |f x - l| + |l| := abs_add_le _ _
        _ ≤ 1 + |l| := by linarith
        _ = |l| + 1 := by ring
    exact h2.trans (le_max_right _ _)

private lemma null_lintegral_ofReal_puncturedTest_ne_top
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsLevyMeasure)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsPuncturedTest f) {C : ℝ}
    (hf_le : ∀ x, f x ≤ C) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞ := by
  obtain ⟨r, hr, hfr⟩ := Metric.eventually_nhds_iff.mp hf.eventually_eq_zero
  have hzero_ball : ∀ x, ‖x‖ < r → f x = 0 := by
    intro x hx
    exact hfr (by simpa [dist_zero_right] using hx)
  have hfin : μ {x | r ≤ ‖x‖} < ∞ := null_levy_measure_norm_ge_lt_top hμ hr
  have hle : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
      ENNReal.ofReal (max C 0) * μ {x | r ≤ ‖x‖} := by
    calc
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (max C 0) *
              ({x | r ≤ ‖x‖} : Set (EuclideanSpace ℝ (Fin d))).indicator
                (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
            refine lintegral_mono fun x => ?_
            by_cases hx : r ≤ ‖x‖
            · have hmem : x ∈ {y : EuclideanSpace ℝ (Fin d) | r ≤ ‖y‖} := hx
              rw [Set.indicator_of_mem hmem, mul_one]
              exact ENNReal.ofReal_le_ofReal (le_trans (hf_le x) (le_max_left C 0))
            · have hx' : x ∉ {y : EuclideanSpace ℝ (Fin d) | r ≤ ‖y‖} := hx
              rw [Set.indicator_of_notMem hx', hzero_ball x (lt_of_not_ge hx)]
              simp
      _ = ENNReal.ofReal (max C 0) * μ {x | r ≤ ‖x‖} := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_indicator (measurableSet_le measurable_const continuous_norm.measurable),
              lintegral_one, Measure.restrict_apply_univ]
  exact ne_of_lt (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))

private lemma null_abs_integral_diff_sub_const_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (b : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsPuncturedTest f) {C : ℝ}
    (hf_bound : ∀ x, |f x| ≤ C)
    {r δu δ η : ℝ} (hr : 0 < r) (hzero : ∀ x, ‖x‖ < r → f x = 0)
    (hδr : δ ≤ r / 2) (hmaxδ : ‖b‖ < δ) (hmaxu : ‖b‖ < δu) (hηpos : 0 ≤ η)
    (hη : ∀ x y, dist x y < δu → |f x - f y| < η) :
    |∫ ω, f (X ω) ∂P - ∫ ω, f (X ω - b) ∂P| ≤
      η * (P {ω | δ < ‖X ω‖}).toReal := by
  let Z : Ω → EuclideanSpace ℝ (Fin d) := fun ω => X ω - b
  have hZ : Measurable Z := hX.sub_const b
  have hintX : Integrable (fun ω => f (X ω)) P := by
    refine Integrable.of_bound ((hf.continuous.measurable.comp hX).aestronglyMeasurable) C ?_
    exact ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hf_bound (X ω)
  have hintZ : Integrable (fun ω => f (Z ω)) P := by
    refine Integrable.of_bound ((hf.continuous.measurable.comp hZ).aestronglyMeasurable) C ?_
    exact ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hf_bound (Z ω)
  have hs : MeasurableSet {ω | δ < ‖X ω‖} :=
    measurableSet_lt measurable_const hX.norm
  have hpoint : ∀ ω, |f (X ω) - f (Z ω)| ≤
      η * ({ω | δ < ‖X ω‖} : Set Ω).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : δ < ‖X ω‖
    · have hmem : ω ∈ {y : Ω | δ < ‖X y‖} := hω
      rw [Set.indicator_of_mem hmem, mul_one]
      have hdist : dist (X ω) (Z ω) < δu := by
        rw [dist_eq_norm]
        have hsub : X ω - Z ω = b := by simp [Z]
        rw [hsub]
        exact hmaxu
      exact (hη _ _ hdist).le
    · have hnot : ω ∉ {y : Ω | δ < ‖X y‖} := hω
      rw [Set.indicator_of_notMem hnot, mul_zero]
      have hXle : ‖X ω‖ ≤ δ := le_of_not_gt hω
      have hXr : ‖X ω‖ < r := lt_of_le_of_lt hXle (by linarith [hδr, hr])
      have hZr : ‖Z ω‖ < r := by
        calc ‖Z ω‖ = ‖X ω - b‖ := rfl
          _ ≤ ‖X ω‖ + ‖b‖ := norm_sub_le _ _
          _ < δ + δ := by linarith [hmaxδ]
          _ ≤ r := by linarith [hδr, hr]
      have h1 : f (X ω) = 0 := hzero _ hXr
      have h2 : f (Z ω) = 0 := hzero _ hZr
      rw [h1, h2, sub_zero, abs_zero]
  have hintdiff : Integrable (fun ω => |f (X ω) - f (Z ω)|) P :=
    (hintX.sub hintZ).abs
  have hintrhs : Integrable (fun ω => η *
      ({ω | δ < ‖X ω‖} : Set Ω).indicator (fun _ => (1 : ℝ)) ω) P := by
    refine Integrable.of_bound
      ((measurable_const.mul (measurable_const.indicator hs)).aestronglyMeasurable) η ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hηpos
      (Set.indicator_nonneg (fun _ _ => zero_le_one) ω))]
    by_cases hω : ω ∈ ({ω | δ < ‖X ω‖} : Set Ω)
    · rw [Set.indicator_of_mem hω, mul_one]
    · rw [Set.indicator_of_notMem hω, mul_zero]
      exact hηpos
  calc
    |∫ ω, f (X ω) ∂P - ∫ ω, f (Z ω) ∂P|
        = |∫ ω, (f (X ω) - f (Z ω)) ∂P| := by rw [integral_sub hintX hintZ]
    _ ≤ ∫ ω, |f (X ω) - f (Z ω)| ∂P := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω => f (X ω) - f (Z ω)) (μ := P)
    _ ≤ ∫ ω, η * ({ω | δ < ‖X ω‖} : Set Ω).indicator (fun _ => (1 : ℝ)) ω ∂P := by
        refine integral_mono_ae hintdiff hintrhs (ae_of_all _ hpoint)
    _ = η * ∫ ω, ({ω | δ < ‖X ω‖} : Set Ω).indicator (fun _ => (1 : ℝ)) ω ∂P := by
        rw [integral_const_mul]
    _ = η * (P {ω | δ < ‖X ω‖}).toReal := by
        congr 1
        rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def]

/-- Subtracting a uniformly small deterministic shift does not change punctured convergence of
row sums of laws. -/
private lemma null_tendstoPunctured_of_sub_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {X : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n j, Measurable (X n j))
    {b : (n : ℕ) → Fin (m n) → EuclideanSpace ℝ (Fin d)}
    (hb : Tendsto (fun n => ⨆ j : Fin (m n), ‖b n j‖) atTop (𝓝 0))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsLevyMeasure)
    (hconv : TendstoPunctured (fun n => ∑ j : Fin (m n), P.map (X n j)) atTop μ) :
    TendstoPunctured
      (fun n => ∑ j : Fin (m n), P.map (fun ω => X n j ω - b n j)) atTop μ := by
  intro f hf
  obtain ⟨Cf, hCf_nonneg, hCf_bound⟩ := null_puncturedTest_bounded hf
  have hf_le : ∀ x, f x ≤ Cf := fun x => (le_abs_self (f x)).trans (hCf_bound x)
  have hL_ne_top := null_lintegral_ofReal_puncturedTest_ne_top hμ hf hf_le
  let Z : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d) :=
    fun n j ω => X n j ω - b n j
  have hZ : ∀ n j, Measurable (Z n j) := fun n j => (hX n j).sub_const (b n j)
  let A : ℕ → ℝ := fun n => ∑ j : Fin (m n), ∫ ω, f (X n j ω) ∂P
  let B : ℕ → ℝ := fun n => ∑ j : Fin (m n), ∫ ω, f (Z n j ω) ∂P
  have hseqX : ∀ n, ∫⁻ x, ENNReal.ofReal (f x) ∂(∑ j : Fin (m n), P.map (X n j)) =
      ENNReal.ofReal (A n) :=
    fun n => null_lintegral_ofReal_sum_map (P := P) (X := X n) (hX n) hf.continuous
      hf.nonneg hCf_nonneg hf_le
  have hseqZ : ∀ n, ∫⁻ x, ENNReal.ofReal (f x) ∂(∑ j : Fin (m n), P.map (Z n j)) =
      ENNReal.ofReal (B n) :=
    fun n => null_lintegral_ofReal_sum_map (P := P) (X := Z n) (hZ n) hf.continuous
      hf.nonneg hCf_nonneg hf_le
  have hconv_fX : Tendsto (fun n => ENNReal.ofReal (A n)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)) := by
    have h := hconv f hf
    simpa [hseqX] using h
  have hA_conv : Tendsto A atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal) := by
    have h := (ENNReal.tendsto_toReal_iff (fun n => ENNReal.ofReal_ne_top) hL_ne_top).mpr hconv_fX
    refine h.congr fun n => ?_
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => integral_nonneg fun ω => hf.nonneg _)]
  obtain ⟨r, hr, hfr⟩ := Metric.eventually_nhds_iff.mp hf.eventually_eq_zero
  have hzero : ∀ x, ‖x‖ < r → f x = 0 := fun x hx => hfr (by simpa [dist_zero_right] using hx)
  have huc0 := null_puncturedTest_uniformContinuous hf
  let δ0 : ℝ := r / 2
  have hδ0pos : 0 < δ0 := by positivity
  have hδ0r : δ0 ≤ r / 2 := le_rfl
  obtain ⟨C0, hC0, htail0⟩ := null_exists_bound_sum_measure_norm_gt hX hμ hconv hδ0pos
  have hAB : Tendsto (fun n => A n - B n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / (C0 + 1)
    have hηpos : 0 < η := div_pos hε (by positivity)
    obtain ⟨δuη, hδuη_pos, hucη⟩ := Metric.uniformContinuous_iff.mp huc0 η hηpos
    have hδ := hb.eventually (Iio_mem_nhds (lt_min hδ0pos hδuη_pos))
    rw [Filter.eventually_atTop] at hδ
    obtain ⟨N, hN⟩ := hδ
    refine ⟨N, fun n hn => ?_⟩
    have hsmall := hN n hn
    have hsup0 : (⨆ j : Fin (m n), ‖b n j‖) < δ0 := lt_of_lt_of_le hsmall (min_le_left _ _)
    have hsupu : (⨆ j : Fin (m n), ‖b n j‖) < δuη := lt_of_lt_of_le hsmall (min_le_right _ _)
    have hle_sup : ∀ j : Fin (m n), ‖b n j‖ ≤ ⨆ j : Fin (m n), ‖b n j‖ := by
      have hbdd : BddAbove (Set.range fun j : Fin (m n) => ‖b n j‖) := Finite.bddAbove_range _
      intro j
      exact le_ciSup hbdd j
    have hterm : ∀ j : Fin (m n),
        |∫ ω, f (X n j ω) ∂P - ∫ ω, f (Z n j ω) ∂P| ≤
          η * (P {ω | δ0 < ‖X n j ω‖}).toReal := by
      intro j
      have hj0 : ‖b n j‖ < δ0 := lt_of_le_of_lt (hle_sup j) hsup0
      have hju : ‖b n j‖ < δuη := lt_of_le_of_lt (hle_sup j) hsupu
      exact null_abs_integral_diff_sub_const_le (hX n j) (b n j) hf hCf_bound hr hzero hδ0r
        hj0 hju hηpos.le (fun x y hxy => by
          have := hucη hxy
          rwa [Real.dist_eq] at this)
    calc
      dist (A n - B n) 0 = |A n - B n| := by simp
      _ = |∑ j : Fin (m n),
            (∫ ω, f (X n j ω) ∂P - ∫ ω, f (Z n j ω) ∂P)| := by
          congr 1
          dsimp [A, B]
          rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ j : Fin (m n),
            |∫ ω, f (X n j ω) ∂P - ∫ ω, f (Z n j ω) ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (m n), η * (P {ω | δ0 < ‖X n j ω‖}).toReal :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = η * ∑ j : Fin (m n), (P {ω | δ0 < ‖X n j ω‖}).toReal := by
          rw [Finset.mul_sum]
      _ = η * (∑ j : Fin (m n), P {ω | δ0 < ‖X n j ω‖}).toReal := by
          congr 1
          rw [ENNReal.toReal_sum (fun j _ => (measure_lt_top _ _).ne)]
      _ ≤ η * C0 := by
          gcongr
          exact htail0 n
      _ < ε := by
          have hlt : η * C0 < η * (C0 + 1) := mul_lt_mul_of_pos_left (by linarith) hηpos
          have heq : η * (C0 + 1) = ε := by
            dsimp [η]
            field_simp [show C0 + 1 ≠ 0 by positivity]
          linarith
  have hB_conv : Tendsto B atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal) := by
    have hsub := hA_conv.sub hAB
    simpa [sub_sub_cancel] using hsub
  have hconv_fZ : Tendsto (fun n => ENNReal.ofReal (B n)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)) := by
    have h := (ENNReal.continuous_ofReal.tendsto _).comp hB_conv
    have hcast : Tendsto (fun n => ENNReal.ofReal (B n)) atTop
        (𝓝 (ENNReal.ofReal ((∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal))) := h
    have hfin : ENNReal.ofReal ((∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal) =
        ∫⁻ x, ENNReal.ofReal (f x) ∂μ := ENNReal.ofReal_toReal hL_ne_top
    rw [hfin] at hcast
    exact hcast
  simpa [hseqZ, Z] using hconv_fZ

private lemma null_exists_annulus_measure_small
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsLevyMeasure)
    {h : ℝ} (hh : 0 < h) (hsphere : μ {x | ‖x‖ = h} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, 2 * δ < h ∧
      μ {x | |‖x‖ - h| ≤ 2 * δ} ≤ ENNReal.ofReal (ε / 2) := by
  classical
  let s : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k => {x | |‖x‖ - h| ≤ 1 / ((k : ℝ) + 1)}
  have hs_meas : ∀ k, MeasurableSet (s k) := fun k =>
    measurableSet_le
      (continuous_abs.comp (continuous_norm.sub continuous_const)).measurable measurable_const
  have hs_anti : Antitone s := by
    intro i j hij x hx
    dsimp [s] at hx ⊢
    have hden : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
      apply one_div_le_one_div_of_le hden
      have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      linarith
    exact hx.trans hle
  have hs_inter : ⋂ k, s k = {x | ‖x‖ = h} := by
    ext x
    simp only [Set.mem_iInter, s, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hlim : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hconst : Tendsto (fun _ : ℕ => |‖x‖ - h|) atTop (𝓝 |‖x‖ - h|) :=
        tendsto_const_nhds
      have hle : |‖x‖ - h| ≤ 0 :=
        le_of_tendsto_of_tendsto hconst hlim (Eventually.of_forall hx)
      have hzero : |‖x‖ - h| = 0 := le_antisymm hle (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
    · intro hx k
      rw [hx]
      simp only [sub_self, abs_zero]
      positivity
  have hf : ∃ k, μ (s k) ≠ ∞ := by
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / h)
    refine ⟨k, ?_⟩
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsmall : 1 / ((k : ℝ) + 1) < h / 2 := by
      have hk' : 2 / h < (k : ℝ) + 1 := by linarith
      have hdiv : 1 / ((k : ℝ) + 1) < 1 / (2 / h) := by
        rw [one_div_lt_one_div hkpos (by positivity)]
        exact hk'
      have h2 : 1 / (2 / h) = h / 2 := by field_simp [hh.ne']
      linarith
    have hsub : s k ⊆ {x : EuclideanSpace ℝ (Fin d) | h / 2 ≤ ‖x‖} := by
      intro x hx
      dsimp [s] at hx
      have h1 : h - ‖x‖ ≤ |‖x‖ - h| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      have hle : h - ‖x‖ ≤ 1 / ((k : ℝ) + 1) := h1.trans hx
      have hlt : h - ‖x‖ < h / 2 := hle.trans_lt hsmall
      change h / 2 ≤ ‖x‖
      linarith [hlt]
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub)
      (null_levy_measure_norm_ge_lt_top hμ (by positivity)))
  have hconv := tendsto_measure_iInter_atTop
    (μ := μ) (s := s) (fun k => (hs_meas k).nullMeasurableSet) hs_anti hf
  have hlim : Tendsto (μ ∘ s) atTop (𝓝 0) := by
    have h := hconv
    rw [hs_inter, hsphere] at h
    simpa using h
  have hev := hlim.eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨k0, hk0⟩ := hev
  obtain ⟨k1, hk1⟩ := exists_nat_gt (2 / h)
  let k : ℕ := max k0 k1
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsmall : 1 / ((k : ℝ) + 1) < h / 2 := by
    have hk1' : 2 / h < (k : ℝ) + 1 := by
      have : (k1 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hdiv : 1 / ((k : ℝ) + 1) < 1 / (2 / h) := by
      rw [one_div_lt_one_div hkpos (by positivity)]
      exact hk1'
    have h2 : 1 / (2 / h) = h / 2 := by field_simp [hh.ne']
    linarith
  refine ⟨1 / (2 * ((k : ℝ) + 1)), by positivity, ?_, ?_⟩
  · have h2δ : 2 * (1 / (2 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) := by
      field_simp [hkpos.ne']
    rw [h2δ]
    linarith
  · have h2δ : 2 * (1 / (2 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) := by
      field_simp [hkpos.ne']
    rw [h2δ]
    have hk_le : k0 ≤ k := le_max_left _ _
    exact (hk0 k hk_le).le

/-- The total probability mass in a shrinking annulus around the sphere of radius `h` tends to
zero, uniformly along a sequence whose punctured Lévy measures converge. -/
private lemma null_exists_eventually_boundary_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {X : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n j, Measurable (X n j))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsLevyMeasure)
    (hconv : TendstoPunctured (fun n => ∑ j : Fin (m n), P.map (X n j)) atTop μ)
    {h : ℝ} (hh : 0 < h) (hsphere : μ {x | ‖x‖ = h} = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      (∑ j : Fin (m n), P {ω | |‖X n j ω‖ - h| ≤ δ}).toReal ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδpos, h2δh, hμann⟩ := null_exists_annulus_measure_small hμ hh hsphere hε
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => max 0 (min 1 (2 - |‖x‖ - h| / δ))
  have hg_cont : Continuous g := by
    unfold g
    fun_prop
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => le_max_left _ _
  have hg_le1 : ∀ x, g x ≤ 1 := fun x => max_le (by norm_num) (min_le_left _ _)
  have hg_one : ∀ x, |‖x‖ - h| ≤ δ → g x = 1 := by
    intro x hx
    have hratio : |‖x‖ - h| / δ ≤ 1 := (div_le_one hδpos).mpr hx
    have hge : (1 : ℝ) ≤ 2 - |‖x‖ - h| / δ := by linarith
    have hmin : min (1 : ℝ) (2 - |‖x‖ - h| / δ) = 1 := min_eq_left hge
    have hmax : max (0 : ℝ) (1 : ℝ) = 1 := max_eq_right zero_le_one
    change max 0 (min 1 (2 - |‖x‖ - h| / δ)) = 1
    rw [hmin, hmax]
  have hg_zero : ∀ x, 2 * δ ≤ |‖x‖ - h| → g x = 0 := by
    intro x hx
    have hratio : (2 : ℝ) ≤ |‖x‖ - h| / δ := by
      rw [le_div_iff₀ hδpos]
      linarith
    have hle : 2 - |‖x‖ - h| / δ ≤ 0 := by linarith
    have hmin : min (1 : ℝ) (2 - |‖x‖ - h| / δ) = 2 - |‖x‖ - h| / δ :=
      min_eq_right (hle.trans zero_le_one)
    have hmax : max (0 : ℝ) (2 - |‖x‖ - h| / δ) = 0 := max_eq_left hle
    change max 0 (min 1 (2 - |‖x‖ - h| / δ)) = 0
    rw [hmin, hmax]
  have hg_zero_near0 : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), g x = 0 := by
    refine Metric.eventually_nhds_iff.mpr ⟨h - 2 * δ, by linarith, fun x hx => ?_⟩
    have hx' : ‖x‖ < h - 2 * δ := by simpa using hx
    apply hg_zero
    have hle : 2 * δ < h - ‖x‖ := by linarith [hx']
    have habs : |‖x‖ - h| = h - ‖x‖ := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ h - ‖x‖)]
    linarith
  have hg_infty : Tendsto g (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε' hε'
    change {x : EuclideanSpace ℝ (Fin d) | dist (g x) 0 < ε'} ∈
      cocompact (EuclideanSpace ℝ (Fin d))
    refine Metric.mem_cocompact_of_closedBall_compl_subset (0 : EuclideanSpace ℝ (Fin d))
      ⟨h + 2 * δ, ?_⟩
    intro x hx
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hxabs : 2 * δ ≤ |‖x‖ - h| := by
      have hx' : h + 2 * δ < ‖x‖ := hx
      rw [abs_of_nonneg (by linarith : 0 ≤ ‖x‖ - h)]
      linarith
    have hgx := hg_zero x hxabs
    simp [hgx, hε']
  have hgt : IsPuncturedTest g := ⟨hg_cont, hg_nonneg, hg_zero_near0, ⟨0, hg_infty⟩⟩
  have hL_ne_top := null_lintegral_ofReal_puncturedTest_ne_top hμ hgt hg_le1
  let A : ℕ → ℝ := fun n => ∑ j : Fin (m n), ∫ ω, g (X n j ω) ∂P
  have hseq : ∀ n, ∫⁻ x, ENNReal.ofReal (g x) ∂(∑ j : Fin (m n), P.map (X n j)) =
      ENNReal.ofReal (A n) :=
    fun n => null_lintegral_ofReal_sum_map (P := P) (X := X n) (hX n) hg_cont
      hg_nonneg zero_le_one hg_le1
  have hconv_g : Tendsto (fun n => ENNReal.ofReal (A n)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂μ)) := by
    have h := hconv g hgt
    simpa [hseq] using h
  have hL_le : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal (ε / 2) := by
    calc
      ∫⁻ x, ENNReal.ofReal (g x) ∂μ
          ≤ ∫⁻ x, ({x | |‖x‖ - h| ≤ 2 * δ} : Set (EuclideanSpace ℝ (Fin d))).indicator
              (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
            refine lintegral_mono fun x => ?_
            by_cases hx : |‖x‖ - h| ≤ 2 * δ
            · have hmem : x ∈ {y : EuclideanSpace ℝ (Fin d) | |‖y‖ - h| ≤ 2 * δ} := hx
              rw [Set.indicator_of_mem hmem]
              exact ENNReal.ofReal_le_one.mpr (by linarith [hg_nonneg x, hg_le1 x])
            · have hnot : x ∉ {y : EuclideanSpace ℝ (Fin d) | |‖y‖ - h| ≤ 2 * δ} := hx
              have hx' : 2 * δ ≤ |‖x‖ - h| := le_of_not_ge hx
              rw [Set.indicator_of_notMem hnot, hg_zero x hx']
              simp
      _ = μ {x | |‖x‖ - h| ≤ 2 * δ} := by
            have hann_meas : MeasurableSet
                {x : EuclideanSpace ℝ (Fin d) | |‖x‖ - h| ≤ 2 * δ} :=
              measurableSet_le
                (continuous_abs.comp (continuous_norm.sub continuous_const)).measurable
                measurable_const
            rw [lintegral_indicator hann_meas, lintegral_one, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (ε / 2) := hμann
  have hL_toReal : (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal ≤ ε / 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL_le
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  have hA_conv : Tendsto A atTop (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal) := by
    have h := (ENNReal.tendsto_toReal_iff (fun n => ENNReal.ofReal_ne_top) hL_ne_top).mpr hconv_g
    refine h.congr fun n => ?_
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => integral_nonneg fun ω => hg_nonneg _)]
  have hev := hA_conv.eventually
    (Iio_mem_nhds (by linarith : (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal < ε))
  refine ⟨δ, hδpos, ?_⟩
  filter_upwards [hev] with n hn
  have hbd_le : (∑ j : Fin (m n), P {ω | |‖X n j ω‖ - h| ≤ δ}).toReal ≤ A n := by
    have hineq : ∑ j : Fin (m n), P {ω | |‖X n j ω‖ - h| ≤ δ} ≤ ENNReal.ofReal (A n) := by
      rw [← hseq n]
      rw [← Measure.sum_fintype (fun j : Fin (m n) => P.map (X n j)),
        lintegral_sum_measure, tsum_fintype]
      refine Finset.sum_le_sum fun j _ => ?_
      have hmap := lintegral_map (μ := P) (g := X n j) (f := fun x => ENNReal.ofReal (g x))
        ((ENNReal.continuous_ofReal.comp hg_cont).measurable) (hX n j)
      rw [hmap]
      have hs : MeasurableSet {ω | |‖X n j ω‖ - h| ≤ δ} :=
        measurableSet_le
          (continuous_abs.measurable.comp ((hX n j).norm.sub measurable_const)) measurable_const
      rw [show P {ω | |‖X n j ω‖ - h| ≤ δ} =
        ∫⁻ ω, ({ω | |‖X n j ω‖ - h| ≤ δ} : Set Ω).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P by
        rw [lintegral_indicator hs]; simp]
      refine lintegral_mono fun ω => ?_
      by_cases hω : |‖X n j ω‖ - h| ≤ δ
      · have hmem : ω ∈ {y : Ω | |‖X n j y‖ - h| ≤ δ} := hω
        rw [Set.indicator_of_mem hmem]
        have hgval : g (X n j ω) = 1 := hg_one _ hω
        rw [hgval]
        simp
      · have hnot : ω ∉ {y : Ω | |‖X n j y‖ - h| ≤ δ} := hω
        rw [Set.indicator_of_notMem hnot]
        exact zero_le
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hineq
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => integral_nonneg fun ω => hg_nonneg _)] at hto
  exact hbd_le.trans hn.le

private lemma null_cutoff_integral_diff_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X)
    (b : EuclideanSpace ℝ (Fin d)) {h C : ℝ} (hC : 0 ≤ C)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {G : Ω → F} (hG : Measurable G)
    (hGA : ∀ ω, ‖X ω‖ ≤ h → ‖G ω‖ ≤ C)
    (hGB : ∀ ω, ‖X ω - b‖ ≤ h → ‖G ω‖ ≤ C) :
    ‖∫ ω in {ω | ‖X ω - b‖ ≤ h}, G ω ∂P -
        ∫ ω in {ω | ‖X ω‖ ≤ h}, G ω ∂P‖ ≤
      C * (P {ω | |‖X ω‖ - h| ≤ ‖b‖}).toReal := by
  let A : Set Ω := {ω | ‖X ω‖ ≤ h}
  let B : Set Ω := {ω | ‖X ω - b‖ ≤ h}
  let R : Set Ω := {ω | |‖X ω‖ - h| ≤ ‖b‖}
  have hA : MeasurableSet A := measurableSet_le hX.norm measurable_const
  have hB : MeasurableSet B := measurableSet_le (hX.sub_const b).norm measurable_const
  have hR : MeasurableSet R :=
    measurableSet_le (continuous_abs.measurable.comp (hX.norm.sub measurable_const)) measurable_const
  have hintA : Integrable (A.indicator G) P := by
    refine Integrable.of_bound (hG.indicator hA).aestronglyMeasurable C ?_
    refine ae_of_all _ fun ω => ?_
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem (show ω ∈ A from hω)]
      exact hGA ω hω
    · have hω' : ω ∉ A := hω
      rw [Set.indicator_of_notMem hω']
      rw [norm_zero]
      exact hC
  have hintB : Integrable (B.indicator G) P := by
    refine Integrable.of_bound (hG.indicator hB).aestronglyMeasurable C ?_
    refine ae_of_all _ fun ω => ?_
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem (show ω ∈ B from hω)]
      exact hGB ω hω
    · have hω' : ω ∉ B := hω
      rw [Set.indicator_of_notMem hω']
      rw [norm_zero]
      exact hC
  have hdiff_int : ∫ ω in B, G ω ∂P - ∫ ω in A, G ω ∂P =
      ∫ ω, (B.indicator G ω - A.indicator G ω) ∂P := by
    rw [← integral_indicator hB, ← integral_indicator hA, ← integral_sub hintB hintA]
  have hintdiff : Integrable (fun ω => B.indicator G ω - A.indicator G ω) P :=
    hintB.sub hintA
  have hr_bound : Integrable (fun ω => C * R.indicator (fun _ => (1 : ℝ)) ω) P := by
    refine Integrable.of_bound
      ((measurable_const.mul (measurable_const.indicator hR)).aestronglyMeasurable) C ?_
    refine ae_of_all _ fun ω => ?_
    by_cases hω : ω ∈ R
    · rw [Set.indicator_of_mem (show ω ∈ R from hω), mul_one, Real.norm_eq_abs,
        abs_of_nonneg hC]
    · have hω' : ω ∉ R := hω
      rw [Set.indicator_of_notMem hω', mul_zero, norm_zero]
      exact hC
  have hpoint : ∀ ω, ‖B.indicator G ω - A.indicator G ω‖ ≤
      C * R.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hωB : ω ∈ B <;> by_cases hωA : ω ∈ A
    · have hB' : ω ∈ B := hωB
      have hA' : ω ∈ A := hωA
      simp only [Set.indicator_of_mem hB', Set.indicator_of_mem hA', sub_self, norm_zero]
      exact mul_nonneg hC (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    · have hB' : ω ∈ B := hωB
      have hA' : ω ∉ A := hωA
      rw [Set.indicator_of_mem hB', Set.indicator_of_notMem hA', sub_zero]
      have hleR : ω ∈ R := by
        change |‖X ω‖ - h| ≤ ‖b‖
        have hXle : ‖X ω - b‖ ≤ h := hB'
        have hXgt : h < ‖X ω‖ := lt_of_not_ge hA'
        have htri : ‖X ω‖ ≤ ‖X ω - b‖ + ‖b‖ := by
          have := norm_add_le (X ω - b) b
          simpa using this
        have hle : ‖X ω‖ - h ≤ ‖b‖ := by linarith
        have hnonneg : 0 ≤ ‖X ω‖ - h := by linarith
        rw [abs_of_nonneg hnonneg]
        exact hle
      rw [Set.indicator_of_mem (show ω ∈ R from hleR), mul_one]
      exact hGB ω hB'
    · have hB' : ω ∉ B := hωB
      have hA' : ω ∈ A := hωA
      rw [Set.indicator_of_notMem hB', Set.indicator_of_mem hA', zero_sub, norm_neg]
      have hleR : ω ∈ R := by
        change |‖X ω‖ - h| ≤ ‖b‖
        have hXle : ‖X ω‖ ≤ h := hA'
        have hXgt : h < ‖X ω - b‖ := lt_of_not_ge hB'
        have htri : ‖X ω - b‖ ≤ ‖X ω‖ + ‖b‖ := norm_sub_le _ _
        have hle : h - ‖X ω‖ ≤ ‖b‖ := by linarith
        have hnonneg : 0 ≤ h - ‖X ω‖ := by linarith
        have habs : |‖X ω‖ - h| = h - ‖X ω‖ := by
          rw [abs_sub_comm, abs_of_nonneg hnonneg]
        rw [habs]
        exact hle
      rw [Set.indicator_of_mem (show ω ∈ R from hleR), mul_one]
      exact hGA ω hA'
    · have hB' : ω ∉ B := hωB
      have hA' : ω ∉ A := hωA
      rw [Set.indicator_of_notMem hB', Set.indicator_of_notMem hA', sub_zero, norm_zero]
      by_cases hωR : ω ∈ R
      · rw [Set.indicator_of_mem (show ω ∈ R from hωR), mul_one]
        exact hC
      · rw [Set.indicator_of_notMem hωR, mul_zero]
  calc
    ‖∫ ω in B, G ω ∂P - ∫ ω in A, G ω ∂P‖
        = ‖∫ ω, (B.indicator G ω - A.indicator G ω) ∂P‖ := by rw [hdiff_int]
    _ ≤ ∫ ω, ‖B.indicator G ω - A.indicator G ω‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, C * R.indicator (fun _ => (1 : ℝ)) ω ∂P := by
        refine integral_mono_ae hintdiff.norm hr_bound (ae_of_all _ hpoint)
    _ = C * ∫ ω, R.indicator (fun _ => (1 : ℝ)) ω ∂P := by
        rw [integral_const_mul]
    _ = C * (P R).toReal := by
        congr 1
        rw [integral_indicator hR, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]

private lemma null_covariance_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) {h : ℝ} (hh : 0 < h)
    (b : EuclideanSpace ℝ (Fin d))
    (hb : b = ∫ ω in {ω | ‖X ω‖ ≤ h}, X ω ∂P) (i k : Fin d) :
    cov[fun ω => ({ω | ‖X ω‖ ≤ h}.indicator (fun ω => X ω i) ω),
        fun ω => ({ω | ‖X ω‖ ≤ h}.indicator (fun ω => X ω k) ω); P] =
      (∫ ω in {ω | ‖X ω‖ ≤ h}, (X ω - b) i * (X ω - b) k ∂P) +
        b i * b k * (P {ω | ‖X ω‖ > h}).toReal := by
  let A : Set Ω := {ω | ‖X ω‖ ≤ h}
  have hA : MeasurableSet A := measurableSet_le hX.norm measurable_const
  have hXcoord : ∀ i : Fin d, Measurable (fun ω => X ω i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hX
  have hb_coord : ∀ i : Fin d, b i = ∫ ω in A, X ω i ∂P := by
    intro i
    rw [hb]
    have hintA : Integrable X (P.restrict A) := by
      refine Integrable.of_bound (hX.aestronglyMeasurable.mono_measure
        Measure.restrict_le_self) h ?_
      filter_upwards [ae_restrict_mem hA] with ω hω
      simpa [A] using hω
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hintA
    have hL : (EuclideanSpace.proj (𝕜 := ℝ) i) = fun x : EuclideanSpace ℝ (Fin d) => x i := by
      funext x
      rfl
    rw [hL] at h
    exact h.symm
  let f : Ω → ℝ := fun ω => A.indicator (fun ω => X ω i) ω
  let g : Ω → ℝ := fun ω => A.indicator (fun ω => X ω k) ω
  have hf_meas : Measurable f := (hXcoord i).indicator hA
  have hg_meas : Measurable g := (hXcoord k).indicator hA
  have hbound : ∀ ω, |f ω| ≤ max h 0 := by
    intro ω
    by_cases hω : ω ∈ A
    · have hmem : ω ∈ A := hω
      have hfv : f ω = X ω i := Set.indicator_of_mem hmem _
      rw [hfv]
      have h1 : |X ω i| ≤ ‖X ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X ω) i
      exact (h1.trans hω).trans (le_max_left h 0)
    · have hnot : ω ∉ A := hω
      have hfv : f ω = 0 := Set.indicator_of_notMem hnot _
      rw [hfv, abs_zero]
      exact le_max_right h 0
  have hboundg : ∀ ω, |g ω| ≤ max h 0 := by
    intro ω
    by_cases hω : ω ∈ A
    · have hmem : ω ∈ A := hω
      have hgv : g ω = X ω k := Set.indicator_of_mem hmem _
      rw [hgv]
      have h1 : |X ω k| ≤ ‖X ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X ω) k
      exact (h1.trans hω).trans (le_max_left h 0)
    · have hnot : ω ∉ A := hω
      have hgv : g ω = 0 := Set.indicator_of_notMem hnot _
      rw [hgv, abs_zero]
      exact le_max_right h 0
  have hintf : Integrable f P :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (max h 0) (ae_of_all _ hbound)
  have hintg : Integrable g P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (max h 0) (ae_of_all _ hboundg)
  have hPf : ∫ ω, f ω ∂P = b i := by
    have h : ∫ ω, f ω ∂P = ∫ ω in A, X ω i ∂P := by
      change ∫ ω, A.indicator (fun ω => X ω i) ω ∂P = _
      rw [integral_indicator hA]
    rw [h, ← hb_coord i]
  have hPg : ∫ ω, g ω ∂P = b k := by
    have h : ∫ ω, g ω ∂P = ∫ ω in A, X ω k ∂P := by
      change ∫ ω, A.indicator (fun ω => X ω k) ω ∂P = _
      rw [integral_indicator hA]
    rw [h, ← hb_coord k]
  let hprod : Ω → ℝ := fun ω => (f ω - b i) * (g ω - b k)
  have hprod_meas : Measurable hprod :=
    (hf_meas.sub measurable_const).mul (hg_meas.sub measurable_const)
  have hprod_bound : ∀ ω, |hprod ω| ≤ (max h 0 + |b i|) * (max h 0 + |b k|) := by
    intro ω
    have h1 : |f ω - b i| ≤ max h 0 + |b i| := by
      calc |f ω - b i| ≤ |f ω| + |b i| := abs_sub _ _
        _ ≤ max h 0 + |b i| := by gcongr; exact hbound ω
    have h2 : |g ω - b k| ≤ max h 0 + |b k| := by
      calc |g ω - b k| ≤ |g ω| + |b k| := abs_sub _ _
        _ ≤ max h 0 + |b k| := by gcongr; exact hboundg ω
    calc |hprod ω| = |f ω - b i| * |g ω - b k| := abs_mul _ _
      _ ≤ (max h 0 + |b i|) * (max h 0 + |b k|) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hintprod : Integrable hprod P :=
    Integrable.of_bound hprod_meas.aestronglyMeasurable
      ((max h 0 + |b i|) * (max h 0 + |b k|)) (ae_of_all _ hprod_bound)
  have hcov : cov[fun ω => A.indicator (fun ω => X ω i) ω,
      fun ω => A.indicator (fun ω => X ω k) ω; P] = ∫ ω, hprod ω ∂P := by
    unfold covariance
    change ∫ ω, (f ω - ∫ x, f x ∂P) * (g ω - ∫ x, g x ∂P) ∂P = ∫ ω, hprod ω ∂P
    rw [hPf, hPg]
  have hsplit : ∫ ω, hprod ω ∂P =
      ∫ ω in A, hprod ω ∂P + ∫ ω in Aᶜ, hprod ω ∂P := by
    rw [← integral_add_compl hA hintprod]
  have hA_part : ∫ ω in A, hprod ω ∂P =
      ∫ ω in A, (X ω - b) i * (X ω - b) k ∂P := by
    refine setIntegral_congr_fun hA fun ω hω => ?_
    have hfv : f ω = X ω i := Set.indicator_of_mem (show ω ∈ A from hω) _
    have hgv : g ω = X ω k := Set.indicator_of_mem (show ω ∈ A from hω) _
    simp only [hprod, hfv, hgv, PiLp.sub_apply]
  have hAc_part : ∫ ω in Aᶜ, hprod ω ∂P = b i * b k * (P {ω | ‖X ω‖ > h}).toReal := by
    have hconst : ∫ ω in Aᶜ, hprod ω ∂P = ∫ ω in Aᶜ, (b i * b k) ∂P := by
      refine setIntegral_congr_fun hA.compl fun ω hω => ?_
      have hfv : f ω = 0 := Set.indicator_of_notMem hω _
      have hgv : g ω = 0 := Set.indicator_of_notMem hω _
      simp only [hprod, hfv, hgv]
      ring
    rw [hconst, setIntegral_const, smul_eq_mul]
    have hAc_eq : Aᶜ = {ω | h < ‖X ω‖} := by
      ext ω
      simp [A]
    rw [hAc_eq, measureReal_def, mul_comm]
  calc
    cov[fun ω => A.indicator (fun ω => X ω i) ω,
        fun ω => A.indicator (fun ω => X ω k) ω; P]
        = ∫ ω, hprod ω ∂P := hcov
    _ = ∫ ω in A, hprod ω ∂P + ∫ ω in Aᶜ, hprod ω ∂P := hsplit
    _ = (∫ ω in A, (X ω - b) i * (X ω - b) k ∂P) +
        b i * b k * (P {ω | ‖X ω‖ > h}).toReal := by rw [hA_part, hAc_part]

private lemma null_integral_sub_truncMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) {h : ℝ}
    (b : EuclideanSpace ℝ (Fin d))
    (hb : b = ∫ ω in {ω | ‖X ω‖ ≤ h}, X ω ∂P) :
    ∫ ω in {ω | ‖X ω‖ ≤ h}, (X ω - b) ∂P =
      (P {ω | ‖X ω‖ > h}).toReal • b := by
  let A : Set Ω := {ω | ‖X ω‖ ≤ h}
  have hA : MeasurableSet A := measurableSet_le hX.norm measurable_const
  have hintA : Integrable X (P.restrict A) := by
    refine Integrable.of_bound (hX.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) h ?_
    filter_upwards [ae_restrict_mem hA] with ω hω
    simpa [A] using hω
  have hconst : ∫ ω in A, b ∂P = (P A).toReal • b := by
    rw [setIntegral_const, Measure.real_def]
  have hcompl : (P {ω | ‖X ω‖ > h}).toReal = 1 - (P A).toReal := by
    have hset : {ω | ‖X ω‖ > h} = Aᶜ := by
      ext ω
      simp [A, not_le]
    rw [hset, prob_compl_eq_one_sub hA, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
    simp
  calc
    ∫ ω in A, (X ω - b) ∂P
        = b - (P A).toReal • b := by
          rw [integral_sub hintA (integrable_const b)]
          change (∫ ω in A, X ω ∂P) - ∫ ω in A, b ∂P = b - (P A).toReal • b
          rw [← hb, hconst]
    _ = (1 - (P A).toReal) • b := by rw [sub_smul, one_smul]
    _ = (P {ω | ‖X ω‖ > h}).toReal • b := by rw [hcompl]

private lemma null_setIntegral_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Measurable g)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : Measurable f) :
    ∫ x in A, f x ∂(P.map g) = ∫ ω in g ⁻¹' A, f (g ω) ∂P := by
  rw [← integral_indicator hA, ← integral_indicator (hA.preimage hg)]
  rw [integral_map hg.aemeasurable ((hf.indicator hA).aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hω : g ω ∈ A <;> simp [Set.indicator, hω]

private lemma null_cutoff_sum_diff_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ n j, Measurable (ξ n j)) {h : ℝ} (_hh : 0 < h)
    {b : (n : ℕ) → Fin (m n) → EuclideanSpace ℝ (Fin d)}
    (hmaxb : Tendsto (fun n => ⨆ j : Fin (m n), ‖b n j‖) atTop (𝓝 0))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {G : (n : ℕ) → Fin (m n) → Ω → F} (hG : ∀ n j, Measurable (G n j))
    {C : ℝ} (hC : 0 ≤ C)
    (hG_bound : ∀ᶠ n in atTop, ∀ j : Fin (m n),
      (∀ ω, ‖ξ n j ω‖ ≤ h → ‖G n j ω‖ ≤ C) ∧
      (∀ ω, ‖ξ n j ω - b n j‖ ≤ h → ‖G n j ω‖ ≤ C))
    (hbdry : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      (∑ j : Fin (m n), P {ω | |‖ξ n j ω‖ - h| ≤ δ}).toReal ≤ ε) :
    Tendsto (fun n => ∑ j : Fin (m n),
        (∫ ω in {ω | ‖ξ n j ω - b n j‖ ≤ h}, G n j ω ∂P -
          ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, G n j ω ∂P)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε1 : ℝ := ε / (C + 1)
  have hε1 : 0 < ε1 := div_pos hε (by positivity)
  obtain ⟨δ, hδpos, hbdryδ⟩ := hbdry ε1 hε1
  have hev : ∀ᶠ n in atTop,
      (⨆ j : Fin (m n), ‖b n j‖) < min 1 δ ∧
        (∀ j : Fin (m n),
          (∀ ω, ‖ξ n j ω‖ ≤ h → ‖G n j ω‖ ≤ C) ∧
          (∀ ω, ‖ξ n j ω - b n j‖ ≤ h → ‖G n j ω‖ ≤ C)) :=
    (hmaxb.eventually (Iio_mem_nhds (lt_min zero_lt_one hδpos))).and hG_bound
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨N', hN'⟩ := Filter.eventually_atTop.mp hbdryδ
  refine ⟨max N N', fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnN' : N' ≤ n := le_of_max_le_right hn
  have hsmall := hN n hnN
  have hsup_lt1 : (⨆ j : Fin (m n), ‖b n j‖) < 1 := lt_of_lt_of_le hsmall.1 (min_le_left _ _)
  have hsup_ltδ : (⨆ j : Fin (m n), ‖b n j‖) < δ := lt_of_lt_of_le hsmall.1 (min_le_right _ _)
  have hle_sup : ∀ j : Fin (m n), ‖b n j‖ ≤ ⨆ j : Fin (m n), ‖b n j‖ := by
    have hbdd : BddAbove (Set.range fun j : Fin (m n) => ‖b n j‖) := Finite.bddAbove_range _
    intro j
    exact le_ciSup hbdd j
  have hterm_bound : ∀ j : Fin (m n),
      ‖∫ ω in {ω | ‖ξ n j ω - b n j‖ ≤ h}, G n j ω ∂P -
          ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, G n j ω ∂P‖ ≤
        C * (P {ω | |‖ξ n j ω‖ - h| ≤ ‖b n j‖}).toReal := by
    intro j
    exact null_cutoff_integral_diff_le (hξ n j) (b n j) hC (hG n j)
      (hsmall.2 j).1 (hsmall.2 j).2
  have hsum_boundary : (∑ j : Fin (m n),
      (P {ω | |‖ξ n j ω‖ - h| ≤ ‖b n j‖}).toReal) ≤
        (∑ j : Fin (m n), P {ω | |‖ξ n j ω‖ - h| ≤ δ}).toReal := by
    have hsum_enn : (∑ j : Fin (m n), P {ω | |‖ξ n j ω‖ - h| ≤ ‖b n j‖}) ≤
        (∑ j : Fin (m n), P {ω | |‖ξ n j ω‖ - h| ≤ δ}) := by
      refine Finset.sum_le_sum fun j _ => measure_mono ?_
      intro ω hω
      have hj : ‖b n j‖ ≤ ⨆ j : Fin (m n), ‖b n j‖ := hle_sup j
      have hleδ : ‖b n j‖ ≤ δ := le_of_lt (lt_of_le_of_lt hj hsup_ltδ)
      exact hω.trans hleδ
    have hreal_le := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr (fun j _ => measure_ne_top _ _)) hsum_enn
    rw [ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)] at hreal_le
    simpa [ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)] using hreal_le
  calc
    dist (∑ j : Fin (m n),
        (∫ ω in {ω | ‖ξ n j ω - b n j‖ ≤ h}, G n j ω ∂P -
          ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, G n j ω ∂P)) 0
        = ‖∑ j : Fin (m n),
            (∫ ω in {ω | ‖ξ n j ω - b n j‖ ≤ h}, G n j ω ∂P -
              ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, G n j ω ∂P)‖ := by simp
    _ ≤ ∑ j : Fin (m n),
          ‖∫ ω in {ω | ‖ξ n j ω - b n j‖ ≤ h}, G n j ω ∂P -
            ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, G n j ω ∂P‖ :=
        norm_sum_le Finset.univ _
    _ ≤ ∑ j : Fin (m n), C * (P {ω | |‖ξ n j ω‖ - h| ≤ ‖b n j‖}).toReal :=
        Finset.sum_le_sum fun j _ => hterm_bound j
    _ = C * ∑ j : Fin (m n), (P {ω | |‖ξ n j ω‖ - h| ≤ ‖b n j‖}).toReal := by
        rw [Finset.mul_sum]
    _ ≤ C * (∑ j : Fin (m n), P {ω | |‖ξ n j ω‖ - h| ≤ δ}).toReal :=
        mul_le_mul_of_nonneg_left hsum_boundary hC
    _ ≤ C * ε1 := mul_le_mul_of_nonneg_left (hN' n hnN') hC
    _ < ε := by
        have hlt : C * ε1 < (C + 1) * ε1 := by
          have := mul_lt_mul_of_pos_right (by linarith : C < C + 1) hε1
          simpa using this
        have heq : (C + 1) * ε1 = ε := by
          dsimp [ε1]
          field_simp [show C + 1 ≠ 0 by positivity]
        linarith

private lemma null_tendsto_cov_tail_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)} {h : ℝ}
    {b : (n : ℕ) → Fin (m n) → EuclideanSpace ℝ (Fin d)}
    (hmaxb : Tendsto (fun n => ⨆ j : Fin (m n), ‖b n j‖) atTop (𝓝 0))
    {C : ℝ} (_hC : 0 ≤ C)
    (htail : ∀ n, (∑ j : Fin (m n), P {ω | ‖ξ n j ω‖ > h}).toReal ≤ C)
    (i k : Fin d) :
    Tendsto (fun n => ∑ j : Fin (m n),
        b n j i * b n j k * (P {ω | ‖ξ n j ω‖ > h}).toReal) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n => (⨆ j : Fin (m n), ‖b n j‖) ^ 2) atTop (𝓝 0) := by
    simpa using hmaxb.pow 2
  have hbound_tendsto : Tendsto (fun n => (⨆ j : Fin (m n), ‖b n j‖) ^ 2 * C)
      atTop (𝓝 0) := by
    simpa using hpow.mul_const C
  have hnorm : Tendsto (fun n => ‖∑ j : Fin (m n),
      b n j i * b n j k * (P {ω | ‖ξ n j ω‖ > h}).toReal‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
      (Eventually.of_forall fun n => ?_) hbound_tendsto
    have hle_sup : ∀ j : Fin (m n), ‖b n j‖ ≤ ⨆ j : Fin (m n), ‖b n j‖ := by
      have hbdd : BddAbove (Set.range fun j : Fin (m n) => ‖b n j‖) := Finite.bddAbove_range _
      intro j
      exact le_ciSup hbdd j
    calc
      ‖∑ j : Fin (m n), b n j i * b n j k * (P {ω | ‖ξ n j ω‖ > h}).toReal‖
          ≤ ∑ j : Fin (m n),
              ‖b n j i * b n j k * (P {ω | ‖ξ n j ω‖ > h}).toReal‖ :=
            norm_sum_le _ _
      _ ≤ ∑ j : Fin (m n),
            (⨆ j : Fin (m n), ‖b n j‖) ^ 2 * (P {ω | ‖ξ n j ω‖ > h}).toReal := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          have hbi : |b n j i| ≤ ‖b n j‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b n j) i
          have hbk : |b n j k| ≤ ‖b n j‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b n j) k
          have hbij : |b n j i| * |b n j k| ≤ ‖b n j‖ ^ 2 := by
            rw [sq]
            exact mul_le_mul hbi hbk (abs_nonneg _) (norm_nonneg _)
          have hsup : ‖b n j‖ ≤ ⨆ j : Fin (m n), ‖b n j‖ := hle_sup j
          have hsq_le : ‖b n j‖ ^ 2 ≤ (⨆ j : Fin (m n), ‖b n j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsup 2
          exact mul_le_mul (hbij.trans hsq_le) le_rfl ENNReal.toReal_nonneg (sq_nonneg _)
      _ = (⨆ j : Fin (m n), ‖b n j‖) ^ 2 *
            ∑ j : Fin (m n), (P {ω | ‖ξ n j ω‖ > h}).toReal := by
          rw [Finset.mul_sum]
      _ = (⨆ j : Fin (m n), ‖b n j‖) ^ 2 *
            (∑ j : Fin (m n), P {ω | ‖ξ n j ω‖ > h}).toReal := by
          congr 1
          rw [ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
      _ ≤ (⨆ j : Fin (m n), ‖b n j‖) ^ 2 * C :=
          mul_le_mul_of_nonneg_left (htail n) (sq_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private lemma null_tendsto_drift_tail_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)} {h : ℝ}
    {b : (n : ℕ) → Fin (m n) → EuclideanSpace ℝ (Fin d)}
    (hmaxb : Tendsto (fun n => ⨆ j : Fin (m n), ‖b n j‖) atTop (𝓝 0))
    {C : ℝ} (_hC : 0 ≤ C)
    (htail : ∀ n, (∑ j : Fin (m n), P {ω | ‖ξ n j ω‖ > h}).toReal ≤ C) :
    Tendsto (fun n => ∑ j : Fin (m n),
        (P {ω | ‖ξ n j ω‖ > h}).toReal • b n j) atTop (𝓝 0) := by
  have hbound_tendsto : Tendsto (fun n => (⨆ j : Fin (m n), ‖b n j‖) * C)
      atTop (𝓝 0) := by
    simpa using hmaxb.mul_const C
  have hnorm_bound : Tendsto (fun n => ‖∑ j : Fin (m n),
      (P {ω | ‖ξ n j ω‖ > h}).toReal • b n j‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
      (Eventually.of_forall fun n => ?_) hbound_tendsto
    have hle_sup : ∀ j : Fin (m n), ‖b n j‖ ≤ ⨆ j : Fin (m n), ‖b n j‖ := by
      have hbdd : BddAbove (Set.range fun j : Fin (m n) => ‖b n j‖) := Finite.bddAbove_range _
      intro j
      exact le_ciSup hbdd j
    have hsup_nonneg : 0 ≤ (⨆ j : Fin (m n), ‖b n j‖) := Real.iSup_nonneg fun j => norm_nonneg _
    calc
      ‖∑ j : Fin (m n), (P {ω | ‖ξ n j ω‖ > h}).toReal • b n j‖
          ≤ ∑ j : Fin (m n), ‖(P {ω | ‖ξ n j ω‖ > h}).toReal • b n j‖ :=
            norm_sum_le _ _
      _ = ∑ j : Fin (m n), (P {ω | ‖ξ n j ω‖ > h}).toReal * ‖b n j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ j : Fin (m n),
            (P {ω | ‖ξ n j ω‖ > h}).toReal * (⨆ j : Fin (m n), ‖b n j‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hle_sup j) ENNReal.toReal_nonneg
      _ = (∑ j : Fin (m n), (P {ω | ‖ξ n j ω‖ > h}).toReal) *
            (⨆ j : Fin (m n), ‖b n j‖) := by
          rw [Finset.sum_mul]
      _ = (∑ j : Fin (m n), P {ω | ‖ξ n j ω‖ > h}).toReal *
            (⨆ j : Fin (m n), ‖b n j‖) := by
          congr 1
          rw [ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
      _ ≤ C * (⨆ j : Fin (m n), ‖b n j‖) :=
          mul_le_mul_of_nonneg_right (htail n) hsup_nonneg
      _ = (⨆ j : Fin (m n), ‖b n j‖) * C := by ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_bound

private lemma null_integral_map_sum_coord_mul_coord {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {Y : Fin k → Ω → EuclideanSpace ℝ (Fin d)} (hY : ∀ j, Measurable (Y j))
    {h : ℝ} (hh : 0 < h) (i k' : Fin d) :
    ∫ x in {x | ‖x‖ ≤ h}, x i * x k' ∂
        (Measure.sum (fun j : Fin k => P.map (Y j))) =
      ∑ j : Fin k,
        ∫ ω in {ω | ‖Y j ω‖ ≤ h}, Y j ω i * Y j ω k' ∂P := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h}
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x i * x k'
  have hA : MeasurableSet A := measurableSet_le continuous_norm.measurable measurable_const
  have hf : Measurable f :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
      (EuclideanSpace.proj (𝕜 := ℝ) k').continuous).measurable
  have hInt : ∀ j : Fin k, Integrable (A.indicator f) (P.map (Y j)) := by
    intro j
    refine Integrable.of_bound (hf.indicator hA).aestronglyMeasurable (h ^ 2) ?_
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ A
    · have hmem : x ∈ A := hx
      rw [Set.indicator_of_mem hmem]
      have hnorm : ‖x‖ ≤ h := hx
      have hi : |x i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have hk : |x k'| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k'
      have hmul : |x i * x k'| ≤ ‖x‖ ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul hi hk (abs_nonneg _) (norm_nonneg _)
      have hle : ‖x‖ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rw [Real.norm_eq_abs]
      exact hmul.trans hle
    · have hnot : x ∉ A := hx
      rw [Set.indicator_of_notMem hnot, norm_zero]
      positivity
  rw [Measure.sum_fintype (fun j : Fin k => P.map (Y j))]
  change ∫ x in A, f x ∂(∑ j : Fin k, P.map (Y j)) = _
  rw [← integral_indicator hA]
  rw [integral_finsetSum_measure (s := Finset.univ)
    (μ := fun j : Fin k => P.map (Y j)) (f := A.indicator f) (fun j _ => hInt j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator hA]
  have hmap := null_setIntegral_map (P := P) (g := Y j) (hY j) (A := A) hA
    (f := f) hf
  rw [hmap]
  rfl

private lemma null_integral_map_sum_id {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    {Y : Fin k → Ω → EuclideanSpace ℝ (Fin d)} (hY : ∀ j, Measurable (Y j))
    {h : ℝ} (hh : 0 < h) :
    ∫ x in {x | ‖x‖ ≤ h}, x ∂(Measure.sum (fun j : Fin k => P.map (Y j))) =
      ∑ j : Fin k, ∫ ω in {ω | ‖Y j ω‖ ≤ h}, Y j ω ∂P := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h}
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => A.indicator id x
  have hA : MeasurableSet A := measurableSet_le continuous_norm.measurable measurable_const
  have hF : Measurable F := measurable_id.indicator hA
  have hInt : ∀ j : Fin k, Integrable F (P.map (Y j)) := by
    intro j
    refine Integrable.of_bound hF.aestronglyMeasurable h ?_
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ A
    · have hmem : x ∈ A := hx
      simp only [F, Set.indicator_of_mem hmem, id_eq]
      simpa [A] using hx
    · have hnot : x ∉ A := hx
      simp only [F, Set.indicator_of_notMem hnot, norm_zero]
      positivity
  rw [Measure.sum_fintype (fun j : Fin k => P.map (Y j))]
  change ∫ x in A, x ∂(∑ j : Fin k, P.map (Y j)) = _
  rw [← integral_indicator hA]
  change ∫ x, F x ∂(∑ j : Fin k, P.map (Y j)) = _
  rw [integral_finsetSum_measure (s := Finset.univ)
    (μ := fun j : Fin k => P.map (Y j)) (f := F) (fun j _ => hInt j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator hA]
  have hmap := null_setIntegral_map (P := P) (g := Y j) (hY j) (A := A) hA
    (f := id) measurable_id
  rw [hmap]
  rfl

private lemma null_tendsto_matrix_of_iff {α : Type*} {l : Filter α}
    {F : α → Fin d → Fin d → ℝ} {A : Fin d → Fin d → ℝ} :
    Tendsto (fun a => Matrix.of (F a)) l (𝓝 (Matrix.of A)) ↔ Tendsto F l (𝓝 A) := by
  rfl

/-! ### Theorem 7.14 -/

/-- [kallenberg2021], Theorem 7.14, with the null-array comparison theorem and the
characterization of convergence by truncated characteristics taken as hypotheses. -/
theorem IsNullArray.tendstoInDistribution_iff_of
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P) {T : LevyTriple d}
    (hZ : Measurable Z) (hT : HasCharacteristics (P'.map Z) T) {h : ℝ} (hh : 0 < h)
    (hsphere : T.levy {x | ‖x‖ = h} = 0)
    (hiff : ∀ {d : ℕ} {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
      {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
      {T : ℕ → LevyTriple d} {T₀ : LevyTriple d},
      (∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u =
        cexp (levyExponent (T n) u)) →
      (∀ u, charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u =
        cexp (levyExponent T₀ u)) →
      {h : ℝ} → 0 < h → T₀.levy {x | ‖x‖ = h} = 0 →
      (Tendsto μ atTop (𝓝 μ₀) ↔
        Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 (T₀.truncCov h)) ∧
          Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)) ∧
          TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy))
    (hsubseq : ∀ {Ω'' : Type} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
      {ξ' : (n : ℕ) → Fin (m n) → Ω'' → EuclideanSpace ℝ (Fin d)}
      {μ μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {h : ℝ},
      IsNullArray ξ P → 0 < h →
      (∀ n, iIndepFun (ξ' n) P'') →
      (∀ n j, HasLaw (ξ' n j)
        (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j).compoundPoisson P'') →
      (∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P) →
      (∀ n, HasLaw (fun ω ↦ ∑ j, (ξ' n j ω + truncMean ξ P h n j)) (μ' n) P'') →
      SubseqEquiv μ μ') :
    TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P' ↔
      TendstoPunctured (fun n ↦ ∑ j, P.map (ξ n j)) atTop T.levy ∧
        Tendsto (fun n ↦ (fun i k ↦ ∑ j,
          cov[fun ω ↦ {ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω i) ω,
            fun ω ↦ {ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω k) ω; P] :
          Matrix (Fin d) (Fin d) ℝ)) atTop (𝓝 (T.truncCov h)) ∧
        Tendsto (fun n ↦ ∑ j, ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω ∂P) atTop
          (𝓝 (T.truncDrift h)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let b : (n : ℕ) → Fin (m n) → E := fun n j => truncMean ξ P h n j
  let η : (n : ℕ) → Fin (m n) → Ω → E := fun n j ω => ξ n j ω - b n j
  have hη : ∀ n j, Measurable (η n j) := fun n j => (hnull.measurable n j).sub_const (b n j)
  let ν : (n : ℕ) → Fin (m n) → Measure E := fun n j => P.map (η n j)
  let ρ : (n : ℕ) × Fin (m n) → Measure E := fun p => (ν p.1 p.2).compoundPoisson
  haveI hρprob : ∀ p : (n : ℕ) × Fin (m n), IsProbabilityMeasure (ρ p) :=
    fun p => isProbabilityMeasure_compoundPoisson (ν p.1 p.2)
  obtain ⟨Ω'', mΩ'', P'', X, hXmeas, hXlaw, hXindep, hP''⟩ :=
    exists_hasLaw_indepFun (fun _ : (n : ℕ) × Fin (m n) => E) ρ
  letI : MeasurableSpace Ω'' := mΩ''
  haveI : IsProbabilityMeasure P'' := hP''
  let ξ' : (n : ℕ) → Fin (m n) → Ω'' → E := fun n j ω => X ⟨n, j⟩ ω
  have hindep : ∀ n, iIndepFun (ξ' n) P'' := by
    intro n
    exact hXindep.precomp (g := fun j : Fin (m n) => (⟨n, j⟩ : (n : ℕ) × Fin (m n)))
      (by intro j₁ j₂ hj; cases hj; rfl)
  have hlaw' : ∀ n j, HasLaw (ξ' n j)
      (P.map fun ω ↦ ξ n j ω - truncMean ξ P h n j).compoundPoisson P'' := by
    intro n j
    exact hXlaw ⟨n, j⟩
  let μ : ℕ → ProbabilityMeasure E :=
    fun n => ⟨P.map fun ω => ∑ j, ξ n j ω, inferInstance⟩
  let μ' : ℕ → ProbabilityMeasure E :=
    fun n => ⟨P''.map fun ω => ∑ j, (ξ' n j ω + b n j), inferInstance⟩
  have hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P := by
    intro n
    have hme : Measurable (fun ω => ∑ j, ξ n j ω) :=
      Finset.measurable_fun_sum _ fun j _ => hnull.measurable n j
    simpa [μ] using hasLaw_map hme.aemeasurable
  have hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, (ξ' n j ω + b n j)) (μ' n) P'' := by
    intro n
    have hme : Measurable (fun ω => ∑ j, (ξ' n j ω + b n j)) :=
      Finset.measurable_fun_sum _ fun j _ => (hXmeas ⟨n, j⟩).add_const (b n j)
    simpa [μ', ξ'] using hasLaw_map hme.aemeasurable
  have hsub : SubseqEquiv μ μ' :=
    hsubseq (Ω'' := Ω'') (P'' := P'') (ξ' := ξ') (μ := μ) (μ' := μ') (h := h)
      hnull hh hindep hlaw' hμ hμ'
  let μ₀ : ProbabilityMeasure E := ⟨P'.map Z, inferInstance⟩
  have hμlim_iff : Tendsto μ atTop (𝓝 μ₀) ↔ Tendsto μ' atTop (𝓝 μ₀) := by
    have h := hsub id strictMono_id μ₀
    simpa [Function.comp_def] using h
  have hLHS_iff : TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z
      (fun _ ↦ P) P' ↔ Tendsto μ atTop (𝓝 μ₀) := by
    constructor
    · intro hTID
      simpa [μ, μ₀, E] using hTID.tendsto
    · intro hlim
      refine ⟨fun n => (Finset.measurable_fun_sum _ fun j _ => hnull.measurable n j).aemeasurable,
        hZ.aemeasurable, ?_⟩
      simpa [μ, μ₀, E] using hlim
  have hfin : ∀ n j, IsFiniteMeasure (ν n j) := fun n j => inferInstance
  let T' : ℕ → LevyTriple d := fun n => null_rowLevyTriple (ν n) (hfin n) (∑ j, b n j)
  have hchar' : ∀ n u, charFun (μ' n : Measure E) u = cexp (levyExponent (T' n) u) := by
    intro n u
    have hrow := null_charFun_sum_compoundPoisson (ν n) (hfin n) (hindep n)
      (fun j => hlaw' n j) (b n) u
    simpa [μ', T', E, b, ξ', ν, η] using hrow
  have hchar₀ : ∀ u, charFun (μ₀ : Measure E) u = cexp (levyExponent T u) := by
    intro u
    simpa [μ₀, E] using charFun_eq_cexp_levyExponent hT u
  let I : Prop := TendstoPunctured (fun n => ∑ j : Fin (m n), P.map (ξ n j)) atTop T.levy
  let I' : Prop := TendstoPunctured (fun n => ∑ j : Fin (m n), P.map (η n j)) atTop T.levy
  let II : ℕ → Fin d → Fin d → ℝ := fun n i k => ∑ j : Fin (m n),
    cov[fun ω => ({ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω => ξ n j ω i) ω),
      fun ω => ({ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω => ξ n j ω k) ω); P]
  let II' : ℕ → Fin d → Fin d → ℝ := fun n i k => ∑ j : Fin (m n),
    ∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω i * η n j ω k ∂P
  let III : ℕ → E := fun n => ∑ j : Fin (m n),
    ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω ∂P
  let III' : ℕ → E := fun n => ∑ j : Fin (m n),
    (b n j + ∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω ∂P)
  have hIII_b : ∀ n, III n = ∑ j : Fin (m n), b n j := fun n => rfl
  have hTcov : ∀ n, (T' n).truncCov h = Matrix.of (II' n) := by
    intro n
    apply Matrix.ext
    intro i k
    rw [Matrix.of_apply]
    change (null_rowLevyTriple (ν n) (hfin n) (∑ j, b n j)).truncCov h i k = _
    rw [null_truncCov_rowLevyTriple]
    exact null_integral_map_sum_coord_mul_coord (Y := η n) (hη n) hh i k
  have hTdrift : ∀ n, (T' n).truncDrift h = III' n := by
    intro n
    change (null_rowLevyTriple (ν n) (hfin n) (∑ j, b n j)).truncDrift h = _
    rw [null_truncDrift_rowLevyTriple]
    rw [show (∫ x in {x | ‖x‖ ≤ h}, x ∂Measure.sum (ν n)) =
        ∑ j : Fin (m n), ∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω ∂P from
      null_integral_map_sum_id (Y := η n) (hη n) hh]
    rw [← Finset.sum_add_distrib]
  have hTlevy_eq : ∀ n, (T' n).levy = (∑ j : Fin (m n), P.map (η n j)).restrict {0}ᶜ := by
    intro n
    change (Measure.sum (ν n)).restrict {0}ᶜ = _
    rw [Measure.sum_fintype]
  have hTlevy_iff : TendstoPunctured (fun n => (T' n).levy) atTop T.levy ↔ I' := by
    constructor <;> intro h f hf
    · have hf0 : f 0 = 0 := hf.eventually_eq_zero.self_of_nhds
      have h := h f hf
      refine h.congr fun n => ?_
      change ∫⁻ x, ENNReal.ofReal (f x) ∂(T' n).levy =
        ∫⁻ x, ENNReal.ofReal (f x) ∂(∑ j : Fin (m n), P.map (η n j))
      rw [hTlevy_eq n, null_lintegral_restrict_compl_zero_ofReal_eq _ hf0]
    · have hf0 : f 0 = 0 := hf.eventually_eq_zero.self_of_nhds
      have h := h f hf
      refine h.congr fun n => ?_
      change ∫⁻ x, ENNReal.ofReal (f x) ∂(∑ j : Fin (m n), P.map (η n j)) =
        ∫⁻ x, ENNReal.ofReal (f x) ∂(T' n).levy
      rw [hTlevy_eq n, null_lintegral_restrict_compl_zero_ofReal_eq _ hf0]
  have h_μ'_iff : Tendsto μ' atTop (𝓝 μ₀) ↔
      I' ∧ Tendsto II' atTop (𝓝 (fun i k => (T.truncCov h) i k)) ∧
        Tendsto III' atTop (𝓝 (T.truncDrift h)) := by
    have hiff' := hiff (μ := μ') (μ₀ := μ₀) (T := T') (T₀ := T) hchar' hchar₀ hh hsphere
    rw [hiff']
    constructor
    · rintro ⟨hC, hD, hL⟩
      refine ⟨hTlevy_iff.mp hL, ?_, ?_⟩
      · have hC' : Tendsto (fun n => Matrix.of (II' n)) atTop
            (𝓝 (Matrix.of (fun i k => (T.truncCov h) i k))) := by
          have h := hC
          simp_rw [hTcov] at h
          convert h using 2
          apply Matrix.ext
          intro i k
          rw [Matrix.of_apply]
        exact null_tendsto_matrix_of_iff.mp hC'
      · simpa [hTdrift] using hD
    · rintro ⟨hL, hC, hD⟩
      refine ⟨?_, ?_, hTlevy_iff.mpr hL⟩
      · have hC' := null_tendsto_matrix_of_iff.mpr hC
        have hlim : Matrix.of (fun i k => (T.truncCov h) i k) = T.truncCov h := by
          apply Matrix.ext
          intro i k
          rw [Matrix.of_apply]
        rw [hlim] at hC'
        refine hC'.congr fun n => ?_
        rw [hTcov n]
      · simpa [hTdrift] using hD
  have hmaxb := null_tendsto_iSup_norm_truncMean hnull hh
  have hI_of_I' : I' → I := by
    intro hI'
    have hbneg : Tendsto (fun n => ⨆ j : Fin (m n), ‖-b n j‖) atTop (𝓝 0) := by
      simpa using hmaxb
    have h := null_tendstoPunctured_of_sub_const (X := η) (hX := hη)
      (b := fun n j => -b n j) hbneg T.isLevyMeasure hI'
    simpa [η, sub_neg_eq_add, sub_add_cancel] using h
  have hI'_of_I : I → I' := by
    intro hI
    exact null_tendstoPunctured_of_sub_const (X := ξ) (hX := hnull.measurable) (b := b)
      hmaxb T.isLevyMeasure hI
  have htail_from_I : I → ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (∑ j : Fin (m n), P {ω | ‖ξ n j ω‖ > h}).toReal ≤ C := by
    intro hI
    obtain ⟨C, hC, htail⟩ := null_exists_bound_sum_measure_norm_gt
      (X := ξ) hnull.measurable T.isLevyMeasure hI hh
    refine ⟨C, hC, fun n => ?_⟩
    simpa [gt_iff_lt] using htail n
  have hbdry_from_I : I → ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      (∑ j : Fin (m n), P {ω | |‖ξ n j ω‖ - h| ≤ δ}).toReal ≤ ε :=
    fun hI => null_exists_eventually_boundary_sum_le hnull.measurable T.isLevyMeasure hI hh hsphere
  have hdiff_cov : I → Tendsto (fun n => II' n - II n) atTop (𝓝 0) := by
    intro hI
    obtain ⟨C, hC, htail⟩ := htail_from_I hI
    have hbdry := hbdry_from_I hI
    change Tendsto (fun n => fun i k : Fin d => (II' n - II n) i k) atTop
      (𝓝 (fun i k : Fin d => (0 : ℝ)))
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro k
    have hcut : Tendsto (fun n => ∑ j : Fin (m n),
        (∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω i * η n j ω k ∂P -
          ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, η n j ω i * η n j ω k ∂P)) atTop (𝓝 0) := by
      refine null_cutoff_sum_diff_tendsto_zero hnull.measurable hh hmaxb
        (G := fun n j ω => η n j ω i * η n j ω k) (C := (h + 1) ^ 2) ?_ (by positivity) ?_ hbdry
      · intro n j
        exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
          (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).measurable.comp (hη n j)
      · filter_upwards [hmaxb.eventually (Iio_mem_nhds zero_lt_one)] with n hn j
        have hle_sup : ‖b n j‖ ≤ ⨆ j : Fin (m n), ‖b n j‖ := by
          have hbdd : BddAbove (Set.range fun j : Fin (m n) => ‖b n j‖) := Finite.bddAbove_range _
          exact le_ciSup hbdd j
        have hbj : ‖b n j‖ < 1 := lt_of_le_of_lt hle_sup hn
        constructor
        · intro ω hω
          have hηle : ‖η n j ω‖ ≤ h + 1 := by
            have htri : ‖η n j ω‖ ≤ ‖ξ n j ω‖ + ‖b n j‖ := norm_sub_le _ _
            linarith
          have hi : |η n j ω i| ≤ ‖η n j ω‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (η n j ω) i
          have hk : |η n j ω k| ≤ ‖η n j ω‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (η n j ω) k
          rw [Real.norm_eq_abs, abs_mul]
          have hmul : |η n j ω i| * |η n j ω k| ≤ ‖η n j ω‖ ^ 2 := by
            rw [sq]; exact mul_le_mul hi hk (abs_nonneg _) (norm_nonneg _)
          have hsq : ‖η n j ω‖ ^ 2 ≤ (h + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hηle 2
          exact hmul.trans hsq
        · intro ω hω
          have hi : |η n j ω i| ≤ ‖η n j ω‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (η n j ω) i
          have hk : |η n j ω k| ≤ ‖η n j ω‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (η n j ω) k
          rw [Real.norm_eq_abs, abs_mul]
          have hmul : |η n j ω i| * |η n j ω k| ≤ ‖η n j ω‖ ^ 2 := by
            rw [sq]; exact mul_le_mul hi hk (abs_nonneg _) (norm_nonneg _)
          have hsq : ‖η n j ω‖ ^ 2 ≤ (h + 1) ^ 2 := by
            have hle : ‖η n j ω‖ ≤ h := hω
            have hnonneg : 0 ≤ h + 1 := by linarith
            nlinarith [norm_nonneg (η n j ω)]
          exact hmul.trans hsq
    have htail0 := null_tendsto_cov_tail_zero (ξ := ξ) (h := h) (b := b) hmaxb hC htail i k
    have hdiff_eq : ∀ n, (II' n - II n) i k =
        (∑ j : Fin (m n), (∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω i * η n j ω k ∂P -
          ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, η n j ω i * η n j ω k ∂P)) -
        (∑ j : Fin (m n), b n j i * b n j k * (P {ω | ‖ξ n j ω‖ > h}).toReal) := by
      intro n
      have hII_eq : II n i k =
          (∑ j : Fin (m n), ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, η n j ω i * η n j ω k ∂P) +
          ∑ j : Fin (m n), b n j i * b n j k * (P {ω | ‖ξ n j ω‖ > h}).toReal := by
        dsimp [II]
        rw [Finset.sum_congr rfl (fun j _ =>
          null_covariance_eq_integral (hnull.measurable n j) hh (b n j) rfl i k)]
        rw [Finset.sum_add_distrib]
      have hII'_eq : II' n i k =
          ∑ j : Fin (m n), ∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω i * η n j ω k ∂P := rfl
      change II' n i k - II n i k = _
      rw [hII_eq, hII'_eq]
      have h1 : (∑ j : Fin (m n), ∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω i * η n j ω k ∂P) -
          ((∑ j : Fin (m n), ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, η n j ω i * η n j ω k ∂P) +
            ∑ j : Fin (m n), b n j i * b n j k * (P {ω | ‖ξ n j ω‖ > h}).toReal) =
          ((∑ j : Fin (m n), ∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω i * η n j ω k ∂P) -
            ∑ j : Fin (m n), ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, η n j ω i * η n j ω k ∂P) -
            ∑ j : Fin (m n), b n j i * b n j k * (P {ω | ‖ξ n j ω‖ > h}).toReal := by ring
      rw [h1, ← Finset.sum_sub_distrib]
    have hdiff0 : Tendsto (fun n => (∑ j : Fin (m n),
        (∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω i * η n j ω k ∂P -
          ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, η n j ω i * η n j ω k ∂P)) -
        (∑ j : Fin (m n), b n j i * b n j k * (P {ω | ‖ξ n j ω‖ > h}).toReal))
        atTop (𝓝 0) := by
      simpa using hcut.sub htail0
    simpa [hdiff_eq] using hdiff0
  have hdiff_drift : I → Tendsto (fun n => III' n - III n) atTop (𝓝 0) := by
    intro hI
    obtain ⟨C, hC, htail⟩ := htail_from_I hI
    have hbdry := hbdry_from_I hI
    have hcut : Tendsto (fun n => ∑ j : Fin (m n),
        (∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω ∂P -
          ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, η n j ω ∂P)) atTop (𝓝 0) := by
      refine null_cutoff_sum_diff_tendsto_zero hnull.measurable hh hmaxb
        (G := fun n j => η n j) (C := h + 1) (hη) (by positivity) ?_ hbdry
      filter_upwards [hmaxb.eventually (Iio_mem_nhds zero_lt_one)] with n hn j
      have hle_sup : ‖b n j‖ ≤ ⨆ j : Fin (m n), ‖b n j‖ := by
        have hbdd : BddAbove (Set.range fun j : Fin (m n) => ‖b n j‖) := Finite.bddAbove_range _
        exact le_ciSup hbdd j
      have hbj : ‖b n j‖ < 1 := lt_of_le_of_lt hle_sup hn
      constructor
      · intro ω hω
        calc ‖η n j ω‖ ≤ ‖ξ n j ω‖ + ‖b n j‖ := norm_sub_le _ _
          _ ≤ h + 1 := by linarith
      · intro ω hω
        linarith
    have htail0 := null_tendsto_drift_tail_zero (ξ := ξ) (h := h) (b := b) hmaxb hC htail
    have hdiff_eq : ∀ n, III' n - III n =
        (∑ j : Fin (m n), (∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω ∂P -
          ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, η n j ω ∂P)) +
        ∑ j : Fin (m n), (P {ω | ‖ξ n j ω‖ > h}).toReal • b n j := by
      intro n
      rw [hIII_b n]
      dsimp [III']
      have hpoint : ∀ j : Fin (m n),
          (b n j + ∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω ∂P) = b n j +
            ((∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω ∂P -
              ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, η n j ω ∂P) +
              (P {ω | ‖ξ n j ω‖ > h}).toReal • b n j) := by
        intro j
        rw [← null_integral_sub_truncMean (hnull.measurable n j) (b n j) rfl]
        abel
      simp_rw [hpoint]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      abel
    have hdiff0 : Tendsto (fun n =>
        (∑ j : Fin (m n), (∫ ω in {ω | ‖η n j ω‖ ≤ h}, η n j ω ∂P -
          ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, η n j ω ∂P)) +
        ∑ j : Fin (m n), (P {ω | ‖ξ n j ω‖ > h}).toReal • b n j) atTop (𝓝 0) := by
      simpa using hcut.add htail0
    simpa [hdiff_eq] using hdiff0
  have h_triple_iff :
      I' ∧ Tendsto II' atTop (𝓝 (fun i k => (T.truncCov h) i k)) ∧
          Tendsto III' atTop (𝓝 (T.truncDrift h)) ↔
        I ∧ Tendsto II atTop (𝓝 (fun i k => (T.truncCov h) i k)) ∧
          Tendsto III atTop (𝓝 (T.truncDrift h)) := by
    constructor
    · rintro ⟨hI', hII', hIII'⟩
      have hI := hI_of_I' hI'
      have hIIdiff := hdiff_cov hI
      have hIIIdiff := hdiff_drift hI
      have hII : Tendsto II atTop (𝓝 (fun i k => (T.truncCov h) i k)) := by
        have h := hII'.sub hIIdiff
        simpa [sub_sub_cancel, sub_zero] using h
      have hIII : Tendsto III atTop (𝓝 (T.truncDrift h)) := by
        have h := hIII'.sub hIIIdiff
        simpa [sub_sub_cancel, sub_zero] using h
      exact ⟨hI, hII, hIII⟩
    · rintro ⟨hI, hII, hIII⟩
      have hI' := hI'_of_I hI
      have hIIdiff := hdiff_cov hI
      have hIIIdiff := hdiff_drift hI
      have hII' : Tendsto II' atTop (𝓝 (fun i k => (T.truncCov h) i k)) := by
        have h := hII.add hIIdiff
        simpa [add_sub_cancel_left, add_zero] using h
      have hIII' : Tendsto III' atTop (𝓝 (T.truncDrift h)) := by
        have h := hIII.add hIIIdiff
        simpa [add_sub_cancel_left, add_zero] using h
      exact ⟨hI', hII', hIII'⟩
  rw [hLHS_iff, hμlim_iff, h_μ'_iff]
  refine h_triple_iff.trans ?_
  constructor <;> intro h <;> simpa [I, II, III, b, η] using h

end Kallenberg.Internal.InfinitelyDivisible
