/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.LevyProcess
public import Kallenberg.InfinitelyDivisible.LevyKhinchin
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Auxiliary results: Lévy processes: probability, measurability, characteristics

Lemmas for the proofs of the statements of `Kallenberg.Feller.Characteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg.Internal.InfinitelyDivisible
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Kallenberg.Internal.Feller

/-- Convolution powers of the law of `X s` are the laws of `X (k s)`. -/
private lemma IsLevyProcess.convPower_map_eval {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) (k : ℕ) (s : ℝ≥0) :
    (P.map (X s)).convPower k = P.map (X ((k : ℝ≥0) * s)) := by
  have hP := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).1
  induction k with
  | zero =>
      rw [Measure.convPower, Nat.cast_zero, zero_mul]
      have h0 : X (0 : ℝ≥0) =ᵐ[P] (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) := by
        filter_upwards [hX.zero] with ω hω
        exact hω
      rw [Measure.map_congr h0, Measure.map_const]
      simp
  | succ k ih =>
      rw [Measure.convPower, ih, ← IsLevyProcess.map_add_eq_conv hX ((k : ℝ≥0) * s) s]
      congr 1
      have harg : (k : ℝ≥0) * s + s = ((k + 1 : ℕ) : ℝ≥0) * s := by
        push_cast
        ring
      rw [harg]

/-- Every law of the process is infinitely divisible: `X s` is the sum of `n` independent copies
of `X (s / n)`. -/
private lemma IsLevyProcess.isInfinitelyDivisible_map_eval {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) (s : ℝ≥0) :
    Measure.IsInfinitelyDivisible (P.map (X s)) := by
  have hP : IsProbabilityMeasure P := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).1
  intro n hn
  refine ⟨P.map (X (s * (n : ℝ≥0)⁻¹)), inferInstance, ?_⟩
  rw [IsLevyProcess.convPower_map_eval hX n (s * (n : ℝ≥0)⁻¹)]
  have hcancel : (n : ℝ≥0) * (s * (n : ℝ≥0)⁻¹) = s := by
    rw [← mul_assoc, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]
  rw [hcancel]

/-- The characteristic function of `X (1 / n)` is the `n`-th root of that of `X 1` determined by
the characteristic triple. -/
private lemma IsLevyProcess.charFun_inv_nat {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) {T : LevyTriple d}
    (hT : HasCharacteristics (P.map (X 1)) T) {n : ℕ} (hn : n ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map (X ((n : ℝ≥0)⁻¹))) u =
      cexp (((((n : ℝ)⁻¹ : ℝ) : ℂ)) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u) := by
  have hP : IsProbabilityMeasure P := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).1
  have hdiv : Measure.IsInfinitelyDivisible (P.map (X ((n : ℝ≥0)⁻¹))) :=
    IsLevyProcess.isInfinitelyDivisible_map_eval hX ((n : ℝ≥0)⁻¹)
  obtain ⟨T', hT'⟩ :=
    (Kallenberg.isInfinitelyDivisible_iff_exists_hasCharacteristics
      (P.map (X ((n : ℝ≥0)⁻¹)))).mp hdiv
  have hconv : (P.map (X ((n : ℝ≥0)⁻¹))).convPower n = P.map (X 1) := by
    rw [IsLevyProcess.convPower_map_eval hX n ((n : ℝ≥0)⁻¹)]
    congr 1
    rw [mul_inv_cancel₀]
    exact Nat.cast_ne_zero.mpr hn
  have hpow : ∀ u : EuclideanSpace ℝ (Fin d),
      charFun (P.map (X ((n : ℝ≥0)⁻¹))) u ^ n =
        cexp (Kallenberg.Internal.InfinitelyDivisible.levyExponent T u) := by
    intro u
    rw [← charFun_convPower (P.map (X ((n : ℝ≥0)⁻¹))) n u, hconv,
      charFun_eq_cexp_levyExponent hT u]
  have hcexp : ∀ u : EuclideanSpace ℝ (Fin d),
      cexp (Kallenberg.Internal.InfinitelyDivisible.levyExponent (scaleLevyTriple T' n) u) =
        cexp (Kallenberg.Internal.InfinitelyDivisible.levyExponent T u) := by
    intro u
    rw [levyExponent_scaleLevyTriple, NNReal.coe_natCast]
    have hcast : ((n : ℝ) : ℂ) = (n : ℂ) := by push_cast; rfl
    rw [hcast, Complex.exp_nat_mul, ← charFun_eq_cexp_levyExponent hT' u]
    exact hpow u
  have hexp : Kallenberg.Internal.InfinitelyDivisible.levyExponent (scaleLevyTriple T' n) =
      Kallenberg.Internal.InfinitelyDivisible.levyExponent T :=
    Kallenberg.Internal.InfinitelyDivisible.levyExponent_eq_of_cexp_eq hcexp
  have hψ' : ∀ u : EuclideanSpace ℝ (Fin d),
      Kallenberg.Internal.InfinitelyDivisible.levyExponent T' u =
        ((((n : ℝ)⁻¹ : ℝ) : ℂ)) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u := by
    intro u
    have h1 := congrFun hexp u
    rw [levyExponent_scaleLevyTriple, NNReal.coe_natCast] at h1
    have hnC : ((n : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
    calc Kallenberg.Internal.InfinitelyDivisible.levyExponent T' u
        = (((n : ℝ) : ℂ)⁻¹) * (((n : ℝ) : ℂ) *
            Kallenberg.Internal.InfinitelyDivisible.levyExponent T' u) := by
          rw [← mul_assoc, inv_mul_cancel₀ hnC, one_mul]
      _ = (((n : ℝ) : ℂ)⁻¹) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u := by rw [h1]
      _ = ((((n : ℝ)⁻¹ : ℝ) : ℂ)) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u := by
          rw [← Complex.ofReal_inv]
  rw [charFun_eq_cexp_levyExponent hT' u, hψ' u]

/-- The characteristic function of `X (k / n)`. -/
private lemma IsLevyProcess.charFun_rat {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) {T : LevyTriple d}
    (hT : HasCharacteristics (P.map (X 1)) T) (k n : ℕ) (hn : n ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map (X ((k : ℝ≥0) * (n : ℝ≥0)⁻¹))) u =
      cexp ((((k : ℝ) * (n : ℝ)⁻¹ : ℝ) : ℂ) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u) := by
  have hP : IsProbabilityMeasure P := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).1
  have hinv := IsLevyProcess.charFun_inv_nat hX hT hn u
  have hpow := IsLevyProcess.convPower_map_eval hX k ((n : ℝ≥0)⁻¹)
  rw [← hpow, charFun_convPower, hinv]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The law of `X 1` is infinitely divisible, and hence has unique characteristics. -/
theorem IsLevyProcess_existsUnique_hasCharacteristics {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) :
    ∃! T : LevyTriple d, HasCharacteristics (P.map (X 1)) T := by
  have hP : IsProbabilityMeasure P :=
    (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).1
  have hdiv : Measure.IsInfinitelyDivisible (P.map (X 1)) :=
    IsLevyProcess.isInfinitelyDivisible_map_eval hX 1
  obtain ⟨T, hT⟩ :=
    (Kallenberg.isInfinitelyDivisible_iff_exists_hasCharacteristics (P.map (X 1))).mp hdiv
  exact ⟨T, hT, fun T' hT' ↦ HasCharacteristics.unique hT' hT⟩

/-- The characteristic function of `X t` is the exponential of `t` times the Lévy–Khinchin
exponent of the characteristics of `X 1`. -/
theorem IsLevyProcess.charFun_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) {T : LevyTriple d}
    (hT : HasCharacteristics (P.map (X 1)) T) (t : ℝ≥0) (u : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map (X t)) u =
      cexp ((t : ℂ) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u) := by
  have hP : IsProbabilityMeasure P := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).1
  have hmeas := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).2
  have hrat : ∀ (r : ℚ) (hr : 0 ≤ r),
      charFun (P.map (X (⟨(r : ℝ), by exact_mod_cast hr⟩ : ℝ≥0))) u =
        cexp (((r : ℝ) : ℂ) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u) := by
    intro r hr
    set k : ℕ := r.num.toNat with hk
    set mm : ℕ := r.den with hmm
    have hmm0 : mm ≠ 0 := by
      rw [hmm]
      exact r.den_ne_zero
    have hnum : (r.num : ℤ) = (k : ℤ) := by
      rw [hk]
      exact (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)).symm
    have hr_eq : (r : ℝ) = (k : ℝ) * (mm : ℝ)⁻¹ := by
      have h2 : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
        have h := congrArg (fun q : ℚ => (q : ℝ)) (Rat.num_div_den r).symm
        rw [h]
        push_cast
        rfl
      have hnumR : (r.num : ℝ) = (k : ℝ) := by exact_mod_cast hnum
      rw [h2, hnumR, hmm]
      simp [div_eq_mul_inv]
    have hXeq : (⟨(r : ℝ), by exact_mod_cast hr⟩ : ℝ≥0) =
        (k : ℝ≥0) * (mm : ℝ≥0)⁻¹ := by
      ext
      push_cast
      exact hr_eq
    rw [hXeq, IsLevyProcess.charFun_rat hX hT k mm hmm0 u, hr_eq]
  obtain ⟨r, _, _, hrtend⟩ := Real.exists_seq_rat_strictMono_tendsto (t : ℝ)
  let r' : ℕ → ℚ := fun n ↦ max (r n) 0
  let q : ℕ → ℝ≥0 := fun n ↦ ⟨((r' n : ℚ) : ℝ), by exact_mod_cast le_max_right (r n) 0⟩
  have hq_char : ∀ n, charFun (P.map (X (q n))) u =
      cexp (((r' n : ℝ) : ℂ) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u) :=
    fun n ↦ hrat (r' n) (le_max_right (r n) 0)
  have hq_tend : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 (t : ℝ)) := by
    have h1 : Tendsto (fun n ↦ max ((r n : ℚ) : ℝ) 0) atTop (𝓝 (max (t : ℝ) 0)) :=
      ((continuous_id.max continuous_const).tendsto (t : ℝ)).comp hrtend
    rw [max_eq_left t.coe_nonneg] at h1
    refine h1.congr fun n ↦ ?_
    change max ((r n : ℚ) : ℝ) 0 = ((max (r n) 0 : ℚ) : ℝ)
    rw [Rat.cast_max]
    simp
  have hq_tend_nn : Tendsto q atTop (𝓝 t) := NNReal.tendsto_coe.mp hq_tend
  have htim : TendstoInMeasure P (fun n ↦ X (q n)) atTop (X t) := by
    intro ε hε
    exact (hX.tendstoInMeasure t ε hε).comp hq_tend_nn
  have hdist : TendstoInDistribution (fun n ↦ X (q n)) atTop (X t) (fun _ ↦ P) P :=
    htim.tendstoInDistribution (fun n ↦ hmeas (q n))
  have hchar_tend : Tendsto (fun n ↦ charFun (P.map (X (q n))) u) atTop
      (𝓝 (charFun (P.map (X t)) u)) :=
    hdist.tendsto_charFun u
  have hrhs_tend : Tendsto (fun n ↦ cexp (((r' n : ℝ) : ℂ) *
      Kallenberg.Internal.InfinitelyDivisible.levyExponent T u)) atTop
      (𝓝 (cexp (((t : ℝ) : ℂ) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u))) := by
    have hqC : Tendsto (fun n ↦ ((r' n : ℝ) : ℂ)) atTop (𝓝 (((t : ℝ) : ℂ))) := by
      have hqR : Tendsto (fun n ↦ ((r' n : ℚ) : ℝ)) atTop (𝓝 (t : ℝ)) := by
        have h1 : Tendsto (fun n ↦ max ((r n : ℚ) : ℝ) 0) atTop (𝓝 (max (t : ℝ) 0)) :=
          ((continuous_id.max continuous_const).tendsto (t : ℝ)).comp hrtend
        rw [max_eq_left t.coe_nonneg] at h1
        refine h1.congr fun n ↦ ?_
        simp [r', Rat.cast_max]
      exact (Complex.continuous_ofReal.tendsto _).comp hqR
    exact (Complex.continuous_exp.tendsto _).comp (hqC.mul tendsto_const_nhds)
  have hcongr : Tendsto (fun n ↦ charFun (P.map (X (q n))) u) atTop
      (𝓝 (cexp (((t : ℝ) : ℂ) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u))) :=
    hrhs_tend.congr fun n ↦ (hq_char n).symm
  simpa using tendsto_nhds_unique hchar_tend hcongr

end Kallenberg.Internal.Feller
