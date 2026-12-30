/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Probability.Distributions.Exponential
public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.Internal.JumpProcess.GeneratingFunctions

/-! # Auxiliary results ([kallenberg2021], 13.18 and 13.19)

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.CriticalBienayme`. For a critical
offspring law with variance `2 c`, the generating function `f` satisfies
`1 / (1 - f(s)) = 1 / (1 - s) + D(s)` on `[0, 1)`, with `D` continuous on `[0, 1]` and `D(1) = c`.
Summation along the iterates of `f` and a uniform Cesàro argument give 13.19. Then 13.18 follows
with `s = 0` and `s = exp (-u / n)`, and with the continuity theorem for Laplace transforms. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-! ### The generating function of a critical variable near `1` -/

section OneVariable

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The second-order remainder of `s ^ k` at `1`, divided by `(1 - s) ^ 2`. -/
private def powRemainder (k : ℕ) (s : ℝ) : ℝ := ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range i, s ^ j

private theorem powRemainder_succ (k : ℕ) (s : ℝ) :
    powRemainder (k + 1) s = powRemainder k s + ∑ j ∈ Finset.range k, s ^ j :=
  Finset.sum_range_succ _ _

private theorem pow_eq_powRemainder (k : ℕ) (s : ℝ) :
    s ^ k = 1 - k * (1 - s) + (1 - s) ^ 2 * powRemainder k s := by
  induction k with
  | zero => simp [powRemainder]
  | succ k ih =>
    rw [powRemainder_succ]
    push_cast
    linear_combination ih - (1 - s) * mul_neg_geom_sum s k

private theorem powRemainder_one (k : ℕ) : powRemainder k 1 = ((k : ℝ) ^ 2 - k) / 2 := by
  induction k with
  | zero => simp [powRemainder]
  | succ k ih =>
    rw [powRemainder_succ, ih]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    ring

private theorem powRemainder_nonneg (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ powRemainder k s :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs _

private theorem powRemainder_le (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : powRemainder k s ≤ powRemainder k 1 :=
  Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ hs.1 hs.2 _

private theorem continuous_powRemainder (k : ℕ) : Continuous (powRemainder k) := by
  unfold powRemainder
  fun_prop

/-- Second-order expansion at `1` of the generating function of a variable with mean `1` and
variance `2 c`: `f(s) = s + (1 - s)² R(s)` on `[0, 1]`, with `R` continuous, `0 ≤ R ≤ c` and
`R(1) = c`. -/
theorem exists_pgf_eq_add_sq_mul {Y : Ω → ℕ} (hY : Measurable Y) (hμ : ∫ ω, (Y ω : ℝ) ∂P = 1)
    (hL2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 P) {c : ℝ} (hc : Var[fun ω ↦ (Y ω : ℝ); P] = 2 * c) :
    ∃ R : ℝ → ℝ, ContinuousOn R (Set.Icc 0 1) ∧ R 1 = c ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ R s ∧ R s ≤ c) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, pgf Y P s = s + (1 - s) ^ 2 * R s := by
  have hint : Integrable (fun ω ↦ (Y ω : ℝ)) P := hL2.integrable one_le_two
  have hsq : Integrable (fun ω ↦ (Y ω : ℝ) ^ 2) P := hL2.integrable_sq
  have hsqI : ∫ ω, (Y ω : ℝ) ^ 2 ∂P = 2 * c + 1 := by
    have h := variance_eq_sub hL2
    rw [hc, hμ] at h
    have h' : ∫ ω, ((fun ω ↦ (Y ω : ℝ)) ^ 2) ω ∂P = ∫ ω, (Y ω : ℝ) ^ 2 ∂P := rfl
    rw [h'] at h
    linarith
  have hm (s : ℝ) : AEStronglyMeasurable (fun ω ↦ powRemainder (Y ω) s) P :=
    ((measurable_of_countable fun k : ℕ ↦ powRemainder k s).comp hY).aestronglyMeasurable
  have hb : Integrable (fun ω ↦ powRemainder (Y ω) 1) P := by
    simp_rw [powRemainder_one]
    exact (hsq.sub hint).div_const 2
  have hle (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ∀ᵐ ω ∂P, ‖powRemainder (Y ω) s‖ ≤ powRemainder (Y ω) 1 :=
    ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (powRemainder_nonneg _ hs.1)]
      exact powRemainder_le _ hs
  have hi (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun ω ↦ powRemainder (Y ω) s) P :=
    hb.mono' (hm s) (hle s hs)
  have h1 : ∫ ω, powRemainder (Y ω) 1 ∂P = c := by
    simp_rw [powRemainder_one]
    rw [integral_div, integral_sub hsq hint, hsqI, hμ]
    ring
  refine ⟨fun s ↦ ∫ ω, powRemainder (Y ω) s ∂P, ?_, h1, fun s hs ↦ ⟨?_, ?_⟩, fun s hs ↦ ?_⟩
  · exact continuousOn_of_dominated (fun s _ ↦ hm s) hle hb
      (ae_of_all _ fun ω ↦ (continuous_powRemainder _).continuousOn)
  · exact integral_nonneg fun ω ↦ powRemainder_nonneg _ hs.1
  · exact (integral_mono (hi s hs) hb fun ω ↦ powRemainder_le _ hs).trans_eq h1
  · have h2 : pgf Y P s = ∫ ω, (1 - (Y ω : ℝ) * (1 - s) + (1 - s) ^ 2 * powRemainder (Y ω) s) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ pow_eq_powRemainder _ _)
    have h3 : Integrable (fun ω ↦ 1 - (Y ω : ℝ) * (1 - s)) P := (integrable_const _).sub (hint.mul_const _)
    rw [h2, integral_add h3 ((hi s hs).const_mul _),
      integral_sub (integrable_const _) (hint.mul_const _), integral_mul_const, integral_const_mul, hμ]
    simp

/-- If `Y` is not almost surely `0`, then its generating function is smaller than `1` on `[0, 1)`.
-/
theorem pgf_lt_one_of_not_ae_eq_zero {Y : Ω → ℕ} (hY : Measurable Y) (h : ¬ ∀ᵐ ω ∂P, Y ω = 0) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : pgf Y P s < 1 := by
  have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hp := integrable_pow_natCast (P := P) hY hsI
  have hnn : 0 ≤ fun ω ↦ 1 - s ^ Y ω := fun ω ↦ sub_nonneg.2 (pow_le_one₀ hs.1 hs.2.le)
  have hI : ∫ ω, (1 - s ^ Y ω) ∂P = 1 - pgf Y P s := by
    rw [integral_sub (integrable_const _) hp]
    simp [pgf]
  have h0 : 0 ≤ 1 - pgf Y P s := hI ▸ integral_nonneg hnn
  refine lt_of_le_of_ne (sub_nonneg.1 h0) fun h1 ↦ h ?_
  rw [h1, sub_self] at hI
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnn ((integrable_const _).sub hp)).1 hI] with ω hω
  by_contra hne
  have h2 : 1 - s ^ Y ω = 0 := hω
  have h3 := pow_lt_one₀ hs.1 hs.2 hne
  linarith

/-- For a variable with mean `1` and variance `2 c`, `1 / (1 - f(s)) = 1 / (1 - s) + D(s)` on
`[0, 1)`, where `D` is continuous on `[0, 1]` and `D(1) = c`. If `c = 0`, then `D = 0`. -/
theorem exists_one_div_one_sub_pgf {Y : Ω → ℕ} (hY : Measurable Y) (hμ : ∫ ω, (Y ω : ℝ) ∂P = 1)
    (hL2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 P) {c : ℝ} (hc : Var[fun ω ↦ (Y ω : ℝ); P] = 2 * c) :
    ∃ D : ℝ → ℝ, ContinuousOn D (Set.Icc 0 1) ∧ D 1 = c ∧ (c = 0 → ∀ s ∈ Set.Icc (0 : ℝ) 1, D s = 0) ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, 1 / (1 - pgf Y P s) = 1 / (1 - s) + D s := by
  obtain ⟨R, hRc, hR1, hRb, hR⟩ := exists_pgf_eq_add_sq_mul hY hμ hL2 hc
  have hne : ¬ ∀ᵐ ω ∂P, Y ω = 0 := fun h ↦ by
    rw [integral_congr_ae (g := fun _ ↦ 0) (h.mono fun ω hω ↦ by simp [hω])] at hμ
    simp at hμ
  have hpos (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - (1 - s) * R s := by
    rcases hs.2.eq_or_lt with rfl | h1
    · simp
    · have h2 := pgf_lt_one_of_not_ae_eq_zero hY hne ⟨hs.1, h1⟩
      rw [hR s hs] at h2
      have h3 : 0 < (1 - s) * (1 - (1 - s) * R s) := by nlinarith
      exact pos_of_mul_pos_right h3 (sub_pos.2 h1).le
  refine ⟨fun s ↦ R s / (1 - (1 - s) * R s), ?_, by simp [hR1], fun h0 s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact hRc.div (continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).mul hRc))
      fun s hs ↦ (hpos s hs).ne'
  · have h1 : R s = 0 := le_antisymm (h0 ▸ (hRb s hs).2) (hRb s hs).1
    simp [h1]
  · have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have h1 := (hpos s hsI).ne'
    have h2 : 1 - s ≠ 0 := (sub_pos.2 hs.2).ne'
    have h3 : 1 - pgf Y P s = (1 - s) * (1 - (1 - s) * R s) := by rw [hR s hsI]; ring
    rw [h3]
    field_simp
    ring

end OneVariable

/-! ### Laplace transforms on the half-line and the exponential law -/

section Laplace

/-- Continuity theorem for the Laplace transforms of laws on `[0, ∞)`, from [kallenberg2021],
Theorem 6.3 (ii). -/
theorem tendsto_of_tendsto_integral_exp_neg {μ : ℕ → ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure ℝ}
    (hμ : ∀ n, ∀ᵐ x ∂(μ n : Measure ℝ), 0 ≤ x) (hρ : ∀ᵐ x ∂(ρ : Measure ℝ), 0 ≤ x)
    (h : ∀ u : ℝ, 0 ≤ u → Tendsto (fun n ↦ ∫ x, Real.exp (-(u * x)) ∂(μ n : Measure ℝ)) atTop
      (𝓝 (∫ x, Real.exp (-(u * x)) ∂(ρ : Measure ℝ)))) : Tendsto μ atTop (𝓝 ρ) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 fun _ ↦ x
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hφ : Continuous φ := by fun_prop
  have hψ : Continuous ψ := by fun_prop
  have hsupp (θ : ProbabilityMeasure ℝ) (hθ : ∀ᵐ x ∂(θ : Measure ℝ), 0 ≤ x) :
      ∀ᵐ x ∂((θ.map φ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) : Measure (EuclideanSpace ℝ (Fin 1))),
        x ∈ nonnegOrthant 1 := by
    rw [ProbabilityMeasure.toMeasure_map]
    refine (ae_map_iff hφ.aemeasurable Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant.measurableSet).2 ?_
    exact hθ.mono fun x hx _ ↦ hx
  have hlap (θ : ProbabilityMeasure ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
      laplaceTransform ((θ.map φ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))) u = ∫ x, Real.exp (-(u 0 * x)) ∂(θ : Measure ℝ) := by
    rw [laplaceTransform, ProbabilityMeasure.toMeasure_map, integral_map hφ.aemeasurable (by fun_prop)]
    simp [φ, PiLp.inner_apply, mul_comm]
  have hback (θ : ProbabilityMeasure ℝ) : (θ.map φ).map ψ = θ := by
    apply Subtype.ext
    change ((θ : Measure ℝ).map φ).map ψ = (θ : Measure ℝ)
    rw [Measure.map_map hψ.measurable hφ.measurable]
    exact Measure.map_id
  have h1 := (Kallenberg.weak_convergence_iff_laplace (fun n ↦ (μ n).map φ) (ρ.map φ) (fun n ↦ hsupp _ (hμ n))
    (hsupp _ hρ)).2 fun u hu ↦ by
      simp only [hlap]
      exact h (u 0) (hu 0)
  have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h1 hψ
  simpa only [hback] using h2

private theorem measurable_exponentialPDF (l : ℝ) : Measurable (exponentialPDF l) :=
  (measurable_exponentialPDFReal l).ennreal_ofReal

/-- The Laplace transform of the exponential law of rate `l` on `[0, ∞)`. -/
theorem integral_exp_neg_expMeasure {l u : ℝ} (hl : 0 < l) (hu : 0 ≤ u) :
    ∫ x, Real.exp (-(u * x)) ∂(expMeasure l) = l / (l + u) := by
  have hlu : 0 < l + u := by positivity
  have h : ∫⁻ x, ENNReal.ofReal (Real.exp (-(u * x))) ∂(expMeasure l) = ENNReal.ofReal (l / (l + u)) := by
    change ∫⁻ x, _ ∂(volume.withDensity (exponentialPDF l)) = _
    have h1 (x : ℝ) : (exponentialPDF l * fun x ↦ ENNReal.ofReal (Real.exp (-(u * x)))) x =
        ENNReal.ofReal (l / (l + u)) * exponentialPDF (l + u) x := by
      rw [Pi.mul_apply]
      rcases lt_or_ge x 0 with hx | hx
      · simp [exponentialPDF_of_neg hx]
      · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        have h2 : -((l + u) * x) = -(l * x) + -(u * x) := by ring
        rw [h2, Real.exp_add]
        congr 1
        field_simp
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_exponentialPDF l) (by fun_prop),
      lintegral_congr h1, lintegral_const_mul _ (measurable_exponentialPDF _),
      lintegral_exponentialPDF_eq_one hlu, mul_one]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (Real.exp_pos _).le) (by fun_prop), h,
    ENNReal.toReal_ofReal (by positivity)]

/-- The tails of the exponential law of rate `l`. -/
theorem measureReal_Ioi_expMeasure {l r : ℝ} (hl : 0 < l) (hr : 0 ≤ r) :
    (expMeasure l).real (Set.Ioi r) = Real.exp (-(l * r)) := by
  have := isProbabilityMeasure_expMeasure hl
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, cdf_expMeasure_eq hl]
  simp [hr]

/-- The exponential law is carried by `[0, ∞)`. -/
theorem ae_nonneg_expMeasure (l : ℝ) : ∀ᵐ x ∂(expMeasure l), 0 ≤ x := by
  change ∀ᵐ x ∂(volume.withDensity (exponentialPDF l)), 0 ≤ x
  rw [ae_withDensity_iff (measurable_exponentialPDF l)]
  exact ae_of_all _ fun x hx ↦ not_lt.1 fun h ↦ hx (exponentialPDF_of_neg h)

end Laplace

/-! ### The process -/

section Process

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℕ}
  [IsProbabilityMeasure ν] {X : ℕ → Ω → ℕ} {𝓕 : Filtration ℕ m}

omit [IsProbabilityMeasure ν] in
private theorem pgf_generation_zero (hX : IsBienaymeProcess X ν 𝓕 P) (s : ℝ) : pgf (X 0) P s = s := by
  rw [pgf, integral_congr_ae (g := fun _ ↦ s) (hX.zero_ae.mono fun ω hω ↦ by simp [hω])]
  simp

private theorem pgf_generation_succ (hX : IsBienaymeProcess X ν 𝓕 P) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : pgf (X (n + 1)) P s = pgf (X 1) P (pgf (X n) P s) := by
  rw [add_comm, pgf_add_eq_comp hX 1 n hs]

private theorem pgf_generation_mem (hX : IsBienaymeProcess X ν 𝓕 P) (hν0 : ν {0} ≠ 1) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : pgf (X n) P s ∈ Set.Ico (0 : ℝ) 1 := by
  have hm := measurable_of_isBienaymeProcess hX
  induction n with
  | zero => rwa [pgf_generation_zero hX]
  | succ n ih =>
    refine ⟨pgf_nonneg _ hs.1, ?_⟩
    rw [pgf_generation_succ hX n ⟨hs.1, hs.2.le⟩]
    refine pgf_lt_one_of_not_ae_eq_zero (hm 1) (fun h ↦ hν0 ?_) ih
    rw [← map_one_eq_offspring hX, Measure.map_apply (hm 1) (measurableSet_singleton 0)]
    exact (mem_ae_iff_prob_eq_one (hm 1 (measurableSet_singleton 0))).1 h

omit [IsProbabilityMeasure ν] in
private theorem measureReal_pos_eq (hX : IsBienaymeProcess X ν 𝓕 P) (n : ℕ) :
    P.real {ω | 0 < X n ω} = 1 - pgf (X n) P 0 := by
  have hm := measurable_of_isBienaymeProcess hX
  have h : MeasurableSet {ω | X n ω = 0} := hm n (measurableSet_singleton 0)
  rw [(pgf_eq_tsum (hm n).aemeasurable).2.1, ← probReal_compl_eq_one_sub h]
  congr 1
  ext ω
  simp [Nat.pos_iff_ne_zero]

/-- Check for [kallenberg2021], Theorem 13.18 and Lemma 13.19: if `ν {0} ≠ 1`, then `P(X_n > 0) > 0`
for every `n`, and `E s^{X_n} < 1` for `0 ≤ s < 1`. -/
theorem measure_pos_and_pgf_lt_one (hX : IsBienaymeProcess X ν 𝓕 P) (hν0 : ν {0} ≠ 1) (n : ℕ) :
    0 < P {ω | 0 < X n ω} ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1, pgf (X n) P s < 1 := by
  refine ⟨?_, fun s hs ↦ (pgf_generation_mem hX hν0 n hs).2⟩
  have h := (pgf_generation_mem hX hν0 n ⟨le_rfl, zero_lt_one⟩).2
  rw [← sub_pos, ← measureReal_pos_eq hX] at h
  exact (ENNReal.toReal_pos_iff.1 h).1

omit [IsProbabilityMeasure ν] in
private theorem offspring_zero_ne_one (hX : IsBienaymeProcess X ν 𝓕 P) (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = 1) :
    ν {0} ≠ 1 := by
  have hm := measurable_of_isBienaymeProcess hX
  intro h
  rw [← map_one_eq_offspring hX, Measure.map_apply (hm 1) (measurableSet_singleton 0)] at h
  have h1 : ∀ᵐ ω ∂P, X 1 ω = 0 := (mem_ae_iff_prob_eq_one (hm 1 (measurableSet_singleton 0))).2 h
  rw [integral_congr_ae (g := fun _ ↦ 0) (h1.mono fun ω hω ↦ by simp [hω])] at hμ
  simp at hμ

/-- In the critical case with positive variance, `P(X_n = 0) → 1`. -/
private theorem tendsto_pgf_generation_zero (hX : IsBienaymeProcess X ν 𝓕 P) (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = 1)
    (hσ : Var[fun ω ↦ (X 1 ω : ℝ); P] ≠ 0) : Tendsto (fun n ↦ pgf (X n) P 0) atTop (𝓝 1) := by
  have hm := measurable_of_isBienaymeProcess hX
  have hν1 : ν {1} ≠ 1 := by
    intro h
    rw [← map_one_eq_offspring hX, Measure.map_apply (hm 1) (measurableSet_singleton 1)] at h
    have h1 : ∀ᵐ ω ∂P, X 1 ω = 1 := (mem_ae_iff_prob_eq_one (hm 1 (measurableSet_singleton 1))).2 h
    refine hσ ?_
    have h2 : (fun ω ↦ (X 1 ω : ℝ)) =ᵐ[P] fun _ ↦ 1 := h1.mono fun ω hω ↦ by simp [hω]
    rw [variance_congr h2, variance_eq_integral (by fun_prop)]
    simp
  have hmean : ∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P ≤ 1 := by
    rw [(memLp_two_natCast_iff (hm 1)).2.1, ENNReal.toReal_eq_one_iff] at hμ
    exact hμ.le
  have h1 := (ae_tendsto_zero_iff hX hν1).2 hmean
  have h2 := tendsto_measureReal_generation_eq_zero hX
  have h3 : P.real {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} = 1 := by
    rw [measureReal_def, (mem_ae_iff_prob_eq_one (measurableSet_extinction hX)).1 h1, ENNReal.toReal_one]
  rw [h3] at h2
  exact h2.congr fun n ↦ (pgf_eq_tsum (hm n).aemeasurable).2.1.symm

/-- [kallenberg2021], Lemma 13.19: for a critical Bienaymé process with finite variance `σ² = 2c`,
let `f_n(s) = E s^{X_n}`. Then `n⁻¹ (1 / (1 - f_n(s)) - 1 / (1 - s)) → c`, uniformly in
`s ∈ [0, 1)`. -/
theorem tendstoUniformlyOn_pgf (hX : IsBienaymeProcess X ν 𝓕 P) (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = 1)
    (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) {c : ℝ} (hc : Var[fun ω ↦ (X 1 ω : ℝ); P] = 2 * c) :
    TendstoUniformlyOn (fun (n : ℕ) (s : ℝ) ↦ (1 / (n : ℝ)) * (1 / (1 - pgf (X n) P s) - 1 / (1 - s)))
      (fun _ ↦ c) atTop (Set.Ico 0 1) := by
  have hm := measurable_of_isBienaymeProcess hX
  have hν0 := offspring_zero_ne_one hX hμ
  obtain ⟨D, hDc, hD1, hD0, hD⟩ := exists_one_div_one_sub_pgf (hm 1) hμ hL2 hc
  have hmem (n : ℕ) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) := pgf_generation_mem hX hν0 n hs
  have hsum (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
      1 / (1 - pgf (X n) P s) - 1 / (1 - s) = ∑ k ∈ Finset.range n, D (pgf (X k) P s) := by
    induction n with
    | zero => simp [pgf_generation_zero hX]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, pgf_generation_succ hX n ⟨hs.1, hs.2.le⟩, hD _ (hmem n hs)]
      ring
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hDc.sub (continuousOn_const (c := c)))
  -- the summands converge to `c` uniformly in `s`
  have hunif (ε : ℝ) (hε : 0 < ε) :
      ∃ K : ℕ, ∀ k ≥ K, ∀ s ∈ Set.Ico (0 : ℝ) 1, |D (pgf (X k) P s) - c| ≤ ε := by
    by_cases hc0 : c = 0
    · refine ⟨0, fun k _ s hs ↦ ?_⟩
      rw [hD0 hc0 _ ⟨(hmem k hs).1, (hmem k hs).2.le⟩, hc0]
      simpa using hε.le
    · have h1 := Metric.continuousWithinAt_iff.1 (hDc 1 ⟨zero_le_one, le_rfl⟩) ε hε
      obtain ⟨η, hη, h1⟩ := h1
      have h2 := tendsto_pgf_generation_zero hX hμ (by rw [hc]; simpa using hc0)
      obtain ⟨K, hK⟩ := eventually_atTop.1 (h2.eventually (lt_mem_nhds (sub_lt_self 1 hη)))
      refine ⟨K, fun k hk s hs ↦ ?_⟩
      have h3 : pgf (X k) P 0 ≤ pgf (X k) P s := pgf_le_pgf (hm k) le_rfl hs.1 hs.2.le
      have h4 := hK k hk
      have h5 := hmem k hs
      have h6 := h1 (x := pgf (X k) P s) ⟨h5.1, h5.2.le⟩ (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [h5.2])
      rw [Real.dist_eq, hD1] at h6
      exact h6.le
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := hunif (ε / 2) (half_pos hε)
  -- a sequence, constant from `K` on, which dominates the summands
  let b : ℕ → ℝ := fun k ↦ if k < K then M else ε / 2
  have hb : Tendsto b atTop (𝓝 (ε / 2)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop K).mono fun k hk ↦ by simp [b, not_lt.2 hk])
  filter_upwards [hb.cesaro.eventually (gt_mem_nhds (half_lt_self hε)), eventually_gt_atTop 0] with n hn hn0 s hs
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hle (k : ℕ) : |D (pgf (X k) P s) - c| ≤ b k := by
    by_cases hk : k < K
    · simp only [b, hk, ite_true]
      exact hM _ ⟨(hmem k hs).1, (hmem k hs).2.le⟩
    · simp only [b, hk, ite_false]
      exact hK k (not_lt.1 hk) s hs
  have h1 : (1 / (n : ℝ)) * (1 / (1 - pgf (X n) P s) - 1 / (1 - s)) - c =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (D (pgf (X k) P s) - c) := by
    rw [hsum s hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [dist_comm, Real.dist_eq, h1, abs_mul, abs_of_pos (inv_pos.2 hn0')]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hn0').le) hn
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hle k)

/-- [kallenberg2021], Theorem 13.18 (i) (Kolmogorov): for a critical Bienaymé process with variance
`σ² ∈ (0, ∞)`, `n P(X_n > 0) → 2 / σ²`. -/
theorem tendsto_mul_measureReal_pos (hX : IsBienaymeProcess X ν 𝓕 P) (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = 1)
    (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) (hσ : 0 < Var[fun ω ↦ (X 1 ω : ℝ); P]) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | 0 < X n ω}) atTop
      (𝓝 (2 / Var[fun ω ↦ (X 1 ω : ℝ); P])) := by
  have h1 := (tendstoUniformlyOn_pgf hX hμ hL2
    (c := Var[fun ω ↦ (X 1 ω : ℝ); P] / 2) (by ring)).tendsto_at (x := 0) ⟨le_rfl, zero_lt_one⟩
  have h2 := (h1.add tendsto_one_div_atTop_nhds_zero_nat).inv₀ (by simpa using hσ.ne')
  rw [add_zero, inv_div] at h2
  refine h2.congr fun n ↦ ?_
  rw [measureReal_pos_eq hX, sub_zero, div_one, mul_sub, mul_one, sub_add_cancel, one_div_mul_one_div, one_div,
    inv_inv]

omit [IsProbabilityMeasure ν] in
/-- The generating function of `X_n` under the conditional law, given `X_n > 0`. -/
private theorem integral_pow_cond (hX : IsBienaymeProcess X ν 𝓕 P) (n : ℕ) (hA : 0 < P.real {ω | 0 < X n ω}) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, s ^ X n ω ∂(ProbabilityTheory.cond P {ω | 0 < X n ω}) =
      1 - (1 - pgf (X n) P s) / P.real {ω | 0 < X n ω} := by
  have hm := measurable_of_isBienaymeProcess hX
  have hAm : MeasurableSet {ω | 0 < X n ω} := hm n (measurableSet_Ioi (a := 0))
  have h1 : ∫ ω in {ω | 0 < X n ω}ᶜ, s ^ X n ω ∂P = 1 - P.real {ω | 0 < X n ω} := by
    have h0 : Set.EqOn (fun ω ↦ s ^ X n ω) (fun _ ↦ (1 : ℝ)) {ω | 0 < X n ω}ᶜ := fun ω hω ↦ by
      have h : X n ω = 0 := Nat.eq_zero_of_not_pos hω
      simp [h]
    rw [setIntegral_congr_fun hAm.compl h0, setIntegral_const, smul_eq_mul, mul_one, probReal_compl_eq_one_sub hAm]
  have h2 := integral_add_compl hAm (integrable_pow_natCast (P := P) (hm n) hs)
  rw [h1] at h2
  change _ = pgf (X n) P s at h2
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul, ← h2]
  field_simp
  ring

/-- The Laplace transforms of `X_n / n` under the conditional laws given `X_n > 0` converge. -/
private theorem tendsto_laplace_cond (hX : IsBienaymeProcess X ν 𝓕 P) (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = 1)
    (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) (hσ : 0 < Var[fun ω ↦ (X 1 ω : ℝ); P]) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-(u * ((X n ω : ℝ) / n))) ∂(ProbabilityTheory.cond P {ω | 0 < X n ω})) atTop
      (𝓝 (2 / Var[fun ω ↦ (X 1 ω : ℝ); P] / (2 / Var[fun ω ↦ (X 1 ω : ℝ); P] + u))) := by
  have hν0 := offspring_zero_ne_one hX hμ
  have hA (n : ℕ) : 0 < P.real {ω | 0 < X n ω} :=
    ENNReal.toReal_pos (measure_pos_and_pgf_lt_one hX hν0 n).1.ne' (measure_ne_top _ _)
  have hI := tendsto_mul_measureReal_pos hX hμ hL2 hσ
  have hU := tendstoUniformlyOn_pgf hX hμ hL2 (c := Var[fun ω ↦ (X 1 ω : ℝ); P] / 2) (by ring)
  generalize Var[fun ω ↦ (X 1 ω : ℝ); P] = V at hσ hI hU ⊢
  rcases hu.eq_or_lt with rfl | hu
  · have h1 (n : ℕ) : IsProbabilityMeasure (ProbabilityTheory.cond P {ω | 0 < X n ω}) :=
      cond_isProbabilityMeasure (measure_pos_and_pgf_lt_one hX hν0 n).1.ne'
    have h2 : 2 / V / (2 / V + 0) = 1 := by
      rw [add_zero, div_self (by positivity)]
    rw [h2]
    simp
  have hs (n : ℕ) (hn : 0 < n) : Real.exp (-(u / n)) ∈ Set.Ico (0 : ℝ) 1 := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))⟩
  have h1 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (1 / (1 - pgf (X n) P (Real.exp (-(u / n)))) -
      1 / (1 - Real.exp (-(u / n))))) atTop (𝓝 (V / 2)) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU ε hε, eventually_gt_atTop 0] with n hn hn0
    rw [dist_comm]
    exact hn _ (hs n hn0)
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - Real.exp (-(u / n)))) atTop (𝓝 u) := by
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(u * x))) u 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul u).neg.exp).const_sub 1
      simpa using h
    have h := hd.tendsto_slope_zero_right.comp
      (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h.congr fun n ↦ ?_
    simp [div_eq_mul_inv]
  have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - pgf (X n) P (Real.exp (-(u / n))))) atTop
      (𝓝 (V / 2 + u⁻¹)⁻¹) := by
    have h (a b d : ℝ) : ((1 / a) * (1 / b - 1 / d) + (a * d)⁻¹)⁻¹ = a * b := by
      rw [mul_inv, one_div, one_div, one_div, mul_sub, sub_add_cancel, ← mul_inv, inv_inv]
    exact ((h1.add (h2.inv₀ hu.ne')).inv₀ (by positivity)).congr fun n ↦ h _ _ _
  have h4 := (h3.div hI (by positivity)).const_sub 1
  have h5 : 1 - (V / 2 + u⁻¹)⁻¹ / (2 / V) = 2 / V / (2 / V + u) := by
    field_simp
    ring
  rw [h5] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h6 (ω : Ω) : Real.exp (-(u * ((X n ω : ℝ) / n))) = Real.exp (-(u / n)) ^ X n ω := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [h6]
  rw [integral_pow_cond hX n (hA n) ⟨(hs n hn).1, (hs n hn).2.le⟩]
  simp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ hn']

/-- [kallenberg2021], Theorem 13.18 (ii) (Yaglom): for a critical Bienaymé process with variance
`σ² ∈ (0, ∞)`, `P(n⁻¹ X_n > r | X_n > 0) → exp (-2 r / σ²)` for every `r ≥ 0`. -/
theorem tendsto_cond_measureReal_lt (hX : IsBienaymeProcess X ν 𝓕 P) (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = 1)
    (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) (hσ : 0 < Var[fun ω ↦ (X 1 ω : ℝ); P]) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ ↦ (ProbabilityTheory.cond P {ω | 0 < X n ω}).real {ω | r < (X n ω : ℝ) / n}) atTop
      (𝓝 (Real.exp (-2 * r / Var[fun ω ↦ (X 1 ω : ℝ); P]))) := by
  have hm := measurable_of_isBienaymeProcess hX
  have hν0 := offspring_zero_ne_one hX hμ
  have hL (u : ℝ) (hu : 0 ≤ u) := tendsto_laplace_cond hX hμ hL2 hσ hu
  generalize Var[fun ω ↦ (X 1 ω : ℝ); P] = V at hσ hL ⊢
  have hl : 0 < 2 / V := by positivity
  have hQ (n : ℕ) : IsProbabilityMeasure (ProbabilityTheory.cond P {ω | 0 < X n ω}) :=
    cond_isProbabilityMeasure (measure_pos_and_pgf_lt_one hX hν0 n).1.ne'
  have hZ (n : ℕ) : Measurable fun ω ↦ (X n ω : ℝ) / n := by fun_prop
  let μ : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨(ProbabilityTheory.cond P {ω | 0 < X n ω}).map fun ω ↦ (X n ω : ℝ) / n,
      (Measure.isProbabilityMeasure_map_iff (hZ n).aemeasurable).2 (hQ n)⟩
  let ρ : ProbabilityMeasure ℝ := ⟨expMeasure (2 / V), isProbabilityMeasure_expMeasure hl⟩
  have hlim : Tendsto μ atTop (𝓝 ρ) := by
    refine tendsto_of_tendsto_integral_exp_neg (fun n ↦ ?_) (ae_nonneg_expMeasure _) fun u hu ↦ ?_
    · refine (ae_map_iff (hZ n).aemeasurable (measurableSet_Ici (a := (0 : ℝ)))).2 ?_
      exact ae_of_all _ fun ω ↦ by positivity
    · change Tendsto _ _ (𝓝 (∫ x, Real.exp (-(u * x)) ∂(expMeasure (2 / V))))
      rw [integral_exp_neg_expMeasure hl hu]
      refine (hL u hu).congr fun n ↦ ?_
      exact (integral_map (f := fun x : ℝ ↦ Real.exp (-(u * x))) (hZ n).aemeasurable (by fun_prop)).symm
  have hfr : (ρ : Measure ℝ) (frontier (Set.Ioi r)) = 0 := by
    rw [frontier_Ioi]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton r)
  have h1 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hfr)
  have h2 : ((ρ : Measure ℝ) (Set.Ioi r)).toReal = Real.exp (-2 * r / V) := by
    refine (measureReal_Ioi_expMeasure hl hr).trans ?_
    congr 1
    ring
  rw [h2] at h1
  refine h1.congr fun n ↦ ?_
  change (((ProbabilityTheory.cond P {ω | 0 < X n ω}).map fun ω ↦ (X n ω : ℝ) / n) (Set.Ioi r)).toReal = _
  rw [Measure.map_apply (hZ n) measurableSet_Ioi]
  rfl

end Process

end Kallenberg.Internal.JumpProcess
