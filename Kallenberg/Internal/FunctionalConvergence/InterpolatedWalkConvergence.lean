/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.ContinuousProcessDistribution
public import Kallenberg.Internal.FunctionalConvergence.ModulusContinuityChecks
public import Kallenberg.Internal.Markov.MaximalInequality
public import Kallenberg.Internal.Brownian.BrownianMotion
public import Kallenberg.Internal.Brownian.FutureIncrements
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Kallenberg.Internal.FunctionalConvergence.PathMeasurability

/-! # Auxiliary results: interpolated random walks converge to a Brownian motion in C(ℝ≥0, ℝ^d)

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.ContinuousLimitTheorems`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### The interpolated path -/

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear interpolation of the partial sums is a finite sum of continuous functions, on every
bounded interval. -/
private lemma interpolation_eq_sum (x : ℕ → E) {r : ℝ≥0} {M : ℕ} (hr : r < M) :
    ∑ k ∈ Finset.range ⌊r⌋₊, x k + ((r : ℝ) - ⌊r⌋₊) • x ⌊r⌋₊ =
      ∑ k ∈ Finset.range M, max 0 (min 1 ((r : ℝ) - k)) • x k := by
  have h1 : ((⌊r⌋₊ : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.floor_le (zero_le (a := r))
  have h2 : (r : ℝ) < (⌊r⌋₊ : ℕ) + 1 := by exact_mod_cast Nat.lt_floor_add_one r
  have h3 : ⌊r⌋₊ < M := (Nat.floor_lt zero_le).2 hr
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_of_lt h3)), Finset.sum_range_succ]
  · congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have h4 : (k : ℝ) + 1 ≤ (⌊r⌋₊ : ℕ) := by exact_mod_cast Finset.mem_range.1 hk
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · intro k _ hk
    have h4 : ((⌊r⌋₊ : ℕ) : ℝ) + 1 ≤ k := by
      have := not_lt.1 fun h ↦ hk (Finset.mem_range.2 h)
      exact_mod_cast this
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_smul]

/-- The linear interpolation of the partial sums is continuous. -/
private lemma continuous_interpolation (x : ℕ → E) :
    Continuous fun r : ℝ≥0 ↦ ∑ k ∈ Finset.range ⌊r⌋₊, x k + ((r : ℝ) - ⌊r⌋₊) • x ⌊r⌋₊ := by
  refine continuous_iff_continuousAt.2 fun r ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_gt r
  have h : Continuous fun r : ℝ≥0 ↦ ∑ k ∈ Finset.range M, max 0 (min 1 ((r : ℝ) - k)) • x k := by fun_prop
  refine h.continuousAt.congr ?_
  filter_upwards [gt_mem_nhds hM] with s hs
  exact (interpolation_eq_sum x hs).symm

/-- The linear interpolation of the partial sums, with steps of length `1 / n`, is continuous. -/
theorem continuous_interpolation_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℕ → E) (n : ℕ) :
    Continuous fun t : ℝ≥0 ↦ ∑ k ∈ Finset.range ⌊n * t⌋₊, x k + ((n * t : ℝ) - ⌊n * t⌋₊) • x ⌊n * t⌋₊ := by
  have h := (continuous_interpolation x).comp (continuous_const_mul (n : ℝ≥0))
  refine h.congr fun t ↦ ?_
  simp

/-- Check of the hypothesis on the paths in [kallenberg2021], Theorem 23.6: the linear interpolation
of the rescaled partial sums is continuous. -/
theorem continuous_interpolated_sum_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℕ → E) (n : ℕ) :
    Continuous fun t : ℝ≥0 ↦ (√(n : ℝ))⁻¹ •
      (∑ k ∈ Finset.range ⌊n * t⌋₊, x k + ((n * t : ℝ) - ⌊n * t⌋₊) • x ⌊n * t⌋₊) :=
  (continuous_interpolation_mul x n).const_smul _

/-- If the sums over the first `M + 2` blocks of length `L` stay in the ball of radius `2 ε`, then
the interpolated path oscillates by at most `8 ε` on time intervals of length `h`. -/
private lemma modulus_interpolation_le (x : ℕ → E) {N L M : ℕ} {T : ℝ≥0} {h ε : ℝ} (hL : N * h + 2 ≤ L)
    (hh : 0 ≤ h) (hM : (N * T : ℝ) < (M + 1) * L)
    (hx : ∀ i < M + 2, ∀ k ≤ L, ‖∑ j ∈ Finset.range k, x (i * L + j)‖ ≤ 2 * ε) {K : Set ℝ≥0} (hK : ∀ t ∈ K, t ≤ T) :
    modulusOfContinuityOn K
      (fun t : ℝ≥0 ↦ ∑ k ∈ Finset.range ⌊N * t⌋₊, x k + ((N * t : ℝ) - ⌊N * t⌋₊) • x ⌊N * t⌋₊) h ≤
      ENNReal.ofReal (8 * ε) := by
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have hL0 : 0 < L := by
    have : (0 : ℝ) < L := by nlinarith [mul_nonneg hN hh]
    exact_mod_cast this
  have hε : 0 ≤ 2 * ε := (norm_nonneg _).trans (hx 0 (by omega) 0 (by omega))
  -- the partial sums in two consecutive blocks
  have hS (i : ℕ) (hi : i ≤ M) (c : ℕ) (hc : i * L ≤ c) (hc' : c ≤ (i + 1) * L + L) :
      ∑ j ∈ Finset.range c, x j ∈ Metric.closedBall (∑ j ∈ Finset.range (i * L), x j) (4 * ε) := by
    rw [mem_closedBall_iff_norm]
    rcases le_total c ((i + 1) * L) with h1 | h1
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hc
      rw [Finset.sum_range_add, add_sub_cancel_left]
      have h2 : r ≤ L := by
        have : (i + 1) * L = i * L + L := by ring
        omega
      linarith [hx i (by omega) r h2]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [Finset.sum_range_add, show (i + 1) * L = i * L + L by ring, Finset.sum_range_add,
        show ∑ j ∈ Finset.range (i * L), x j + ∑ j ∈ Finset.range L, x (i * L + j) +
          ∑ j ∈ Finset.range r, x (i * L + L + j) - ∑ j ∈ Finset.range (i * L), x j =
          ∑ j ∈ Finset.range L, x (i * L + j) + ∑ j ∈ Finset.range r, x (i * L + L + j) by abel]
      have h2 := hx i (by omega) L le_rfl
      have h3 := hx (i + 1) (by omega) r (by omega)
      rw [show (i + 1) * L = i * L + L by ring] at h3
      linarith [norm_add_le (∑ j ∈ Finset.range L, x (i * L + j)) (∑ j ∈ Finset.range r, x (i * L + L + j))]
  -- one interpolated value
  have hY (i : ℕ) (hi : i ≤ M) (t : ℝ≥0) (h1 : i * L ≤ ⌊N * t⌋₊) (h2 : ⌊N * t⌋₊ + 1 ≤ (i + 1) * L + L) :
      ∑ k ∈ Finset.range ⌊N * t⌋₊, x k + ((N * t : ℝ) - ⌊N * t⌋₊) • x ⌊N * t⌋₊ ∈
        Metric.closedBall (∑ j ∈ Finset.range (i * L), x j) (4 * ε) := by
    have h3 : ((⌊N * t⌋₊ : ℕ) : ℝ) ≤ N * t := by exact_mod_cast Nat.floor_le (zero_le (a := N * t))
    have h4 : (N * t : ℝ) < (⌊N * t⌋₊ : ℕ) + 1 := by exact_mod_cast Nat.lt_floor_add_one (N * t)
    refine (convex_closedBall _ _).add_smul_mem (hS i hi _ h1 (by omega)) ?_ ⟨by linarith, by linarith⟩
    rw [← Finset.sum_range_succ]
    exact hS i hi _ (by omega) h2
  have key (s t : ℝ≥0) (hs : s ∈ K) (hst : s ≤ t) (hd : dist s t ≤ h) :
      edist (∑ k ∈ Finset.range ⌊N * s⌋₊, x k + ((N * s : ℝ) - ⌊N * s⌋₊) • x ⌊N * s⌋₊)
        (∑ k ∈ Finset.range ⌊N * t⌋₊, x k + ((N * t : ℝ) - ⌊N * t⌋₊) • x ⌊N * t⌋₊) ≤ ENNReal.ofReal (8 * ε) := by
    have h3 : ((⌊N * s⌋₊ : ℕ) : ℝ) ≤ N * s := by exact_mod_cast Nat.floor_le (zero_le (a := N * s))
    have h4 : (N * s : ℝ) < (⌊N * s⌋₊ : ℕ) + 1 := by exact_mod_cast Nat.lt_floor_add_one (N * s)
    have h5 : ((⌊N * t⌋₊ : ℕ) : ℝ) ≤ N * t := by exact_mod_cast Nat.floor_le (zero_le (a := N * t))
    have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
    have hd' : (t : ℝ) - s ≤ h := by
      rw [dist_comm, NNReal.dist_eq, abs_of_nonneg (by linarith)] at hd
      exact hd
    have hsT : (s : ℝ) ≤ T := by exact_mod_cast hK s hs
    have h6 : ⌊N * s⌋₊ ≤ ⌊N * t⌋₊ := Nat.floor_mono (by gcongr)
    have h7 : ⌊N * t⌋₊ + 1 < ⌊N * s⌋₊ + L := by
      have : ((⌊N * t⌋₊ : ℕ) : ℝ) + 1 < (⌊N * s⌋₊ : ℕ) + L := by nlinarith
      exact_mod_cast this
    have h8 : ⌊N * s⌋₊ < (M + 1) * L := by
      have : ((⌊N * s⌋₊ : ℕ) : ℝ) < (M + 1) * L := by nlinarith
      exact_mod_cast this
    have h9 := Nat.div_add_mod ⌊N * s⌋₊ L
    have h10 := Nat.mod_lt ⌊N * s⌋₊ hL0
    have h11 : ⌊N * s⌋₊ / L ≤ M := Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hL0).2 h8)
    generalize ⌊N * s⌋₊ / L = i at *
    have h12 : (i + 1) * L = i * L + L := by ring
    rw [mul_comm] at h9
    have hs1 := hY i h11 s (by omega) (by omega)
    have ht1 := hY i h11 t (by omega) (by omega)
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Metric.mem_closedBall] at hs1 ht1
    refine (dist_triangle_right _ _ _).trans ((add_le_add hs1 ht1).trans_eq (by ring))
  refine iSup₂_le fun s hs ↦ iSup₂_le fun t ht ↦ iSup_le fun hd ↦ ?_
  rcases le_total s t with hst | hst
  · exact key s t hs hst hd
  · rw [edist_comm]
    exact key t s ht hst (by rwa [dist_comm])

end Path

/-! ### Sequences of indices -/

section Indices

variable {m : ℕ → ℕ}

private lemma tendsto_floor_mul_div (hm : Tendsto m atTop atTop) (t : ℝ≥0) :
    Tendsto (fun n ↦ (⌊m n * t⌋₊ : ℝ) / m n) atTop (𝓝 (t : ℝ)) := by
  have h := (tendsto_nat_floor_mul_div_atTop t.2).comp (tendsto_natCast_atTop_atTop.comp hm)
  refine h.congr fun n ↦ ?_
  have : ⌊(m n : ℝ≥0) * t⌋₊ = ⌊(t : ℝ) * m n⌋₊ := by
    rw [mul_comm]
    exact (Nonneg.nat_floor_coe (t * (m n : ℝ≥0))).symm
  simp [this]

private lemma tendsto_ceil_mul_add_two_div (hm : Tendsto m atTop atTop) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun n ↦ ((⌈h * m n⌉₊ + 2 : ℕ) : ℝ) / m n) atTop (𝓝 h) := by
  have hm' : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have h1 := (tendsto_nat_ceil_mul_div_atTop hh).comp hm'
  have h2 := h1.add (hm'.const_div_atTop 2)
  rw [add_zero] at h2
  refine h2.congr fun n ↦ ?_
  simp [add_div]

/-- A bound on the upper limits along all sequences `k n` with `k n / m n → t` gives a bound that is
uniform in `k ≤ L n`. -/
private lemma eventually_forall_le_of_limsup_le (hm : Tendsto m atTop atTop) {F : ℕ → ℕ → ℝ≥0∞} {b : ℝ≥0 → ℝ≥0∞} (hb : Monotone b)
    (hF : ∀ (k : ℕ → ℕ) (t : ℝ≥0), Tendsto (fun n ↦ (k n : ℝ) / m n) atTop (𝓝 (t : ℝ)) →
      limsup (fun n ↦ F n (k n)) atTop ≤ b t)
    {L : ℕ → ℕ} {h : ℝ≥0} (hL : Tendsto (fun n ↦ (L n : ℝ) / m n) atTop (𝓝 (h : ℝ))) {δ : ℝ≥0∞} (hδ : b h < δ) :
    ∀ᶠ n in atTop, ∀ k ≤ L n, F n k ≤ δ := by
  by_contra hcon
  have h1 : ∀ᶠ n in atTop, (L n : ℝ) / m n ≤ h + 1 := (hL.eventually_lt_const (lt_add_one _)).mono fun _ ↦ le_of_lt
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually h1)
  have h2 (j : ℕ) : ∃ k ≤ L (φ j), δ < F (φ j) k := by
    have := (hφ' j).1
    push Not at this
    exact this
  choose k hk hkF using h2
  have hle (j : ℕ) : (k j : ℝ) / m (φ j) ≤ (L (φ j) : ℝ) / m (φ j) := by
    have : (k j : ℝ) ≤ L (φ j) := by exact_mod_cast hk j
    gcongr
  obtain ⟨t, ht, ψ, hψ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := h + 1)).tendsto_subseq
    (x := fun j ↦ (k j : ℝ) / m (φ j)) fun j ↦ ⟨by positivity, (hle j).trans (hφ' j).2⟩
  have hθ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hth : t ≤ h := le_of_tendsto_of_tendsto' hlim (hL.comp hθ.tendsto_atTop) fun j ↦ hle _
  lift t to ℝ≥0 using ht.1
  let k' : ℕ → ℕ := Function.extend (φ ∘ ψ) (k ∘ ψ) fun n ↦ ⌊m n * t⌋₊
  have hk' (j : ℕ) : k' ((φ ∘ ψ) j) = k (ψ j) := hθ.injective.extend_apply _ _ _
  have h3 : Tendsto (fun n ↦ (k' n : ℝ) / m n) atTop (𝓝 (t : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hlim ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_floor_mul_div hm t) ε hε
    refine ⟨max N ((φ ∘ ψ) J), fun n hn ↦ ?_⟩
    by_cases hex : ∃ j, (φ ∘ ψ) j = n
    · obtain ⟨j, rfl⟩ := hex
      rw [hk']
      exact hJ j (hθ.le_iff_le.1 ((le_max_right _ _).trans hn))
    · have : k' n = ⌊m n * t⌋₊ := Function.extend_apply' _ _ _ hex
      rw [this]
      exact hN n ((le_max_left _ _).trans hn)
  have h4 : ∀ᶠ n in atTop, F n (k' n) < δ :=
    eventually_lt_of_limsup_lt (((hF k' t h3).trans (hb (by exact_mod_cast hth))).trans_lt hδ)
  obtain ⟨j, hj⟩ := (hθ.tendsto_atTop.eventually h4).exists
  rw [hk'] at hj
  exact lt_asymm hj (hkF _)

end Indices

/-! ### Gaussian tails -/

/-- The law `N(0, t S)` has tails of order `t ^ 2`. -/
private lemma exists_measure_multivariateGaussian_smul_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
      multivariateGaussian 0 ((t : ℝ) • S) {x | ε ≤ ‖x‖} ≤ ENNReal.ofReal (C * t ^ 2 / ε ^ 4) := by
  set μ := multivariateGaussian 0 S with hμ
  have hint : Integrable (fun x ↦ ‖x‖ ^ 4) μ :=
    (IsGaussian.memLp_id μ 4 (by simp)).integrable_norm_pow (by simp)
  refine ⟨∫ x, ‖x‖ ^ 4 ∂μ, integral_nonneg fun x ↦ by positivity, fun t ε hε ↦ ?_⟩
  have ht : 0 ≤ (t : ℝ) := t.2
  have hSt : ((t : ℝ) • S).PosSemidef := hS.smul ht
  have hlaw : multivariateGaussian 0 ((t : ℝ) • S) = μ.map fun x ↦ √(t : ℝ) • x := by
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [charFun_map_smul, charFun_multivariateGaussian hSt, charFun_multivariateGaussian hS]
    congr 1
    have h : √(t : ℝ) * √(t : ℝ) = t := Real.mul_self_sqrt ht
    simp only [inner_zero_right, WithLp.ofLp_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, ← mul_assoc, h]
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ε ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  rw [hlaw, Measure.map_apply (by fun_prop) hmeas]
  have hsub : (fun x : EuclideanSpace ℝ (Fin d) ↦ √(t : ℝ) • x) ⁻¹' {x | ε ≤ ‖x‖} ⊆ {x | ε ^ 4 ≤ (t : ℝ) ^ 2 * ‖x‖ ^ 4} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hx ⊢
    calc ε ^ 4 ≤ (√(t : ℝ) * ‖x‖) ^ 4 := by gcongr
      _ = (√(t : ℝ) ^ 2) ^ 2 * ‖x‖ ^ 4 := by ring
      _ = _ := by rw [Real.sq_sqrt ht]
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (ae_of_all _ fun x ↦ by positivity) (hint.const_mul ((t : ℝ) ^ 2)) (ε ^ 4)
  rw [integral_const_mul] at h
  rw [le_div_iff₀ (by positivity)]
  change μ.real _ * _ ≤ _
  linarith

/-! ### Block maxima of a walk -/

section Walk

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The sum over a block of an i.i.d. sequence has the law of the partial sum of the same length. -/
private lemma identDistrib_sum_shift {E : Type*} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E] {ζ : ℕ → Ω → E}
    (hindep : iIndepFun ζ P) (hident : ∀ k, IdentDistrib (ζ k) (ζ 0) P P) (a k : ℕ) :
    IdentDistrib (fun ω ↦ ∑ j ∈ Finset.range k, ζ (a + j) ω) (fun ω ↦ ∑ j ∈ Finset.range k, ζ j ω) P P := by
  have h := IdentDistrib.pi (fun j ↦ (hident (a + j)).trans (hident j).symm)
    (hindep.precomp (add_right_injective a)) hindep
  exact h.comp (u := fun x : ℕ → E ↦ ∑ j ∈ Finset.range k, x j)
    (Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j)

/-- Ottaviani's inequality for a block of an i.i.d. sequence. -/
private lemma measure_exists_block_le [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ζ : ℕ → Ω → E}
    (hindep : iIndepFun ζ P) (hident : ∀ k, IdentDistrib (ζ k) (ζ 0) P P) {L : ℕ} {ε : ℝ} {δ : ℝ≥0∞} (hδ : δ ≤ 2⁻¹)
    (h : ∀ k ≤ L, P {ω | ε < ‖∑ j ∈ Finset.range k, ζ j ω‖} ≤ δ) (a : ℕ) :
    P {ω | ∃ k ≤ L, 2 * ε < ‖∑ j ∈ Finset.range k, ζ (a + j) ω‖} ≤ 2 * δ := by
  have hA (c : ℝ) : MeasurableSet {x : E | c < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hB : MeasurableSet {x : E | ‖x‖ ≤ ε} := measurableSet_le measurable_norm measurable_const
  have hlaw (a k : ℕ) (hk : k ≤ L) : P {ω | ε < ‖∑ j ∈ Finset.range k, ζ (a + j) ω‖} ≤ δ :=
    ((identDistrib_sum_shift hindep hident a k).measure_mem_eq (hA ε)).trans_le (h k hk)
  have h1 := Kallenberg.Internal.Markov.mul_measure_exists_sum_mem_le (P := P) (ζ := fun j ↦ ζ (a + j))
    (hindep.precomp (add_right_injective a)) (fun j ↦ (hident _).aemeasurable_fst) (hA (2 * ε)) hB (C := {x | ε < ‖x‖})
    (fun x hx y hy ↦ ?_) (q := 2⁻¹) (n := L) fun k hk ↦ ?_
  · have h2 : 2⁻¹ * P {ω | ∃ k ≤ L, 2 * ε < ‖∑ j ∈ Finset.range k, ζ (a + j) ω‖} ≤ δ := h1.trans (hlaw a L le_rfl)
    calc P {ω | ∃ k ≤ L, 2 * ε < ‖∑ j ∈ Finset.range k, ζ (a + j) ω‖}
        = 2 * (2⁻¹ * P {ω | ∃ k ≤ L, 2 * ε < ‖∑ j ∈ Finset.range k, ζ (a + j) ω‖}) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
      _ ≤ 2 * δ := by gcongr
  · have h3 := norm_sub_le (x + y) y
    rw [add_sub_cancel_right] at h3
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    linarith
  · have h4 : {ω | ∑ i ∈ Finset.Ico k L, ζ (a + i) ω ∈ {x : E | ‖x‖ ≤ ε}} =
        {ω | ‖∑ j ∈ Finset.range (L - k), ζ (a + k + j) ω‖ ≤ ε} := by
      ext ω
      simp only [Finset.sum_Ico_eq_sum_range, Set.mem_ofPred_eq, add_assoc]
    rw [h4]
    have h5 : 1 ≤ P {ω | ‖∑ j ∈ Finset.range (L - k), ζ (a + k + j) ω‖ ≤ ε} + 2⁻¹ := by
      calc 1 = P Set.univ := measure_univ.symm
        _ ≤ P ({ω | ‖∑ j ∈ Finset.range (L - k), ζ (a + k + j) ω‖ ≤ ε} ∪
              {ω | ε < ‖∑ j ∈ Finset.range (L - k), ζ (a + k + j) ω‖}) :=
            measure_mono fun ω _ ↦ by
              simp only [Set.mem_union, Set.mem_ofPred_eq]
              exact le_or_gt _ _
        _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl ((hlaw _ _ (Nat.sub_le _ _)).trans hδ))
    have h6 := tsub_le_iff_right.2 h5
    rwa [ENNReal.one_sub_inv_two] at h6

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {ζ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)} {m : ℕ → ℕ}

/-- Uniform tail bounds for the partial sums over at most `L n` steps, where `L n / m n → h`. -/
private lemma exists_eventually_measure_sum_le [IsProbabilityMeasure P] (hS : S.PosSemidef) (hm : Tendsto m atTop atTop)
    (hlim : ∀ (k : ℕ → ℕ) (t : ℝ≥0), Tendsto (fun n ↦ (k n : ℝ) / m n) atTop (𝓝 (t : ℝ)) →
      TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), ζ n j ω) atTop (id : EuclideanSpace ℝ (Fin d) → _)
        (fun _ ↦ P) (multivariateGaussian 0 ((t : ℝ) • S))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (L : ℕ → ℕ) (h : ℝ≥0) (δ : ℝ), 0 < ε → Tendsto (fun n ↦ (L n : ℝ) / m n) atTop (𝓝 (h : ℝ)) →
      C * h ^ 2 / ε ^ 4 < δ → ∀ᶠ n in atTop, ∀ k ≤ L n, P {ω | ε < ‖∑ j ∈ Finset.range k, ζ n j ω‖} ≤ ENNReal.ofReal δ := by
  obtain ⟨C, hC, hCt⟩ := exists_measure_multivariateGaussian_smul_le hS
  refine ⟨C, hC, fun ε L h δ hε hL hδ ↦ ?_⟩
  have h0 : 0 ≤ C * (h : ℝ) ^ 2 / ε ^ 4 := by positivity
  refine eventually_forall_le_of_limsup_le hm (F := fun n k ↦ P {ω | ε < ‖∑ j ∈ Finset.range k, ζ n j ω‖})
    (b := fun t ↦ ENNReal.ofReal (C * t ^ 2 / ε ^ 4)) (fun s t hst ↦ ?_) (fun k t hk ↦ ?_) hL
    ((ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt hδ)).2 hδ)
  · refine ENNReal.ofReal_le_ofReal ?_
    have : (s : ℝ) ≤ t := by exact_mod_cast hst
    gcongr
  · have hF : IsClosed {x : EuclideanSpace ℝ (Fin d) | ε ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
    have hconv := hlim k t hk
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv.tendsto hF
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at h1
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)).trans (h1.trans (hCt t ε hε))
    rw [Measure.map_apply_of_aemeasurable (hconv.forall_aemeasurable n) hF.measurableSet]
    exact measure_mono fun ω (hω : ε < _) ↦ hω.le

/-- Step for [kallenberg2021], Theorem 23.6: the mean of the truncated modulus of continuity of the
interpolated walks tends to `0` with the scale, uniformly for large `n`. -/
private lemma tendsto_limsup_lintegral_modulus_interpolation [IsProbabilityMeasure P] (hS : S.PosSemidef)
    (hindep : ∀ n, iIndepFun (ζ n) P) (hident : ∀ n k, IdentDistrib (ζ n k) (ζ n 0) P P) (hm : Tendsto m atTop atTop)
    (hlim : ∀ (k : ℕ → ℕ) (t : ℝ≥0), Tendsto (fun n ↦ (k n : ℝ) / m n) atTop (𝓝 (t : ℝ)) →
      TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), ζ n j ω) atTop (id : EuclideanSpace ℝ (Fin d) → _)
        (fun _ ↦ P) (multivariateGaussian 0 ((t : ℝ) • S))) {K : Set ℝ≥0} (hK : IsCompact K) :
    Tendsto (fun h : ℝ ↦ limsup (fun n ↦ ∫⁻ ω, min (modulusOfContinuityOn K (fun t : ℝ≥0 ↦
      ∑ k ∈ Finset.range ⌊m n * t⌋₊, ζ n k ω + ((m n * t : ℝ) - ⌊m n * t⌋₊) • ζ n ⌊m n * t⌋₊ ω) h) 1 ∂P) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hCt⟩ := exists_eventually_measure_sum_le hS hm hlim
  obtain ⟨T, hT⟩ := hK.bddAbove
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨e, he, heη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
  have he : 0 < (e : ℝ) := by exact_mod_cast he
  obtain ⟨ε, hε, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ 8 * ε = e / 2 := ⟨e / 16, by positivity, by ring⟩
  have lim1 : Tendsto (fun h : ℝ ↦ (C + 1) * h ^ 2 / ε ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun h : ℝ ↦ (C + 1) * h ^ 2 / ε ^ 4 := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have lim2 : Tendsto (fun h : ℝ ↦ (T / h + 2) * (2 * ((C + 1) * h ^ 2 / ε ^ 4))) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun h : ℝ ↦ 2 * (C + 1) * (T * h + 2 * h ^ 2) / ε ^ 4 := by fun_prop
    refine ((this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh : h ≠ 0 := ne_of_gt hh
    field_simp
  filter_upwards [self_mem_nhdsWithin, lim1.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    lim2.eventually_le_const (half_pos he)] with h hh h1 h2
  have hh : 0 < h := hh
  refine limsup_le_of_le (by isBoundedDefault) ?_
  lift h to ℝ≥0 using hh.le
  have hδ : C * (h : ℝ) ^ 2 / ε ^ 4 < (C + 1) * (h : ℝ) ^ 2 / ε ^ 4 := by
    gcongr
    linarith
  filter_upwards [hCt ε _ h _ hε (tendsto_ceil_mul_add_two_div hm hh.le) hδ] with n hn
  set δ := (C + 1) * (h : ℝ) ^ 2 / ε ^ 4
  have hδ0 : 0 ≤ δ := by positivity
  set L := ⌈(h : ℝ) * m n⌉₊ + 2 with hLdef
  set M := ⌊(T / h : ℝ)⌋₊
  have hL : (m n : ℝ) * h + 2 ≤ L := by
    have := Nat.le_ceil ((h : ℝ) * m n)
    rw [hLdef]
    push_cast
    linarith
  have hM : (m n * T : ℝ) < (M + 1) * L := by
    have h3 : (T : ℝ) < (M + 1) * h := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one _)
    have h4 : (0 : ℝ) ≤ m n := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h3.le h4, mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ M + 1)]
  let bad (i : ℕ) : Set Ω := {ω | ∃ k ≤ L, 2 * ε < ‖∑ j ∈ Finset.range k, ζ n (i * L + j) ω‖}
  have hδ' : ENNReal.ofReal δ ≤ 2⁻¹ := by
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hbad (i : ℕ) : P (bad i) ≤ 2 * ENNReal.ofReal δ := measure_exists_block_le (hindep n) (hident n) hδ' hn (i * L)
  set U := ⋃ i ∈ Finset.range (M + 2), bad i with hU
  have hPU : P U ≤ ENNReal.ofReal (e / 2) := by
    calc P U ≤ ∑ i ∈ Finset.range (M + 2), P (bad i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ Finset.range (M + 2), 2 * ENNReal.ofReal δ := Finset.sum_le_sum fun i _ ↦ hbad i
      _ = ENNReal.ofReal ((M + 2 : ℕ) * (2 * δ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (e / 2) := by
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ h2)
        have h3 : (M : ℝ) ≤ T / h := Nat.floor_le (by positivity)
        push_cast
        gcongr
  have hmod (ω : Ω) : min (modulusOfContinuityOn K (fun t : ℝ≥0 ↦
      ∑ k ∈ Finset.range ⌊m n * t⌋₊, ζ n k ω + ((m n * t : ℝ) - ⌊m n * t⌋₊) • ζ n ⌊m n * t⌋₊ ω) h) 1 ≤
      ENNReal.ofReal (8 * ε) + (toMeasurable P U).indicator 1 ω := by
    by_cases hω : ω ∈ U
    · rw [Set.indicator_of_mem (subset_toMeasurable P U hω)]
      exact (min_le_right _ _).trans le_add_self
    · refine (min_le_left _ _).trans (le_trans ?_ le_self_add)
      refine modulus_interpolation_le (fun k ↦ ζ n k ω) hL hh.le hM (fun i hi k hk ↦ ?_) hT
      by_contra hcon
      exact hω (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ⟨k, hk, not_le.1 hcon⟩)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (8 * ε) + (toMeasurable P U).indicator 1 ω ∂P := lintegral_mono hmod
    _ = ENNReal.ofReal (8 * ε) + P U := by
      rw [lintegral_add_left measurable_const, lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
      simp
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) := by rw [hεe]; gcongr
    _ = e := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_coe_nnreal]
    _ ≤ η := heη.le

end Walk

/-! ### Finite-dimensional laws -/

section FiniteDim

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}

/-- Independent variables with a double index are independent as families. -/
private lemma iIndepFun_curry {κ : Type*} {ι : κ → Type*} {E : Type*} [MeasurableSpace E]
    {X : (Σ k, ι k) → Ω → E} (hX : ∀ p, Measurable (X p)) (h : iIndepFun X P) :
    iIndepFun (fun k ω (j : ι k) ↦ X ⟨k, j⟩ ω) P := by
  have := h.isProbabilityMeasure
  have hm (p) : IsProbabilityMeasure (P.map (X p)) := inferInstance
  have h1 : (fun ω k (j : ι k) ↦ X ⟨k, j⟩ ω) = MeasurableEquiv.piCurry (fun (k : κ) (_ : ι k) ↦ E) ∘ fun ω p ↦ X p ω := rfl
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k ↦ measurable_pi_iff.2 fun j ↦ hX _), h1,
    ← Measure.map_map (by fun_prop) (measurable_pi_iff.2 hX), (iIndepFun_iff_map_fun_eq_infinitePi_map hX).1 h,
    Measure.infinitePi_map_piCurry (fun k j ↦ P.map (X ⟨k, j⟩))]
  congr 1
  funext k
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map fun j ↦ hX _).1 (h.precomp (sigma_mk_injective (i := k)))).symm

/-- The increments of the partial sums of independent variables over successive blocks are
independent. -/
private lemma iIndepFun_sum_sub_sum {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] {ζ : ℕ → Ω → E}
    (hindep : iIndepFun ζ P) (hζ : ∀ j, AEMeasurable (ζ j) P) {k : ℕ} {c : Fin (k + 1) → ℕ} (hc : Monotone c) :
    iIndepFun (fun (i : Fin k) ω ↦ ∑ j ∈ Finset.range (c i.succ), ζ j ω - ∑ j ∈ Finset.range (c i.castSucc), ζ j ω) P := by
  have h1 : iIndepFun (fun j ↦ (hζ j).mk (ζ j)) P := hindep.congr fun j ↦ (hζ j).ae_eq_mk
  let π (p : Σ i : Fin k, Finset.Ico (c i.castSucc) (c i.succ)) : ℕ := p.2.1
  have hπ : Function.Injective π := by
    have hlt (i i' : Fin k) (h : i < i') (j : ℕ) (h1 : j ∈ Finset.Ico (c i.castSucc) (c i.succ))
        (h2 : j ∈ Finset.Ico (c i'.castSucc) (c i'.succ)) : False := by
      have h3 : c i.succ ≤ c i'.castSucc := hc (Fin.succ_le_castSucc_iff.2 h)
      rw [Finset.mem_Ico] at h1 h2
      omega
    rintro ⟨i, j, hj⟩ ⟨i', j', hj'⟩ h
    obtain rfl : j = j' := h
    rcases lt_trichotomy i i' with h' | rfl | h'
    · exact (hlt i i' h' j hj hj').elim
    · rfl
    · exact (hlt i' i h' j hj' hj).elim
  have h2 := (iIndepFun_curry (X := fun p ↦ (hζ (π p)).mk (ζ (π p))) (fun p ↦ (hζ _).measurable_mk) (h1.precomp hπ)).comp
    (fun i (x : Finset.Ico (c i.castSucc) (c i.succ) → E) ↦ ∑ j, x j)
    (fun i ↦ Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j)
  refine h2.congr fun i ↦ ?_
  filter_upwards [ae_all_iff.2 fun j ↦ (hζ j).ae_eq_mk] with ω hω
  rw [← Finset.sum_Ico_eq_sub _ (hc i.castSucc_le_succ)]
  simp only [Function.comp_apply, π, ← hω]
  exact Finset.sum_coe_sort (Finset.Ico (c i.castSucc) (c i.succ)) fun j ↦ ζ j ω

/-- Convergence in distribution from the convergence of measures that are known to be the laws. -/
private lemma tendstoInDistribution_of_tendsto_of_eq_map [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {X : ℕ → Ω → E} {Z : Ω' → E}
    (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z P') {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h : Tendsto μ atTop (𝓝 ν)) (h1 : ∀ n, (μ n : Measure E) = P.map (X n)) (h2 : (ν : Measure E) = P'.map Z) :
    TendstoInDistribution X atTop Z (fun _ ↦ P) P' where
  forall_aemeasurable := hX
  aemeasurable_limit := hZ
  tendsto := by
    obtain rfl : μ = fun n ↦ ⟨P.map (X n), inferInstance⟩ := funext fun n ↦ Subtype.ext (h1 n)
    obtain rfl : ν = ⟨P'.map Z, inferInstance⟩ := Subtype.ext h2
    exact h

/-- Convergence in distribution of vectors with independent coordinates. -/
private lemma tendstoInDistribution_pi_of_iIndepFun [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {X : ℕ → ι → Ω → E}
    {Z : ι → Ω' → E} (hX : ∀ n, iIndepFun (X n) P) (hZ : iIndepFun Z P')
    (h : ∀ i, TendstoInDistribution (fun n ↦ X n i) atTop (Z i) (fun _ ↦ P) P') :
    TendstoInDistribution (fun n ω i ↦ X n i ω) atTop (fun ω i ↦ Z i ω) (fun _ ↦ P) P' := by
  have h1 := (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 fun i ↦ (h i).tendsto)
  exact tendstoInDistribution_of_tendsto_of_eq_map (fun n ↦ aemeasurable_pi_iff.2 fun i ↦ (h i).forall_aemeasurable n)
    (aemeasurable_pi_iff.2 fun i ↦ (h i).aemeasurable_limit) h1
    (fun n ↦ ((iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (h i).forall_aemeasurable n).1 (hX n)).symm)
    ((iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (h i).aemeasurable_limit).1 hZ).symm

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {ζ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)} {m : ℕ → ℕ}
  {G : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}

/-- Convergence of the finite-dimensional laws of the walks at the times `⌊m n * t⌋`. -/
private lemma tendstoInDistribution_sum_range_floor [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hindep : ∀ n, iIndepFun (ζ n) P) (hident : ∀ n k, IdentDistrib (ζ n k) (ζ n 0) P P) (hm : Tendsto m atTop atTop)
    (hlim : ∀ (k : ℕ → ℕ) (t : ℝ≥0), Tendsto (fun n ↦ (k n : ℝ) / m n) atTop (𝓝 (t : ℝ)) →
      TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), ζ n j ω) atTop (id : EuclideanSpace ℝ (Fin d) → _)
        (fun _ ↦ P) (multivariateGaussian 0 ((t : ℝ) • S)))
    (hG0 : ∀ᵐ ω ∂P', G 0 ω = 0) (hGi : HasIndepIncrements G P')
    (hGl : ∀ s t, s ≤ t → HasLaw (fun ω ↦ G t ω - G s ω) (multivariateGaussian 0 (((t - s : ℝ≥0) : ℝ) • S)) P')
    {k : ℕ} (t : Fin k → ℝ≥0) :
    TendstoInDistribution (fun n ω i ↦ ∑ j ∈ Finset.range ⌊m n * t i⌋₊, ζ n j ω) atTop (fun ω i ↦ G (t i) ω)
      (fun _ ↦ P) P' := by
  let σ := Tuple.sort t
  let s : Fin (k + 1) → ℝ≥0 := Fin.cons 0 (t ∘ σ)
  have hs0 : s 0 = 0 := rfl
  have hss (i : Fin k) : s i.succ = t (σ i) := rfl
  have hs : Monotone s := by
    intro a b hab
    induction a using Fin.cases with
    | zero => exact zero_le
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (not_le.2 (Fin.succ_pos a))
      | succ b => exact Tuple.monotone_sort t (Fin.succ_le_succ_iff.1 hab)
  let c (n : ℕ) (i : Fin (k + 1)) : ℕ := ⌊m n * s i⌋₊
  have hc (n : ℕ) : Monotone (c n) := fun a b hab ↦ Nat.floor_mono (mul_le_mul_right (hs hab) _)
  have hζ (n j : ℕ) : AEMeasurable (ζ n j) P := (hident n j).aemeasurable_fst
  have hinc := tendstoInDistribution_pi_of_iIndepFun
    (X := fun n (i : Fin k) ω ↦ ∑ j ∈ Finset.range (c n i.succ), ζ n j ω - ∑ j ∈ Finset.range (c n i.castSucc), ζ n j ω)
    (Z := fun i ω ↦ G (s i.succ) ω - G (s i.castSucc) ω)
    (fun n ↦ iIndepFun_sum_sub_sum (hindep n) (hζ n) (hc n)) (hGi k s hs) fun i ↦ by
      have hle : s i.castSucc ≤ s i.succ := hs i.castSucc_le_succ
      have h1 : Tendsto (fun n ↦ ((c n i.succ - c n i.castSucc : ℕ) : ℝ) / m n) atTop
          (𝓝 ((s i.succ - s i.castSucc : ℝ≥0) : ℝ)) := by
        rw [NNReal.coe_sub hle]
        refine ((tendsto_floor_mul_div hm _).sub (tendsto_floor_mul_div hm _)).congr fun n ↦ ?_
        rw [Nat.cast_sub (hc n i.castSucc_le_succ), sub_div]
      have h2 := hlim _ _ h1
      have h3 (n : ℕ) : IdentDistrib (fun ω ↦ ∑ j ∈ Finset.range (c n i.succ), ζ n j ω - ∑ j ∈ Finset.range (c n i.castSucc), ζ n j ω)
          (fun ω ↦ ∑ j ∈ Finset.range (c n i.succ - c n i.castSucc), ζ n j ω) P P := by
        convert identDistrib_sum_shift (hindep n) (hident n) (c n i.castSucc) (c n i.succ - c n i.castSucc) using 2 with ω
        rw [← Finset.sum_Ico_eq_sub _ (hc n i.castSucc_le_succ), Finset.sum_Ico_eq_sum_range]
      have h4 := hGl _ _ hle
      exact tendstoInDistribution_of_tendsto_of_eq_map (fun n ↦ (h3 n).aemeasurable_fst) h4.aemeasurable h2.tendsto
        (fun n ↦ (h3 n).map_eq.symm) (Measure.map_id.trans h4.map_eq.symm)
  have hcont : Continuous fun (y : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin k) ↦ ∑ j ∈ Finset.Iic (σ.symm i), y j := by fun_prop
  refine (hinc.continuous_comp hcont).congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_
  · funext i
    have := Fin.sum_Iic_sub (σ.symm i) fun a ↦ ∑ j ∈ Finset.range (c n a), ζ n j ω
    simp only [Function.comp_apply]
    rw [this]
    simp [c, hs0, hss]
  · filter_upwards [hG0] with ω hω
    funext i
    have := Fin.sum_Iic_sub (σ.symm i) fun a ↦ G (s a) ω
    simp only [Function.comp_apply]
    rw [this]
    simp [hs0, hss, hω]

/-! ### The functional limit theorem for arrays with i.i.d. rows -/

/-- The functional central limit theorem for arrays with i.i.d. rows, the common part of
[kallenberg2021], Theorems 22.20 and 23.6. For each `n` let `ζ n 0, ζ n 1, …` be i.i.d. random
vectors in `ℝ^d`, let `m n → ∞` be integers, and suppose that `∑_{j < k n} ζ n j` converges in
distribution to `N(0, t S)` whenever `k n / m n → t`. Let `Y n` be the continuous process that
interpolates linearly the partial sums, with steps of length `1 / m n`. If `G` is a continuous
process with `G 0 = 0` and with independent increments, such that `G t - G s` has the law
`N(0, (t - s) S)` for `s ≤ t`, then `Y n → G` in distribution in `C(ℝ≥0, ℝ^d)`, for the locally
uniform topology. -/
theorem tendstoInDistribution_interpolation_of_rowwise_iid [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {ζ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)} {m : ℕ → ℕ}
    (hindep : ∀ n, iIndepFun (ζ n) P) (hident : ∀ n k, IdentDistrib (ζ n k) (ζ n 0) P P) (hm : Tendsto m atTop atTop)
    (hlim : ∀ (k : ℕ → ℕ) (t : ℝ≥0), Tendsto (fun n ↦ (k n : ℝ) / m n) atTop (𝓝 (t : ℝ)) →
      TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), ζ n j ω) atTop (id : EuclideanSpace ℝ (Fin d) → _)
        (fun _ ↦ P) (multivariateGaussian 0 ((t : ℝ) • S)))
    {Y : ℕ → Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hY : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y n ω t =
      ∑ k ∈ Finset.range ⌊m n * t⌋₊, ζ n k ω + ((m n * t : ℝ) - ⌊m n * t⌋₊) • ζ n ⌊m n * t⌋₊ ω)
    {G : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hG0 : ∀ᵐ ω ∂P', G ω 0 = 0) (hGi : HasIndepIncrements (fun t ω ↦ G ω t) P')
    (hGl : ∀ s t : ℝ≥0, s ≤ t →
      HasLaw (fun ω ↦ G ω t - G ω s) (multivariateGaussian 0 (((t - s : ℝ≥0) : ℝ) • S)) P') :
    TendstoInDistribution Y atTop G (fun _ ↦ P) P' := by
  have hζ (n j : ℕ) : AEMeasurable (ζ n j) P := (hident n j).aemeasurable_fst
  -- the interpolated paths, for every `ω`
  let Y' (n : ℕ) (ω : Ω) : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := ⟨_, continuous_interpolation_mul (fun k ↦ ζ n k ω) (m n)⟩
  have hY' (n : ℕ) (ω : Ω) (t : ℝ≥0) : Y' n ω t =
      ∑ k ∈ Finset.range ⌊m n * t⌋₊, ζ n k ω + ((m n * t : ℝ) - ⌊m n * t⌋₊) • ζ n ⌊m n * t⌋₊ ω := rfl
  have hYY (n : ℕ) : Y' n =ᵐ[P] Y n := by
    filter_upwards [hY n] with ω hω
    ext1 t
    rw [hω t, hY']
  have hYt (n : ℕ) (t : ℝ≥0) : AEMeasurable (fun ω ↦ Y' n ω t) P := by
    simp only [hY']
    exact (Finset.aemeasurable_fun_sum _ fun j _ ↦ hζ n j).add ((measurable_const_smul _).comp_aemeasurable (hζ n _))
  have hYm (n : ℕ) : AEMeasurable (Y' n) P := aemeasurable_continuousMap_of_eval (hYt n)
  have hGm : AEMeasurable G P' := by
    refine aemeasurable_continuousMap_of_eval fun t ↦ (hGl 0 t zero_le).aemeasurable.congr ?_
    filter_upwards [hG0] with ω hω
    rw [hω, sub_zero]
  refine TendstoInDistribution.congr hYY .rfl
    ((tendstoInDistribution_continuousMap_iff dense_univ hYm hGm).2 ⟨fun k t _ ↦ ?_, fun K hK ↦
      tendsto_limsup_lintegral_modulus_interpolation hS hindep hident hm hlim hK⟩)
  -- one step is negligible
  have hstep (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P {ω | ε < ‖ζ n 0 ω‖}) atTop (𝓝 0) := by
    obtain ⟨C, hC, hCt⟩ := exists_eventually_measure_sum_le hS hm hlim
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨e, he, heη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
    have he : 0 < (e : ℝ) := by exact_mod_cast he
    filter_upwards [hCt ε _ 0 e hε (tendsto_ceil_mul_add_two_div hm le_rfl) (by simpa using he)] with n hn
    have := hn 1 (by omega)
    simp only [Finset.sum_range_one, ENNReal.ofReal_coe_nnreal] at this
    exact this.trans heη.le
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (tendstoInDistribution_sum_range_floor (G := fun t ω ↦ G ω t) hindep hident hm hlim hG0 hGi hGl t) ?_
    fun n ↦ aemeasurable_pi_iff.2 fun j ↦ hYt n (t j)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hsum : Tendsto (fun n ↦ ∑ _j : Fin k, P {ω | ε / 2 < ‖ζ n 0 ω‖}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun (_ : Fin k) _ ↦ hstep (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n ↦ zero_le) fun n ↦ ?_
  have hsub : {ω | ε ≤ ‖((fun n ω j ↦ Y' n ω (t j)) - fun n ω j ↦ ∑ i ∈ Finset.range ⌊m n * t j⌋₊, ζ n i ω) n ω -
      (0 : Ω → Fin k → EuclideanSpace ℝ (Fin d)) ω‖} ⊆ ⋃ j, {ω | ε / 2 < ‖ζ n ⌊m n * t j⌋₊ ω‖} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon hω
    refine absurd (hω.trans ((pi_norm_le_iff_of_nonneg (half_pos hε).le).2 fun j ↦ ?_)) (not_le.2 (half_lt_self hε))
    have h1 : ((⌊m n * t j⌋₊ : ℕ) : ℝ) ≤ m n * t j := by exact_mod_cast Nat.floor_le (zero_le (a := m n * t j))
    have h2 : (m n * t j : ℝ) < (⌊m n * t j⌋₊ : ℕ) + 1 := by exact_mod_cast Nat.lt_floor_add_one (m n * t j)
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, hY', add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (hcon j)
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  exact ((hident n _).measure_mem_eq (s := {x | ε / 2 < ‖x‖}) (measurableSet_lt measurable_const measurable_norm)).le

end FiniteDim

/-! ### The central limit theorem along blocks -/

section CentralLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The powers of the characteristic function of a centered variable of variance `v`, with exponents
`k n` such that `k n / n → t`. -/
private lemma tendsto_charFun_inv_sqrt_pow [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (h0 : ∫ ω, X ω ∂P = 0) {v : ℝ}
    (hv : ∫ ω, X ω ^ 2 ∂P = v) {k : ℕ → ℕ} {t : ℝ} (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ charFun (P.map X) (√(n : ℝ))⁻¹ ^ k n) atTop (𝓝 (Complex.exp (t * (-v / 2)))) := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hmem : MemLp id 2 (P.map X) := (memLp_map_measure_iff (by fun_prop) hXm).2 hX
  have hs : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hT : (fun s : ℝ ↦ charFun (P.map X) s - (1 - v * s ^ 2 / 2 : ℂ)) =o[𝓝 0] fun s ↦ s ^ 2 := by
    have h1 := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := 2) (contDiff_charFun (n := 2) (by exact_mod_cast hmem))
    simp only [sub_zero] at h1
    refine h1.congr_left fun s ↦ ?_
    rw [taylorWithinEval_charFun_two_zero hXm hmem, h0]
    simp only [Pi.pow_apply, hv]
    simp
  have h2 := (hT.comp_tendsto hs).tendsto_inv_smul_nhds_zero
  have h3 : Tendsto (fun n : ℕ ↦ (n : ℂ) * (charFun (P.map X) (√(n : ℝ))⁻¹ - 1)) atTop (𝓝 (-v / 2 : ℂ)) := by
    have h4 := h2.add_const (-v / 2 : ℂ)
    rw [zero_add] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h5 : ((√(n : ℝ))⁻¹ : ℝ) ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt n.cast_nonneg]
    have h6 : (((√(n : ℝ))⁻¹ : ℝ) : ℂ) ^ 2 = (n : ℂ)⁻¹ := by
      rw [← Complex.ofReal_pow, h5]
      simp
    simp only [Function.comp_apply, h5, h6, inv_inv, Complex.real_smul, Complex.ofReal_natCast]
    field_simp
    ring
  have h7 := Complex.tendsto_nat_mul_log_one_add_of_tendsto h3
  have h8 : Tendsto (fun n ↦ (((k n : ℝ) / n : ℝ) : ℂ)) atTop (𝓝 (t : ℂ)) := (Complex.continuous_ofReal.tendsto t).comp hk
  have h9 := (Complex.continuous_exp.tendsto _).comp (h8.mul h7)
  have h10 : Tendsto (fun n : ℕ ↦ charFun (P.map X) (√(n : ℝ))⁻¹) atTop (𝓝 1) := by
    have := (continuous_charFun (μ := P.map X)).tendsto 0
    rw [charFun_zero, probReal_univ, Complex.ofReal_one] at this
    exact this.comp hs
  refine h9.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h10.eventually_ne one_ne_zero] with n hn hne
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Function.comp_apply, add_sub_cancel]
  rw [← mul_assoc, show (((k n : ℝ) / n : ℝ) : ℂ) * n = k n by push_cast; field_simp, Complex.exp_nat_mul, Complex.exp_log hne]

/-- The central limit theorem for the first `k n` terms of an i.i.d. sequence, normalized by `√n`,
where `k n / n → t`. -/
private lemma tendstoInDistribution_sum_range_inv_sqrt_smul [IsProbabilityMeasure P] {d : ℕ}
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hindep : iIndepFun ξ P) (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (hmean : ∀ i, ∫ ω, ξ 0 ω i ∂P = 0)
    (hcov : ∀ i j, cov[fun ω ↦ ξ 0 ω i, fun ω ↦ ξ 0 ω j; P] = if i = j then 1 else 0)
    (k : ℕ → ℕ) (t : ℝ≥0) (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 (t : ℝ))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ ∑ j ∈ Finset.range (k n), (√(n : ℝ))⁻¹ • ξ j ω) atTop
      (id : EuclideanSpace ℝ (Fin d) → _) (fun _ ↦ P) (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  have hξ (j : ℕ) : AEMeasurable (ξ j) P := (hident j).aemeasurable_fst
  have hξi (i : Fin d) : AEMeasurable (fun ω ↦ ξ 0 ω i) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp_aemeasurable (hξ 0)
  have hL (i : Fin d) : MemLp (fun ω ↦ ξ 0 ω i) 2 P := by
    refine memLp_two_of_variance_ne_zero (hξi i).aestronglyMeasurable ?_
    rw [← covariance_self (hξi i), hcov]
    simp
  have hξc (c : ℝ) (j : ℕ) : AEMeasurable (fun ω ↦ c • ξ j ω) P := (measurable_const_smul c).comp_aemeasurable (hξ j)
  refine .of_tendsto_charFun (fun n ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦ hξc _ j) aemeasurable_id fun u ↦ ?_
  rw [Measure.map_id, Kallenberg.Internal.Brownian.charFun_multivariateGaussian_smul_one]
  let X (ω : Ω) : ℝ := ∑ i, u i * ξ 0 ω i
  have hX : MemLp X 2 P := memLp_finsetSum _ fun i _ ↦ (hL i).const_mul (u i)
  have h0 : ∫ ω, X ω ∂P = 0 := by
    simp only [X]
    rw [integral_finsetSum _ fun i _ ↦ ((hL i).integrable one_le_two).const_mul (u i)]
    simp [integral_const_mul, hmean]
  have hv : ∫ ω, X ω ^ 2 ∂P = ‖u‖ ^ 2 := by
    rw [← variance_of_integral_eq_zero hX.aestronglyMeasurable.aemeasurable h0]
    simp only [X]
    rw [variance_fun_sum' fun i _ ↦ (hL i).const_mul (u i), EuclideanSpace.real_norm_sq_eq]
    simp [covariance_const_mul_left, covariance_const_mul_right, hcov, sq]
  have hin (ω : Ω) : inner ℝ (ξ 0 ω) u = X ω := by
    simp [X, PiLp.inner_apply]
  have h1 (n : ℕ) : charFun (P.map fun ω ↦ ∑ j ∈ Finset.range (k n), (√(n : ℝ))⁻¹ • ξ j ω) u =
      charFun (P.map X) (√(n : ℝ))⁻¹ ^ k n := by
    have h2 : iIndepFun (fun j ω ↦ (√(n : ℝ))⁻¹ • ξ j ω) P := hindep.comp (fun _ x ↦ (√(n : ℝ))⁻¹ • x) fun _ ↦ by fun_prop
    rw [(h2.restrict _).charFun_map_fun_finsetSum_eq_prod fun j _ ↦ hξc _ j, Finset.prod_apply]
    rw [Finset.prod_congr rfl (g := fun _ ↦ charFun (P.map X) (√(n : ℝ))⁻¹), Finset.prod_const, Finset.card_range]
    intro j _
    have h3 : P.map (fun ω ↦ (√(n : ℝ))⁻¹ • ξ j ω) = P.map fun ω ↦ (√(n : ℝ))⁻¹ • ξ 0 ω :=
      ((hident j).comp (u := fun x ↦ (√(n : ℝ))⁻¹ • x) (by fun_prop)).map_eq
    rw [h3, charFun_apply, integral_map (hξc _ 0) (by fun_prop), charFun_apply_real,
      integral_map hX.aestronglyMeasurable.aemeasurable (by fun_prop)]
    simp only [real_inner_smul_left, hin, Complex.ofReal_mul]
  simp only [h1]
  convert tendsto_charFun_inv_sqrt_pow hX h0 hv hk using 3
  push_cast
  ring

/-- [kallenberg2021], Theorem 23.6 (Donsker): let `ξ 0, ξ 1, …` be independent random vectors in
`ℝ^d` with the same law, with mean `0` and covariances `δ_{ij}`, and let `X n` be the continuous
process that interpolates linearly the rescaled partial sums,
`X n t = n^{-1/2} (∑_{k < ⌊nt⌋} ξ k + (nt - ⌊nt⌋) ξ ⌊nt⌋)`. Then `X n → B` in distribution in
`C(ℝ≥0, ℝ^d)`, for the locally uniform topology, where `B` is a Brownian motion in `ℝ^d`. The
variable `ξ k` is the `ξ_{k+1}` of the book. -/
theorem tendstoInDistribution_interpolated_sum_range_of_isBrownianVec {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {d : ℕ}
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hindep : iIndepFun ξ P) (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (hmean : ∀ i, ∫ ω, ξ 0 ω i ∂P = 0)
    (hcov : ∀ i j, cov[fun ω ↦ ξ 0 ω i, fun ω ↦ ξ 0 ω j; P] = if i = j then 1 else 0)
    {X : ℕ → Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hX : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X n ω t = (√(n : ℝ))⁻¹ •
      (∑ k ∈ Finset.range ⌊n * t⌋₊, ξ k ω + ((n * t : ℝ) - ⌊n * t⌋₊) • ξ ⌊n * t⌋₊ ω))
    {B : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hB : IsBrownianVec (fun t ω ↦ B ω t) P') :
    TendstoInDistribution X atTop B (fun _ ↦ P) P' := by
  refine tendstoInDistribution_interpolation_of_rowwise_iid (S := 1) (ζ := fun n k ω ↦ (√(n : ℝ))⁻¹ • ξ k ω) (m := fun n ↦ n)
    Matrix.PosSemidef.one (fun n ↦ hindep.comp (fun _ x ↦ (√(n : ℝ))⁻¹ • x) fun _ ↦ by fun_prop)
    (fun n k ↦ (hident k).comp (u := fun x ↦ (√(n : ℝ))⁻¹ • x) (by fun_prop)) tendsto_id
    (tendstoInDistribution_sum_range_inv_sqrt_smul hindep hident hmean hcov) (fun n ↦ ?_) ?_
    (Kallenberg.Internal.Brownian.hasIndepIncrements_of_isBrownianVec hB)
    fun s t hst ↦ Kallenberg.Internal.Brownian.hasLaw_sub_of_isBrownianVec hB hst
  · filter_upwards [hX n] with ω hω t
    rw [hω t, smul_add, Finset.smul_sum, smul_comm]
  · filter_upwards [ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
    ext i
    exact hω i

end CentralLimit

end Kallenberg.Internal.FunctionalConvergence
