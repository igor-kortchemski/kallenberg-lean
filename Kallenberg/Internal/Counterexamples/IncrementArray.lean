/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Kallenberg.LimitTheorems.Attraction
public import Kallenberg.InfinitelyDivisible.LevyKhinchin
public import Kallenberg.Internal.Feller.PseudoPoissonExistence
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.PoissonProcesses
public import Kallenberg.ParticleSystems.InvariantScattering
public import Kallenberg.StochasticCalculus.DefinitionsCovariation

/-! # Proofs of the counterexamples on arrays and independent increments

The statements are in `Kallenberg.Counterexamples.IncrementArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Kallenberg
open scoped ENNReal NNReal RealInnerProductSpace Topology

universe u

namespace Kallenberg.Internal.Counterexamples.IncrementArray

/-! ### 6.13: the Lindeberg condition -/

section Lindeberg

/-- The uniform law on `(-1/2, 1/2]`. -/
noncomputable def centeredUniform : Measure ℝ := volume.restrict (Set.Ioc (-(1 / 2)) (1 / 2))

instance : IsProbabilityMeasure centeredUniform := ⟨by
  rw [centeredUniform, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num⟩

/-- The variable with value `1` on `(0, c]`, `-1` on `(-c, 0]` and `0` elsewhere. -/
noncomputable def rareSign (c u : ℝ) : ℝ := (Set.Ioc 0 c).indicator 1 u - (Set.Ioc (-c) 0).indicator 1 u

lemma measurable_rareSign (c : ℝ) : Measurable (rareSign c) :=
  (measurable_one.indicator measurableSet_Ioc).sub (measurable_one.indicator measurableSet_Ioc)

lemma rareSign_sq {c : ℝ} (hc : 0 ≤ c) (u : ℝ) : rareSign c u ^ 2 = (Set.Ioc (-c) c).indicator 1 u := by
  simp only [rareSign, Set.indicator_apply, Set.mem_Ioc, Pi.one_apply]
  split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> first | (norm_num; done) | (exfalso; grind)

lemma abs_rareSign_le (c u : ℝ) : |rareSign c u| ≤ 1 := by
  simp only [rareSign, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> norm_num

lemma centeredUniform_Ioc {a b : ℝ} (ha : -(1 / 2) ≤ a) (hb : b ≤ 1 / 2) : centeredUniform (Set.Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [centeredUniform, Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.2 (Set.Ioc_subset_Ioc ha hb), Real.volume_Ioc]

lemma integral_rareSign {c : ℝ} (_hc : 0 ≤ c) (hc' : c ≤ 1 / 2) : ∫ u, rareSign c u ∂centeredUniform = 0 := by
  have h1 : Integrable ((Set.Ioc 0 c).indicator (1 : ℝ → ℝ)) centeredUniform := (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have h2 : Integrable ((Set.Ioc (-c) 0).indicator (1 : ℝ → ℝ)) centeredUniform := (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  simp only [rareSign]
  rw [integral_sub h1 h2, integral_indicator_one measurableSet_Ioc, integral_indicator_one measurableSet_Ioc, measureReal_def,
    measureReal_def, centeredUniform_Ioc (by linarith) hc', centeredUniform_Ioc (by linarith) (by norm_num)]
  simp

/-- The sum of a function that takes one value on the first `k` indices and has alternating values
afterwards. -/
lemma sum_alternating (k : ℕ) (b : ℝ) : ∑ i ∈ Finset.range (2 * k), (-1 : ℝ) ^ i * b = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]
    ring

/-- The `n`-th row: `n + 1` entries `Z / (n + 1)`, followed by `2 (n + 1)` entries `± B_n`. -/
noncomputable def sharedRow (n j : ℕ) (p : ℝ × ℝ) : ℝ :=
  if j < n + 1 then ((n : ℝ) + 1)⁻¹ * p.1 else (-1) ^ (j - (n + 1)) * rareSign (1 / (4 * ((n : ℝ) + 1))) p.2

/-- A sum over the `n`-th row. -/
lemma sum_row {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j : Fin ((n + 1) + 2 * (n + 1)), f j = ∑ i ∈ Finset.range (n + 1), f i + ∑ i ∈ Finset.range (2 * (n + 1)), f (n + 1 + i) := by
  rw [Fin.sum_univ_eq_sum_range f, Finset.sum_range_add]

lemma sharedRow_of_lt {n j : ℕ} (h : j < n + 1) : sharedRow n j = fun p ↦ ((n : ℝ) + 1)⁻¹ * p.1 := by
  funext p
  exact ite_eq_left h

lemma sharedRow_of_le {n j : ℕ} (h : n + 1 ≤ j) :
    sharedRow n j = fun p ↦ (-1) ^ (j - (n + 1)) * rareSign (1 / (4 * ((n : ℝ) + 1))) p.2 := by
  funext p
  exact ite_eq_right h.not_gt

/-- The space of the example: a standard normal variable and an independent uniform variable. -/
noncomputable def rowLaw : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod centeredUniform

instance : IsProbabilityMeasure rowLaw := by
  unfold rowLaw
  infer_instance

lemma hasLaw_fst_rowLaw : HasLaw Prod.fst (gaussianReal 0 1) rowLaw := ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩

lemma hasLaw_snd_rowLaw : HasLaw Prod.snd centeredUniform rowLaw := ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩

lemma rareLevel_mem (n : ℕ) : 0 < 1 / (4 * ((n : ℝ) + 1)) ∧ 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
  have h : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

lemma measurable_sharedRow (n j : ℕ) : Measurable (sharedRow n j) := by
  rcases lt_or_ge j (n + 1) with h | h
  · rw [sharedRow_of_lt h]
    exact measurable_fst.const_mul _
  · rw [sharedRow_of_le h]
    exact ((measurable_rareSign _).comp measurable_snd).const_mul _

lemma memLp_sharedRow (n j : ℕ) : MemLp (sharedRow n j) 2 rowLaw := by
  rcases lt_or_ge j (n + 1) with h | h
  · rw [sharedRow_of_lt h]
    exact (hasLaw_fst_rowLaw.memLp (memLp_id_gaussianReal 2)).const_mul _
  · refine MemLp.of_bound (measurable_sharedRow n j).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    rw [sharedRow_of_le h, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact abs_rareSign_le _ _

lemma integral_sharedRow (n j : ℕ) : ∫ p, sharedRow n j p ∂rowLaw = 0 := by
  rcases lt_or_ge j (n + 1) with h | h
  · have h1 : ∫ p : ℝ × ℝ, p.1 ∂rowLaw = 0 := hasLaw_fst_rowLaw.integral_eq.trans integral_id_gaussianReal
    rw [sharedRow_of_lt h, integral_const_mul, h1, mul_zero]
  · have h1 : ∫ p : ℝ × ℝ, rareSign (1 / (4 * ((n : ℝ) + 1))) p.2 ∂rowLaw = 0 :=
      (hasLaw_snd_rowLaw.integral_comp (measurable_rareSign _).aestronglyMeasurable).trans
        (integral_rareSign (rareLevel_mem n).1.le (rareLevel_mem n).2)
    rw [sharedRow_of_le h, integral_const_mul, h1, mul_zero]

/-- The probability that `B_n` is not `0`. -/
lemma measure_rare (n : ℕ) :
    rowLaw (Prod.snd ⁻¹' Set.Ioc (-(1 / (4 * ((n : ℝ) + 1)))) (1 / (4 * ((n : ℝ) + 1)))) = ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1))) := by
  have h := rareLevel_mem n
  rw [← Measure.map_apply measurable_snd measurableSet_Ioc, hasLaw_snd_rowLaw.map_eq, centeredUniform_Ioc (by linarith) h.2]
  congr 1
  field_simp
  ring

lemma evariance_sharedRow_of_lt {n j : ℕ} (h : j < n + 1) : evariance (sharedRow n j) rowLaw = ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 2) := by
  have h1 : variance (Prod.fst : ℝ × ℝ → ℝ) rowLaw = 1 := by
    rw [hasLaw_fst_rowLaw.variance_eq, variance_id_gaussianReal]
    rfl
  rw [← ofReal_variance (memLp_sharedRow n j), sharedRow_of_lt h, variance_const_mul]
  change ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ 2 * variance (Prod.fst : ℝ × ℝ → ℝ) rowLaw) = _
  rw [h1, mul_one]

lemma sharedRow_sq_of_le {n j : ℕ} (h : n + 1 ≤ j) (p : ℝ × ℝ) : sharedRow n j p ^ 2 =
    (Prod.snd ⁻¹' Set.Ioc (-(1 / (4 * ((n : ℝ) + 1)))) (1 / (4 * ((n : ℝ) + 1)))).indicator 1 p := by
  rw [sharedRow_of_le h, mul_pow, rareSign_sq (rareLevel_mem n).1.le, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  rfl

lemma evariance_sharedRow_of_le {n j : ℕ} (h : n + 1 ≤ j) :
    evariance (sharedRow n j) rowLaw = ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1))) := by
  rw [← ofReal_variance (memLp_sharedRow n j), variance_of_integral_eq_zero (measurable_sharedRow n j).aemeasurable (integral_sharedRow n j)]
  simp only [sharedRow_sq_of_le h]
  rw [integral_indicator_one (measurable_snd measurableSet_Ioc), measureReal_def, measure_rare, ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]

theorem exists_tendstoInDistribution_gaussianReal_not_lindeberg :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (Z : Ω → ℝ) (m : ℕ → ℕ)
      (ξ : (n : ℕ) → Fin (m n) → Ω → ℝ), (∀ n j, Measurable (ξ n j)) ∧ (∀ n j, MemLp (ξ n j) 2 P) ∧ (∀ n j, ∫ ω, ξ n j ω ∂P = 0) ∧
        Tendsto (fun n ↦ ∑ j, evariance (ξ n j) P) atTop (𝓝 1) ∧ HasLaw Z (gaussianReal 0 1) P ∧ (∀ n ω, ∑ j, ξ n j ω = Z ω) ∧
          TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P ∧
            Tendsto (fun n ↦ ⨆ j, evariance (ξ n j) P) atTop (𝓝 0) ∧
              ∀ ε : ℝ, 0 < ε → ε < 1 →
                ¬ Tendsto (fun n ↦ ∑ j, ∫⁻ ω in {ω | ε < |ξ n j ω|}, ENNReal.ofReal (ξ n j ω ^ 2) ∂P) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hpair (n : ℕ) : ∑ _i ∈ Finset.range (2 * (n + 1)), ENNReal.ofReal (1 / (2 * ((n : ℝ) + 1))) = 1 := by
    rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    push_cast
    rw [mul_one_div_cancel (by positivity), ENNReal.ofReal_one]
  have hsum (n : ℕ) (p : ℝ × ℝ) : ∑ j : Fin ((n + 1) + 2 * (n + 1)), sharedRow n j p = p.1 := by
    rw [sum_row n fun j ↦ sharedRow n j p, Finset.sum_congr rfl fun i hi ↦ congrFun (sharedRow_of_lt (Finset.mem_range.1 hi)) p,
      Finset.sum_congr (s₁ := Finset.range (2 * (n + 1))) rfl fun i _ ↦ congrFun (sharedRow_of_le (Nat.le_add_right (n + 1) i)) p]
    simp only [Nat.add_sub_cancel_left]
    rw [sum_alternating, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    push_cast
    rw [mul_inv_cancel₀ (by positivity), one_mul]
  refine ⟨ℝ × ℝ, inferInstance, rowLaw, inferInstance, Prod.fst, fun n ↦ (n + 1) + 2 * (n + 1), fun n j ↦ sharedRow n j,
    fun n j ↦ measurable_sharedRow n j, fun n j ↦ memLp_sharedRow n j, fun n j ↦ integral_sharedRow n j, ?_, hasLaw_fst_rowLaw, hsum, ?_, ?_, ?_⟩
  · have hvar (n : ℕ) : ∑ j : Fin ((n + 1) + 2 * (n + 1)), evariance (sharedRow n j) rowLaw = ENNReal.ofReal (1 / ((n : ℝ) + 1)) + 1 := by
      rw [sum_row n fun j ↦ evariance (sharedRow n j) rowLaw,
        Finset.sum_congr rfl fun i hi ↦ evariance_sharedRow_of_lt (Finset.mem_range.1 hi),
        Finset.sum_congr (s₁ := Finset.range (2 * (n + 1))) rfl fun i _ ↦ evariance_sharedRow_of_le (Nat.le_add_right (n + 1) i), hpair,
        Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      congr 2
      push_cast
      field_simp
    simp only [hvar]
    simpa using hinv.add_const 1
  · simp only [hsum]
    exact ⟨fun _ ↦ measurable_fst.aemeasurable, measurable_fst.aemeasurable, tendsto_const_nhds⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ zero_le) fun n ↦ iSup_le fun j ↦ ?_
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rcases lt_or_ge (j : ℕ) (n + 1) with h | h
    · rw [evariance_sharedRow_of_lt h]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div]
      exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) two_ne_zero
    · rw [evariance_sharedRow_of_le h]
      exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by linarith))
  · intro ε hε hε1 hlim
    refine (zero_lt_one (α := ℝ≥0∞)).not_ge (ge_of_tendsto' hlim fun n ↦ ?_)
    rw [sum_row n fun j ↦ ∫⁻ p in {p | ε < |sharedRow n j p|}, ENNReal.ofReal (sharedRow n j p ^ 2) ∂rowLaw, ← hpair n]
    refine le_add_of_nonneg_of_le zero_le (Finset.sum_le_sum fun i _ ↦ ?_)
    have hi : n + 1 ≤ n + 1 + i := Nat.le_add_right _ _
    rw [← measure_rare n, ← setLIntegral_one]
    refine (setLIntegral_mono' (measurable_snd measurableSet_Ioc) fun p hp ↦ ?_).trans (lintegral_mono_set fun p hp ↦ ?_)
    · rw [sharedRow_sq_of_le hi, Set.indicator_of_mem hp, Pi.one_apply, ENNReal.ofReal_one]
    · have h1 : |sharedRow n (n + 1 + i) p| = 1 := by
        rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sharedRow_sq_of_le hi, Set.indicator_of_mem hp, Pi.one_apply, one_pow]
      change ε < |sharedRow n (n + 1 + i) p|
      rwa [h1]

end Lindeberg

/-! ### 7.7: convergence of characteristics on the orthant -/

section Orthant

/-- A pair of characteristics whose Lévy measure is the unit mass at a nonzero point of the orthant.
-/
noncomputable def diracPair (b x : EuclideanSpace ℝ (Fin 2)) (hb : b ∈ nonnegOrthant 2) (hx : x ∈ nonnegOrthant 2) (hx0 : x ≠ 0) :
    OrthantPair 2 where
  drift := b
  levy := Measure.dirac x
  drift_mem := hb
  levy_compl := by rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hx)]
  levy_zero := by rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hx0)]
  lintegral_lt_top := by simp

theorem exists_tendsto_componentwiseTruncDrift_not_tendsto :
    ∃ (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
      (T : ℕ → OrthantPair 2) (T₀ : OrthantPair 2),
      (∀ n, (T n).drift = !₂[1, 1] ∧ (T n).levy = Measure.dirac !₂[1 + 1 / ((n : ℝ) + 1), 1]) ∧
        (T₀.drift = 0 ∧ T₀.levy = Measure.dirac !₂[1, 1]) ∧
          (∀ n, HasOrthantCharacteristics (μ n : Measure (EuclideanSpace ℝ (Fin 2))) (T n)) ∧
            HasOrthantCharacteristics (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))) T₀ ∧ T₀.levy {x | ‖x‖ = 1} = 0 ∧
              Tendsto (fun n ↦ (T n).componentwiseTruncDrift 1) atTop (𝓝 (T₀.componentwiseTruncDrift 1)) ∧
                TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy ∧ ¬ Tendsto μ atTop (𝓝 μ₀) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ !₂[1 + 1 / ((n : ℝ) + 1), 1]
  have hpos : ∀ n : ℕ, (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hx₀ : x₀ ∈ nonnegOrthant 2 := by
    intro i
    fin_cases i <;> simp [x₀]
  have hx : ∀ n, x n ∈ nonnegOrthant 2 := by
    intro n i
    fin_cases i
    · exact (zero_le_one.trans (hpos n).le : (0 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 1))
    · simp [x]
  have hx₀0 : x₀ ≠ 0 := fun h ↦ by simpa [x₀] using congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) h
  have hx0 : ∀ n, x n ≠ 0 := fun n h ↦ by simpa [x] using congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) h
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ nonnegOrthant 2 := fun i ↦ by simp
  have hnorm₀ : 1 < ‖x₀‖ := by
    have h2 : ‖x₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [x₀]
    nlinarith [norm_nonneg x₀]
  have hnorm : ∀ n, 1 < ‖x n‖ := fun n ↦ by
    have h1 : ‖x n 0‖ ≤ ‖x n‖ := PiLp.norm_apply_le (x n) 0
    have h2 : x n 0 = 1 + 1 / ((n : ℝ) + 1) := rfl
    rw [h2, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans (hpos n))] at h1
    exact (hpos n).trans_le h1
  let T : ℕ → OrthantPair 2 := fun n ↦ diracPair x₀ (x n) hx₀ (hx n) (hx0 n)
  let T₀ : OrthantPair 2 := diracPair 0 x₀ h0 hx₀ hx₀0
  choose μ hμ hμ' hμT using fun n ↦ (T n).exists_hasOrthantCharacteristics
  obtain ⟨μ₀, hμ₀, -, hμ₀T⟩ := T₀.exists_hasOrthantCharacteristics
  have hlim : Tendsto x atTop (𝓝 x₀) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_add 1
    have hc : Continuous fun r : ℝ ↦ (!₂[r, 1] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
    exact (hc.tendsto 1).comp h1
  have hsphere : T₀.levy {y | ‖y‖ = 1} = 0 := by
    change Measure.dirac x₀ {y | ‖y‖ = 1} = 0
    rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hnorm₀.ne')]
  have hvague : TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy := by
    intro f hf
    change Tendsto (fun n ↦ ∫⁻ y, ENNReal.ofReal (f y) ∂Measure.dirac (x n)) atTop (𝓝 (∫⁻ y, ENNReal.ofReal (f y) ∂Measure.dirac x₀))
    simp only [lintegral_dirac]
    exact ENNReal.tendsto_ofReal ((hf.continuous.tendsto x₀).comp hlim)
  refine ⟨fun n ↦ ⟨μ n, hμ n⟩, ⟨μ₀, hμ₀⟩, T, T₀, fun n ↦ ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hμT, hμ₀T, hsphere, ?_, hvague, fun hconv ↦ ?_⟩
  · have h1 : ∀ n, (T n).componentwiseTruncDrift 1 = x₀ := by
      intro n
      change x₀ + ∫ y in {y | ∀ i, y i ≤ 1}, y ∂Measure.dirac (x n) = x₀
      rw [setIntegral_dirac, ite_eq_right fun h ↦ (hpos n).not_ge (h 0), add_zero]
    have h2 : T₀.componentwiseTruncDrift 1 = x₀ := by
      change 0 + ∫ y in {y | ∀ i, y i ≤ 1}, y ∂Measure.dirac x₀ = x₀
      have hmem : x₀ ∈ {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ≤ 1} := by
        intro i
        fin_cases i <;> simp [x₀]
      rw [setIntegral_dirac, ite_eq_left hmem, zero_add]
    simp only [h1, h2]
    exact tendsto_const_nhds
  · have hdrift := ((Kallenberg.tendsto_iff_orthantCharacteristics (μ := fun n ↦ ⟨μ n, hμ n⟩) (μ₀ := ⟨μ₀, hμ₀⟩) hμT hμ₀T one_pos
      hsphere).1 hconv).1
    have h1 : ∀ n, (T n).truncDrift 1 = x₀ := by
      intro n
      change x₀ + ∫ y in {y | ‖y‖ ≤ 1}, y ∂Measure.dirac (x n) = x₀
      have hmem : x n ∉ {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ≤ 1} := (hnorm n).not_ge
      rw [setIntegral_dirac, ite_eq_right hmem, add_zero]
    have h2 : T₀.truncDrift 1 = 0 := by
      change 0 + ∫ y in {y | ‖y‖ ≤ 1}, y ∂Measure.dirac x₀ = 0
      have hmem : x₀ ∉ {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ≤ 1} := hnorm₀.not_ge
      rw [setIntegral_dirac, ite_eq_right hmem, add_zero]
    simp only [h1, h2] at hdrift
    exact hx₀0 (tendsto_nhds_unique tendsto_const_nhds hdrift)

end Orthant

/-! ### 16.8: orthogonal jumps -/

section Orthogonal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ}

omit [IsProbabilityMeasure P] in
/-- The probability that a Poisson process of rate `1` has a point in an interval of length `h`. -/
lemma measure_increment_ne_zero (hN : IsPoissonCounting N 1 P) (s h : ℝ≥0) :
    P {ω | N (s + h) ω - N s ω ≠ 0} = 1 - ENNReal.ofReal (Real.exp (-h)) := by
  have hlaw := hN.hasLaw_increment s h
  have hmeas : MeasurableSet ({0}ᶜ : Set ℕ) := (measurableSet_singleton 0).compl
  change P ((fun ω ↦ N (s + h) ω - N s ω) ⁻¹' {0}ᶜ) = _
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmeas, hlaw.map_eq, prob_compl_eq_one_sub (measurableSet_singleton 0),
    poissonMeasure_singleton]
  simp

omit [IsProbabilityMeasure P] in
/-- A Poisson process almost surely does not jump at a fixed time, and neither does a function of
it. -/
lemma ae_pathJump_comp_eq_zero {E : Type*} [NormedAddCommGroup E] (hN : IsPoissonCounting N 1 P) (g : ℕ → E) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, pathJump (fun s ↦ g (N s ω)) t = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact ae_of_all _ fun ω ↦ Kallenberg.Internal.LevyProcesses.pathJump_zero_eq _
  have htpos : 0 < t := pos_iff_ne_zero.2 ht
  let h : ℕ → ℝ≥0 := fun k ↦ t / (k + 1)
  have hle : ∀ k, h k ≤ t := fun k ↦ div_le_self (zero_le) (by simp)
  have hpos : ∀ k, 0 < h k := fun k ↦ by positivity
  have hlim : Tendsto (fun k ↦ 1 - ENNReal.ofReal (Real.exp (-(h k : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (h k : ℝ)) atTop (𝓝 0) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
      rw [mul_zero] at h2
      refine h2.congr fun k ↦ ?_
      simp [h, div_eq_mul_inv]
    have h3 : Tendsto (fun k ↦ ENNReal.ofReal (Real.exp (-(h k : ℝ)))) atTop (𝓝 1) := by
      have h4 := ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp h1.neg)
      simpa using h4
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds h3 (Or.inl ENNReal.one_ne_top)
  have hnull : P {ω | ∀ s < t, N s ω ≠ N t ω} = 0 := by
    refine le_antisymm (ge_of_tendsto' hlim fun k ↦ ?_) zero_le
    rw [← measure_increment_ne_zero hN (t - h k) (h k)]
    refine measure_mono_ae ?_
    filter_upwards [hN.monotone_ae] with ω hmono hω
    have h1 : N (t - h k) ω ≠ N t ω := hω _ (tsub_lt_self htpos (hpos k))
    have h2 : N (t - h k) ω ≤ N t ω := hmono tsub_le_self
    change N (t - h k + h k) ω - N (t - h k) ω ≠ 0
    rw [tsub_add_cancel_of_le (hle k)]
    omega
  have hae : ∀ᵐ ω ∂P, ¬ ∀ s < t, N s ω ≠ N t ω := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  filter_upwards [hN.monotone_ae, hae] with ω hmono hω
  push Not at hω
  obtain ⟨s, hst, hs⟩ := hω
  have hne := Kallenberg.Internal.LevyProcesses.nhdsLT_neBot_of_pos htpos
  have hev : (fun _ ↦ g (N t ω)) =ᶠ[𝓝[<] t] fun r ↦ g (N r ω) := by
    filter_upwards [Ioo_mem_nhdsLT hst] with r hr
    have h1 : N s ω ≤ N r ω := hmono hr.1.le
    have h2 : N r ω ≤ N t ω := hmono hr.2.le
    have h3 : N r ω = N t ω := by omega
    rw [h3]
  rw [pathJump, leftLim_eq_of_tendsto (h := hne) (tendsto_const_nhds.congr' hev), sub_self]

omit [IsProbabilityMeasure P] in
/-- The increments of an additive function of a Poisson process are independent. -/
lemma hasIndepIncrements_comp {E : Type*} [AddGroup E] [MeasurableSpace E] (hN : IsPoissonCounting N 1 P) (g : ℕ → E)
    (hg : ∀ a b, a ≤ b → g b - g a = g (b - a)) : HasIndepIncrements (fun t ω ↦ g (N t ω)) P := by
  intro n t ht
  have h := (hN.hasIndepIncrements n t ht).comp (fun _ ↦ g) fun _ ↦ measurable_of_countable g
  refine h.congr fun i ↦ ?_
  filter_upwards [hN.monotone_ae] with ω hmono
  exact (hg _ _ (hmono (ht (Fin.castSucc_le_succ i)))).symm

theorem exists_inner_pathJump_eq_zero_and_not_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ IsPoissonCounting N 1 P ∧ (∀ t ω, X t ω = !₂[(N t ω : ℝ), 0]) ∧ (∀ t ω, Y t ω = !₂[0, (N t ω : ℝ)]) ∧
        (∀ t, Measurable (X t)) ∧ (∀ t, Measurable (Y t)) ∧ HasIndepIncrements (fun t ω ↦ (X t ω, Y t ω)) P ∧
          (∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) ∧ (∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ Y t ω) ∧ (∀ᵐ ω ∂P, X 0 ω = 0) ∧ (∀ᵐ ω ∂P, Y 0 ω = 0) ∧
            (∀ t, (∀ᵐ ω ∂P, pathJump (fun s ↦ X s ω) t = 0) ∧ ∀ᵐ ω ∂P, pathJump (fun s ↦ Y s ω) t = 0) ∧
              (∀ᵐ ω ∂P, ∀ t, (∀ i, pathJump (fun s ↦ X s ω) t i * pathJump (fun s ↦ Y s ω) t i = 0) ∧
                ⟪pathJump (fun s ↦ X s ω) t, pathJump (fun s ↦ Y s ω) t⟫ = 0) ∧
                ¬ IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P := by
  obtain ⟨Ω, mΩ, P, N, hP, hN⟩ := Kallenberg.Internal.Feller.exists_isPoissonCounting_type 1
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[(k : ℝ), 0]
  let g' : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[0, (k : ℝ)]
  have hg0 : ∀ k, g k = 0 ↔ k = 0 := fun k ↦
    ⟨fun h ↦ by simpa [g] using congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) h, fun h ↦ by ext i; fin_cases i <;> simp [g, h]⟩
  have hg0' : ∀ k, g' k = 0 ↔ k = 0 := fun k ↦
    ⟨fun h ↦ by simpa [g'] using congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) h, fun h ↦ by ext i; fin_cases i <;> simp [g', h]⟩
  have hsub : ∀ a b : ℕ, a ≤ b → (g b, g' b) - (g a, g' a) = (g (b - a), g' (b - a)) := by
    intro a b hab
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [g, g', Nat.cast_sub hab]
  have hpure : ∀ᵐ ω ∂P, IsPureJumpPath (fun t ↦ g (N t ω)) ∧ IsPureJumpPath fun t ↦ g' (N t ω) := by
    filter_upwards [hN.pureJump_ae] with ω hω
    exact ⟨Kallenberg.Internal.JumpProcess.isPureJumpPath_comp_of_isPureJumpPath hω, Kallenberg.Internal.JumpProcess.isPureJumpPath_comp_of_isPureJumpPath hω⟩
  refine ⟨Ω, mΩ, P, N, fun t ω ↦ g (N t ω), fun t ω ↦ g' (N t ω), hP, hN, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun t ↦ (measurable_of_countable g).comp (hN.measurable t), fun t ↦ (measurable_of_countable g').comp (hN.measurable t),
    hasIndepIncrements_comp hN (fun k ↦ (g k, g' k)) hsub, hpure.mono fun ω h ↦ Kallenberg.Internal.LevyProcesses.isCadlag_of_isPureJumpPath h.1,
    hpure.mono fun ω h ↦ h.2, hN.zero_ae.mono fun ω h ↦ (hg0 _).2 h, hN.zero_ae.mono fun ω h ↦ (hg0' _).2 h,
    fun t ↦ ⟨ae_pathJump_comp_eq_zero hN g t, ae_pathJump_comp_eq_zero hN g' t⟩, ?_, fun hind ↦ ?_⟩
  · filter_upwards [hpure] with ω hω t
    have h1 : pathJump (fun s ↦ g (N s ω)) t 1 = 0 := by
      rw [Kallenberg.Internal.LevyProcesses.pathJump_apply_coord (Kallenberg.Internal.LevyProcesses.isCadlag_of_isPureJumpPath hω.1)]
      exact Kallenberg.Internal.LevyProcesses.pathJump_const 0 t
    have h2 : pathJump (fun s ↦ g' (N s ω)) t 0 = 0 := by
      rw [Kallenberg.Internal.LevyProcesses.pathJump_apply_coord (Kallenberg.Internal.LevyProcesses.isCadlag_of_isPureJumpPath hω.2)]
      exact Kallenberg.Internal.LevyProcesses.pathJump_const 0 t
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact mul_eq_zero_of_right _ h2
      · exact mul_eq_zero_of_left h1 _
    · rw [PiLp.inner_apply, Fin.sum_univ_two, h1, h2, inner_zero_right, inner_zero_left, add_zero]
  · have heval : IndepFun (fun ω ↦ g (N 1 ω)) (fun ω ↦ g' (N 1 ω)) P :=
      hind.comp (measurable_pi_apply (1 : ℝ≥0)) (measurable_pi_apply (1 : ℝ≥0))
    have hmul := heval.measure_inter_preimage_eq_mul {0} {0} (measurableSet_singleton 0) (measurableSet_singleton 0)
    have hs : (fun ω ↦ g (N 1 ω)) ⁻¹' {0} = {ω | N 1 ω = 0} := by
      ext ω
      exact hg0 _
    have hs' : (fun ω ↦ g' (N 1 ω)) ⁻¹' {0} = {ω | N 1 ω = 0} := by
      ext ω
      exact hg0' _
    have hp : P {ω | N 1 ω = 0} = ENNReal.ofReal (Real.exp (-1)) := by
      have hlaw := hN.hasLaw_increment 0 1
      have h1 : P {ω | N 1 ω = 0} = P ((fun ω ↦ N (0 + 1) ω - N 0 ω) ⁻¹' {0}) := by
        refine measure_congr ?_
        filter_upwards [hN.zero_ae] with ω hω
        refine propext ?_
        change N 1 ω = 0 ↔ N (0 + 1) ω - N 0 ω = 0
        rw [hω, zero_add, Nat.sub_zero]
      rw [h1, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0), hlaw.map_eq, poissonMeasure_singleton]
      simp
    rw [hs, hs', Set.inter_self, hp, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _)
      (by positivity)] at hmul
    have h1 : Real.exp (-1) < 1 := (Real.exp_lt_exp.2 (by norm_num)).trans_eq Real.exp_zero
    nlinarith [Real.exp_pos (-1)]

end Orthogonal

/-! ### 16.17: approximation of random walks -/

section Walks

/-- There is no convergence in probability if the distance is almost surely at least `ε > 0` for
every index. -/
lemma not_tendstoInMeasure_of_forall_ae_le {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [EDist E]
    {f : ℕ → Ω → E} {g : Ω → E} {ε : ℝ≥0∞} (hε : 0 < ε) (h : ∀ n, ∀ᵐ ω ∂P, ε ≤ edist (f n ω) (g ω)) :
    ¬ TendstoInMeasure P f atTop g := by
  intro H
  have h1 : ∀ n, P {ω | ε ≤ edist (f n ω) (g ω)} = 1 := fun n ↦
    (measure_congr (eventuallyEqSet_univ.2 (h n))).trans measure_univ
  have H1 := H ε hε
  simp_rw [h1] at H1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds H1)

/-- If the copies are almost surely equal to `w` at time `t`, where the limit process is `v ≠ w`,
then neither the values at `t` nor the suprema up to `t` converge. -/
lemma not_tendstoInMeasure_of_forall_ae_eq {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] {W : ℕ → ℝ≥0 → Ω → E} {X : ℝ≥0 → Ω → E} {t : ℝ≥0} {v w : E} (hvw : w ≠ v)
    (hW : ∀ n, ∀ᵐ ω ∂P, W n t ω = w) (hX : ∀ ω, X t ω = v) :
    ¬ TendstoInMeasure P (fun n ↦ W n t) atTop (fun ω ↦ X t ω) ∧
      ¬ TendstoInMeasure P (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s ω) t ω) atTop fun _ ↦ 0 := by
  have hpos : 0 < edist w v := edist_pos.2 hvw
  refine ⟨not_tendstoInMeasure_of_forall_ae_le hpos fun n ↦ ?_, not_tendstoInMeasure_of_forall_ae_le hpos fun n ↦ ?_⟩
  · filter_upwards [hW n] with ω hω
    rw [hω, hX]
  · filter_upwards [hW n] with ω hω
    rw [ENNReal.edist_zero_right, runningSup]
    refine le_iSup₂_of_le t le_rfl ?_
    rw [hω, hX, edist_eq_enorm_sub]

/-- A deterministic process has independent increments. -/
lemma hasIndepIncrements_deterministic {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] (x : ℝ≥0 → E) : HasIndepIncrements (fun t (_ : Ω) ↦ x t) P :=
  fun n t _ ↦ Kallenberg.Internal.LevyProcesses.iIndepFun_of_const (P := P) fun i : Fin n ↦ x (t i.succ) - x (t i.castSucc)

/-- A deterministic walk with constant steps is a random walk. -/
lemma isRandomWalk_deterministic {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [MeasurableSpace E] {x : ℕ → E} {v : E} (h0 : x 0 = 0) (hx : ∀ n, x (n + 1) - x n = v) :
    IsRandomWalk (fun n (_ : Ω) ↦ x n) P where
  zero_ae := by simp [h0]
  iIndepFun_step := Kallenberg.Internal.LevyProcesses.iIndepFun_of_const (P := P) fun n ↦ x (n + 1) - x n
  identDistrib_step n := by
    have h1 : x 1 - x 0 = v := hx 0
    rw [show (fun _ : Ω ↦ x 1 - x 0) = fun _ ↦ v from funext fun _ ↦ h1, show (fun _ : Ω ↦ x (n + 1) - x n) = fun _ ↦ v from funext fun _ ↦ hx n]
    exact IdentDistrib.refl aemeasurable_const

/-- A space that maps to a probability space by a measure preserving map is a probability space. -/
lemma isProbabilityMeasure_of_measurePreserving {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) : IsProbabilityMeasure P' :=
  ⟨by rw [← Set.preimage_univ (f := π), hπ.measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]⟩

/-- There is an additive function on the line with values `0` at `1` and `1` at `√2`. -/
lemma exists_ratLinear_one_eq_zero_sqrt_two_eq_one : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 0 ∧ f √2 = 1 := by
  have hmem : √2 ∉ Submodule.span ℚ {(1 : ℝ)} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, by rw [← hq, Rat.smul_def, mul_one]⟩
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hmem
  refine ⟨(f √2)⁻¹ • f, ?_, ?_⟩
  · have h1 : f 1 = 0 := hker (Submodule.mem_span_singleton_self 1)
    simp [h1]
  · simp [hf]

theorem exists_hasStationaryIncrements_not_tendstoInMeasure_runningSup_comp_poissonCounting :
    ∃ (a : ℝ≥0 → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (S : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (N : ℝ≥0 → Ω → ℕ),
      (∀ s t, a (s + t) = a s + a t) ∧ a 1 = 0 ∧ a (NNReal.sqrt 2) = 1 ∧ (∀ t ω, X t ω = EuclideanSpace.single 0 (a t)) ∧
        (∀ n j ω, S n j ω = 0) ∧ (∀ ω, X 0 ω = 0) ∧ HasStationaryIncrements X P ∧ HasIndepIncrements X P ∧
          ¬ IsContinuousInProbability X P ∧ (∀ n, IsRandomWalk (S n) P) ∧ TendstoInDistribution (fun n ↦ S n n) atTop (X 1) (fun _ ↦ P) P ∧
            IsPoissonCounting N 1 P ∧ IndepFun (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) (fun ω t ↦ N t ω) P ∧
              ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
                (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 1)), MeasurePreserving π P' P →
                  (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ S n (N (n * t) ω) ω) P' P) →
                    ∃ t, ¬ TendstoInMeasure P' (fun n ↦ W n t) atTop (fun ω ↦ X t (π ω)) ∧
                      ¬ TendstoInMeasure P' (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s (π ω)) t ω) atTop fun _ ↦ 0 := by
  obtain ⟨Ω, mΩ, P, N, hP, hN⟩ := Kallenberg.Internal.Feller.exists_isPoissonCounting_type 1
  obtain ⟨f, hf1, hf2⟩ := exists_ratLinear_one_eq_zero_sqrt_two_eq_one
  let a : ℝ≥0 → ℝ := fun t ↦ (f (t : ℝ) : ℝ)
  have hadd : ∀ s t, a (s + t) = a s + a t := fun s t ↦ by simp [a]
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a 1 = 0 := by simp [a, hf1]
  have ha2 : a (NNReal.sqrt 2) = 1 := by simp [a, hf2]
  have haq : ∀ q : ℚ, a (Real.toNNReal q) = 0 := by
    intro q
    rcases le_total (0 : ℝ) q with hq | hq
    · have hq1 : (q : ℝ) = q • (1 : ℝ) := by rw [Rat.smul_def, mul_one]
      simp only [a]
      rw [Real.coe_toNNReal _ hq, hq1, map_smul, hf1, smul_zero, Rat.cast_zero]
    · rw [Real.toNNReal_of_nonpos hq, ha0]
  have hne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ EuclideanSpace.single 0 (a (NNReal.sqrt 2)) := by
    intro h
    have h' := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    simp [ha2] at h'
  refine ⟨a, Ω, mΩ, P, hP, fun t _ ↦ EuclideanSpace.single 0 (a t), fun _ _ _ ↦ 0, N, hadd, ha1, ha2, fun _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ ↦ by simp [ha0], ?_, hasIndepIncrements_deterministic _, ?_,
    fun _ ↦ isRandomWalk_deterministic (v := 0) rfl fun _ ↦ sub_self _, ?_, hN, indepFun_const_left _ _, ?_⟩
  · intro s t h
    have hconst (r : ℝ≥0) : (EuclideanSpace.single 0 (a (r + h)) : EuclideanSpace ℝ (Fin 1)) - EuclideanSpace.single 0 (a r) =
        EuclideanSpace.single 0 (a h) := by
      rw [hadd, ← PiLp.single_sub]
      simp
    simp only [hconst]
    exact IdentDistrib.refl aemeasurable_const
  · intro hcont
    obtain ⟨q, -, -, hq⟩ := Real.exists_seq_rat_strictMono_tendsto √2
    have hlim : Tendsto (fun n ↦ Real.toNNReal (q n)) atTop (𝓝 (NNReal.sqrt 2)) := by
      have h := (continuous_real_toNNReal.tendsto √2).comp hq
      have h2 : Real.toNNReal √2 = NNReal.sqrt 2 := by
        apply NNReal.eq
        simp
      rwa [h2] at h
    have hseq : TendstoInMeasure P (fun n (_ : Ω) ↦ (EuclideanSpace.single 0 (a (Real.toNNReal (q n))) : EuclideanSpace ℝ (Fin 1)))
        atTop (fun _ ↦ EuclideanSpace.single 0 (a (NNReal.sqrt 2))) := fun ε hε ↦ (hcont (NNReal.sqrt 2) ε hε).comp hlim
    refine not_tendstoInMeasure_of_forall_ae_le (edist_pos.2 hne) (fun n ↦ ae_of_all _ fun _ ↦ ?_) hseq
    simp [haq]
  · refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, ?_⟩
    have hs : (EuclideanSpace.single 0 (a 1) : EuclideanSpace ℝ (Fin 1)) = 0 := by simp [ha1]
    simp only [hs]
    exact tendsto_const_nhds
  · intro Ω' mΩ' P' π W hπ hW
    have := isProbabilityMeasure_of_measurePreserving hπ
    refine ⟨NNReal.sqrt 2, not_tendstoInMeasure_of_forall_ae_eq (X := fun t _ ↦ EuclideanSpace.single 0 (a t)) hne (fun n ↦ ?_) fun _ ↦ rfl⟩
    have hid := (hW n).comp (measurable_pi_apply (NNReal.sqrt 2))
    exact hid.symm.ae_snd (p := fun x : EuclideanSpace ℝ (Fin 1) ↦ x = 0) (measurableSet_singleton 0) (ae_of_all _ fun _ ↦ rfl)

theorem exists_isContinuousInProbability_not_tendstoInMeasure_runningSup_comp_poissonCounting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
      (S : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (N : ℝ≥0 → Ω → ℕ), (∀ t ω, X t ω = EuclideanSpace.single 0 1) ∧
        (∀ n j ω, S n j ω = EuclideanSpace.single 0 ((j : ℝ) / n)) ∧ HasStationaryIncrements X P ∧ HasIndepIncrements X P ∧
          IsContinuousInProbability X P ∧ (∀ ω, IsCadlag fun t ↦ X t ω) ∧ (∀ n, IsRandomWalk (S n) P) ∧
            TendstoInDistribution (fun n ↦ S n n) atTop (X 1) (fun _ ↦ P) P ∧
              IsPoissonCounting N 1 P ∧ IndepFun (fun ω (p : ℕ × ℕ) ↦ S p.1 p.2 ω) (fun ω t ↦ N t ω) P ∧
                ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
                  (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 1)), MeasurePreserving π P' P →
                    (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ S n (N (n * t) ω) ω) P' P) →
                      ∃ t, ¬ TendstoInMeasure P' (fun n ↦ W n t) atTop (fun ω ↦ X t (π ω)) ∧
                        ¬ TendstoInMeasure P' (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s (π ω)) t ω) atTop fun _ ↦ 0 := by
  obtain ⟨Ω, mΩ, P, N, hP, hN⟩ := Kallenberg.Internal.Feller.exists_isPoissonCounting_type 1
  have hne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ EuclideanSpace.single 0 1 := by
    intro h
    have h' := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    simp at h'
  refine ⟨Ω, mΩ, P, hP, fun _ _ ↦ EuclideanSpace.single 0 1, fun n j _ ↦ EuclideanSpace.single 0 ((j : ℝ) / n), N, fun _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ IdentDistrib.refl aemeasurable_const, hasIndepIncrements_deterministic _, ?_, fun _ ↦ IsCadlag.const,
    fun n ↦ isRandomWalk_deterministic (x := fun j ↦ EuclideanSpace.single 0 ((j : ℝ) / n)) (v := EuclideanSpace.single 0 (1 / (n : ℝ)))
      (by simp) fun j ↦ ?_, ?_, hN, indepFun_const_left _ _, ?_⟩
  · intro t ε hε
    simp [hε.not_ge]
  · rw [← PiLp.single_sub]
    congr 1
    push_cast
    ring
  · refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [div_self hnR]
    rfl
  · intro Ω' mΩ' P' π W hπ hW
    have := isProbabilityMeasure_of_measurePreserving hπ
    refine ⟨0, not_tendstoInMeasure_of_forall_ae_eq (X := fun _ _ ↦ EuclideanSpace.single 0 1) hne (fun n ↦ ?_) fun _ ↦ rfl⟩
    have hid := (hW n).comp (measurable_pi_apply (0 : ℝ≥0))
    refine hid.symm.ae_snd (p := fun x : EuclideanSpace ℝ (Fin 1) ↦ x = 0) (measurableSet_singleton 0) ?_
    filter_upwards [hN.zero_ae] with ω hω
    simp [hω]

end Walks

/-! ### 30.14: convolution powers -/

section Lattice

/-- The uniform law on `{0, 1, √2}` is non-lattice, for closed subgroups. -/
lemma isNonLattice_zero_one_sqrt_two {μ : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure μ]
    (hμ : μ = (3⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac (EuclideanSpace.single 0 1) + Measure.dirac (EuclideanSpace.single 0 √2))) :
    IsNonLattice μ := by
  intro K hK hKtop a
  refine lt_of_le_of_ne prob_le_one fun hfull ↦ hKtop ?_
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x - a ∈ K} := hK.measurableSet.preimage (measurable_id.sub measurable_const)
  have hcompl : μ {x : EuclideanSpace ℝ (Fin 1) | x - a ∈ K}ᶜ = 0 := (prob_compl_eq_zero_iff hmeas).2 hfull
  rw [hμ] at hcompl
  simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hmeas.compl, smul_eq_mul, mul_eq_zero, add_eq_zero,
    ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, Set.indicator_apply_eq_zero, Set.mem_compl_iff, Set.mem_ofPred_eq, Pi.one_apply,
    one_ne_zero, imp_false, not_not, zero_sub] at hcompl
  obtain ⟨⟨h0, h1⟩, h2⟩ := hcompl
  have ha : a ∈ K := by simpa using K.neg_mem h0
  have h1' : EuclideanSpace.single 0 1 ∈ K := by simpa using K.add_mem h1 ha
  have h2' : EuclideanSpace.single 0 √2 ∈ K := by simpa using K.add_mem h2 ha
  let e : ℝ →+ EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun r ↦ EuclideanSpace.single 0 r, map_zero' := by simp, map_add' := fun r s ↦ by ext i; fin_cases i; simp }
  have he : Continuous e := by
    have h : (e : ℝ → EuclideanSpace ℝ (Fin 1)) = fun r ↦ r • EuclideanSpace.single 0 1 := by
      funext r
      ext i
      fin_cases i
      simp [e]
    rw [h]
    fun_prop
  have hle : AddSubgroup.closure {√2, 1} ≤ K.comap e := by
    rw [AddSubgroup.closure_le]
    rintro x (rfl | rfl)
    · exact h2'
    · exact h1'
  have hdense : Dense (AddSubgroup.closure {√2, 1} : Set ℝ) := dense_addSubgroupClosure_pair_iff.2 (by simpa using irrational_sqrt_two)
  rw [AddSubgroup.eq_top_iff']
  intro x
  have hx : x 0 ∈ K.comap e := closure_minimal hle (hK.preimage he) (hdense (x 0))
  have hxe : e (x 0) = x := by
    ext i
    fin_cases i
    simp [e]
  rw [← hxe]
  exact hx

theorem exists_support_subset_addSubgroup_and_isWeaklyAsymptoticallyInvariant_convPower :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (H : AddSubgroup (EuclideanSpace ℝ (Fin 1))),
      μ = (3⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac (EuclideanSpace.single 0 1) + Measure.dirac (EuclideanSpace.single 0 √2)) ∧
        H = AddSubgroup.closure {EuclideanSpace.single 0 1, EuclideanSpace.single 0 √2} ∧ IsProbabilityMeasure μ ∧ H ≠ ⊤ ∧
          μ H = 1 ∧ μ.support ⊆ H ∧ Measure.IsWeaklyAsymptoticallyInvariant volume (fun n : ℕ ↦ μ.convPower n) atTop := by
  have hprob : IsProbabilityMeasure ((3⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac (EuclideanSpace.single 0 1) +
      Measure.dirac (EuclideanSpace.single 0 √2)) : Measure (EuclideanSpace ℝ (Fin 1))) := by
    constructor
    simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, two_add_one_eq_three, ENNReal.inv_mul_cancel (by simp) (by simp)]
  have hfin : ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 √2} : Set (EuclideanSpace ℝ (Fin 1))).Finite := by simp
  have hsub : ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 √2} : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      (AddSubgroup.closure {EuclideanSpace.single 0 1, EuclideanSpace.single 0 √2} : AddSubgroup (EuclideanSpace ℝ (Fin 1))) := by
    rintro x (rfl | rfl | rfl)
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure (by simp)
    · exact AddSubgroup.subset_closure (by simp)
  have hae : ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 √2} : Set (EuclideanSpace ℝ (Fin 1))) ∈
      ae ((3⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac (EuclideanSpace.single 0 1) + Measure.dirac (EuclideanSpace.single 0 √2))) := by
    rw [mem_ae_iff]
    simp [Measure.dirac_apply' _ hfin.measurableSet.compl]
  refine ⟨_, _, rfl, rfl, hprob, ?_, le_antisymm prob_le_one ?_, (Measure.support_subset_of_isClosed hfin.isClosed hae).trans hsub,
    (Kallenberg.isWeaklyAsymptoticallyInvariant_convPower_iff_isNonLattice _).2 (isNonLattice_zero_one_sqrt_two rfl)⟩
  · intro htop
    have hsurj : Function.Surjective fun p : ℤ × ℤ ↦ (p.1 : ℝ) + p.2 * √2 := by
      intro r
      have hr : (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 1)) ∈
          AddSubgroup.closure {EuclideanSpace.single 0 1, EuclideanSpace.single 0 √2} := htop ▸ AddSubgroup.mem_top _
      obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.1 hr
      exact ⟨(m, n), by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hmn⟩
    exact not_countable (α := ℝ) hsurj.countable
  · exact ((prob_compl_eq_zero_iff hfin.measurableSet).1 (mem_ae_iff.1 hae)).ge.trans (measure_mono hsub)

end Lattice

end Kallenberg.Internal.Counterexamples.IncrementArray

