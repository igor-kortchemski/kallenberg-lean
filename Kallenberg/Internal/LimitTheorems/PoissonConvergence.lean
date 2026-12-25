/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.EMetricSpace.Weak
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Kallenberg.LimitTheorems.CharacteristicFunctions

/-! # Auxiliary results ([kallenberg2021], 6.6, 6.7, 6.8)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.NullArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open _root_.BoundedContinuousFunction
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-- A finite product of complementary probabilities controls their sum. -/
lemma prod_one_sub_mul_one_add_sum_le_one {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1) :
    (∏ i ∈ s, (1 - p i)) * (1 + ∑ i ∈ s, p i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h0 := hp a (Finset.mem_insert_self _ _)
    have h1 := hp1 a (Finset.mem_insert_self _ _)
    have hs0 : 0 ≤ ∑ i ∈ s, p i := Finset.sum_nonneg fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hprod0 : 0 ≤ ∏ i ∈ s, (1 - p i) :=
      Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hp1 i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hp1 i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      _ ≤ (∏ i ∈ s, (1 - p i)) * (1 + ∑ i ∈ s, p i) := by
        nlinarith [mul_nonneg h0 hs0, mul_nonneg hprod0 (sq_nonneg (p a)),
          mul_nonneg hprod0 (mul_nonneg h0 hs0)]
      _ ≤ 1 := hih

/-- For independent events with a small union, the sum of their probabilities is at most
twice the probability of the union. This also covers infinite countable families. -/
lemma iIndepSet.tsum_le_two_mul_measure_iUnion {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P] {s : ι → Set Ω}
    (hind : iIndepSet s P) (hs : ∀ i, MeasurableSet (s i))
    (hsmall : P (⋃ i, s i) ≤ (2 : ℝ≥0∞)⁻¹) :
    ∑' i, P (s i) ≤ 2 * P (⋃ i, s i) := by
  classical
  apply ENNReal.summable.tsum_le_of_sum_le
  intro t
  have hprod : P.real (⋂ i ∈ t, (s i)ᶜ) = ∏ i ∈ t, (1 - P.real (s i)) := by
    have h := (iIndepSet_iff _ _).mp hind t (f := fun i ↦ (s i)ᶜ)
      (fun i _ ↦ (MeasurableSpace.measurableSet_generateFrom (by simp)).compl)
    simp only [measureReal_def, h, ENNReal.toReal_prod]
    congr 1
    ext i
    simpa only [measureReal_def] using probReal_compl_eq_one_sub (μ := P) (hs i)
  have hbound := prod_one_sub_mul_one_add_sum_le_one t (fun i ↦ P.real (s i))
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)
  have hsub : (⋃ i, s i)ᶜ ⊆ ⋂ i ∈ t, (s i)ᶜ := by
    intro ω hω
    simpa only [Set.mem_iInter, Set.mem_compl_iff] using
      (fun i (_ : i ∈ t) hmem ↦ hω (Set.mem_iUnion.mpr ⟨i, hmem⟩))
  have hmono := measureReal_mono (μ := P) hsub
  rw [measureReal_compl (MeasurableSet.iUnion hs), probReal_univ, hprod] at hmono
  have hsum0 : 0 ≤ ∑ i ∈ t, P.real (s i) := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hhalf : P.real (⋃ i, s i) ≤ 1 / 2 := by
    have := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞) hsmall
    simpa [measureReal_def] using this
  have hsum : ∑ i ∈ t, P.real (s i) ≤ 2 * P.real (⋃ i, s i) := by
    have := mul_le_mul_of_nonneg_right hmono (by linarith : 0 ≤ 1 + ∑ i ∈ t, P.real (s i))
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - P.real (⋃ i, s i)) hsum0]
  apply (ENNReal.toReal_le_toReal (by simp) (by finiteness)).mp
  simpa only [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ENNReal.toReal_mul,
    ENNReal.toReal_ofNat, measureReal_def] using hsum

/-- For independent rows of events, vanishing union probabilities are equivalent to
vanishing sums of probabilities. -/
lemma tendsto_tsum_measure_iff_tendsto_measure_iUnion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {s : (n : ℕ) → ι n → Set Ω} (hs : ∀ n i, MeasurableSet (s n i))
    (hind : ∀ n, iIndepSet (s n) P) :
    Tendsto (fun n ↦ ∑' i, P (s n i)) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ P (⋃ i, s n i)) atTop (𝓝 0) := by
  constructor
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ bot_le) (fun n ↦ measure_iUnion_le _)
  · intro h
    have hb : ∀ᶠ n in atTop, P (⋃ i, s n i) ≤ (2 : ℝ≥0∞)⁻¹ :=
      (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 2⁻¹))).mono
        (fun _ hn ↦ hn.le)
    have ht : Tendsto (fun n ↦ 2 * P (⋃ i, s n i)) atTop (𝓝 0) := by
      simpa only [two_mul, zero_add] using h.add h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ ↦ bot_le)
      (hb.mono fun n hn ↦ (hind n).tsum_le_two_mul_measure_iUnion (hs n) hn)

end ProbabilityTheory

namespace ProbabilityTheory

/-- Powers in the unit interval are integrable for a natural-valued random variable. -/
lemma integrable_pow_nat_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Integrable (fun ω ↦ s ^ X ω) P :=
  (integrable_const (1 : ℝ)).mono'
    ((measurable_of_countable (fun k : ℕ ↦ s ^ k)).comp hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg hs0 _)]
      exact pow_le_one₀ hs0 hs1)

/-- A generating-function deficit of a natural-valued variable is bounded by its mean
truncated at one, in the extended nonnegative real sense. -/
lemma ofReal_nat_pgf_deficit_le_lintegral_min {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ENNReal.ofReal (1 - ∫ ω, s ^ X ω ∂P) ≤ ∫⁻ ω, min ‖(X ω : ℝ)‖ₑ 1 ∂P := by
  have hint := integrable_pow_nat_rv (P := P) hX hs0 hs1
  have hd : Integrable (fun ω ↦ 1 - s ^ X ω) P := (integrable_const (1 : ℝ)).sub hint
  have he : 1 - (∫ ω, s ^ X ω ∂P) = ∫ ω, (1 - s ^ X ω) ∂P := by
    rw [integral_sub (integrable_const (1 : ℝ)) hint]
    simp
  rw [he, ofReal_integral_eq_lintegral_ofReal hd
    (Eventually.of_forall fun ω ↦ sub_nonneg.mpr (pow_le_one₀ hs0 hs1))]
  apply lintegral_mono
  intro ω
  change ENNReal.ofReal (1 - s ^ X ω) ≤ min ‖(X ω : ℝ)‖ₑ 1
  by_cases hz : X ω = 0
  · simp [hz]
  · have hx : (1 : ℝ≥0∞) ≤ (X ω : ℝ≥0∞) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    rw [Real.enorm_natCast, min_eq_right hx]
    exact (ENNReal.ofReal_le_ofReal (sub_le_self _ (pow_nonneg hs0 _))).trans_eq
      ENNReal.ofReal_one

/-- Bounds on a natural-valued variable's generating-function deficit, isolating its
unit mass and its tail above one. The last bound compares the tests at `s` and `s²`. -/
lemma nat_pgf_deficit_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * P.real {ω | X ω = 1} ≤ 1 - ∫ ω, s ^ X ω ∂P ∧
    1 - (∫ ω, s ^ X ω ∂P) ≤ (1 - s) * P.real {ω | X ω = 1} + P.real {ω | 1 < X ω} ∧
    s * (1 - s) ^ 2 * P.real {ω | 1 < X ω} + (1 - ∫ ω, (s ^ 2) ^ X ω ∂P) ≤
      (1 + s) * (1 - ∫ ω, s ^ X ω ∂P) := by
  classical
  let A : Set Ω := {ω | X ω = 1}
  let B : Set Ω := {ω | 1 < X ω}
  have hA : MeasurableSet A := measurableSet_eq_fun hX measurable_const
  have hB : MeasurableSet B := measurableSet_lt measurable_const hX
  have hIA : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) P := (integrable_const _).indicator hA
  have hIB : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) P := (integrable_const _).indicator hB
  have hpow := integrable_pow_nat_rv (P := P) hX hs0 hs1
  have hpow2 := integrable_pow_nat_rv (P := P) hX (sq_nonneg s) (pow_le_one₀ hs0 hs1 (n := 2))
  have hD : Integrable (fun ω ↦ 1 - s ^ X ω) P := (integrable_const (1 : ℝ)).sub hpow
  have hD2 : Integrable (fun ω ↦ 1 - (s ^ 2) ^ X ω) P := (integrable_const (1 : ℝ)).sub hpow2
  have hpoint (ω : Ω) :
      (1 - s) * A.indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 - s ^ X ω ∧
      1 - s ^ X ω ≤ (1 - s) * A.indicator (fun _ ↦ (1 : ℝ)) ω +
        B.indicator (fun _ ↦ (1 : ℝ)) ω ∧
      s * (1 - s) ^ 2 * B.indicator (fun _ ↦ (1 : ℝ)) ω + (1 - (s ^ 2) ^ X ω) ≤
        (1 + s) * (1 - s ^ X ω) := by
    by_cases h0 : X ω = 0
    · simp [A, B, h0]
    by_cases h1 : X ω = 1
    · simp [A, B, h1]
      nlinarith
    have h2 : 2 ≤ X ω := by omega
    have hu : s ^ X ω ≤ s ^ 2 := pow_le_pow_of_le_one hs0 hs1 h2
    have hu0 : 0 ≤ s ^ X ω := pow_nonneg hs0 _
    have hs2 : s ^ 2 ≤ s := by nlinarith
    have hm : s * (1 - s) ^ 2 ≤ (1 - s ^ X ω) * (s - s ^ X ω) := by
      have := mul_le_mul (show 1 - s ≤ 1 - s ^ X ω by linarith)
        (show s * (1 - s) ≤ s - s ^ X ω by nlinarith) (by positivity : 0 ≤ s * (1 - s))
        (by linarith : 0 ≤ 1 - s ^ X ω)
      nlinarith
    have hpoweq : (s ^ 2) ^ X ω = (s ^ X ω) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    simp only [Set.indicator_of_notMem (show ω ∉ A from h1),
      Set.indicator_of_mem (show ω ∈ B from (by change 1 < X ω; omega)),
      mul_zero, mul_one, zero_add, hpoweq]
    exact ⟨by linarith, by linarith, by nlinarith⟩
  have h1 := integral_mono (hIA.const_mul (1 - s)) hD (fun ω ↦ (hpoint ω).1)
  have h2 := integral_mono hD ((hIA.const_mul (1 - s)).add hIB) (fun ω ↦ (hpoint ω).2.1)
  have h3 := integral_mono ((hIB.const_mul (s * (1 - s) ^ 2)).add hD2)
    (hD.const_mul (1 + s)) (fun ω ↦ (hpoint ω).2.2)
  simp only [Pi.add_apply] at h1 h2 h3
  simp only [integral_add (hIA.const_mul (1 - s)) hIB,
    integral_add (hIB.const_mul (s * (1 - s) ^ 2)) hD2,
    integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hpow,
    integral_sub (integrable_const (1 : ℝ)) hpow2,
    integral_indicator_const _ hA, integral_indicator_const _ hB, integral_const,
    probReal_univ, smul_eq_mul, mul_one] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Extended-valued bounds on generating-function deficits. -/
lemma nat_pgf_deficit_ennreal_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ENNReal.ofReal (1 - s) * P {ω | X ω = 1} ≤ ENNReal.ofReal (1 - ∫ ω, s ^ X ω ∂P) ∧
    ENNReal.ofReal (1 - ∫ ω, s ^ X ω ∂P) ≤
      ENNReal.ofReal (1 - s) * P {ω | X ω = 1} + P {ω | 1 < X ω} ∧
    ENNReal.ofReal (s * (1 - s) ^ 2) * P {ω | 1 < X ω} +
        ENNReal.ofReal (1 - ∫ ω, (s ^ 2) ^ X ω ∂P) ≤
      ENNReal.ofReal (1 + s) * ENNReal.ofReal (1 - ∫ ω, s ^ X ω ∂P) := by
  have h := nat_pgf_deficit_bounds (P := P) hX hs0 hs1
  have hsq := nat_pgf_deficit_bounds (P := P) hX (sq_nonneg s) (pow_le_one₀ hs0 hs1 (n := 2))
  have hd2 : 0 ≤ 1 - ∫ ω, (s ^ 2) ^ X ω ∂P :=
    (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hs0 hs1)) measureReal_nonneg).trans hsq.1
  have hreal (A : Set Ω) : ENNReal.ofReal (P.real A) = P A :=
    ofReal_measureReal (measure_ne_top P A)
  constructor
  · simpa only [ENNReal.ofReal_mul (sub_nonneg.mpr hs1), hreal] using
      ENNReal.ofReal_le_ofReal h.1
  constructor
  · simpa only [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hs1) measureReal_nonneg)
        measureReal_nonneg, ENNReal.ofReal_mul (sub_nonneg.mpr hs1), hreal] using
      ENNReal.ofReal_le_ofReal h.2.1
  · simpa only [ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg hs0 (sq_nonneg _)) measureReal_nonneg) hd2,
      ENNReal.ofReal_mul (mul_nonneg hs0 (sq_nonneg _)),
      ENNReal.ofReal_mul (show 0 ≤ 1 + s by linarith), hreal] using
      ENNReal.ofReal_le_ofReal h.2.2

/-- The same generating-function bounds after summing an arbitrary row. -/
lemma tsum_nat_pgf_deficit_bounds {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℕ} (hX : ∀ i, Measurable (X i)) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ENNReal.ofReal (1 - s) * (∑' i, P {ω | X i ω = 1}) ≤
      (∑' i, ENNReal.ofReal (1 - ∫ ω, s ^ X i ω ∂P)) ∧
    (∑' i, ENNReal.ofReal (1 - ∫ ω, s ^ X i ω ∂P)) ≤
      ENNReal.ofReal (1 - s) * (∑' i, P {ω | X i ω = 1}) + (∑' i, P {ω | 1 < X i ω}) ∧
    ENNReal.ofReal (s * (1 - s) ^ 2) * (∑' i, P {ω | 1 < X i ω}) +
        (∑' i, ENNReal.ofReal (1 - ∫ ω, (s ^ 2) ^ X i ω ∂P)) ≤
      ENNReal.ofReal (1 + s) * (∑' i, ENNReal.ofReal (1 - ∫ ω, s ^ X i ω ∂P)) := by
  have h := fun i ↦ nat_pgf_deficit_ennreal_bounds (P := P) (hX i) hs0 hs1
  constructor
  · simpa only [ENNReal.tsum_mul_left] using ENNReal.tsum_le_tsum (fun i ↦ (h i).1)
  constructor
  · simpa only [ENNReal.tsum_add, ENNReal.tsum_mul_left] using
      ENNReal.tsum_le_tsum (fun i ↦ (h i).2.1)
  · simpa only [ENNReal.tsum_add, ENNReal.tsum_mul_left] using
      ENNReal.tsum_le_tsum (fun i ↦ (h i).2.2)

end ProbabilityTheory

namespace MeasureTheory.ProbabilityMeasure

/-- On a compact Polish space, the moments of an injective bounded continuous real function
determine weak convergence. -/
lemma tendsto_iff_integral_pow_of_injective {E α : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [PolishSpace E] [BorelSpace E] [CompactSpace E]
    (f : E →ᵇ ℝ) (hf : Function.Injective f) {μ : α → ProbabilityMeasure E}
    {ν : ProbabilityMeasure E} {l : Filter α} :
    Tendsto μ l (𝓝 ν) ↔ ∀ k : ℕ,
      Tendsto (fun n ↦ ∫ x, f x ^ k ∂(μ n : Measure E)) l
        (𝓝 (∫ x, f x ^ k ∂(ν : Measure E))) := by
  constructor
  · intro h k
    exact (tendsto_iff_forall_integral_tendsto.mp h) (f ^ k)
  · intro h
    let M := Submonoid.powers f
    let A : StarSubalgebra ℝ (E →ᵇ ℝ) :=
      { toSubalgebra := Algebra.adjoin ℝ (M : Set (E →ᵇ ℝ))
        star_mem' := by
          intro g hg
          have hstar : star g = g := by ext x; simp
          rwa [hstar] }
    have hsep : (A.map (toContinuousMapStarₐ ℝ)).SeparatesPoints := by
      intro x y hxy
      use f
      simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
        SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
      exact ⟨⟨f, Algebra.subset_adjoin (Submonoid.mem_powers f), rfl⟩, fun he ↦ hxy (hf he)⟩
    apply tendsto_of_tight_of_separatesPoints ℝ IsTightMeasureSet.of_compactSpace hsep
    intro g hg
    change g ∈ Algebra.adjoin ℝ (M : Set (E →ᵇ ℝ)) at hg
    have hg' : g ∈ Submodule.span ℝ (M : Set (E →ᵇ ℝ)) := by
      rw [← M.closure_eq, ← Algebra.adjoin_eq_span]
      exact hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hg
      exact h k
    | zero => simpa using (tendsto_const_nhds : Tendsto (fun _ : α ↦ (0 : ℝ)) l (𝓝 0))
    | add g q _ _ hg hq =>
      simpa only [coe_add, Pi.add_apply, integral_add (g.integrable _) (q.integrable _)]
        using hg.add hq
    | smul c g _ hg =>
      simpa only [coe_smul, Pi.smul_apply, integral_smul] using hg.const_smul c

end MeasureTheory.ProbabilityMeasure

namespace ENNReal

/-- The compactified negative exponential as a bounded continuous test function. -/
noncomputable def expNegBCF : ℝ≥0∞ →ᵇ ℝ :=
  .ofNormedAddCommGroup expNeg
    Kallenberg.Internal.LimitTheorems.continuous_extendedExpNeg 1 (fun x ↦ by
      by_cases hx : x = ∞
      · simp [hx, expNeg_top]
      · rw [expNeg, ite_eq_right hx, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr toReal_nonneg))

/-- Weak convergence on the compactified half-line is equivalent to convergence of all
integer Laplace moments, including the constant moment at zero. -/
lemma tendsto_probabilityMeasure_iff_expNeg_pow {α : Type*}
    {μ : α → ProbabilityMeasure ℝ≥0∞} {ν : ProbabilityMeasure ℝ≥0∞} {l : Filter α} :
    Tendsto μ l (𝓝 ν) ↔ ∀ k : ℕ,
      Tendsto (fun n ↦ ∫ x, expNeg x ^ k ∂(μ n : Measure ℝ≥0∞)) l
        (𝓝 (∫ x, expNeg x ^ k ∂(ν : Measure ℝ≥0∞))) :=
  ProbabilityMeasure.tendsto_iff_integral_pow_of_injective expNegBCF
    Kallenberg.Internal.LimitTheorems.extendedExpNeg_injective

/-- The compactified negative exponential takes values in the unit interval. -/
lemma expNeg_mem_Icc (x : ℝ≥0∞) : expNeg x ∈ Set.Icc 0 1 := by
  by_cases hx : x = ∞
  · simp [hx, expNeg_top]
  · simp only [expNeg, ite_eq_right hx, Set.mem_Icc]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr toReal_nonneg)⟩

/-- The compactified negative exponential reverses order. -/
lemma antitone_expNeg : Antitone expNeg := by
  intro x y hxy
  by_cases hy : y = ∞
  · simpa only [hy, expNeg_top] using (expNeg_mem_Icc x).1
  have hx : x ≠ ∞ := ne_top_of_le_ne_top hy hxy
  rw [expNeg, ite_eq_right hy, expNeg, ite_eq_right hx]
  exact Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono hy hxy))

/-- The compactified negative exponential converts extended addition into multiplication. -/
lemma expNeg_add (x y : ℝ≥0∞) : expNeg (x + y) = expNeg x * expNeg y := by
  by_cases hx : x = ∞
  · simp [hx, expNeg_top]
  by_cases hy : y = ∞
  · simp [hy, expNeg_top]
  simp [expNeg, hx, hy, ENNReal.toReal_add hx hy, Real.exp_add, mul_comm]

/-- At a nonnegative real argument the compactified exponential is the usual exponential. -/
lemma expNeg_ofReal {x : ℝ} (hx : 0 ≤ x) : expNeg (ENNReal.ofReal x) = Real.exp (-x) := by
  rw [expNeg, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

/-- The compactified negative exponential converts finite sums into finite products. -/
lemma expNeg_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) :
    expNeg (∑ i ∈ s, x i) = ∏ i ∈ s, expNeg (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expNeg]
  | insert a s ha ih => simp only [Finset.sum_insert ha, Finset.prod_insert ha, expNeg_add, ih]

/-- Integer multiples correspond to powers of the compactified negative exponential. -/
lemma expNeg_nat_mul (k : ℕ) (x : ℝ≥0∞) : expNeg ((k : ℝ≥0∞) * x) = expNeg x ^ k := by
  induction k with
  | zero => simp [expNeg]
  | succ k ih => rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, expNeg_add, ih, pow_succ]

/-- The compactified exponential of an integer is its usual generating-function value. -/
lemma expNeg_mul_natCast (k j : ℕ) :
    expNeg ((k : ℝ≥0∞) * (j : ℝ≥0∞)) = Real.exp (-(k : ℝ)) ^ j := by
  rw [mul_comm, expNeg_nat_mul]
  simp [expNeg]

/-- Every convergent negative-exponential image identifies its extended-real limit. -/
lemma tendsto_expNeg_iff {α : Type*} {f : α → ℝ≥0∞} {l : Filter α} {x : ℝ≥0∞} :
    Tendsto (fun i ↦ expNeg (f i)) l (𝓝 (expNeg x)) ↔ Tendsto f l (𝓝 x) :=
  (Kallenberg.Internal.LimitTheorems.continuous_extendedExpNeg.isClosedEmbedding
    Kallenberg.Internal.LimitTheorems.extendedExpNeg_injective).isEmbedding.tendsto_nhds_iff.symm

end ENNReal

namespace ProbabilityTheory

/-- The probability generating function of a Poisson law. -/
lemma integral_pow_poissonMeasure (c : ℝ≥0) (s : ℝ) :
    ∫ k, s ^ k ∂poissonMeasure c = Real.exp ((c : ℝ) * (s - 1)) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  calc
    ∑' k : ℕ, (Real.exp (-(c : ℝ)) * (c : ℝ) ^ k / k.factorial) * s ^ k =
        Real.exp (-(c : ℝ)) * ∑' k : ℕ, (((c : ℝ) * s) ^ k / k.factorial) := by
      rw [← tsum_mul_left]
      congr 1
      ext k
      rw [mul_pow]
      ring
    _ = Real.exp (-(c : ℝ)) * Real.exp ((c : ℝ) * s) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((c : ℝ) * s)).tsum_eq,
        ← Real.exp_eq_exp_ℝ]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The integer Laplace moments of a finite Poisson law embedded in the extended half-line. -/
lemma integral_expNeg_pow_poissonMeasure (c : ℝ≥0) (k : ℕ) :
    ∫ j : ℕ, ENNReal.expNeg (j : ℝ≥0∞) ^ k ∂poissonMeasure c =
      Real.exp ((c : ℝ) * (Real.exp (-(k : ℝ)) - 1)) := by
  have he (j : ℕ) : ENNReal.expNeg (j : ℝ≥0∞) ^ k = Real.exp (-(k : ℝ)) ^ j := by
    simp only [ENNReal.expNeg, ENNReal.natCast_ne_top, ite_false, ENNReal.toReal_natCast,
      ← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  exact integral_pow_poissonMeasure c _

/-- The Laplace transform of an independent countable sum is the exponential of the sum
of negative logarithms of the individual transforms. The sum may equal infinity. -/
lemma integral_expNeg_tsum_eq_expNeg_tsum_neg_log
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ≥0∞}
    (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun (fun i ω ↦ ENNReal.expNeg (X i ω)) P)
    (hp : ∀ i, 0 < ∫ ω, ENNReal.expNeg (X i ω) ∂P) :
    ∫ ω, ENNReal.expNeg (∑' i, X i ω) ∂P =
      ENNReal.expNeg (∑' i, ENNReal.ofReal (-Real.log (∫ ω, ENNReal.expNeg (X i ω) ∂P))) := by
  classical
  have he := ENNReal.expNegBCF.continuous
  have hint (i : ι) : Integrable (fun ω ↦ ENNReal.expNeg (X i ω)) P :=
    (integrable_const (1 : ℝ)).mono' (he.measurable.comp (hm i)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (ENNReal.expNeg_mem_Icc _).1]
        exact (ENNReal.expNeg_mem_Icc _).2)
  have hle (i : ι) : (∫ ω, ENNReal.expNeg (X i ω) ∂P) ≤ 1 := by
    simpa using integral_mono (hint i) (integrable_const (1 : ℝ))
      (fun ω ↦ (ENNReal.expNeg_mem_Icc _).2)
  have hlog (i : ι) : ENNReal.expNeg (ENNReal.ofReal
      (-Real.log (∫ ω, ENNReal.expNeg (X i ω) ∂P))) =
        ∫ ω, ENNReal.expNeg (X i ω) ∂P := by
    rw [ENNReal.expNeg_ofReal (neg_nonneg.mpr (Real.log_nonpos (hp i).le (hle i))), neg_neg]
    exact Real.exp_log (hp i)
  have hfinite (t : Finset ι) :
      ∫ ω, ENNReal.expNeg (∑ i ∈ t, X i ω) ∂P =
        ENNReal.expNeg (∑ i ∈ t,
          ENNReal.ofReal (-Real.log (∫ ω, ENNReal.expNeg (X i ω) ∂P))) := by
    simp_rw [ENNReal.expNeg_sum, hlog]
    have h := (hi.restrict t).integral_fun_prod_eq_prod_integral
      (fun i ↦ (hint i).aestronglyMeasurable)
    change (∫ ω, ∏ i : t, ENNReal.expNeg (X i ω) ∂P) =
      ∏ i : t, ∫ ω, ENNReal.expNeg (X i ω) ∂P at h
    have hc (g : ι → ℝ) : (∏ i : t, g i) = ∏ i ∈ t, g i := Finset.prod_coe_sort t g
    exact (integral_congr_ae (Eventually.of_forall fun ω ↦
      hc (fun i ↦ ENNReal.expNeg (X i ω)))).symm.trans
        (h.trans (hc (fun i ↦ ∫ ω, ENNReal.expNeg (X i ω) ∂P)))
  have hleft : Tendsto (fun t : Finset ι ↦ ∫ ω, ENNReal.expNeg (∑ i ∈ t, X i ω) ∂P)
      atTop (𝓝 (∫ ω, ENNReal.expNeg (∑' i, X i ω) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    · exact Eventually.of_forall fun t ↦
        (he.measurable.comp (Finset.measurable_sum t fun i _ ↦ hm i)).aestronglyMeasurable
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (ENNReal.expNeg_mem_Icc _).1]
        exact (ENNReal.expNeg_mem_Icc _).2
    · exact integrable_const _
    · exact Eventually.of_forall fun ω ↦
        (he.tendsto _).comp (ENNReal.summable.hasSum (f := fun i ↦ X i ω))
  have hright := (he.tendsto _).comp (ENNReal.summable.hasSum (f := fun i ↦
    ENNReal.ofReal (-Real.log (∫ ω, ENNReal.expNeg (X i ω) ∂P))))
  exact tendsto_nhds_unique hleft (hright.congr fun t ↦ (hfinite t).symm)

end ProbabilityTheory

namespace MeasureTheory

/-- Identification of convergence to a finite Poisson law for arbitrary extended-valued
nonnegative random variables. Infinite values in the approximating variables are allowed. -/
lemma tendstoInDistribution_poisson_ennreal_iff_expNeg_pow
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ n, AEMeasurable (X n) P)
    {c : ℝ≥0} {Y : Ω' → ℕ} (hY : HasLaw Y (poissonMeasure c) P') :
    TendstoInDistribution X atTop (fun ω ↦ (Y ω : ℝ≥0∞)) (fun _ ↦ P) P' ↔
      ∀ k : ℕ, Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (X n ω) ^ k ∂P) atTop
        (𝓝 (Real.exp ((c : ℝ) * (Real.exp (-(k : ℝ)) - 1)))) := by
  have hYm : AEMeasurable (fun ω ↦ (Y ω : ℝ≥0∞)) P' :=
    (measurable_of_countable (fun j : ℕ ↦ (j : ℝ≥0∞))).comp_aemeasurable hY.aemeasurable
  have hlim (k : ℕ) : ∫ ω, ENNReal.expNeg (Y ω : ℝ≥0∞) ^ k ∂P' =
      Real.exp ((c : ℝ) * (Real.exp (-(k : ℝ)) - 1)) := by
    rw [← integral_expNeg_pow_poissonMeasure c k]
    exact hY.integral_comp (f := fun j : ℕ ↦ ENNReal.expNeg (j : ℝ≥0∞) ^ k)
      (measurable_of_countable _).aestronglyMeasurable
  constructor
  · intro h k
    rw [← hlim k]
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX hYm).mp h
      (ENNReal.expNegBCF ^ k)
  · intro h
    refine ⟨hX, hYm, ENNReal.tendsto_probabilityMeasure_iff_expNeg_pow.mpr ?_⟩
    intro k
    change Tendsto (fun n ↦ ∫ x, ENNReal.expNeg x ^ k ∂P.map (X n)) atTop
      (𝓝 (∫ x, ENNReal.expNeg x ^ k ∂P'.map (fun ω ↦ (Y ω : ℝ≥0∞))))
    simpa only [integral_map (f := fun x : ℝ≥0∞ ↦ ENNReal.expNeg x ^ k)
        (hX _) (ENNReal.expNegBCF.continuous.pow k).aestronglyMeasurable,
      integral_map (f := fun x : ℝ≥0∞ ↦ ENNReal.expNeg x ^ k)
        hYm (ENNReal.expNegBCF.continuous.pow k).aestronglyMeasurable, hlim]
      using h k

end MeasureTheory

namespace Real

/-- Uniform two-sided bounds for the negative logarithm of a complementary probability. -/
lemma neg_log_one_sub_bounds {x δ : ℝ} (hx : 0 ≤ x) (hxδ : x ≤ δ) (hδ : δ < 1) :
    x ≤ -log (1 - x) ∧ (1 - δ) * (-log (1 - x)) ≤ x := by
  have hp : 0 < 1 - x := by linarith
  have hl := log_le_sub_one_of_pos hp
  have hu := one_sub_inv_le_log_of_pos hp
  have hn : 0 ≤ -log (1 - x) := by linarith
  have hu' := mul_le_mul_of_nonneg_left hu hp.le
  have hc : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  constructor
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxδ) hn]

end Real

namespace ENNReal

/-- For a uniformly negligible array of nonnegative constants, extended sums of negative
logarithms and extended sums of the constants have the same limits. -/
lemma tendsto_tsum_neg_log_one_sub_iff {ι : ℕ → Type*}
    {q : (n : ℕ) → ι n → ℝ} {δ : ℕ → ℝ}
    (hq : ∀ n i, 0 ≤ q n i) (hbound : ∀ n i, q n i ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (a : ℝ≥0∞) :
    Tendsto (fun n ↦ ∑' i, ENNReal.ofReal (-Real.log (1 - q n i))) atTop (𝓝 a) ↔
      Tendsto (fun n ↦ ∑' i, ENNReal.ofReal (q n i)) atTop (𝓝 a) := by
  have hsmall : ∀ᶠ n in atTop, δ n < 1 := hδ.eventually (gt_mem_nhds zero_lt_one)
  have hlower : ∀ᶠ n in atTop,
      (∑' i, ENNReal.ofReal (q n i)) ≤ ∑' i, ENNReal.ofReal (-Real.log (1 - q n i)) := by
    filter_upwards [hsmall] with n hn
    exact ENNReal.tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal
      (Real.neg_log_one_sub_bounds (hq n i) (hbound n i) hn).1
  have hupper : ∀ᶠ n in atTop,
      (∑' i, ENNReal.ofReal (-Real.log (1 - q n i))) * ENNReal.ofReal (1 - δ n) ≤
        ∑' i, ENNReal.ofReal (q n i) := by
    filter_upwards [hsmall] with n hn
    rw [← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [mul_comm, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - δ n)]
    exact ENNReal.ofReal_le_ofReal (Real.neg_log_one_sub_bounds (hq n i) (hbound n i) hn).2
  have hc : Tendsto (fun n ↦ ENNReal.ofReal (1 - δ n)) atTop (𝓝 1) := by
    have ht : Tendsto (fun n ↦ 1 - δ n) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds.sub hδ : Tendsto (fun n ↦ 1 - δ n) atTop (𝓝 (1 - 0)))
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp
      ht
  constructor
  · intro h
    have hm : Tendsto (fun n ↦ (∑' i, ENNReal.ofReal (-Real.log (1 - q n i))) *
        ENNReal.ofReal (1 - δ n)) atTop (𝓝 a) := by
      simpa using ENNReal.Tendsto.mul h (Or.inr (by simp)) hc (Or.inl (by simp))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm h hupper hlower
  · intro h
    have hd : Tendsto (fun n ↦ (∑' i, ENNReal.ofReal (q n i)) / ENNReal.ofReal (1 - δ n))
        atTop (𝓝 a) := by
      simpa using ENNReal.Tendsto.div h (Or.inr (by simp)) hc (Or.inl (by simp))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h hd hlower
    filter_upwards [hsmall, hupper] with n hn hu
    exact (ENNReal.le_div_iff_mul_le
      (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hn))))
      (Or.inl ENNReal.ofReal_ne_top)).mpr hu

/-- Two finite limiting transform deficits isolate a vanishing error rate and its
remaining intensity. All intermediate rates may be infinite. -/
lemma tendsto_rates_of_two_deficit_bounds
    {A B p t : ℕ → ℝ≥0∞} {a b d c : ℝ≥0∞}
    (ha0 : a ≠ 0) (hat : a ≠ ∞) (hbt : b ≠ ∞) (hd0 : d ≠ 0) (hdt : d ≠ ∞)
    (hct : c ≠ ∞)
    (hl : ∀ n, a * p n ≤ A n) (hu : ∀ n, A n ≤ a * p n + t n)
    (htwo : ∀ n, d * t n + B n ≤ b * A n)
    (hA : Tendsto A atTop (𝓝 (a * c))) (hB : Tendsto B atTop (𝓝 (b * (a * c)))) :
    Tendsto t atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 c) := by
  have hac : a * c ≠ ∞ := ENNReal.mul_ne_top hat hct
  have hbac : b * (a * c) ≠ ∞ := ENNReal.mul_ne_top hbt hac
  have hbA : Tendsto (fun n ↦ b * A n) atTop (𝓝 (b * (a * c))) :=
    ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr hac) hA (Or.inr hbt)
  have he : Tendsto (fun n ↦ (b * A n - B n) / d) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div (ENNReal.Tendsto.sub hbA hB (Or.inl hbac))
      (Or.inr hd0) tendsto_const_nhds (Or.inl hdt)
    simpa using this
  have hBfin : ∀ᶠ n in atTop, B n ≠ ∞ :=
    hB.eventually (isOpen_compl_singleton.mem_nhds hbac)
  have ht : Tendsto t atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ ↦ bot_le)
    filter_upwards [hBfin] with n hn
    apply (ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt)).mpr
    simpa only [mul_comm d] using ENNReal.le_sub_of_add_le_right hn (htwo n)
  refine ⟨ht, ?_⟩
  have hupper : Tendsto (fun n ↦ A n / a) atTop (𝓝 c) := by
    have := ENNReal.Tendsto.div hA (Or.inr ha0) tendsto_const_nhds (Or.inl hat)
    simpa only [mul_comm a c, ENNReal.mul_div_cancel_right ha0 hat] using this
  have hlower : Tendsto (fun n ↦ (A n - t n) / a) atTop (𝓝 c) := by
    have := ENNReal.Tendsto.div (ENNReal.Tendsto.sub hA ht (Or.inl hac))
      (Or.inr ha0) tendsto_const_nhds (Or.inl hat)
    simpa only [tsub_zero, mul_comm a c, ENNReal.mul_div_cancel_right ha0 hat] using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
  · intro n
    apply (ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl hat)).mpr
    rw [mul_comm (p n) a]
    exact tsub_le_iff_right.mpr (hu n)
  · intro n
    exact (ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl hat)).mpr
      (by simpa only [mul_comm a] using hl n)

/-- Once the error rate vanishes, a transform deficit determines the remaining intensity. -/
lemma tendsto_intensity_of_deficit_bounds {A p t : ℕ → ℝ≥0∞} {a v : ℝ≥0∞}
    (ha0 : a ≠ 0) (hat : a ≠ ∞) (hvt : v ≠ ∞)
    (hl : ∀ n, a * p n ≤ A n) (hu : ∀ n, A n ≤ a * p n + t n)
    (hA : Tendsto A atTop (𝓝 v)) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 (v / a)) := by
  have hupper : Tendsto (fun n ↦ A n / a) atTop (𝓝 (v / a)) :=
    ENNReal.Tendsto.div hA (Or.inr ha0) tendsto_const_nhds (Or.inl hat)
  have hlower : Tendsto (fun n ↦ (A n - t n) / a) atTop (𝓝 (v / a)) := by
    simpa only [tsub_zero] using
      ENNReal.Tendsto.div (ENNReal.Tendsto.sub hA ht (Or.inl hvt))
        (Or.inr ha0) tendsto_const_nhds (Or.inl hat)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
  · intro n
    apply (ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl hat)).mpr
    rw [mul_comm (p n) a]
    exact tsub_le_iff_right.mpr (hu n)
  · intro n
    exact (ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl hat)).mpr
      (by simpa only [mul_comm a] using hl n)

end ENNReal

namespace MeasureTheory

/-- The compactified negative exponential is integrable after a measurable random variable. -/
lemma integrable_expNeg_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X) :
    Integrable (fun ω ↦ ENNReal.expNeg (X ω)) P :=
  (integrable_const (1 : ℝ)).mono'
    (ENNReal.expNegBCF.continuous.measurable.comp hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (ENNReal.expNeg_mem_Icc _).1]
      exact (ENNReal.expNeg_mem_Icc _).2)

/-- A tail bound gives a positive lower bound on the first Laplace moment. -/
lemma expNeg_mul_one_sub_tail_le_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X)
    (r : ℝ≥0∞) :
    ENNReal.expNeg r * (1 - P.real {ω | r < X ω}) ≤ ∫ ω, ENNReal.expNeg (X ω) ∂P := by
  classical
  have hm : MeasurableSet {ω | r < X ω} := measurableSet_lt measurable_const hX
  have h : Integrable ({ω | r < X ω}ᶜ.indicator (fun _ ↦ ENNReal.expNeg r)) P :=
    (integrable_const _).indicator hm.compl
  have hle := integral_mono h (integrable_expNeg_comp hX) (fun ω ↦ ?_)
  · simpa only [integral_indicator_const _ hm.compl, smul_eq_mul,
      probReal_compl_eq_one_sub hm, mul_comm] using hle
  · by_cases hω : r < X ω
    · simpa [hω] using (ENNReal.expNeg_mem_Icc (X ω)).1
    · simpa [hω] using ENNReal.antitone_expNeg (le_of_not_gt hω)

/-- Uniform finite-tail tightness keeps the first Laplace moments uniformly away from zero. -/
lemma exists_pos_le_integral_expNeg_of_tail_tight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ≥0∞}
    (hX : ∀ n, Measurable (X n))
    (htight : Tendsto (fun r : ℝ ↦ ⨆ n, P {ω | ENNReal.ofReal r < X n ω}) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n, ε ≤ ∫ ω, ENNReal.expNeg (X n ω) ∂P := by
  have he := htight.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 2⁻¹))
  obtain ⟨r, hr, htail⟩ := ((eventually_ge_atTop (0 : ℝ)).and he).exists
  refine ⟨Real.exp (-r) / 2, by positivity, fun n ↦ ?_⟩
  have hn : P {ω | ENNReal.ofReal r < X n ω} ≤ (2 : ℝ≥0∞)⁻¹ :=
    (le_iSup (fun n ↦ P {ω | ENNReal.ofReal r < X n ω}) n).trans htail.le
  have hnreal : P.real {ω | ENNReal.ofReal r < X n ω} ≤ 1 / 2 := by
    have := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞) hn
    simpa [measureReal_def] using this
  have hbound := expNeg_mul_one_sub_tail_le_integral (P := P) (hX n) (ENNReal.ofReal r)
  rw [ENNReal.expNeg_ofReal hr] at hbound
  nlinarith [Real.exp_pos (-r)]

end MeasureTheory

namespace ProbabilityTheory

/-- The Laplace transform criterion for countable independent rows, with a uniform bound
on the individual transform deficits. This is the sum/product step at every extended limit. -/
lemma tendsto_integral_expNeg_tsum_iff_tsum_deficit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ n, Countable (ι n)] {X : (n : ℕ) → ι n → Ω → ℝ≥0∞}
    (hm : ∀ n i, Measurable (X n i))
    (hi : ∀ n, iIndepFun (fun i ω ↦ ENNReal.expNeg (X n i ω)) P)
    (hp : ∀ n i, 0 < ∫ ω, ENNReal.expNeg (X n i ω) ∂P)
    {δ : ℕ → ℝ} (hbound : ∀ n i, 1 - (∫ ω, ENNReal.expNeg (X n i ω) ∂P) ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (a : ℝ≥0∞) :
    Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∑' i, X n i ω) ∂P) atTop
        (𝓝 (ENNReal.expNeg a)) ↔
      Tendsto (fun n ↦ ∑' i, ENNReal.ofReal (1 - ∫ ω, ENNReal.expNeg (X n i ω) ∂P))
        atTop (𝓝 a) := by
  have hq (n : ℕ) (i : ι n) : 0 ≤ 1 - ∫ ω, ENNReal.expNeg (X n i ω) ∂P := by
    have hint : Integrable (fun ω ↦ ENNReal.expNeg (X n i ω)) P :=
      (integrable_const (1 : ℝ)).mono'
        (ENNReal.expNegBCF.continuous.measurable.comp (hm n i)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (ENNReal.expNeg_mem_Icc _).1]
          exact (ENNReal.expNeg_mem_Icc _).2)
    have hle := integral_mono hint (integrable_const (1 : ℝ))
      (fun ω ↦ (ENNReal.expNeg_mem_Icc (X n i ω)).2)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    linarith
  simp_rw [integral_expNeg_tsum_eq_expNeg_tsum_neg_log (hm _) (hi _) (hp _)]
  rw [ENNReal.tendsto_expNeg_iff]
  simpa only [sub_sub_cancel] using
    (ENNReal.tendsto_tsum_neg_log_one_sub_iff hq hbound hδ a)

/-- Convergence of the sums of generating-function deficits characterizes the unit
intensity and the vanishing mass of jumps larger than one. -/
lemma tendsto_nat_pgf_deficits_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : ℕ → Type*}
    {X : (n : ℕ) → ι n → Ω → ℕ} (hX : ∀ n i, Measurable (X n i)) (c : ℝ≥0) :
    (∀ k : ℕ, Tendsto
      (fun n ↦ ∑' i, ENNReal.ofReal (1 - ∫ ω, Real.exp (-(k : ℝ)) ^ X n i ω ∂P)) atTop
      (𝓝 (ENNReal.ofReal (1 - Real.exp (-(k : ℝ))) * (c : ℝ≥0∞)))) ↔
    Tendsto (fun n ↦ ∑' i, P {ω | 1 < X n i ω}) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∑' i, P {ω | X n i ω = 1}) atTop (𝓝 (c : ℝ≥0∞)) := by
  constructor
  · intro h
    let s : ℝ := Real.exp (-1)
    have hs0 : 0 < s := Real.exp_pos _
    have hs1 : s < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hsq : Real.exp (-(2 : ℝ)) = s ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    have hc : ENNReal.ofReal (1 + s) * ENNReal.ofReal (1 - s) =
        ENNReal.ofReal (1 - s ^ 2) := by
      rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 + s)]
      congr 1
      ring
    have hb := fun n ↦ tsum_nat_pgf_deficit_bounds (P := P) (hX n) hs0.le hs1.le
    apply ENNReal.tendsto_rates_of_two_deficit_bounds
      (a := ENNReal.ofReal (1 - s)) (b := ENNReal.ofReal (1 + s))
      (d := ENNReal.ofReal (s * (1 - s) ^ 2))
      (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hs0 (sq_pos_of_pos (by linarith)))))
      ENNReal.ofReal_ne_top ENNReal.coe_ne_top
      (fun n ↦ (hb n).1) (fun n ↦ (hb n).2.1) (fun n ↦ (hb n).2.2)
    · simpa [s] using h 1
    · simpa only [Nat.cast_ofNat, hsq, ← mul_assoc, hc] using h 2
  · rintro ⟨ht, hp⟩ k
    have hs0 : 0 ≤ Real.exp (-(k : ℝ)) := (Real.exp_pos _).le
    have hs1 : Real.exp (-(k : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg k))
    have hb := fun n ↦ tsum_nat_pgf_deficit_bounds (P := P) (hX n) hs0 hs1
    have hm : Tendsto (fun n ↦ ENNReal.ofReal (1 - Real.exp (-(k : ℝ))) *
        (∑' i, P {ω | X n i ω = 1})) atTop
        (𝓝 (ENNReal.ofReal (1 - Real.exp (-(k : ℝ))) * (c : ℝ≥0∞))) :=
      ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.coe_ne_top) hp
        (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hm (by simpa using hm.add ht)
      (fun n ↦ (hb n).1) (fun n ↦ (hb n).2.1)

/-- A single Laplace test for a null array is equivalent to the corresponding sum of
individual generating-function deficits, including infinite intensity limits. -/
lemma tendsto_nat_row_laplace_iff_deficit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ n, Countable (ι n)] {X : (n : ℕ) → ι n → Ω → ℕ}
    (hm : ∀ n i, Measurable (fun ω ↦ (X n i ω : ℝ)))
    (hi : ∀ n, iIndepFun (fun i ω ↦ (X n i ω : ℝ)) P)
    (hnull : Tendsto (fun n ↦ ⨆ i, ∫⁻ ω, min ‖(X n i ω : ℝ)‖ₑ 1 ∂P) atTop (𝓝 0))
    (k : ℕ) (a : ℝ≥0∞) :
    Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∑' i, (X n i ω : ℝ≥0∞)) ^ k ∂P) atTop
        (𝓝 (ENNReal.expNeg a)) ↔
      Tendsto (fun n ↦ ∑' i, ENNReal.ofReal (1 - ∫ ω, Real.exp (-(k : ℝ)) ^ X n i ω ∂P))
        atTop (𝓝 a) := by
  have hmnat (n : ℕ) (i : ι n) : Measurable (X n i) := by
    simpa only [Nat.floor_natCast] using (hm n i).nat_floor
  have hmENN (n : ℕ) (i : ι n) : Measurable (fun ω ↦ (X n i ω : ℝ≥0∞)) :=
    (measurable_of_countable (fun j : ℕ ↦ (j : ℝ≥0∞))).comp (hmnat n i)
  let U : ℕ → ℝ≥0∞ := fun n ↦ ⨆ i, ∫⁻ ω, min ‖(X n i ω : ℝ)‖ₑ 1 ∂P
  have hU (n : ℕ) : U n ≤ 1 := by
    apply iSup_le
    intro i
    calc
      (∫⁻ ω, min ‖(X n i ω : ℝ)‖ₑ 1 ∂P) ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P :=
        lintegral_mono fun _ ↦ min_le_right _ _
      _ = 1 := by simp
  have hUfin (n : ℕ) : U n ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hU n)
  have hδ : Tendsto (fun n ↦ (U n).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hnull
  have hs0 : 0 < Real.exp (-(k : ℝ)) := Real.exp_pos _
  have hs1 : Real.exp (-(k : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg k))
  have he (j : ℕ) : ENNReal.expNeg ((k : ℝ≥0∞) * (j : ℝ≥0∞)) =
      Real.exp (-(k : ℝ) * (j : ℝ)) := by
    rw [ENNReal.expNeg_mul_natCast, ← Real.exp_nat_mul]
    congr 1
    ring
  have hi' (n : ℕ) : iIndepFun (fun i ω ↦ ENNReal.expNeg ((k : ℝ≥0∞) * (X n i ω : ℝ≥0∞))) P := by
    have hind := (hi n).comp (fun _ (x : ℝ) ↦ Real.exp (-(k : ℝ) * x))
      (fun _ ↦ by fun_prop)
    simpa only [Function.comp_def, he] using hind
  have hp (n : ℕ) (i : ι n) :
      0 < ∫ ω, ENNReal.expNeg ((k : ℝ≥0∞) * (X n i ω : ℝ≥0∞)) ∂P := by
    simp_rw [ENNReal.expNeg_mul_natCast]
    apply (integral_pos_iff_support_of_nonneg (fun ω ↦ (pow_pos hs0 (X n i ω)).le)
      (integrable_pow_nat_rv (P := P) (hmnat n i) hs0.le hs1)).mpr
    have hsupp : Function.support (fun ω ↦ Real.exp (-(k : ℝ)) ^ X n i ω) = Set.univ := by
      ext ω
      change Real.exp (-(k : ℝ)) ^ X n i ω ≠ 0 ↔ True
      exact iff_true_intro (pow_pos hs0 (X n i ω)).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hb (n : ℕ) (i : ι n) :
      1 - (∫ ω, ENNReal.expNeg ((k : ℝ≥0∞) * (X n i ω : ℝ≥0∞)) ∂P) ≤ (U n).toReal := by
    simp_rw [ENNReal.expNeg_mul_natCast]
    apply (ENNReal.ofReal_le_iff_le_toReal (hUfin n)).mp
    exact (ofReal_nat_pgf_deficit_le_lintegral_min (P := P) (hmnat n i) hs0.le hs1).trans
      (le_iSup (fun i ↦ ∫⁻ ω, min ‖(X n i ω : ℝ)‖ₑ 1 ∂P) i)
  have hcrit := tendsto_integral_expNeg_tsum_iff_tsum_deficit
    (X := fun n i ω ↦ (k : ℝ≥0∞) * (X n i ω : ℝ≥0∞))
    (fun n i ↦ measurable_const.mul (hmENN n i)) hi' hp hb hδ
    a
  simp_rw [ENNReal.expNeg_mul_natCast] at hcrit
  simpa only [ENNReal.tsum_mul_left, ENNReal.expNeg_nat_mul] using hcrit

/-- Poisson convergence for countable independent natural-valued rows under uniform
negligibility of the truncated means. The row sums are extended-valued. -/
lemma tendstoInDistribution_poisson_of_truncated_means_iff
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Countable (ι n)] {X : (n : ℕ) → ι n → Ω → ℕ}
    (hm : ∀ n i, Measurable (fun ω ↦ (X n i ω : ℝ)))
    (hi : ∀ n, iIndepFun (fun i ω ↦ (X n i ω : ℝ)) P)
    (hnull : Tendsto (fun n ↦ ⨆ i, ∫⁻ ω, min ‖(X n i ω : ℝ)‖ₑ 1 ∂P) atTop (𝓝 0))
    {c : ℝ≥0} {Y : Ω' → ℕ} (hY : HasLaw Y (poissonMeasure c) P') :
    TendstoInDistribution (fun n ω ↦ ∑' i, (X n i ω : ℝ≥0∞)) atTop
        (fun ω ↦ (Y ω : ℝ≥0∞)) (fun _ ↦ P) P' ↔
      Tendsto (fun n ↦ ∑' i, P {ω | 1 < X n i ω}) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∑' i, P {ω | X n i ω = 1}) atTop (𝓝 (c : ℝ≥0∞)) := by
  have hmnat (n : ℕ) (i : ι n) : Measurable (X n i) := by
    simpa only [Nat.floor_natCast] using (hm n i).nat_floor
  have hmENN (n : ℕ) (i : ι n) : Measurable (fun ω ↦ (X n i ω : ℝ≥0∞)) :=
    (measurable_of_countable (fun j : ℕ ↦ (j : ℝ≥0∞))).comp (hmnat n i)
  rw [tendstoInDistribution_poisson_ennreal_iff_expNeg_pow
    (fun n ↦ (Measurable.tsum (hmENN n)).aemeasurable) hY]
  rw [← tendsto_nat_pgf_deficits_iff hmnat c]
  apply forall_congr'
  intro k
  have hs1 : Real.exp (-(k : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg k))
  have ha : ENNReal.expNeg (ENNReal.ofReal (1 - Real.exp (-(k : ℝ))) * (c : ℝ≥0∞)) =
      Real.exp ((c : ℝ) * (Real.exp (-(k : ℝ)) - 1)) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := c),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hs1),
      ENNReal.expNeg_ofReal (mul_nonneg (sub_nonneg.mpr hs1) c.coe_nonneg)]
    congr 1
    ring
  simpa only [ha] using tendsto_nat_row_laplace_iff_deficit hm hi hnull k
    (ENNReal.ofReal (1 - Real.exp (-(k : ℝ))) * (c : ℝ≥0∞))

/-- A tight null array with vanishing large-jump rate has only finite Poisson limits. -/
lemma poisson_limit_of_tight_of_large_jump_rate_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ n, Countable (ι n)] {X : (n : ℕ) → ι n → Ω → ℕ}
    (hm : ∀ n i, Measurable (fun ω ↦ (X n i ω : ℝ)))
    (hi : ∀ n, iIndepFun (fun i ω ↦ (X n i ω : ℝ)) P)
    (hnull : Tendsto (fun n ↦ ⨆ i, ∫⁻ ω, min ‖(X n i ω : ℝ)‖ₑ 1 ∂P) atTop (𝓝 0))
    (htight : Tendsto (fun r : ℝ ↦ ⨆ n, P {ω | ENNReal.ofReal r < ∑' i, (X n i ω : ℝ≥0∞)})
      atTop (𝓝 0))
    (htail : Tendsto (fun n ↦ ∑' i, P {ω | 1 < X n i ω}) atTop (𝓝 0))
    (ν : ProbabilityMeasure ℝ≥0∞)
    (hlim : TendstoInDistribution (fun n ω ↦ ∑' i, (X n i ω : ℝ≥0∞)) atTop id
      (fun _ ↦ P) (ν : Measure ℝ≥0∞)) :
    ∃ c : ℝ≥0, (ν : Measure ℝ≥0∞) = (poissonMeasure c).map (fun j : ℕ ↦ (j : ℝ≥0∞)) := by
  have hmnat (n : ℕ) (i : ι n) : Measurable (X n i) := by
    simpa only [Nat.floor_natCast] using (hm n i).nat_floor
  have hS (n : ℕ) : Measurable (fun ω ↦ ∑' i, (X n i ω : ℝ≥0∞)) :=
    Measurable.tsum fun i ↦ (measurable_of_countable (fun j : ℕ ↦ (j : ℝ≥0∞))).comp (hmnat n i)
  let v : ℝ := ∫ x, ENNReal.expNeg x ∂(ν : Measure ℝ≥0∞)
  have hvlim : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∑' i, (X n i ω : ℝ≥0∞)) ∂P)
      atTop (𝓝 v) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (hS n).aemeasurable) measurable_id.aemeasurable).mp hlim ENNReal.expNegBCF
  obtain ⟨ε, hε, hb⟩ := exists_pos_le_integral_expNeg_of_tail_tight hS htight
  have hv0 : 0 < v := hε.trans_le (le_of_tendsto_of_tendsto' tendsto_const_nhds hvlim hb)
  have hv1 : v ≤ 1 := by
    have h := integral_mono (f := ENNReal.expNeg)
      (integrable_expNeg_comp (P := (ν : Measure ℝ≥0∞)) measurable_id)
      (integrable_const (1 : ℝ)) (fun x ↦ (ENNReal.expNeg_mem_Icc x).2)
    simpa [v] using h
  let a : ℝ≥0∞ := ENNReal.ofReal (-Real.log v)
  have hea : ENNReal.expNeg a = v := by
    rw [ENNReal.expNeg_ofReal (neg_nonneg.mpr (Real.log_nonpos hv0.le hv1)), neg_neg]
    exact Real.exp_log hv0
  have hQ : Tendsto
      (fun n ↦ ∑' i, ENNReal.ofReal (1 - ∫ ω, Real.exp (-1) ^ X n i ω ∂P)) atTop (𝓝 a) := by
    have h := (tendsto_nat_row_laplace_iff_deficit hm hi hnull 1 a).mp
      (by simpa only [pow_one, hea] using hvlim)
    simpa only [Nat.cast_one] using h
  let b : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-1))
  have hb0 : b ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))))
  have hbtop : b ≠ ∞ := ENNReal.ofReal_ne_top
  have hatop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have habtop : a / b ≠ ∞ := ENNReal.div_ne_top hatop hb0
  have hbounds := fun n ↦ tsum_nat_pgf_deficit_bounds (P := P) (hmnat n)
    (Real.exp_pos (-1)).le (Real.exp_le_one_iff.mpr (by norm_num))
  have hp := ENNReal.tendsto_intensity_of_deficit_bounds hb0 hbtop hatop
    (fun n ↦ (hbounds n).1) (fun n ↦ (hbounds n).2.1) hQ htail
  let c : ℝ≥0 := (a / b).toNNReal
  have hc : (c : ℝ≥0∞) = a / b := ENNReal.coe_toNNReal habtop
  have hpois : TendstoInDistribution (fun n ω ↦ ∑' i, (X n i ω : ℝ≥0∞)) atTop
      (fun j : ℕ ↦ (j : ℝ≥0∞)) (fun _ ↦ P) (poissonMeasure c) := by
    apply (tendstoInDistribution_poisson_of_truncated_means_iff hm hi hnull
      (HasLaw.id (μ := poissonMeasure c))).mpr
    exact ⟨htail, hc ▸ hp⟩
  refine ⟨c, ?_⟩
  simpa only [Measure.map_id] using tendstoInDistribution_unique _ hlim hpois

/-- For tight natural-valued null arrays, vanishing large-jump rate is equivalent to all
subsequential laws being finite Poisson laws. -/
lemma tendsto_large_jump_rate_iff_all_limits_poisson
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ n, Countable (ι n)] {X : (n : ℕ) → ι n → Ω → ℕ}
    (hm : ∀ n i, Measurable (fun ω ↦ (X n i ω : ℝ)))
    (hi : ∀ n, iIndepFun (fun i ω ↦ (X n i ω : ℝ)) P)
    (hnull : Tendsto (fun n ↦ ⨆ i, ∫⁻ ω, min ‖(X n i ω : ℝ)‖ₑ 1 ∂P) atTop (𝓝 0))
    (htight : Tendsto (fun r : ℝ ↦ ⨆ n, P {ω | ENNReal.ofReal r < ∑' i, (X n i ω : ℝ≥0∞)})
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' i, P {ω | 1 < X n i ω}) atTop (𝓝 0) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : ProbabilityMeasure ℝ≥0∞,
        TendstoInDistribution (fun k ω ↦ ∑' i, (X (φ k) i ω : ℝ≥0∞)) atTop id (fun _ ↦ P)
          (ν : Measure ℝ≥0∞) →
        ∃ c : ℝ≥0, (ν : Measure ℝ≥0∞) = (poissonMeasure c).map (fun j : ℕ ↦ (j : ℝ≥0∞)) := by
  have hmnat (n : ℕ) (i : ι n) : Measurable (X n i) := by
    simpa only [Nat.floor_natCast] using (hm n i).nat_floor
  have hS (n : ℕ) : Measurable (fun ω ↦ ∑' i, (X n i ω : ℝ≥0∞)) :=
    Measurable.tsum fun i ↦ (measurable_of_countable (fun j : ℕ ↦ (j : ℝ≥0∞))).comp (hmnat n i)
  constructor
  · intro ht φ hφ ν hν
    have htight' : Tendsto (fun r : ℝ ↦ ⨆ k, P {ω | ENNReal.ofReal r <
        ∑' i, (X (φ k) i ω : ℝ≥0∞)}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htight (fun _ ↦ bot_le)
        (fun r ↦ iSup_le fun k ↦ le_iSup (fun n ↦ P {ω | ENNReal.ofReal r <
          ∑' i, (X n i ω : ℝ≥0∞)}) (φ k))
    exact poisson_limit_of_tight_of_large_jump_rate_tendsto_zero
      (fun k ↦ hm (φ k)) (fun k ↦ hi (φ k)) (hnull.comp hφ.tendsto_atTop) htight'
      (ht.comp hφ.tendsto_atTop) ν hν
  · intro h
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨φ, _, hnsφ⟩ := strictMono_subseq_of_tendsto_atTop hns
    let μ (n : ℕ) : ProbabilityMeasure ℝ≥0∞ :=
      ⟨P.map (fun ω ↦ ∑' i, (X (ns (φ n)) i ω : ℝ≥0∞)), inferInstance⟩
    obtain ⟨ν, ψ, hψ, hν⟩ := CompactSpace.tendsto_subseq μ
    let θ : ℕ → ℕ := fun k ↦ ns (φ (ψ k))
    have hθ : StrictMono θ := hnsφ.comp hψ
    have hdist : TendstoInDistribution (fun k ω ↦ ∑' i, (X (θ k) i ω : ℝ≥0∞)) atTop id
        (fun _ ↦ P) (ν : Measure ℝ≥0∞) := by
      refine ⟨fun k ↦ (hS (θ k)).aemeasurable, measurable_id.aemeasurable, ?_⟩
      have heq : (⟨(ν : Measure ℝ≥0∞).map id, inferInstance⟩ : ProbabilityMeasure ℝ≥0∞) = ν := by
        apply Subtype.ext
        exact Measure.map_id
      rw [heq]
      change Tendsto (μ ∘ ψ) atTop (𝓝 ν)
      exact hν
    obtain ⟨c, hc⟩ := h θ hθ ν hdist
    have hpois : TendstoInDistribution (fun k ω ↦ ∑' i, (X (θ k) i ω : ℝ≥0∞)) atTop
        (fun j : ℕ ↦ (j : ℝ≥0∞)) (fun _ ↦ P) (poissonMeasure c) := by
      refine ⟨fun k ↦ (hS (θ k)).aemeasurable, (measurable_of_countable _).aemeasurable, ?_⟩
      have heq : (⟨(ν : Measure ℝ≥0∞).map id, inferInstance⟩ : ProbabilityMeasure ℝ≥0∞) =
          ⟨(poissonMeasure c).map (fun j : ℕ ↦ (j : ℝ≥0∞)), inferInstance⟩ := by
        apply Subtype.ext
        simpa only [Measure.map_id] using hc
      exact heq ▸ hdist.tendsto
    have ht := ((tendstoInDistribution_poisson_of_truncated_means_iff
      (fun k ↦ hm (θ k)) (fun k ↦ hi (θ k)) (hnull.comp hθ.tendsto_atTop)
      (HasLaw.id (μ := poissonMeasure c)))).mp hpois
    exact ⟨fun k ↦ φ (ψ k), ht.1⟩

end ProbabilityTheory

namespace MeasureTheory

/-- For natural-valued rows, convergence of the extended maximum (clamped at one) to one
in probability is exactly the vanishing probability of any entry exceeding one. -/
lemma tendstoInMeasure_max_iSup_natCast_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ι : ℕ → Type*} {ξ : (n : ℕ) → ι n → Ω → ℕ} :
    TendstoInMeasure P (fun n ω ↦ max (⨆ j, (ξ n j ω : ℝ≥0∞)) 1) atTop (fun _ ↦ 1) ↔
      Tendsto (fun n ↦ P (⋃ j, {ω | 1 < ξ n j ω})) atTop (𝓝 0) := by
  have hzero (n : ℕ) (ω : Ω) (h : ω ∉ ⋃ j, {ω | 1 < ξ n j ω}) :
      max (⨆ j, (ξ n j ω : ℝ≥0∞)) 1 = 1 := by
    apply max_eq_right
    apply iSup_le
    intro j
    have hj : ξ n j ω ≤ 1 := by
      by_contra hj
      exact h (Set.mem_iUnion.mpr ⟨j, by simpa using hj⟩)
    exact_mod_cast hj
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h 1 zero_lt_one)
      (fun _ ↦ bot_le) (fun n ↦ measure_mono ?_)
    intro ω hω
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hω
    have hj2 : (2 : ℝ≥0∞) ≤ (ξ n j ω : ℝ≥0∞) := by
      have : 2 ≤ ξ n j ω := hj
      exact_mod_cast this
    have h2 : (2 : ℝ≥0∞) ≤ max (⨆ j, (ξ n j ω : ℝ≥0∞)) 1 :=
      hj2.trans ((le_iSup (fun j ↦ (ξ n j ω : ℝ≥0∞)) j).trans (le_max_left _ _))
    have hd := tsub_le_tsub_right h2 1
    rw [show (2 : ℝ≥0∞) - 1 = 1 by
      rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ENNReal.add_sub_cancel_right (by simp)]] at hd
    exact hd.trans (ENNReal.sub_le_dist _ _)
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ bot_le) (fun n ↦ measure_mono ?_)
    intro ω hω
    by_contra hn
    have hz := hzero n ω hn
    simp only [Set.mem_ofPred_eq, hz, edist_self] at hω
    exact (not_le_of_gt hε) hω

end MeasureTheory

namespace ProbabilityTheory

/-- Countable independent natural-valued rows satisfy the maximum criterion without an
additional negligibility assumption. The hypotheses use their real-valued embeddings. -/
lemma tendsto_tsum_measure_one_lt_iff_max_natCast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {ξ : (n : ℕ) → ι n → Ω → ℕ}
    (hm : ∀ n j, Measurable (fun ω ↦ (ξ n j ω : ℝ)))
    (hi : ∀ n, iIndepFun (fun j ω ↦ (ξ n j ω : ℝ)) P) :
    Tendsto (fun n ↦ ∑' j, P {ω | 1 < ξ n j ω}) atTop (𝓝 0) ↔
      TendstoInMeasure P (fun n ω ↦ max (⨆ j, (ξ n j ω : ℝ≥0∞)) 1) atTop (fun _ ↦ 1) := by
  have hs (n : ℕ) (j : ι n) : MeasurableSet {ω | 1 < ξ n j ω} := by
    have he : {ω | 1 < ξ n j ω} = (fun ω ↦ (ξ n j ω : ℝ)) ⁻¹' Set.Ioi 1 := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
      exact_mod_cast Iff.rfl
    rw [he]
    exact measurableSet_Ioi.preimage (hm n j)
  have hind (n : ℕ) : iIndepSet (fun j ↦ {ω | 1 < ξ n j ω}) P := by
    apply (iIndepSet_iff_meas_biInter (hs n)).mpr
    intro t
    apply (hi n).meas_biInter
    intro j _
    refine ⟨Set.Ioi 1, measurableSet_Ioi, ?_⟩
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    exact_mod_cast Iff.rfl
  rw [tendstoInMeasure_max_iSup_natCast_iff]
  exact tendsto_tsum_measure_iff_tendsto_measure_iUnion hs hind

end ProbabilityTheory
