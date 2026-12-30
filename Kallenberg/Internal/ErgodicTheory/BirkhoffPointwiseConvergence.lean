/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
public import Kallenberg.Internal.ErgodicTheory.MaximalErgodicInequality

/-! # Auxiliary results ([kallenberg2021], 25.6: almost sure convergence for integrable functions)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.PointwiseErgodicTheorem`.

The ergodic theorem is proved for a map `T` that preserves a probability measure `μ`, and then
pulled back along a random element. For a function `h` whose integral over every invariant set is
`0`, the set where the averages of `h` exceed `ε` infinitely often, by a fixed margin, is exactly
invariant. The maximal ergodic lemma on this set shows that it is null. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section Invariant

variable {S : Type*}

/-- The set where the averages of `h` along the orbit exceed `ε` infinitely often, by a fixed margin
`1 / (j + 1)`. -/
private def excessSet (T : S → S) (h : S → ℝ) (ε : ℝ) : Set S :=
  {x | ∃ j : ℕ, ∃ᶠ n : ℕ in atTop, (ε + 1 / ((j : ℝ) + 1)) * n < birkhoffSum T h n x}

/-- A property holds for `n + 1`, for infinitely many `n`, iff it holds for infinitely many `n`. -/
theorem frequently_atTop_succ_iff {p : ℕ → Prop} : (∃ᶠ n in atTop, p (n + 1)) ↔ ∃ᶠ n in atTop, p n := by
  conv_rhs => rw [← map_add_atTop_eq_nat 1]
  exact frequently_map.symm

private theorem exists_margin (j : ℕ) (c : ℝ) :
    ∃ i : ℕ, ∀ᶠ n : ℕ in atTop, c < (1 / ((j : ℝ) + 1) - 1 / ((i : ℝ) + 1)) * n := by
  refine ⟨j + 1, (tendsto_natCast_atTop_atTop.const_mul_atTop ?_).eventually_gt_atTop c⟩
  rw [sub_pos]
  push_cast
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private theorem preimage_excessSet (T : S → S) (h : S → ℝ) (ε : ℝ) : T ⁻¹' excessSet T h ε = excessSet T h ε := by
  ext x
  simp only [excessSet, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := exists_margin j (ε + 1 - h x)
    refine ⟨i, frequently_atTop_succ_iff.1 ((hj.and_eventually hi).mono fun n ⟨h1, h2⟩ ↦ ?_)⟩
    have h3 : 1 / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [birkhoffSum_succ_apply']
    push_cast
    linarith
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := exists_margin j (h x - ε)
    refine ⟨i, ((frequently_atTop_succ_iff.2 hj).and_eventually hi).mono fun n ⟨h1, h2⟩ ↦ ?_⟩
    have h3 : 0 < 1 / ((j : ℝ) + 1) := by positivity
    rw [birkhoffSum_succ_apply'] at h1
    push_cast at h1
    linarith

private theorem birkhoffSum_indicator {T : S → S} {A : Set S} (hA : T ⁻¹' A = A) (h : S → ℝ) (n : ℕ) (x : S) :
    birkhoffSum T (A.indicator h) n x = A.indicator (birkhoffSum T h n) x := by
  have hk (k : ℕ) : T^[k] x ∈ A ↔ x ∈ A := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
      exact Set.ext_iff.1 hA _
  by_cases hx : x ∈ A <;> simp [birkhoffSum, Set.indicator, hk, hx]

private theorem birkhoffSum_sub_const (T : S → S) (h : S → ℝ) (ε : ℝ) (n : ℕ) (x : S) :
    birkhoffSum T (fun y ↦ h y - ε) n x = birkhoffSum T h n x - n * ε := by
  simp [birkhoffSum]

private theorem setOf_exists_birkhoffSum_indicator_pos (T : S → S) (h : S → ℝ) (ε : ℝ) :
    {x | ∃ n, 0 < birkhoffSum T ((excessSet T h ε).indicator fun y ↦ h y - ε) (n + 1) x} = excessSet T h ε := by
  ext x
  simp only [Set.mem_ofPred_eq, birkhoffSum_indicator (preimage_excessSet T h ε)]
  by_cases hx : x ∈ excessSet T h ε
  · simp only [Set.indicator_of_mem hx, birkhoffSum_sub_const, hx, iff_true]
    obtain ⟨j, hj⟩ := hx
    obtain ⟨n, hn⟩ := (frequently_atTop_succ_iff.2 hj).exists
    refine ⟨n, ?_⟩
    have h1 : 0 < 1 / ((j : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  · simp [hx]

variable [MeasurableSpace S] {μ : Measure S} {T : S → S} {h : S → ℝ}

private theorem measurable_birkhoffSum (hT : Measurable T) (hh : Measurable h) (n : ℕ) : Measurable (birkhoffSum T h n) :=
  Finset.measurable_fun_sum _ fun k _ ↦ hh.comp (hT.iterate k)

private theorem measurableSet_excessSet (hT : Measurable T) (hh : Measurable h) (ε : ℝ) : MeasurableSet (excessSet T h ε) := by
  simp only [excessSet, Set.ofPred_exists, frequently_atTop]
  refine .iUnion fun j ↦ ?_
  simp only [Set.ofPred_forall, ← exists_prop, Set.ofPred_exists]
  exact .iInter fun a ↦ .iUnion fun n ↦ .iUnion fun _ ↦ measurableSet_lt measurable_const (measurable_birkhoffSum hT hh n)

private theorem measure_excessSet [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (hh : Measurable h) (hint : Integrable h μ)
    (h0 : ∀ A, MeasurableSet A → T ⁻¹' A = A → ∫ x in A, h x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) : μ (excessSet T h ε) = 0 := by
  have hA := measurableSet_excessSet hT.measurable hh ε
  have key := MeasurePreserving.setIntegral_exists_birkhoffSum_pos_nonneg hT ((hh.sub_const ε).indicator hA)
    ((hint.sub (integrable_const ε)).indicator hA)
  rw [setOf_exists_birkhoffSum_indicator_pos T h ε, setIntegral_indicator hA, Set.inter_self,
    integral_sub hint.integrableOn (integrable_const ε), h0 _ hA (preimage_excessSet T h ε), setIntegral_const, smul_eq_mul] at key
  have h1 : 0 ≤ μ.real (excessSet T h ε) := measureReal_nonneg
  exact (measureReal_eq_zero_iff).1 (by nlinarith)

private theorem ae_eventually_birkhoffSum_le [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (hh : Measurable h)
    (hint : Integrable h μ) (h0 : ∀ A, MeasurableSet A → T ⁻¹' A = A → ∫ x in A, h x ∂μ = 0) :
    ∀ᵐ x ∂μ, ∀ i : ℕ, ∀ᶠ n : ℕ in atTop, birkhoffSum T h n x ≤ 2 * (1 / ((i : ℝ) + 1)) * n := by
  refine ae_all_iff.2 fun i ↦ ?_
  have h1 := measure_eq_zero_iff_ae_notMem.1 (measure_excessSet hT hh hint h0 (ε := 1 / ((i : ℝ) + 1)) (by positivity))
  filter_upwards [h1] with x hx
  simp only [excessSet, Set.mem_ofPred_eq, not_exists, not_frequently, not_lt] at hx
  exact (hx i).mono fun n hn ↦ hn.trans_eq (by ring)

private theorem ae_tendsto_birkhoffAverage_zero [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (hh : Measurable h)
    (hint : Integrable h μ) (h0 : ∀ A, MeasurableSet A → T ⁻¹' A = A → ∫ x in A, h x ∂μ = 0) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T h n x) atTop (𝓝 0) := by
  filter_upwards [ae_eventually_birkhoffSum_le hT hh hint h0,
    ae_eventually_birkhoffSum_le hT hh.neg hint.neg fun A hA hA' ↦ by simp [integral_neg, h0 A hA hA']] with x h1 h2
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt (half_pos hδ)
  filter_upwards [h1 i, h2 i, eventually_gt_atTop 0] with n h3 h4 hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [birkhoffSum_neg_apply] at h4
  rw [dist_zero_right, Real.norm_eq_abs, birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast, inv_mul_lt_iff₀ hn']
  refine (abs_le.2 ⟨by linarith, h3⟩).trans_lt ?_
  nlinarith

/-- Step for [kallenberg2021], Theorem 25.6: the pointwise ergodic theorem for a map `T` that
preserves a probability measure `μ`: the averages of an integrable real function along the orbits
converge almost everywhere to the conditional expectation given the invariant σ-field. -/
theorem MeasurePreserving.ae_tendsto_birkhoffAverage_condExp [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) {f : S → ℝ}
    (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (μ[f | MeasurableSpace.invariants T] x)) := by
  have hle := MeasurableSpace.invariants_le T
  have hg : StronglyMeasurable[MeasurableSpace.invariants T] (μ[f | MeasurableSpace.invariants T]) := stronglyMeasurable_condExp
  have hgT := MeasurableSpace.comp_eq_of_measurable_invariants hg.measurable
  have hf' : Integrable (hf.1.mk f) μ := hf.congr hf.1.ae_eq_mk
  have key := ae_tendsto_birkhoffAverage_zero hT (hf.1.stronglyMeasurable_mk.measurable.sub (hg.mono hle).measurable)
    (hf'.sub integrable_condExp) fun A hA hA' ↦ by
      simp only [Pi.sub_apply]
      rw [integral_sub hf'.integrableOn integrable_condExp.integrableOn, setIntegral_condExp hle hf ⟨hA, hA'⟩, sub_eq_zero]
      exact integral_congr_ae (ae_restrict_of_ae hf.1.ae_eq_mk.symm)
  have hall := ae_all_iff.2 fun n ↦ hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hf.1.ae_eq_mk n
  filter_upwards [key, hall] with x hx hx'
  have h1 := hx.add_const (μ[f | MeasurableSpace.invariants T] x)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [hx' n, birkhoffAverage_sub_apply, birkhoffAverage_apply_of_comp_eq ℝ hgT (Nat.cast_ne_zero.2 hn), sub_add_cancel]

/-- If `T` is ergodic for a probability measure `μ`, then the conditional expectation given the
invariant σ-field is the mean, almost everywhere. -/
theorem Ergodic.condExp_invariants_ae_eq [IsProbabilityMeasure μ] (hT : Ergodic T μ) {f : S → ℝ} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ ↦ ∫ x, f x ∂μ := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le T) hf (fun s _ _ ↦ integrableOn_const)
    (fun s hs _ ↦ ?_) aestronglyMeasurable_const).symm
  rcases hT.ae_empty_or_univ hs.1.nullMeasurableSet (.of_eq hs.2) with h | h
  · simp [setIntegral_congr_set h]
  · simp [setIntegral_congr_set h]

end Invariant

section PullBack

/-- The conditional expectation commutes with the pull-back along a measure preserving map between
probability spaces. -/
theorem condExp_comp_measurePreserving {Ω Ω' : Type*} {m₁ m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {π : Ω' → Ω} (hm₁ : m₁ ≤ m)
    (hπ : MeasurePreserving π P' P) {f : Ω → ℝ} (hf : Integrable f P) :
    P'[f ∘ π | m₁.comap π] =ᵐ[P'] P[f | m₁] ∘ π := by
  have hg : StronglyMeasurable[m₁] (P[f | m₁]) := stronglyMeasurable_condExp
  have hset {g : Ω → ℝ} (hg' : AEStronglyMeasurable g P) {A : Set Ω} (hA : MeasurableSet A) :
      ∫ x in π ⁻¹' A, g (π x) ∂P' = ∫ y in A, g y ∂P := by
    have h1 := setIntegral_map (μ := P') hA (hπ.map_eq.symm ▸ hg') hπ.measurable.aemeasurable
    rw [hπ.map_eq] at h1
    exact h1.symm
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((MeasurableSpace.comap_mono hm₁).trans hπ.measurable.comap_le)
    (hπ.integrable_comp_of_integrable hf) (fun s _ _ ↦ (hπ.integrable_comp_of_integrable integrable_condExp).integrableOn)
    (fun s hs _ ↦ ?_) (hg.comp_measurable (comap_measurable π)).aestronglyMeasurable).symm
  obtain ⟨A, hA, rfl⟩ := hs
  simp only [Function.comp_apply]
  rw [hset integrable_condExp.1 (hm₁ A hA), hset hf.1 (hm₁ A hA), setIntegral_condExp hm₁ hf hA]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], Theorem 25.6 (Birkhoff), almost sure convergence for an integrable real
function `f`, of any sign. -/
theorem ae_tendsto_inv_mul_sum_condExp_invariants [IsProbabilityMeasure P] {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S}
    (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) {f : S → ℝ} (hf : Integrable f (P.map ξ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] (ξ ω))) atTop
      (𝓝 (P[fun ω ↦ f (ξ ω) | (MeasurableSpace.invariants T).comap ξ] ω)) := by
  have : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  filter_upwards [ae_of_ae_map hξ.aemeasurable (MeasurePreserving.ae_tendsto_birkhoffAverage_condExp hT hf),
    condExp_comp_measurePreserving (MeasurableSpace.invariants_le T) (hξ.measurePreserving P) hf] with ω h1 h2
  exact (congrArg 𝓝 h2).symm ▸ h1

end PullBack

end Kallenberg.Internal.ErgodicTheory
