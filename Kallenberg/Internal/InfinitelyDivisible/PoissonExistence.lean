/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Auxiliary results ([kallenberg2021], existence of Poisson processes with σ-finite intensity)

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.Basic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg.Internal.InfinitelyDivisible

variable {S : Type} [MeasurableSpace S]

/-- The model space of the finite-intensity Poisson construction: `Sum.inl ()` is the zero case,
and `Sum.inr ω` carries an i.i.d. sequence of locations and a Poisson count. -/
abbrev FinModel (S : Type) : Type := Unit ⊕ ((ℕ → S) × ℕ)

/-- The normalized probability measure of a nonzero finite measure. -/
noncomputable def finProbNonzero (ν : Measure S) : Measure S :=
  (ν Set.univ)⁻¹ • ν

/-- The normalized probability measure of a nonzero finite measure is a probability measure. -/
theorem isProbabilityMeasure_finProbNonzero (ν : Measure S) [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    IsProbabilityMeasure (finProbNonzero ν) := by
  constructor
  rw [finProbNonzero, Measure.smul_apply, smul_eq_mul]
  have h0 : ν Set.univ ≠ 0 := by
    intro h
    apply hν
    ext B hB
    have hle : ν B ≤ ν Set.univ := measure_mono (Set.subset_univ B)
    rw [h] at hle
    simpa using le_antisymm hle zero_le
  exact ENNReal.inv_mul_cancel h0 (measure_ne_top ν _)

/-- A nonzero finite measure has nonzero total mass. -/
theorem measure_univ_ne_zero_of_ne_zero (ν : Measure S) [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    ν Set.univ ≠ 0 := by
  intro h
  apply hν
  ext B hB
  have hle : ν B ≤ ν Set.univ := measure_mono (Set.subset_univ B)
  rw [h] at hle
  simpa using le_antisymm hle zero_le

/-- The normalization of a nonzero finite measure scales the masses by the reciprocal total mass. -/
theorem toNNReal_measure_finProbNonzero (ν : Measure S) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (B : Set S) :
    (ν B).toNNReal = (ν Set.univ).toNNReal * ((finProbNonzero ν) B).toNNReal := by
  have h0 := measure_univ_ne_zero_of_ne_zero ν hν
  have hmul : ν Set.univ * (finProbNonzero ν) B = ν B := by
    rw [finProbNonzero, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h0 (measure_ne_top ν _), one_mul]
  rw [← hmul, ENNReal.toNNReal_mul]

/-- The probability measure on the nonzero finite model, before pushing to `FinModel`. -/
noncomputable def finBaseProb (ν : Measure S) [IsFiniteMeasure ν] (_hν : ν ≠ 0) :
    Measure ((ℕ → S) × ℕ) := by
  letI : IsProbabilityMeasure (finProbNonzero ν) := isProbabilityMeasure_finProbNonzero ν _hν
  exact (Measure.infinitePi (fun _ : ℕ ↦ finProbNonzero ν)).prod
    (poissonMeasure (ν Set.univ).toNNReal)

/-- The base measure of the nonzero finite model is a probability measure. -/
theorem isProbabilityMeasure_finBaseProb (ν : Measure S) [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    IsProbabilityMeasure (finBaseProb ν hν) := by
  unfold finBaseProb
  exact @Measure.prod.instIsProbabilityMeasure _ _ _ _
    (Measure.infinitePi (fun _ : ℕ ↦ finProbNonzero ν))
    (poissonMeasure (ν Set.univ).toNNReal)
    (@Measure.instIsProbabilityMeasureForallInfinitePi _ _ _
      (fun _ : ℕ ↦ finProbNonzero ν)
      (fun _ ↦ isProbabilityMeasure_finProbNonzero ν hν))
    inferInstance

/-- The probability measure of the finite-intensity Poisson model. -/
noncomputable def finP (ν : Measure S) [IsFiniteMeasure ν] : Measure (FinModel S) := by
  classical
  exact if h : ν = 0 then Measure.dirac (Sum.inl ())
    else (finBaseProb ν h).map Sum.inr

/-- The finite-intensity Poisson model has a probability measure. -/
theorem isProbabilityMeasure_finP (ν : Measure S) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (finP ν) := by
  unfold finP
  split_ifs with h
  · infer_instance
  · exact (Measure.isProbabilityMeasure_map_iff (f := Sum.inr) (by fun_prop)).2
      (isProbabilityMeasure_finBaseProb ν h)

instance finP_isProbabilityMeasure (ν : Measure S) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (finP ν) := isProbabilityMeasure_finP ν

/-- The number of points of the finite model falling in a set. -/
noncomputable def finCount (B : Set S) : FinModel S → ℕ := by
  classical
  exact Sum.elim (fun _ : Unit ↦ 0)
    (fun ω : (ℕ → S) × ℕ ↦ ∑ i ∈ Finset.range ω.2, if ω.1 i ∈ B then 1 else 0)

/-- The random measure of the finite-intensity Poisson model. -/
noncomputable def finEta : FinModel S → Measure S :=
  Sum.elim (fun _ : Unit ↦ 0)
    (fun ω : (ℕ → S) × ℕ ↦ ∑ i ∈ Finset.range ω.2, Measure.dirac (ω.1 i))

/-- The value of `finEta` on a measurable set is the number of points in that set. -/
theorem finEta_apply {B : Set S} (hB : MeasurableSet B) (o : FinModel S) :
    finEta o B = (finCount B o : ℝ≥0∞) := by
  cases o with
  | inl u => simp [finEta, finCount]
  | inr ω =>
    rw [finEta, Sum.elim_inr, Measure.finsetSum_apply, finCount, Sum.elim_inr]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : ω.1 i ∈ B
    · simp [Measure.dirac_apply', hB, hi]
    · simp [Measure.dirac_apply', hB, hi]

/-- A finite sum over an initial segment can be written as an extended sum. -/
theorem sum_range_eq_tsum_ite {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (k : ℕ) (f : ℕ → M) :
    (∑ i ∈ Finset.range k, f i) = ∑' i : ℕ, if i < k then f i else 0 := by
  rw [tsum_eq_sum (s := Finset.range k)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < k := Finset.mem_range.1 hi
    simp [hi']
  · intro i hi
    rw [Finset.mem_range, not_lt] at hi
    simp [hi]

/-- Measurability of a finite sum whose range is a measurable natural number. -/
theorem measurable_sum_range {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) {k : α → ℕ} (hk : Measurable k) :
    Measurable (fun x : α ↦ ∑ i ∈ Finset.range (k x), f i x) := by
  have hterm : ∀ i : ℕ, Measurable (fun x : α ↦ if i < k x then f i x else 0) := by
    intro i
    have hcond : MeasurableSet {x : α | i < k x} := measurableSet_Ioi.preimage hk
    exact Measurable.ite hcond (hf i) measurable_const
  have h := Measurable.tsum (L := SummationFilter.unconditional ℕ) hterm
  rw [show (fun x : α ↦ ∑ i ∈ Finset.range (k x), f i x) =
      fun x ↦ ∑' i : ℕ, if i < k x then f i x else 0 from by
    funext x; rw [sum_range_eq_tsum_ite]]
  exact h

/-- Measurability of a real-valued finite sum whose range is a measurable natural number. -/
theorem measurable_sum_range_real {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hf : ∀ i, Measurable (f i)) {k : α → ℕ} (hk : Measurable k) :
    Measurable (fun x : α ↦ ∑ i ∈ Finset.range (k x), f i x) := by
  have hterm : ∀ i : ℕ, Measurable (fun x : α ↦ if i < k x then f i x else 0) := by
    intro i
    have hcond : MeasurableSet {x : α | i < k x} := measurableSet_Ioi.preimage hk
    exact Measurable.ite hcond (hf i) measurable_const
  have h := Measurable.tsum (L := SummationFilter.unconditional ℕ) hterm
  rw [show (fun x : α ↦ ∑ i ∈ Finset.range (k x), f i x) =
      fun x ↦ ∑' i : ℕ, if i < k x then f i x else 0 from by
    funext x; rw [sum_range_eq_tsum_ite]]
  exact h

/-- The complex probability generating function of a Poisson law. -/
theorem integral_pow_poissonMeasure_complex (r : ℝ≥0) (s : ℂ) :
    ∫ k : ℕ, s ^ k ∂(poissonMeasure r) = cexp (r * (s - 1)) := by
  rw [integral_poissonMeasure]
  simp only [Complex.real_smul]
  calc
    ∑' k : ℕ, ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial : ℝ) : ℂ) * s ^ k =
        (Real.exp (-(r : ℝ)) : ℂ) * ∑' k : ℕ, (((r : ℂ) * s) ^ k / k.factorial) := by
      rw [← tsum_mul_left]
      congr 1
      ext k
      push_cast
      rw [mul_pow]
      ring
    _ = (Real.exp (-(r : ℝ)) : ℂ) * cexp ((r : ℂ) * s) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * s)).tsum_eq, Complex.exp_eq_exp_ℂ]
    _ = cexp ((r : ℂ) * (s - 1)) := by
      rw [ofReal_exp, ← Complex.exp_add]
      push_cast
      ring_nf

/-- A product of complex numbers where at most one factor differs from `1`. -/
theorem prod_eq_one_add_sum_sub_one {ι : Type*} [Fintype ι] (u : ι → ℂ)
    (h : ∀ i j, i ≠ j → u i = 1 ∨ u j = 1) :
    (∏ i, u i) = 1 + ∑ i, (u i - 1) := by
  classical
  by_cases hex : ∃ i, u i ≠ 1
  · obtain ⟨i0, hi0⟩ := hex
    have hother : ∀ i, i ≠ i0 → u i = 1 := fun i hi ↦ by
      rcases h i i0 hi with h1 | h2
      · exact h1
      · exact (hi0 h2).elim
    have hprod : (∏ i, u i) = u i0 := by
      simpa using Finset.prod_eq_single (s := Finset.univ) i0
        (fun i _ hi ↦ hother i hi) (fun hi ↦ (hi (Finset.mem_univ _)).elim)
    have hsum : (∑ i, (u i - 1)) = u i0 - 1 :=
      Finset.sum_eq_single (s := Finset.univ) i0
        (fun i _ hi ↦ by simp [hother i hi])
        (fun hi ↦ (hi (Finset.mem_univ _)).elim)
    rw [hprod, hsum]
    ring
  · push Not at hex
    simp [hex]

/-- The indicator of a set, valued in the complex numbers. -/
noncomputable def setInd (B : Set S) (c : ℂ) : S → ℂ := by
  classical
  exact fun x ↦ if x ∈ B then c else 0

/-- Integral of a constant on a measurable set, as a complex number. -/
theorem integral_setInd_complex {μ : Measure S} [IsFiniteMeasure μ] {B : Set S}
    (hB : MeasurableSet B) (c : ℂ) :
    ∫ x, setInd B c x ∂μ = (μ.real B : ℂ) * c := by
  classical
  have hfun : setInd B c = B.indicator (fun _ ↦ c) := by
    funext x
    by_cases hx : x ∈ B <;> simp [setInd, Set.indicator, hx]
  rw [hfun, integral_indicator hB, setIntegral_const, Complex.real_smul]

/-- The real indicator of a set. -/
noncomputable def indicatorR (B : Set S) (x : S) : ℝ := by
  classical
  exact if x ∈ B then (1 : ℝ) else 0

/-- The real-valued count of points in the nonzero finite model. -/
noncomputable def countR (B : Set S) (ω : (ℕ → S) × ℕ) : ℝ :=
  ∑ j ∈ Finset.range ω.2, indicatorR B (ω.1 j)

omit [MeasurableSpace S] in
/-- The real count of the nonzero finite model is the coercion of `finCount`. -/
theorem finCount_inr_cast (B : Set S) (ω : (ℕ → S) × ℕ) :
    (finCount B (Sum.inr ω) : ℝ) = countR B ω := by
  classical
  unfold finCount countR
  rw [Sum.elim_inr]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : ω.1 j ∈ B <;> simp [indicatorR, hj]

/-- `measureReal` agrees with the coercion of `toNNReal` for finite measures. -/
theorem measureReal_eq_toNNReal {μ : Measure S} [IsFiniteMeasure μ] (B : Set S) :
    μ.real B = ((μ B).toNNReal : ℝ) := by
  rw [measureReal_def]
  rfl

/-- The indicator of a measurable set is integrable for a finite measure. -/
theorem integrable_setInd_complex {μ : Measure S} [IsFiniteMeasure μ] {B : Set S}
    (hB : MeasurableSet B) (c : ℂ) : Integrable (setInd B c) μ := by
  classical
  have hfun : setInd B c = B.indicator (fun _ ↦ c) := by
    funext x
    by_cases hx : x ∈ B <;> simp [setInd, Set.indicator, hx]
  rw [hfun]
  exact (integrable_const c).indicator hB

/-- An integral of a product of one function evaluated at independent coordinates. -/
theorem integral_prod_range_infinitePi {μ : Measure S} [IsProbabilityMeasure μ]
    {𝕜 : Type*} [RCLike 𝕜] {f : S → 𝕜} (hf : Measurable f) (k : ℕ) :
    ∫ x : ℕ → S, ∏ j ∈ Finset.range k, f (x j) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))
      = (∫ s, f s ∂μ) ^ k := by
  classical
  let ι := Finset.range k
  let X : ι → (ℕ → S) → 𝕜 := fun j x ↦ f (x (j : ℕ))
  have hbase : iIndepFun (fun (i : ℕ) (x : ℕ → S) ↦ x i)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ : ℕ ↦ (id : S → S))
      (fun _ ↦ measurable_id)
  have hpre : iIndepFun (fun j : ι ↦ fun x : ℕ → S ↦ x (j : ℕ))
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
    hbase.precomp (g := fun (j : ι) ↦ (j : ℕ)) (fun a b hab ↦ Subtype.ext hab)
  have hX : iIndepFun X (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
    hpre.comp (fun _ ↦ f) (fun _ ↦ hf)
  have hXmeas : ∀ j : ι, AEStronglyMeasurable (X j) (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
    fun j ↦ (hf.comp (measurable_pi_apply (j : ℕ))).aestronglyMeasurable
  have hprod := hX.integral_fun_prod_eq_prod_integral hXmeas
  have hfac : ∀ j : ι, ∫ x : ℕ → S, X j x ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) =
      ∫ s, f s ∂μ := by
    intro j
    have hmeas : Measurable (Function.eval (j : ℕ) : (ℕ → S) → S) := measurable_pi_apply _
    have hmap := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) (j : ℕ)).map_eq
    have hAQ : AEStronglyMeasurable f
        (Measure.map (Function.eval (j : ℕ)) (Measure.infinitePi (fun _ : ℕ ↦ μ))) := by
      rw [hmap]
      exact hf.aestronglyMeasurable
    calc
      ∫ x : ℕ → S, X j x ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) =
          ∫ y, f y ∂(Measure.map (Function.eval (j : ℕ))
            (Measure.infinitePi (fun _ : ℕ ↦ μ))) := by
        exact (integral_map hmeas.aemeasurable hAQ).symm
      _ = ∫ s, f s ∂μ := by rw [hmap]
  calc
    ∫ x : ℕ → S, ∏ j ∈ Finset.range k, f (x j) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) =
        ∫ x : ℕ → S, ∏ j : ι, X j x ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
      congr 1
      funext x
      exact (Finset.prod_coe_sort ι (fun j ↦ f (x j))).symm
    _ = ∏ j : ι, ∫ x : ℕ → S, X j x ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) := hprod
    _ = ∏ j : ι, ∫ s, f s ∂μ := by simp_rw [hfac]
    _ = (∫ s, f s ∂μ) ^ k := by
      rw [Finset.prod_coe_sort ι (fun _ ↦ ∫ s, f s ∂μ), Finset.prod_const, Finset.card_range]

/-- The indicator `1_B` as a real-valued function is measurable. -/
theorem measurable_indicatorR {B : Set S} (hB : MeasurableSet B) : Measurable (indicatorR B) := by
  classical
  refine Measurable.ite hB measurable_const measurable_const

omit [MeasurableSpace S] in
/-- The real indicator times a complex constant is the complex indicator. -/
theorem indicatorR_mul_eq_setInd (B : Set S) (c : ℂ) (x : S) :
    (indicatorR B x : ℂ) * c = setInd B c x := by
  classical
  by_cases hx : x ∈ B <;> simp [indicatorR, setInd, hx]

omit [MeasurableSpace S] in
/-- The inner product with the embedding of a function into `EuclideanSpace`. -/
theorem inner_toLp_eq_sum (k : ℕ) (t : EuclideanSpace ℝ (Fin k)) (v : Fin k → ℝ) :
    ⟪t, WithLp.toLp 2 v⟫ = ∑ i : Fin k, t i * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- A measurable injective map into a space with measurable singletons is injective on measures
with countable domain. -/
theorem measure_map_injective_of_injective {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Countable α] {f : α → β} (hf : Function.Injective f)
    (hmeas : Measurable f) {μ ν : Measure α} (h : μ.map f = ν.map f) : μ = ν := by
  apply Measure.ext_of_singleton
  intro a
  have hsing : MeasurableSet ({f a} : Set β) := measurableSet_singleton _
  have h1 := congrArg (fun ρ : Measure β ↦ ρ {f a}) h
  rw [Measure.map_apply hmeas hsing, Measure.map_apply hmeas hsing] at h1
  have h2 : μ {a} = ν {a} := by
    simpa [Set.preimage_singleton, hf.eq_iff] using h1
  exact h2

omit [MeasurableSpace S] in
/-- The coordinatewise embedding of `ℕ^k` into `ℝ^k` is measurable. -/
theorem measurable_natCast_pi_real (k : ℕ) :
    Measurable (fun v : Fin k → ℕ ↦ fun i : Fin k ↦ (v i : ℝ)) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  exact measurable_from_nat.comp (measurable_pi_apply i)

omit [MeasurableSpace S] in
/-- The coordinatewise embedding of `ℕ^k` into `(ℝ≥0∞)^k` is measurable. -/
theorem measurable_natCast_pi_ennreal (k : ℕ) :
    Measurable (fun v : Fin k → ℕ ↦ fun i : Fin k ↦ (v i : ℝ≥0∞)) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  exact measurable_from_nat.comp (measurable_pi_apply i)

omit [MeasurableSpace S] in
/-- The coordinatewise embedding of `ℕ^k` into `ℝ^k` is injective. -/
theorem injective_natCast_pi_real (k : ℕ) :
    Function.Injective (fun v : Fin k → ℕ ↦ fun i : Fin k ↦ (v i : ℝ)) := by
  intro u v h
  funext i
  exact Nat.cast_injective (congrFun h i)

omit [MeasurableSpace S] in
/-- The coordinatewise embedding of `ℕ^k` into `(ℝ≥0∞)^k` is injective. -/
theorem injective_natCast_pi_ennreal (k : ℕ) :
    Function.Injective (fun v : Fin k → ℕ ↦ fun i : Fin k ↦ (v i : ℝ≥0∞)) := by
  intro u v h
  funext i
  exact Nat.cast_injective (congrFun h i)

omit [MeasurableSpace S] in
/-- The linear combination of counts in disjoint sets is a sum of weights over indices. -/
theorem sum_mul_countR (k : ℕ) (B : Fin k → Set S) (t : Fin k → ℝ)
    (ω : (ℕ → S) × ℕ) :
    (∑ i : Fin k, t i * countR (B i) ω) =
      ∑ j ∈ Finset.range ω.2, ∑ i : Fin k, t i * indicatorR (B i) (ω.1 j) := by
  simp_rw [countR, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [MeasurableSpace S] in
/-- The exponential of the weight of a point in disjoint sets is a sum of indicators. -/
theorem cexp_sum_weight_eq (k : ℕ) (B : Fin k → Set S)
    (hdisj : Pairwise (Function.onFun Disjoint B)) (t : Fin k → ℝ) (x : S) :
    cexp (Complex.ofReal (∑ i : Fin k, t i * indicatorR (B i) x) * I) =
      1 + ∑ i : Fin k, indicatorR (B i) x * (cexp (t i * I) - 1) := by
  classical
  push_cast
  rw [Finset.sum_mul, Complex.exp_sum]
  let u : Fin k → ℂ := fun i ↦ 1 + (indicatorR (B i) x : ℂ) * (cexp (t i * I) - 1)
  have hu : ∀ i : Fin k, cexp ((t i : ℂ) * (indicatorR (B i) x : ℂ) * I) = u i := by
    intro i
    by_cases hi : x ∈ B i
    · simp [u, indicatorR, hi]
    · simp [u, indicatorR, hi]
  simp_rw [hu]
  rw [prod_eq_one_add_sum_sub_one u]
  · simp [u]
  · intro i j hij
    by_cases hi : x ∈ B i
    · right
      have hnot : x ∉ B j := fun hj ↦ (Set.disjoint_left.1 (hdisj hij) hi) hj
      simp [u, indicatorR, hnot]
    · left; simp [u, indicatorR, hi]

/-- Integral of the exponential of a weight over a probability measure. -/
theorem integral_expWeight (μ : Measure S) [IsProbabilityMeasure μ] (k : ℕ)
    (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (t : Fin k → ℝ) :
    ∫ x : S, cexp (Complex.ofReal (∑ i : Fin k, t i * indicatorR (B i) x) * I) ∂μ
      = 1 + ∑ i : Fin k, (μ.real (B i) : ℂ) * (cexp (t i * I) - 1) := by
  classical
  let h : S → ℂ := fun x ↦ cexp (Complex.ofReal (∑ i : Fin k, t i * indicatorR (B i) x) * I)
  let g : Fin k → S → ℂ := fun i x ↦ setInd (B i) (cexp (t i * I) - 1) x
  have hh : h = fun x ↦ 1 + ∑ i : Fin k, g i x := by
    funext x
    simp only [h, g]
    rw [cexp_sum_weight_eq k B hdisj t x]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact indicatorR_mul_eq_setInd (B i) (cexp (t i * I) - 1) x
  have hg_int : ∀ i ∈ (Finset.univ : Finset (Fin k)), Integrable (g i) μ :=
    fun i _ ↦ integrable_setInd_complex (hB i) _
  have hg_sum_int : Integrable (fun x ↦ ∑ i : Fin k, g i x) μ :=
    integrable_finsetSum Finset.univ hg_int
  change ∫ x, h x ∂μ = _
  rw [hh]
  rw [integral_add (integrable_const 1) hg_sum_int]
  rw [integral_finsetSum Finset.univ hg_int]
  congr 1
  · rw [integral_const, Complex.real_smul]
    have hμ1 : μ.real Set.univ = 1 := by
      rw [measureReal_def]
      simp
    rw [hμ1]
    simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_setInd_complex (hB i) _

/-- The joint characteristic function of the finite base model. -/
theorem integral_finBase_joint_charFun (μ : Measure S) [IsProbabilityMeasure μ]
    (k : ℕ) (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (r : ℝ≥0) (t : Fin k → ℝ) :
    ∫ ω : (ℕ → S) × ℕ,
        cexp (Complex.ofReal (∑ i : Fin k, t i * countR (B i) ω) * I)
        ∂((Measure.infinitePi (fun _ : ℕ ↦ μ)).prod (poissonMeasure r))
      = cexp (∑ i : Fin k, ((r * (μ (B i)).toNNReal : ℝ≥0) : ℂ) * (cexp (t i * I) - 1)) := by
  classical
  let Q := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let K := poissonMeasure r
  let F : (ℕ → S) × ℕ → ℂ := fun ω ↦
    cexp (Complex.ofReal (∑ i : Fin k, t i * countR (B i) ω) * I)
  -- measurability and integrability of `F`
  have hcount_meas : ∀ i : Fin k, Measurable (countR (B i)) := by
    intro i
    have hf : ∀ j : ℕ, Measurable (fun ω : (ℕ → S) × ℕ ↦ indicatorR (B i) (ω.1 j)) := by
      intro j
      exact (measurable_indicatorR (hB i)).comp ((measurable_pi_apply j).comp measurable_fst)
    exact measurable_sum_range_real hf measurable_snd
  have hlin_meas : Measurable (fun ω : (ℕ → S) × ℕ ↦
      ∑ i : Fin k, t i * countR (B i) ω) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact measurable_const.mul (hcount_meas i)
  have hF_meas : Measurable F := by
    refine Complex.continuous_exp.measurable.comp ?_
    have hcast : Measurable (fun ω : (ℕ → S) × ℕ ↦
        Complex.ofReal (∑ i : Fin k, t i * countR (B i) ω)) :=
      Complex.ofRealCLM.continuous.measurable.comp hlin_meas
    exact hcast.mul measurable_const
  have hF_int : Integrable F (Q.prod K) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    have hnorm : ‖F ω‖ = 1 := by
      simp only [F]
      exact Complex.norm_exp_ofReal_mul_I (∑ i : Fin k, t i * countR (B i) ω)
    rw [hnorm]
  rw [show (Measure.infinitePi (fun _ : ℕ ↦ μ)).prod (poissonMeasure r) = Q.prod K from rfl]
  rw [integral_prod_symm F hF_int]
  -- inner integral
  let h : S → ℂ := fun s ↦ cexp (Complex.ofReal (∑ i : Fin k, t i * indicatorR (B i) s) * I)
  have hh_meas : Measurable h := by
    refine Complex.continuous_exp.measurable.comp ?_
    have hreal : Measurable (fun s : S ↦ ∑ i : Fin k, t i * indicatorR (B i) s) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_indicatorR (hB i))
    have hcast : Measurable (fun s : S ↦
        Complex.ofReal (∑ i : Fin k, t i * indicatorR (B i) s)) :=
      Complex.ofRealCLM.continuous.measurable.comp hreal
    exact hcast.mul measurable_const
  have hinner (n : ℕ) :
      ∫ x : ℕ → S, F (x, n) ∂Q =
        (1 + ∑ i : Fin k, (μ.real (B i) : ℂ) * (cexp (t i * I) - 1)) ^ n := by
    have hpoint : ∀ x : ℕ → S,
        F (x, n) = ∏ j ∈ Finset.range n, h (x j) := by
      intro x
      simp only [F, h]
      rw [sum_mul_countR]
      push_cast
      rw [Finset.sum_mul, Complex.exp_sum]
    calc
      ∫ x : ℕ → S, F (x, n) ∂Q =
          ∫ x : ℕ → S, ∏ j ∈ Finset.range n, h (x j) ∂Q := by
        congr 1
        funext x
        exact hpoint x
      _ = (∫ s : S, h s ∂μ) ^ n := by
        exact integral_prod_range_infinitePi hh_meas n
      _ = (1 + ∑ i : Fin k, (μ.real (B i) : ℂ) * (cexp (t i * I) - 1)) ^ n := by
        rw [integral_expWeight μ k B hB hdisj t]
  simp_rw [hinner]
  -- outer integral
  let s₀ : ℂ := 1 + ∑ i : Fin k, (μ.real (B i) : ℂ) * (cexp (t i * I) - 1)
  have houter : ∫ n : ℕ, s₀ ^ n ∂K = cexp ((r : ℂ) * (s₀ - 1)) :=
    integral_pow_poissonMeasure_complex r s₀
  rw [houter]
  congr 1
  have hsub : s₀ - 1 = ∑ i : Fin k, (μ.real (B i) : ℂ) * (cexp (t i * I) - 1) := by
    simp [s₀]
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measureReal_eq_toNNReal]
  push_cast
  ring

/-- The set of points of the finite model where the count in a measurable set takes a given value
is measurable. -/
theorem measurable_finCount {B : Set S} (hB : MeasurableSet B) :
    Measurable (finCount B) := by
  classical
  have hf : ∀ i : ℕ, Measurable (fun ω : (ℕ → S) × ℕ ↦
      if ω.1 i ∈ B then (1 : ℝ≥0∞) else 0) := by
    intro i
    have hmem : MeasurableSet {ω : (ℕ → S) × ℕ | ω.1 i ∈ B} :=
      hB.preimage ((measurable_pi_apply i).comp measurable_fst)
    exact Measurable.ite hmem measurable_const measurable_const
  have hsum' : Measurable (fun ω : (ℕ → S) × ℕ ↦
      (∑ i ∈ Finset.range ω.2, if ω.1 i ∈ B then (1 : ℝ≥0∞) else 0)) :=
    measurable_sum_range hf measurable_snd
  have hnat : Measurable (fun ω : (ℕ → S) × ℕ ↦
      ((∑ i ∈ Finset.range ω.2, if ω.1 i ∈ B then 1 else 0 : ℕ) : ℝ≥0∞)) := by
    have hfun : (fun ω : (ℕ → S) × ℕ ↦
        ((∑ i ∈ Finset.range ω.2, if ω.1 i ∈ B then 1 else 0 : ℕ) : ℝ≥0∞)) =
        (fun ω ↦ ∑ i ∈ Finset.range ω.2, if ω.1 i ∈ B then (1 : ℝ≥0∞) else 0) := by
      funext ω
      push_cast
      rfl
    rw [hfun]
    exact hsum'
  have hfull : Measurable (Sum.elim (fun _ : Unit ↦ (0 : ℝ≥0∞))
      (fun ω : (ℕ → S) × ℕ ↦
        ((∑ i ∈ Finset.range ω.2, if ω.1 i ∈ B then 1 else 0 : ℕ) : ℝ≥0∞))) :=
    Measurable.sumElim measurable_const hnat
  have hcast : Measurable (fun o : FinModel S ↦ (finCount B o : ℝ≥0∞)) := by
    have hfun : (fun o : FinModel S ↦ (finCount B o : ℝ≥0∞)) =
        Sum.elim (fun _ : Unit ↦ (0 : ℝ≥0∞))
          (fun ω : (ℕ → S) × ℕ ↦
            ((∑ i ∈ Finset.range ω.2, if ω.1 i ∈ B then 1 else 0 : ℕ) : ℝ≥0∞)) := by
      funext o
      cases o with
      | inl u => simp [finCount]
      | inr ω => simp [finCount]
    rw [hfun]
    exact hfull
  exact (MeasurableEmbedding.natCast (α := ℝ≥0∞)).measurable_comp_iff.1 hcast

/-- The random measure of the finite model is measurable. -/
theorem finEta_measurable : Measurable (finEta (S := S)) := by
  refine Measure.measurable_of_measurable_coe finEta fun B hB ↦ ?_
  have hfun : (fun o : FinModel S ↦ finEta o B) = fun o ↦ (finCount B o : ℝ≥0∞) := by
    funext o
    exact finEta_apply hB o
  rw [hfun]
  exact (measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_finCount hB)

/-- The characteristic function of the real count vector of the finite model. -/
theorem charFun_fin_countVec (ν : Measure S) [IsFiniteMeasure ν] (k : ℕ)
    (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (t : EuclideanSpace ℝ (Fin k)) :
    charFun (((finP ν).map (fun o : FinModel S ↦ fun i : Fin k ↦ (finCount (B i) o : ℝ))).map
        (WithLp.toLp 2)) t
      = cexp (∑ i : Fin k, ((ν (B i)).toNNReal : ℂ) * (cexp (t i * I) - 1)) := by
  classical
  let cvec : FinModel S → (Fin k → ℝ) := fun o i ↦ (finCount (B i) o : ℝ)
  have hcvec_meas : Measurable cvec := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    exact measurable_from_nat.comp (measurable_finCount (hB i))
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin k) ↦ cexp (⟪y, t⟫ * I)) := by fun_prop
  by_cases hν : ν = 0
  · rw [show finP ν = Measure.dirac (Sum.inl ()) from by simp [finP, hν]]
    rw [Measure.map_map htoLp_meas hcvec_meas]
    rw [charFun_apply, integral_map (htoLp_meas.comp hcvec_meas).aemeasurable
      hcont.aestronglyMeasurable]
    have hsm : StronglyMeasurable (fun o : FinModel S ↦
        cexp (⟪(WithLp.toLp 2 ∘ cvec) o, t⟫ * I)) :=
      (hcont.measurable.comp (htoLp_meas.comp hcvec_meas)).stronglyMeasurable
    rw [integral_dirac' _ _ hsm]
    simp [cvec, finCount, hν]
    rw [show WithLp.toLp 2 (fun _ : Fin k => (0 : ℝ)) = 0 from rfl]
    simp
  · let Pbase : Measure ((ℕ → S) × ℕ) := finBaseProb ν hν
    have hP : finP ν = Pbase.map Sum.inr := by simp [finP, hν, Pbase]
    let φ : (ℕ → S) × ℕ → EuclideanSpace ℝ (Fin k) :=
      fun ω ↦ WithLp.toLp 2 (cvec (Sum.inr ω))
    have hφ_meas : Measurable φ := htoLp_meas.comp (hcvec_meas.comp measurable_inr)
    have hmap : (((Pbase.map Sum.inr).map cvec).map (WithLp.toLp 2)) = Pbase.map φ := by
      rw [Measure.map_map htoLp_meas hcvec_meas,
        Measure.map_map (htoLp_meas.comp hcvec_meas) measurable_inr]
      rfl
    rw [hP, hmap, charFun_apply]
    rw [integral_map hφ_meas.aemeasurable hcont.aestronglyMeasurable]
    have hcongr :
        ∫ ω : (ℕ → S) × ℕ, cexp (⟪φ ω, t⟫ * I) ∂Pbase =
          ∫ ω : (ℕ → S) × ℕ,
            cexp (Complex.ofReal (∑ i : Fin k, t i * countR (B i) ω) * I) ∂Pbase := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [φ, cvec]
      rw [real_inner_comm, inner_toLp_eq_sum]
      have hsum : (∑ i : Fin k, t.ofLp i * cvec (Sum.inr ω) i) =
          ∑ i : Fin k, t.ofLp i * countR (B i) ω := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change t.ofLp i * (finCount (B i) (Sum.inr ω) : ℝ) = t.ofLp i * countR (B i) ω
        rw [finCount_inr_cast]
      rw [hsum]
    rw [hcongr]
    have hPbase : Pbase = (Measure.infinitePi (fun _ : ℕ ↦ finProbNonzero ν)).prod
        (poissonMeasure (ν Set.univ).toNNReal) := rfl
    rw [hPbase]
    have hbase := @integral_finBase_joint_charFun S _ (finProbNonzero ν)
      (isProbabilityMeasure_finProbNonzero ν hν) k B hB hdisj (ν Set.univ).toNNReal t
    rw [hbase]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toNNReal_measure_finProbNonzero ν hν (B i)]

/-- The joint law of the counts in finitely many disjoint sets for a finite measure. -/
theorem hasLaw_fin_joint (ν : Measure S) [IsFiniteMeasure ν] (k : ℕ)
    (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    HasLaw (fun o : FinModel S ↦ fun i : Fin k ↦ finEta o (B i))
      (Measure.pi (fun i : Fin k ↦
        (poissonMeasure (ν (B i)).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞)))) (finP ν) := by
  classical
  let countVec : FinModel S → (Fin k → ℕ) := fun o i ↦ finCount (B i) o
  let toR : (Fin k → ℕ) → (Fin k → ℝ) := fun v i ↦ (v i : ℝ)
  let toEnn : (Fin k → ℕ) → (Fin k → ℝ≥0∞) := fun v i ↦ (v i : ℝ≥0∞)
  have hcount_meas : Measurable countVec := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    exact measurable_finCount (hB i)
  have htoEnn_meas : Measurable toEnn := measurable_natCast_pi_ennreal k
  have htoR_meas : Measurable toR := measurable_natCast_pi_real k
  let μPiEnn : Measure (Fin k → ℝ≥0∞) :=
    Measure.pi (fun i : Fin k ↦ (poissonMeasure (ν (B i)).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞)))
  let μPiNat : Measure (Fin k → ℕ) :=
    Measure.pi (fun i : Fin k ↦ poissonMeasure (ν (B i)).toNNReal)
  have hμPiEnn : μPiNat.map toEnn = μPiEnn := by
    simpa [μPiNat, μPiEnn, toEnn] using
      (Measure.pi_map_pi (f := fun (_ : Fin k) ↦ (Nat.cast : ℕ → ℝ≥0∞))
        (by intro i; exact measurable_from_nat.aemeasurable))
  have hnat_eq : (finP ν).map countVec = μPiNat := by
    apply measure_map_injective_of_injective (f := toR)
      (injective_natCast_pi_real k) htoR_meas
    have hL : ((finP ν).map countVec).map toR =
        (finP ν).map (fun o : FinModel S ↦ fun i : Fin k ↦ (finCount (B i) o : ℝ)) := by
      rw [Measure.map_map htoR_meas hcount_meas]
      rfl
    have hR : μPiNat.map toR =
        Measure.pi (fun i : Fin k ↦
          (poissonMeasure (ν (B i)).toNNReal).map (fun n : ℕ ↦ (n : ℝ))) := by
      simpa [μPiNat, toR] using
        (Measure.pi_map_pi (f := fun (_ : Fin k) ↦ (Nat.cast : ℕ → ℝ))
          (by intro i; exact measurable_from_nat.aemeasurable))
    rw [hL, hR]
    refine (charFun_eq_pi_iff (E := fun _ : Fin k => ℝ)
      (μ := fun i : Fin k ↦ (poissonMeasure (ν (B i)).toNNReal).map (fun n : ℕ ↦ (n : ℝ)))
      (ν := (finP ν).map (fun o : FinModel S ↦ fun i : Fin k ↦ (finCount (B i) o : ℝ)))).mp ?_
    intro t
    rw [charFun_fin_countVec ν k B hB hdisj t]
    have hprod :
        (∏ i : Fin k, charFun ((poissonMeasure (ν (B i)).toNNReal).map (fun n : ℕ ↦ (n : ℝ))) (t i)) =
          cexp (∑ i : Fin k, ((ν (B i)).toNNReal : ℂ) * (cexp (t i * I) - 1)) := by
      have hpi : ∀ i : Fin k,
          charFun ((poissonMeasure (ν (B i)).toNNReal).map (fun n : ℕ ↦ (n : ℝ))) (t i) =
            cexp (((ν (B i)).toNNReal : ℂ) * (cexp (t i * I) - 1)) := by
        intro i
        exact charFun_map_cast_poissonMeasure (ν (B i)).toNNReal (t i)
      simp_rw [hpi]
      rw [← Complex.exp_sum]
    exact hprod.symm
  have hmeas_X : Measurable (fun o : FinModel S ↦ fun i : Fin k ↦ finEta o (B i)) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    exact (Measure.measurable_coe (hB i)).comp finEta_measurable
  refine ⟨hmeas_X.aemeasurable, ?_⟩
  have hfun : (fun o : FinModel S ↦ fun i : Fin k ↦ finEta o (B i)) =
      toEnn ∘ countVec := by
    funext o i
    simp only [Function.comp_apply, toEnn, countVec]
    rw [finEta_apply (hB i) o]
  rw [hfun, ← Measure.map_map htoEnn_meas hcount_meas, hnat_eq, hμPiEnn]

/-- The law of the count in one measurable set for a finite measure. -/
theorem hasLaw_fin_apply (ν : Measure S) [IsFiniteMeasure ν] {B : Set S} (hB : MeasurableSet B) :
    HasLaw (fun o : FinModel S ↦ finEta o B)
      ((poissonMeasure (ν B).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞))) (finP ν) := by
  classical
  let μ0 : Measure ℝ≥0∞ := (poissonMeasure (ν B).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞))
  have hdisj : Pairwise (Function.onFun Disjoint (fun _ : Fin 1 ↦ B)) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hjoint := hasLaw_fin_joint ν 1 (fun _ : Fin 1 ↦ B) (fun _ ↦ hB) hdisj
  have hEval : HasLaw (Function.eval (0 : Fin 1)) μ0 (Measure.pi (fun _ : Fin 1 ↦ μ0)) := by
    refine ⟨(measurePreserving_eval (fun _ : Fin 1 ↦ μ0) (0 : Fin 1)).measurable.aemeasurable, ?_⟩
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ μ0) (0 : Fin 1)).map_eq
  have hcomp := hEval.comp hjoint
  simpa [Function.comp_def, μ0] using hcomp

/-- Independence of the counts in finitely many disjoint sets for a finite measure. -/
theorem iIndepFun_fin_apply (ν : Measure S) [IsFiniteMeasure ν] (k : ℕ)
    (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun (i : Fin k) (o : FinModel S) ↦ finEta o (B i)) (finP ν) := by
  have hjoint := hasLaw_fin_joint ν k B hB hdisj
  have hmeas : ∀ i : Fin k, AEMeasurable (fun o : FinModel S ↦ finEta o (B i)) (finP ν) :=
    fun i ↦ ((Measure.measurable_coe (hB i)).comp finEta_measurable).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas]
  have hmarg : ∀ i : Fin k, (finP ν).map (fun o : FinModel S ↦ finEta o (B i)) =
      (poissonMeasure (ν (B i)).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞)) := fun i ↦
    (hasLaw_fin_apply ν (hB i)).map_eq
  simp_rw [hmarg]
  exact hjoint.map_eq

/-! ### The countably additive partition and the σ-finite model -/

/-- The measurable partition of `S` associated with a σ-finite measure. -/
noncomputable def part (ν : Measure S) [SigmaFinite ν] (n : ℕ) : Set S :=
  disjointed (spanningSets ν) n

/-- Each partition piece is measurable. -/
theorem measurableSet_part (ν : Measure S) [SigmaFinite ν] (n : ℕ) :
    MeasurableSet (part ν n) :=
  MeasurableSet.disjointed (measurableSet_spanningSets ν) n

/-- The partition pieces are pairwise disjoint. -/
theorem disjoint_part (ν : Measure S) [SigmaFinite ν] :
    Pairwise (Function.onFun Disjoint (part ν)) :=
  disjoint_disjointed (spanningSets ν)

/-- The partition pieces cover `S`. -/
theorem iUnion_part (ν : Measure S) [SigmaFinite ν] : ⋃ n, part ν n = Set.univ := by
  unfold part
  rw [iUnion_disjointed, iUnion_spanningSets]

/-- Each partition piece has finite measure. -/
theorem measure_part_lt_top (ν : Measure S) [SigmaFinite ν] (n : ℕ) :
    ν (part ν n) < ∞ :=
  (measure_mono (disjointed_subset (spanningSets ν) n)).trans_lt (measure_spanningSets_lt_top ν n)

/-- The restricted measures on the partition pieces have finite total mass. -/
instance part_restrict_isFiniteMeasure (ν : Measure S) [SigmaFinite ν] (n : ℕ) :
    IsFiniteMeasure (ν.restrict (part ν n)) where
  measure_univ_lt_top := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_part_lt_top ν n

/-- The sum of the restricted measures on the partition pieces is `ν`. -/
theorem sum_restrict_part (ν : Measure S) [SigmaFinite ν] :
    Measure.sum (fun n ↦ ν.restrict (part ν n)) = ν := by
  simpa [part] using sum_restrict_disjointed_spanningSets ν ν

/-- The probability measure of the σ-finite construction. -/
noncomputable def sigmaP (ν : Measure S) [SigmaFinite ν] : Measure (ℕ → FinModel S) :=
  Measure.infinitePi (fun n ↦ finP (ν.restrict (part ν n)))

/-- The random measure of the σ-finite construction. -/
noncomputable def sigmaEta {S : Type} [MeasurableSpace S] (ω : ℕ → FinModel S) : Measure S :=
  Measure.sum (fun n ↦ finEta (ω n))

/-- The σ-finite random measure is measurable. -/
theorem sigmaEta_measurable {S : Type} [MeasurableSpace S] :
    Measurable (sigmaEta (S := S)) := by
  refine Measure.measurable_of_measurable_coe sigmaEta fun B hB ↦ ?_
  have hterm : ∀ n : ℕ, Measurable (fun ω : ℕ → FinModel S ↦ finEta (ω n) B) := fun n ↦
    (Measure.measurable_coe hB).comp (finEta_measurable.comp (measurable_pi_apply n))
  have htsum : Measurable (fun ω : ℕ → FinModel S ↦ ∑' n : ℕ, finEta (ω n) B) :=
    Measurable.tsum (L := SummationFilter.unconditional ℕ) hterm
  have hfun : (fun ω : ℕ → FinModel S ↦ sigmaEta ω B) =
      fun ω ↦ ∑' n : ℕ, finEta (ω n) B := by
    funext ω
    exact Measure.sum_apply (fun n ↦ finEta (ω n)) hB
  rw [hfun]
  exact htsum

/-- The Poisson law on `ℝ≥0∞` with rate `r` as a bundled probability measure. -/
noncomputable def poissonPM (r : ℝ≥0) : ProbabilityMeasure ℝ≥0∞ :=
  ⟨(poissonMeasure r).map (fun n : ℕ ↦ (n : ℝ≥0∞)), inferInstance⟩

/-- Weak convergence of Poisson laws on `ℝ≥0∞` when the rates converge. -/
theorem tendsto_poissonMeasure_probabilityMeasure {α : Type*} {l : Filter α}
    {r : α → ℝ≥0} {r₀ : ℝ≥0} (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun a ↦ poissonPM (r a)) l (𝓝 (poissonPM r₀)) := by
  rw [ENNReal.tendsto_probabilityMeasure_iff_expNeg_pow]
  intro k
  have hIntegral (c : ℝ≥0) :
      ∫ x : ℝ≥0∞, ENNReal.expNeg x ^ k ∂(poissonPM c : Measure ℝ≥0∞) =
        Real.exp ((c : ℝ) * (Real.exp (-(k : ℝ)) - 1)) := by
    change ∫ x : ℝ≥0∞, ENNReal.expNeg x ^ k
      ∂((poissonMeasure c).map (fun n : ℕ ↦ (n : ℝ≥0∞))) = _
    rw [integral_map (f := fun x : ℝ≥0∞ ↦ x.expNeg ^ k)
      (measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ≥0∞))).aemeasurable
      ((ENNReal.expNegBCF.continuous.pow k).aestronglyMeasurable)]
    exact integral_expNeg_pow_poissonMeasure c k
  simp_rw [hIntegral]
  have hrR : Tendsto (fun a ↦ ((r a : ℝ≥0) : ℝ)) l (𝓝 ((r₀ : ℝ≥0) : ℝ)) :=
    NNReal.tendsto_coe.2 hr
  have hlim : Tendsto (fun a ↦ ((r a : ℝ≥0) : ℝ) * (Real.exp (-(k : ℝ)) - 1)) l
      (𝓝 (((r₀ : ℝ≥0) : ℝ) * (Real.exp (-(k : ℝ)) - 1))) :=
    hrR.mul tendsto_const_nhds
  exact (Real.continuous_exp.tendsto _).comp hlim

/-- The embedding of `ℝ^k` into `EuclideanSpace ℝ (Fin k)` is measurable. -/
theorem measurable_toLp_real (k : ℕ) :
    Measurable (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).measurable

/-- The projection of `EuclideanSpace ℝ (Fin k)` onto `ℝ^k` is measurable. -/
theorem measurable_ofLp_real (k : ℕ) :
    Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ)) :=
  (PiLp.continuous_ofLp 2 (fun _ : Fin k => ℝ)).measurable

/-- The probability measure of the `m`-th piece of the σ-finite construction. -/
noncomputable def sigmaPartP (ν : Measure S) [SigmaFinite ν] (m : ℕ) : Measure (FinModel S) :=
  finP (ν.restrict (part ν m))

instance sigmaPartP_isProbabilityMeasure (ν : Measure S) [SigmaFinite ν] (m : ℕ) :
    IsProbabilityMeasure (sigmaPartP ν m) := finP_isProbabilityMeasure _

instance sigmaP_isProbabilityMeasure (ν : Measure S) [SigmaFinite ν] :
    IsProbabilityMeasure (sigmaP ν) := by
  unfold sigmaP
  infer_instance

/-- The rate of the `m`-th piece of the partition on a set `B`. -/
noncomputable def partRate (ν : Measure S) [SigmaFinite ν] (m : ℕ) (B : Set S) : ℝ≥0 :=
  ((ν.restrict (part ν m)) B).toNNReal

/-- Partial sums of the partition rates converge to the total rate. -/
theorem tendsto_sum_partRate (ν : Measure S) [SigmaFinite ν] {B : Set S} (hB : MeasurableSet B)
    (hfin : ν B ≠ ∞) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, partRate ν m B) atTop (𝓝 ((ν B).toNNReal)) := by
  have hsum_enn : (∑' m : ℕ, (ν.restrict (part ν m)) B) = ν B := by
    rw [← Measure.sum_apply _ hB, sum_restrict_part]
  have hterm_ne_top : ∀ m : ℕ, (ν.restrict (part ν m)) B ≠ ∞ := by
    intro m
    rw [Measure.restrict_apply hB]
    exact ne_of_lt ((measure_mono Set.inter_subset_right).trans_lt (measure_part_lt_top ν m))
  have hsum_nn : (∑' m : ℕ, partRate ν m B) = (ν B).toNNReal := by
    simp only [partRate]
    rw [← ENNReal.tsum_toNNReal_eq hterm_ne_top, hsum_enn]
  have hsummable : Summable (fun m : ℕ ↦ partRate ν m B) := by
    refine ENNReal.summable_toNNReal_of_tsum_ne_top ?_
    rw [hsum_enn]
    exact hfin
  have ht := hsummable.hasSum.tendsto_sum_nat
  rwa [hsum_nn] at ht

/-- The `m`-th vector of finite counts in the σ-finite construction, embedded into Euclidean space.
-/
noncomputable abbrev partVec {S : Type} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S) (m : ℕ)
    (ω : ℕ → FinModel S) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ (finCount (B i) (ω m) : ℝ))

/-- The partial sum vector of finite counts over the first `N` partition pieces. -/
noncomputable abbrev partSumVec {S : Type} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S) (N : ℕ)
    (ω : ℕ → FinModel S) : EuclideanSpace ℝ (Fin k) :=
  ∑ m ∈ Finset.range N, partVec B m ω

/-- The `ℕ`-valued counts over the first `N` partition pieces. -/
noncomputable abbrev partCount {S : Type} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S) (N : ℕ)
    (ω : ℕ → FinModel S) : Fin k → ℕ :=
  fun i ↦ ∑ m ∈ Finset.range N, finCount (B i) (ω m)

/-- The embedding of the partial count vector into Euclidean space is the partial sum of vectors. -/
theorem toLp_partCount {S : Type} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S) (N : ℕ)
    (ω : ℕ → FinModel S) :
    WithLp.toLp 2 (fun i : Fin k ↦ (partCount B N ω i : ℝ)) = partSumVec B N ω := by
  ext i
  simp [partSumVec, partCount, partVec]

/-- The `m`-th vector of finite counts is measurable. -/
theorem measurable_partVec {S : Type} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S)
    (hB : ∀ i, MeasurableSet (B i)) (m : ℕ) :
    Measurable (partVec B m) := by
  refine (measurable_toLp_real k).comp ?_
  refine measurable_pi_iff.2 fun i ↦ ?_
  exact measurable_from_nat.comp ((measurable_finCount (hB i)).comp (measurable_pi_apply m))

/-- The partial sum vector of finite counts is measurable. -/
theorem measurable_partSumVec {S : Type} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S)
    (hB : ∀ i, MeasurableSet (B i)) (N : ℕ) :
    Measurable (partSumVec B N) := by
  have hsum : Measurable (fun ω : ℕ → FinModel S ↦
      ∑ m ∈ Finset.range N, partVec B m ω) :=
    Finset.measurable_sum (Finset.range N) fun m _ ↦ measurable_partVec B hB m
  exact hsum

/-- The partial count vector is measurable. -/
theorem measurable_partCount {S : Type} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S)
    (hB : ∀ i, MeasurableSet (B i)) (N : ℕ) :
    Measurable (partCount B N) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  refine Finset.measurable_sum (Finset.range N) fun m _ ↦ ?_
  exact (measurable_finCount (hB i)).comp (measurable_pi_apply m)

/-- The characteristic function of one partition-piece count vector. -/
theorem charFun_partVec (ν : Measure S) [SigmaFinite ν] (k : ℕ)
    (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (m : ℕ)
    (t : EuclideanSpace ℝ (Fin k)) :
    charFun ((sigmaP ν).map (partVec B m)) t =
      cexp (∑ i : Fin k, (partRate ν m (B i) : ℂ) * (cexp (t i * I) - 1)) := by
  classical
  let v : FinModel S → EuclideanSpace ℝ (Fin k) :=
    fun o ↦ WithLp.toLp 2 (fun i : Fin k ↦ (finCount (B i) o : ℝ))
  have hv_meas : Measurable v := by
    refine (measurable_toLp_real k).comp ?_
    refine measurable_pi_iff.2 fun i ↦ ?_
    exact measurable_from_nat.comp (measurable_finCount (hB i))
  have hmap_eval : (sigmaP ν).map (Function.eval m) = sigmaPartP ν m :=
    Measure.infinitePi_map_eval (fun m ↦ sigmaPartP ν m) m
  have hfun : partVec B m = v ∘ Function.eval m := rfl
  rw [hfun, ← Measure.map_map hv_meas (measurable_pi_apply m), hmap_eval]
  have hv_eq : v = (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) ∘
      (fun o : FinModel S ↦ fun i : Fin k ↦ (finCount (B i) o : ℝ)) := rfl
  have hcvec_meas : Measurable (fun o : FinModel S ↦
      fun i : Fin k ↦ (finCount (B i) o : ℝ)) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    exact measurable_from_nat.comp (measurable_finCount (hB i))
  change charFun ((finP (ν.restrict (part ν m))).map v) t = _
  rw [hv_eq, ← Measure.map_map (measurable_toLp_real k) hcvec_meas]
  rw [charFun_fin_countVec (ν.restrict (part ν m)) k B hB hdisj t]
  congr 1

/-- The count vectors of the partition pieces are independent. -/
theorem iIndepFun_partVec (ν : Measure S) [SigmaFinite ν] {k : ℕ} (B : Fin k → Set S)
    (hB : ∀ i, MeasurableSet (B i)) :
    iIndepFun (partVec B) (sigmaP ν) := by
  classical
  let v : FinModel S → EuclideanSpace ℝ (Fin k) :=
    fun o ↦ WithLp.toLp 2 (fun i : Fin k ↦ (finCount (B i) o : ℝ))
  have hv_meas : Measurable v := by
    refine (measurable_toLp_real k).comp ?_
    refine measurable_pi_iff.2 fun i ↦ ?_
    exact measurable_from_nat.comp (measurable_finCount (hB i))
  have hbase : iIndepFun (fun (m : ℕ) (ω : ℕ → FinModel S) ↦ v (ω m))
      (Measure.infinitePi (fun m : ℕ ↦ sigmaPartP ν m)) :=
    iIndepFun_infinitePi (P := fun m : ℕ ↦ sigmaPartP ν m) (X := fun _ : ℕ ↦ v)
      (fun _ ↦ hv_meas)
  simpa [partVec, v, sigmaP, sigmaPartP] using hbase

/-- The joint law of the counts in finitely many disjoint sets over the first `N` pieces of the
σ-finite construction. -/
theorem hasLaw_sigmaPartial_joint (ν : Measure S) [SigmaFinite ν] (k : ℕ)
    (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (N : ℕ) :
    HasLaw (fun ω : ℕ → FinModel S ↦ fun i : Fin k ↦
        ∑ m ∈ Finset.range N, finEta (ω m) (B i))
      (Measure.pi (fun i : Fin k ↦
        (poissonMeasure (∑ m ∈ Finset.range N, partRate ν m (B i))).map
          (fun n : ℕ ↦ (n : ℝ≥0∞)))) (sigmaP ν) := by
  classical
  let μR : Fin k → Measure ℝ := fun i ↦
    (poissonMeasure (∑ m ∈ Finset.range N, partRate ν m (B i))).map (fun n : ℕ ↦ (n : ℝ))
  let μNat : Fin k → Measure ℕ := fun i ↦
    poissonMeasure (∑ m ∈ Finset.range N, partRate ν m (B i))
  let μEnn : Fin k → Measure ℝ≥0∞ := fun i ↦
    (poissonMeasure (∑ m ∈ Finset.range N, partRate ν m (B i))).map (fun n : ℕ ↦ (n : ℝ≥0∞))
  let toR : (Fin k → ℕ) → (Fin k → ℝ) := fun v i ↦ (v i : ℝ)
  let toEnn : (Fin k → ℕ) → (Fin k → ℝ≥0∞) := fun v i ↦ (v i : ℝ≥0∞)
  have htoR_meas : Measurable toR := measurable_natCast_pi_real k
  have htoEnn_meas : Measurable toEnn := measurable_natCast_pi_ennreal k
  have hpart_meas : Measurable (partCount B N) := measurable_partCount B hB N
  have hsum_meas : Measurable (partSumVec B N) := measurable_partSumVec B hB N
  -- characteristic functions on Euclidean space
  have hEuclid : (sigmaP ν).map (partSumVec B N) =
      (Measure.pi μR).map (WithLp.toLp 2) := by
    apply Measure.ext_of_charFun
    funext t
    have hL : charFun ((sigmaP ν).map (partSumVec B N)) t =
        cexp (∑ i : Fin k, ((∑ m ∈ Finset.range N, partRate ν m (B i) : ℝ≥0) : ℂ) *
          (cexp (t i * I) - 1)) := by
      have hind : iIndepFun (((Finset.range N).restrict (partVec B))) (sigmaP ν) :=
        (iIndepFun_partVec ν B hB).restrict (Finset.range N)
      have hXmeas : ∀ m ∈ Finset.range N, AEMeasurable (partVec B m) (sigmaP ν) :=
        fun m _ ↦ (measurable_partVec B hB m).aemeasurable
      have hsum_fun : partSumVec B N = fun ω ↦ ∑ m ∈ Finset.range N, partVec B m ω := rfl
      rw [hsum_fun, iIndepFun.charFun_map_fun_finsetSum_eq_prod hXmeas hind]
      rw [Finset.prod_apply]
      rw [Finset.prod_congr rfl fun m _ ↦ charFun_partVec ν k B hB hdisj m t]
      rw [← Complex.exp_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      push_cast
      rfl
    have hR : charFun ((Measure.pi μR).map (WithLp.toLp 2)) t =
        cexp (∑ i : Fin k, ((∑ m ∈ Finset.range N, partRate ν m (B i) : ℝ≥0) : ℂ) *
          (cexp (t i * I) - 1)) := by
      rw [charFun_pi]
      have hprod : (∏ i : Fin k, charFun (μR i) (t i)) =
          ∏ i : Fin k, cexp (((∑ m ∈ Finset.range N, partRate ν m (B i) : ℝ≥0) : ℂ) *
            (cexp (t i * I) - 1)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        change charFun ((poissonMeasure (∑ m ∈ Finset.range N, partRate ν m (B i))).map
          (fun n : ℕ ↦ (n : ℝ))) (t i) = _
        exact charFun_map_cast_poissonMeasure _ (t i)
      rw [hprod, ← Complex.exp_sum]
    rw [hL, hR]
  -- descend to `Fin k → ℝ`
  have hofLp_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ)) :=
    measurable_ofLp_real k
  have hlawR : (sigmaP ν).map (fun ω i ↦ (partCount B N ω i : ℝ)) = Measure.pi μR := by
    have h1 : ((sigmaP ν).map (partSumVec B N)).map WithLp.ofLp =
        (sigmaP ν).map (fun ω i ↦ (partCount B N ω i : ℝ)) := by
      rw [Measure.map_map hofLp_meas hsum_meas]
      congr 1
      funext ω
      rw [Function.comp_apply, ← toLp_partCount B N ω]
    have h2 : ((Measure.pi μR).map (WithLp.toLp 2)).map WithLp.ofLp = Measure.pi μR := by
      rw [Measure.map_map hofLp_meas (measurable_toLp_real k)]
      have hid : WithLp.ofLp ∘ (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) = id := rfl
      rw [hid, Measure.map_id]
    calc
      (sigmaP ν).map (fun ω i ↦ (partCount B N ω i : ℝ))
          = ((sigmaP ν).map (partSumVec B N)).map WithLp.ofLp := h1.symm
      _ = (((Measure.pi μR).map (WithLp.toLp 2)).map WithLp.ofLp) := by rw [hEuclid]
      _ = Measure.pi μR := h2
  -- descend to `Fin k → ℕ`
  have hlawNat : (sigmaP ν).map (partCount B N) = Measure.pi μNat := by
    apply measure_map_injective_of_injective (f := toR)
      (injective_natCast_pi_real k) htoR_meas
    have hL : ((sigmaP ν).map (partCount B N)).map toR =
        (sigmaP ν).map (fun ω i ↦ (partCount B N ω i : ℝ)) := by
      rw [Measure.map_map htoR_meas hpart_meas]
      rfl
    have hR : (Measure.pi μNat).map toR = Measure.pi μR := by
      simpa [μNat, μR, toR] using
        (Measure.pi_map_pi (f := fun (_ : Fin k) ↦ (Nat.cast : ℕ → ℝ))
          (by intro i; exact measurable_from_nat.aemeasurable))
    rw [hL, hR]
    exact hlawR
  -- push to `Fin k → ℝ≥0∞`
  have hlawEnn : (sigmaP ν).map (toEnn ∘ partCount B N) = Measure.pi μEnn := by
    have hmap : (Measure.pi μNat).map toEnn = Measure.pi μEnn := by
      simpa [μNat, μEnn, toEnn] using
        (Measure.pi_map_pi (f := fun (_ : Fin k) ↦ (Nat.cast : ℕ → ℝ≥0∞))
          (by intro i; exact measurable_from_nat.aemeasurable))
    calc
      (sigmaP ν).map (toEnn ∘ partCount B N)
          = ((sigmaP ν).map (partCount B N)).map toEnn := by
            rw [Measure.map_map htoEnn_meas hpart_meas]
      _ = (Measure.pi μNat).map toEnn := by rw [hlawNat]
      _ = Measure.pi μEnn := hmap
  have hfun : (fun ω : ℕ → FinModel S ↦ fun i : Fin k ↦
      ∑ m ∈ Finset.range N, finEta (ω m) (B i)) = toEnn ∘ partCount B N := by
    funext ω i
    simp only [Function.comp_apply, toEnn, partCount]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [finEta_apply (hB i)]
  refine ⟨?_, ?_⟩
  · refine (measurable_pi_iff.2 fun i ↦ ?_).aemeasurable
    refine Finset.measurable_sum (Finset.range N) fun m _ ↦ ?_
    exact (Measure.measurable_coe (hB i)).comp (finEta_measurable.comp (measurable_pi_apply m))
  · rw [hfun]
    exact hlawEnn

/-- The partial count vector over the first `N` partition pieces, valued in `(ℝ≥0∞)^k`. -/
noncomputable abbrev sigmaPartialFun {S : Type} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S)
    (N : ℕ) (ω : ℕ → FinModel S) : Fin k → ℝ≥0∞ :=
  fun i ↦ ∑ m ∈ Finset.range N, finEta (ω m) (B i)

/-- The full count vector of the σ-finite construction, valued in `(ℝ≥0∞)^k`. -/
noncomputable abbrev sigmaLimitFun {S : Type} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S)
    (ω : ℕ → FinModel S) : Fin k → ℝ≥0∞ :=
  fun i ↦ sigmaEta ω (B i)

/-- The product Poisson probability measure on `(ℝ≥0∞)^k` with rates `r`. -/
noncomputable def sigmaRatePM {k : ℕ} (r : Fin k → ℝ≥0) : ProbabilityMeasure (Fin k → ℝ≥0∞) :=
  ProbabilityMeasure.pi (fun i : Fin k ↦ poissonPM (r i))

/-- The law of the partial count vector as a bundled probability measure. -/
noncomputable def sigmaPartialPM {S : Type} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    {k : ℕ} (B : Fin k → Set S) (N : ℕ) : ProbabilityMeasure (Fin k → ℝ≥0∞) :=
  ⟨(sigmaP ν).map (sigmaPartialFun B N), inferInstance⟩

/-- The law of the full count vector as a bundled probability measure. -/
noncomputable def sigmaLimitPM {S : Type} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    {k : ℕ} (B : Fin k → Set S) : ProbabilityMeasure (Fin k → ℝ≥0∞) :=
  ⟨(sigmaP ν).map (sigmaLimitFun B), inferInstance⟩

/-- The joint law of the counts in finitely many disjoint sets for a σ-finite measure. -/
theorem hasLaw_sigma_joint (ν : Measure S) [SigmaFinite ν] (k : ℕ)
    (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (hfin : ∀ i, ν (B i) ≠ ∞) :
    HasLaw (sigmaLimitFun B)
      (Measure.pi (fun i : Fin k ↦
        (poissonMeasure ((ν (B i)).toNNReal)).map (fun n : ℕ ↦ (n : ℝ≥0∞)))) (sigmaP ν) := by
  classical
  -- law of each finite partial sum
  have hlawPartial : ∀ N : ℕ, (sigmaP ν).map (sigmaPartialFun B N) =
      (sigmaRatePM (fun i : Fin k ↦ ∑ m ∈ Finset.range N, partRate ν m (B i)) :
        Measure (Fin k → ℝ≥0∞)) := by
    intro N
    change (sigmaP ν).map (sigmaPartialFun B N) =
      Measure.pi (fun i : Fin k ↦
        (poissonPM (∑ m ∈ Finset.range N, partRate ν m (B i)) : Measure ℝ≥0∞))
    simpa [sigmaPartialFun, poissonPM] using
      (hasLaw_sigmaPartial_joint ν k B hB hdisj N).map_eq
  -- weak convergence of the partial laws
  have hmu_tendsto : Tendsto (fun N : ℕ ↦
      sigmaRatePM (fun i : Fin k ↦ ∑ m ∈ Finset.range N, partRate ν m (B i))) atTop
      (𝓝 (sigmaRatePM (fun i : Fin k ↦ (ν (B i)).toNNReal))) := by
    have hcoord : Tendsto (fun N : ℕ ↦ fun i : Fin k ↦
        poissonPM (∑ m ∈ Finset.range N, partRate ν m (B i))) atTop
        (𝓝 (fun i : Fin k ↦ poissonPM ((ν (B i)).toNNReal))) :=
      tendsto_pi_nhds.2 fun i ↦
        tendsto_poissonMeasure_probabilityMeasure (tendsto_sum_partRate ν (hB i) (hfin i))
    have hcomp := (ProbabilityMeasure.continuous_pi.tendsto
      (fun i : Fin k ↦ poissonPM ((ν (B i)).toNNReal))).comp hcoord
    simpa [sigmaRatePM, Function.comp_def] using hcomp
  -- measurability and a.e. convergence
  have hpartial_meas : ∀ N : ℕ, Measurable (sigmaPartialFun B N) := by
    intro N
    refine measurable_pi_iff.2 fun i ↦ ?_
    refine Finset.measurable_sum (Finset.range N) fun m _ ↦ ?_
    exact (Measure.measurable_coe (hB i)).comp (finEta_measurable.comp (measurable_pi_apply m))
  have hlimit_meas : Measurable (sigmaLimitFun B) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    exact (Measure.measurable_coe (hB i)).comp sigmaEta_measurable
  have hcoord_lim : ∀ (ω : ℕ → FinModel S) (i : Fin k),
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, finEta (ω m) (B i)) atTop
        (𝓝 (sigmaEta ω (B i))) := by
    intro ω i
    have hsum : sigmaEta ω (B i) = ∑' m : ℕ, finEta (ω m) (B i) := by
      rw [sigmaEta, Measure.sum_apply _ (hB i)]
    rw [hsum]
    exact ENNReal.tendsto_nat_tsum (fun m : ℕ ↦ finEta (ω m) (B i))
  have hTID : TendstoInDistribution (fun N : ℕ ↦ sigmaPartialFun B N) atTop
      (sigmaLimitFun B) (fun _ : ℕ ↦ sigmaP ν) (sigmaP ν) :=
    tendstoInDistribution_of_ae_tendsto
      (fun N ↦ (hpartial_meas N).aemeasurable) hlimit_meas.aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ tendsto_pi_nhds.2 fun i ↦ hcoord_lim ω i)
  have hmap_tendsto : Tendsto (fun N : ℕ ↦ sigmaPartialPM ν B N) atTop
      (𝓝 (sigmaLimitPM ν B)) := by
    simpa [sigmaPartialPM, sigmaLimitPM] using hTID.tendsto
  have hN_eq : ∀ N : ℕ,
      sigmaPartialPM ν B N =
        sigmaRatePM (fun i : Fin k ↦ ∑ m ∈ Finset.range N, partRate ν m (B i)) := by
    intro N
    apply ProbabilityMeasure.toMeasure_injective
    simpa [sigmaPartialPM] using hlawPartial N
  have hmu_tendsto' : Tendsto (fun N : ℕ ↦ sigmaPartialPM ν B N) atTop
      (𝓝 (sigmaRatePM (fun i : Fin k ↦ (ν (B i)).toNNReal))) := by
    refine hmu_tendsto.congr' ?_
    exact Filter.Eventually.of_forall fun N ↦ (hN_eq N).symm
  have hlim_eq : sigmaLimitPM ν B =
      sigmaRatePM (fun i : Fin k ↦ (ν (B i)).toNNReal) :=
    tendsto_nhds_unique hmap_tendsto hmu_tendsto'
  have hmap_eq : (sigmaP ν).map (sigmaLimitFun B) =
      Measure.pi (fun i : Fin k ↦
        (poissonMeasure ((ν (B i)).toNNReal)).map (fun n : ℕ ↦ (n : ℝ≥0∞))) := by
    have h := congrArg (fun μ : ProbabilityMeasure (Fin k → ℝ≥0∞) ↦
      (μ : Measure (Fin k → ℝ≥0∞))) hlim_eq
    change (sigmaP ν).map (sigmaLimitFun B) =
      (sigmaRatePM (fun i : Fin k ↦ (ν (B i)).toNNReal) : Measure (Fin k → ℝ≥0∞)) at h
    rw [h]
    change _ = Measure.pi (fun i : Fin k ↦ (poissonPM ((ν (B i)).toNNReal) : Measure ℝ≥0∞))
    rfl
  refine ⟨hlimit_meas.aemeasurable, ?_⟩
  exact hmap_eq

/-- The law of the count in one measurable set for a σ-finite measure. -/
theorem hasLaw_sigma_apply (ν : Measure S) [SigmaFinite ν] {B : Set S} (hB : MeasurableSet B)
    (hfin : ν B ≠ ∞) :
    HasLaw (fun ω : ℕ → FinModel S ↦ sigmaEta ω B)
      ((poissonMeasure (ν B).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞))) (sigmaP ν) := by
  classical
  let μ0 : Measure ℝ≥0∞ := (poissonMeasure (ν B).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞))
  have hdisj : Pairwise (Function.onFun Disjoint (fun _ : Fin 1 ↦ B)) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hjoint := hasLaw_sigma_joint ν 1 (fun _ : Fin 1 ↦ B) (fun _ ↦ hB) hdisj (fun _ ↦ hfin)
  have hEval : HasLaw (Function.eval (0 : Fin 1)) μ0 (Measure.pi (fun _ : Fin 1 ↦ μ0)) := by
    refine ⟨(measurePreserving_eval (fun _ : Fin 1 ↦ μ0) (0 : Fin 1)).measurable.aemeasurable, ?_⟩
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ μ0) (0 : Fin 1)).map_eq
  have hcomp := hEval.comp hjoint
  simpa [Function.comp_def, sigmaLimitFun, μ0] using hcomp

/-- Independence of the counts in finitely many disjoint sets for a σ-finite measure. -/
theorem iIndepFun_sigma_apply (ν : Measure S) [SigmaFinite ν] (k : ℕ)
    (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, ν (B i) ≠ ∞) (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun (i : Fin k) (ω : ℕ → FinModel S) ↦ sigmaEta ω (B i)) (sigmaP ν) := by
  have hjoint := hasLaw_sigma_joint ν k B hB hdisj hfin
  have hmeas : ∀ i : Fin k, AEMeasurable (fun ω : ℕ → FinModel S ↦ sigmaEta ω (B i)) (sigmaP ν) :=
    fun i ↦ ((Measure.measurable_coe (hB i)).comp sigmaEta_measurable).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas]
  have hmarg : ∀ i : Fin k, (sigmaP ν).map (fun ω : ℕ → FinModel S ↦ sigmaEta ω (B i)) =
      (poissonMeasure (ν (B i)).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞)) := fun i ↦
    (hasLaw_sigma_apply ν (hB i) (hfin i)).map_eq
  simp_rw [hmarg]
  exact hjoint.map_eq

/-- The finite construction gives a Poisson process for any finite measure. -/
theorem finite_isPoissonProcess (ν : Measure S) [IsFiniteMeasure ν] :
    IsPoissonProcess (finEta (S := S)) ν (finP ν) := by
  refine ⟨finEta_measurable, inferInstance, ?_, ?_⟩
  · intro B hB _
    exact hasLaw_fin_apply ν hB
  · intro k B hB _ hdisj
    exact iIndepFun_fin_apply ν k B hB hdisj

/-- [kallenberg2021], Lemma 7.1: existence of a Poisson process with a given σ-finite intensity. -/
theorem exists_isPoissonProcess {S : Type} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (η : Ω → Measure S),
      IsProbabilityMeasure P ∧ IsPoissonProcess η ν P := by
  refine ⟨ℕ → FinModel S, inferInstance, sigmaP ν, sigmaEta, inferInstance, ?_⟩
  refine ⟨sigmaEta_measurable, inferInstance, ?_, ?_⟩
  · intro B hB hfin
    exact hasLaw_sigma_apply ν hB hfin
  · intro k B hB hfin hdisj
    exact iIndepFun_sigma_apply ν k B hB hfin hdisj

/-- For a finite nonzero intensity, the finite base model provides explicit i.i.d. locations and
an independent Poisson count; in particular this applies to `EuclideanSpace ℝ (Fin d)`, as needed
for Lemma 7.1(ii). -/
theorem exists_finite_count_model (ν : Measure S) [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    ∃ (P : Measure ((ℕ → S) × ℕ)) (X : ℕ → (ℕ → S) × ℕ → S) (κ : (ℕ → S) × ℕ → ℕ),
      IsProbabilityMeasure P ∧
        (∀ k : ℕ, HasLaw (X k) ((ν Set.univ)⁻¹ • ν) P) ∧
        iIndepFun X P ∧
        HasLaw κ (poissonMeasure (ν Set.univ).toNNReal) P ∧
        IndepFun κ (fun ω k ↦ X k ω) P := by
  classical
  let Q : Measure (ℕ → S) := Measure.infinitePi (fun _ : ℕ ↦ finProbNonzero ν)
  let K : Measure ℕ := poissonMeasure (ν Set.univ).toNNReal
  let P : Measure ((ℕ → S) × ℕ) := finBaseProb ν hν
  let X : ℕ → (ℕ → S) × ℕ → S := fun k ω ↦ ω.1 k
  let κ : (ℕ → S) × ℕ → ℕ := fun ω ↦ ω.2
  have hP_eq : P = Q.prod K := by
    change finBaseProb ν hν = (Measure.infinitePi (fun _ : ℕ ↦ finProbNonzero ν)).prod
      (poissonMeasure (ν Set.univ).toNNReal)
    unfold finBaseProb
    rfl
  have hQprob : IsProbabilityMeasure Q :=
    @Measure.instIsProbabilityMeasureForallInfinitePi _ _ _
      (fun _ : ℕ ↦ finProbNonzero ν)
      (fun _ ↦ isProbabilityMeasure_finProbNonzero ν hν)
  have hQuniv : Q Set.univ = 1 := hQprob.measure_univ
  have hP_prob : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (finBaseProb ν hν)
    exact isProbabilityMeasure_finBaseProb ν hν
  have hKprob : IsProbabilityMeasure K := inferInstance
  have hfst : P.map Prod.fst = Q := by
    rw [hP_eq]
    exact (@measurePreserving_fst _ _ _ _ Q K hKprob).map_eq
  have hX_law : ∀ k : ℕ, HasLaw (X k) ((ν Set.univ)⁻¹ • ν) P := by
    intro k
    refine ⟨((measurable_pi_apply k).comp measurable_fst).aemeasurable, ?_⟩
    change P.map (X k) = finProbNonzero ν
    calc
      P.map (X k) = P.map ((Function.eval k) ∘ Prod.fst) := rfl
      _ = (P.map Prod.fst).map (Function.eval k) :=
        (Measure.map_map (measurable_pi_apply k) measurable_fst).symm
      _ = Q.map (Function.eval k) := by rw [hfst]
      _ = finProbNonzero ν :=
        @Measure.infinitePi_map_eval _ _ _ (fun _ : ℕ ↦ finProbNonzero ν)
          (fun _ ↦ isProbabilityMeasure_finProbNonzero ν hν) k
  have hX_indep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀]
    · have hfun : (fun ω : (ℕ → S) × ℕ ↦ fun k : ℕ ↦ X k ω) = Prod.fst := by
        funext ω k
        rfl
      rw [hfun, hfst]
      have hmarg : ∀ k : ℕ, P.map (X k) = finProbNonzero ν := fun k ↦ (hX_law k).map_eq
      simp_rw [hmarg]
      rfl
    · have hm : Measurable (fun ω : (ℕ → S) × ℕ ↦ fun k : ℕ ↦ X k ω) := by
        simp only [X]
        exact (measurable_pi_iff.2 fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      exact hm.aemeasurable
  have hkappa_law : HasLaw κ (poissonMeasure (ν Set.univ).toNNReal) P := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    change P.map κ = K
    have hfun : κ = Prod.snd := rfl
    rw [hfun, hP_eq]
    have hKsfinite : SFinite K := inferInstance
    exact (@measurePreserving_snd _ _ _ _ Q K hKsfinite hQprob).map_eq
  have hIndep : IndepFun κ (fun ω k ↦ X k ω) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hpreA : κ ⁻¹' A = (Set.univ : Set (ℕ → S)) ×ˢ A := by
      ext ω
      simp [κ]
    have hfst_eq : (fun ω : (ℕ → S) × ℕ ↦ fun k ↦ X k ω) = Prod.fst := rfl
    have hpreB : (fun ω : (ℕ → S) × ℕ ↦ fun k ↦ X k ω) ⁻¹' B =
        B ×ˢ (Set.univ : Set ℕ) := by
      rw [hfst_eq]
      ext ω
      simp
    have hinter : κ ⁻¹' A ∩ (fun ω : (ℕ → S) × ℕ ↦ fun k ↦ X k ω) ⁻¹' B =
        B ×ˢ A := by
      rw [hpreB, hpreA]
      ext ω
      simp [Set.mem_prod]
      tauto
    rw [hinter, hpreA, hpreB, hP_eq, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    rw [hQuniv]
    simp [mul_comm]
  exact ⟨P, X, κ, hP_prob, hX_law, hX_indep, hkappa_law, hIndep⟩

end Kallenberg.Internal.InfinitelyDivisible
