/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence

/-! # A model of the Poisson process with finite intensity

For a finite measure `ν` on a space `S` in any universe, `FiniteModel.finEta` is a Poisson process
with intensity `ν` under `FiniteModel.finP ν`: a Poisson number of independent points with law
`ν / ν S`. The same model is built for spaces in `Type` in Chapter 7
(`Kallenberg.Internal.InfinitelyDivisible.finP`); the lemmas there that hold in any universe are
used here. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Kallenberg.Internal.InfinitelyDivisible (measurable_sum_range measurable_sum_range_real integral_pow_poissonMeasure_complex
  prod_eq_one_add_sum_sub_one inner_toLp_eq_sum measure_map_injective_of_injective measurable_natCast_pi_real
  measurable_natCast_pi_ennreal injective_natCast_pi_real)

namespace Kallenberg.Internal.PointProcesses.FiniteModel

variable {S : Type*} [MeasurableSpace S]

/-! ### The model -/

/-- The model space of the finite-intensity Poisson construction: `Sum.inl ()` is the zero case,
and `Sum.inr ω` carries an i.i.d. sequence of locations and a Poisson count. -/
abbrev FinModel (S : Type*) : Type _ := Unit ⊕ ((ℕ → S) × ℕ)

/-- The normalized probability measure of a nonzero finite measure. -/
noncomputable def finProbNonzero (ν : Measure S) : Measure S :=
  (ν Set.univ)⁻¹ • ν

/-- The normalized probability measure of a nonzero finite measure is a probability measure. -/
theorem isProbabilityMeasure_finProbNonzero (ν : Measure S) [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    IsProbabilityMeasure (finProbNonzero ν) := by
  constructor
  rw [finProbNonzero, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 hν) (measure_ne_top ν _)

/-- The normalization of a nonzero finite measure scales the masses by the reciprocal total mass. -/
theorem toNNReal_measure_finProbNonzero (ν : Measure S) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (B : Set S) :
    (ν B).toNNReal = (ν Set.univ).toNNReal * ((finProbNonzero ν) B).toNNReal := by
  have hmul : ν Set.univ * (finProbNonzero ν) B = ν B := by
    rw [finProbNonzero, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.2 hν) (measure_ne_top ν _), one_mul]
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

/-- The finite-intensity Poisson model has a probability measure. It is not a global instance: a
file that needs it as an instance declares it locally. -/
theorem isProbabilityMeasure_finP (ν : Measure S) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (finP ν) := by
  unfold finP
  split_ifs with h
  · infer_instance
  · exact (Measure.isProbabilityMeasure_map_iff (f := Sum.inr) (by fun_prop)).2
      (isProbabilityMeasure_finBaseProb ν h)

attribute [local instance] isProbabilityMeasure_finP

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

/-- The number of points of the finite model in a measurable set is measurable. -/
theorem measurable_finCount {B : Set S} (hB : MeasurableSet B) :
    Measurable (finCount B) := by
  classical
  have hsum : Measurable (fun ω : (ℕ → S) × ℕ ↦
      (∑ i ∈ Finset.range ω.2, if ω.1 i ∈ B then (1 : ℝ≥0∞) else 0)) :=
    measurable_sum_range (fun i ↦ Measurable.ite (hB.preimage ((measurable_pi_apply i).comp measurable_fst))
      measurable_const measurable_const) measurable_snd
  have hcast : Measurable (fun o : FinModel S ↦ (finCount B o : ℝ≥0∞)) := by
    have hfun : (fun o : FinModel S ↦ (finCount B o : ℝ≥0∞)) =
        Sum.elim (fun _ : Unit ↦ (0 : ℝ≥0∞))
          (fun ω : (ℕ → S) × ℕ ↦ ∑ i ∈ Finset.range ω.2, if ω.1 i ∈ B then (1 : ℝ≥0∞) else 0) := by
      funext o
      cases o with
      | inl u => simp [finCount]
      | inr ω => simp [finCount]
    rw [hfun]
    exact Measurable.sumElim measurable_const hsum
  exact (MeasurableEmbedding.natCast (α := ℝ≥0∞)).measurable_comp_iff.1 hcast

/-- The random measure of the finite model is measurable. -/
theorem finEta_measurable : Measurable (finEta (S := S)) := by
  refine Measure.measurable_of_measurable_coe finEta fun B hB ↦ ?_
  simp_rw [finEta_apply hB]
  exact (measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_finCount hB)

/-! ### Characteristic functions -/

/-- The function equal to `c` on `B` and to `0` elsewhere. -/
noncomputable def setInd (B : Set S) (c : ℂ) : S → ℂ := by
  classical
  exact fun x ↦ if x ∈ B then c else 0

omit [MeasurableSpace S] in
/-- The function `setInd B c` as an indicator. -/
theorem setInd_eq_indicator (B : Set S) (c : ℂ) : setInd B c = B.indicator (fun _ ↦ c) := by
  classical
  funext x
  by_cases hx : x ∈ B <;> simp [setInd, Set.indicator, hx]

/-- Integral of a constant on a measurable set, as a complex number. -/
theorem integral_setInd_complex {μ : Measure S} {B : Set S}
    (hB : MeasurableSet B) (c : ℂ) :
    ∫ x, setInd B c x ∂μ = (μ.real B : ℂ) * c := by
  rw [setInd_eq_indicator, integral_indicator hB, setIntegral_const, Complex.real_smul]

/-- The function equal to a constant on a measurable set and to `0` elsewhere is integrable for a
finite measure. -/
theorem integrable_setInd_complex {μ : Measure S} [IsFiniteMeasure μ] {B : Set S}
    (hB : MeasurableSet B) (c : ℂ) : Integrable (setInd B c) μ := by
  rw [setInd_eq_indicator]
  exact (integrable_const c).indicator hB

/-- The real indicator of a set. -/
noncomputable def indicatorR (B : Set S) (x : S) : ℝ := by
  classical
  exact if x ∈ B then (1 : ℝ) else 0

/-- The indicator `1_B` as a real-valued function is measurable. -/
theorem measurable_indicatorR {B : Set S} (hB : MeasurableSet B) : Measurable (indicatorR B) := by
  classical
  exact Measurable.ite hB measurable_const measurable_const

omit [MeasurableSpace S] in
/-- The real indicator times a complex constant is the complex indicator. -/
theorem indicatorR_mul_eq_setInd (B : Set S) (c : ℂ) (x : S) :
    (indicatorR B x : ℂ) * c = setInd B c x := by
  classical
  by_cases hx : x ∈ B <;> simp [indicatorR, setInd, hx]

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

/-- The integral of a product of one function evaluated at independent coordinates is a power. -/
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

omit [MeasurableSpace S] in
/-- The linear combination of counts in an arbitrary family of sets is a sum of weights over
indices. -/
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
  have hg_int : ∀ i ∈ (Finset.univ : Finset (Fin k)), Integrable (setInd (B i) (cexp (t i * I) - 1)) μ :=
    fun i _ ↦ integrable_setInd_complex (hB i) _
  simp_rw [cexp_sum_weight_eq k B hdisj t, indicatorR_mul_eq_setInd]
  rw [integral_add (integrable_const 1) (integrable_finsetSum Finset.univ hg_int),
    integral_finsetSum Finset.univ hg_int]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun i _ ↦ integral_setInd_complex (hB i) _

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
  have hcount_meas : ∀ i : Fin k, Measurable (countR (B i)) := fun i ↦
    measurable_sum_range_real
      (fun j ↦ (measurable_indicatorR (hB i)).comp ((measurable_pi_apply j).comp measurable_fst)) measurable_snd
  have hlin_meas : Measurable (fun ω : (ℕ → S) × ℕ ↦
      ∑ i : Fin k, t i * countR (B i) ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (hcount_meas i)
  have hF_meas : Measurable F :=
    Complex.continuous_exp.measurable.comp
      ((Complex.ofRealCLM.continuous.measurable.comp hlin_meas).mul measurable_const)
  have hF_int : Integrable F (Q.prod K) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦
      (Complex.norm_exp_ofReal_mul_I (∑ i : Fin k, t i * countR (B i) ω)).le)
  rw [show (Measure.infinitePi (fun _ : ℕ ↦ μ)).prod (poissonMeasure r) = Q.prod K from rfl]
  rw [integral_prod_symm F hF_int]
  -- inner integral
  let h : S → ℂ := fun s ↦ cexp (Complex.ofReal (∑ i : Fin k, t i * indicatorR (B i) s) * I)
  have hh_meas : Measurable h := by
    have hreal : Measurable (fun s : S ↦ ∑ i : Fin k, t i * indicatorR (B i) s) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_indicatorR (hB i))
    exact Complex.continuous_exp.measurable.comp
      ((Complex.ofRealCLM.continuous.measurable.comp hreal).mul measurable_const)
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
  rw [show μ.real (B i) = ((μ (B i)).toNNReal : ℝ) from rfl]
  push_cast
  ring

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
      simp_rw [finCount_inr_cast]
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

/-! ### The model is a Poisson process -/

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
      simp_rw [charFun_map_cast_poissonMeasure]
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
  let μ0 : Measure ℝ≥0∞ := (poissonMeasure (ν B).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞))
  have hdisj : Pairwise (Function.onFun Disjoint (fun _ : Fin 1 ↦ B)) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hjoint := hasLaw_fin_joint ν 1 (fun _ : Fin 1 ↦ B) (fun _ ↦ hB) hdisj
  have hEval : HasLaw (Function.eval (0 : Fin 1)) μ0 (Measure.pi (fun _ : Fin 1 ↦ μ0)) :=
    ⟨(measurePreserving_eval (fun _ : Fin 1 ↦ μ0) (0 : Fin 1)).measurable.aemeasurable,
      (measurePreserving_eval (fun _ : Fin 1 ↦ μ0) (0 : Fin 1)).map_eq⟩
  have hcomp := hEval.comp hjoint
  simpa [Function.comp_def, μ0] using hcomp

/-- Independence of the counts in finitely many disjoint sets for a finite measure. -/
theorem iIndepFun_fin_apply (ν : Measure S) [IsFiniteMeasure ν] (k : ℕ)
    (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun (i : Fin k) (o : FinModel S) ↦ finEta o (B i)) (finP ν) := by
  have hmeas : ∀ i : Fin k, AEMeasurable (fun o : FinModel S ↦ finEta o (B i)) (finP ν) :=
    fun i ↦ ((Measure.measurable_coe (hB i)).comp finEta_measurable).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas]
  simp_rw [fun i : Fin k ↦ (hasLaw_fin_apply ν (hB i)).map_eq]
  exact (hasLaw_fin_joint ν k B hB hdisj).map_eq

/-- The finite construction gives a Poisson process for any finite measure. -/
theorem finite_isPoissonProcess (ν : Measure S) [IsFiniteMeasure ν] :
    IsPoissonProcess (finEta (S := S)) ν (finP ν) :=
  ⟨finEta_measurable, inferInstance, fun _ hB _ ↦ hasLaw_fin_apply ν hB,
    fun k B hB _ hdisj ↦ iIndepFun_fin_apply ν k B hB hdisj⟩

end Kallenberg.Internal.PointProcesses.FiniteModel
