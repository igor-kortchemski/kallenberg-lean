/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.RotationGaussianFamilies
public import Kallenberg.Internal.Exchangeability.RotationSignTest
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Probability.StrongLaw

/-! # The matrix `σ σᵀ` of a mixture of a standard Gaussian sequence

Steps for [kallenberg2021], Proposition 27.15, in the case (i) of sequences: the matrix `σ σᵀ` is a
measurable function of the sequence `σ ζ_n`, its law determines the law of this sequence, and the
independence of `σ` and `ζ` cannot be omitted. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix RealInnerProductSpace

universe u v w

namespace Kallenberg.Internal.Exchangeability

/-! ### The empirical limit -/

/-- The measurable function of a sequence of vectors that sends it, when the limit exists, to the
matrix with entries the limits of the empirical averages of `x_n k * x_n l`, and to `0` otherwise.
-/
noncomputable def mulTransposeLimit {d : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k l ↦
    limUnder atTop fun N : ℕ ↦ (∑ n ∈ Finset.range N, x n k * x n l) / (N : ℝ)

/-- The empirical-limit functional is measurable. -/
theorem measurable_mulTransposeLimit (d : ℕ) :
    Measurable (mulTransposeLimit (d := d)) := by
  refine Matrix.measurable_iff.2 fun k l ↦ ?_
  have hf : ∀ N : ℕ, StronglyMeasurable (fun x : ℕ → EuclideanSpace ℝ (Fin d) ↦
      (∑ n ∈ Finset.range N, x n k * x n l) / (N : ℝ)) := by
    intro N
    fun_prop
  have h := MeasureTheory.StronglyMeasurable.limUnder (l := atTop)
    (f := fun (N : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin d)) ↦
      (∑ n ∈ Finset.range N, x n k * x n l) / (N : ℝ)) hf
  simpa [mulTransposeLimit] using h.measurable

/-! ### The strong law for the Gaussian sequence -/

section StrongLaw

variable {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma identDistrib_mul_coord_of_isStandardGaussianSequence (hζ : IsStandardGaussianSequence ζ P) (n : ℕ) (k l : Fin d) :
    IdentDistrib (fun ω ↦ ζ n ω k * ζ n ω l) (fun ω ↦ ζ 0 ω k * ζ 0 ω l) P P := by
  by_cases hkl : k = l
  · subst hkl
    exact ((hζ.hasLaw n k).identDistrib (hζ.hasLaw 0 k)).comp (u := fun x : ℝ ↦ x * x) (by fun_prop)
  · have h (n : ℕ) : HasLaw (fun ω ↦ ζ n ω k * ζ n ω l) ((gaussianReal 0 1) ∗ₘ (gaussianReal 0 1)) P :=
      (hζ.iIndepFun.indepFun (i := (n, k)) (j := (n, l)) (by simp [hkl])).hasLaw_mul (hζ.hasLaw n k) (hζ.hasLaw n l)
    exact (h n).identDistrib (h 0)

private lemma integral_mul_coord_of_isStandardGaussianSequence (hζ : IsStandardGaussianSequence ζ P) (k l : Fin d) :
    P[fun ω ↦ ζ 0 ω k * ζ 0 ω l] = if k = l then 1 else 0 := by
  have hG := isCenteredGaussianFamily_of_isStandardGaussianSequence hζ
  have hP : IsProbabilityMeasure P := hζ.iIndepFun.isProbabilityMeasure
  have h := covariance_eq_sub (hG.memLp_two 0 k) (hG.memLp_two 0 l)
  rw [hG.covariance_eq, hG.integral_eq_zero, zero_mul, sub_zero] at h
  simpa using h.symm

private lemma ae_tendsto_empirical_mul_coord_of_isStandardGaussianSequence (hζ : IsStandardGaussianSequence ζ P) :
    ∀ᵐ ω ∂P, ∀ k l : Fin d,
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, ζ n ω k * ζ n ω l) / (N : ℝ)) atTop
        (𝓝 (if k = l then 1 else 0)) := by
  refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun l ↦ ?_
  have hG := isCenteredGaussianFamily_of_isStandardGaussianSequence hζ
  have h := strong_law_ae_real (fun n ω ↦ ζ n ω k * ζ n ω l) ((hG.memLp_two 0 k).integrable_mul (hG.memLp_two 0 l))
    (fun n n' hn ↦ hζ.iIndepFun.indepFun_mul_mul₀ (fun p ↦ (hζ.hasLaw p.1 p.2).aemeasurable) (n, k) (n, l) (n', k) (n', l)
      (by simp [hn]) (by simp [hn]) (by simp [hn]) (by simp [hn]))
    fun n ↦ identDistrib_mul_coord_of_isStandardGaussianSequence hζ n k l
  rwa [integral_mul_coord_of_isStandardGaussianSequence hζ k l] at h

end StrongLaw

private lemma tendsto_empirical_mul_transpose_of_ae {d : ℕ} {Ω : Type*}
    {X ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ : Ω → Matrix (Fin d) (Fin d) ℝ} {ω : Ω}
    (hXω : ∀ n, X n ω = Matrix.toEuclideanLin (σ ω) (ζ n ω))
    (hζω : ∀ j j' : Fin d,
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, ζ n ω j * ζ n ω j') / (N : ℝ)) atTop
        (𝓝 (if j = j' then 1 else 0)))
    (k l : Fin d) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, X n ω k * X n ω l) / (N : ℝ)) atTop
      (𝓝 ((σ ω * (σ ω)ᵀ) k l)) := by
  have hterm : ∀ n : ℕ, X n ω k * X n ω l =
      ∑ j : Fin d, ∑ j' : Fin d, (σ ω k j * σ ω l j') * (ζ n ω j * ζ n ω j') := by
    intro n
    rw [hXω n, toEuclideanLin_apply_eq_sum, toEuclideanLin_apply_eq_sum]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    ring
  have havg : ∀ N : ℕ, (∑ n ∈ Finset.range N, X n ω k * X n ω l) / (N : ℝ) =
      ∑ j : Fin d, ∑ j' : Fin d, (σ ω k j * σ ω l j') *
        ((∑ n ∈ Finset.range N, ζ n ω j * ζ n ω j') / (N : ℝ)) := by
    intro N
    simp_rw [hterm]
    rw [div_eq_inv_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro j' _
    rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    ring
  have hlim : Tendsto (fun N : ℕ ↦ ∑ j : Fin d, ∑ j' : Fin d,
      (σ ω k j * σ ω l j') * ((∑ n ∈ Finset.range N, ζ n ω j * ζ n ω j') / (N : ℝ)))
      atTop (𝓝 (∑ j : Fin d, ∑ j' : Fin d,
        (σ ω k j * σ ω l j') * (if j = j' then 1 else 0))) := by
    refine tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_finsetSum Finset.univ fun j' _ ↦ ?_
    exact (hζω j j').const_mul _
  have htarget : (∑ j : Fin d, ∑ j' : Fin d,
        (σ ω k j * σ ω l j') * (if j = j' then (1 : ℝ) else 0)) =
      (σ ω * (σ ω)ᵀ) k l := by
    rw [Matrix.mul_apply]
    simp [mul_ite]
  rw [show (fun N : ℕ ↦ (∑ n ∈ Finset.range N, X n ω k * X n ω l) / (N : ℝ)) =
      fun N : ℕ ↦ ∑ j : Fin d, ∑ j' : Fin d,
        (σ ω k j * σ ω l j') * ((∑ n ∈ Finset.range N, ζ n ω j * ζ n ω j') / (N : ℝ)) by
    ext N; exact havg N]
  rw [← htarget]
  exact hlim

/-- Step for [kallenberg2021], Proposition 27.15 (i): in the representation `ξ_n = σ ζ_n` with a
standard Gaussian sequence `ζ` independent of `σ`, the matrix `σ σᵀ` is almost surely the explicit
empirical-limit functional `mulTransposeLimit` of the sequence. -/
theorem ae_mul_transpose_eq_mulTransposeLimit {d : ℕ} {Ω : Type w}
    {m : MeasurableSpace Ω} {P : Measure Ω} {X ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {σ : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hζ : IsStandardGaussianSequence ζ P) (hX : IsIndepMatrixTransform X σ ζ P) :
    ∀ᵐ ω ∂P, σ ω * (σ ω)ᵀ = mulTransposeLimit (d := d) fun n ↦ X n ω := by
  have hXae : ∀ᵐ ω ∂P, ∀ n, X n ω = Matrix.toEuclideanLin (σ ω) (ζ n ω) := by
    rw [ae_all_iff]
    exact hX.ae_eq
  have hζae := ae_tendsto_empirical_mul_coord_of_isStandardGaussianSequence hζ
  filter_upwards [hXae, hζae] with ω hXω hζω
  refine Matrix.ext fun k l ↦ ?_
  have hlim := tendsto_empirical_mul_transpose_of_ae (fun n ↦ hXω n) hζω k l
  change (σ ω * (σ ω)ᵀ) k l =
    limUnder atTop (fun N : ℕ ↦ (∑ n ∈ Finset.range N, X n ω k * X n ω l) / (N : ℝ))
  exact hlim.limUnder_eq.symm

/-- [kallenberg2021], Proposition 27.15, last assertion, for (i): in the representation
`ξ_n = σ ζ_n`, the matrix `σ σ'` is almost surely a measurable function of the sequence. One
function `ρ` serves all the representations. -/
theorem exists_measurable_mul_transpose_eq_of_isStandardGaussianSequence (d : ℕ) :
    ∃ ρ : (ℕ → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ, Measurable ρ ∧
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (σ : Ω → Matrix (Fin d) (Fin d) ℝ),
        IsStandardGaussianSequence ζ P → IsIndepMatrixTransform X σ ζ P → ∀ᵐ ω ∂P, σ ω * (σ ω)ᵀ = ρ fun n ↦ X n ω :=
  ⟨mulTransposeLimit (d := d), measurable_mulTransposeLimit d, fun _ _ _ _ _ _ hζ hX ↦
    ae_mul_transpose_eq_mulTransposeLimit hζ hX⟩

/-! ### The law of the mixture -/

/-- [kallenberg2021], Proposition 27.15, last assertion, for (i): the law of the sequence `σ ζ_n` is
determined by the law of `σ σ'`; and conversely. The two sequences may be on different spaces. -/
theorem identDistrib_iff_identDistrib_mul_transpose_of_isStandardGaussianSequence
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {Ω₁ : Type v} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁}
    {σ : Ω → Matrix (Fin d) (Fin d) ℝ} {σ₁ : Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    {X ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {X₁ ζ₁ : ℕ → Ω₁ → EuclideanSpace ℝ (Fin d)}
    (hζ : IsStandardGaussianSequence ζ P) (hX : IsIndepMatrixTransform X σ ζ P)
    (hζ₁ : IsStandardGaussianSequence ζ₁ P₁) (hX₁ : IsIndepMatrixTransform X₁ σ₁ ζ₁ P₁) :
    IdentDistrib (fun ω n ↦ X n ω) (fun ω n ↦ X₁ n ω) P P₁ ↔
      IdentDistrib (fun ω ↦ σ ω * (σ ω)ᵀ) (fun ω ↦ σ₁ ω * (σ₁ ω)ᵀ) P P₁ := by
  have hG := isCenteredGaussianFamily_of_isStandardGaussianSequence hζ
  have hG₁ := isCenteredGaussianFamily_of_isStandardGaussianSequence hζ₁
  exact hG.identDistrib_iff_mul_transpose hG₁ hX hX₁ (aemeasurable_pi_iff.2 (hG.aemeasurable_of_isIndepMatrixTransform hX))
    (aemeasurable_pi_iff.2 (hG₁.aemeasurable_of_isIndepMatrixTransform hX₁)) (measurable_mulTransposeLimit d)
    (ae_mul_transpose_eq_mulTransposeLimit hζ hX) (ae_mul_transpose_eq_mulTransposeLimit hζ₁ hX₁)

/-! ### The counterexample without independence -/

/-- [kallenberg2021], Proposition 27.15 (i): the independence of `σ` and `ζ` cannot be omitted, in
any dimension `d ≥ 1`. For the matrix `σ = 1 {ζ_0^0 > 0}`, a random multiple of the identity, the
sequence `σ ζ_n` is not rotatable. -/
theorem exists_not_isRotatable_toEuclideanLin_isStandardGaussianSequence {d : ℕ} [NeZero d] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (σ : Ω → Matrix (Fin d) (Fin d) ℝ) (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ Measurable σ ∧ (∀ n, Measurable (ζ n)) ∧ IsStandardGaussianSequence ζ P ∧
        ¬ IsRotatable (fun n ω ↦ Matrix.toEuclideanLin (σ ω) (ζ n ω)) P := by
  let P : Measure (ℕ × Fin d → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let ζ : ℕ → (ℕ × Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun n ω ↦ WithLp.toLp 2 fun k ↦ ω (n, k)
  have hζm (n : ℕ) : Measurable (ζ n) :=
    (WithLp.measurable_toLp (p := 2) (X := Fin d → ℝ)).comp (measurable_pi_iff.2 fun k ↦ measurable_pi_apply (n, k))
  have hζ : IsStandardGaussianSequence ζ P :=
    ⟨fun n k ↦ ⟨(measurable_pi_apply (n, k)).aemeasurable, Measure.infinitePi_map_eval (μ := fun _ : ℕ × Fin d ↦ gaussianReal 0 1) (n, k)⟩,
      iIndepFun_infinitePi (P := fun _ : ℕ × Fin d ↦ gaussianReal 0 1) (X := fun _ ↦ id) fun _ ↦ measurable_id⟩
  refine ⟨_, inferInstance, P, fun ω ↦ if 0 < ζ 0 ω 0 then 1 else 0, ζ, inferInstance,
    measurable_ite_pos_one_zero (Z := fun ω ↦ ζ 0 ω 0) (measurable_pi_apply (0, 0)), hζm, hζ, fun h ↦ ?_⟩
  exact not_identDistrib_neg_toEuclideanLin_ite one_ne_zero (hζ.hasLaw 0 0) (identDistrib_neg_of_isRotatable h 0)

end Kallenberg.Internal.Exchangeability
