/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.GaussianMatrixRecovery

/-! # Matrix mixtures of Brownian motions: the matrix `σ σᵀ`, laws and counterexamples

Steps for [kallenberg2021], Proposition 27.15, in the case (ii) of processes on `ℝ≥0` and on
`[0, 1]`: the matrix `σ σᵀ` is a measurable function of the process `σ B`, its law determines the
law of this process, and the independence of `σ` and `B` cannot be omitted. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix RealInnerProductSpace

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### The matrix as a function of the process -/

section PathLimit

variable {d : ℕ} {T Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X G : T → Ω → EuclideanSpace ℝ (Fin d)}
  {σ : Ω → Matrix (Fin d) (Fin d) ℝ} {l r : ℕ → T} {a : ℕ → ℝ}

/-- The empirical limit `mulTransposeLimit` for the increments of a path over the pairs
`(l n, r n)`, times the constants `a n`. -/
private noncomputable def pathMulTransposeLimit (l r : ℕ → T) (a : ℕ → ℝ) (x : T → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  mulTransposeLimit fun n ↦ a n • (x (r n) - x (l n))

private lemma measurable_smul_sub_pi (l r : ℕ → T) (a : ℕ → ℝ) :
    Measurable fun (x : T → EuclideanSpace ℝ (Fin d)) n ↦ a n • (x (r n) - x (l n)) :=
  measurable_pi_iff.2 fun n ↦ ((measurable_pi_apply (r n)).sub (measurable_pi_apply (l n))).const_smul (a n)

private lemma measurable_pathMulTransposeLimit (l r : ℕ → T) (a : ℕ → ℝ) : Measurable (pathMulTransposeLimit (d := d) l r a) :=
  (measurable_mulTransposeLimit d).comp (measurable_smul_sub_pi l r a)

/-- If the normalized increments of `G` form a standard Gaussian sequence, then `σ σᵀ` is a function
of the family `σ G`. -/
private lemma ae_mul_transpose_eq_pathMulTransposeLimit (hG : IsStandardGaussianSequence (fun n ω ↦ a n • (G (r n) ω - G (l n) ω)) P)
    (hX : IsIndepMatrixTransform X σ G P) : ∀ᵐ ω ∂P, σ ω * (σ ω)ᵀ = pathMulTransposeLimit l r a fun t ↦ X t ω := by
  refine ae_mul_transpose_eq_mulTransposeLimit (X := fun n ω ↦ a n • (X (r n) ω - X (l n) ω)) hG
    ⟨hX.measurable, hX.indepFun.comp measurable_id (measurable_smul_sub_pi l r a), fun n ↦ ?_⟩
  filter_upwards [hX.ae_eq (r n), hX.ae_eq (l n)] with ω h1 h2
  rw [h1, h2, map_smul, map_sub]

/-- For a covariance `s ∧ t`, the increments over successive intervals, divided by the square roots
of the lengths, form a standard Gaussian sequence. -/
private lemma isStandardGaussianSequence_smul_sub_of_min {e : T → ℝ} (hG : IsCenteredGaussianFamily G (fun s t ↦ min (e s) (e t)) P)
    (hlr : ∀ n, e (l n) ≤ e (r n)) (hrl : ∀ n k, n < k → e (r n) ≤ e (l k)) (ha : ∀ n, a n ^ 2 * (e (r n) - e (l n)) = 1) :
    IsStandardGaussianSequence (fun n ω ↦ a n • (G (r n) ω - G (l n) ω)) P := by
  refine hG.isStandardGaussianSequence_smul_sub l r a (fun n ↦ ?_) fun n k hnk ↦ ?_
  · rw [min_self, min_self, min_eq_right (hlr n), min_eq_left (hlr n), ← ha n]
    ring
  · rcases lt_or_gt_of_ne hnk with h | h
    · have h1 := hrl n k h
      have h2 := hlr n
      have h3 := hlr k
      rw [min_eq_left (h1.trans h3), min_eq_left h1, min_eq_left (h2.trans (h1.trans h3)), min_eq_left (h2.trans h1)]
      ring
    · have h1 := hrl k n h
      have h2 := hlr n
      have h3 := hlr k
      rw [min_eq_right (h1.trans h2), min_eq_right (h3.trans (h1.trans h2)), min_eq_right h1, min_eq_right (h3.trans h1)]
      ring

end PathLimit

/-- The increments of a Brownian motion over the intervals `[n, n + 1]` form a standard Gaussian
sequence. -/
private lemma isStandardGaussianSequence_of_isBrownianVec {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    IsStandardGaussianSequence (fun n ω ↦ (1 : ℝ) • (B ((n : ℝ≥0) + 1) ω - B (n : ℝ≥0) ω)) P := by
  refine isStandardGaussianSequence_smul_sub_of_min (e := fun t : ℝ≥0 ↦ (t : ℝ)) (l := fun n ↦ (n : ℝ≥0)) (r := fun n ↦ (n : ℝ≥0) + 1)
    (a := fun _ ↦ 1) (isCenteredGaussianFamily_of_isBrownianVec hB) (fun n ↦ by simp) (fun n k h ↦ ?_) fun n ↦ by simp
  exact_mod_cast Nat.succ_le_of_lt h

/-- The points `1 - 2⁻ⁿ` of `[0, 1]`. -/
private noncomputable def tailDyadic (n : ℕ) : I :=
  ⟨1 - (2 : ℝ)⁻¹ ^ n, sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num)), sub_le_self _ (by positivity)⟩

private lemma tailDyadic_mono {n k : ℕ} (h : n ≤ k) : (tailDyadic n : ℝ) ≤ tailDyadic k :=
  sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) 1

/-- The normalized increments of a Brownian motion on `[0, 1]` over the intervals
`[1 - 2⁻ⁿ, 1 - 2⁻ⁿ⁻¹]` form a standard Gaussian sequence. -/
private lemma isStandardGaussianSequence_of_isBrownianVecOnUnitInterval {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : I → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVecOnUnitInterval B P) :
    IsStandardGaussianSequence (fun n ω ↦ √2 ^ (n + 1) • (B (tailDyadic (n + 1)) ω - B (tailDyadic n) ω)) P := by
  refine isStandardGaussianSequence_smul_sub_of_min (e := fun t : I ↦ (t : ℝ)) (l := tailDyadic) (r := fun n ↦ tailDyadic (n + 1))
    (a := fun n ↦ √2 ^ (n + 1)) (isCenteredGaussianFamily_of_isBrownianVecOnUnitInterval hB) (fun n ↦ tailDyadic_mono n.le_succ)
    (fun n k h ↦ tailDyadic_mono h) fun n ↦ ?_
  have h1 : (tailDyadic (n + 1) : ℝ) - tailDyadic n = (2 : ℝ)⁻¹ ^ (n + 1) := by
    change (1 - (2 : ℝ)⁻¹ ^ (n + 1)) - (1 - (2 : ℝ)⁻¹ ^ n) = _
    ring
  rw [h1, ← pow_mul, mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt zero_le_two, ← mul_pow]
  norm_num

/-- [kallenberg2021], Proposition 27.15, last assertion, for (ii) on `ℝ≥0`: in the representation
`X_t = σ B_t`, the matrix `σ σ'` is almost surely a measurable function of the process. One function
`ρ` serves all the representations. -/
theorem exists_measurable_mul_transpose_eq_of_isBrownianVec (d : ℕ) :
    ∃ ρ : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ, Measurable ρ ∧
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
        (σ : Ω → Matrix (Fin d) (Fin d) ℝ), IsBrownianVec B P → IsIndepMatrixTransform X σ B P →
          ∀ᵐ ω ∂P, σ ω * (σ ω)ᵀ = ρ fun t ↦ X t ω :=
  ⟨_, measurable_pathMulTransposeLimit _ _ _, fun _ _ _ _ _ _ hB hX ↦
    ae_mul_transpose_eq_pathMulTransposeLimit (isStandardGaussianSequence_of_isBrownianVec hB) hX⟩

/-- [kallenberg2021], Proposition 27.15, last assertion, for (ii) on `[0, 1]`: in the representation
`X_t = σ B_t`, the matrix `σ σ'` is almost surely a measurable function of the process. One function
`ρ` serves all the representations. -/
theorem exists_measurable_mul_transpose_eq_of_isBrownianVecOnUnitInterval (d : ℕ) :
    ∃ ρ : (I → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ, Measurable ρ ∧
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X B : I → Ω → EuclideanSpace ℝ (Fin d))
        (σ : Ω → Matrix (Fin d) (Fin d) ℝ), IsBrownianVecOnUnitInterval B P → IsIndepMatrixTransform X σ B P →
          ∀ᵐ ω ∂P, σ ω * (σ ω)ᵀ = ρ fun t ↦ X t ω :=
  ⟨_, measurable_pathMulTransposeLimit _ _ _, fun _ _ _ _ _ _ hB hX ↦
    ae_mul_transpose_eq_pathMulTransposeLimit (isStandardGaussianSequence_of_isBrownianVecOnUnitInterval hB) hX⟩

/-! ### The law of the mixture -/

section IdentDistrib

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
variable {Ω₁ : Type v} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁}
variable {σ : Ω → Matrix (Fin d) (Fin d) ℝ} {σ₁ : Ω₁ → Matrix (Fin d) (Fin d) ℝ}

/-- [kallenberg2021], Proposition 27.15, last assertion, for (ii) on `ℝ≥0`: the law of the process
`σ B_t` is determined by the law of `σ σ'`; and conversely. The two processes may be on different
spaces. -/
theorem identDistrib_iff_identDistrib_mul_transpose_of_isBrownianVec {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X₁ B₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, Measurable (X t)) (hB : IsBrownianVec B P)
    (hX : IsIndepMatrixTransform X σ B P) (hXm₁ : ∀ t, Measurable (X₁ t)) (hB₁ : IsBrownianVec B₁ P₁)
    (hX₁ : IsIndepMatrixTransform X₁ σ₁ B₁ P₁) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X₁ t ω) P P₁ ↔
      IdentDistrib (fun ω ↦ σ ω * (σ ω)ᵀ) (fun ω ↦ σ₁ ω * (σ₁ ω)ᵀ) P P₁ := by
  exact (isCenteredGaussianFamily_of_isBrownianVec hB).identDistrib_iff_mul_transpose (isCenteredGaussianFamily_of_isBrownianVec hB₁) hX hX₁
    (measurable_pi_iff.2 hXm).aemeasurable (measurable_pi_iff.2 hXm₁).aemeasurable (measurable_pathMulTransposeLimit _ _ _)
    (ae_mul_transpose_eq_pathMulTransposeLimit (isStandardGaussianSequence_of_isBrownianVec hB) hX)
    (ae_mul_transpose_eq_pathMulTransposeLimit (isStandardGaussianSequence_of_isBrownianVec hB₁) hX₁)

/-- [kallenberg2021], Proposition 27.15, last assertion, for (ii) on `[0, 1]`: the law of the
process `σ B_t` is determined by the law of `σ σ'`; and conversely. The two processes may be on
different spaces. -/
theorem identDistrib_iff_identDistrib_mul_transpose_of_isBrownianVecOnUnitInterval {X B : I → Ω → EuclideanSpace ℝ (Fin d)}
    {X₁ B₁ : I → Ω₁ → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, Measurable (X t)) (hB : IsBrownianVecOnUnitInterval B P)
    (hX : IsIndepMatrixTransform X σ B P) (hXm₁ : ∀ t, Measurable (X₁ t)) (hB₁ : IsBrownianVecOnUnitInterval B₁ P₁)
    (hX₁ : IsIndepMatrixTransform X₁ σ₁ B₁ P₁) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X₁ t ω) P P₁ ↔
      IdentDistrib (fun ω ↦ σ ω * (σ ω)ᵀ) (fun ω ↦ σ₁ ω * (σ₁ ω)ᵀ) P P₁ := by
  exact (isCenteredGaussianFamily_of_isBrownianVecOnUnitInterval hB).identDistrib_iff_mul_transpose
    (isCenteredGaussianFamily_of_isBrownianVecOnUnitInterval hB₁) hX hX₁
    (measurable_pi_iff.2 hXm).aemeasurable (measurable_pi_iff.2 hXm₁).aemeasurable (measurable_pathMulTransposeLimit _ _ _)
    (ae_mul_transpose_eq_pathMulTransposeLimit (isStandardGaussianSequence_of_isBrownianVecOnUnitInterval hB) hX)
    (ae_mul_transpose_eq_pathMulTransposeLimit (isStandardGaussianSequence_of_isBrownianVecOnUnitInterval hB₁) hX₁)

end IdentDistrib

/-! ### The counterexamples without independence -/

section Counterexample

variable {d : ℕ}

/-- [kallenberg2021], Proposition 27.15 (ii) on `ℝ≥0`: the independence of `σ` and `B` cannot be
omitted, in any dimension `d ≥ 1`. For the matrix `σ = 1 {B_1^0 > 0}`, a random multiple of the
identity, the increments of the process `σ B_t` are not rotatable. -/
theorem exists_not_hasRotatableIncrements_toEuclideanLin_isBrownianVec [NeZero d] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (σ : Ω → Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ Measurable σ ∧ (∀ t, Measurable (B t)) ∧ IsBrownianVec B P ∧
        ¬ HasRotatableIncrements (fun t ω ↦ Matrix.toEuclideanLin (σ ω) (B t ω)) P := by
  obtain ⟨Ω, mΩ, P, B, hP, hBm, hB0, -, hB⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
  exact ⟨Ω, mΩ, P, fun ω ↦ if 0 < B 1 ω 0 then 1 else 0, B, hP, measurable_ite_pos_one_zero (Z := fun ω ↦ B 1 ω 0) (by fun_prop), hBm, hB,
    not_hasRotatableIncrements_toEuclideanLin_ite hB0 zero_le_one one_ne_zero
      ((hB.isBrownianReal 0).toIsPreBrownianReal.hasLaw_eval 1)⟩

/-- [kallenberg2021], Proposition 27.15 (ii) on `[0, 1]`: the independence of `σ` and `B` cannot be
omitted, in any dimension `d ≥ 1`. For the matrix `σ = 1 {B_1^0 > 0}`, a random multiple of the
identity, the increments of the process `σ B_t` are not rotatable. -/
theorem exists_not_hasRotatableIncrements_toEuclideanLin_isBrownianVecOnUnitInterval [NeZero d] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (σ : Ω → Matrix (Fin d) (Fin d) ℝ) (B : I → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ Measurable σ ∧ (∀ t, Measurable (B t)) ∧ IsBrownianVecOnUnitInterval B P ∧
        ¬ HasRotatableIncrements (fun t ω ↦ Matrix.toEuclideanLin (σ ω) (B t ω)) P := by
  obtain ⟨Ω, mΩ, P, B₀, hP, hB₀m, hB₀0, -, hB₀⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
  let B : I → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ B₀ (unitInterval.toNNReal t) ω
  have hBm (t : I) : Measurable (B t) := hB₀m _
  have hB : IsBrownianVecOnUnitInterval B P := by
    refine ⟨fun i ↦ ?_, hB₀.iIndepFun.comp (fun _ f t ↦ f (unitInterval.toNNReal t)) fun _ ↦
      measurable_pi_iff.2 fun t ↦ measurable_pi_apply (unitInterval.toNNReal t)⟩
    have hBi := (hB₀.isBrownianReal i).toIsPreBrownianReal
    refine ⟨hBi.isGaussianProcess.comp_right unitInterval.toNNReal, fun t ↦ hBi.integral_eval _, fun s t ↦ ?_, ?_⟩
    · simpa using hBi.covariance_eval (unitInterval.toNNReal s) (unitInterval.toNNReal t)
    · filter_upwards [(hB₀.isBrownianReal i).cont] with ω hω
      exact hω.comp unitInterval.toNNReal_continuous
  exact ⟨Ω, mΩ, P, fun ω ↦ if 0 < B 1 ω 0 then 1 else 0, B, hP, measurable_ite_pos_one_zero (Z := fun ω ↦ B 1 ω 0) (by fun_prop), hBm, hB,
    not_hasRotatableIncrements_toEuclideanLin_ite (fun ω ↦ by simpa [B] using hB₀0 ω) zero_le_one (by simp)
      ((hB₀.isBrownianReal 0).toIsPreBrownianReal.hasLaw_eval (unitInterval.toNNReal 1))⟩

end Counterexample

end Kallenberg.Internal.Exchangeability
