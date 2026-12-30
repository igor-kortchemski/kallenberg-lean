/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.RotatableFamilyChecks
public import Kallenberg.Internal.Exchangeability.GaussianSeriesConvergence
public import Kallenberg.Internal.Exchangeability.GaussianRotatableSufficiency
public import Kallenberg.Internal.Exchangeability.RotatableGaussianVectors
public import Kallenberg.Internal.Exchangeability.RotatableQuadraticForms
public import Kallenberg.Conditioning.Disintegration
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Auxiliary results: Representation of jointly rotatable arrays

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RotatableArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Exchangeability

/-! ### Compression of a jointly rotatable array -/

section Compression

/-- The quadratic form `∑ T_ij x_ai A_ab x_bj`. -/
private def rawForm (T A : ℕ → ℕ → ℝ) (m n : ℕ) (x : ℕ × ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, A a b * (x (a, i) * x (b, j))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

private lemma identDistrib_compress (hrot : IsJointlyRotatable X P) {m n : ℕ} (hmn : m ≤ n) {O : Matrix (Fin m) (Fin n) ℝ}
    (hO : O * O.transpose = 1) :
    IdentDistrib (fun ω (t : Fin m × Fin m) ↦ ∑ a, ∑ b, O t.1 a * O t.2 b * X a b ω) (fun ω (t : Fin m × Fin m) ↦ X t.1 t.2 ω) P P := by
  obtain ⟨U, hU⟩ := exists_orthogonalGroup_extension hmn O hO
  have h := (hrot n Fin.valEmbedding U).comp
    (u := fun (y : Fin n × Fin n → ℝ) (t : Fin m × Fin m) ↦ y (Fin.castLE hmn t.1, Fin.castLE hmn t.2)) (by fun_prop)
  simpa only [Function.comp_def, hU, Fin.valEmbedding_apply, Fin.val_castLE] using h

/-- The characteristic function of the compressions `g (X / n) gᵗ` tends to the one of `X`, for all
the sequences `g` of vectors with Gram matrices equivalent to `n`. -/
private lemma tendsto_integral_cexp_rawForm_of_gram [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsJointlyRotatable X P)
    (m : ℕ) (T : ℕ → ℕ → ℝ) {x : ℕ × ℕ → ℝ}
    (hx : ∀ i i' : ℕ, Tendsto (fun n : ℕ ↦ (∑ a ∈ Finset.range n, x (a, i) * x (a, i')) / n) atTop (𝓝 (if i = i' then 1 else 0))) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Complex.exp ((rawForm T (fun a b ↦ X a b ω / n) m n x : ℂ) * Complex.I) ∂P)
      atTop (𝓝 (∫ ω, Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
  let Φ : (Fin m → Fin m → ℝ) → ℂ := fun S ↦
    ∫ ω, Complex.exp (((∑ i : Fin m, ∑ j : Fin m, T i j * ∑ p, ∑ q, S i p * S j q * X p q ω : ℝ) : ℂ) * Complex.I) ∂P
  have hΦ : Continuous Φ := by
    refine continuous_of_dominated (bound := fun _ ↦ 1) (fun S ↦ Measurable.aestronglyMeasurable (by fun_prop))
      (fun S ↦ .of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le) (integrable_const _) (.of_forall fun ω ↦ by fun_prop)
  have hfac : ∀ {n : ℕ} (hmn : m ≤ n) (S : Fin m → Fin m → ℝ) (O : Matrix (Fin m) (Fin n) ℝ), O * O.transpose = 1 →
      Φ S = ∫ ω, Complex.exp (((∑ i : Fin m, ∑ j : Fin m, T i j * ∑ p, ∑ q, S i p * S j q * ∑ a, ∑ b, O p a * O q b * X a b ω : ℝ) : ℂ) * Complex.I) ∂P := by
    intro n hmn S O hO
    have h := (identDistrib_compress hrot hmn hO).comp
      (u := fun z ↦ Complex.exp (((∑ i : Fin m, ∑ j : Fin m, T i j * ∑ p, ∑ q, S i p * S j q * z (p, q) : ℝ) : ℂ) * Complex.I)) (by fun_prop)
    exact h.integral_eq.symm
  have hone : ∀ ω, ∑ i : Fin m, ∑ j : Fin m, T i j * ∑ p, ∑ q, (if i = p then (1 : ℝ) else 0) * (if j = q then 1 else 0) * X p q ω =
      ∑ i : Fin m, ∑ j : Fin m, T i j * X i j ω := fun ω ↦ by simp
  have hΦc : ∀ S : Fin m → Fin m → ℝ, (∀ i i', ∑ p, S i p * S i' p = if i = i' then 1 else 0) →
        Φ S = ∫ ω, Complex.exp (((∑ i : Fin m, ∑ j : Fin m, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P := by
    intro S hS
    have h1 := hfac le_rfl (fun i p ↦ if i = p then 1 else 0) (Matrix.of S)
      (by ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using hS i j)
    simp only [Φ, hone] at h1
    rw [h1]
    simp [Φ]
  choose S O hO hS using fun n : {n // m ≤ n} ↦ exists_mul_orthonormal n.2 (fun (i : Fin m) (a : Fin n) ↦ x (a, i) / √(n : ℕ))
  let S' : ℕ → Fin m → Fin m → ℝ := fun n ↦ if h : m ≤ n then S ⟨n, h⟩ else 0
  have hS' : ∀ i i', Tendsto (fun n ↦ ∑ p, S' n i p * S' n i' p) atTop (𝓝 (if i = i' then 1 else 0)) := fun i i' ↦ by
    have hxi := hx i i'
    simp only [Fin.val_inj] at hxi
    refine hxi.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    simp only [S', hn, dite_true]
    have hO' : ∀ p q, ∑ a, O ⟨n, hn⟩ p a * O ⟨n, hn⟩ q a = if p = q then 1 else 0 := fun p q ↦ by
      have := congrFun (congrFun (hO ⟨n, hn⟩) p) q
      simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using this
    rw [← Fin.sum_univ_eq_sum_range (fun a ↦ x (a, i) * x (a, i')) n, Finset.sum_div]
    calc ∑ a : Fin n, x (a, i) * x (a, i') / n = ∑ a : Fin n, (x (a, i) / √n) * (x (a, i') / √n) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      _ = ∑ a : Fin n, ∑ p, ∑ q, S ⟨n, hn⟩ i p * S ⟨n, hn⟩ i' q * (O ⟨n, hn⟩ p a * O ⟨n, hn⟩ q a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hS ⟨n, hn⟩ i a, hS ⟨n, hn⟩ i' a, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ p, ∑ q, S ⟨n, hn⟩ i p * S ⟨n, hn⟩ i' q * ∑ a, (O ⟨n, hn⟩ p a * O ⟨n, hn⟩ q a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ = _ := by simp [hO']
  simp only [Finset.sum_range (n := m)]
  refine (tendsto_of_tendsto_gram (Φ := fun S ↦ Φ S.1) (hΦ.comp continuous_fst) (fun S _ h _ ↦ hΦc S h) hS' hS').congr' ?_
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with n hn hn0
  have hxO : ∀ (i : Fin m) (a : Fin n), x (a, i) = √n * ∑ p, S' n i p * O ⟨n, hn⟩ p a := fun i a ↦ by
    simp only [S', hn, dite_true]
    rw [← hS ⟨n, hn⟩ i a]
    have : (0 : ℝ) < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn0)
    field_simp
  rw [hfac hn (S' n) (O ⟨n, hn⟩) (hO ⟨n, hn⟩)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [rawForm, Finset.sum_range]
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hn' : (√n : ℝ) * √n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hn1 : (n : ℝ) ≠ 0 := by positivity
  have hterm : ∀ a b : Fin n, X a b ω / n * (x (a, i) * x (b, j)) =
      ∑ p, ∑ q, S' n i p * S' n j q * (O ⟨n, hn⟩ p a * O ⟨n, hn⟩ q b * X a b ω) := by
    intro a b
    rw [hxO i a, hxO j b]
    calc X a b ω / n * (√n * (∑ p, S' n i p * O ⟨n, hn⟩ p a) * (√n * ∑ p, S' n j p * O ⟨n, hn⟩ p b))
        = (√n * √n) / n * ((∑ p, S' n i p * O ⟨n, hn⟩ p a) * (∑ p, S' n j p * O ⟨n, hn⟩ p b)) * X a b ω := by ring
      _ = _ := by
        rw [hn', div_self hn1, one_mul, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp only [hterm, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun t ↦ (t.2.2.1, t.2.2.2, t.1, t.2.1), fun t ↦ (t.2.2.1, t.2.2.2, t.1, t.2.1), fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun t ↦ rfl

/-- The characteristic function of the Gaussian compressions of a jointly rotatable array tends to
the one of the array. -/
private lemma tendsto_integral_cexp_rawForm [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsJointlyRotatable X P)
    (m : ℕ) (T : ℕ → ℕ → ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ∫ x, Complex.exp ((rawForm T (fun a b ↦ X a b ω / n) m n x : ℂ) * Complex.I) ∂stdGaussianInfinitePi (ℕ × ℕ) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
  have hmeas : ∀ n : ℕ, Measurable fun z : (ℕ × ℕ → ℝ) × Ω ↦ Complex.exp ((rawForm T (fun a b ↦ X a b z.2 / n) m n z.1 : ℂ) * Complex.I) := by
    intro n
    unfold rawForm
    fun_prop
  have hnorm : ∀ r : ℝ, ‖Complex.exp ((r : ℂ) * Complex.I)‖ ≤ 1 := fun r ↦ (Complex.norm_exp_ofReal_mul_I r).le
  have hswap : ∀ n : ℕ, ∫ ω, ∫ x, Complex.exp ((rawForm T (fun a b ↦ X a b ω / n) m n x : ℂ) * Complex.I) ∂stdGaussianInfinitePi (ℕ × ℕ) ∂P =
      ∫ x, ∫ ω, Complex.exp ((rawForm T (fun a b ↦ X a b ω / n) m n x : ℂ) * Complex.I) ∂P ∂stdGaussianInfinitePi (ℕ × ℕ) := fun n ↦
    (integral_integral_swap ((integrable_const (1 : ℝ)).mono' (hmeas n).aestronglyMeasurable (.of_forall fun _ ↦ hnorm _))).symm
  simp_rw [hswap]
  have h := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ ((hmeas n).stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ .of_forall fun z ↦ (norm_integral_le_of_norm_le_const (.of_forall fun ω ↦ hnorm _)).trans (by simp))
    ((ae_tendsto_gram ℕ).mono fun x hx ↦ tendsto_integral_cexp_rawForm_of_gram hX hrot m T hx)
  simpa using h

end Compression

/-! ### Reduction of a matrix by a rotation -/

section Rotation

/-- The matrix `V A Vᵗ`, extended by `0`, for the block of order `n` of `A`. -/
private def rotExt {n : ℕ} (V : Fin n → Fin n → ℝ) (A : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  if h : a < n ∧ b < n then ∑ c : Fin n, ∑ d : Fin n, V ⟨a, h.1⟩ c * V ⟨b, h.2⟩ d * A c d else 0

private lemma rotExt_eq_zero {n : ℕ} (V : Fin n → Fin n → ℝ) (A : ℕ → ℕ → ℝ) {a b : ℕ} (h : ¬ (a < n ∧ b < n)) : rotExt V A a b = 0 := dite_eq_right h

private lemma rotExt_fin {n : ℕ} (V : Fin n → Fin n → ℝ) (A : ℕ → ℕ → ℝ) (a b : Fin n) :
    rotExt V A a b = (Matrix.of V * (Matrix.of fun c d : Fin n ↦ A c d) * (Matrix.of V).transpose) a b := by
  rw [rotExt, dite_eq_left ⟨a.2, b.2⟩, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by simp only [Matrix.of_apply, Matrix.transpose_apply]; ring

/-- Every matrix is reduced by a rotation. -/
private lemma exists_isReduced_rotExt (n : ℕ) (A : ℕ → ℕ → ℝ) :
    ∃ V : Fin n → Fin n → ℝ, (∀ i j, ∑ p, V i p * V j p = if i = j then 1 else 0) ∧ IsReducedMatrix n (rotExt V A) := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun c d ↦ A c d
  let H : Matrix (Fin n) (Fin n) ℝ := M * M.transpose + M.transpose * M
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [H, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
  let W : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let l := hH.eigenvalues
  let σ : Equiv.Perm (Fin n) := Tuple.sort fun i ↦ -l i
  have hW : W.transpose * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hH.eigenvectorUnitary.2
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hs' : H = W * Matrix.diagonal l * W.transpose := hs
  have hD : W.transpose * H * W = Matrix.diagonal l := by
    calc W.transpose * H * W = (W.transpose * W) * Matrix.diagonal l * (W.transpose * W) := by
          rw [hs']
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.one_mul, Matrix.mul_one]
  let V : Fin n → Fin n → ℝ := fun i p ↦ W p (σ i)
  have hV : ∀ i j, ∑ p, V i p * V j p = if i = j then 1 else 0 := fun i j ↦ by
    have := congrFun (congrFun hW (σ i)) (σ j)
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply, σ.injective.eq_iff] using this
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of V
  have hUU : U * U.transpose = 1 := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, U] using hV i j
  have hUU' : U.transpose * U = 1 := mul_eq_one_comm.1 hUU
  have hUH : U * H * U.transpose = Matrix.diagonal fun i ↦ l (σ i) := by
    ext i j
    have h1 : (U * H * U.transpose) i j = (W.transpose * H * W) (σ i) (σ j) := rfl
    rw [h1, hD]
    simp only [Matrix.diagonal_apply, σ.injective.eq_iff]
  let B : Matrix (Fin n) (Fin n) ℝ := U * M * U.transpose
  have hB : B * B.transpose + B.transpose * B = Matrix.diagonal fun i ↦ l (σ i) := by
    rw [← hUH]
    have e1 : B * B.transpose = U * (M * M.transpose) * U.transpose := by
      calc B * B.transpose = U * M * (U.transpose * U) * M.transpose * U.transpose := by
            simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = _ := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have e2 : B.transpose * B = U * (M.transpose * M) * U.transpose := by
      calc B.transpose * B = U * M.transpose * (U.transpose * U) * M * U.transpose := by
            simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = _ := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e1, e2, ← Matrix.add_mul, ← Matrix.mul_add]
  have hBe : ∀ a b : Fin n, rotExt V A a b = B a b := fun a b ↦ rotExt_fin V A a b
  have hent : ∀ a b : Fin n, ∑ c ∈ Finset.range n, (rotExt V A a c * rotExt V A b c + rotExt V A c a * rotExt V A c b) = if a = b then l (σ a) else 0 := by
    intro a b
    have h1 := congrFun (congrFun hB a) b
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib, Matrix.diagonal_apply] at h1
    rw [Finset.sum_range, ← h1]
    exact Finset.sum_congr rfl fun c _ ↦ by simp only [hBe, Matrix.transpose_apply]
  refine ⟨V, hV, fun a ha b hb hab ↦ ?_, fun a b hab hb ↦ ?_⟩
  · have h1 := hent ⟨a, ha⟩ ⟨b, hb⟩
    rwa [ite_eq_right (by simpa using hab)] at h1
  · have h1 : ∀ a : Fin n, rowColNorm n (rotExt V A) a = l (σ a) := fun a ↦ by
      have h2 := hent a a
      rw [ite_eq_left rfl] at h2
      rw [← h2, rowColNorm]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    have h2 := Tuple.monotone_sort (fun i ↦ -l i) (show (⟨a, hab.trans_lt hb⟩ : Fin n) ≤ ⟨b, hb⟩ from hab)
    have h3 : l (σ ⟨b, hb⟩) ≤ l (σ ⟨a, hab.trans_lt hb⟩) := by simpa using h2
    rw [← h1, ← h1] at h3
    exact h3

/-- A rotation of the matrix does not change the law of the quadratic form. -/
private lemma integral_cexp_rawForm_rotExt {n : ℕ} (m : ℕ) (T A : ℕ → ℕ → ℝ) {V : Fin n → Fin n → ℝ}
    (hV : ∀ i j, ∑ p, V i p * V j p = if i = j then 1 else 0) :
    ∫ x, Complex.exp ((rawForm T (rotExt V A) m n x : ℂ) * Complex.I) ∂stdGaussianInfinitePi (ℕ × ℕ) =
      ∫ x, Complex.exp ((rawForm T A m n x : ℂ) * Complex.I) ∂stdGaussianInfinitePi (ℕ × ℕ) := by
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of V
  have hUU : U * U.transpose = 1 := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, U] using hV i j
  have hUU' : U.transpose * U.transpose.transpose = 1 := by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.1 hUU
  let G : (ℕ → ℕ → ℝ) → (Fin n × Fin m → ℝ) → ℂ := fun A y ↦
    Complex.exp (((∑ i : Fin m, ∑ j : Fin m, T i j * ∑ a : Fin n, ∑ b : Fin n, A a b * (y (a, i) * y (b, j)) : ℝ) : ℂ) * Complex.I)
  have hG : ∀ A, Measurable (G A) := fun A ↦ by fun_prop
  have hinj : Function.Injective fun t : Fin n × Fin m ↦ ((t.1 : ℕ), (t.2 : ℕ)) := fun s t h ↦ by
    simpa [Prod.ext_iff, Fin.ext_iff] using h
  have h1 : ∀ A, ∫ x, Complex.exp ((rawForm T A m n x : ℂ) * Complex.I) ∂stdGaussianInfinitePi (ℕ × ℕ) = ∫ y, G A y ∂stdGaussianPi (Fin n × Fin m) := fun A ↦ by
    rw [← integral_stdGaussianInfinitePi_comp hinj (hG A)]
    simp only [rawForm, Finset.sum_range, G]
  rw [h1, h1]
  have hm : Measurable fun (y : Fin n × Fin m → ℝ) (t : Fin n × Fin m) ↦ ∑ l, U.transpose t.1 l * y (l, t.2) := by fun_prop
  have h2 := integral_map (μ := stdGaussianPi (Fin n × Fin m)) hm.aemeasurable (f := G A) (hG A).aestronglyMeasurable
  rw [stdGaussianPi_map_rotate U.transpose hUU'] at h2
  rw [h2]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [G]
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have h3 : ∀ a b : Fin n, rotExt V A a b = ∑ c : Fin n, ∑ d : Fin n, V a c * V b d * A c d := fun a b ↦ dite_eq_left ⟨a.2, b.2⟩
  simp only [h3, Matrix.transpose_apply, U, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun t ↦ (t.2.2.1, t.2.2.2, t.2.1, t.1), fun t ↦ (t.2.2.2, t.2.2.1, t.1, t.2.1), fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun t ↦ ?_
  simp only [Equiv.coe_fn_mk]
  ring

/-- The trace of a finite block of a matrix. -/
private def trSum (n : ℕ) (B : ℕ → ℕ → ℝ) : ℝ := ∑ a ∈ Finset.range n, B a a

private lemma rawForm_eq (T B : ℕ → ℕ → ℝ) (m n : ℕ) (x : ℕ × ℕ → ℝ) :
    rawForm T B m n x = trSum m T * trSum n B + centeredForm (Finset.range n ×ˢ Finset.range m) (tensorMatrix T B) x := by
  have h1 : trSum m T * trSum n B = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j *
      ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, B a b * (if i = j ∧ a = b then 1 else 0) := by
    rw [trSum, trSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (fun h ↦ absurd hi h)]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm]) (fun h ↦ absurd ha h)]
    simp
  rw [h1, centeredForm_tensorMatrix, rawForm]
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma integral_cexp_rawForm (T B : ℕ → ℕ → ℝ) (m n : ℕ) :
    ∫ x, Complex.exp ((rawForm T B m n x : ℂ) * Complex.I) ∂stdGaussianInfinitePi (ℕ × ℕ) =
      Complex.exp (((trSum m T * trSum n B : ℝ) : ℂ) * Complex.I) * formChar (Finset.range n ×ˢ Finset.range m) (tensorMatrix T B) := by
  rw [formChar, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [rawForm_eq, ← Complex.exp_add, Complex.ofReal_add, add_mul]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

private lemma measurableSet_isReduced {E : Type*} [MeasurableSpace E] {B : E → ℕ → ℕ → ℝ} (hB : ∀ a b, Measurable fun e ↦ B e a b) (n : ℕ) :
    MeasurableSet {e | IsReducedMatrix n (B e)} := by
  have h1 : {e | IsReducedMatrix n (B e)} = {e | (∀ a b : ℕ, a < n → b < n → a ≠ b → ∑ c ∈ Finset.range n, (B e a c * B e b c + B e c a * B e c b) = 0) ∧
      ∀ a b : ℕ, a ≤ b → b < n → rowColNorm n (B e) b ≤ rowColNorm n (B e) a} := by
    ext e
    exact ⟨fun h ↦ ⟨fun a b ha hb ↦ h.off_diag a ha b hb, h.anti⟩, fun h ↦ ⟨fun a ha b hb ↦ h.1 a b ha hb, h.2⟩⟩
  rw [h1]
  have h2 : ∀ a, Measurable fun e ↦ rowColNorm n (B e) a := fun a ↦ by
    unfold rowColNorm
    fun_prop
  refine measurableSet_setOfPred.2 (Measurable.and ?_ ?_)
  · exact Measurable.forall fun a ↦ Measurable.forall fun b ↦ Measurable.imp measurable_const (Measurable.imp measurable_const
      (Measurable.imp measurable_const (measurableSet_setOfPred.1 (measurableSet_eq_fun (by fun_prop) (by fun_prop)))))
  · exact Measurable.forall fun a ↦ Measurable.forall fun b ↦ Measurable.imp measurable_const (Measurable.imp measurable_const
      (measurableSet_setOfPred.1 (measurableSet_le (h2 b) (h2 a))))

/-- For a jointly rotatable array there are random reduced matrices that give in the limit the
characteristic function of the array. -/
private lemma exists_reduced_matrices [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsJointlyRotatable X P) :
    ∃ B : ℕ → Ω → ℕ → ℕ → ℝ, (∀ n, Measurable (B n)) ∧ (∀ n, ∀ᵐ ω ∂P, IsReducedMatrix n (B n ω)) ∧
      (∀ n ω a b, ¬ (a < n ∧ b < n) → B n ω a b = 0) ∧
        ∀ (m : ℕ) (T : ℕ → ℕ → ℝ), Tendsto (fun n ↦ ∫ ω, Complex.exp (((trSum m T * trSum n (B n ω) : ℝ) : ℂ) * Complex.I) *
          formChar (Finset.range n ×ˢ Finset.range m) (tensorMatrix T (B n ω)) ∂P) atTop
            (𝓝 (∫ ω, Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
  have hsel : ∀ n : ℕ, ∃ V : Ω → Fin n → Fin n → ℝ, Measurable V ∧ ∀ᵐ ω ∂P,
      (∀ i j, ∑ p, V ω i p * V ω j p = if i = j then 1 else 0) ∧ IsReducedMatrix n (rotExt (V ω) fun a b ↦ X a b ω / n) := by
    intro n
    let D : Set (Ω × (Fin n → Fin n → ℝ)) := {z | (∀ i j, ∑ p, z.2 i p * z.2 j p = if i = j then 1 else 0) ∧
      IsReducedMatrix n (rotExt z.2 fun a b ↦ X a b z.1 / n)}
    have hD : MeasurableSet D := by
      refine MeasurableSet.inter ?_ (measurableSet_isReduced (fun a b ↦ ?_) n)
      · exact measurableSet_setOfPred.2 (Measurable.forall fun i ↦ Measurable.forall fun j ↦
          measurableSet_setOfPred.1 (measurableSet_eq_fun (by fun_prop) (by fun_prop)))
      · unfold rotExt
        by_cases h : a < n ∧ b < n
        · simp only [h, and_self, dite_true]
          fun_prop
        · simp only [h, dite_false]
          exact measurable_const
    obtain ⟨V, hV, hVD⟩ := MeasureTheory.exists_measurable_selection_ae_of_standardBorelSpace hD P
    refine ⟨V, hV, hVD.mono fun ω h ↦ ?_⟩
    obtain ⟨W, hW⟩ := exists_isReduced_rotExt n fun a b ↦ X a b ω / n
    exact h ⟨(ω, W), hW, rfl⟩
  choose V hV hVD using hsel
  refine ⟨fun n ω ↦ rotExt (V n ω) fun a b ↦ X a b ω / n, fun n ↦ ?_, fun n ↦ (hVD n).mono fun ω h ↦ h.2, fun n ω a b h ↦ rotExt_eq_zero _ _ h,
    fun m T ↦ (tendsto_integral_cexp_rawForm hX hrot m T).congr fun n ↦ integral_congr_ae ((hVD n).mono fun ω h ↦ ?_)⟩
  · refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_
    unfold rotExt
    have := hV n
    by_cases h : a < n ∧ b < n
    · simp only [h, and_self, dite_true]
      fun_prop
    · simp only [h, dite_false]
      exact measurable_const
  · dsimp only
    rw [← integral_cexp_rawForm, integral_cexp_rawForm_rotExt m T _ h.1]

end Rotation

/-! ### Tightness and the mixing measure -/

section Mixing

private lemma measurable_formChar_tens {E : Type*} [MeasurableSpace E] {B : E → ℕ → ℕ → ℝ} (hB : Measurable B) (S : Finset (ℕ × ℕ)) (T : ℕ → ℕ → ℝ) :
    Measurable fun e ↦ formChar S (tensorMatrix T (B e)) := by
  have hB' : ∀ a b, Measurable fun e ↦ B e a b := fun a b ↦ (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hB)
  have h1 : Measurable fun z : E × (ℕ × ℕ → ℝ) ↦ centeredForm S (tensorMatrix T (B z.1)) z.2 := by
    unfold centeredForm tensorMatrix
    refine Finset.measurable_fun_sum _ fun s _ ↦ Finset.measurable_fun_sum _ fun t _ ↦ ?_
    have : Measurable fun z : E × (ℕ × ℕ → ℝ) ↦ B z.1 s.1 t.1 := (hB' s.1 t.1).comp measurable_fst
    exact (measurable_const.mul this).mul ((((measurable_pi_apply s).comp measurable_snd).mul ((measurable_pi_apply t).comp measurable_snd)).sub measurable_const)
  have h2 : Measurable fun z : E × (ℕ × ℕ → ℝ) ↦ Complex.exp ((centeredForm S (tensorMatrix T (B z.1)) z.2 : ℂ) * Complex.I) := by fun_prop
  exact h2.stronglyMeasurable.integral_prod_right'.measurable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

/-- The conclusion of `exists_reduced_matrices`. -/
private structure IsReduction (X : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) (B : ℕ → Ω → ℕ → ℕ → ℝ) : Prop where
  measurable : ∀ n, Measurable (B n)
  ae_isReduced : ∀ n, ∀ᵐ ω ∂P, IsReducedMatrix n (B n ω)
  eq_zero : ∀ n ω a b, ¬ (a < n ∧ b < n) → B n ω a b = 0
  tendsto : ∀ (m : ℕ) (T : ℕ → ℕ → ℝ), Tendsto (fun n ↦ ∫ ω, Complex.exp (((trSum m T * trSum n (B n ω) : ℝ) : ℂ) * Complex.I) *
    formChar (Finset.range n ×ˢ Finset.range m) (tensorMatrix T (B n ω)) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P))

private lemma continuous_charFun_entry [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (i j : ℕ) :
    Continuous fun t : ℝ ↦ ∫ ω, Complex.exp (((t * X i j ω : ℝ) : ℂ) * Complex.I) ∂P :=
  continuous_of_dominated (bound := fun _ ↦ 1) (fun t ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (fun t ↦ .of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le) (integrable_const _) (.of_forall fun ω ↦ by fun_prop)

@[local fun_prop]
private lemma measurable_frobeniusSq (S : Finset ℕ) : Measurable (frobeniusSq S) := by
  unfold frobeniusSq
  fun_prop

@[local fun_prop]
private lemma measurable_traceSq (S : Finset ℕ) : Measurable (traceSq S) := by
  unfold traceSq
  fun_prop

@[local fun_prop]
private lemma measurable_trSum (n : ℕ) : Measurable (trSum n) := by
  unfold trSum
  fun_prop

/-- The square norms of the random matrices are tight. -/
private lemma exists_frob_le [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) {B : ℕ → Ω → ℕ → ℕ → ℝ} (h : IsReduction X P B) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, P.real {ω | K ≤ frobeniusSq (Finset.range n) (B n ω)} ≤ ε := by
  have h0 := (continuous_charFun_entry (P := P) hX 0 1).tendsto 0
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, integral_const, probReal_univ, one_smul] at h0
  obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 h0 (ε / 4) (by positivity))
  set t := δ / 2 with ht
  have ht0 : 0 < t := by positivity
  have hφ := hδt (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0, ht]; linarith)
  let T : ℕ → ℕ → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then t else 0
  have hl := h.tendsto 2 T
  have e1 : trSum 2 T = 0 := by simp [trSum, T, Finset.sum_range_succ]
  have e2 : frobeniusSq (Finset.range 2) T = t ^ 2 := by simp [frobeniusSq, T, Finset.sum_range_succ]
  have e3 : traceSq (Finset.range 2) T = 0 := by simp [traceSq, T, Finset.sum_range_succ]
  have e4 : ∀ ω, ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, T i j * X i j ω = t * X 0 1 ω := fun ω ↦ by
    simp [T, Finset.sum_range_succ]
  simp only [e1, e4, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul] at hl
  refine ⟨8 / t ^ 2, by positivity, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hl (ε / 4) (by positivity)] with n hn
  set F : Ω → ℂ := fun ω ↦ formChar (Finset.range n ×ˢ Finset.range 2) (tensorMatrix T (B n ω)) with hF
  have hFm : Measurable F := measurable_formChar_tens (h.measurable n) _ _
  have hF1 : ∀ ω, ‖F ω‖ ≤ 1 := fun ω ↦ norm_formChar_le_one _ _
  have hFint : Integrable F P := (integrable_const (1 : ℝ)).mono' hFm.aestronglyMeasurable (.of_forall hF1)
  have hd : 1 - ∫ ω, ‖F ω‖ ∂P ≤ ε / 2 := by
    have h1 : dist (∫ ω, F ω ∂P) 1 < ε / 2 := (dist_triangle _ _ _).trans_lt (lt_of_lt_of_eq (add_lt_add hn hφ) (by ring))
    rw [dist_comm, dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (1 : ℂ) (∫ ω, F ω ∂P)
    rw [norm_one] at h2
    linarith [norm_integral_le_integral_norm (μ := P) F]
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω ↦ 1 - ‖F ω‖) (.of_forall fun ω ↦ sub_nonneg.2 (hF1 ω))
    ((integrable_const _).sub hFint.norm) (1 / 2)
  rw [integral_sub (integrable_const _) hFint.norm] at hmk
  simp only [integral_const, probReal_univ, one_smul] at hmk
  have hsub : P.real {ω | 8 / t ^ 2 ≤ frobeniusSq (Finset.range n) (B n ω)} ≤ P.real {ω | 1 / 2 ≤ 1 - ‖F ω‖} := by
    refine measureReal_mono fun ω hω ↦ ?_
    have hω' : 8 / t ^ 2 ≤ frobeniusSq (Finset.range n) (B n ω) := hω
    have h1 := norm_formChar_pow_four_le (Finset.range n ×ˢ Finset.range 2) (tensorMatrix T (B n ω))
    rw [symmNorm_tensorMatrix, e2, e3, zero_mul, add_zero] at h1
    have h2 : 16 ≤ 1 + 4 * (t ^ 2 * frobeniusSq (Finset.range n) (B n ω) / 2) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < t ^ 2)).1 hω'
      linarith
    have h3 : ‖F ω‖ ^ 4 ≤ (1 / 2) ^ 4 := (h1.trans (inv_anti₀ (by norm_num) h2)).trans (by norm_num)
    have h4 : ‖F ω‖ ≤ 1 / 2 := le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h3
    change 1 / 2 ≤ 1 - ‖F ω‖
    linarith
  linarith

/-- The traces of the random matrices are tight. -/
private lemma exists_trSum_le [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) {B : ℕ → Ω → ℕ → ℕ → ℝ} (h : IsReduction X P B) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop, P.real {ω | L ≤ |trSum n (B n ω)|} ≤ ε := by
  obtain ⟨K, hK0, hK⟩ := exists_frob_le hX h (half_pos hε)
  let γ := stdGaussianInfinitePi (ℕ × ℕ)
  let q : ℕ → Ω × (ℕ × ℕ → ℝ) → ℝ := fun n z ↦ rawForm (fun _ _ ↦ 1) (B n z.1) 1 n z.2
  have hB' : ∀ n a b, Measurable fun e ↦ B n e a b := fun n a b ↦ (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (h.measurable n))
  have hq : ∀ n, Measurable (q n) := fun n ↦ by
    simp only [q]
    unfold rawForm
    refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.mul
      (Finset.measurable_fun_sum _ fun a _ ↦ Finset.measurable_fun_sum _ fun b _ ↦ ?_)
    exact ((hB' n a b).comp measurable_fst).mul (((measurable_pi_apply _).comp measurable_snd).mul ((measurable_pi_apply _).comp measurable_snd))
  have hprob : ∀ n, IsProbabilityMeasure ((P.prod γ).map (q n)) := fun n ↦ (Measure.isProbabilityMeasure_map_iff (hq n).aemeasurable).2 inferInstance
  have htight : IsTightMeasureSet (Set.range fun n ↦ (P.prod γ).map (q n)) := by
    refine isTightMeasureSet_of_tendsto_charFun (continuous_charFun_entry (P := P) hX 0 0).continuousAt fun u ↦ ?_
    have h1 := h.tendsto 1 fun _ _ ↦ u
    simp only [Finset.sum_range_one] at h1
    refine h1.congr fun n ↦ ?_
    have hm : Measurable fun z ↦ Complex.exp ((u : ℂ) * (q n z : ℂ) * Complex.I) := by
      have := hq n
      fun_prop
    rw [charFun_apply_real, integral_map (hq n).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_prod _ ((integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun z ↦ by
        rw [← Complex.ofReal_mul]; exact (Complex.norm_exp_ofReal_mul_I _).le))]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← integral_cexp_rawForm]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [q, rawForm, Finset.sum_range_one, one_mul, Complex.ofReal_mul]
  obtain ⟨C, hC, hCε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight (ENNReal.ofReal (ε / 4)) (by simpa using hε)
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  let L : ℝ := max (R + 1) (8 * K + 1)
  have hL1 : R < L := (lt_add_one R).trans_le (le_max_left _ _)
  have hL2 : 8 * K + 1 ≤ L := le_max_right _ _
  have hL0 : 0 < L := by linarith
  have hL3 : 8 * K ≤ L ^ 2 := by nlinarith
  refine ⟨2 * L, by positivity, hK.mono fun n hn ↦ ?_⟩
  let E : Set Ω := {ω | 2 * L ≤ |trSum n (B n ω)| ∧ frobeniusSq (Finset.range n) (B n ω) < K}
  have hEm : MeasurableSet E := (measurableSet_le measurable_const (continuous_abs.measurable.comp ((measurable_trSum n).comp (h.measurable n)))).inter
    (measurableSet_lt ((measurable_frobeniusSq _).comp (h.measurable n)) measurable_const)
  let D : Set (Ω × (ℕ × ℕ → ℝ)) := {z | L ≤ |q n z|}
  have hDm : MeasurableSet D := measurableSet_le measurable_const (continuous_abs.measurable.comp (hq n))
  have hDε : (P.prod γ) D ≤ ENNReal.ofReal (ε / 4) := by
    refine le_trans ?_ (hCε _ ⟨n, rfl⟩)
    dsimp only
    rw [Measure.map_apply (hq n) hC.measurableSet.compl]
    refine measure_mono fun z hz hzC ↦ ?_
    have h1 := hR _ hzC
    rw [Real.norm_eq_abs] at h1
    exact absurd (show L ≤ |q n z| from hz) (not_le.2 (h1.trans_lt hL1))
  have hslice : ∀ ω ∈ E, (2⁻¹ : ℝ≥0∞) ≤ γ (Prod.mk ω ⁻¹' D) := by
    rintro ω ⟨h1, h2⟩
    let g : (ℕ × ℕ → ℝ) → ℝ := fun x ↦ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, B n ω a b * (x (a, 0) * x (b, 0) - if 0 = 0 ∧ a = b then 1 else 0)
    obtain ⟨h3, h4⟩ := memLp_and_integral_sq_centered_double_sum_le n (B n ω) 0 0
    have h5 : ∀ x, q n (ω, x) = trSum n (B n ω) + g x := fun x ↦ by
      simp only [q]
      rw [rawForm_eq, centeredForm_tensorMatrix]
      simp [trSum, g]
    have h6 := mul_meas_ge_le_integral_of_nonneg (μ := γ) (f := fun x ↦ g x ^ 2) (.of_forall fun x ↦ sq_nonneg _) h3.integrable_sq (L ^ 2)
    have h7 : γ.real {x | L ^ 2 ≤ g x ^ 2} ≤ 1 / 2 := by
      have h8 : L ^ 2 * γ.real {x | L ^ 2 ≤ g x ^ 2} ≤ L ^ 2 * (1 / 2) := (h6.trans h4).trans (by linarith)
      exact le_of_mul_le_mul_left h8 (by positivity)
    have h9 : (Prod.mk ω ⁻¹' D)ᶜ ⊆ {x | L ^ 2 ≤ g x ^ 2} := fun x hx ↦ by
      have h10 : |q n (ω, x)| < L := not_le.1 hx
      rw [h5] at h10
      have h11 : L ≤ |g x| := by
        have := abs_sub_abs_le_abs_sub (trSum n (B n ω)) (-g x)
        rw [abs_neg, sub_neg_eq_add] at this
        linarith
      change L ^ 2 ≤ g x ^ 2
      rw [← sq_abs (g x)]
      exact pow_le_pow_left₀ hL0.le h11 2
    have hSm : MeasurableSet (Prod.mk ω ⁻¹' D) := measurable_prodMk_left hDm
    have h12 : γ.real (Prod.mk ω ⁻¹' D)ᶜ ≤ 1 / 2 := (measureReal_mono h9).trans h7
    rw [probReal_compl_eq_one_sub hSm] at h12
    have h13 : 1 / 2 ≤ γ.real (Prod.mk ω ⁻¹' D) := by linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top γ (Prod.mk ω ⁻¹' D))]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h13)
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hE1 : P E * 2⁻¹ ≤ ENNReal.ofReal (ε / 4) := by
    refine le_trans ?_ hDε
    rw [Measure.prod_apply hDm, mul_comm, ← setLIntegral_const]
    exact (setLIntegral_mono' hEm hslice).trans (setLIntegral_le_lintegral _ _)
  have hE2 : P.real E ≤ ε / 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h1
    change (P E).toReal ≤ _
    linarith
  have hcov : {ω | 2 * L ≤ |trSum n (B n ω)|} ⊆ {ω | K ≤ frobeniusSq (Finset.range n) (B n ω)} ∪ E := fun ω hω ↦
    (le_or_gt K (frobeniusSq (Finset.range n) (B n ω))).imp id fun h ↦ ⟨hω, h⟩
  linarith [(measureReal_mono (μ := P) hcov).trans (measureReal_union_le _ _)]

/-- The random coefficients: the matrix, the limits of the square norms and of the traces of the
squares, and the limit of the traces. -/
private abbrev Coef : Type := (ℕ → ℕ → ℝ) × ℝ × ℝ × ℝ

/-- The square norm of an infinite matrix, as a limit over squares. -/
private noncomputable def limFrob (A : ℕ → ℕ → ℝ) : ℝ := limUnder atTop fun M ↦ frobeniusSq (Finset.range M) A

/-- The trace of the square of an infinite matrix, as a limit over squares. -/
private noncomputable def limTwist (A : ℕ → ℕ → ℝ) : ℝ := limUnder atTop fun M ↦ traceSq (Finset.range M) A

@[local fun_prop]
private lemma measurable_limFrob : Measurable limFrob :=
  (StronglyMeasurable.limUnder fun M ↦ (measurable_frobeniusSq (Finset.range M)).stronglyMeasurable).measurable

@[local fun_prop]
private lemma measurable_limTwist : Measurable limTwist :=
  (StronglyMeasurable.limUnder fun M ↦ (measurable_traceSq (Finset.range M)).stronglyMeasurable).measurable

/-- The coefficients for which the Gaussian series exists. -/
private def IsGood (z : Coef) : Prop :=
  Tendsto (fun M ↦ frobeniusSq (Finset.range M) z.1) atTop (𝓝 (limFrob z.1)) ∧ Tendsto (fun M ↦ traceSq (Finset.range M) z.1) atTop (𝓝 (limTwist z.1)) ∧
    |z.2.2.1 - limTwist z.1| ≤ z.2.1 - limFrob z.1

private lemma measurableSet_isGood : MeasurableSet {z | IsGood z} := by
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_tendsto_fun (fun M ↦ (measurable_frobeniusSq _).comp measurable_fst) (measurable_limFrob.comp measurable_fst)
  · exact measurableSet_tendsto_fun (fun M ↦ (measurable_traceSq _).comp measurable_fst) (measurable_limTwist.comp measurable_fst)
  · have h1 : Measurable fun z : Coef ↦ z.2.2.1 - limTwist z.1 := by fun_prop
    have h2 : Measurable fun z : Coef ↦ z.2.1 - limFrob z.1 := by fun_prop
    exact measurableSet_le (continuous_abs.measurable.comp h1) h2

/-- The variance of the noise in a linear combination of the entries. -/
private noncomputable def noiseVar (m : ℕ) (T : ℕ → ℕ → ℝ) (z : Coef) : ℝ :=
  frobeniusSq (Finset.range m) T * (z.2.1 - limFrob z.1) + traceSq (Finset.range m) T * (z.2.2.1 - limTwist z.1)

private lemma noiseVar_nonneg (m : ℕ) (T : ℕ → ℕ → ℝ) {z : Coef} (hz : IsGood z) : 0 ≤ noiseVar m T z := by
  have h1 := abs_traceSq_le (Finset.range m) T
  have h2 : |traceSq (Finset.range m) T * (z.2.2.1 - limTwist z.1)| ≤ frobeniusSq (Finset.range m) T * (z.2.1 - limFrob z.1) := by
    rw [abs_mul]
    exact mul_le_mul h1 hz.2.2 (abs_nonneg _) (frobeniusSq_nonneg _ _)
  rw [noiseVar]
  linarith [neg_le_of_abs_le h2]

/-- The characteristic function of the partial sums of the Gaussian series, for given coefficients.
-/
private noncomputable def mixChar (m : ℕ) (T : ℕ → ℕ → ℝ) (M : ℕ) (z : Coef) : ℂ :=
  Complex.exp (((trSum m T * z.2.2.2 : ℝ) : ℂ) * Complex.I) * (formChar (Finset.range M ×ˢ Finset.range m) (tensorMatrix T z.1) *
    ((Real.exp (-(noiseVar m T z / 2)) : ℝ) : ℂ))

private lemma measurable_mixChar (m : ℕ) (T : ℕ → ℕ → ℝ) (M : ℕ) : Measurable (mixChar m T M) := by
  have h1 : Measurable fun z : Coef ↦ formChar (Finset.range M ×ˢ Finset.range m) (tensorMatrix T z.1) := measurable_formChar_tens measurable_fst _ _
  unfold mixChar noiseVar
  fun_prop

private lemma norm_mixChar_le_one (m : ℕ) (T : ℕ → ℕ → ℝ) (M : ℕ) {z : Coef} (hz : IsGood z) : ‖mixChar m T M z‖ ≤ 1 := by
  rw [mixChar, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-(noiseVar m T z / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [noiseVar_nonneg m T hz])
  exact (mul_le_mul (norm_formChar_le_one _ _) h1 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)

/-- The characteristic function of a jointly rotatable array is a mixture of those of Gaussian
series. -/
private lemma exists_mixing_measure [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsJointlyRotatable X P) :
    ∃ μ : Measure Coef, IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, IsGood z) ∧
      ∀ (m : ℕ) (T : ℕ → ℕ → ℝ), Tendsto (fun M ↦ ∫ z, mixChar m T M z ∂μ) atTop
        (𝓝 (∫ ω, Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := exists_reduced_matrices hX hrot
  have hB : IsReduction X P B := ⟨hB1, hB2, hB3, hB4⟩
  let Z : ℕ → Ω → Coef := fun n ω ↦ (B n ω, frobeniusSq (Finset.range n) (B n ω), traceSq (Finset.range n) (B n ω), trSum n (B n ω))
  have hZ : ∀ n, Measurable (Z n) := fun n ↦ (hB1 n).prodMk (((measurable_frobeniusSq _).comp (hB1 n)).prodMk
    (((measurable_traceSq _).comp (hB1 n)).prodMk ((measurable_trSum _).comp (hB1 n))))
  let ν : ℕ → ProbabilityMeasure Coef := fun n ↦ ⟨P.map (Z n), (Measure.isProbabilityMeasure_map_iff (hZ n).aemeasurable).2 inferInstance⟩
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure Coef) : Measure Coef) | μ ∈ Set.range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨ε', hε', hεε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
      rcases eq_or_ne ε ∞ with rfl | h
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, ENNReal.ofReal_toReal_le⟩
    obtain ⟨K, hK0, hK⟩ := exists_frob_le hX hB (half_pos hε')
    obtain ⟨L, hL0, hL⟩ := exists_trSum_le hX hB (half_pos hε')
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hK.and hL)
    have hone : ∀ n, ∃ C : Set Coef, IsCompact C ∧ (ν n : Measure Coef) Cᶜ ≤ ε := fun n ↦ by
      obtain ⟨C, hC, hCε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
        (isTightMeasureSet_singleton (μ := (ν n : Measure Coef))) ε hε
      exact ⟨C, hC, hCε _ rfl⟩
    choose C hC hCε using hone
    let D : Set Coef := (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-(K + 1)) (K + 1)) ×ˢ Set.Icc 0 K ×ˢ Set.Icc (-K) K ×ˢ Set.Icc (-L) L
    have hD : IsCompact D := (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    refine ⟨D ∪ ⋃ n ∈ Finset.range n₀, C n, hD.union ((Finset.range n₀).isCompact_biUnion fun n _ ↦ hC n), ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    by_cases hn : n < n₀
    · refine (measure_mono (Set.compl_subset_compl.2 ?_)).trans (hCε n)
      exact Set.subset_union_of_subset_right (Set.subset_biUnion_of_mem (u := C) (Finset.mem_coe.2 (Finset.mem_range.2 hn))) _
    · refine (measure_mono (Set.compl_subset_compl.2 Set.subset_union_left)).trans ?_
      change (P.map (Z n)) Dᶜ ≤ ε
      rw [Measure.map_apply (hZ n) hD.measurableSet.compl]
      have h1 : Z n ⁻¹' Dᶜ ⊆ {ω | K ≤ frobeniusSq (Finset.range n) (B n ω)} ∪ {ω | L ≤ |trSum n (B n ω)|} := fun ω hω ↦ by
        by_contra hlt
        rw [Set.mem_union, not_or] at hlt
        have h2 : frobeniusSq (Finset.range n) (B n ω) < K := not_le.1 hlt.1
        have h3 : |trSum n (B n ω)| < L := not_le.1 hlt.2
        have h4 := frobeniusSq_nonneg (Finset.range n) (B n ω)
        have h5 : |traceSq (Finset.range n) (B n ω)| ≤ K := (abs_traceSq_le _ _).trans h2.le
        refine hω ⟨fun a _ b _ ↦ abs_le.1 ?_, ⟨h4, h2.le⟩, abs_le.1 h5, abs_le.1 h3.le⟩
        change |B n ω a b| ≤ K + 1
        by_cases hab : a < n ∧ b < n
        · have h6 : B n ω a b ^ 2 ≤ frobeniusSq (Finset.range n) (B n ω) :=
            (Finset.single_le_sum (f := fun b ↦ B n ω a b ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.2 hab.2)).trans
              (Finset.single_le_sum (f := fun a ↦ ∑ b ∈ Finset.range n, B n ω a b ^ 2) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (Finset.mem_range.2 hab.1))
          exact abs_le_of_sq_le_sq (by nlinarith) (by linarith)
        · rw [hB3 n ω a b hab, abs_zero]
          linarith
      refine le_trans ?_ hεε'
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      refine ENNReal.ofReal_le_ofReal (((measureReal_mono (μ := P) h1).trans (measureReal_union_le _ _)).trans ?_)
      have := hn₀ n (not_lt.1 hn)
      linarith [this.1, this.2]
  obtain ⟨μ₀, -, φ, hφ, hμ₀⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  have hconv : TendstoInDistribution (fun n ω ↦ id (Z (φ n) ω)) atTop (fun z ↦ id (id z)) (fun _ ↦ P) (μ₀ : Measure Coef) := by
    refine ⟨fun n ↦ (hZ _).aemeasurable, aemeasurable_id, ?_⟩
    have e : (⟨(μ₀ : Measure Coef).map fun z ↦ id (id z), inferInstance⟩ : ProbabilityMeasure Coef) = μ₀ := Subtype.ext Measure.map_id
    rw [e]
    exact hμ₀
  obtain ⟨Ω', mΩ', P', ξ', ξ₀, hP', hξ', hξ₀, hid₀, hid, hae⟩ := exists_coupling_comp_tendsto (f := fun _ ↦ id) (f₀ := id) (ξ₀ := id)
    (fun n ↦ hZ (φ n)) measurable_id (fun _ ↦ measurable_id) measurable_id hconv
  have hμ₀' : P'.map ξ₀ = μ₀ := by rw [hid₀.map_eq, Measure.map_id]
  have hgood' : ∀ᵐ ω ∂P', ∀ n, IsReducedMatrix (φ n) (ξ' n ω).1 ∧ (ξ' n ω).2.1 = frobeniusSq (Finset.range (φ n)) (ξ' n ω).1 ∧
      (ξ' n ω).2.2.1 = traceSq (Finset.range (φ n)) (ξ' n ω).1 := by
    refine ae_all_iff.2 fun n ↦ (hid n).symm.ae_snd (p := fun z : Coef ↦ IsReducedMatrix (φ n) z.1 ∧ z.2.1 = frobeniusSq (Finset.range (φ n)) z.1 ∧
      z.2.2.1 = traceSq (Finset.range (φ n)) z.1) ?_ ((hB2 (φ n)).mono fun ω h ↦ ⟨h, rfl, rfl⟩)
    refine (measurableSet_isReduced (fun a b ↦ by fun_prop) _).inter (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
    · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  let g : (m : ℕ) → (T : ℕ → ℕ → ℝ) → ℕ → Coef → ℂ := fun m T n z ↦ Complex.exp (((trSum m T * z.2.2.2 : ℝ) : ℂ) * Complex.I) *
    formChar (Finset.range (φ n) ×ˢ Finset.range m) (tensorMatrix T z.1)
  have hdet : ∀ᵐ ω ∂P', IsGood (ξ₀ ω) ∧ ∀ (m : ℕ) (T : ℕ → ℕ → ℝ), ∃ Λ : ℂ,
      Tendsto (fun M ↦ mixChar m T M (ξ₀ ω)) atTop (𝓝 Λ) ∧ Tendsto (fun n ↦ g m T n (ξ' n ω)) atTop (𝓝 Λ) := by
    filter_upwards [hgood', hae] with ω h1 h2
    have h2' : Tendsto (fun n ↦ ξ' n ω) atTop (𝓝 (ξ₀ ω)) := h2
    have h3 : Tendsto (fun n ↦ (ξ' n ω).1) atTop (𝓝 (ξ₀ ω).1) := (continuous_fst.tendsto _).comp h2'
    have h4 : Tendsto (fun n ↦ (ξ' n ω).2.1) atTop (𝓝 (ξ₀ ω).2.1) := ((continuous_fst.comp continuous_snd).tendsto _).comp h2'
    have h5 : Tendsto (fun n ↦ (ξ' n ω).2.2.1) atTop (𝓝 (ξ₀ ω).2.2.1) := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp h2'
    have h6 : Tendsto (fun n ↦ (ξ' n ω).2.2.2) atTop (𝓝 (ξ₀ ω).2.2.2) := ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp h2'
    simp only [fun n ↦ (h1 n).2.1] at h4
    simp only [fun n ↦ (h1 n).2.2] at h5
    obtain ⟨sA, tA, h7, h8, h9, h10⟩ := tendsto_formChar_of_isReducedMatrix hφ.tendsto_atTop (fun n ↦ (h1 n).1)
      (fun a b ↦ ((continuous_apply_apply a b).tendsto _).comp h3) h4 h5
    have e1 : limFrob (ξ₀ ω).1 = sA := h7.limUnder_eq
    have e2 : limTwist (ξ₀ ω).1 = tA := h8.limUnder_eq
    refine ⟨⟨by rwa [e1], by rwa [e2], by rwa [e1, e2]⟩, fun m T ↦ ?_⟩
    obtain ⟨Λ, h11, h12⟩ := h10 m T
    refine ⟨Complex.exp (((trSum m T * (ξ₀ ω).2.2.2 : ℝ) : ℂ) * Complex.I) * Λ, ?_, ?_⟩
    · refine (h11.const_mul _).congr fun M ↦ ?_
      rw [mixChar, noiseVar, e1, e2]
    · refine Tendsto.mul ?_ h12
      exact ((by fun_prop : Continuous fun r : ℝ ↦ Complex.exp (((trSum m T * r : ℝ) : ℂ) * Complex.I)).tendsto _).comp h6
  have hpos : ∀ᵐ z ∂(μ₀ : Measure Coef), IsGood z := by
    rw [← hμ₀', ae_map_iff hξ₀.aemeasurable measurableSet_isGood]
    exact hdet.mono fun ω h ↦ h.1
  refine ⟨μ₀, inferInstance, hpos, fun m T ↦ ?_⟩
  have hgm : ∀ n, Measurable (g m T n) := fun n ↦ by
    have := measurable_formChar_tens (measurable_fst (α := ℕ → ℕ → ℝ) (β := ℝ × ℝ × ℝ)) (Finset.range (φ n) ×ˢ Finset.range m) T
    simp only [g]
    fun_prop
  have hg1 : ∀ n z, ‖g m T n z‖ ≤ 1 := fun n z ↦ by
    simp only [g]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_formChar_le_one _ _
  have hf1 : ∀ M, ∀ᵐ ω ∂P', ‖mixChar m T M (ξ₀ ω)‖ ≤ 1 := fun M ↦ hdet.mono fun ω h ↦ norm_mixChar_le_one m T M h.1
  have hfm' : ∀ M, AEStronglyMeasurable (fun ω ↦ mixChar m T M (ξ₀ ω)) P' := fun M ↦ ((measurable_mixChar m T M).comp hξ₀).aestronglyMeasurable
  have hgm' : ∀ n, AEStronglyMeasurable (fun ω ↦ g m T n (ξ' n ω)) P' := fun n ↦ ((hgm n).comp (hξ' n)).aestronglyMeasurable
  have hfi : ∀ M, Integrable (fun ω ↦ mixChar m T M (ξ₀ ω)) P' := fun M ↦ (integrable_const (1 : ℝ)).mono' (hfm' M) (hf1 M)
  have hgi : ∀ n, Integrable (fun ω ↦ g m T n (ξ' n ω)) P' := fun n ↦ (integrable_const (1 : ℝ)).mono' (hgm' n) (.of_forall fun ω ↦ hg1 n _)
  have hdiff : Tendsto (fun n ↦ ∫ ω, (mixChar m T n (ξ₀ ω) - g m T n (ξ' n ω)) ∂P') atTop (𝓝 (∫ _, (0 : ℂ) ∂P')) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ)) (fun n ↦ (hfm' n).sub (hgm' n)) (integrable_const _) (fun n ↦ ?_) ?_
    · filter_upwards [hf1 n] with ω h1
      exact (norm_sub_le _ _).trans (by linarith [hg1 n (ξ' n ω)])
    · filter_upwards [hdet] with ω h
      obtain ⟨Λ, h4, h5⟩ := h.2 m T
      simpa only [sub_self] using h4.sub h5
  have hglim : Tendsto (fun n ↦ ∫ ω, g m T n (ξ' n ω) ∂P') atTop
      (𝓝 (∫ ω, Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
    refine ((hB4 m T).comp hφ.tendsto_atTop).congr fun n ↦ ?_
    exact ((hid n).comp (hgm n)).integral_eq.symm
  have hsum := hdiff.add hglim
  simp only [integral_zero, zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [integral_sub (hfi n) (hgi n), sub_add_cancel, ← hμ₀']
  exact (integral_map hξ₀.aemeasurable (measurable_mixChar m T n).aestronglyMeasurable).symm

end Mixing

/-! ### The Gaussian series with given coefficients -/

section Series

attribute [local fun_prop] measurable_centeredForm measurable_frobeniusSq measurable_traceSq measurable_trSum measurable_limFrob
  measurable_limTwist

/-- The indices of the two Gaussian arrays. -/
private abbrev NoiseIndex : Type := (ℕ × ℕ) ⊕ (ℕ × ℕ)

private lemma measurePreserving_stdGaussianInfinitePi_comp {ι κ : Type*} {p : κ → ι} (hp : Function.Injective p) :
    MeasurePreserving (fun (x : ι → ℝ) (k : κ) ↦ x (p k)) (stdGaussianInfinitePi ι) (stdGaussianInfinitePi κ) := by
  refine ⟨by fun_prop, ?_⟩
  have h := ((isStandardGaussianFamily_stdGaussianInfinitePi ι).iIndepFun.precomp hp).map_fun_eq_infinitePi_map fun k ↦ measurable_pi_apply (p k)
  refine h.trans ?_
  congr 1
  funext k
  exact ((isStandardGaussianFamily_stdGaussianInfinitePi ι).hasLaw (p k)).map_eq

private lemma indepFun_inl_inr : IndepFun (fun (w : NoiseIndex → ℝ) (t : ℕ × ℕ) ↦ w (Sum.inl t)) (fun w t ↦ w (Sum.inr t)) (stdGaussianInfinitePi NoiseIndex) := by
  have h := Kernel.iIndepFun.indepFun_set (Set.range (Sum.inl : ℕ × ℕ → NoiseIndex)) (Set.range (Sum.inr : ℕ × ℕ → NoiseIndex))
    Set.isCompl_range_inl_range_inr.disjoint (isStandardGaussianFamily_stdGaussianInfinitePi NoiseIndex).iIndepFun fun i ↦ measurable_pi_apply i
  have h1 : Measurable fun (y : Set.range (Sum.inl : ℕ × ℕ → NoiseIndex) → ℝ) (t : ℕ × ℕ) ↦ y ⟨Sum.inl t, t, rfl⟩ :=
    measurable_pi_iff.2 fun t ↦ measurable_pi_apply _
  have h2 : Measurable fun (y : Set.range (Sum.inr : ℕ × ℕ → NoiseIndex) → ℝ) (t : ℕ × ℕ) ↦ y ⟨Sum.inr t, t, rfl⟩ :=
    measurable_pi_iff.2 fun t ↦ measurable_pi_apply _
  exact IndepFun.comp h h1 h2

/-- The coefficient of the noise. -/
private noncomputable def noiseCoef (z : Coef) : ℝ :=
  (√((z.2.1 - limFrob z.1) + (z.2.2.1 - limTwist z.1)) + √((z.2.1 - limFrob z.1) - (z.2.2.1 - limTwist z.1))) / 2

/-- The coefficient of the transposed noise. -/
private noncomputable def noiseCoefTranspose (z : Coef) : ℝ :=
  (√((z.2.1 - limFrob z.1) + (z.2.2.1 - limTwist z.1)) - √((z.2.1 - limFrob z.1) - (z.2.2.1 - limTwist z.1))) / 2

@[local fun_prop]
private lemma measurable_noiseCoef : Measurable noiseCoef := by
  unfold noiseCoef
  fun_prop

@[local fun_prop]
private lemma measurable_noiseCoefTranspose : Measurable noiseCoefTranspose := by
  unfold noiseCoefTranspose
  fun_prop

private lemma sum_noise_sq (m : ℕ) (T : ℕ → ℕ → ℝ) {z : Coef} (hz : IsGood z) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (noiseCoef z * T i j + noiseCoefTranspose z * T j i) ^ 2 = noiseVar m T z := by
  have h0 := abs_le.1 hz.2.2
  have h1 := Real.sq_sqrt (show 0 ≤ (z.2.1 - limFrob z.1) + (z.2.2.1 - limTwist z.1) by linarith [h0.1])
  have h2 := Real.sq_sqrt (show 0 ≤ (z.2.1 - limFrob z.1) - (z.2.2.1 - limTwist z.1) by linarith [h0.2])
  have h3 : noiseCoef z ^ 2 + noiseCoefTranspose z ^ 2 = z.2.1 - limFrob z.1 := by
    rw [noiseCoef, noiseCoefTranspose]
    linear_combination (h1 + h2) / 2
  have h4 : 2 * (noiseCoef z * noiseCoefTranspose z) = z.2.2.1 - limTwist z.1 := by
    rw [noiseCoef, noiseCoefTranspose]
    linear_combination (h1 - h2) / 2
  have h5 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T j i ^ 2 = frobeniusSq (Finset.range m) T := Finset.sum_comm
  have h6 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (noiseCoef z * T i j + noiseCoefTranspose z * T j i) ^ 2 =
      noiseCoef z ^ 2 * frobeniusSq (Finset.range m) T + 2 * (noiseCoef z * noiseCoefTranspose z) * traceSq (Finset.range m) T +
        noiseCoefTranspose z ^ 2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T j i ^ 2 := by
    simp only [frobeniusSq, traceSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h6, h5, h4, noiseVar, ← h3]
  ring

/-- The partial sums of the Gaussian series, on the product of the space of the coefficients and of
the space of the noise. -/
private noncomputable def seriesSum (n i j : ℕ) (w : Coef × (NoiseIndex → ℝ)) : ℝ :=
  jointGaussianSum (fun w : Coef × (NoiseIndex → ℝ) ↦ w.1.2.2.2) (fun w ↦ noiseCoef w.1) (fun w ↦ noiseCoefTranspose w.1) (fun h k w ↦ w.1.1 h k)
    (fun h i w ↦ w.2 (Sum.inl (h, i))) (fun i j w ↦ w.2 (Sum.inr (i, j))) n i j w

private lemma measurable_seriesSum (n i j : ℕ) : Measurable (seriesSum n i j) := by
  have h1 : ∀ h k, Measurable fun w : Coef × (NoiseIndex → ℝ) ↦ w.1.1 h k := fun h k ↦ by fun_prop
  have h2 : ∀ t, Measurable fun w : Coef × (NoiseIndex → ℝ) ↦ w.2 t := fun t ↦ by fun_prop
  have h3 : Measurable fun w : Coef × (NoiseIndex → ℝ) ↦ if i = j then w.1.2.2.2 else 0 := by
    split_ifs
    · fun_prop
    · exact measurable_const
  have h4 : Measurable fun w : Coef × (NoiseIndex → ℝ) ↦ noiseCoef w.1 := by fun_prop
  have h5 : Measurable fun w : Coef × (NoiseIndex → ℝ) ↦ noiseCoefTranspose w.1 := by fun_prop
  unfold seriesSum jointGaussianSum
  exact ((h3.add (h4.mul (h2 _))).add (h5.mul (h2 _))).add (Finset.measurable_fun_sum _ fun h _ ↦ Finset.measurable_fun_sum _ fun k _ ↦
    (h1 h k).mul (((h2 _).mul (h2 _)).sub measurable_const))

/-- The characteristic function of the partial sums of the Gaussian series, for given coefficients.
-/
private lemma integral_cexp_seriesSum (m : ℕ) (T : ℕ → ℕ → ℝ) (M : ℕ) {z : Coef} (hz : IsGood z) :
    ∫ w, Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * seriesSum M i j (z, w) : ℝ) : ℂ) * Complex.I) ∂stdGaussianInfinitePi NoiseIndex =
      mixChar m T M z := by
  let S := Finset.range M ×ˢ Finset.range m
  let c : ℕ → ℕ → ℝ := fun i j ↦ noiseCoef z * T i j + noiseCoefTranspose z * T j i
  let f : (ℕ × ℕ → ℝ) → ℂ := fun x ↦ Complex.exp ((centeredForm S (tensorMatrix T z.1) x : ℂ) * Complex.I)
  let g : (ℕ × ℕ → ℝ) → ℂ := fun y ↦ Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, c i j * y (i, j) : ℝ) : ℂ) * Complex.I)
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have h1 : ∀ w : NoiseIndex → ℝ, ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * seriesSum M i j (z, w) =
      trSum m T * z.2.2.2 + (centeredForm S (tensorMatrix T z.1) (fun t ↦ w (Sum.inl t)) +
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, c i j * w (Sum.inr (i, j))) := fun w ↦ by
    have e1 : trSum m T * z.2.2.2 = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * (if i = j then z.2.2.2 else 0) := by
      rw [trSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (fun h ↦ absurd hi h)]
      simp
    have e2 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T j i * w (Sum.inr (i, j)) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * w (Sum.inr (j, i)) := Finset.sum_comm
    have e3 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, c i j * w (Sum.inr (i, j)) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (T i j * (noiseCoef z * w (Sum.inr (i, j))) + T i j * (noiseCoefTranspose z * w (Sum.inr (j, i)))) := by
      have e4 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, c i j * w (Sum.inr (i, j)) =
          noiseCoef z * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * w (Sum.inr (i, j)) +
            noiseCoefTranspose z * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T j i * w (Sum.inr (i, j)) := by
        simp only [c, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [e4, e2]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e1, e3, centeredForm_tensorMatrix]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [seriesSum, jointGaussianSum]
    ring
  have h2 : ∀ w : NoiseIndex → ℝ, Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * seriesSum M i j (z, w) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((trSum m T * z.2.2.2 : ℝ) : ℂ) * Complex.I) * (f (fun t ↦ w (Sum.inl t)) * g (fun t ↦ w (Sum.inr t))) := fun w ↦ by
    simp only [f, g]
    rw [h1, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    ring_nf
  have hl := measurePreserving_stdGaussianInfinitePi_comp (ι := NoiseIndex) (Sum.inl_injective (α := ℕ × ℕ) (β := ℕ × ℕ))
  have hr := measurePreserving_stdGaussianInfinitePi_comp (ι := NoiseIndex) (Sum.inr_injective (α := ℕ × ℕ) (β := ℕ × ℕ))
  have h3 : ∫ w, f (fun t ↦ w (Sum.inl t)) ∂stdGaussianInfinitePi NoiseIndex = formChar S (tensorMatrix T z.1) := by
    have h := integral_map (μ := stdGaussianInfinitePi NoiseIndex) hl.measurable.aemeasurable (f := f) hf.aestronglyMeasurable
    rw [hl.map_eq] at h
    exact h.symm
  have h4 : ∫ w, g (fun t ↦ w (Sum.inr t)) ∂stdGaussianInfinitePi NoiseIndex = ((Real.exp (-(noiseVar m T z / 2)) : ℝ) : ℂ) := by
    have h := integral_map (μ := stdGaussianInfinitePi NoiseIndex) hr.measurable.aemeasurable (f := g) hg.aestronglyMeasurable
    rw [hr.map_eq] at h
    refine h.symm.trans ?_
    have hinj : Function.Injective fun t : Fin m × Fin m ↦ ((t.1 : ℕ), (t.2 : ℕ)) := fun s t h ↦ by
      simpa [Prod.ext_iff, Fin.ext_iff] using h
    have h5 := integral_stdGaussianInfinitePi_comp hinj
      (G := fun v ↦ Complex.exp (((∑ t : Fin m × Fin m, c t.1 t.2 * v t : ℝ) : ℂ) * Complex.I)) (by fun_prop)
    rw [integral_cexp_stdGaussianPi (fun t : Fin m × Fin m ↦ c t.1 t.2)] at h5
    have h6 : ∑ t : Fin m × Fin m, c t.1 t.2 ^ 2 = noiseVar m T z := by
      rw [← sum_noise_sq m T hz, Fintype.sum_prod_type]
      simp only [Finset.sum_range, c]
    rw [h6, neg_div] at h5
    rw [← h5]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [g, Finset.sum_range, Fintype.sum_prod_type]
  simp_rw [h2]
  rw [integral_const_mul, indepFun_inl_inr.integral_fun_comp_mul_comp hl.measurable.aemeasurable hr.measurable.aemeasurable
    hf.aestronglyMeasurable hg.aestronglyMeasurable, h3, h4, mixChar]

/-- A random element whose law is the product of a law of coefficients and of the law of the noise
gives a Gaussian system. -/
private lemma isJointGaussianSystem_of_map_eq {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure Coef} [IsProbabilityMeasure μ] (hμ : ∀ᵐ z ∂μ, IsGood z)
    {θ : Ω' → Coef × (NoiseIndex → ℝ)} (hθ : Measurable θ) (hmap : P'.map θ = μ.prod (stdGaussianInfinitePi NoiseIndex)) :
    IsJointGaussianSystem (fun ω ↦ (θ ω).1.2.2.2) (fun ω ↦ noiseCoef (θ ω).1) (fun ω ↦ noiseCoefTranspose (θ ω).1) (fun h k ω ↦ (θ ω).1.1 h k)
      (fun h i ω ↦ (θ ω).2 (Sum.inl (h, i))) (fun i j ω ↦ (θ ω).2 (Sum.inr (i, j))) P' := by
  have hθ' : MeasurePreserving θ P' (μ.prod (stdGaussianInfinitePi NoiseIndex)) := ⟨hθ, hmap⟩
  have hfst : MeasurePreserving (fun ω ↦ (θ ω).1) P' μ := measurePreserving_fst.comp hθ'
  have hsnd : MeasurePreserving (fun ω ↦ (θ ω).2) P' (stdGaussianInfinitePi NoiseIndex) := measurePreserving_snd.comp hθ'
  have hind : IndepFun (fun ω ↦ (θ ω).1) (fun ω ↦ (θ ω).2) P' := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hfst.measurable.aemeasurable hsnd.measurable.aemeasurable, hfst.map_eq, hsnd.map_eq]
    exact hmap
  have hγm : ∀ t, Measurable fun ω ↦ (θ ω).2 t := fun t ↦ (measurable_pi_apply t).comp hsnd.measurable
  have hγl : ∀ t, P'.map (fun ω ↦ (θ ω).2 t) = gaussianReal 0 1 := fun t ↦
    ((measurePreserving_eval_infinitePi (fun _ : NoiseIndex ↦ gaussianReal 0 1) t).comp hsnd).map_eq
  have hγ : IsStandardGaussianFamily (fun (t : NoiseIndex) ω ↦ (θ ω).2 t) P' := by
    refine ⟨hγm, fun t ↦ ⟨(hγm t).aemeasurable, hγl t⟩, ?_⟩
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hγm]
    simp only [hγl]
    exact hsnd.map_eq
  refine ⟨?_, measurable_noiseCoef.comp hfst.measurable, measurable_noiseCoefTranspose.comp hfst.measurable, fun h k ↦ ?_, ?_, ?_, ?_⟩
  · exact (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp hfst.measurable
  · exact ((measurable_pi_apply k).comp ((measurable_pi_apply h).comp measurable_fst)).comp hfst.measurable
  · convert hγ using 1
    funext t
    rcases t with t | t <;> rfl
  · have h1 : Measurable fun z : Coef ↦ (z.2.2.2, noiseCoef z, noiseCoefTranspose z, fun t : ℕ × ℕ ↦ z.1 t.1 t.2) := by fun_prop
    have h2 : Measurable fun w : NoiseIndex → ℝ ↦ (fun t : ℕ × ℕ ↦ w (Sum.inl t), fun t : ℕ × ℕ ↦ w (Sum.inr t)) := by fun_prop
    exact hind.comp h1 h2
  · filter_upwards [hfst.quasiMeasurePreserving.ae hμ] with ω h
    refine summable_of_sum_le (c := limFrob (θ ω).1.1) (fun t ↦ sq_nonneg _) fun u ↦ ?_
    let M := u.sup (fun t ↦ max t.1 t.2) + 1
    have hu : u ⊆ Finset.range M ×ˢ Finset.range M := fun t ht ↦ by
      have := Finset.le_sup (f := fun t : ℕ × ℕ ↦ max t.1 t.2) ht
      simp only [M, Finset.mem_product, Finset.mem_range]
      omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hu fun _ _ _ ↦ sq_nonneg _).trans ?_
    rw [Finset.sum_product]
    exact (monotone_sum_range_square (G := fun a b ↦ (θ ω).1.1 a b ^ 2) fun _ _ ↦ sq_nonneg _).ge_of_tendsto h.1 M

end Series

/-! ### The representation -/

section Representation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

/-- A jointly rotatable array has the law of a Gaussian series on a product space. -/
private lemma exists_series_law [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsJointlyRotatable X P) :
    ∃ (μ : Measure Coef) (f : Coef × (NoiseIndex → ℝ) → ℕ × ℕ → ℝ), IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, IsGood z) ∧ Measurable f ∧
      P.map (fun ω t ↦ X t.1 t.2 ω) = (μ.prod (stdGaussianInfinitePi NoiseIndex)).map f ∧
        ∀ᵐ w ∂(μ.prod (stdGaussianInfinitePi NoiseIndex)), ∀ i j, Tendsto (fun n ↦ seriesSum n i j w) atTop (𝓝 (f w (i, j))) := by
  obtain ⟨μ, hμp, hμ, hlim⟩ := exists_mixing_measure hX hrot
  let γ := stdGaussianInfinitePi NoiseIndex
  let f : Coef × (NoiseIndex → ℝ) → ℕ × ℕ → ℝ := fun w t ↦ limUnder atTop fun n ↦ seriesSum n t.1 t.2 w
  have hf : Measurable f := measurable_pi_iff.2 fun t ↦
    (StronglyMeasurable.limUnder fun n ↦ (measurable_seriesSum n t.1 t.2).stronglyMeasurable).measurable
  have hsys := isJointGaussianSystem_of_map_eq hμ (P' := μ.prod γ) measurable_id Measure.map_id
  have hconv : ∀ᵐ w ∂(μ.prod γ), ∀ i j, Tendsto (fun n ↦ seriesSum n i j w) atTop (𝓝 (f w (i, j))) := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (exists_ae_tendsto_jointGaussianSum hsys i j).mono fun w hw ↦ ?_
    exact tendsto_nhds_limUnder hw
  refine ⟨μ, f, hμp, hμ, hf, ?_, hconv⟩
  have hXm : Measurable fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω := measurable_pi_iff.2 fun t ↦ hX _ _
  have : IsProbabilityMeasure (P.map fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((μ.prod γ).map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  refine measure_array_ext_of_integral_cexp fun m T ↦ ?_
  rw [integral_map hXm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_map hf.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have hem : ∀ M, Measurable fun w ↦ Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * seriesSum M i j w : ℝ) : ℂ) * Complex.I) :=
    fun M ↦ by
      have := fun i j ↦ measurable_seriesSum M i j
      fun_prop
  have h1 : Tendsto (fun M ↦ ∫ w, Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * seriesSum M i j w : ℝ) : ℂ) * Complex.I) ∂(μ.prod γ))
      atTop (𝓝 (∫ w, Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * f w (i, j) : ℝ) : ℂ) * Complex.I) ∂(μ.prod γ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun M ↦ (hem M).aestronglyMeasurable) (integrable_const _)
      (fun M ↦ .of_forall fun w ↦ (Complex.norm_exp_ofReal_mul_I _).le) (hconv.mono fun w hw ↦ ?_)
    have h2 : Tendsto (fun M ↦ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * seriesSum M i j w) atTop
        (𝓝 (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * f w (i, j))) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ (hw i j).const_mul _
    exact ((by fun_prop : Continuous fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)).tendsto _).comp h2
  refine tendsto_nhds_unique ((hlim m T).congr fun M ↦ ?_) h1
  rw [integral_prod _ ((integrable_const (1 : ℝ)).mono' (hem M).aestronglyMeasurable (.of_forall fun w ↦ (Complex.norm_exp_ofReal_mul_I _).le))]
  exact integral_congr_ae (hμ.mono fun z hz ↦ (integral_cexp_seriesSum m T M hz).symm)

/-- [kallenberg2021], Theorem 28.19 (ii), necessity (Aldous, Kallenberg). A jointly rotatable real
array on `ℕ²` has, on an extension of the probability space, the representation of
`isJointlyRotatable_of_isJointGaussianSystem`. -/
theorem exists_isJointGaussianSystem_of_isJointlyRotatable [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsJointlyRotatable X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ρ σ σ' : Ω' → ℝ) (α : ℕ → ℕ → Ω' → ℝ) (ξ ζ : ℕ → ℕ → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsJointGaussianSystem ρ σ σ' α ξ ζ P' ∧
        ∀ i j, ∀ᵐ ω ∂P', Tendsto (fun n ↦ jointGaussianSum ρ σ σ' α ξ ζ n i j ω) atTop (𝓝 (X i j (π ω))) := by
  obtain ⟨μ, f, hμp, hμ, hf, hlaw, hconv⟩ := exists_series_law hX hrot
  have hXm : Measurable fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω := measurable_pi_iff.2 fun t ↦ hX _ _
  have hS₁ : StandardBorelSpace (ℕ → ℝ) := inferInstance
  have hS₂ : StandardBorelSpace (ℕ → ℕ → ℝ) := StandardBorelSpace.pi_countable
  have hS₃ : StandardBorelSpace (ℝ × ℝ × ℝ) := inferInstance
  have hS₄ : StandardBorelSpace Coef := StandardBorelSpace.prod
  have hS₅ : StandardBorelSpace (NoiseIndex → ℝ) := StandardBorelSpace.pi_countable
  have hS₆ : StandardBorelSpace (Coef × (NoiseIndex → ℝ)) := StandardBorelSpace.prod
  obtain ⟨Ω', mΩ', P', π, θ, hP', hπ, hπs, hθ, hθid, hθX⟩ := exists_extension_eq_comp (P₀ := μ.prod (stdGaussianInfinitePi NoiseIndex)) (η := id) hXm measurable_id hf
    ⟨hXm.aemeasurable, hf.aemeasurable, hlaw⟩
  have hmap : P'.map θ = μ.prod (stdGaussianInfinitePi NoiseIndex) := by rw [hθid.map_eq, Measure.map_id]
  refine ⟨Ω', mΩ', P', π, _, _, _, _, _, _, hP', hπ, hπs, isJointGaussianSystem_of_map_eq hμ hθ hmap, fun i j ↦ ?_⟩
  have hmp : MeasurePreserving θ P' (μ.prod (stdGaussianInfinitePi NoiseIndex)) := ⟨hθ, hmap⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hconv, hθX] with ω h1 h2
  have h3 : X i j (π ω) = f (θ ω) (i, j) := congrFun h2 (i, j)
  rw [h3]
  exact h1 i j

end Representation

end Kallenberg.Internal.Exchangeability
