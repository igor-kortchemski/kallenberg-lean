/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.GaussianRotatableSufficiency
public import Kallenberg.Internal.Exchangeability.GaussianSeriesConvergence
public import Kallenberg.Internal.Exchangeability.RotatableFamilyChecks
public import Kallenberg.Internal.Exchangeability.RotatableGaussianVectors
public import Kallenberg.Conditioning.Disintegration
public import Kallenberg.Internal.Measure.Topology
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Auxiliary results: Representation of separately rotatable arrays

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RotatableArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Exchangeability

/-! ### Gaussian integrals -/

section GaussianIntegrals

private lemma integral_prod_stdGaussianPi {κ τ : Type*} [Fintype κ] [Fintype τ] (f : κ → (τ → ℝ) → ℝ) :
    ∫ x, ∏ k, f k (fun i ↦ x (k, i)) ∂stdGaussianPi (κ × τ) = ∏ k, ∫ y, f k y ∂stdGaussianPi τ := by
  have h := Measure.infinitePi_map_curry_symm (fun (_ : κ) (_ : τ) ↦ gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h
  rw [stdGaussianPi, ← h, integral_map_equiv]
  exact integral_fintype_prod_eq_prod (μ := fun _ : κ ↦ stdGaussianPi τ) f

/-- The quadratic form `|Tᵗ g|²`. -/
private def quadForm {m : ℕ} (T : Fin m → Fin m → ℝ) (g : Fin m → ℝ) : ℝ := ∑ j, (∑ i, T i j * g i) ^ 2

/-- The function `E exp (-x |Tᵗ g|² / 2)`, for a standard Gaussian vector `g`. -/
private noncomputable def gaussFactor {m : ℕ} (T : Fin m → Fin m → ℝ) (x : ℝ) : ℝ :=
  ∫ g, Real.exp (-(x * quadForm T g) / 2) ∂stdGaussianPi (Fin m)

/-- The bilinear form `∑ T_ij x_ai A_ab y_bj`. -/
private def bilin {m n : ℕ} (T : Fin m → Fin m → ℝ) (A : Fin n → Fin n → ℝ) (x y : Fin n × Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, T i j * ∑ a, ∑ b, x (a, i) * A a b * y (b, j)

private lemma integral_cexp_bilin {m n : ℕ} (T : Fin m → Fin m → ℝ) (A V : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ)
    (hV : V * V.transpose = 1) (hA : A * A.transpose = V.transpose * Matrix.diagonal l * V) :
    ∫ x, ∫ y, Complex.exp ((bilin T A x y : ℂ) * Complex.I) ∂stdGaussianPi (Fin n × Fin m) ∂stdGaussianPi (Fin n × Fin m) =
      ((∏ k, gaussFactor T (l k) : ℝ) : ℂ) := by
  have h1 : ∀ x y : Fin n × Fin m → ℝ, bilin T A x y = ∑ t : Fin n × Fin m, (∑ a, (∑ i, T i t.2 * x (a, i)) * A a t.1) * y t := by
    intro x y
    simp only [bilin, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m))), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm' (t' := (Finset.univ : Finset (Fin n))) (s' := fun _ ↦ (Finset.univ : Finset (Fin m))) (by simp)]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin n)))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∀ u : Fin n → ℝ, ∑ b, (∑ a, u a * A a b) ^ 2 = ∑ k, l k * (∑ a, V k a * u a) ^ 2 := by
    intro u
    have e1 : ∑ b, (∑ a, u a * A a b) ^ 2 = Matrix.vecMul u (A * A.transpose) ⬝ᵥ u := by
      rw [← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      simp [dotProduct, Matrix.vecMul, sq]
    have e2 : ∑ k, l k * (∑ a, V k a * u a) ^ 2 = Matrix.vecMul u (V.transpose * Matrix.diagonal l * V) ⬝ᵥ u := by
      rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, Matrix.vecMul_diagonal]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.mulVec, dotProduct]; ring
    rw [e1, e2, hA]
  have h3 : ∀ x : Fin n × Fin m → ℝ, ∫ y, Complex.exp ((bilin T A x y : ℂ) * Complex.I) ∂stdGaussianPi (Fin n × Fin m) =
      ((∏ k, Real.exp (-(l k * quadForm T fun i ↦ ∑ a, V k a * x (a, i)) / 2) : ℝ) : ℂ) := by
    intro x
    simp_rw [h1, integral_cexp_stdGaussianPi]
    rw [← Real.exp_sum]
    congr 2
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    congr 2
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [h2, quadForm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h3]
  rw [integral_complex_ofReal]
  congr 1
  have hm : Measurable fun (x : Fin n × Fin m → ℝ) (t : Fin n × Fin m) ↦ ∑ l, V t.1 l * x (l, t.2) := by fun_prop
  have h4 := integral_map (μ := stdGaussianPi (Fin n × Fin m)) hm.aemeasurable
    (f := fun x ↦ ∏ k, Real.exp (-(l k * quadForm T fun i ↦ x (k, i)) / 2))
    (Measurable.aestronglyMeasurable (by unfold quadForm; fun_prop))
  rw [stdGaussianPi_map_rotate V hV] at h4
  rw [← h4]
  exact integral_prod_stdGaussianPi fun k y ↦ Real.exp (-(l k * quadForm T y) / 2)

end GaussianIntegrals

/-! ### Compression of a rotatable array -/

section Compression

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

private lemma identDistrib_compress (hrot : IsSeparatelyRotatable X P) {m n : ℕ} (hmn : m ≤ n) {O O' : Matrix (Fin m) (Fin n) ℝ}
    (hO : O * O.transpose = 1) (hO' : O' * O'.transpose = 1) :
    IdentDistrib (fun ω (t : Fin m × Fin m) ↦ ∑ a, ∑ b, O t.1 a * O' t.2 b * X a b ω) (fun ω (t : Fin m × Fin m) ↦ X t.1 t.2 ω) P P := by
  obtain ⟨U, hU⟩ := exists_orthogonalGroup_extension hmn O hO
  obtain ⟨U', hU'⟩ := exists_orthogonalGroup_extension hmn O' hO'
  have h := (hrot n n Fin.valEmbedding Fin.valEmbedding U U').comp
    (u := fun (y : Fin n × Fin n → ℝ) (t : Fin m × Fin m) ↦ y (Fin.castLE hmn t.1, Fin.castLE hmn t.2)) (by fun_prop)
  simpa only [Function.comp_def, hU, hU', Fin.valEmbedding_apply, Fin.val_castLE] using h

/-- The characteristic function of the compressions `g (X / n) hᵗ` tends to the one of `X`, for all
the sequences `g`, `h` of vectors with Gram matrices equivalent to `n`. -/
private lemma tendsto_integral_cexp_bilin_of_gram [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsSeparatelyRotatable X P)
    {m : ℕ} (T : Fin m → Fin m → ℝ) {x y : ℕ × Fin m → ℝ}
    (hx : ∀ i i' : Fin m, Tendsto (fun n : ℕ ↦ (∑ a ∈ Finset.range n, x (a, i) * x (a, i')) / n) atTop (𝓝 (if i = i' then 1 else 0)))
    (hy : ∀ i i' : Fin m, Tendsto (fun n : ℕ ↦ (∑ a ∈ Finset.range n, y (a, i) * y (a, i')) / n) atTop (𝓝 (if i = i' then 1 else 0))) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Complex.exp ((bilin T (fun a b : Fin n ↦ X a b ω / n) (fun t ↦ x (t.1, t.2)) (fun t ↦ y (t.1, t.2)) : ℂ) * Complex.I) ∂P)
      atTop (𝓝 (∫ ω, Complex.exp (((∑ i, ∑ j, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
  let Φ : (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ) → ℂ := fun S ↦
    ∫ ω, Complex.exp (((∑ i, ∑ j, T i j * ∑ p, ∑ q, S.1 i p * S.2 j q * X p q ω : ℝ) : ℂ) * Complex.I) ∂P
  have hΦ : Continuous Φ := by
    refine continuous_of_dominated (bound := fun _ ↦ 1) (fun S ↦ Measurable.aestronglyMeasurable (by fun_prop))
      (fun S ↦ .of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le) (integrable_const _) (.of_forall fun ω ↦ by fun_prop)
  have hfac : ∀ {n : ℕ} (hmn : m ≤ n) (S S' : Fin m → Fin m → ℝ) (O O' : Matrix (Fin m) (Fin n) ℝ), O * O.transpose = 1 → O' * O'.transpose = 1 →
      Φ (S, S') = ∫ ω, Complex.exp (((∑ i, ∑ j, T i j * ∑ p, ∑ q, S i p * S' j q * ∑ a, ∑ b, O p a * O' q b * X a b ω : ℝ) : ℂ) * Complex.I) ∂P := by
    intro n hmn S S' O O' hO hO'
    have h := (identDistrib_compress hrot hmn hO hO').comp
      (u := fun z ↦ Complex.exp (((∑ i, ∑ j, T i j * ∑ p, ∑ q, S i p * S' j q * z (p, q) : ℝ) : ℂ) * Complex.I)) (by fun_prop)
    exact h.integral_eq.symm
  have hone : ∀ ω, ∑ i, ∑ j, T i j * ∑ p, ∑ q, (if i = p then (1 : ℝ) else 0) * (if j = q then 1 else 0) * X p q ω =
      ∑ i, ∑ j, T i j * X i j ω := fun ω ↦ by simp
  have hΦc : ∀ S S' : Fin m → Fin m → ℝ, (∀ i i', ∑ p, S i p * S i' p = if i = i' then 1 else 0) →
      (∀ i i', ∑ p, S' i p * S' i' p = if i = i' then 1 else 0) →
        Φ (S, S') = ∫ ω, Complex.exp (((∑ i, ∑ j, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P := by
    intro S S' hS hS'
    have h1 := hfac le_rfl (fun i p ↦ if i = p then 1 else 0) (fun i p ↦ if i = p then 1 else 0) (Matrix.of S) (Matrix.of S')
      (by ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using hS i j) (by ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using hS' i j)
    simp only [Φ, hone] at h1
    rw [h1]
    simp [Φ]
  have hdec : ∀ (x : ℕ × Fin m → ℝ), (∀ i i' : Fin m, Tendsto (fun n : ℕ ↦ (∑ a ∈ Finset.range n, x (a, i) * x (a, i')) / n) atTop
      (𝓝 (if i = i' then 1 else 0))) → ∃ S : ℕ → Fin m → Fin m → ℝ, (∀ i i', Tendsto (fun n ↦ ∑ p, S n i p * S n i' p) atTop
        (𝓝 (if i = i' then 1 else 0))) ∧ ∀ n, m ≤ n → ∃ O : Matrix (Fin m) (Fin n) ℝ, O * O.transpose = 1 ∧
          ∀ (i : Fin m) (a : Fin n), x (a, i) = √n * ∑ p, S n i p * O p a := by
    intro x hx
    choose S O hO hS using fun n : {n // m ≤ n} ↦ exists_mul_orthonormal n.2 (fun (i : Fin m) (a : Fin n) ↦ x (a, i) / √(n : ℕ))
    refine ⟨fun n ↦ if h : m ≤ n then S ⟨n, h⟩ else 0, fun i i' ↦ ?_, fun n hn ↦ ⟨O ⟨n, hn⟩, hO ⟨n, hn⟩, fun i a ↦ ?_⟩⟩
    · refine (hx i i').congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      simp only [hn, dite_true]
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
    · simp only [hn, dite_true]
      rw [← hS ⟨n, hn⟩ i a]
      have : (0 : ℝ) < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 (Fin.pos a))
      field_simp
  obtain ⟨S, hS, hSO⟩ := hdec x hx
  obtain ⟨S', hS', hSO'⟩ := hdec y hy
  refine (tendsto_of_tendsto_gram hΦ hΦc hS hS').congr' ?_
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with n hn hn0
  obtain ⟨O, hO, hxO⟩ := hSO n hn
  obtain ⟨O', hO', hyO⟩ := hSO' n hn
  rw [hfac hn (S n) (S' n) O O' hO hO']
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [bilin]
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hn' : (√n : ℝ) * √n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hn1 : (n : ℝ) ≠ 0 := by positivity
  have hterm : ∀ a b : Fin n, x (a, i) * (X a b ω / n) * y (b, j) = ∑ p, ∑ q, S n i p * S' n j q * (O p a * O' q b * X a b ω) := by
    intro a b
    rw [hxO i a, hyO j b]
    calc √n * (∑ p, S n i p * O p a) * (X a b ω / n) * (√n * ∑ p, S' n j p * O' p b)
        = (√n * √n) / n * ((∑ p, S n i p * O p a) * (∑ p, S' n j p * O' p b)) * X a b ω := by ring
      _ = _ := by
        rw [hn', div_self hn1, one_mul, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp only [hterm, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun t ↦ (t.2.2.1, t.2.2.2, t.1, t.2.1), fun t ↦ (t.2.2.1, t.2.2.2, t.1, t.2.1), fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun t ↦ rfl

/-- The characteristic function of the Gaussian compressions of a rotatable array tends to the one
of the array. -/
private lemma tendsto_integral_cexp_bilin [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsSeparatelyRotatable X P)
    {m : ℕ} (T : Fin m → Fin m → ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ∫ x, ∫ y, Complex.exp ((bilin T (fun a b : Fin n ↦ X a b ω / n) x y : ℂ) * Complex.I)
      ∂stdGaussianPi (Fin n × Fin m) ∂stdGaussianPi (Fin n × Fin m) ∂P) atTop
        (𝓝 (∫ ω, Complex.exp (((∑ i, ∑ j, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
  set Γ : Measure (ℕ × Fin m → ℝ) := stdGaussianInfinitePi (ℕ × Fin m) with hΓ
  have hmeas : ∀ n : ℕ, Measurable fun z : ((ℕ × Fin m → ℝ) × (ℕ × Fin m → ℝ)) × Ω ↦
      Complex.exp ((bilin T (fun a b : Fin n ↦ X a b z.2 / n) (fun t ↦ z.1.1 (t.1, t.2)) (fun t ↦ z.1.2 (t.1, t.2)) : ℂ) * Complex.I) := by
    intro n
    unfold bilin
    fun_prop
  have hnorm : ∀ r : ℝ, ‖Complex.exp ((r : ℂ) * Complex.I)‖ ≤ 1 := fun r ↦ (Complex.norm_exp_ofReal_mul_I r).le
  have hswap : ∀ n : ℕ, ∫ ω, ∫ x, ∫ y, Complex.exp ((bilin T (fun a b : Fin n ↦ X a b ω / n) x y : ℂ) * Complex.I)
      ∂stdGaussianPi (Fin n × Fin m) ∂stdGaussianPi (Fin n × Fin m) ∂P =
        ∫ z, ∫ ω, Complex.exp ((bilin T (fun a b : Fin n ↦ X a b ω / n) (fun t ↦ z.1 (t.1, t.2)) (fun t ↦ z.2 (t.1, t.2)) : ℂ) * Complex.I) ∂P
          ∂(Γ.prod Γ) := by
    intro n
    have hinj : Function.Injective fun t : Fin n × Fin m ↦ ((t.1 : ℕ), t.2) := fun s t h ↦ by
      simpa [Prod.ext_iff, Fin.ext_iff] using h
    have hres : Measurable fun (x : ℕ × Fin m → ℝ) (t : Fin n × Fin m) ↦ x (t.1, t.2) := by fun_prop
    conv_rhs => rw [integral_integral_swap ((integrable_const (1 : ℝ)).mono' (hmeas n).aestronglyMeasurable (.of_forall fun _ ↦ hnorm _))]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    have hint : Integrable (fun z : (ℕ × Fin m → ℝ) × (ℕ × Fin m → ℝ) ↦ Complex.exp ((bilin T (fun a b : Fin n ↦ X a b ω / n)
        (fun t ↦ z.1 (t.1, t.2)) (fun t ↦ z.2 (t.1, t.2)) : ℂ) * Complex.I)) (Γ.prod Γ) :=
      (integrable_const (1 : ℝ)).mono' ((hmeas n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (.of_forall fun _ ↦ hnorm _)
    rw [integral_prod _ hint]
    have hb : Measurable fun z : (Fin n × Fin m → ℝ) × (Fin n × Fin m → ℝ) ↦
        Complex.exp ((bilin T (fun a b : Fin n ↦ X a b ω / n) z.1 z.2 : ℂ) * Complex.I) := by
      unfold bilin
      fun_prop
    rw [← stdGaussianInfinitePi_map_comp hinj, ← hΓ, integral_map hres.aemeasurable
      (hb.stronglyMeasurable.integral_prod_right' (ν := Γ.map _)).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact integral_map hres.aemeasurable (hb.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  simp_rw [hswap]
  have hae : ∀ᵐ z ∂(Γ.prod Γ), Tendsto (fun n : ℕ ↦ ∫ ω, Complex.exp ((bilin T (fun a b : Fin n ↦ X a b ω / n) (fun t ↦ z.1 (t.1, t.2))
      (fun t ↦ z.2 (t.1, t.2)) : ℂ) * Complex.I) ∂P) atTop (𝓝 (∫ ω, Complex.exp (((∑ i, ∑ j, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_tendsto_gram (Fin m)), Measure.quasiMeasurePreserving_snd.ae (ae_tendsto_gram (Fin m))]
      with z h1 h2
    exact tendsto_integral_cexp_bilin_of_gram hX hrot T h1 h2
  have h := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ ((hmeas n).stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ .of_forall fun z ↦ (norm_integral_le_of_norm_le_const (.of_forall fun ω ↦ hnorm _)).trans (by simp)) hae
  simpa using h

/-- The spectral theorem for `A Aᵗ`, with the eigenvalues in decreasing order. -/
private lemma exists_spectral {n : ℕ} (A : Fin n → Fin n → ℝ) :
    ∃ v : (Fin n → Fin n → ℝ) × (Fin n → ℝ), (∀ i j, ∑ p, v.1 i p * v.1 j p = if i = j then 1 else 0) ∧
      (∀ a b, ∑ c, A a c * A b c = ∑ k, v.1 k a * v.2 k * v.1 k b) ∧ (∀ i j, i ≤ j → v.2 j ≤ v.2 i) ∧ ∀ i, 0 ≤ v.2 i := by
  have hpos : (Matrix.of A * (Matrix.of A).conjTranspose).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  let W : Matrix (Fin n) (Fin n) ℝ := hpos.1.eigenvectorUnitary
  let l := hpos.1.eigenvalues
  let σ : Equiv.Perm (Fin n) := Tuple.sort fun i ↦ -l i
  have hW : W.transpose * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hpos.1.eigenvectorUnitary.2
  have hs := hpos.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hs' : Matrix.of A * (Matrix.of A).conjTranspose = W * Matrix.diagonal l * star W := hs
  refine ⟨(fun i p ↦ W p (σ i), fun i ↦ l (σ i)), fun i j ↦ ?_, fun a b ↦ ?_, fun i j hij ↦ ?_, fun i ↦ hpos.eigenvalues_nonneg _⟩
  · have := congrFun (congrFun hW (σ i)) (σ j)
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply, σ.injective.eq_iff] using this
  · have h1 := congrFun (congrFun hs' a) b
    rw [Matrix.mul_apply, Matrix.mul_apply] at h1
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, Matrix.mul_diagonal, Matrix.star_apply] at h1
    rw [h1]
    exact (Equiv.sum_comp σ fun k ↦ W a k * l k * W b k).symm
  · have := Tuple.monotone_sort (fun i ↦ -l i) hij
    simpa using this

/-- For a rotatable array there are random eigenvalues, decreasing and in finite number, that give
in the limit the characteristic function of the array. -/
private lemma exists_eigenvalues [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsSeparatelyRotatable X P) :
    ∃ L : ℕ → Ω → ℕ → ℝ, (∀ n, Measurable (L n)) ∧
      (∀ n, ∀ᵐ ω ∂P, (∀ i j, i ≤ j → L n ω j ≤ L n ω i) ∧ (∀ k, 0 ≤ L n ω k) ∧ ∀ k, n ≤ k → L n ω k = 0) ∧
        ∀ (m : ℕ) (T : Fin m → Fin m → ℝ), Tendsto (fun n ↦ ∫ ω, ((∏ k ∈ Finset.range n, gaussFactor T (L n ω k) : ℝ) : ℂ) ∂P) atTop
          (𝓝 (∫ ω, Complex.exp (((∑ i, ∑ j, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
  have hsel : ∀ n : ℕ, ∃ v : Ω → (Fin n → Fin n → ℝ) × (Fin n → ℝ), Measurable v ∧ ∀ᵐ ω ∂P,
      (∀ i j, ∑ p, (v ω).1 i p * (v ω).1 j p = if i = j then 1 else 0) ∧
        (∀ a b : Fin n, ∑ c : Fin n, X a c ω / n * (X b c ω / n) = ∑ k, (v ω).1 k a * (v ω).2 k * (v ω).1 k b) ∧
          (∀ i j, i ≤ j → (v ω).2 j ≤ (v ω).2 i) ∧ ∀ i, 0 ≤ (v ω).2 i := by
    intro n
    let B : Set (Ω × ((Fin n → Fin n → ℝ) × (Fin n → ℝ))) := {z | (∀ i j, ∑ p, z.2.1 i p * z.2.1 j p = if i = j then 1 else 0) ∧
        (∀ a b : Fin n, ∑ c : Fin n, X a c z.1 / n * (X b c z.1 / n) = ∑ k, z.2.1 k a * z.2.2 k * z.2.1 k b) ∧
          (∀ i j, i ≤ j → z.2.2 j ≤ z.2.2 i) ∧ ∀ i, 0 ≤ z.2.2 i}
    have hB : MeasurableSet B := by
      refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_)))
      · exact Measurable.forall fun i ↦ Measurable.forall fun j ↦ measurableSet_setOfPred.1 (measurableSet_eq_fun (by fun_prop) (by fun_prop))
      · exact Measurable.forall fun i ↦ Measurable.forall fun j ↦ measurableSet_setOfPred.1 (measurableSet_eq_fun (by fun_prop) (by fun_prop))
      · exact Measurable.forall fun i ↦ Measurable.forall fun j ↦ Measurable.imp measurable_const
          (measurableSet_setOfPred.1 (measurableSet_le (by fun_prop) (by fun_prop)))
      · exact Measurable.forall fun i ↦ measurableSet_setOfPred.1 (measurableSet_le (by fun_prop) (by fun_prop))
    obtain ⟨v, hv, hvB⟩ := MeasureTheory.exists_measurable_selection_ae_of_standardBorelSpace hB P
    refine ⟨v, hv, hvB.mono fun ω h ↦ ?_⟩
    obtain ⟨w, hw⟩ := exists_spectral fun a b : Fin n ↦ X a b ω / n
    exact h ⟨(ω, w), hw, rfl⟩
  choose v hv hvB using hsel
  refine ⟨fun n ω k ↦ if h : k < n then (v n ω).2 ⟨k, h⟩ else 0, fun n ↦ ?_, fun n ↦ (hvB n).mono fun ω h ↦ ⟨fun i j hij ↦ ?_, fun k ↦ ?_, fun k hk ↦ ?_⟩,
    fun m T ↦ (tendsto_integral_cexp_bilin hX hrot T).congr fun n ↦ integral_congr_ae ((hvB n).mono fun ω h ↦ ?_)⟩
  · refine measurable_pi_iff.2 fun k ↦ ?_
    by_cases h : k < n
    · simp only [h, dite_true]
      exact (measurable_pi_apply _).comp (measurable_snd.comp (hv n))
    · simp only [h, dite_false]
      exact measurable_const
  · by_cases hj : j < n
    · simp only [hj, hij.trans_lt hj, dite_true]
      exact h.2.2.1 _ _ hij
    · simp only [hj, dite_false]
      split_ifs
      · exact h.2.2.2 _
      · exact le_rfl
  · dsimp only
    split_ifs
    · exact h.2.2.2 _
    · exact le_rfl
  · simp [not_lt.2 hk]
  · dsimp only
    rw [integral_cexp_bilin T (fun a b : Fin n ↦ X a b ω / n) (Matrix.of (v n ω).1) (v n ω).2 ?_ ?_, ← Fin.prod_univ_eq_prod_range
      (fun k ↦ gaussFactor T (if h : k < n then (v n ω).2 ⟨k, h⟩ else 0)) n]
    · simp
    · ext i j
      simpa [Matrix.mul_apply, Matrix.one_apply] using h.1 i j
    · ext a b
      refine Matrix.mul_apply.trans ((h.2.1 a b).trans ?_)
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply]

end Compression

/-! ### The factors of the characteristic function -/

section Factors

variable {m : ℕ} (T : Fin m → Fin m → ℝ)

private lemma quadForm_nonneg (g : Fin m → ℝ) : 0 ≤ quadForm T g := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma measurable_quadForm : Measurable (quadForm T) := by unfold quadForm; fun_prop

private lemma exp_quadForm_le_one {x : ℝ} (hx : 0 ≤ x) (g : Fin m → ℝ) : Real.exp (-(x * quadForm T g) / 2) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hx (quadForm_nonneg T g)])

private lemma measurable_gaussFactor : Measurable (gaussFactor T) := by
  have h : Measurable fun z : ℝ × (Fin m → ℝ) ↦ Real.exp (-(z.1 * quadForm T z.2) / 2) := by
    have : Measurable fun z : ℝ × (Fin m → ℝ) ↦ quadForm T z.2 := (measurable_quadForm T).comp measurable_snd
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := stdGaussianPi (Fin m))).measurable

private lemma gaussFactor_nonneg (x : ℝ) : 0 ≤ gaussFactor T x := integral_nonneg fun _ ↦ (Real.exp_pos _).le

private lemma integrable_exp_quadForm {x : ℝ} (hx : 0 ≤ x) : Integrable (fun g ↦ Real.exp (-(x * quadForm T g) / 2)) (stdGaussianPi (Fin m)) := by
  have := measurable_quadForm T
  refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_quadForm_le_one T hx g

private lemma gaussFactor_le_one {x : ℝ} (hx : 0 ≤ x) : gaussFactor T x ≤ 1 :=
  (integral_mono (integrable_exp_quadForm T hx) (integrable_const _) fun g ↦ exp_quadForm_le_one T hx g).trans (by simp)

private lemma tendsto_gaussFactor {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) {a : ℝ} (h : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n ↦ gaussFactor T (x n)) atTop (𝓝 (gaussFactor T a)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ (integrable_exp_quadForm T (hx n)).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ .of_forall fun g ↦ ?_) (.of_forall fun g ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_quadForm_le_one T (hx n) g
  · exact (Real.continuous_exp.tendsto _).comp (((h.mul_const _).neg).div_const _)

private lemma memLp_eval_stdGaussianPi {κ : Type*} [Fintype κ] (i : κ) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (fun g : κ → ℝ ↦ g i) p (stdGaussianPi κ) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) p hp).comp_measurePreserving (measurePreserving_eval (fun _ : κ ↦ gaussianReal 0 1) i)

private lemma integral_mul_stdGaussianPi {κ : Type*} [Fintype κ] [DecidableEq κ] (i j : κ) :
    ∫ g, g i * g j ∂stdGaussianPi κ = if i = j then 1 else 0 := by
  have hmp : ∀ i, MeasurePreserving (fun g : κ → ℝ ↦ g i) (stdGaussianPi κ) (gaussianReal 0 1) := measurePreserving_eval _
  have h0 : ∀ i, ∫ g, g i ∂stdGaussianPi κ = 0 := fun i ↦ by rw [(hmp i).hasLaw.integral_eq, integral_id_gaussianReal]
  split_ifs with h
  · subst h
    have h1 := (hmp i).hasLaw.variance_eq
    rw [variance_id_gaussianReal, variance_of_integral_eq_zero (measurable_pi_apply _).aemeasurable (h0 i)] at h1
    simpa [sq] using h1
  · have hind : iIndepFun (fun (t : κ) (x : κ → ℝ) ↦ x t) (stdGaussianPi κ) :=
      iIndepFun_pi (μ := fun _ : κ ↦ gaussianReal 0 1) (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
    have h2 := (hind.indepFun h).integral_mul_eq_mul_integral (measurable_pi_apply _).aestronglyMeasurable
      (measurable_pi_apply _).aestronglyMeasurable
    rw [h0 i, zero_mul] at h2
    exact h2

private lemma integral_quadForm : ∫ g, quadForm T g ∂stdGaussianPi (Fin m) = ∑ j, ∑ i, T i j ^ 2 := by
  have hint : ∀ i i' j, Integrable (fun g : Fin m → ℝ ↦ T i j * T i' j * (g i * g i')) (stdGaussianPi (Fin m)) := fun i i' j ↦
    ((memLp_eval_stdGaussianPi i (p := 2) (by norm_num)).integrable_mul (memLp_eval_stdGaussianPi i' (p := 2) (by norm_num))).const_mul _
  have h : ∀ g, quadForm T g = ∑ j, ∑ i, ∑ i', T i j * T i' j * (g i * g i') := fun g ↦ by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring
  simp_rw [h]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun i' _ ↦ hint i i' j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun i' _ ↦ hint i i' j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun i' _ ↦ hint i i' j]
  simp_rw [integral_const_mul, integral_mul_stdGaussianPi]
  simp [sq]

private lemma integrable_quadForm_sq : Integrable (fun g ↦ quadForm T g ^ 2) (stdGaussianPi (Fin m)) := by
  have h1 : ∀ j, MemLp (fun g : Fin m → ℝ ↦ ∑ i, T i j * g i) (4 : ℕ) (stdGaussianPi (Fin m)) := fun j ↦
    memLp_finsetSum _ fun i _ ↦ (memLp_eval_stdGaussianPi i (by norm_num)).const_mul _
  have h2 : Integrable (fun g : Fin m → ℝ ↦ (m : ℝ) * ∑ j, ‖∑ i, T i j * g i‖ ^ 4) (stdGaussianPi (Fin m)) :=
    (integrable_finsetSum _ fun j _ ↦ (h1 j).integrable_norm_pow (by norm_num)).const_mul _
  refine h2.mono' ((measurable_quadForm T).pow_const 2).aestronglyMeasurable (.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  simp only [Finset.card_univ, Fintype.card_fin]
  gcongr with j
  rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

private lemma integrable_quadForm : Integrable (quadForm T) (stdGaussianPi (Fin m)) := by
  refine ((integrable_const (1 : ℝ)).add (integrable_quadForm_sq T)).mono' (measurable_quadForm T).aestronglyMeasurable (.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (quadForm_nonneg T g)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (quadForm T g - 1), quadForm_nonneg T g]

private lemma abs_exp_neg_sub_le {u : ℝ} (hu : 0 ≤ u) : |Real.exp (-u) - (1 - u)| ≤ u ^ 2 / 2 := by
  have h1 := Real.add_one_le_exp (-u)
  have h2 := Real.quadratic_le_exp_of_nonneg hu
  have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-u)
  have h5 : Real.exp (-u) * (1 + u + u ^ 2 / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 h4.le).trans h3.le
  rw [abs_of_nonneg (by linarith)]
  by_contra h
  push Not at h
  have h6 : (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2) < Real.exp (-u) * (1 + u + u ^ 2 / 2) :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  nlinarith [sq_nonneg (u ^ 2)]

/-- The factor is an exponential up to a quadratic error. -/
private lemma exists_abs_gaussFactor_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 ≤ x → |gaussFactor T x - Real.exp (-(x * ∑ j, ∑ i, T i j ^ 2) / 2)| ≤ C * x ^ 2 := by
  set N := ∑ j, ∑ i, T i j ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  set M := ∫ g, quadForm T g ^ 2 ∂stdGaussianPi (Fin m)
  have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨M / 8 + N ^ 2 / 8, by positivity, fun x hx ↦ ?_⟩
  have h1 : |gaussFactor T x - (1 - x * N / 2)| ≤ M / 8 * x ^ 2 := by
    have hint : Integrable (fun g ↦ 1 - x * quadForm T g / 2) (stdGaussianPi (Fin m)) :=
      (integrable_const _).sub (((integrable_quadForm T).const_mul x).div_const 2)
    have e1 : 1 - x * N / 2 = ∫ g, (1 - x * quadForm T g / 2) ∂stdGaussianPi (Fin m) := by
      rw [integral_sub (integrable_const _) (((integrable_quadForm T).const_mul x).div_const 2), integral_div, integral_const_mul,
        integral_quadForm]
      simp [hN]
    rw [e1, gaussFactor, ← integral_sub (integrable_exp_quadForm T hx) hint]
    refine (abs_integral_le_integral_abs).trans ?_
    have e2 : M / 8 * x ^ 2 = ∫ g, x ^ 2 / 8 * quadForm T g ^ 2 ∂stdGaussianPi (Fin m) := by rw [integral_const_mul]; ring
    rw [e2]
    refine integral_mono ((integrable_exp_quadForm T hx).sub hint).abs ((integrable_quadForm_sq T).const_mul _) fun g ↦ ?_
    have := abs_exp_neg_sub_le (u := x * quadForm T g / 2) (by have := mul_nonneg hx (quadForm_nonneg T g); positivity)
    rw [← neg_div] at this
    exact this.trans (le_of_eq (by ring))
  have h2 : |Real.exp (-(x * N) / 2) - (1 - x * N / 2)| ≤ N ^ 2 / 8 * x ^ 2 := by
    have := abs_exp_neg_sub_le (u := x * N / 2) (by positivity)
    rw [← neg_div] at this
    exact this.trans (le_of_eq (by ring))
  calc |gaussFactor T x - Real.exp (-(x * N) / 2)|
      = |(gaussFactor T x - (1 - x * N / 2)) - (Real.exp (-(x * N) / 2) - (1 - x * N / 2))| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

/-- The factor in dimension one. -/
private lemma gaussFactor_one (t : ℝ) {x : ℝ} (hx : 0 ≤ x) : gaussFactor (fun _ _ : Fin 1 ↦ t) x = (√(1 + x * t ^ 2))⁻¹ := by
  have h1 : gaussFactor (fun _ _ : Fin 1 ↦ t) x = ∫ y, Real.exp (-(x * t ^ 2) * y ^ 2 / 2) ∂gaussianReal 0 1 := by
    have := integral_fintype_prod_eq_prod (μ := fun _ : Fin 1 ↦ gaussianReal 0 1) fun _ y ↦ Real.exp (-(x * t ^ 2) * y ^ 2 / 2)
    simp only [Finset.univ_unique, Finset.prod_singleton] at this
    rw [← this, gaussFactor]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp only [quadForm, Finset.univ_unique, Finset.sum_singleton]
    congr 1
    ring
  rw [h1, integral_gaussianReal_eq_integral_smul (by norm_num)]
  have h2 : ∀ y, gaussianPDFReal 0 1 y • Real.exp (-(x * t ^ 2) * y ^ 2 / 2) = (√(2 * Real.pi))⁻¹ * Real.exp (-((1 + x * t ^ 2) / 2) * y ^ 2) := by
    intro y
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h2]
  have hpos : 0 < 1 + x * t ^ 2 := by positivity
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
  congr 1
  field_simp

end Factors

/-! ### The limit of the products -/

section Products

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (hf : ∀ i ∈ s, |f i| ≤ 1) (hg : ∀ i ∈ s, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have h2 : |∏ i ∈ s, f i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    calc |f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i|
        = |(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| := by ring_nf
      _ ≤ |f a - g a| * |∏ i ∈ s, f i| + |g a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
      _ ≤ |f a - g a| * 1 + 1 * ∑ i ∈ s, |f i - g i| := by
        gcongr
        exact hg a (Finset.mem_insert_self _ _)
      _ = _ := by ring

variable {m : ℕ} (T : Fin m → Fin m → ℝ)

/-- The products of the factors at decreasing sequences that converge coordinatewise, with
convergent sums. -/
private lemma tendsto_prod_gaussFactor {l : ℕ → ℕ → ℝ} (hanti : ∀ n i j, i ≤ j → l n j ≤ l n i) (h0 : ∀ n k, 0 ≤ l n k)
    {a : ℕ → ℝ} (ha : ∀ k, Tendsto (fun n ↦ l n k) atTop (𝓝 (a k))) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {s : ℝ}
    (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range (N n), l n k) atTop (𝓝 s)) :
    (∀ k, 0 ≤ a k) ∧ Summable a ∧ ∑' k, a k ≤ s ∧ ∃ Λ : ℝ,
      Tendsto (fun M ↦ Real.exp (-((s - ∑' k, a k) * ∑ j, ∑ i, T i j ^ 2) / 2) * ∏ k ∈ Finset.range M, gaussFactor T (a k)) atTop (𝓝 Λ) ∧
        Tendsto (fun n ↦ ∏ k ∈ Finset.range (N n), gaussFactor T (l n k)) atTop (𝓝 Λ) := by
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ ge_of_tendsto' (ha k) fun n ↦ h0 n k
  have hpart : ∀ M, ∑ k ∈ Finset.range M, a k ≤ s := fun M ↦ by
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun k _ ↦ ha k) hs ?_
    filter_upwards [hN.eventually_ge_atTop M] with n hn
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun k _ _ ↦ h0 n k
  have hsum : Summable a := summable_of_sum_range_le ha0 hpart
  have hs' : ∑' k, a k ≤ s := hsum.tsum_le_of_sum_range_le hpart
  obtain ⟨C, hC, hCT⟩ := exists_abs_gaussFactor_sub_le T
  set Q := ∑ j, ∑ i, T i j ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hanti' : Antitone fun M ↦ ∏ k ∈ Finset.range M, gaussFactor T (a k) := antitone_nat_of_succ_le fun M ↦ by
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ gaussFactor_nonneg T _) (gaussFactor_le_one T (ha0 _))
  have hlim := tendsto_atTop_ciInf hanti' ⟨0, by rintro _ ⟨M, rfl⟩; exact Finset.prod_nonneg fun _ _ ↦ gaussFactor_nonneg T _⟩
  set Λ₀ := ⨅ M, ∏ k ∈ Finset.range M, gaussFactor T (a k)
  refine ⟨ha0, hsum, hs', Real.exp (-((s - ∑' k, a k) * Q) / 2) * Λ₀, hlim.const_mul _, ?_⟩
  have hR : Tendsto (fun M ↦ (∏ k ∈ Finset.range M, gaussFactor T (a k)) * Real.exp (-((s - ∑ k ∈ Finset.range M, a k) * Q) / 2)) atTop
      (𝓝 (Real.exp (-((s - ∑' k, a k) * Q) / 2) * Λ₀)) := by
    rw [mul_comm]
    exact hlim.mul ((Real.continuous_exp.tendsto _).comp ((((hsum.hasSum.tendsto_sum_nat.const_sub s).mul_const Q).neg).div_const 2))
  obtain ⟨K, hK⟩ := hs.bddAbove_range
  have hK' : ∀ n, ∑ k ∈ Finset.range (N n), l n k ≤ K := fun n ↦ hK ⟨n, rfl⟩
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun k _ ↦ h0 0 k).trans (hK' 0)
  have herr : ∀ M n, M + 1 ≤ N n → |∏ k ∈ Finset.range (N n), gaussFactor T (l n k) - (∏ k ∈ Finset.range M, gaussFactor T (l n k)) *
      Real.exp (-((∑ k ∈ Finset.range (N n), l n k - ∑ k ∈ Finset.range M, l n k) * Q) / 2)| ≤ C * K ^ 2 / (M + 1) := by
    intro M n hMn
    have hMn' : M ≤ N n := by omega
    have hl : l n M ≤ K / (M + 1) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      calc ((M : ℝ) + 1) * l n M = ∑ k ∈ Finset.range (M + 1), l n M := by simp
        _ ≤ ∑ k ∈ Finset.range (M + 1), l n k := Finset.sum_le_sum fun k hk ↦ hanti n k M (by simpa [Nat.lt_succ_iff] using hk)
        _ ≤ ∑ k ∈ Finset.range (N n), l n k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMn) fun k _ _ ↦ h0 n k
        _ ≤ K := hK' n
    have e1 : ∑ k ∈ Finset.range (N n), l n k - ∑ k ∈ Finset.range M, l n k = ∑ k ∈ Finset.Ico M (N n), l n k :=
      (Finset.sum_Ico_eq_sub _ hMn').symm
    have e2 : Real.exp (-((∑ k ∈ Finset.Ico M (N n), l n k) * Q) / 2) = ∏ k ∈ Finset.Ico M (N n), Real.exp (-(l n k * Q) / 2) := by
      rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [e1, e2, ← Finset.prod_range_mul_prod_Ico _ hMn', ← mul_sub, abs_mul]
    have h1 : |∏ k ∈ Finset.range M, gaussFactor T (l n k)| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ gaussFactor_nonneg T _)]
      exact Finset.prod_le_one₀ (fun _ _ ↦ gaussFactor_nonneg T _) fun k _ ↦ gaussFactor_le_one T (h0 n k)
    have h2 : |∏ k ∈ Finset.Ico M (N n), gaussFactor T (l n k) - ∏ k ∈ Finset.Ico M (N n), Real.exp (-(l n k * Q) / 2)| ≤
        ∑ k ∈ Finset.Ico M (N n), |gaussFactor T (l n k) - Real.exp (-(l n k * Q) / 2)| := by
      refine abs_prod_sub_prod_le _ (fun k _ ↦ ?_) fun k _ ↦ ?_
      · rw [abs_of_nonneg (gaussFactor_nonneg T _)]
        exact gaussFactor_le_one T (h0 n k)
      · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have := mul_nonneg (h0 n k) hQ0
        linarith
    calc _ ≤ 1 * ∑ k ∈ Finset.Ico M (N n), |gaussFactor T (l n k) - Real.exp (-(l n k * Q) / 2)| :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ ≤ ∑ k ∈ Finset.Ico M (N n), C * (K / (M + 1)) * l n k := by
          rw [one_mul]
          refine Finset.sum_le_sum fun k hk ↦ (hCT _ (h0 n k)).trans ?_
          have h3 : l n k ≤ K / (M + 1) := (hanti n M k (Finset.mem_Ico.1 hk).1).trans hl
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC) (h0 n k)
      _ = C * (K / (M + 1)) * ∑ k ∈ Finset.Ico M (N n), l n k := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (K / (M + 1)) * K := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← e1]
          linarith [hK' n, Finset.sum_nonneg fun k (_ : k ∈ Finset.range M) ↦ h0 n k]
      _ = _ := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall : Tendsto (fun M : ℕ ↦ C * K ^ 2 / ((M : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C * K ^ 2)
  obtain ⟨M, hM1, hM2⟩ := (((hsmall.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))).and
    (Metric.tendsto_nhds.1 hR (ε / 3) (by positivity))).exists
  have hfin : Tendsto (fun n ↦ (∏ k ∈ Finset.range M, gaussFactor T (l n k)) *
      Real.exp (-((∑ k ∈ Finset.range (N n), l n k - ∑ k ∈ Finset.range M, l n k) * Q) / 2)) atTop
        (𝓝 ((∏ k ∈ Finset.range M, gaussFactor T (a k)) * Real.exp (-((s - ∑ k ∈ Finset.range M, a k) * Q) / 2))) := by
    refine (tendsto_finsetProd _ fun k _ ↦ tendsto_gaussFactor T (fun n ↦ h0 n k) (ha k)).mul ((Real.continuous_exp.tendsto _).comp ?_)
    exact (((hs.sub (tendsto_finsetSum _ fun k _ ↦ ha k)).mul_const Q).neg).div_const 2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hN.eventually_ge_atTop (M + 1)).and (Metric.tendsto_nhds.1 hfin (ε / 3) (by positivity)))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n hn
  have h3 := herr M n h1
  rw [← Real.dist_eq] at h3
  refine (dist_triangle4 _ _ _ _).trans_lt (lt_of_lt_of_eq (add_lt_add (add_lt_add (h3.trans_lt hM1) h2) hM2) (by ring))

end Products

/-! ### Tightness of the eigenvalues, and a limit in law -/

section Limit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

private lemma one_add_sum_le_prod {ι : Type*} (s : Finset ι) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) : 1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    nlinarith [hu a, Finset.sum_nonneg fun i (_ : i ∈ s) ↦ hu i, mul_nonneg (hu a) (Finset.sum_nonneg fun i (_ : i ∈ s) ↦ hu i)]

/-- The sums of the random eigenvalues are tight. -/
private lemma exists_sum_eigenvalues_le [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) {L : ℕ → Ω → ℕ → ℝ} (hL : ∀ n, Measurable (L n))
    (hgood : ∀ n, ∀ᵐ ω ∂P, (∀ i j, i ≤ j → L n ω j ≤ L n ω i) ∧ (∀ k, 0 ≤ L n ω k) ∧ ∀ k, n ≤ k → L n ω k = 0)
    (hlim : ∀ (m : ℕ) (T : Fin m → Fin m → ℝ), Tendsto (fun n ↦ ∫ ω, ((∏ k ∈ Finset.range n, gaussFactor T (L n ω k) : ℝ) : ℂ) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (((∑ i, ∑ j, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P))) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, P.real {ω | K ≤ ∑ k ∈ Finset.range n, L n ω k} ≤ ε := by
  have hcont : Continuous fun t : ℝ ↦ ∫ ω, Complex.exp (((t * X 0 0 ω : ℝ) : ℂ) * Complex.I) ∂P :=
    continuous_of_dominated (bound := fun _ ↦ 1) (fun t ↦ Measurable.aestronglyMeasurable (by fun_prop))
      (fun t ↦ .of_forall fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le) (integrable_const _) (.of_forall fun ω ↦ by fun_prop)
  have h0 := hcont.tendsto 0
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, integral_const, probReal_univ, one_smul] at h0
  obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 h0 (ε / 4) (by positivity))
  set t := δ / 2 with ht
  have ht0 : 0 < t := by positivity
  have hφ := hδt (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0, ht]; linarith)
  have hl := hlim 1 fun _ _ ↦ t
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.val_zero] at hl
  refine ⟨3 / t ^ 2, by positivity, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hl (ε / 4) (by positivity)] with n hn
  set F : Ω → ℝ := fun ω ↦ ∏ k ∈ Finset.range n, gaussFactor (fun _ _ : Fin 1 ↦ t) (L n ω k) with hF
  have hFm : Measurable F := Finset.measurable_fun_prod _ fun k _ ↦
    (measurable_gaussFactor _).comp ((measurable_pi_apply k).comp (hL n))
  have hF1 : ∀ᵐ ω ∂P, 0 ≤ F ω ∧ F ω ≤ 1 := (hgood n).mono fun ω h ↦
    ⟨Finset.prod_nonneg fun _ _ ↦ gaussFactor_nonneg _ _,
      Finset.prod_le_one₀ (fun _ _ ↦ gaussFactor_nonneg _ _) fun k _ ↦ gaussFactor_le_one _ (h.2.1 k)⟩
  have hFint : Integrable F P := (integrable_const (1 : ℝ)).mono' hFm.aestronglyMeasurable
    (hF1.mono fun ω h ↦ by rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  have hd : 1 - ∫ ω, F ω ∂P ≤ ε / 2 := by
    have h1 : dist ((∫ ω, F ω ∂P : ℝ) : ℂ) 1 < ε / 2 := by
      rw [← integral_complex_ofReal]
      exact (dist_triangle _ _ _).trans_lt (lt_of_lt_of_eq (add_lt_add hn hφ) (by ring))
    rw [← Complex.ofReal_one, Complex.isometry_ofReal.dist_eq, Real.dist_eq] at h1
    linarith [(abs_lt.1 h1).1]
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω ↦ 1 - F ω) (hF1.mono fun ω h ↦ sub_nonneg.2 h.2)
    ((integrable_const _).sub hFint) (1 / 2)
  rw [integral_sub (integrable_const _) hFint] at hmk
  simp only [integral_const, probReal_univ, one_smul] at hmk
  have hsub : P.real {ω | 3 / t ^ 2 ≤ ∑ k ∈ Finset.range n, L n ω k} ≤ P.real {ω | 1 / 2 ≤ 1 - F ω} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ((hgood n).mono fun ω h hω ↦ ?_))
    have hω' : 3 / t ^ 2 ≤ ∑ k ∈ Finset.range n, L n ω k := hω
    have h1 : F ω = (√(∏ k ∈ Finset.range n, (1 + L n ω k * t ^ 2)))⁻¹ := by
      rw [Real.sqrt_prod _ fun k _ ↦ by have := h.2.1 k; positivity, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ gaussFactor_one t (h.2.1 k)
    have h2 : 4 ≤ ∏ k ∈ Finset.range n, (1 + L n ω k * t ^ 2) := by
      refine le_trans ?_ (one_add_sum_le_prod _ fun k ↦ mul_nonneg (h.2.1 k) (sq_nonneg t))
      rw [← Finset.sum_mul]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < t ^ 2)).1 hω'
      linarith
    have h3 : 2 ≤ √(∏ k ∈ Finset.range n, (1 + L n ω k * t ^ 2)) := Real.le_sqrt_of_sq_le (by linarith)
    have h4 : F ω ≤ 2⁻¹ := by
      rw [h1]
      exact inv_anti₀ (by norm_num) h3
    change 1 / 2 ≤ 1 - F ω
    norm_num at h4 ⊢
    linarith
  linarith

/-- The characteristic function of a rotatable array is a mixture, over the limits in law of the
eigenvalues and of their sums. -/
private lemma exists_mixing_measure [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsSeparatelyRotatable X P) :
    ∃ μ : Measure ((ℕ → ℝ) × ℝ), IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, (∀ k, 0 ≤ z.1 k) ∧ Summable z.1 ∧ ∑' k, z.1 k ≤ z.2) ∧
      ∀ (m : ℕ) (T : Fin m → Fin m → ℝ), Tendsto (fun M ↦ ∫ z, ((Real.exp (-((z.2 - (∑' k, ENNReal.ofReal (z.1 k)).toReal) *
        ∑ j, ∑ i, T i j ^ 2) / 2) * ∏ k ∈ Finset.range M, gaussFactor T (z.1 k) : ℝ) : ℂ) ∂μ) atTop
          (𝓝 (∫ ω, Complex.exp (((∑ i, ∑ j, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
  obtain ⟨L, hL, hgood, hlim⟩ := exists_eigenvalues hX hrot
  let Z : ℕ → Ω → (ℕ → ℝ) × ℝ := fun n ω ↦ (L n ω, ∑ k ∈ Finset.range n, L n ω k)
  have hZ : ∀ n, Measurable (Z n) := fun n ↦
    (hL n).prodMk (Finset.measurable_fun_sum _ fun k _ ↦ (measurable_pi_apply k).comp (hL n))
  let ν : ℕ → ProbabilityMeasure ((ℕ → ℝ) × ℝ) := fun n ↦ ⟨P.map (Z n), (Measure.isProbabilityMeasure_map_iff (hZ n).aemeasurable).2 inferInstance⟩
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure ((ℕ → ℝ) × ℝ)) : Measure ((ℕ → ℝ) × ℝ)) | μ ∈ Set.range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨ε', hε', hεε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
      rcases eq_or_ne ε ∞ with rfl | h
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, ENNReal.ofReal_toReal_le⟩
    obtain ⟨K, hK0, hK⟩ := exists_sum_eigenvalues_le hX hL hgood hlim hε'
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hK
    have hone : ∀ n, ∃ C : Set ((ℕ → ℝ) × ℝ), IsCompact C ∧ (ν n : Measure ((ℕ → ℝ) × ℝ)) Cᶜ ≤ ε := fun n ↦ by
      obtain ⟨C, hC, hCε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
        (isTightMeasureSet_singleton (μ := (ν n : Measure ((ℕ → ℝ) × ℝ)))) ε hε
      exact ⟨C, hC, hCε _ rfl⟩
    choose C hC hCε using hone
    let B : Set ((ℕ → ℝ) × ℝ) := (Set.pi Set.univ fun _ ↦ Set.Icc 0 K) ×ˢ Set.Icc 0 K
    have hB : IsCompact B := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
    refine ⟨B ∪ ⋃ n ∈ Finset.range n₀, C n, hB.union ((Finset.range n₀).isCompact_biUnion fun n _ ↦ hC n), ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    by_cases hn : n < n₀
    · refine (measure_mono (Set.compl_subset_compl.2 ?_)).trans (hCε n)
      exact Set.subset_union_of_subset_right (Set.subset_biUnion_of_mem (u := C) (Finset.mem_coe.2 (Finset.mem_range.2 hn))) _
    · refine (measure_mono (Set.compl_subset_compl.2 Set.subset_union_left)).trans ?_
      change (P.map (Z n)) Bᶜ ≤ ε
      rw [Measure.map_apply (hZ n) hB.measurableSet.compl]
      have h1 : P (Z n ⁻¹' Bᶜ) ≤ P {ω | K ≤ ∑ k ∈ Finset.range n, L n ω k} := by
        refine measure_mono_ae ((hgood n).mono fun ω h hω ↦ ?_)
        by_contra hlt
        have hlt' : ∑ k ∈ Finset.range n, L n ω k < K := not_le.1 hlt
        have hs0 : 0 ≤ ∑ k ∈ Finset.range n, L n ω k := Finset.sum_nonneg fun k _ ↦ h.2.1 k
        refine hω ⟨fun k _ ↦ ⟨h.2.1 k, ?_⟩, hs0, hlt'.le⟩
        by_cases hk : k < n
        · exact (Finset.single_le_sum (f := L n ω) (fun k _ ↦ h.2.1 k) (Finset.mem_range.2 hk)).trans hlt'.le
        · change L n ω k ≤ K
          rw [h.2.2 k (not_lt.1 hk)]
          exact hK0
      refine h1.trans (le_trans ?_ hεε')
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal (hn₀ n (not_lt.1 hn))
  obtain ⟨μ₀, -, φ, hφ, hμ₀⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  have hconv : TendstoInDistribution (fun n ω ↦ id (Z (φ n) ω)) atTop (fun z ↦ id (id z)) (fun _ ↦ P) (μ₀ : Measure ((ℕ → ℝ) × ℝ)) := by
    refine ⟨fun n ↦ (hZ _).aemeasurable, aemeasurable_id, ?_⟩
    have e : (⟨(μ₀ : Measure ((ℕ → ℝ) × ℝ)).map fun z ↦ id (id z), inferInstance⟩ : ProbabilityMeasure ((ℕ → ℝ) × ℝ)) = μ₀ :=
      Subtype.ext Measure.map_id
    rw [e]
    exact hμ₀
  obtain ⟨Ω', mΩ', P', ξ', ξ₀, hP', hξ', hξ₀, hid₀, hid, hae⟩ := exists_coupling_comp_tendsto (f := fun _ ↦ id) (f₀ := id) (ξ₀ := id)
    (fun n ↦ hZ (φ n)) measurable_id (fun _ ↦ measurable_id) measurable_id hconv
  have hμ₀' : P'.map ξ₀ = μ₀ := by rw [hid₀.map_eq, Measure.map_id]
  have hgood' : ∀ᵐ ω ∂P', ∀ n, (∀ i j, i ≤ j → (ξ' n ω).1 j ≤ (ξ' n ω).1 i) ∧ (∀ k, 0 ≤ (ξ' n ω).1 k) ∧
      (ξ' n ω).2 = ∑ k ∈ Finset.range (φ n), (ξ' n ω).1 k := by
    refine ae_all_iff.2 fun n ↦ (hid n).symm.ae_snd (p := fun z : (ℕ → ℝ) × ℝ ↦ (∀ i j, i ≤ j → z.1 j ≤ z.1 i) ∧ (∀ k, 0 ≤ z.1 k) ∧
      z.2 = ∑ k ∈ Finset.range (φ n), z.1 k) ?_ ((hgood (φ n)).mono fun ω h ↦ ⟨h.1, h.2.1, rfl⟩)
    refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ ?_))
    · exact Measurable.forall fun i ↦ Measurable.forall fun j ↦ Measurable.imp measurable_const
        (measurableSet_setOfPred.1 (measurableSet_le (by fun_prop) (by fun_prop)))
    · exact Measurable.forall fun i ↦ measurableSet_setOfPred.1 (measurableSet_le (by fun_prop) (by fun_prop))
    · exact measurableSet_setOfPred.1 (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  have hdet : ∀ᵐ ω ∂P', ∀ (m : ℕ) (T : Fin m → Fin m → ℝ), (∀ k, 0 ≤ (ξ₀ ω).1 k) ∧ Summable (ξ₀ ω).1 ∧ ∑' k, (ξ₀ ω).1 k ≤ (ξ₀ ω).2 ∧ ∃ Λ : ℝ,
      Tendsto (fun M ↦ Real.exp (-(((ξ₀ ω).2 - ∑' k, (ξ₀ ω).1 k) * ∑ j, ∑ i, T i j ^ 2) / 2) *
        ∏ k ∈ Finset.range M, gaussFactor T ((ξ₀ ω).1 k)) atTop (𝓝 Λ) ∧
          Tendsto (fun n ↦ ∏ k ∈ Finset.range (φ n), gaussFactor T ((ξ' n ω).1 k)) atTop (𝓝 Λ) := by
    filter_upwards [hgood', hae] with ω h1 h2 m T
    have h3 : Tendsto (fun n ↦ (ξ' n ω).1) atTop (𝓝 (ξ₀ ω).1) := (continuous_fst.tendsto _).comp h2
    have h4 : Tendsto (fun n ↦ (ξ' n ω).2) atTop (𝓝 (ξ₀ ω).2) := (continuous_snd.tendsto _).comp h2
    simp only [fun n ↦ (h1 n).2.2] at h4
    exact tendsto_prod_gaussFactor T (l := fun n ↦ (ξ' n ω).1) (fun n ↦ (h1 n).1) (fun n ↦ (h1 n).2.1) (tendsto_pi_nhds.1 h3) hφ.tendsto_atTop h4
  have htoReal : ∀ a : ℕ → ℝ, (∀ k, 0 ≤ a k) → Summable a → (∑' k, ENNReal.ofReal (a k)).toReal = ∑' k, a k := fun a h0 h ↦ by
    rw [← ENNReal.ofReal_tsum_of_nonneg h0 h, ENNReal.toReal_ofReal (tsum_nonneg h0)]
  have hSm : Measurable fun z : (ℕ → ℝ) × ℝ ↦ (∑' k, ENNReal.ofReal (z.1 k)).toReal :=
    (Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp (by fun_prop)).ennreal_toReal
  have hpos : ∀ᵐ z ∂(μ₀ : Measure ((ℕ → ℝ) × ℝ)), (∀ k, 0 ≤ z.1 k) ∧ Summable z.1 ∧ ∑' k, z.1 k ≤ z.2 := by
    have hB : MeasurableSet {z : (ℕ → ℝ) × ℝ | (∀ k, 0 ≤ z.1 k) ∧ ∑' k, ENNReal.ofReal (z.1 k) ≠ ∞ ∧
        (∑' k, ENNReal.ofReal (z.1 k)).toReal ≤ z.2} := by
      refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ ?_))
      · exact Measurable.forall fun i ↦ measurableSet_setOfPred.1 (measurableSet_le (by fun_prop) (by fun_prop))
      · exact measurableSet_setOfPred.1 ((measurableSet_singleton (∞ : ℝ≥0∞)).compl.preimage
          (Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun z : (ℕ → ℝ) × ℝ ↦ z.1 k)))
      · exact measurableSet_setOfPred.1 (measurableSet_le hSm measurable_snd)
    have h1 : ∀ᵐ z ∂(μ₀ : Measure ((ℕ → ℝ) × ℝ)), (∀ k, 0 ≤ z.1 k) ∧ ∑' k, ENNReal.ofReal (z.1 k) ≠ ∞ ∧
        (∑' k, ENNReal.ofReal (z.1 k)).toReal ≤ z.2 := by
      rw [← hμ₀', ae_map_iff hξ₀.aemeasurable hB]
      filter_upwards [hdet] with ω h
      obtain ⟨h1, h2, h3, -⟩ := h 0 0
      refine ⟨h1, ?_, by rwa [htoReal _ h1 h2]⟩
      rw [← ENNReal.ofReal_tsum_of_nonneg h1 h2]
      exact ENNReal.ofReal_ne_top
    filter_upwards [h1] with z h
    have hs : Summable z.1 := by
      have := ENNReal.summable_toReal h.2.1
      simpa only [ENNReal.toReal_ofReal (h.1 _)] using this
    exact ⟨h.1, hs, by rw [← htoReal _ h.1 hs]; exact h.2.2⟩
  refine ⟨μ₀, inferInstance, hpos, fun m T ↦ ?_⟩
  have hQ0 : 0 ≤ ∑ j, ∑ i, T i j ^ 2 := by positivity
  have hGm : ∀ M : ℕ, Measurable fun z : (ℕ → ℝ) × ℝ ↦ ∏ k ∈ Finset.range M, gaussFactor T (z.1 k) := fun M ↦
    Finset.measurable_fun_prod _ fun k _ ↦ (measurable_gaussFactor T).comp (by fun_prop)
  have hfm : ∀ M : ℕ, Measurable fun z : (ℕ → ℝ) × ℝ ↦ Real.exp (-((z.2 - (∑' k, ENNReal.ofReal (z.1 k)).toReal) *
      ∑ j, ∑ i, T i j ^ 2) / 2) * ∏ k ∈ Finset.range M, gaussFactor T (z.1 k) := fun M ↦
    (Real.measurable_exp.comp ((((measurable_snd.sub hSm).mul_const _).neg).div_const 2)).mul (hGm M)
  have hG1 : ∀ (a : ℕ → ℝ), (∀ k, 0 ≤ a k) → ∀ M : ℕ, 0 ≤ ∏ k ∈ Finset.range M, gaussFactor T (a k) ∧
      ∏ k ∈ Finset.range M, gaussFactor T (a k) ≤ 1 := fun a ha M ↦
    ⟨Finset.prod_nonneg fun _ _ ↦ gaussFactor_nonneg _ _,
      Finset.prod_le_one₀ (fun _ _ ↦ gaussFactor_nonneg _ _) fun k _ ↦ gaussFactor_le_one _ (ha k)⟩
  let f : ℕ → Ω' → ℝ := fun M ω ↦ Real.exp (-(((ξ₀ ω).2 - (∑' k, ENNReal.ofReal ((ξ₀ ω).1 k)).toReal) *
      ∑ j, ∑ i, T i j ^ 2) / 2) * ∏ k ∈ Finset.range M, gaussFactor T ((ξ₀ ω).1 k)
  let g : ℕ → Ω' → ℝ := fun n ω ↦ ∏ k ∈ Finset.range (φ n), gaussFactor T ((ξ' n ω).1 k)
  have hf1 : ∀ M, ∀ᵐ ω ∂P', ‖(f M ω : ℂ)‖ ≤ 1 := fun M ↦ by
    filter_upwards [hdet] with ω h
    obtain ⟨h1, h2, h3, -⟩ := h m T
    have h4 := hG1 _ h1 M
    have h5 : Real.exp (-(((ξ₀ ω).2 - (∑' k, ENNReal.ofReal ((ξ₀ ω).1 k)).toReal) * ∑ j, ∑ i, T i j ^ 2) / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff, htoReal _ h1 h2]
      have := mul_nonneg (sub_nonneg.2 h3) hQ0
      linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h4.1)]
    exact (mul_le_mul h5 h4.2 h4.1 zero_le_one).trans_eq (one_mul 1)
  have hg1 : ∀ n, ∀ᵐ ω ∂P', ‖(g n ω : ℂ)‖ ≤ 1 := fun n ↦ by
    filter_upwards [hgood'] with ω h
    have h4 := hG1 _ (h n).2.1 (φ n)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h4.1]
    exact h4.2
  have hfm' : ∀ M, AEStronglyMeasurable (fun ω ↦ (f M ω : ℂ)) P' := fun M ↦
    (Complex.measurable_ofReal.comp ((hfm M).comp hξ₀)).aestronglyMeasurable
  have hgm' : ∀ n, AEStronglyMeasurable (fun ω ↦ (g n ω : ℂ)) P' := fun n ↦
    (Complex.measurable_ofReal.comp ((hGm (φ n)).comp (hξ' n))).aestronglyMeasurable
  have hfi : ∀ M, Integrable (fun ω ↦ (f M ω : ℂ)) P' := fun M ↦ (integrable_const (1 : ℝ)).mono' (hfm' M) (hf1 M)
  have hgi : ∀ n, Integrable (fun ω ↦ (g n ω : ℂ)) P' := fun n ↦ (integrable_const (1 : ℝ)).mono' (hgm' n) (hg1 n)
  have hdiff : Tendsto (fun n ↦ ∫ ω, ((f n ω : ℂ) - (g n ω : ℂ)) ∂P') atTop (𝓝 (∫ _, (0 : ℂ) ∂P')) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ)) (fun n ↦ (hfm' n).sub (hgm' n)) (integrable_const _) (fun n ↦ ?_) ?_
    · filter_upwards [hf1 n, hg1 n] with ω h1 h2
      exact (norm_sub_le _ _).trans (by linarith)
    · filter_upwards [hdet] with ω h
      obtain ⟨h1, h2, h3, Λ, h4, h5⟩ := h m T
      rw [← htoReal _ h1 h2] at h4
      have := ((Complex.continuous_ofReal.tendsto _).comp h4).sub ((Complex.continuous_ofReal.tendsto _).comp h5)
      rw [sub_self] at this
      exact this
  have hglim : Tendsto (fun n ↦ ∫ ω, (g n ω : ℂ) ∂P') atTop (𝓝 (∫ ω, Complex.exp (((∑ i, ∑ j, T i j * X i j ω : ℝ) : ℂ) * Complex.I) ∂P)) := by
    refine ((hlim m T).comp hφ.tendsto_atTop).congr fun n ↦ ?_
    exact ((hid n).comp (Complex.measurable_ofReal.comp (hGm (φ n)))).integral_eq.symm
  have hsum := hdiff.add hglim
  simp only [integral_zero, zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [integral_sub (hfi n) (hgi n), sub_add_cancel, ← hμ₀']
  exact (integral_map hξ₀.aemeasurable (Complex.measurable_ofReal.comp (hfm n)).aestronglyMeasurable).symm

end Limit

/-! ### The Gaussian series with given coefficients -/

section Series

/-- The indices of the three Gaussian arrays. -/
private abbrev NoiseIndex : Type := (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ)

/-- The law of the three Gaussian arrays. -/
private noncomputable abbrev noiseLaw : Measure (NoiseIndex → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1

private lemma measurePreserving_sumElim {κ τ : Type*} [Fintype κ] [Fintype τ] :
    MeasurePreserving (fun z : (κ → ℝ) × (τ → ℝ) ↦ Sum.elim z.1 z.2) ((stdGaussianPi κ).prod (stdGaussianPi τ)) (stdGaussianPi (κ ⊕ τ)) :=
  measurePreserving_sumPiEquivProdPi_symm fun _ : κ ⊕ τ ↦ gaussianReal 0 1

private lemma integral_stdGaussianPi_sum {κ τ υ : Type*} [Fintype κ] [Fintype τ] [Fintype υ] {G : (κ ⊕ (τ ⊕ υ) → ℝ) → ℂ} (hG : Measurable G) :
    ∫ v, G v ∂stdGaussianPi (κ ⊕ (τ ⊕ υ)) = ∫ z, G (Sum.elim z.1 (Sum.elim z.2.1 z.2.2)) ∂((stdGaussianPi κ).prod ((stdGaussianPi τ).prod (stdGaussianPi υ))) := by
  have hΘ : MeasurePreserving (fun z : (κ → ℝ) × (τ → ℝ) × (υ → ℝ) ↦ Sum.elim z.1 (Sum.elim z.2.1 z.2.2))
      ((stdGaussianPi κ).prod ((stdGaussianPi τ).prod (stdGaussianPi υ))) (stdGaussianPi (κ ⊕ (τ ⊕ υ))) :=
    measurePreserving_sumElim.comp ((MeasurePreserving.id (stdGaussianPi κ)).prod (measurePreserving_sumElim (κ := τ) (τ := υ)))
  have h := integral_map (μ := (stdGaussianPi κ).prod ((stdGaussianPi τ).prod (stdGaussianPi υ))) hΘ.measurable.aemeasurable (f := G) hG.aestronglyMeasurable
  rw [hΘ.map_eq] at h
  exact h

private lemma integral_integral_prod_mul {E F G : Type*} [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G] (μ : Measure E)
    (ν : Measure F) (ρ : Measure G) [SFinite ν] [SFinite ρ] (f : E → F → ℂ) (g : G → ℂ) :
    ∫ x, ∫ z, f x z.1 * g z.2 ∂(ν.prod ρ) ∂μ = (∫ x, ∫ y, f x y ∂ν ∂μ) * ∫ z, g z ∂ρ := by
  simp_rw [integral_prod_mul]
  exact integral_mul_const _ _

/-- The characteristic function of the partial sums of the Gaussian series, for given coefficients.
-/
private lemma integral_cexp_series {m : ℕ} (T : Fin m → Fin m → ℝ) (M : ℕ) (s : ℝ) (α : ℕ → ℝ) :
    ∫ w, Complex.exp (((∑ i : Fin m, ∑ j : Fin m, T i j * (s * w (Sum.inr (Sum.inr ((i : ℕ), (j : ℕ)))) +
      ∑ k ∈ Finset.range M, α k * w (Sum.inl (k, (i : ℕ))) * w (Sum.inr (Sum.inl (k, (j : ℕ))))) : ℝ) : ℂ) * Complex.I) ∂noiseLaw =
        ((Real.exp (-(s ^ 2 * ∑ j, ∑ i, T i j ^ 2) / 2) * ∏ k ∈ Finset.range M, gaussFactor T (α k ^ 2) : ℝ) : ℂ) := by
  let p : (Fin M × Fin m) ⊕ ((Fin M × Fin m) ⊕ (Fin m × Fin m)) → NoiseIndex :=
    Sum.map (Prod.map Fin.val Fin.val) (Sum.map (Prod.map Fin.val Fin.val) (Prod.map Fin.val Fin.val))
  have hp : Function.Injective p :=
    (Fin.val_injective.prodMap Fin.val_injective).sumMap
      ((Fin.val_injective.prodMap Fin.val_injective).sumMap (Fin.val_injective.prodMap Fin.val_injective))
  let G : ((Fin M × Fin m) ⊕ ((Fin M × Fin m) ⊕ (Fin m × Fin m)) → ℝ) → ℂ := fun v ↦
    Complex.exp (((∑ i : Fin m, ∑ j : Fin m, T i j * (s * v (Sum.inr (Sum.inr (i, j))) +
      ∑ k : Fin M, α k * v (Sum.inl (k, i)) * v (Sum.inr (Sum.inl (k, j)))) : ℝ) : ℂ) * Complex.I)
  have hG : Measurable G := by fun_prop
  have h3 : ∀ z : (Fin M × Fin m → ℝ) × (Fin M × Fin m → ℝ) × (Fin m × Fin m → ℝ), G (Sum.elim z.1 (Sum.elim z.2.1 z.2.2)) =
      Complex.exp ((bilin T (Matrix.diagonal fun k : Fin M ↦ α k) z.1 z.2.1 : ℂ) * Complex.I) *
        Complex.exp (((∑ t : Fin m × Fin m, (s * T t.1 t.2) * z.2.2 t : ℝ) : ℂ) * Complex.I) := by
    intro z
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    simp only [G, Sum.elim_inl, Sum.elim_inr]
    congr 3
    simp only [bilin, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have : ∀ a : Fin M, ∑ b, z.1 (a, i) * Matrix.diagonal (fun k : Fin M ↦ α k) a b * z.2.1 (b, j) = α a * z.1 (a, i) * z.2.1 (a, j) := fun a ↦ by
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [Matrix.diagonal_apply_ne _ hb.symm]; ring) (by simp), Matrix.diagonal_apply_eq]
      ring
    simp only [this]
    ring
  have hGi : Integrable (fun z : (Fin M × Fin m → ℝ) × (Fin M × Fin m → ℝ) × (Fin m × Fin m → ℝ) ↦ G (Sum.elim z.1 (Sum.elim z.2.1 z.2.2)))
      ((stdGaussianPi (Fin M × Fin m)).prod ((stdGaussianPi (Fin M × Fin m)).prod (stdGaussianPi (Fin m × Fin m)))) :=
    (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by simp only [G, Sum.elim_inl, Sum.elim_inr]; fun_prop))
      (.of_forall fun z ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have h4 : ∫ w, G (fun t ↦ w (p t)) ∂noiseLaw = ((∏ k : Fin M, gaussFactor T (α k ^ 2) : ℝ) : ℂ) *
      ((Real.exp (-(s ^ 2 * ∑ j, ∑ i, T i j ^ 2) / 2) : ℝ) : ℂ) := by
    rw [integral_stdGaussianInfinitePi_comp hp hG, integral_stdGaussianPi_sum hG, integral_prod _ hGi]
    have h3' := fun (x y : Fin M × Fin m → ℝ) (w : Fin m × Fin m → ℝ) ↦ h3 (x, y, w)
    dsimp only at h3'
    simp only [h3']
    rw [integral_integral_prod_mul (stdGaussianPi (Fin M × Fin m)) (stdGaussianPi (Fin M × Fin m)) (stdGaussianPi (Fin m × Fin m))
      (fun x y ↦ Complex.exp ((bilin T (Matrix.diagonal fun k : Fin M ↦ α k) x y : ℂ) * Complex.I))
      (fun y ↦ Complex.exp (((∑ t : Fin m × Fin m, (s * T t.1 t.2) * y t : ℝ) : ℂ) * Complex.I)), integral_cexp_stdGaussianPi,
      integral_cexp_bilin T (Matrix.diagonal fun k : Fin M ↦ α k) 1 (fun k ↦ α k ^ 2) (by simp)
      (by simp [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, sq])]
    congr 5
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ gaussFactor T (α k ^ 2)) M, mul_comm, ← Complex.ofReal_mul] at h4
  rw [← h4]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [G, p, Sum.map_inl, Sum.map_inr, Prod.map_apply, ← Fin.sum_univ_eq_sum_range]

/-- The coefficient of the noise. -/
private noncomputable def noiseCoef (z : (ℕ → ℝ) × ℝ) : ℝ := √(z.2 - (∑' k, ENNReal.ofReal (z.1 k)).toReal)

private lemma measurable_noiseCoef : Measurable noiseCoef :=
  Real.continuous_sqrt.measurable.comp (measurable_snd.sub
    (Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp (by fun_prop)).ennreal_toReal)

/-- A random element whose law is the product of a law of coefficients and of the law of the noise
gives a Gaussian system. -/
private lemma isSeparateGaussianSystem_of_map_eq {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure ((ℕ → ℝ) × ℝ)} [IsProbabilityMeasure μ] (hμ : ∀ᵐ z ∂μ, (∀ k, 0 ≤ z.1 k) ∧ Summable z.1 ∧ ∑' k, z.1 k ≤ z.2)
    {θ : Ω' → ((ℕ → ℝ) × ℝ) × (NoiseIndex → ℝ)} (hθ : Measurable θ) (hmap : P'.map θ = μ.prod noiseLaw) :
    IsSeparateGaussianSystem (fun ω ↦ noiseCoef (θ ω).1) (fun k ω ↦ √((θ ω).1.1 k)) (fun k i ω ↦ (θ ω).2 (Sum.inl (k, i)))
      (fun k j ω ↦ (θ ω).2 (Sum.inr (Sum.inl (k, j)))) (fun i j ω ↦ (θ ω).2 (Sum.inr (Sum.inr (i, j)))) P' := by
  have hθ' : MeasurePreserving θ P' (μ.prod noiseLaw) := ⟨hθ, hmap⟩
  have hfst : MeasurePreserving (fun ω ↦ (θ ω).1) P' μ := measurePreserving_fst.comp hθ'
  have hsnd : MeasurePreserving (fun ω ↦ (θ ω).2) P' noiseLaw := measurePreserving_snd.comp hθ'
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
  refine ⟨measurable_noiseCoef.comp hfst.measurable, fun k ↦ ?_, ?_, ?_, ?_⟩
  · exact Real.continuous_sqrt.measurable.comp ((measurable_pi_apply k).comp (measurable_fst.comp hfst.measurable))
  · convert hγ using 1
    funext t
    rcases t with t | t | t <;> rfl
  · have h1 : Measurable fun z : (ℕ → ℝ) × ℝ ↦ (noiseCoef z, fun k ↦ √(z.1 k)) :=
      measurable_noiseCoef.prodMk (measurable_pi_iff.2 fun k ↦ Real.continuous_sqrt.measurable.comp (by fun_prop))
    have h2 : Measurable fun w : NoiseIndex → ℝ ↦ (fun t : ℕ × ℕ ↦ w (Sum.inl t), fun t : ℕ × ℕ ↦ w (Sum.inr (Sum.inl t)),
      fun t : ℕ × ℕ ↦ w (Sum.inr (Sum.inr t))) := by fun_prop
    exact hind.comp h1 h2
  · filter_upwards [hfst.quasiMeasurePreserving.ae hμ] with ω h
    exact h.2.1.congr fun k ↦ (Real.sq_sqrt (h.1 k)).symm

end Series

/-! ### The representation -/

section Representation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

/-- A rotatable array has the law of a Gaussian series on a product space. -/
private lemma exists_series_law [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsSeparatelyRotatable X P) :
    ∃ (μ : Measure ((ℕ → ℝ) × ℝ)) (f : ((ℕ → ℝ) × ℝ) × (NoiseIndex → ℝ) → ℕ × ℕ → ℝ), IsProbabilityMeasure μ ∧
      (∀ᵐ z ∂μ, (∀ k, 0 ≤ z.1 k) ∧ Summable z.1 ∧ ∑' k, z.1 k ≤ z.2) ∧ Measurable f ∧ P.map (fun ω t ↦ X t.1 t.2 ω) = (μ.prod noiseLaw).map f ∧
        ∀ᵐ w ∂(μ.prod noiseLaw), ∀ i j, Tendsto (fun n ↦ separateGaussianSum (fun w : ((ℕ → ℝ) × ℝ) × (NoiseIndex → ℝ) ↦ noiseCoef w.1)
          (fun k w ↦ √(w.1.1 k)) (fun k i w ↦ w.2 (Sum.inl (k, i))) (fun k j w ↦ w.2 (Sum.inr (Sum.inl (k, j))))
            (fun i j w ↦ w.2 (Sum.inr (Sum.inr (i, j)))) n i j w) atTop (𝓝 (f w (i, j))) := by
  obtain ⟨μ, hμp, hμ, hlim⟩ := exists_mixing_measure hX hrot
  let Y : ℕ → ℕ → ℕ → ((ℕ → ℝ) × ℝ) × (NoiseIndex → ℝ) → ℝ := separateGaussianSum (fun w ↦ noiseCoef w.1)
    (fun k w ↦ √(w.1.1 k)) (fun k i w ↦ w.2 (Sum.inl (k, i))) (fun k j w ↦ w.2 (Sum.inr (Sum.inl (k, j)))) (fun i j w ↦ w.2 (Sum.inr (Sum.inr (i, j))))
  have hYm : ∀ n i j, Measurable (Y n i j) := fun n i j ↦ by
    have h1 : Measurable fun w : ((ℕ → ℝ) × ℝ) × (NoiseIndex → ℝ) ↦ noiseCoef w.1 := measurable_noiseCoef.comp measurable_fst
    change Measurable fun w : ((ℕ → ℝ) × ℝ) × (NoiseIndex → ℝ) ↦ noiseCoef w.1 * w.2 (Sum.inr (Sum.inr (i, j))) +
      ∑ k ∈ Finset.range n, √(w.1.1 k) * w.2 (Sum.inl (k, i)) * w.2 (Sum.inr (Sum.inl (k, j)))
    fun_prop
  let f : ((ℕ → ℝ) × ℝ) × (NoiseIndex → ℝ) → ℕ × ℕ → ℝ := fun w t ↦ limUnder atTop fun n ↦ Y n t.1 t.2 w
  have hf : Measurable f := measurable_pi_iff.2 fun t ↦
    (StronglyMeasurable.limUnder fun n ↦ (hYm n t.1 t.2).stronglyMeasurable).measurable
  have hsys := isSeparateGaussianSystem_of_map_eq hμ (P' := μ.prod noiseLaw) measurable_id Measure.map_id
  have hconv : ∀ᵐ w ∂(μ.prod noiseLaw), ∀ i j, Tendsto (fun n ↦ Y n i j w) atTop (𝓝 (f w (i, j))) := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (exists_ae_tendsto_separateGaussianSum hsys i j).mono fun w hw ↦ ?_
    exact tendsto_nhds_limUnder hw
  refine ⟨μ, f, hμp, hμ, hf, ?_, hconv⟩
  have hXm : Measurable fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω := measurable_pi_iff.2 fun t ↦ hX _ _
  have : IsProbabilityMeasure (P.map fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((μ.prod noiseLaw).map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  refine measure_array_ext_of_integral_cexp fun m T' ↦ ?_
  let T : Fin m → Fin m → ℝ := fun i j ↦ T' i j
  simp only [Finset.sum_range, show ∀ i j : Fin m, T' i j = T i j from fun _ _ ↦ rfl]
  rw [integral_map hXm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_map hf.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have hem : ∀ M, Measurable fun w ↦ Complex.exp (((∑ i : Fin m, ∑ j : Fin m, T i j * Y M i j w : ℝ) : ℂ) * Complex.I) := fun M ↦ by fun_prop
  have h1 : Tendsto (fun M ↦ ∫ w, Complex.exp (((∑ i : Fin m, ∑ j : Fin m, T i j * Y M i j w : ℝ) : ℂ) * Complex.I) ∂(μ.prod noiseLaw)) atTop
      (𝓝 (∫ w, Complex.exp (((∑ i : Fin m, ∑ j : Fin m, T i j * f w ((i : ℕ), (j : ℕ)) : ℝ) : ℂ) * Complex.I) ∂(μ.prod noiseLaw))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun M ↦ (hem M).aestronglyMeasurable) (integrable_const _)
      (fun M ↦ .of_forall fun w ↦ (Complex.norm_exp_ofReal_mul_I _).le) (hconv.mono fun w hw ↦ ?_)
    have h2 : Tendsto (fun M ↦ ∑ i : Fin m, ∑ j : Fin m, T i j * Y M i j w) atTop (𝓝 (∑ i : Fin m, ∑ j : Fin m, T i j * f w ((i : ℕ), (j : ℕ)))) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ (hw i j).const_mul _
    exact ((by fun_prop : Continuous fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)).tendsto _).comp h2
  refine tendsto_nhds_unique ((hlim m T).congr fun M ↦ ?_) h1
  rw [integral_prod _ ((integrable_const (1 : ℝ)).mono' (hem M).aestronglyMeasurable (.of_forall fun w ↦ (Complex.norm_exp_ofReal_mul_I _).le))]
  refine integral_congr_ae (hμ.mono fun z hz ↦ ?_)
  have h3 := integral_cexp_series T M (noiseCoef z) fun k ↦ √(z.1 k)
  have h4 : (∑' k, ENNReal.ofReal (z.1 k)).toReal = ∑' k, z.1 k := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hz.1 hz.2.1, ENNReal.toReal_ofReal (tsum_nonneg hz.1)]
  have h5 : noiseCoef z ^ 2 = z.2 - (∑' k, ENNReal.ofReal (z.1 k)).toReal := Real.sq_sqrt (by rw [h4]; exact sub_nonneg.2 hz.2.2)
  simp only [h5, Real.sq_sqrt (hz.1 _)] at h3
  exact h3.symm

/-- [kallenberg2021], Theorem 28.19 (i) (Aldous, Kallenberg): a real array on `ℕ²` is separately
rotatable iff, on an extension of the probability space, `X_{ij} = σ ζ_{ij} + ∑_k α_k ξ_{ki} η_{kj}`
almost surely for all `i, j`, for independent G-arrays `ξ, η, ζ` and an independent group of random
variables `σ, α_0, α_1, …` with `∑ α_k² < ∞` almost surely. The series is the limit of its partial
sums. -/
theorem isSeparatelyRotatable_iff_exists_isSeparateGaussianSystem [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) :
    IsSeparatelyRotatable X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → ℝ) (α : ℕ → Ω' → ℝ) (ξ η ζ : ℕ → ℕ → Ω' → ℝ),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsSeparateGaussianSystem σ α ξ η ζ P' ∧
          ∀ i j, ∀ᵐ ω ∂P', Tendsto (fun n ↦ separateGaussianSum σ α ξ η ζ n i j ω) atTop (𝓝 (X i j (π ω))) := by
  constructor
  · intro hrot
    obtain ⟨μ, f, hμp, hμ, hf, hlaw, hconv⟩ := exists_series_law hX hrot
    have hXm : Measurable fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω := measurable_pi_iff.2 fun t ↦ hX _ _
    obtain ⟨Ω', mΩ', P', π, θ, hP', hπ, hπs, hθ, hθid, hθX⟩ := exists_extension_eq_comp (P₀ := μ.prod noiseLaw) (η := id) hXm measurable_id hf
      ⟨hXm.aemeasurable, hf.aemeasurable, hlaw⟩
    have hmap : P'.map θ = μ.prod noiseLaw := by rw [hθid.map_eq, Measure.map_id]
    refine ⟨Ω', mΩ', P', π, _, _, _, _, _, hP', hπ, hπs, isSeparateGaussianSystem_of_map_eq hμ hθ hmap, fun i j ↦ ?_⟩
    have hmp : MeasurePreserving θ P' (μ.prod noiseLaw) := ⟨hθ, hmap⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae hconv, hθX] with ω h1 h2
    have h3 : X i j (π ω) = f (θ ω) (i, j) := congrFun h2 (i, j)
    rw [h3]
    exact h1 i j
  · rintro ⟨Ω', mΩ', P', π, σ, α, ξ, η, ζ, -, hπ, -, hsys, hrep⟩
    exact isSeparatelyRotatable_of_isSeparateGaussianSystem hX hπ hsys hrep

private lemma gaussFactor_transpose {m : ℕ} (T : Fin m → Fin m → ℝ) {x : ℝ} (hx : 0 ≤ x) : gaussFactor (fun i j ↦ T j i) x = gaussFactor T x := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ √x
  have hA : A * A.transpose = (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose * Matrix.diagonal (fun _ ↦ x) * 1 := by
    simp [A, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Real.mul_self_sqrt hx]
  have h : ∀ S : Fin m → Fin m → ℝ, ∫ y, ∫ z, Complex.exp ((bilin S A y z : ℂ) * Complex.I) ∂stdGaussianPi (Fin 1 × Fin m) ∂stdGaussianPi (Fin 1 × Fin m) =
      ((gaussFactor S x : ℝ) : ℂ) := fun S ↦ by
    simpa using integral_cexp_bilin S A 1 (fun _ ↦ x) (by simp) hA
  have hb : ∀ y z : Fin 1 × Fin m → ℝ, bilin (fun i j ↦ T j i) A y z = bilin T A z y := fun y z ↦ by
    simp only [bilin, Finset.univ_unique, Finset.sum_singleton]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hm : Measurable fun z : (Fin 1 × Fin m → ℝ) × (Fin 1 × Fin m → ℝ) ↦ Complex.exp ((bilin T A z.2 z.1 : ℂ) * Complex.I) := by
    unfold bilin
    fun_prop
  have h1 := h fun i j ↦ T j i
  simp only [hb] at h1
  rw [integral_integral_swap ((integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)), h T] at h1
  exact (Complex.ofReal_injective h1).symm

/-- [kallenberg2021], after Theorem 28.19: a separately rotatable array has the same law as the
transposed array. -/
theorem identDistrib_transpose_of_isSeparatelyRotatable [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsSeparatelyRotatable X P) :
    IdentDistrib (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) (fun ω (t : ℕ × ℕ) ↦ X t.2 t.1 ω) P P := by
  have hXm : Measurable fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω := measurable_pi_iff.2 fun t ↦ hX _ _
  have hXm' : Measurable fun ω (t : ℕ × ℕ) ↦ X t.2 t.1 ω := measurable_pi_iff.2 fun t ↦ hX _ _
  refine ⟨hXm.aemeasurable, hXm'.aemeasurable, ?_⟩
  have : IsProbabilityMeasure (P.map fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω (t : ℕ × ℕ) ↦ X t.2 t.1 ω) := (Measure.isProbabilityMeasure_map_iff hXm'.aemeasurable).2 inferInstance
  obtain ⟨L, -, hgood, hlim⟩ := exists_eigenvalues hX hrot
  refine measure_array_ext_of_integral_cexp fun m T' ↦ ?_
  let T : Fin m → Fin m → ℝ := fun i j ↦ T' i j
  simp only [Finset.sum_range, show ∀ i j : Fin m, T' i j = T i j from fun _ _ ↦ rfl]
  rw [integral_map hXm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_map hXm'.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have h1 := hlim m fun i j ↦ T j i
  have h2 : ∀ ω, ∑ i : Fin m, ∑ j : Fin m, T j i * X i j ω = ∑ i : Fin m, ∑ j : Fin m, T i j * X j i ω := fun ω ↦ Finset.sum_comm
  simp only [h2] at h1
  refine tendsto_nhds_unique (hlim m T) (h1.congr fun n ↦ integral_congr_ae ((hgood n).mono fun ω h ↦ ?_))
  simp only [gaussFactor_transpose T (h.2.1 _)]

end Representation

end Kallenberg.Internal.Exchangeability
