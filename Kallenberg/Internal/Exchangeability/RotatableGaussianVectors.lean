/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.StrongLaw

/-! # Standard Gaussian vectors, their rotations and their Gram matrices

The standard Gaussian laws `stdGaussianPi` and `stdGaussianInfinitePi` on finite and infinite
products, their characteristic functions, their invariance under rotations, the law of large numbers
for the Gram matrices of independent standard Gaussian vectors, and the identification of the law of
an array by its characteristic functions on the finite squares. Used for the Gaussian
representations of rotatable arrays ([kallenberg2021], Theorem 28.19). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

/-- The standard Gaussian law on `ℝ^κ`. -/
noncomputable abbrev stdGaussianPi (κ : Type*) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ gaussianReal 0 1

/-- The standard Gaussian law on `ℝ^ι`, for an arbitrary index set. -/
noncomputable abbrev stdGaussianInfinitePi (ι : Type*) : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1

/-- The characteristic function of the standard Gaussian law on `ℝ^κ`. -/
lemma integral_cexp_stdGaussianPi {κ : Type*} [Fintype κ] (c : κ → ℝ) :
    ∫ x, Complex.exp (((∑ k, c k * x k : ℝ) : ℂ) * Complex.I) ∂stdGaussianPi κ = ((Real.exp (-(∑ k, c k ^ 2) / 2) : ℝ) : ℂ) := by
  have h1 : ∀ x : κ → ℝ, Complex.exp (((∑ k, c k * x k : ℝ) : ℂ) * Complex.I) =
      ∏ k, Complex.exp ((c k : ℂ) * (x k : ℂ) * Complex.I) := fun x ↦ by
    rw [← Complex.exp_sum, ← Finset.sum_mul]
    push_cast
    rfl
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod (fun k (y : ℝ) ↦ Complex.exp ((c k : ℂ) * (y : ℂ) * Complex.I))]
  have h2 : ∀ k, ∫ y, Complex.exp ((c k : ℂ) * (y : ℂ) * Complex.I) ∂gaussianReal 0 1 = Complex.exp (-(c k : ℂ) ^ 2 / 2) := fun k ↦ by
    have := charFun_gaussianReal (μ := 0) (v := 1) (c k)
    rw [charFun_apply_real] at this
    rw [this]
    congr 1
    push_cast
    ring
  simp_rw [h2]
  rw [← Complex.exp_sum]
  push_cast
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- Two finite measures on `ℝ^κ` with the same characteristic function are equal. -/
lemma measure_pi_ext_of_integral_cexp {κ : Type*} [Fintype κ] {μ ν : Measure (κ → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c : κ → ℝ, ∫ x, Complex.exp (((∑ k, c k * x k : ℝ) : ℂ) * Complex.I) ∂μ =
      ∫ x, Complex.exp (((∑ k, c k * x k : ℝ) : ℂ) * Complex.I) ∂ν) : μ = ν := by
  rw [← (MeasurableEquiv.toLp 2 (κ → ℝ)).map_measurableEquiv_injective.eq_iff]
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, charFun_apply, integral_map_equiv, integral_map_equiv]
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.inner_apply, mul_comm] using h fun k ↦ t k

/-- A finite subfamily of a family of independent standard Gaussian variables is a standard Gaussian
vector. -/
lemma stdGaussianInfinitePi_map_comp {κ ι : Type*} [Fintype κ] {p : κ → ι} (hp : Function.Injective p) :
    (stdGaussianInfinitePi ι).map (fun x k ↦ x (p k)) = stdGaussianPi κ := by
  have h := (iIndepFun_infinitePi (P := fun _ : ι ↦ gaussianReal 0 1) (X := fun _ x ↦ x) fun _ ↦ measurable_id).precomp hp
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply _).aemeasurable)] at h
  rw [h]
  simp only [Measure.infinitePi_map_eval]

/-- The integral of a function of finitely many coordinates under `stdGaussianInfinitePi`. -/
lemma integral_stdGaussianInfinitePi_comp {κ ι : Type*} [Fintype κ] {p : κ → ι} (hp : Function.Injective p) {G : (κ → ℝ) → ℂ}
    (hG : Measurable G) : ∫ x, G (fun k ↦ x (p k)) ∂stdGaussianInfinitePi ι = ∫ v, G v ∂stdGaussianPi κ := by
  have hm : Measurable fun (x : ι → ℝ) (k : κ) ↦ x (p k) := by fun_prop
  have h := integral_map (μ := stdGaussianInfinitePi ι) hm.aemeasurable (f := G) hG.aestronglyMeasurable
  rw [stdGaussianInfinitePi_map_comp hp] at h
  exact h.symm

/-- The coordinates are a standard Gaussian family under `stdGaussianInfinitePi`. -/
lemma isStandardGaussianFamily_stdGaussianInfinitePi (ι : Type*) : IsStandardGaussianFamily (fun (t : ι) (x : ι → ℝ) ↦ x t) (stdGaussianInfinitePi ι) where
  measurable t := measurable_pi_apply t
  hasLaw t := (measurePreserving_eval_infinitePi (fun _ : ι ↦ gaussianReal 0 1) t).hasLaw
  iIndepFun := iIndepFun_infinitePi (P := fun _ : ι ↦ gaussianReal 0 1) (X := fun _ x ↦ x) fun _ ↦ measurable_id

/-- The standard Gaussian law on `ℝ^κ` is invariant under the orthogonal matrices. -/
lemma stdGaussianPi_map_orthogonal {κ : Type*} [Fintype κ] [DecidableEq κ] (V : Matrix κ κ ℝ) (hV : V * V.transpose = 1) :
    (stdGaussianPi κ).map (fun x k ↦ ∑ l, V k l * x l) = stdGaussianPi κ := by
  have hm : Measurable fun (x : κ → ℝ) (k : κ) ↦ ∑ l, V k l * x l := by fun_prop
  refine measure_pi_ext_of_integral_cexp fun c ↦ ?_
  rw [integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have h1 : ∀ x : κ → ℝ, ∑ k, c k * ∑ l, V k l * x l = ∑ l, (∑ k, V k l * c k) * x l := by
    intro x
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [h1]
  rw [integral_cexp_stdGaussianPi, integral_cexp_stdGaussianPi]
  congr 4
  have hV' : ∀ k k', ∑ l, V k l * V k' l = if k = k' then 1 else 0 := fun k k' ↦ by
    have := congrFun (congrFun hV k) k'
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using this
  calc ∑ l, (∑ k, V k l * c k) ^ 2 = ∑ l, ∑ k, ∑ k', (V k l * V k' l) * (c k * c k') := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
    _ = ∑ k, ∑ k', (∑ l, V k l * V k' l) * (c k * c k') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = _ := by simp [hV', sq]

/-- The law of a standard Gaussian matrix is invariant under a rotation of the rows. -/
lemma stdGaussianPi_map_rotate {n : ℕ} {τ : Type*} [Fintype τ] (V : Matrix (Fin n) (Fin n) ℝ) (hV : V * V.transpose = 1) :
    (stdGaussianPi (Fin n × τ)).map (fun x (t : Fin n × τ) ↦ ∑ l, V t.1 l * x (l, t.2)) = stdGaussianPi (Fin n × τ) := by
  classical
  let V' : Matrix (Fin n × τ) (Fin n × τ) ℝ := Matrix.kroneckerMap (· * ·) V (1 : Matrix τ τ ℝ)
  have hV' : V' * V'.transpose = 1 := by
    have h1 : V'.transpose = Matrix.kroneckerMap (· * ·) V.transpose (1 : Matrix τ τ ℝ) := by
      rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
    rw [h1]
    have h2 := Matrix.mul_kronecker_mul V V.transpose (1 : Matrix τ τ ℝ) (1 : Matrix τ τ ℝ)
    rw [hV, Matrix.one_mul, Matrix.one_kronecker_one] at h2
    exact h2.symm
  refine Eq.trans ?_ (stdGaussianPi_map_orthogonal V' hV')
  congr 1
  funext x t
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [V', Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The strong law of large numbers for the Gram matrices of a sequence of independent standard
Gaussian vectors. -/
theorem ae_tendsto_gram (κ : Type*) [Countable κ] [DecidableEq κ] :
    ∀ᵐ x ∂stdGaussianInfinitePi (ℕ × κ), ∀ i i' : κ,
      Tendsto (fun n : ℕ ↦ (∑ a ∈ Finset.range n, x (a, i) * x (a, i')) / (n : ℝ)) atTop (𝓝 (if i = i' then 1 else 0)) := by
  refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun i' ↦ ?_
  set Γ : Measure (ℕ × κ → ℝ) := stdGaussianInfinitePi (ℕ × κ)
  have hind : iIndepFun (fun (t : ℕ × κ) (x : ℕ × κ → ℝ) ↦ x t) Γ := (isStandardGaussianFamily_stdGaussianInfinitePi (ℕ × κ)).iIndepFun
  have hmp : ∀ t : ℕ × κ, MeasurePreserving (fun x : ℕ × κ → ℝ ↦ x t) Γ (gaussianReal 0 1) := fun t ↦ measurePreserving_eval_infinitePi _ t
  have hL2 : ∀ t : ℕ × κ, MemLp (fun x : ℕ × κ → ℝ ↦ x t) 2 Γ := fun t ↦
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).comp_measurePreserving (hmp t)
  have hrow : ∀ a : ℕ, Γ.map (fun x (j : ({i, i'} : Finset κ)) ↦ x (a, (j : κ))) = stdGaussianPi ({i, i'} : Finset κ) := fun a ↦
    stdGaussianInfinitePi_map_comp (p := fun j : ({i, i'} : Finset κ) ↦ (a, (j : κ))) fun j j' h ↦ Subtype.ext (Prod.ext_iff.1 h).2
  have hlaw := strong_law_ae_real (μ := Γ) (fun a x ↦ x (a, i) * x (a, i')) ((hL2 (0, i)).integrable_mul (hL2 (0, i')))
    (fun a b hab ↦ by
      have h := hind.indepFun_prodMk_prodMk (fun t ↦ measurable_pi_apply t) (a, i) (a, i') (b, i) (b, i')
        (by simp [hab]) (by simp [hab]) (by simp [hab]) (by simp [hab])
      exact h.comp (measurable_fst.mul measurable_snd) (measurable_fst.mul measurable_snd))
    (fun a ↦ by
      have h : IdentDistrib (fun (x : ℕ × κ → ℝ) (j : ({i, i'} : Finset κ)) ↦ x (a, (j : κ))) (fun x j ↦ x (0, (j : κ))) Γ Γ :=
        ⟨Measurable.aemeasurable (by fun_prop), Measurable.aemeasurable (by fun_prop), (hrow a).trans (hrow 0).symm⟩
      have hu : Measurable fun y : ({i, i'} : Finset κ) → ℝ ↦ y ⟨i, by simp⟩ * y ⟨i', by simp⟩ :=
        (measurable_pi_apply _).mul (measurable_pi_apply _)
      exact h.comp hu)
  have hmean : ∫ x, x (0, i) * x (0, i') ∂Γ = if i = i' then 1 else 0 := by
    split_ifs with h
    · subst h
      have h1 := (hmp (0, i)).hasLaw.variance_eq
      have h2 : ∫ x, x (0, i) ∂Γ = 0 := by rw [(hmp (0, i)).hasLaw.integral_eq, integral_id_gaussianReal]
      rw [variance_id_gaussianReal, variance_of_integral_eq_zero (measurable_pi_apply _).aemeasurable h2] at h1
      simpa [sq] using h1
    · have h1 : IndepFun (fun x : ℕ × κ → ℝ ↦ x (0, i)) (fun x ↦ x (0, i')) Γ := hind.indepFun (by simp [h])
      have h2 := h1.integral_mul_eq_mul_integral (measurable_pi_apply _).aestronglyMeasurable
        (measurable_pi_apply _).aestronglyMeasurable
      have h3 : ∫ x, x (0, i) ∂Γ = 0 := by rw [(hmp (0, i)).hasLaw.integral_eq, integral_id_gaussianReal]
      rw [h3, zero_mul] at h2
      exact h2
  rwa [hmean] at hlaw

/-- An `m × n` matrix, `m ≤ n`, is the product of a square matrix and of a matrix with orthonormal
rows. -/
lemma exists_mul_orthonormal {m n : ℕ} (hmn : m ≤ n) (g : Fin m → Fin n → ℝ) :
    ∃ (S : Fin m → Fin m → ℝ) (O : Matrix (Fin m) (Fin n) ℝ), O * O.transpose = 1 ∧ ∀ i a, g i a = ∑ p, S i p * O p a := by
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ if h : (i : ℕ) < m then WithLp.toLp 2 (g ⟨i, h⟩) else 0
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℝ) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n) |>.trans (Fintype.card_fin n).symm) f
  refine ⟨fun i p ↦ inner ℝ (b (Fin.castLE hmn p)) (f (Fin.castLE hmn i)), Matrix.of fun p a ↦ b (Fin.castLE hmn p) a, ?_, fun i a ↦ ?_⟩
  · ext i j
    have := orthonormal_iff_ite.1 b.orthonormal (Fin.castLE hmn j) (Fin.castLE hmn i)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, this, Fin.castLE_inj, eq_comm]
  · have h1 : f (Fin.castLE hmn i) a = g i a := by simp [f]
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v a) (b.sum_repr (f (Fin.castLE hmn i)))
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply] at h2
    rw [← h1, ← h2]
    refine (Fintype.sum_of_injective (Fin.castLE hmn) (Fin.castLE_injective hmn) _ _ (fun j hj ↦ ?_) fun p ↦ rfl).symm
    have hj' : m ≤ (j : ℕ) := by
      by_contra h
      exact hj ⟨⟨j, not_le.1 h⟩, rfl⟩
    have : Fin.castLE hmn i < j := Fin.lt_def.2 (lt_of_lt_of_le i.2 hj')
    rw [InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular _ f this, zero_mul]

/-- A continuous function on the pairs of square matrices, constant on the pairs of orthogonal
matrices, converges along the sequences with Gram matrices tending to the identity. -/
lemma tendsto_of_tendsto_gram {m : ℕ} {Φ : (Fin m → Fin m → ℝ) × (Fin m → Fin m → ℝ) → ℂ} (hΦ : Continuous Φ) {c : ℂ}
    (hc : ∀ S S' : Fin m → Fin m → ℝ, (∀ i i', ∑ p, S i p * S i' p = if i = i' then 1 else 0) →
      (∀ i i', ∑ p, S' i p * S' i' p = if i = i' then 1 else 0) → Φ (S, S') = c)
    {S S' : ℕ → Fin m → Fin m → ℝ} (hS : ∀ i i', Tendsto (fun n ↦ ∑ p, S n i p * S n i' p) atTop (𝓝 (if i = i' then 1 else 0)))
    (hS' : ∀ i i', Tendsto (fun n ↦ ∑ p, S' n i p * S' n i' p) atTop (𝓝 (if i = i' then 1 else 0))) :
    Tendsto (fun n ↦ Φ (S n, S' n)) atTop (𝓝 c) := by
  have hbdd : ∀ S : ℕ → Fin m → Fin m → ℝ, (∀ i i', Tendsto (fun n ↦ ∑ p, S n i p * S n i' p) atTop (𝓝 (if i = i' then 1 else 0))) →
      ∃ K : Set (Fin m → Fin m → ℝ), IsCompact K ∧ ∀ n, S n ∈ K := by
    intro S hS
    choose R hR using fun i ↦ (hS i i).bddAbove_range
    refine ⟨Set.pi Set.univ fun i ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-(R i + 1)) (R i + 1),
      isCompact_univ_pi fun i ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc, fun n i _ p _ ↦ ?_⟩
    have h1 : S n i p * S n i p ≤ R i :=
      (Finset.single_le_sum (f := fun p ↦ S n i p * S n i p) (fun p _ ↦ mul_self_nonneg _) (Finset.mem_univ p)).trans (hR i ⟨n, rfl⟩)
    exact ⟨by nlinarith [sq_nonneg (S n i p + 1)], by nlinarith [sq_nonneg (S n i p - 1)]⟩
  obtain ⟨K, hK, hSK⟩ := hbdd S hS
  obtain ⟨K', hK', hSK'⟩ := hbdd S' hS'
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨⟨L, L'⟩, -, φ, hφ, hL⟩ := (hK.prod hK').tendsto_subseq (x := fun n ↦ (S (ns n), S' (ns n))) fun n ↦ ⟨hSK _, hSK' _⟩
  refine ⟨φ, ?_⟩
  have hsub := hns.comp hφ.tendsto_atTop
  have hL1 : Tendsto (fun n ↦ S (ns (φ n))) atTop (𝓝 L) := (continuous_fst.tendsto _).comp hL
  have hL2 : Tendsto (fun n ↦ S' (ns (φ n))) atTop (𝓝 L') := (continuous_snd.tendsto _).comp hL
  have hlim : ∀ (S : ℕ → Fin m → Fin m → ℝ) (L : Fin m → Fin m → ℝ), Tendsto (fun n ↦ S (ns (φ n))) atTop (𝓝 L) →
      (∀ i i', Tendsto (fun n ↦ ∑ p, S n i p * S n i' p) atTop (𝓝 (if i = i' then 1 else 0))) →
      ∀ i i', ∑ p, L i p * L i' p = if i = i' then 1 else 0 := fun S L hL hS i i' ↦ by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun p _ ↦ ?_) ((hS i i').comp hsub)
    exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hL i) p).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hL i') p)
  rw [← hc L L' (hlim S L hL1 hS) (hlim S' L' hL2 hS')]
  exact (hΦ.tendsto _).comp hL

/-- Two laws of arrays with the same characteristic functions on the finite squares are equal. -/
lemma measure_array_ext_of_integral_cexp {μ ν : Measure (ℕ × ℕ → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (m : ℕ) (T : ℕ → ℕ → ℝ), ∫ x, Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * x (i, j) : ℝ) : ℂ) * Complex.I) ∂μ =
      ∫ x, Complex.exp (((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, T i j * x (i, j) : ℝ) : ℂ) * Complex.I) ∂ν) : μ = ν := by
  have hsq : ∀ m : ℕ, μ.map (fun x (t : Fin m × Fin m) ↦ x ((t.1 : ℕ), (t.2 : ℕ))) = ν.map (fun x (t : Fin m × Fin m) ↦ x ((t.1 : ℕ), (t.2 : ℕ))) := by
    intro m
    have hm : Measurable fun (x : ℕ × ℕ → ℝ) (t : Fin m × Fin m) ↦ x ((t.1 : ℕ), (t.2 : ℕ)) := by fun_prop
    refine measure_pi_ext_of_integral_cexp fun c ↦ ?_
    rw [integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    have h1 := h m fun i j ↦ if hij : i < m ∧ j < m then c (⟨i, hij.1⟩, ⟨j, hij.2⟩) else 0
    simpa only [Fintype.sum_prod_type, Finset.sum_range, Fin.is_lt, and_self, dite_true, Fin.eta] using h1
  have hν : IsProjectiveLimit ν fun I : Finset (ℕ × ℕ) ↦ μ.map I.restrict := by
    intro I
    let m := I.sup (fun t ↦ max t.1 t.2) + 1
    have hI : ∀ t ∈ I, t.1 < m ∧ t.2 < m := fun t ht ↦ by
      have := Finset.le_sup (f := fun t : ℕ × ℕ ↦ max t.1 t.2) ht
      simp only [m]
      omega
    let r : (Fin m × Fin m → ℝ) → I → ℝ := fun y t ↦ y (⟨t.1.1, (hI t.1 t.2).1⟩, ⟨t.1.2, (hI t.1 t.2).2⟩)
    have hr : Measurable r := by fun_prop
    have hm : Measurable fun (x : ℕ × ℕ → ℝ) (t : Fin m × Fin m) ↦ x ((t.1 : ℕ), (t.2 : ℕ)) := by fun_prop
    have e : (I.restrict : (ℕ × ℕ → ℝ) → I → ℝ) = r ∘ fun x (t : Fin m × Fin m) ↦ x ((t.1 : ℕ), (t.2 : ℕ)) := rfl
    change ν.map I.restrict = μ.map I.restrict
    rw [e, ← Measure.map_map hr hm, ← Measure.map_map hr hm, hsq m]
  have : ∀ I : Finset (ℕ × ℕ), IsFiniteMeasure (μ.map I.restrict) := fun I ↦ inferInstance
  exact IsProjectiveLimit.unique (P := fun I : Finset (ℕ × ℕ) ↦ μ.map I.restrict) (fun I ↦ rfl) hν

end Kallenberg.Internal.Exchangeability
