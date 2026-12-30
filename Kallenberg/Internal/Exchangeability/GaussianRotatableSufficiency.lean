/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.GaussianRotationSymmetry
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Probability.IdentDistribIndep

/-! # Auxiliary results: Gaussian series define rotatable arrays

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RotatableArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.Exchangeability

/-! ### Limits of functionals of a Gaussian family -/

/-- Let `Y ∘ π` be the almost sure limit of functionals `S n (c, γ ∘ p)` of coefficients `c` and of
a standard Gaussian family `γ`, independent of `c`, read along an injection `p`. If the continuous
map `T` acts on the functionals `S n` as the replacement of `γ ∘ p` by an orthonormal mixing of `γ`,
then `T Y` has the law of `Y`. -/
theorem identDistrib_comp_of_tendsto_of_isStandardGaussianFamily {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {Ω' : Type w}
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {ι κ τ C : Type*}
    [DecidableEq κ] [Fintype τ] [MeasurableSpace C] {γ : ι → Ω' → ℝ} (hγ : IsStandardGaussianFamily γ P') {c : Ω' → C} (hc : Measurable c)
    (hind : IndepFun c (fun ω i ↦ γ i ω) P') {p : κ → ι} (hp : Function.Injective p) {a : κ → ι →₀ ℝ}
    (horth : ∀ k l, (a k).sum (fun i x ↦ x * a l i) = if k = l then 1 else 0) {S : ℕ → C × (κ → ℝ) → τ → ℝ} (hS : ∀ n, Measurable (S n))
    {T : (τ → ℝ) → τ → ℝ} (hT : Continuous T)
    (hTS : ∀ n z (x : ι → ℝ), T (S n (z, fun k ↦ x (p k))) = S n (z, fun k ↦ (a k).sum fun i y ↦ y * x i))
    {Y : Ω → τ → ℝ} (hY : Measurable Y) (hlim : ∀ᵐ ω ∂P', Tendsto (fun n ↦ S n (c ω, fun k ↦ γ (p k) ω)) atTop (𝓝 (Y (π ω)))) :
    IdentDistrib (fun ω ↦ T (Y ω)) Y P P := by
  have hprob : IsProbabilityMeasure P' := hγ.iIndepFun.isProbabilityMeasure
  let L : C × (κ → ℝ) → τ → ℝ := fun x ↦ limUnder atTop fun n ↦ S n x
  have hL : Measurable L := (StronglyMeasurable.limUnder fun n ↦ (hS n).stronglyMeasurable).measurable
  have hγp : IsStandardGaussianFamily (fun k ↦ γ (p k)) P' :=
    ⟨fun k ↦ hγ.measurable _, fun k ↦ hγ.hasLaw _, hγ.iIndepFun.precomp hp⟩
  have hγa := isStandardGaussianFamily_sum_mul hγ horth
  have hmixm : Measurable fun (x : ι → ℝ) k ↦ (a k).sum fun i y ↦ y * x i :=
    measurable_pi_iff.2 fun k ↦ Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _
  have hresm : Measurable fun (x : ι → ℝ) k ↦ x (p k) := measurable_pi_iff.2 fun k ↦ measurable_pi_apply _
  have hlaw : IdentDistrib (fun ω ↦ (c ω, fun k ↦ (a k).sum fun i y ↦ y * γ i ω)) (fun ω ↦ (c ω, fun k ↦ γ (p k) ω)) P' P' :=
    (IdentDistrib.refl hc.aemeasurable).prodMk (identDistrib_of_isStandardGaussianFamily hγa hγp)
      (hind.comp measurable_id hmixm) (hind.comp measurable_id hresm)
  have h1 : ∀ᵐ ω ∂P', L (c ω, fun k ↦ γ (p k) ω) = Y (π ω) := hlim.mono fun ω h ↦ h.limUnder_eq
  have h2 : ∀ᵐ ω ∂P', L (c ω, fun k ↦ (a k).sum fun i y ↦ y * γ i ω) = T (Y (π ω)) := by
    filter_upwards [hlim] with ω h
    refine Tendsto.limUnder_eq ?_
    simpa only [Function.comp_def, hTS _ _ fun i ↦ γ i ω] using (hT.tendsto _).comp h
  have hTY : Measurable fun ω ↦ T (Y ω) := hT.measurable.comp hY
  refine ⟨hTY.aemeasurable, hY.aemeasurable, ?_⟩
  rw [← hπ.map_eq, Measure.map_map hTY hπ.measurable, Measure.map_map hY hπ.measurable]
  exact (Measure.map_congr h2).symm.trans ((hlaw.comp hL).map_eq.trans (Measure.map_congr h1))

/-! ### Algebra of the rotations -/

section Rotate

variable {n n' : ℕ}

/-- The array `(U ⊗ V) f`. -/
private def rotate (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n') (Fin n') ℝ) (f : Fin n → Fin n' → ℝ) (i : Fin n) (j : Fin n') : ℝ :=
  ∑ a, ∑ b, U i a * V j b * f a b

variable (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n') (Fin n') ℝ) (i : Fin n) (j : Fin n')

private lemma rotate_add (f g : Fin n → Fin n' → ℝ) :
    rotate U V (fun a b ↦ f a b + g a b) i j = rotate U V f i j + rotate U V g i j := by
  simp only [rotate, mul_add, Finset.sum_add_distrib]

private lemma rotate_sub (f g : Fin n → Fin n' → ℝ) :
    rotate U V (fun a b ↦ f a b - g a b) i j = rotate U V f i j - rotate U V g i j := by
  simp only [rotate, mul_sub, Finset.sum_sub_distrib]

private lemma rotate_const_mul (c : ℝ) (f : Fin n → Fin n' → ℝ) : rotate U V (fun a b ↦ c * f a b) i j = c * rotate U V f i j := by
  simp only [rotate, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma rotate_sum {ι : Type*} (s : Finset ι) (f : ι → Fin n → Fin n' → ℝ) :
    rotate U V (fun a b ↦ ∑ x ∈ s, f x a b) i j = ∑ x ∈ s, rotate U V (f x) i j := by
  simp only [rotate, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ ↦ s) (by simp)]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]

private lemma rotate_mul (u : Fin n → ℝ) (v : Fin n' → ℝ) :
    rotate U V (fun a b ↦ u a * v b) i j = (∑ a, U i a * u a) * ∑ b, V j b * v b := by
  simp only [rotate, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma rotate_swap (f : Fin n → Fin n → ℝ) (i j : Fin n) : rotate U U (fun a b ↦ f b a) i j = rotate U U f j i := by
  simp only [rotate]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_mul_orthogonal (U : Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    ∑ a, (U : Matrix (Fin n) (Fin n) ℝ) i a * (U : Matrix (Fin n) (Fin n) ℝ) j a = if i = j then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 U.2) i) j
  simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using h

private lemma rotate_diag (U : Matrix.orthogonalGroup (Fin n) ℝ) (c : ℝ) (i j : Fin n) :
    rotate (U : Matrix (Fin n) (Fin n) ℝ) U (fun a b ↦ if a = b then c else 0) i j = if i = j then c else 0 := by
  have h : ∀ a, ∑ b, (U : Matrix (Fin n) (Fin n) ℝ) i a * (U : Matrix (Fin n) (Fin n) ℝ) j b * (if a = b then c else 0) =
      (U : Matrix (Fin n) (Fin n) ℝ) i a * (U : Matrix (Fin n) (Fin n) ℝ) j a * c := fun a ↦ by simp
  simp only [rotate, h, ← Finset.sum_mul, sum_mul_orthogonal]
  split_ifs <;> simp

private lemma sum_mul_tensor (U : Matrix.orthogonalGroup (Fin n) ℝ) (V : Matrix.orthogonalGroup (Fin n') ℝ) (s t : Fin n × Fin n') :
    ∑ q : Fin n × Fin n', (U : Matrix (Fin n) (Fin n) ℝ) s.1 q.1 * (V : Matrix (Fin n') (Fin n') ℝ) s.2 q.2 *
      ((U : Matrix (Fin n) (Fin n) ℝ) t.1 q.1 * (V : Matrix (Fin n') (Fin n') ℝ) t.2 q.2) = if s = t then 1 else 0 := by
  have h := rotate_mul (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n') (Fin n') ℝ) s.1 s.2
    ((U : Matrix (Fin n) (Fin n) ℝ) t.1) ((V : Matrix (Fin n') (Fin n') ℝ) t.2)
  rw [Fintype.sum_prod_type]
  refine h.trans ?_
  rw [sum_mul_orthogonal, sum_mul_orthogonal]
  by_cases h1 : s.1 = t.1 <;> by_cases h2 : s.2 = t.2 <;> simp [h1, h2, Prod.ext_iff]

end Rotate

/-! ### Rows of finite support -/

private lemma sum_row {β ι : Type*} [Fintype β] (e : β → ι) (u : β → ℝ) (f : ι → ℝ) :
    (∑ b, Finsupp.single (e b) (u b)).sum (fun i y ↦ y * f i) = ∑ b, u b * f (e b) := by
  rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
  exact Finset.sum_congr rfl fun b _ ↦ Finsupp.sum_single_index (by simp)

private lemma sum_row_row_of_ne {β β' ι : Type*} [Fintype β] [Fintype β'] {e : β → ι} {e' : β' → ι} (h : ∀ b b', e b ≠ e' b') (u : β → ℝ)
    (u' : β' → ℝ) : (∑ b, Finsupp.single (e b) (u b)).sum (fun i y ↦ y * (∑ b, Finsupp.single (e' b) (u' b)) i) = 0 := by
  classical
  rw [sum_row]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  simp [Finsupp.finsetSum_apply, fun b' ↦ (h b b').symm]

private lemma sum_row_row {β ι : Type*} [Fintype β] {e : β → ι} (he : Function.Injective e) (u u' : β → ℝ) :
    (∑ b, Finsupp.single (e b) (u b)).sum (fun i y ↦ y * (∑ b, Finsupp.single (e b) (u' b)) i) = ∑ b, u b * u' b := by
  classical
  rw [sum_row]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, he.eq_iff]

/-! ### Separately rotatable arrays -/

section Rotatable

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

/-- The rows of the mixing of the three Gaussian arrays by `U` and `V`. -/
private noncomputable def separateRow {n n' : ℕ} (k : Fin n → ℕ) (l : Fin n' → ℕ) (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n') (Fin n') ℝ) :
    (ℕ × Fin n) ⊕ (ℕ × Fin n') ⊕ (Fin n × Fin n') → (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) →₀ ℝ :=
  Sum.elim (fun t ↦ ∑ a, Finsupp.single (Sum.inl (t.1, k a)) (U t.2 a))
    (Sum.elim (fun t ↦ ∑ b, Finsupp.single (Sum.inr (Sum.inl (t.1, l b))) (V t.2 b))
      fun t ↦ ∑ q : Fin n × Fin n', Finsupp.single (Sum.inr (Sum.inr (k q.1, l q.2))) (U t.1 q.1 * V t.2 q.2))

private lemma separateRow_orthonormal {n n' : ℕ} (k : Fin n ↪ ℕ) (l : Fin n' ↪ ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (V : Matrix.orthogonalGroup (Fin n') ℝ) (s t : (ℕ × Fin n) ⊕ (ℕ × Fin n') ⊕ (Fin n × Fin n')) :
    (separateRow k l (U : Matrix (Fin n) (Fin n) ℝ) V s).sum (fun i y ↦ y * separateRow k l (U : Matrix (Fin n) (Fin n) ℝ) V t i) =
      if s = t then 1 else 0 := by
  rcases s with ⟨h, i⟩ | ⟨h, i⟩ | s <;> rcases t with ⟨h', j⟩ | ⟨h', j⟩ | t <;> simp only [separateRow, Sum.elim_inl, Sum.elim_inr]
  · by_cases hh : h = h'
    · subst hh
      rw [sum_row_row (fun a b hab ↦ by simpa using hab), sum_mul_orthogonal]
      simp
    · rw [sum_row_row_of_ne (by simp [hh])]
      simp [hh]
  · rw [sum_row_row_of_ne (by simp)]; simp
  · rw [sum_row_row_of_ne (by simp)]; simp
  · rw [sum_row_row_of_ne (by simp)]; simp
  · by_cases hh : h = h'
    · subst hh
      rw [sum_row_row (fun a b hab ↦ by simpa using hab), sum_mul_orthogonal]
      simp
    · rw [sum_row_row_of_ne (by simp [hh])]
      simp [hh]
  · rw [sum_row_row_of_ne (by simp)]; simp
  · rw [sum_row_row_of_ne (by simp)]; simp
  · rw [sum_row_row_of_ne (by simp)]; simp
  · rw [sum_row_row (fun a b hab ↦ by simpa [Prod.ext_iff] using hab), sum_mul_tensor]
    simp

/-- [kallenberg2021], Theorem 28.19 (i), sufficiency: let, on an extension of the probability space,
`X_{ij} = σ ζ_{ij} + ∑_k α_k ξ_{ki} η_{kj}` almost surely for all `i, j`, for independent G-arrays
`ξ, η, ζ` and an independent group of random variables `σ, α_k` with `∑ α_k² < ∞` almost surely.
Then `X` is separately rotatable. The series is the limit of its partial sums. -/
theorem isSeparatelyRotatable_of_isSeparateGaussianSystem (hX : ∀ i j, Measurable (X i j)) {Ω' : Type w} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {σ : Ω' → ℝ} {α : ℕ → Ω' → ℝ} {ξ η ζ : ℕ → ℕ → Ω' → ℝ}
    (h : IsSeparateGaussianSystem σ α ξ η ζ P')
    (hrep : ∀ i j, ∀ᵐ ω ∂P', Tendsto (fun n ↦ separateGaussianSum σ α ξ η ζ n i j ω) atTop (𝓝 (X i j (π ω)))) :
    IsSeparatelyRotatable X P := by
  intro n n' k l U V
  let S : ℕ → (ℝ × (ℕ → ℝ)) × ((ℕ × Fin n) ⊕ (ℕ × Fin n') ⊕ (Fin n × Fin n') → ℝ) → Fin n × Fin n' → ℝ := fun N z t ↦
    z.1.1 * z.2 (Sum.inr (Sum.inr t)) + ∑ r ∈ Finset.range N, z.1.2 r * (z.2 (Sum.inl (r, t.1)) * z.2 (Sum.inr (Sum.inl (r, t.2))))
  let p : (ℕ × Fin n) ⊕ (ℕ × Fin n') ⊕ (Fin n × Fin n') → (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
    Sum.map (Prod.map id k) (Sum.map (Prod.map id l) (Prod.map k l))
  have hp : Function.Injective p :=
    (Function.injective_id.prodMap k.injective).sumMap ((Function.injective_id.prodMap l.injective).sumMap (k.injective.prodMap l.injective))
  have hind : IndepFun (fun ω ↦ (σ ω, fun k ↦ α k ω)) (fun ω i ↦
      Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2) (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2) i ω) P' := by
    have hm : Measurable fun (x : (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ)) ↦ Sum.elim x.1 (Sum.elim x.2.1 x.2.2) := by
      refine measurable_pi_iff.2 ?_
      rintro (t | t | t) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    refine (h.indepFun_coefficients.comp measurable_id hm).congr (.of_forall fun ω ↦ rfl) (.of_forall fun ω ↦ ?_)
    ext (t | t | t) <;> rfl
  refine identDistrib_comp_of_tendsto_of_isStandardGaussianFamily hπ h.isStandardGaussianFamily
    (h.measurable_noise.prodMk (measurable_pi_iff.2 h.measurable_coefficient)) hind hp (separateRow_orthonormal k l U V) (S := S)
    (T := fun f t ↦ ∑ a, ∑ b, (U : Matrix (Fin n) (Fin n) ℝ) t.1 a * (V : Matrix (Fin n') (Fin n') ℝ) t.2 b * f (a, b))
    (Y := fun ω t ↦ X (k t.1) (l t.2) ω) ?_ (by fun_prop) ?_ (measurable_pi_iff.2 fun t ↦ hX _ _) ?_
  · intro N
    simp only [S]
    fun_prop
  · intro N z x
    ext ⟨i, j⟩
    change rotate (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n') (Fin n') ℝ) (fun a b ↦ S N (z, fun s ↦ x (p s)) (a, b)) i j = _
    simp only [S, p, Sum.map_inl, Sum.map_inr, Prod.map_apply, id_eq, rotate_add, rotate_const_mul, rotate_sum, rotate_mul, separateRow,
      Sum.elim_inl, Sum.elim_inr, sum_row]
    simp only [rotate, Fintype.sum_prod_type]
  · filter_upwards [ae_all_iff.2 fun t : Fin n × Fin n' ↦ hrep (k t.1) (l t.2)] with ω hω
    refine tendsto_pi_nhds.2 fun t ↦ ?_
    simpa only [S, p, separateGaussianSum, Sum.map_inl, Sum.map_inr, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq, Sum.elim_inl, Sum.elim_inr,
      mul_assoc] using hω t

/-! ### Jointly rotatable arrays -/

/-- The rows of the mixing of the two Gaussian arrays by `U`. -/
private noncomputable def jointRow {n : ℕ} (k : Fin n → ℕ) (U : Matrix (Fin n) (Fin n) ℝ) :
    (ℕ × Fin n) ⊕ (Fin n × Fin n) → (ℕ × ℕ) ⊕ (ℕ × ℕ) →₀ ℝ :=
  Sum.elim (fun t ↦ ∑ a, Finsupp.single (Sum.inl (t.1, k a)) (U t.2 a))
    fun t ↦ ∑ q : Fin n × Fin n, Finsupp.single (Sum.inr (k q.1, k q.2)) (U t.1 q.1 * U t.2 q.2)

private lemma jointRow_orthonormal {n : ℕ} (k : Fin n ↪ ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ) (s t : (ℕ × Fin n) ⊕ (Fin n × Fin n)) :
    (jointRow k (U : Matrix (Fin n) (Fin n) ℝ) s).sum (fun i y ↦ y * jointRow k (U : Matrix (Fin n) (Fin n) ℝ) t i) =
      if s = t then 1 else 0 := by
  rcases s with ⟨h, i⟩ | s <;> rcases t with ⟨h', j⟩ | t <;> simp only [jointRow, Sum.elim_inl, Sum.elim_inr]
  · by_cases hh : h = h'
    · subst hh
      rw [sum_row_row (fun a b hab ↦ by simpa using hab), sum_mul_orthogonal]
      simp
    · rw [sum_row_row_of_ne (by simp [hh])]
      simp [hh]
  · rw [sum_row_row_of_ne (by simp)]; simp
  · rw [sum_row_row_of_ne (by simp)]; simp
  · rw [sum_row_row (fun a b hab ↦ by simpa [Prod.ext_iff] using hab), sum_mul_tensor]
    simp

/-- [kallenberg2021], Theorem 28.19 (ii), sufficiency: let, on an extension of the probability
space, `X_{ij} = ρ δ_{ij} + σ ζ_{ij} + σ' ζ_{ji} + ∑_{h, k} α_{hk} (ξ_{hi} ξ_{kj} - δ_{ij} δ_{hk})`
almost surely for all `i, j`, for independent G-arrays `ξ, ζ` and an independent group of random
variables `ρ, σ, σ', α_{hk}` with `∑ α_{hk}² < ∞` almost surely. Then `X` is jointly rotatable. The
double series is the limit of its partial sums over the squares `h, k < n`. -/
theorem isJointlyRotatable_of_isJointGaussianSystem (hX : ∀ i j, Measurable (X i j)) {Ω' : Type w} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {ρ σ σ' : Ω' → ℝ} {α : ℕ → ℕ → Ω' → ℝ} {ξ ζ : ℕ → ℕ → Ω' → ℝ}
    (h : IsJointGaussianSystem ρ σ σ' α ξ ζ P')
    (hrep : ∀ i j, ∀ᵐ ω ∂P', Tendsto (fun n ↦ jointGaussianSum ρ σ σ' α ξ ζ n i j ω) atTop (𝓝 (X i j (π ω)))) :
    IsJointlyRotatable X P := by
  intro n k U
  let S : ℕ → (ℝ × ℝ × ℝ × (ℕ × ℕ → ℝ)) × ((ℕ × Fin n) ⊕ (Fin n × Fin n) → ℝ) → Fin n × Fin n → ℝ := fun N z t ↦
    (if t.1 = t.2 then z.1.1 else 0) + z.1.2.1 * z.2 (Sum.inr (t.1, t.2)) + z.1.2.2.1 * z.2 (Sum.inr (t.2, t.1)) +
      ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, z.1.2.2.2 (r, s) *
        (z.2 (Sum.inl (r, t.1)) * z.2 (Sum.inl (s, t.2)) - if t.1 = t.2 then (if r = s then 1 else 0) else 0)
  let p : (ℕ × Fin n) ⊕ (Fin n × Fin n) → (ℕ × ℕ) ⊕ (ℕ × ℕ) := Sum.map (Prod.map id k) (Prod.map k k)
  have hp : Function.Injective p := (Function.injective_id.prodMap k.injective).sumMap (k.injective.prodMap k.injective)
  have hind : IndepFun (fun ω ↦ (ρ ω, σ ω, σ' ω, fun t : ℕ × ℕ ↦ α t.1 t.2 ω)) (fun ω i ↦
      Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2) (fun t : ℕ × ℕ ↦ ζ t.1 t.2) i ω) P' := by
    have hm : Measurable fun (x : (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ)) ↦ Sum.elim x.1 x.2 := by
      refine measurable_pi_iff.2 ?_
      rintro (t | t) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    refine (h.indepFun_coefficients.comp measurable_id hm).congr (.of_forall fun ω ↦ rfl) (.of_forall fun ω ↦ ?_)
    ext (t | t) <;> rfl
  refine identDistrib_comp_of_tendsto_of_isStandardGaussianFamily hπ h.isStandardGaussianFamily
    (h.measurable_diagonal.prodMk (h.measurable_noise.prodMk (h.measurable_noise'.prodMk
      (measurable_pi_iff.2 fun t : ℕ × ℕ ↦ h.measurable_coefficient t.1 t.2)))) hind hp (jointRow_orthonormal k U) (S := S)
    (T := fun f t ↦ ∑ a, ∑ b, (U : Matrix (Fin n) (Fin n) ℝ) t.1 a * (U : Matrix (Fin n) (Fin n) ℝ) t.2 b * f (a, b))
    (Y := fun ω t ↦ X (k t.1) (k t.2) ω) ?_ (by fun_prop) ?_ (measurable_pi_iff.2 fun t ↦ hX _ _) ?_
  · intro N
    refine measurable_pi_iff.2 fun t ↦ ?_
    simp only [S]
    by_cases ht : t.1 = t.2 <;> simp only [ht, ite_true, ite_false] <;> fun_prop
  · intro N z x
    ext ⟨i, j⟩
    change rotate (U : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (fun a b ↦ S N (z, fun s ↦ x (p s)) (a, b)) i j = _
    simp only [S, p, Sum.map_inl, Sum.map_inr, Prod.map_apply, id_eq, rotate_add, rotate_sub, rotate_const_mul, rotate_sum, rotate_mul,
      rotate_diag, rotate_swap (U : Matrix (Fin n) (Fin n) ℝ) fun a b ↦ x (Sum.inr (k a, k b)), jointRow, Sum.elim_inl, Sum.elim_inr, sum_row]
    simp only [rotate, Fintype.sum_prod_type]
  · filter_upwards [ae_all_iff.2 fun t : Fin n × Fin n ↦ hrep (k t.1) (k t.2)] with ω hω
    refine tendsto_pi_nhds.2 fun t ↦ ?_
    simpa only [S, p, jointGaussianSum, Sum.map_inl, Sum.map_inr, Prod.map_apply, id_eq, Sum.elim_inl, Sum.elim_inr, k.injective.eq_iff,
      ite_and] using hω t

end Rotatable

end Kallenberg.Internal.Exchangeability
