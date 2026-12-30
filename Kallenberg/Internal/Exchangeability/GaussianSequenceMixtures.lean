/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Kallenberg.Internal.Brownian.GaussianProcesses
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.DeFinettiRepresentation
public import Kallenberg.Internal.Exchangeability.GaussianDriverChecks
public import Kallenberg.Internal.Exchangeability.DirectingMeasureLaw
public import Kallenberg.Internal.Exchangeability.MixtureMeasurability
public import Kallenberg.Internal.Exchangeability.RotatableFamilyChecks
public import Kallenberg.Internal.Exchangeability.SphericalGaussianLaw
public import Kallenberg.Internal.Exchangeability.RotationMatrixAction

/-! # Rotatable sequences in `ℝᵈ` are Gaussian mixtures

Steps for [kallenberg2021], Proposition 27.15, in the case (i) of sequences.

A sequence `σ ζ_n`, with `σ` independent of the standard Gaussian sequence `ζ`, is rotatable, since
the orthogonal matrices act on the indices and `σ` on the coordinates. Conversely a rotatable
sequence is directed by a random measure `η`, whose linear images are centered Gaussian laws by
Schoenberg's theorem. Hence `η = N(0, A)`, where `A` is the matrix of the second moments of `η`, and
the representation with `σ = √A` is transferred to an extension of the probability space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

namespace Kallenberg.Internal.Exchangeability

/-! ### Gaussian mixtures are rotatable -/

section Backward

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- An orthogonal matrix acting on the indices preserves the sum of the inner products. -/
private lemma sum_inner_orthogonal {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x y : Fin n → F) :
    ∑ i, ⟪∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • x j, ∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • y j⟫ = ∑ j, ⟪x j, y j⟫ := by
  have hU : ∀ j j', ∑ i, (U : Matrix (Fin n) (Fin n) ℝ) i j * (U : Matrix (Fin n) (Fin n) ℝ) i j' = if j = j' then 1 else 0 := by
    intro j j'
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U.2) j) j'
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, Matrix.transpose_apply, star_trivial] using h
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rw [Finset.sum_eq_single j]
  · have h := hU j j
    rw [ite_eq_left rfl] at h
    simp only [h, one_mul]
  · intro j' _ hj'
    have h := hU j j'
    rw [ite_eq_right hj'.symm] at h
    simp only [h, zero_mul]
  · simp

/-- `n` independent standard Gaussian vectors of `ℝᵈ` form a standard Gaussian vector of the Hilbert
sum `(ℝᵈ)ⁿ`. -/
private lemma pi_stdGaussian_map_toLp (n d : ℕ) :
    (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).map (WithLp.toLp 2) =
      stdGaussian (PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_pi, charFun_stdGaussian, ← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2]
  simp only [charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

/-- The action of an orthogonal matrix on the indices, as a linear map of the Hilbert sum `(ℝᵈ)ⁿ`.
-/
private noncomputable def rotationLinearMap {n d : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d) where
  toFun w := WithLp.toLp 2 fun i ↦ ∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • w j
  map_add' x y := PiLp.ext fun i ↦ by
    simp only [PiLp.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c x := PiLp.ext fun i ↦ by
    simp only [PiLp.smul_apply, Finset.smul_sum, RingHom.id_apply, smul_comm c]

private lemma inner_rotationLinearMap {n d : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (x y : PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) : ⟪rotationLinearMap U x, rotationLinearMap U y⟫ = ⟪x, y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact sum_inner_orthogonal U (fun j ↦ x j) fun j ↦ y j

/-- The action of an orthogonal matrix on the indices, as an isometry of the Hilbert sum `(ℝᵈ)ⁿ`. -/
private noncomputable def rotationIsometry {n d : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d) :=
  ((rotationLinearMap U).isometryOfInner (inner_rotationLinearMap U)).toLinearIsometryEquiv rfl

/-- The action of a matrix on the indices of a finite family of vectors is measurable. -/
private lemma measurable_rotation {n d : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun (z : Fin n → EuclideanSpace ℝ (Fin d)) i ↦ ∑ j, U i j • z j :=
  measurable_pi_iff.2 fun i ↦ Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).const_smul (U i j)

/-- The law of `n` independent standard Gaussian vectors of `ℝᵈ` is invariant under the orthogonal
matrices acting on the indices. -/
private lemma pi_stdGaussian_map_orthogonal {n d : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z i ↦ ∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • z j) =
      Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have h := (Kallenberg.Internal.Brownian.isSphericallySymmetric_stdGaussian_and_dirac_iff
    (E := PiLp 2 fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))).1 (rotationIsometry U)
  refine (MeasurableEquiv.toLp 2 (Fin n → EuclideanSpace ℝ (Fin d))).map_measurableEquiv_injective ?_
  rw [← pi_stdGaussian_map_toLp n d, Measure.map_map (rotationIsometry U).continuous.measurable (WithLp.measurable_toLp _ _)] at h
  rw [Measure.map_map (MeasurableEquiv.measurable _) (measurable_rotation _)]
  exact h

/-- A finite family of distinct terms of a standard Gaussian sequence has the law of independent
standard Gaussian vectors, also after a rotation of the indices. -/
private lemma identDistrib_rotation_of_isStandardGaussianSequence {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hζ : IsStandardGaussianSequence ζ P) {n : ℕ} (k : Fin n ↪ ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    IdentDistrib (fun ω i ↦ ∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • ζ (k j) ω) (fun ω i ↦ ζ (k i) ω) P P := by
  have hP : IsProbabilityMeasure P := hζ.iIndepFun.isProbabilityMeasure
  obtain ⟨hind, hlaw⟩ := isStandardGaussianSequence_iff_stdGaussian.1 hζ
  have hYm : AEMeasurable (fun ω i ↦ ζ (k i) ω) P := aemeasurable_pi_iff.2 fun i ↦ (hlaw (k i)).aemeasurable
  have hYlaw : P.map (fun ω i ↦ ζ (k i) ω) = Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hlaw (k i)).aemeasurable).1 (hind.precomp k.injective)
    simp only [(hlaw _).map_eq] at h
    exact h
  have hR := measurable_rotation (d := d) (U : Matrix (Fin n) (Fin n) ℝ)
  refine ⟨hR.comp_aemeasurable hYm, hYm, ?_⟩
  rw [hYlaw, ← pi_stdGaussian_map_orthogonal U, ← hYlaw, AEMeasurable.map_map_of_aemeasurable hR.aemeasurable hYm]
  rfl

/-- The matrix `σ` is independent of every measurable function of finitely many terms of the
sequence `ζ`. -/
private lemma indepFun_comp_selection {σ : Ω → Matrix (Fin d) (Fin d) ℝ} {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IndepFun σ (fun ω n ↦ ζ n ω) P) {n : ℕ} (k : Fin n → ℕ) {T : Type*} [MeasurableSpace T]
    {f : (Fin n → EuclideanSpace ℝ (Fin d)) → T} (hf : Measurable f) : IndepFun σ (fun ω ↦ f fun i ↦ ζ (k i) ω) P := by
  have hsel : Measurable fun (z : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin n) ↦ z (k i) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
  exact h.comp (φ := id) (ψ := fun z ↦ f fun i ↦ z (k i)) measurable_id (hf.comp hsel)

/-- The law of `(σ ζ_(k i))_i` does not change if the indices of `ζ` are rotated. -/
private lemma identDistrib_toEuclideanLin_rotation {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {σ : Ω → Matrix (Fin d) (Fin d) ℝ} (hζ : IsStandardGaussianSequence ζ P) (hσ : Measurable σ)
    (hind : IndepFun σ (fun ω n ↦ ζ n ω) P) {n : ℕ} (k : Fin n ↪ ℕ) (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    IdentDistrib (fun ω i ↦ Matrix.toEuclideanLin (σ ω) (∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • ζ (k j) ω))
      (fun ω i ↦ Matrix.toEuclideanLin (σ ω) (ζ (k i) ω)) P P := by
  have hP : IsProbabilityMeasure P := hζ.iIndepFun.isProbabilityMeasure
  have hpair := IdentDistrib.prodMk (IdentDistrib.refl (μ := P) hσ.aemeasurable)
    (identDistrib_rotation_of_isStandardGaussianSequence hζ k U)
    (indepFun_comp_selection hind k (measurable_rotation (U : Matrix (Fin n) (Fin n) ℝ)))
    (indepFun_comp_selection hind k measurable_id)
  exact hpair.comp (measurable_toEuclideanLin_pi (Fin n))

/-- Step for [kallenberg2021], Proposition 27.15 (i), sufficiency: a sequence `X_n = σ ζ_n`, for a
random matrix `σ` and a standard Gaussian sequence `ζ` that is independent of `σ`, is rotatable. -/
theorem isRotatable_of_isIndepMatrixTransform_of_isStandardGaussianSequence {X ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {σ : Ω → Matrix (Fin d) (Fin d) ℝ} (hζ : IsStandardGaussianSequence ζ P) (hX : IsIndepMatrixTransform X σ ζ P) :
    IsRotatable X P := by
  intro n k U
  have h := identDistrib_toEuclideanLin_rotation hζ hX.measurable hX.indepFun k U
  have hae : ∀ᵐ ω ∂P, ∀ i, X i ω = Matrix.toEuclideanLin (σ ω) (ζ i ω) := ae_all_iff.2 hX.ae_eq
  have h1 : (fun ω i ↦ Matrix.toEuclideanLin (σ ω) (ζ (k i) ω)) =ᵐ[P] fun ω i ↦ X (k i) ω := by
    filter_upwards [hae] with ω hω
    exact funext fun i ↦ (hω (k i)).symm
  have h2 : (fun ω i ↦ Matrix.toEuclideanLin (σ ω) (∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • ζ (k j) ω)) =ᵐ[P]
      fun ω i ↦ ∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • X (k j) ω := by
    filter_upwards [hae] with ω hω
    funext i
    simp only [map_sum, map_smul, hω]
  exact ⟨h.aemeasurable_fst.congr h2, h.aemeasurable_snd.congr h1,
    (Measure.map_congr h2).symm.trans (h.map_eq.trans (Measure.map_congr h1))⟩

/-- The property of being rotatable depends only on the law of the family. -/
theorem isRotatable_of_identDistrib {ι Ω' E : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E] {X : ι → Ω → E} {Y : ι → Ω' → E}
    (h : IdentDistrib (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P P') (hY : IsRotatable Y P') : IsRotatable X P := by
  intro n k U
  have h1 : Measurable fun (x : ι → E) (i : Fin n) ↦ ∑ j, (U : Matrix (Fin n) (Fin n) ℝ) i j • x (k j) :=
    measurable_pi_iff.2 fun i ↦ Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply (k j)).const_smul _
  have h2 : Measurable fun (x : ι → E) (i : Fin n) ↦ x (k i) := measurable_pi_iff.2 fun i ↦ measurable_pi_apply (k i)
  exact (h.comp h1).trans ((hY n k U).trans (h.comp h2).symm)

/-- If `X ∘ π` is rotatable, for a measure preserving map `π`, then `X` is rotatable. -/
theorem isRotatable_of_isRotatable_comp_measurePreserving {ι Ω' E : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E] {X : ι → Ω → E}
    (hX : ∀ i, Measurable (X i)) {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) (h : IsRotatable (fun i ω ↦ X i (π ω)) P') :
    IsRotatable X P := by
  have hXm : Measurable fun ω i ↦ X i ω := measurable_pi_iff.2 hX
  refine isRotatable_of_identDistrib ⟨hXm.aemeasurable, (hXm.comp hπ.measurable).aemeasurable, ?_⟩ h
  rw [← hπ.map_eq, Measure.map_map hXm hπ.measurable]

end Backward

/-! ### Images of rotatable and of conditionally i.i.d. families -/

section Images

variable {Ω ι : Type*} {𝓖 m : MeasurableSpace Ω} {P : Measure Ω}

/-- The image of a rotatable family under a measurable linear map is rotatable. -/
theorem isRotatable_linearMap_comp {E F : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] [AddCommMonoid F] [Module ℝ F]
    [MeasurableSpace F] {X : ι → Ω → E} (hX : IsRotatable X P) (L : E →ₗ[ℝ] F) (hL : Measurable L) :
    IsRotatable (fun i ω ↦ L (X i ω)) P := by
  intro n k U
  have h := (hX n k U).comp (u := fun (x : Fin n → E) i ↦ L (x i)) (measurable_pi_iff.2 fun i ↦ hL.comp (measurable_pi_apply i))
  simpa only [Function.comp_def, map_sum, map_smul] using h

/-- The image under `f` of a family that is conditionally i.i.d. with the law `η` is conditionally
i.i.d. with the law `η ∘ f⁻¹`. -/
theorem isConditionallyIID_comp {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {X : ι → Ω → S} {η : Ω → Measure S}
    (h : IsConditionallyIID 𝓖 X η P) {f : S → T} (hf : Measurable f) :
    IsConditionallyIID 𝓖 (fun i ω ↦ f (X i ω)) (fun ω ↦ (η ω).map f) P := by
  have hF : Measurable fun (x : ι → S) i ↦ f (x i) := measurable_pi_iff.2 fun i ↦ hf.comp (measurable_pi_apply i)
  refine ⟨h.le, (Measure.measurable_map f hf).comp h.measurable, ?_, hF.comp_aemeasurable h.hasConditionalLaw.aemeasurable,
    fun B hB ↦ ?_⟩
  · filter_upwards [h.ae_isProbabilityMeasure] with ω hω
    infer_instance
  · refine (h.hasConditionalLaw.condExp_eq _ (hF hB)).trans ?_
    filter_upwards [h.ae_isProbabilityMeasure] with ω hω
    rw [← Measure.infinitePi_map_pi (fun _ : ι ↦ η ω) fun _ ↦ hf, map_measureReal_apply hF hB]

/-- The law of large numbers for an integrable function of the terms of an i.i.d. sequence with the
law `μ`, on the space of sequences. -/
theorem ae_tendsto_average_infinitePi {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] {f : S → ℝ}
    (hf : Measurable f) (hint : Integrable f μ) :
    ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ ↦ μ,
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, f (x n)) / (N : ℝ)) atTop (𝓝 (∫ y, f y ∂μ)) := by
  have hev : ∀ i : ℕ, MeasurePreserving (fun x : ℕ → S ↦ x i) (Measure.infinitePi fun _ : ℕ ↦ μ) μ :=
    fun i ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i
  have hmap : ∀ i : ℕ, (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x ↦ f (x i)) = μ.map f := fun i ↦
    (Measure.map_map hf (measurable_pi_apply i)).symm.trans (by rw [(hev i).map_eq])
  have h := strong_law_ae_real (μ := Measure.infinitePi fun _ : ℕ ↦ μ) (fun (i : ℕ) (x : ℕ → S) ↦ f (x i))
    ((hev 0).integrable_comp_of_integrable hint)
    (fun i j hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ f) fun _ ↦ hf).indepFun hij)
    (fun i ↦ ⟨(hf.comp (measurable_pi_apply i)).aemeasurable, (hf.comp (measurable_pi_apply 0)).aemeasurable, by rw [hmap, hmap]⟩)
  have hE : ∫ x : ℕ → S, f (x 0) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) = ∫ y, f y ∂μ := by
    rw [← (hev 0).map_eq, integral_map (hev 0).aemeasurable (by rw [(hev 0).map_eq]; exact hf.aestronglyMeasurable), (hev 0).map_eq]
  rw [hE] at h
  exact h

end Images

/-! ### Measures whose linear images are centered Gaussian laws -/

section SecondMoments

variable {d : ℕ}

/-- The matrix `∫ x xᵀ dμ` of the second moments of a measure on `ℝᵈ`, meant for `μ` of mass at most
`1` (it is `0` otherwise). -/
noncomputable def secondMomentMatrix (μ : Measure (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  open Classical in Matrix.of fun k l ↦ ∫ x, x k * x l ∂(if μ Set.univ ≤ 1 then μ else 0)

/-- The entries of the matrix of the second moments of a probability measure. -/
theorem secondMomentMatrix_apply (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (k l : Fin d) :
    secondMomentMatrix μ k l = ∫ x, x k * x l ∂μ := by
  simp [secondMomentMatrix]

/-- The matrix of the second moments is a measurable function of the measure. -/
theorem measurable_secondMomentMatrix : Measurable (secondMomentMatrix (d := d)) := by
  classical
  refine Matrix.measurable_iff.2 fun k l ↦ ?_
  let κ : Kernel (Measure (EuclideanSpace ℝ (Fin d))) (EuclideanSpace ℝ (Fin d)) :=
    ⟨fun μ ↦ if μ Set.univ ≤ 1 then μ else 0,
      Measurable.ite (measurableSet_le (Measure.measurable_coe MeasurableSet.univ) measurable_const) measurable_id measurable_const⟩
  have hf : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x k * x l := by fun_prop
  exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

/-- A function whose law is a centered Gaussian law is square integrable. -/
private lemma memLp_two_of_map_eq_gaussianReal {S : Type*} [MeasurableSpace S] {μ : Measure S} {f : S → ℝ} (hf : Measurable f) {v : ℝ≥0}
    (h : μ.map f = gaussianReal 0 v) : MemLp f 2 μ := by
  have h1 : MemLp id 2 (μ.map f) := by
    rw [h]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable).1 h1

/-- The second moment of a function whose law is `N(0, v)` is `v`. -/
private lemma integral_sq_of_map_eq_gaussianReal {S : Type*} [MeasurableSpace S] {μ : Measure S} {f : S → ℝ} (hf : Measurable f) {v : ℝ≥0}
    (h : μ.map f = gaussianReal 0 v) : ∫ x, f x ^ 2 ∂μ = v := by
  have h1 : ∫ x, f x ^ 2 ∂μ = ∫ y, y ^ 2 ∂μ.map f :=
    (integral_map (f := fun y : ℝ ↦ y ^ 2) hf.aemeasurable (by fun_prop)).symm
  have h2 := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h2
  rw [h1, h]
  simpa using h2

/-- The quadratic form of the matrix of the second moments. -/
private lemma dotProduct_secondMomentMatrix {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : ∀ k, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) 2 μ) (u : Fin d → ℝ) :
    dotProduct u ((secondMomentMatrix μ).mulVec u) = ∫ x, ⟪x, WithLp.toLp 2 u⟫ ^ 2 ∂μ := by
  have hint : ∀ k l, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ u k * (x k * x l * u l)) μ := fun k l ↦
    (((hμ k).integrable_mul (hμ l)).mul_const (u l)).const_mul (u k)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d), ⟪x, WithLp.toLp 2 u⟫ ^ 2 = ∑ k, ∑ l, u k * (x k * x l * u l) := fun x ↦ by
    rw [real_inner_eq_sum_coord, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [hpt]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hint k l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, integral_mul_const, secondMomentMatrix_apply]

/-- The Cramér–Wold device for centered Gaussian laws: if the images of a probability measure `μ` on
`ℝᵈ` under the coordinates, and under the inner products with the vectors of a dense family, are
centered Gaussian laws, then `μ = N(0, A)`, with `A = ∫ x xᵀ dμ`. -/
theorem posSemidef_and_eq_multivariateGaussian_of_denseRange {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {κ : Type*} {q : κ → EuclideanSpace ℝ (Fin d)} (hq : DenseRange q)
    (hμq : ∀ i, ∃ v : ℝ≥0, μ.map (fun x ↦ ⟪q i, x⟫) = gaussianReal 0 v)
    (hμ : ∀ k, ∃ v : ℝ≥0, μ.map (fun x ↦ x k) = gaussianReal 0 v) :
    (secondMomentMatrix μ).PosSemidef ∧ μ = multivariateGaussian 0 (secondMomentMatrix μ) := by
  have hLp : ∀ k, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) 2 μ := fun k ↦
    memLp_two_of_map_eq_gaussianReal (by fun_prop) (hμ k).choose_spec
  have hpos : (secondMomentMatrix μ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun k l ↦ ?_) fun u ↦ ?_
    · rw [star_trivial, secondMomentMatrix_apply, secondMomentMatrix_apply]
      simp only [mul_comm]
    · rw [star_trivial, dotProduct_secondMomentMatrix hLp]
      exact integral_nonneg fun x ↦ sq_nonneg _
  refine ⟨hpos, Measure.ext_of_charFun (hq.equalizer continuous_charFun continuous_charFun (funext fun i ↦ ?_))⟩
  obtain ⟨v, hv⟩ := hμq i
  have h1 := integral_sq_of_map_eq_gaussianReal (by fun_prop) hv
  have h2 := dotProduct_secondMomentMatrix hLp (q i).ofLp
  simp only [WithLp.toLp_ofLp, fun x ↦ real_inner_comm (q i) x] at h2
  have h3 := charFun_map_eq_charFun_map_inner_one (μ := μ) (Y := id) aemeasurable_id (q i)
  simp only [Measure.map_id, id_eq, fun x ↦ real_inner_comm (q i) x] at h3
  rw [Function.comp_apply, Function.comp_apply, h3, hv, charFun_gaussianReal, charFun_multivariateGaussian hpos, h2, h1]
  simp

end SecondMoments

/-! ### The joint law of the matrix and the sequence -/

section JointLaw

variable {Ω : Type*} {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- The centered Gaussian law `N(0, S)` is the image of the standard Gaussian law under the root of
`S`. -/
private lemma multivariateGaussian_zero_eq_map (S : Matrix (Fin d) (Fin d) ℝ) :
    multivariateGaussian 0 S = (stdGaussian (EuclideanSpace ℝ (Fin d))).map (Matrix.toEuclideanLin (posSemidefSqrt d S)) := by
  rw [multivariateGaussian]
  congr 1
  funext x
  rw [zero_add]
  rfl

/-- The infinite power of `N(0, S)` is an image of the infinite power of the standard Gaussian law.
-/
private lemma infinitePi_multivariateGaussian_eq_map (S : Matrix (Fin d) (Fin d) ℝ) :
    (Measure.infinitePi fun _ : ℕ ↦ multivariateGaussian 0 S) =
      (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).map
        fun z n ↦ Matrix.toEuclideanLin (posSemidefSqrt d S) (z n) := by
  rw [multivariateGaussian_zero_eq_map]
  exact (Measure.infinitePi_map_pi _ fun _ ↦ (LinearMap.continuous_of_finiteDimensional _).measurable).symm

/-- The model `(A, (√A z_n)_n)` of a Gaussian mixture is a measurable function on `Ω × (ℝᵈ)^∞`. -/
private lemma measurable_gaussianModel {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable[m] A) :
    Measurable fun p : Ω × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      (A p.1, fun n ↦ Matrix.toEuclideanLin (posSemidefSqrt d (A p.1)) (p.2 n)) :=
  (hA.comp measurable_fst).prodMk (measurable_pi_iff.2 fun n ↦
    measurable_toEuclideanLin_comp (M := fun p : Ω × (ℕ → EuclideanSpace ℝ (Fin d)) ↦ posSemidefSqrt d (A p.1))
      (z := fun p ↦ p.2 n) ((measurable_posSemidefSqrt d).comp (hA.comp measurable_fst))
      ((measurable_pi_apply n).comp measurable_snd))

/-- If `X` is conditionally i.i.d. `N(0, A)` given a σ-field for which `A` is measurable, then
`(A, X)` has the law of `(A, (√A ζ_n)_n)`, for a standard Gaussian sequence `ζ` independent of `A`.
-/
theorem map_prodMk_eq_of_isConditionallyIID_multivariateGaussian [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable[𝓖] A)
    (h : IsConditionallyIID 𝓖 X (fun ω ↦ multivariateGaussian 0 (A ω)) P) :
    P.map (fun ω ↦ (A ω, fun n ↦ X n ω)) = (P.prod (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).map
      fun p ↦ (A p.1, fun n ↦ Matrix.toEuclideanLin (posSemidefSqrt d (A p.1)) (p.2 n)) := by
  have hAm : Measurable[m] A := hA.mono h.le le_rfl
  have hX := h.hasConditionalLaw.aemeasurable
  have hΨ := measurable_gaussianModel hAm
  have hν : Measurable[𝓖] fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ multivariateGaussian 0 (A ω) :=
    measurable_infinitePi_const.comp h.measurable
  have hν1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ multivariateGaussian 0 (A ω)) :=
    .of_forall fun ω ↦ inferInstance
  refine Measure.ext_prod fun {C B} hC hB ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hAm.aemeasurable.prodMk hX) (hC.prod hB), Measure.map_apply hΨ (hC.prod hB),
    Measure.prod_apply (hΨ (hC.prod hB))]
  refine ((hasConditionalLaw_iff_measure_inter_eq h.le hX hν hν1).1 h.hasConditionalLaw B hB (A ⁻¹' C) (hA hC)).trans ?_
  rw [← lintegral_indicator (hAm hC)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : A ω ∈ C
  · have hS : Measurable fun (z : ℕ → EuclideanSpace ℝ (Fin d)) n ↦ Matrix.toEuclideanLin (posSemidefSqrt d (A ω)) (z n) :=
      measurable_pi_iff.2 fun n ↦ (LinearMap.continuous_of_finiteDimensional _).measurable.comp (measurable_pi_apply n)
    rw [Set.indicator_of_mem (show ω ∈ A ⁻¹' C from hω), infinitePi_multivariateGaussian_eq_map, Measure.map_apply hS hB]
    congr 1
    ext z
    simp [hω]
  · rw [Set.indicator_of_notMem (show ω ∉ A ⁻¹' C from hω)]
    have hE : Prod.mk ω ⁻¹' ((fun p : Ω × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        (A p.1, fun n ↦ Matrix.toEuclideanLin (posSemidefSqrt d (A p.1)) (p.2 n))) ⁻¹' C ×ˢ B) = ∅ := by
      ext z
      simp [hω]
    rw [hE, measure_empty]

end JointLaw

/-! ### Rotatable sequences are conditionally i.i.d. Gaussian -/

section Forward

variable {Ω : Type*} {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- Step for [kallenberg2021], Proposition 27.15 (i), necessity: if the sequence `X` in `ℝᵈ` is
rotatable and conditionally i.i.d. with the law `η`, given any σ-field, then almost surely
`η = N(0, A)`, where `A` is the matrix of the second moments of `η`. -/
theorem ae_posSemidef_and_eq_multivariateGaussian_of_isRotatable {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hrot : IsRotatable X P) (h : IsConditionallyIID 𝓖 X η P) :
    ∀ᵐ ω ∂P, (secondMomentMatrix (η ω)).PosSemidef ∧ η ω = multivariateGaussian 0 (secondMomentMatrix (η ω)) := by
  have hL : ∀ L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ, ∀ᵐ ω ∂P, ∃ v : ℝ≥0, (η ω).map L = gaussianReal 0 v := fun L ↦ by
    have hLm : Measurable L := (LinearMap.continuous_of_finiteDimensional L).measurable
    filter_upwards [ae_eq_gaussianReal_lintegral_sq_of_isRotatable (isRotatable_linearMap_comp hrot L hLm)
      (isConditionallyIID_comp h hLm)] with ω hω
    exact ⟨_, hω⟩
  have h1 : ∀ᵐ ω ∂P, ∀ i : ℕ, ∃ v : ℝ≥0,
      (η ω).map (fun x ↦ ⟪TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) i, x⟫) = gaussianReal 0 v :=
    ae_all_iff.2 fun i ↦ hL (innerₛₗ ℝ (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d)) i))
  have h2 : ∀ᵐ ω ∂P, ∀ k : Fin d, ∃ v : ℝ≥0, (η ω).map (fun x ↦ x k) = gaussianReal 0 v :=
    ae_all_iff.2 fun k ↦ hL (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap
  filter_upwards [h1, h2, h.ae_isProbabilityMeasure] with ω w1 w2 w3
  exact posSemidef_and_eq_multivariateGaussian_of_denseRange (TopologicalSpace.denseRange_denseSeq _) w1 w2

/-- The law of large numbers for the products of the coordinates of a sequence that is conditionally
i.i.d. with a square integrable law `η`: the empirical averages of `X_n X_nᵀ` converge almost surely
to the matrix of the second moments of `η`. -/
theorem ae_tendsto_average_mul_of_isConditionallyIID {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))} (h : IsConditionallyIID 𝓖 X η P)
    (hη : ∀ᵐ ω ∂P, ∀ k, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) 2 (η ω)) :
    ∀ᵐ ω ∂P, ∀ k l, Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, X n ω k * X n ω l) / (N : ℝ)) atTop
      (𝓝 (secondMomentMatrix (η ω) k l)) := by
  refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun l ↦ ?_
  have hD : MeasurableSet {p : Measure (EuclideanSpace ℝ (Fin d)) × (ℕ → EuclideanSpace ℝ (Fin d)) |
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, p.2 n k * p.2 n l) / (N : ℝ) - secondMomentMatrix p.1 k l) atTop (𝓝 0)} := by
    refine measurableSet_tendsto _ fun N ↦ ?_
    have h1 : Measurable fun p : Measure (EuclideanSpace ℝ (Fin d)) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦ secondMomentMatrix p.1 k l :=
      (measurable_secondMomentMatrix.comp measurable_fst).eval_matrix
    have h2 : Measurable fun x : ℕ → EuclideanSpace ℝ (Fin d) ↦ (∑ n ∈ Finset.range N, x n k * x n l) / (N : ℝ) := by fun_prop
    exact (h2.comp measurable_snd).sub h1
  have h1 := ae_prodMk_mem_of_isConditionallyIID h hD ?_
  · filter_upwards [h1] with ω hω
    exact tendsto_sub_nhds_zero_iff.1 hω
  · filter_upwards [hη, h.ae_isProbabilityMeasure] with ω w1 w2
    have h3 := ae_tendsto_average_infinitePi (η ω) (f := fun x ↦ x k * x l) (by fun_prop) ((w1 k).integrable_mul (w1 l))
    filter_upwards [h3] with x hx
    refine tendsto_sub_nhds_zero_iff.2 ?_
    rw [secondMomentMatrix_apply]
    exact hx

/-- Step for [kallenberg2021], Proposition 27.15 (i), necessity, on the given space: a rotatable
sequence `X` in `ℝᵈ` is conditionally i.i.d. `N(0, A)` given a random matrix `A`, almost surely
positive semidefinite, which is almost surely the limit of the empirical averages of `X_n X_nᵀ`. -/
theorem exists_isConditionallyIID_multivariateGaussian_of_isRotatable {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n, Measurable[m] (X n)) (hrot : IsRotatable X P) :
    ∃ A : Ω → Matrix (Fin d) (Fin d) ℝ, Measurable[m] A ∧ (∀ᵐ ω ∂P, (A ω).PosSemidef) ∧
      (∀ᵐ ω ∂P, ∀ k l, Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, X n ω k * X n ω l) / (N : ℝ)) atTop (𝓝 (A ω k l))) ∧
      IsConditionallyIID (MeasurableSpace.comap A inferInstance) X (fun ω ↦ multivariateGaussian 0 (A ω)) P := by
  obtain ⟨η, hη⟩ := exists_isIIDDirectedBy_of_isContractable hX (isContractable_of_isExchangeable (isExchangeable_of_isRotatable hX hrot))
  have hG := ae_posSemidef_and_eq_multivariateGaussian_of_isRotatable hrot hη
  have hAη : Measurable[MeasurableSpace.comap η inferInstance] fun ω ↦ secondMomentMatrix (η ω) :=
    measurable_secondMomentMatrix.comp (comap_measurable η)
  have hN : Measurable fun S : Matrix (Fin d) (Fin d) ℝ ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S :=
    measurable_multivariateGaussian.comp (measurable_const.prodMk measurable_id)
  have h1 : IsConditionallyIID (MeasurableSpace.comap η inferInstance) X
      (fun ω ↦ multivariateGaussian 0 (secondMomentMatrix (η ω))) P := by
    refine ⟨hη.le, hN.comp hAη, .of_forall fun ω ↦ inferInstance, hη.hasConditionalLaw.aemeasurable, fun B hB ↦ ?_⟩
    refine (hη.hasConditionalLaw.condExp_eq B hB).trans ?_
    filter_upwards [hG] with ω hω
    exact congrArg (fun μ ↦ (Measure.infinitePi fun _ : ℕ ↦ μ).real B) hω.2
  refine ⟨fun ω ↦ secondMomentMatrix (η ω), hAη.mono hη.le le_rfl, hG.mono fun ω hω ↦ hω.1, ?_,
    isConditionallyIID_of_le_of_measurable h1 hAη.comap_le (hN.comp (comap_measurable _))⟩
  refine ae_tendsto_average_mul_of_isConditionallyIID hη ?_
  filter_upwards [hG] with ω hω k
  rw [hω.2]
  exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' IsGaussian.memLp_two_id

end Forward

/-! ### The representation on an extension -/

section Representation

/-- A sequence of random vectors whose law is the infinite power of the standard Gaussian law is a
standard Gaussian sequence. -/
theorem isStandardGaussianSequence_of_map_eq_infinitePi {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : ∀ n, Measurable (ζ n))
    (h : P.map (fun ω n ↦ ζ n ω) = Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) :
    IsStandardGaussianSequence ζ P := by
  have hlaw : ∀ n, P.map (ζ n) = stdGaussian (EuclideanSpace ℝ (Fin d)) := fun n ↦ by
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) n, ← h,
      Measure.map_map (measurable_pi_apply n) (measurable_pi_iff.2 hζ)]
    rfl
  refine isStandardGaussianSequence_iff_stdGaussian.2 ⟨?_, fun n ↦ ⟨(hζ n).aemeasurable, hlaw n⟩⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hζ, h]
  simp only [hlaw]

/-- Step for [kallenberg2021], Proposition 27.15 (i), necessity: a rotatable sequence in `ℝᵈ` is of
the form `σ ζ_n` on some extension of the probability space, with a standard Gaussian sequence `ζ`
independent of the random matrix `σ`. -/
theorem exists_isIndepMatrixTransform_of_isRotatable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, Measurable (X n)) (hrot : IsRotatable X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ)
      (ζ : ℕ → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsStandardGaussianSequence ζ P' ∧ IsIndepMatrixTransform (fun n ω ↦ X n (π ω)) σ ζ P' := by
  obtain ⟨A, hA, -, -, h⟩ := exists_isConditionallyIID_multivariateGaussian_of_isRotatable hX hrot
  have hSB : StandardBorelSpace (Matrix (Fin d) (Fin d) ℝ) := inferInstanceAs (StandardBorelSpace (Fin d → Fin d → ℝ))
  have hσ : Measurable fun ω ↦ posSemidefSqrt d (A ω) := (measurable_posSemidefSqrt d).comp hA
  let Q : Measure (ℕ → EuclideanSpace ℝ (Fin d)) := Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  let V₀ : Ω × (ℕ → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ (posSemidefSqrt d (A p.1), p.2)
  have hV₀ : Measurable V₀ := (hσ.comp measurable_fst).prodMk measurable_snd
  let Φ : ℕ → Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun n v ↦ Matrix.toEuclideanLin v.1 (v.2 n)
  have hΦ : ∀ n, Measurable (Φ n) := fun n ↦
    measurable_toEuclideanLin_comp (M := fun v : Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) ↦ v.1) (z := fun v ↦ v.2 n)
      measurable_fst ((measurable_pi_apply n).comp measurable_snd)
  have hXm : Measurable fun ω n ↦ X n ω := measurable_pi_iff.2 hX
  have hident : IdentDistrib (fun ω n ↦ X (id n) ω) (fun ω n ↦ Φ (id n) (V₀ ω)) P (P.prod Q) := by
    refine ⟨hXm.aemeasurable, (measurable_pi_iff.2 fun n ↦ (hΦ n).comp hV₀).aemeasurable, ?_⟩
    have h1 := congrArg (Measure.map Prod.snd) (map_prodMk_eq_of_isConditionallyIID_multivariateGaussian (comap_measurable A) h)
    rw [Measure.map_map measurable_snd (hA.prodMk hXm), Measure.map_map measurable_snd (measurable_gaussianModel hA)] at h1
    exact h1
  have hconst : ∀ {α : Type u} {_ : MeasurableSpace α} (μ : Measure α) (f : α → EuclideanSpace ℝ (Fin d)),
      TendstoInMeasure μ (fun _ : ℕ ↦ f) atTop f := fun μ f ε hε ↦ by
    simp [hε.not_ge]
  obtain ⟨Ω', mΩ', P', π, V', hP', hπ, hsurj, hV', hlaw, heq⟩ := exists_extension_eq_comp_of_tendstoInMeasure (P₀ := P.prod Q) hX hV₀ hΦ hident
    fun t ↦ ⟨fun _ ↦ t, hconst P _, hconst (P.prod Q) _⟩
  have hsnd : P'.map (fun ω ↦ (V' ω).2) = Q := by
    have h1 := (hlaw.comp measurable_snd).map_eq
    refine h1.trans ?_
    change (P.prod Q).map Prod.snd = Q
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hind₀ : IndepFun (fun p ↦ (V₀ p).1) (fun p ↦ (V₀ p).2) (P.prod Q) := indepFun_prod hσ measurable_id
  refine ⟨Ω', mΩ', P', π, fun ω ↦ (V' ω).1, fun n ω ↦ (V' ω).2 n, hP', hπ, hsurj, ?_, ?_⟩
  · exact isStandardGaussianSequence_of_map_eq_infinitePi (fun n ↦ (measurable_pi_apply n).comp (measurable_snd.comp hV')) hsnd
  · exact ⟨measurable_fst.comp hV', indepFun_of_identDistrib_pair hind₀ hlaw.symm, heq⟩

/-- [kallenberg2021], Proposition 27.15 (i): an infinite sequence of random vectors in `ℝᵈ` is
rotatable iff on some extension of the probability space `ξ_n = σ ζ_n` almost surely, for a random
`d × d` matrix `σ` and a sequence `ζ` of vectors with independent `N(0, 1)` coordinates, independent
of `σ`. -/
theorem isRotatable_iff_exists_isIndepMatrixTransform_isStandardGaussianSequence {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    [IsProbabilityMeasure P] {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, Measurable (X n)) :
    IsRotatable X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ)
        (ζ : ℕ → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
          IsStandardGaussianSequence ζ P' ∧ IsIndepMatrixTransform (fun n ω ↦ X n (π ω)) σ ζ P' := by
  refine ⟨exists_isIndepMatrixTransform_of_isRotatable hX, ?_⟩
  rintro ⟨Ω', mΩ', P', π, σ, ζ, -, hπ, -, hζ, hσ⟩
  exact isRotatable_of_isRotatable_comp_measurePreserving hX hπ
    (isRotatable_of_isIndepMatrixTransform_of_isStandardGaussianSequence hζ hσ)

end Representation

end Kallenberg.Internal.Exchangeability
