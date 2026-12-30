/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Conditioning.ProjectiveLimits
public import Kallenberg.Brownian.PathProperties
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
public import Kallenberg.Semimartingales.LocalCharacteristics
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Auxiliary results: Gaussian law with matrix clock

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`: the
law of a continuous centered Gaussian process in `ℝᵈ` with independent increments, as a kernel
`GaussianPaths.law` from the matrix clocks `c`. For a continuous clock with `c 0 = 0` and positive
semidefinite increments, the law is described by `GaussianPaths.spec`.

The law of the coordinates on a countable dense set of times is a projective limit of multivariate
Gaussian laws. It is measurable in the clock, since this only involves countably many times. Each
coordinate has the law of a Brownian motion with a deterministic clock, so almost every path on the
countable set has a continuous extension, and the law is carried to the continuous paths by a
measurable inverse of the restriction map. The covariance at all times follows by continuity, with
characteristic functions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales.GaussianPaths

/-! ### The covariance matrices are positive semidefinite -/

section Covariance

variable {d : ℕ}

private def quad (c : ℝ≥0 → Fin d → Fin d → ℝ) (t : ℝ≥0) (u v : Fin d → ℝ) : ℝ := ∑ i, ∑ j, u i * v j * c t i j

private lemma quad_add_left (c : ℝ≥0 → Fin d → Fin d → ℝ) (t : ℝ≥0) (u u' v : Fin d → ℝ) :
    quad c t (u + u') v = quad c t u v + quad c t u' v := by
  simp only [quad, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma quad_add_right (c : ℝ≥0 → Fin d → Fin d → ℝ) (t : ℝ≥0) (u v v' : Fin d → ℝ) :
    quad c t u (v + v') = quad c t u v + quad c t u v' := by
  simp only [quad, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private lemma quad_single (c : ℝ≥0 → Fin d → Fin d → ℝ) (t : ℝ≥0) (i j : Fin d) (x y : ℝ) :
    quad c t (Pi.single i x) (Pi.single j y) = x * y * c t i j := by
  unfold quad
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

private lemma quad_symm {c : ℝ≥0 → Fin d → Fin d → ℝ} {t : ℝ≥0} (h : ∀ i j, c t i j = c t j i) (u v : Fin d → ℝ) :
    quad c t u v = quad c t v u := by
  unfold quad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h j i]; ring

private lemma quad_mono {c : ℝ≥0 → Fin d → Fin d → ℝ} {s t : ℝ≥0} (h : (Matrix.of (c t) - Matrix.of (c s)).PosSemidef)
    (u : Fin d → ℝ) : quad c s u u ≤ quad c t u u := by
  have h1 := h.dotProduct_mulVec_nonneg u
  have h2 : star u ⬝ᵥ ((Matrix.of (c t) - Matrix.of (c s)).mulVec u) = quad c t u u - quad c s u u := by
    simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp; ring
  linarith

/-- The hypotheses on the clock, on a set `D` of times. -/
private structure IsClockOn (D : Set ℝ≥0) (c : ℝ≥0 → Fin d → Fin d → ℝ) : Prop where
  zero : c 0 = 0
  mem : 0 ∈ D
  posSemidef : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → (Matrix.of (c t) - Matrix.of (c s)).PosSemidef

private lemma IsClockOn.symm {D : Set ℝ≥0} {c : ℝ≥0 → Fin d → Fin d → ℝ} (hc : IsClockOn D c) {t : ℝ≥0} (ht : t ∈ D) (i j : Fin d) :
    c t i j = c t j i := by
  have h := (hc.posSemidef 0 hc.mem t ht zero_le).isHermitian.apply i j
  simpa [hc.zero] using h.symm

private lemma IsClockOn.sum_nonneg {D : Set ℝ≥0} {c : ℝ≥0 → Fin d → Fin d → ℝ} (hc : IsClockOn D c) {ι : Type*}
    (T : ι → ℝ≥0) (hT : ∀ k, T k ∈ D) (a : ι → Fin d → ℝ) (s : Finset ι) :
    ∀ (b : Fin d → ℝ), ∀ τ ∈ D, (∀ k ∈ s, T k ≤ τ) →
      0 ≤ quad c τ b b + 2 * ∑ k ∈ s, quad c (T k) (a k) b + ∑ k ∈ s, ∑ l ∈ s, quad c (T k ⊓ T l) (a k) (a l) := by
  classical
  induction s using Finset.induction_on_max_value T with
  | empty =>
    intro b τ hτ _
    have h := quad_mono (hc.posSemidef 0 hc.mem τ hτ zero_le) b
    have h0 : quad c 0 b b = 0 := by simp [quad, hc.zero]
    simp; linarith
  | insert m s hm hmax ih =>
    intro b τ hτ hle
    have h1 := ih (b + a m) (T m) (hT m) hmax
    have h2 := quad_mono (hc.posSemidef (T m) (hT m) τ hτ (hle m (by simp))) b
    rw [Finset.sum_insert hm, Finset.sum_insert hm, Finset.sum_insert hm]
    have e1 : ∑ l ∈ s, quad c (T m ⊓ T l) (a m) (a l) = ∑ l ∈ s, quad c (T l) (a l) (a m) :=
      Finset.sum_congr rfl fun l hl ↦ by rw [inf_eq_right.2 (hmax l hl), quad_symm (hc.symm (hT l))]
    have e2 : ∑ k ∈ s, ∑ l ∈ insert m s, quad c (T k ⊓ T l) (a k) (a l) =
        ∑ k ∈ s, quad c (T k) (a k) (a m) + ∑ k ∈ s, ∑ l ∈ s, quad c (T k ⊓ T l) (a k) (a l) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.sum_insert hm, inf_eq_left.2 (hmax k hk)]
    rw [e1, e2, inf_idem]
    simp only [quad_add_left, quad_add_right, Finset.sum_add_distrib] at h1
    have e3 := quad_symm (hc.symm (hT m)) b (a m)
    linarith

/-- The covariance of the coordinates at finitely many times. -/
private def cov (c : ℝ≥0 → Fin d → Fin d → ℝ) (p q : ℝ≥0 × Fin d) : ℝ := c (p.1 ⊓ q.1) p.2 q.2

private lemma IsClockOn.posSemidef_cov {D : Set ℝ≥0} {c : ℝ≥0 → Fin d → Fin d → ℝ} (hc : IsClockOn D c) {ι : Type*} [Fintype ι]
    (f : ι → ℝ≥0 × Fin d) (hf : ∀ k, (f k).1 ∈ D) : (Matrix.of fun k l ↦ cov c (f k) (f l)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext k l
    have h : (f l).1 ⊓ (f k).1 ∈ D := by rcases min_choice (f l).1 (f k).1 with h | h <;> simp [h, hf]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, cov]
    rw [hc.symm h, inf_comm]
  · have h := hc.sum_nonneg (fun k ↦ (f k).1) hf (fun k ↦ Pi.single (f k).2 (x k)) Finset.univ 0
      (Finset.univ.sup fun k ↦ (f k).1) ?_ fun k hk ↦ Finset.le_sup (f := fun k ↦ (f k).1) hk
    · have h0 (t : ℝ≥0) (u : Fin d → ℝ) : quad c t u 0 = 0 := by simp [quad]
      simp only [h0, quad_single, Finset.sum_const_zero, mul_zero, zero_add] at h
      refine h.trans_eq ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, cov, Matrix.of_apply, star_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sup_mem D hc.mem (fun x hx y hy ↦ by rcases max_choice x y with h | h <;> simp [h, hx, hy]) _ _ fun k _ ↦ hf k

end Covariance

/-! ### Centered Gaussian families with a given covariance -/

section Families

variable {Ω K : Type*} {m : MeasurableSpace Ω}

/-- The family `X` is a centered Gaussian process with the covariance `Γ`. -/
private structure IsCentered (X : K → Ω → ℝ) (Γ : K → K → ℝ) (P : Measure Ω) : Prop where
  gauss : IsGaussianProcess X P
  mean : ∀ k, ∫ ω, X k ω ∂P = 0
  cov_eq : ∀ k l, cov[X k, X l; P] = Γ k l

/-- The finite-dimensional law on plain functions. -/
private noncomputable def finLaw (Γ : K → K → ℝ) (I : Finset K) : Measure (I → ℝ) := by
  classical exact (multivariateGaussian 0 (Matrix.of fun k l : I ↦ Γ k l)).map WithLp.ofLp

private instance isProbabilityMeasure_finLaw (Γ : K → K → ℝ) (I : Finset K) : IsProbabilityMeasure (finLaw Γ I) := by
  classical
  unfold finLaw
  infer_instance

private lemma IsCentered.of_hasLaw {X : K → Ω → ℝ} {Γ : K → K → ℝ} {P : Measure Ω}
    (hΓ : ∀ I : Finset K, (Matrix.of fun k l : I ↦ Γ k l).PosSemidef)
    (h : ∀ I : Finset K, HasLaw (fun ω ↦ I.restrict (X · ω)) (finLaw Γ I) P) : IsCentered X Γ P := by
  classical
  have h1 (I : Finset K) : HasLaw (WithLp.ofLp : EuclideanSpace ℝ I → (I → ℝ)) (finLaw Γ I)
      (multivariateGaussian 0 (Matrix.of fun k l : I ↦ Γ k l)) := ⟨by fun_prop, rfl⟩
  have hg (I : Finset K) : IsGaussian (finLaw Γ I) := by
    have h2 : HasGaussianLaw (fun x : EuclideanSpace ℝ I ↦ EuclideanSpace.equiv I ℝ x)
        (multivariateGaussian 0 (Matrix.of fun k l : I ↦ Γ k l)) := IsGaussian.hasGaussianLaw_id.map_equiv_fun _
    exact h2.isGaussian_map
  refine ⟨⟨fun I ↦ (h I).hasGaussianLaw⟩, fun k ↦ ?_, fun k l ↦ ?_⟩
  · have hm : Measurable fun x : ({k} : Finset K) → ℝ ↦ x ⟨k, by simp⟩ := measurable_pi_apply _
    have h2 := (h {k}).integral_comp hm.aestronglyMeasurable
    have h3 := (h1 {k}).integral_comp hm.aestronglyMeasurable
    refine (h2.trans h3.symm).trans ?_
    have h4 := (EuclideanSpace.proj (𝕜 := ℝ) (⟨k, by simp⟩ : ({k} : Finset K)) : EuclideanSpace ℝ ({k} : Finset K) →L[ℝ] ℝ).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian 0 (Matrix.of fun p q : ({k} : Finset K) ↦ Γ p q)))
    rw [integral_id_multivariateGaussian, map_zero] at h4
    exact h4
  · have h2 := (h {k, l}).covariance_fun_comp (f := fun x ↦ x ⟨k, by simp⟩) (g := fun x ↦ x ⟨l, by simp⟩)
      (Measurable.aemeasurable (by fun_prop)) (Measurable.aemeasurable (by fun_prop))
    have h3 := (h1 {k, l}).covariance_fun_comp (f := fun x ↦ x ⟨k, by simp⟩) (g := fun x ↦ x ⟨l, by simp⟩)
      (Measurable.aemeasurable (by fun_prop)) (Measurable.aemeasurable (by fun_prop))
    refine (h2.trans h3.symm).trans ?_
    exact covariance_eval_multivariateGaussian (hΓ {k, l}) _ _

private lemma IsCentered.comp {X : K → Ω → ℝ} {Γ : K → K → ℝ} {P : Measure Ω} (h : IsCentered X Γ P) {J : Type*} (f : J → K) :
    IsCentered (fun j ↦ X (f j)) (fun j j' ↦ Γ (f j) (f j')) P :=
  ⟨h.gauss.comp_right f, fun _ ↦ h.mean _, fun _ _ ↦ h.cov_eq _ _⟩

private lemma IsCentered.hasGaussianLaw {X : K → Ω → ℝ} {Γ : K → K → ℝ} {P : Measure Ω} [Fintype K] (h : IsCentered X Γ P) :
    HasGaussianLaw (fun ω k ↦ X k ω) P := by
  let L : ({k // k ∈ (Finset.univ : Finset K)} → ℝ) →L[ℝ] (K → ℝ) :=
    ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (⟨k, Finset.mem_univ k⟩ : {k // k ∈ (Finset.univ : Finset K)})
  exact (h.gauss.hasGaussianLaw Finset.univ).map L

private lemma IsCentered.charFun_eq {X : K → Ω → ℝ} {Γ : K → K → ℝ} {P : Measure Ω} [Fintype K] (h : IsCentered X Γ P)
    (a : EuclideanSpace ℝ K) :
    charFun (P.map fun ω ↦ WithLp.toLp 2 fun k ↦ X k ω) a = Complex.exp (-((∑ k, ∑ l, a k * a l * Γ k l : ℝ) : ℂ) / 2) := by
  have hP := h.gauss.isProbabilityMeasure
  have hm (k : K) : MemLp (fun ω ↦ a k * X k ω) 2 P := (h.gauss.hasGaussianLaw_eval k).memLp_two.const_mul _
  rw [HasGaussianLaw.charFun_map_eq _ (h.hasGaussianLaw.toLp_pi 2)]
  have e (ω : Ω) : inner ℝ a (WithLp.toLp 2 fun k ↦ X k ω) = ∑ k, a k * X k ω := by
    simp [PiLp.inner_apply, mul_comm]
  simp only [e]
  rw [integral_finsetSum _ fun k _ ↦ (hm k).integrable (by norm_num), variance_fun_sum hm]
  simp only [integral_const_mul, h.mean, covariance_const_mul_left, covariance_const_mul_right, h.cov_eq]
  have e2 : ∑ k, ∑ l, a l * (a k * Γ k l) = ∑ k, ∑ l, a k * a l * Γ k l :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [e2]
  simp [neg_div]

/-- Two centered Gaussian families with the same covariance have the same law. -/
private lemma IsCentered.map_eq {Ω' : Type*} {m' : MeasurableSpace Ω'} {X : K → Ω → ℝ} {Y : K → Ω' → ℝ} {Γ : K → K → ℝ}
    {P : Measure Ω} {Q : Measure Ω'} (hX : IsCentered X Γ P) (hY : IsCentered Y Γ Q) (hXm : ∀ k, Measurable (X k))
    (hYm : ∀ k, Measurable (Y k)) : P.map (fun ω k ↦ X k ω) = Q.map (fun ω k ↦ Y k ω) := by
  have hP := hX.gauss.isProbabilityMeasure
  have hQ := hY.gauss.isProbabilityMeasure
  have hXm' : Measurable fun ω k ↦ X k ω := measurable_pi_iff.2 hXm
  have hYm' : Measurable fun ω k ↦ Y k ω := measurable_pi_iff.2 hYm
  refine IsProjectiveLimit.unique (P := fun I ↦ (Q.map fun ω k ↦ Y k ω).map I.restrict) (fun I ↦ ?_) fun I ↦ rfl
  have hr : Measurable (I.restrict (π := fun _ : K ↦ ℝ)) := Finset.measurable_restrict I
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  beta_reduce
  rw [Measure.map_map hr hXm', Measure.map_map hr hYm', Measure.map_map (by fun_prop) (hr.comp hXm'),
    Measure.map_map (by fun_prop) (hr.comp hYm')]
  apply Measure.ext_of_charFun
  funext a
  exact ((hX.comp fun k : I ↦ k.1).charFun_eq a).trans ((hY.comp fun k : I ↦ k.1).charFun_eq a).symm

private lemma IsCentered.comp_measurable {Ω' : Type*} {m' : MeasurableSpace Ω'} {X : K → Ω → ℝ} {Γ : K → K → ℝ} {Q : Measure Ω'}
    {φ : Ω' → Ω} (hφ : Measurable φ) (hXm : ∀ k, Measurable (X k)) (h : IsCentered X Γ (Q.map φ)) :
    IsCentered (fun k ω ↦ X k (φ ω)) Γ Q := by
  refine ⟨⟨fun I ↦ ?_⟩, fun k ↦ ?_, fun k l ↦ ?_⟩
  · have hm : Measurable fun ω ↦ I.restrict (X · ω) := measurable_pi_iff.2 fun k ↦ hXm k
    refine ⟨(hm.comp hφ).aemeasurable, ?_⟩
    have h1 := (h.gauss.hasGaussianLaw I).isGaussian_map
    rwa [Measure.map_map hm hφ] at h1
  · rw [← h.mean k, integral_map hφ.aemeasurable (hXm k).aestronglyMeasurable]
  · rw [← h.cov_eq k l, covariance_map (hXm k).aestronglyMeasurable (hXm l).aestronglyMeasurable hφ.aemeasurable]
    rfl

private lemma isProjectiveMeasureFamily_finLaw {Γ : K → K → ℝ} (hΓ : ∀ I : Finset K, (Matrix.of fun k l : I ↦ Γ k l).PosSemidef) :
    IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) (finLaw Γ) := by
  classical
  intro I J hJI
  have h := measurePreserving_restrict₂_multivariateGaussian (μ := 0) (hΓ I) hJI
  have h2 : Measurable (Finset.restrict₂ (π := fun _ : K ↦ ℝ) hJI) := Finset.measurable_restrict₂ _
  unfold finLaw
  rw [Measure.map_map h2 (by fun_prop)]
  have e : Finset.restrict₂ (π := fun _ : K ↦ ℝ) hJI ∘ (WithLp.ofLp : EuclideanSpace ℝ I → (I → ℝ)) =
      WithLp.ofLp ∘ EuclideanSpace.restrict₂ hJI := by ext; simp
  rw [e, ← Measure.map_map (by fun_prop) h.measurable, h.map_eq]
  congr 2

/-- A centered Gaussian family that is continuous in the time is determined by its values on a dense
set of times. -/
private lemma IsCentered.extend {d : ℕ} {P : Measure Ω} {X : ℝ≥0 × Fin d → Ω → ℝ} {c : ℝ≥0 → Fin d → Fin d → ℝ} {D : Set ℝ≥0}
    (hD : Dense D) (hcl : IsClockOn Set.univ c) (hc : Continuous c) (hXm : ∀ p, Measurable (X p))
    (hXc : ∀ ω i, Continuous fun t ↦ X (t, i) ω)
    (h : IsCentered (fun p : D × Fin d ↦ X (p.1, p.2)) (fun p q ↦ cov c (p.1, p.2) (q.1, q.2)) P) : IsCentered X (cov c) P := by
  classical
  have hP := h.gauss.isProbabilityMeasure
  have hpos (I : Finset (ℝ≥0 × Fin d)) : (Matrix.of fun k l : I ↦ cov c k l).PosSemidef :=
    hcl.posSemidef_cov (fun k : I ↦ k.1) fun _ ↦ Set.mem_univ _
  refine .of_hasLaw hpos fun I ↦ ?_
  have hm : Measurable fun ω ↦ I.restrict (X · ω) := measurable_pi_iff.2 fun k ↦ hXm k
  refine ⟨hm.aemeasurable, ?_⟩
  choose u huD hu using fun t : ℝ≥0 ↦ mem_closure_iff_seq_limit.1 (hD t)
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  unfold finLaw
  rw [Measure.map_map (by fun_prop) hm, Measure.map_map (by fun_prop) (by fun_prop)]
  have e : ⇑(MeasurableEquiv.toLp 2 (I → ℝ)) ∘ (WithLp.ofLp : EuclideanSpace ℝ I → (I → ℝ)) = id := rfl
  rw [e, Measure.map_id]
  apply Measure.ext_of_charFun
  funext a
  have hmL (Y : I → Ω → ℝ) (hY : ∀ k, Measurable (Y k)) : Measurable fun ω ↦ WithLp.toLp 2 fun k ↦ Y k ω :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 hY)
  have h1 (n : ℕ) := (h.comp fun k : I ↦ ((⟨u k.1.1 n, huD _ n⟩, k.1.2) : D × Fin d)).charFun_eq a
  have hl : Tendsto (fun n ↦ charFun (P.map fun ω ↦ WithLp.toLp 2 fun k : I ↦ X (u k.1.1 n, k.1.2) ω) a) atTop
      (𝓝 (charFun (P.map fun ω ↦ WithLp.toLp 2 fun k : I ↦ X k ω) a)) := by
    simp only [charFun_apply]
    rw [integral_map (hmL _ fun k ↦ hXm k).aemeasurable (by fun_prop)]
    simp_rw [fun n ↦ integral_map (μ := P) (hmL (fun k : I ↦ X (u k.1.1 n, k.1.2)) fun k ↦ hXm _).aemeasurable
      (f := fun x ↦ Complex.exp (inner ℝ x a * Complex.I)) (by fun_prop)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_) (integrable_const _) (fun n ↦ ?_) ?_
    · have h3 := hmL (fun k : I ↦ X (u k.1.1 n, k.1.2)) fun k ↦ hXm _
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · exact ae_of_all _ fun ω ↦ by simp [Complex.norm_exp]
    · refine ae_of_all _ fun ω ↦ ?_
      have h4 : Tendsto (fun n ↦ WithLp.toLp 2 fun k : I ↦ X (u k.1.1 n, k.1.2) ω) atTop (𝓝 (WithLp.toLp 2 fun k : I ↦ X k ω)) :=
        ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun k ↦ ((hXc ω k.1.2).tendsto k.1.1).comp (hu k.1.1))
      have h5 : Continuous fun x : EuclideanSpace ℝ I ↦ Complex.exp (inner ℝ x a * Complex.I) := by fun_prop
      exact (h5.tendsto _).comp h4
  have hr : Tendsto (fun n ↦ Complex.exp (-((∑ k : I, ∑ l : I, a k * a l * cov c (u k.1.1 n, k.1.2) (u l.1.1 n, l.1.2) : ℝ) : ℂ) / 2)) atTop
      (𝓝 (Complex.exp (-((∑ k : I, ∑ l : I, a k * a l * cov c k l : ℝ) : ℂ) / 2))) := by
    have h6 : Tendsto (fun n ↦ (∑ k : I, ∑ l : I, a k * a l * cov c (u k.1.1 n, k.1.2) (u l.1.1 n, l.1.2) : ℝ)) atTop
        (𝓝 (∑ k : I, ∑ l : I, a k * a l * cov c k l)) := by
      refine tendsto_finsetSum _ fun k _ ↦ tendsto_finsetSum _ fun l _ ↦ Tendsto.const_mul _ ?_
      have h7 : Continuous fun t ↦ c t k.1.2 l.1.2 := by fun_prop
      exact (h7.tendsto _).comp ((hu k.1.1).inf_nhds (hu l.1.1))
    have h8 : Continuous fun x : ℝ ↦ Complex.exp (-(x : ℂ) / 2) := by fun_prop
    exact (h8.tendsto _).comp h6
  have h9 := tendsto_nhds_unique hl (hr.congr fun n ↦ (h1 n).symm)
  refine h9.trans (Eq.trans ?_ (charFun_multivariateGaussian (hpos I) a).symm)
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply, inner_zero_right, mul_assoc]
  simp [neg_div, mul_comm, mul_left_comm]

end Families

/-! ### The kernel on a countable dense set of times -/

section Grid

variable {d : ℕ}

private def grid : Set ℝ≥0 := insert 0 (Set.range (TopologicalSpace.denseSeq ℝ≥0))

private lemma countable_grid : grid.Countable := (Set.countable_range _).insert _

private instance countable_coe_grid : Countable grid := countable_grid.to_subtype

private lemma dense_grid : Dense grid := (TopologicalSpace.denseRange_denseSeq ℝ≥0).mono (Set.subset_insert _ _)

private def gridCov (c : ℝ≥0 → Fin d → Fin d → ℝ) (p q : grid × Fin d) : ℝ := cov c (p.1, p.2) (q.1, q.2)

private lemma measurableSet_isClockOn : MeasurableSet {c : ℝ≥0 → Fin d → Fin d → ℝ | IsClockOn grid c} := by
  have e : {c : ℝ≥0 → Fin d → Fin d → ℝ | IsClockOn grid c} = {c | c 0 = 0} ∩
      ⋂ s ∈ grid, ⋂ t ∈ grid, ⋂ (_ : s ≤ t), {c | (Matrix.of (c t) - Matrix.of (c s)).PosSemidef} := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.zero, h.posSemidef⟩, fun h ↦ ⟨h.1, Set.mem_insert _ _, h.2⟩⟩
  rw [e]
  refine (measurable_pi_apply 0 (measurableSet_singleton 0)).inter (.biInter countable_grid fun s _ ↦
    .biInter countable_grid fun t _ ↦ .iInter fun _ ↦ ?_)
  have hm : Measurable fun c : ℝ≥0 → Fin d → Fin d → ℝ ↦ Matrix.of (c t) - Matrix.of (c s) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ by
      simp only [Matrix.sub_apply, Matrix.of_apply]
      fun_prop
  exact hm Matrix.posSemidef_is_closed.measurableSet

private lemma exists_gridKernel (d : ℕ) : ∃ κ : Kernel (ℝ≥0 → Fin d → Fin d → ℝ) (grid × Fin d → ℝ), IsMarkovKernel κ ∧
    ∀ c, IsClockOn grid c → IsCentered (fun k x ↦ x k) (gridCov c) (κ c) := by
  classical
  have hpos {c : ℝ≥0 → Fin d → Fin d → ℝ} (hc : IsClockOn grid c) (I : Finset (grid × Fin d)) :
      (Matrix.of fun k l : I ↦ gridCov c k l).PosSemidef :=
    hc.posSemidef_cov (fun k : I ↦ ((k.1.1 : ℝ≥0), k.1.2)) fun k ↦ k.1.1.2
  have hex (c : ℝ≥0 → Fin d → Fin d → ℝ) : ∃ ρ : Measure (grid × Fin d → ℝ), IsProbabilityMeasure ρ ∧
      (IsClockOn grid c → IsProjectiveLimit ρ (finLaw (gridCov c))) ∧ (¬ IsClockOn grid c → ρ = Measure.dirac 0) := by
    by_cases hc : IsClockOn grid c
    · obtain ⟨ρ, h1, h2⟩ := Kallenberg.exists_isProjectiveLimit (X := fun _ : grid × Fin d ↦ ℝ) (finLaw (gridCov c))
        (isProjectiveMeasureFamily_finLaw (hpos hc))
      exact ⟨ρ, h1, fun _ ↦ h2, fun h ↦ absurd hc h⟩
    · exact ⟨.dirac 0, inferInstance, fun h ↦ absurd h hc, fun _ ↦ rfl⟩
  choose ρ hρ h1 h2 using hex
  have hm : Measurable ρ := by
    refine .measure_of_isPiSystem_of_isProbabilityMeasure (generateFrom_measurableCylinders).symm isPiSystem_measurableCylinders
      fun s hs ↦ ?_
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hs
    have hS' : MeasurableSet ((WithLp.ofLp : EuclideanSpace ℝ I → (I → ℝ)) ⁻¹' S) :=
      (WithLp.measurable_ofLp 2 _) hS
    have e : (fun c ↦ ρ c (cylinder I S)) = fun c ↦ if IsClockOn grid c then
        multivariateGaussian 0 (Matrix.of fun k l : I ↦ gridCov c k l) (WithLp.ofLp ⁻¹' S) else
        Measure.dirac (0 : grid × Fin d → ℝ) (cylinder I S) := by
      funext c
      split_ifs with hc
      · rw [(h1 c hc).measure_cylinder I hS]
        exact Measure.map_apply (by fun_prop) hS
      · rw [h2 c hc]
    rw [e]
    refine Measurable.ite measurableSet_isClockOn ?_ measurable_const
    have h3 : Measurable fun c : ℝ≥0 → Fin d → Fin d → ℝ ↦ (Matrix.of fun k l : I ↦ gridCov c k l) :=
      measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun l ↦ by
        simp only [Matrix.of_apply, gridCov, cov]
        fun_prop
    exact (Measure.measurable_coe hS').comp (measurable_multivariateGaussian.comp (measurable_const.prodMk h3))
  refine ⟨⟨ρ, hm⟩, ⟨hρ⟩, fun c hc ↦ .of_hasLaw (hpos hc) fun I ↦ ⟨?_, h1 c hc I⟩⟩
  exact (Finset.measurable_restrict I).aemeasurable

end Grid

/-! ### Continuous paths -/

section Paths

variable {d : ℕ}

local notation "𝐄" => EuclideanSpace ℝ (Fin d)

private def gridPath (w : C(ℝ≥0, 𝐄)) (k : grid × Fin d) : ℝ := w k.1 k.2

private lemma measurable_coord (p : ℝ≥0 × Fin d) : Measurable fun w : C(ℝ≥0, 𝐄) ↦ w p.1 p.2 := by
  exact (measurable_pi_apply p.2).comp ((WithLp.measurable_ofLp 2 _).comp (ContinuousMap.measurable_eval p.1))

private lemma measurable_gridPath : Measurable (gridPath (d := d)) :=
  measurable_pi_iff.2 fun k ↦ measurable_coord ((k.1 : ℝ≥0), k.2)

private lemma measurableEmbedding_gridPath : MeasurableEmbedding (gridPath (d := d)) := by
  have : StandardBorelSpace C(ℝ≥0, 𝐄) := Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_continuousMap
  refine measurable_gridPath.measurableEmbedding fun w w' h ↦ ?_
  have h1 : (w : ℝ≥0 → 𝐄) = w' := w.continuous.ext_on dense_grid w'.continuous fun t ht ↦ by
    ext i
    exact congrFun h (⟨t, ht⟩, i)
  exact DFunLike.coe_injective h1

private def realPath (w : C(ℝ≥0, ℝ)) (t : grid) : ℝ := w t

private lemma measurableSet_range_realPath : MeasurableSet (Set.range realPath) := by
  have : StandardBorelSpace C(ℝ≥0, ℝ) := Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_continuousMap
  have hm : Measurable realPath := measurable_pi_iff.2 fun t ↦ ContinuousMap.measurable_eval (t : ℝ≥0)
  refine (hm.measurableEmbedding fun w w' h ↦ ?_).measurableSet_range
  have h1 : (w : ℝ≥0 → ℝ) = w' := w.continuous.ext_on dense_grid w'.continuous fun t ht ↦ congrFun h ⟨t, ht⟩
  exact DFunLike.coe_injective h1

/-- A coordinate has the law of a Brownian motion with a deterministic clock, so it has a continuous
extension. -/
private lemma ae_mem_range_realPath {c : ℝ≥0 → Fin d → Fin d → ℝ} (hcl : IsClockOn Set.univ c) (hc : Continuous c)
    {ρ : Measure (grid × Fin d → ℝ)} (h : IsCentered (fun k x ↦ x k) (gridCov c) ρ) (i : Fin d) :
    ∀ᵐ x ∂ρ, (fun t : grid ↦ x (t, i)) ∈ Set.range realPath := by
  obtain ⟨Ω, mΩ, P, B, hP, hBm, hB0, h1, h2, h3, h4⟩ := Kallenberg.exists_brownianMotion
  have hB : IsBrownianReal B P := Kallenberg.isBrownianReal_iff.2 ⟨ae_of_all _ hB0, h1, h2, h3, h4⟩
  have hmono {s t : ℝ≥0} (hst : s ≤ t) : c s i i ≤ c t i i := by
    have h5 := (hcl.posSemidef s trivial t trivial hst).diag_nonneg (i := i)
    simpa using h5
  have hnn (t : ℝ≥0) : 0 ≤ c t i i := by simpa [hcl.zero] using hmono (zero_le (a := t))
  let v : ℝ≥0 → ℝ≥0 := fun t ↦ (c t i i).toNNReal
  have hv : Continuous v := by fun_prop
  have hX : IsCentered (fun (t : grid) (x : grid × Fin d → ℝ) ↦ x (t, i)) (fun s t ↦ gridCov c (s, i) (t, i)) ρ :=
    h.comp fun t : grid ↦ (t, i)
  have hY : IsCentered (fun (t : grid) ω ↦ B (v t) ω) (fun s t ↦ gridCov c (s, i) (t, i)) P := by
    refine ⟨hB.isGaussianProcess.comp_right fun t : grid ↦ v t, fun t ↦ hB.integral_eval _, fun s t ↦ ?_⟩
    rw [hB.covariance_eval]
    simp only [v, gridCov, cov, NNReal.coe_min, Real.coe_toNNReal _ (hnn _)]
    rcases le_total (s : ℝ≥0) t with hst | hst
    · rw [inf_eq_left.2 hst, min_eq_left (hmono hst)]
    · rw [inf_eq_right.2 hst, min_eq_right (hmono hst)]
  have e := hX.map_eq hY (fun t ↦ measurable_pi_apply _) fun t ↦ hBm _
  have hXm : Measurable fun (x : grid × Fin d → ℝ) (t : grid) ↦ x (t, i) := measurable_pi_iff.2 fun t ↦ measurable_pi_apply _
  have hYm : Measurable fun ω (t : grid) ↦ B (v t) ω := measurable_pi_iff.2 fun t ↦ hBm _
  have h6 : ∀ᵐ y ∂P.map (fun ω (t : grid) ↦ B (v t) ω), y ∈ Set.range realPath := by
    refine (ae_map_iff hYm.aemeasurable measurableSet_range_realPath).2 ?_
    filter_upwards [hB.cont] with ω hω
    exact ⟨⟨fun t ↦ B (v t) ω, hω.comp hv⟩, rfl⟩
  rw [← e] at h6
  exact (ae_map_iff hXm.aemeasurable measurableSet_range_realPath).1 h6

private lemma ae_mem_range_gridPath {c : ℝ≥0 → Fin d → Fin d → ℝ} (hcl : IsClockOn Set.univ c) (hc : Continuous c)
    {ρ : Measure (grid × Fin d → ℝ)} (h : IsCentered (fun k x ↦ x k) (gridCov c) ρ) :
    ∀ᵐ x ∂ρ, x ∈ Set.range (gridPath (d := d)) := by
  filter_upwards [ae_all_iff.2 fun i ↦ ae_mem_range_realPath hcl hc h i] with x hx
  choose w hw using hx
  exact ⟨⟨fun t ↦ WithLp.toLp 2 fun i ↦ w i t, by fun_prop⟩, funext fun k ↦ congrFun (hw k.2) k.1⟩

/-- The kernel, with the covariance of the coordinates at all times. -/
private lemma exists_kernel (d : ℕ) : ∃ κ : Kernel (ℝ≥0 → Fin d → Fin d → ℝ) C(ℝ≥0, EuclideanSpace ℝ (Fin d)), IsMarkovKernel κ ∧
    ∀ c, IsClockOn Set.univ c → Continuous c →
      IsCentered (fun (p : ℝ≥0 × Fin d) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w p.1 p.2) (cov c) (κ c) := by
  obtain ⟨κ, hκ, h⟩ := exists_gridKernel d
  obtain ⟨g, hg, hgi⟩ := (measurableEmbedding_gridPath (d := d)).exists_measurable_extend measurable_id fun _ ↦ ⟨0⟩
  refine ⟨κ.map g, Kernel.IsMarkovKernel.map κ hg, fun c hcl hc ↦ ?_⟩
  have h1 := h c ⟨hcl.zero, Set.mem_insert _ _, fun s _ t _ ↦ hcl.posSemidef s trivial t trivial⟩
  have h2 : (κ.map g c).map gridPath = κ c := by
    rw [Kernel.map_apply _ hg, Measure.map_map measurable_gridPath hg]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_mem_range_gridPath hcl hc h1] with x hx
    obtain ⟨w, rfl⟩ := hx
    exact congrArg gridPath (congrFun hgi w)
  rw [← h2] at h1
  refine IsCentered.extend dense_grid hcl hc measurable_coord
    (fun w i ↦ (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp w.continuous)) ?_
  exact h1.comp_measurable measurable_gridPath fun k ↦ measurable_pi_apply k

end Paths

/-! ### The kernel on the continuous paths -/

section Law

/-- The law of a continuous centered Gaussian process in `ℝᵈ` with independent increments, as a
kernel from the matrix clocks: for a continuous clock `c` with `c 0 = 0` and positive semidefinite
increments, the increment from `s` to `t` has the covariance matrix `c t - c s`, see
`GaussianPaths.spec`. The values at the other clocks are not specified. -/
@[no_expose] noncomputable def law (d : ℕ) : Kernel (ℝ≥0 → Fin d → Fin d → ℝ) C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  (exists_kernel d).choose

/-- The kernel `GaussianPaths.law` is a Markov kernel. -/
theorem gaussianPathsMarkov (d : ℕ) : IsMarkovKernel (law d) := (exists_kernel d).choose_spec.1

attribute [local instance] gaussianPathsMarkov

variable {d : ℕ}

private lemma isCentered_law {c : ℝ≥0 → Fin d → Fin d → ℝ} (hcl : IsClockOn Set.univ c) (hc : Continuous c) :
    IsCentered (fun (p : ℝ≥0 × Fin d) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w p.1 p.2) (cov c) (law d c) :=
  (exists_kernel d).choose_spec.2 c hcl hc

private lemma covariance_increment {c : ℝ≥0 → Fin d → Fin d → ℝ} {P : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (h : IsCentered (fun (p : ℝ≥0 × Fin d) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w p.1 p.2) (cov c) P)
    (s t s' t' : ℝ≥0) (i j : Fin d) :
    cov[fun w ↦ w t i - w s i, fun w ↦ w t' j - w s' j; P] =
      c (t ⊓ t') i j - c (t ⊓ s') i j - c (s ⊓ t') i j + c (s ⊓ s') i j := by
  have hP := h.gauss.isProbabilityMeasure
  have hm (p : ℝ≥0 × Fin d) : MemLp (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ w p.1 p.2) 2 P := (h.gauss.hasGaussianLaw_eval p).memLp_two
  rw [covariance_fun_sub_fun_sub (hm (t, i)) (hm (s, i)) (hm (t', j)) (hm (s', j))]
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (h.cov_eq (t, i) (t', j)) (h.cov_eq (t, i) (s', j)))
    (h.cov_eq (s, i) (t', j))) (h.cov_eq (s, i) (s', j))

private lemma isGaussianProcess_eval {c : ℝ≥0 → Fin d → Fin d → ℝ} {P : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (h : IsCentered (fun (p : ℝ≥0 × Fin d) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w p.1 p.2) (cov c) P) :
    IsGaussianProcess (fun t (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w t) P := by
  classical
  refine h.gauss.of_isGaussianProcess fun s ↦ ⟨Finset.univ.image fun i ↦ (s, i), ?_⟩
  let I : Finset (ℝ≥0 × Fin d) := Finset.univ.image fun i ↦ (s, i)
  let L : (I → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (⟨(s, i), by simp [I]⟩ : I)
  exact ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp L, fun w ↦ by ext i; rfl⟩

private lemma hasLaw_increment {c : ℝ≥0 → Fin d → Fin d → ℝ} (hcl : IsClockOn Set.univ c)
    {P : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (h : IsCentered (fun (p : ℝ≥0 × Fin d) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w p.1 p.2) (cov c) P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun w ↦ w t - w s) (multivariateGaussian 0 (Matrix.of (c t) - Matrix.of (c s))) P := by
  have hP := h.gauss.isProbabilityMeasure
  have hZ : IsCentered (fun (i : Fin d) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w t i - w s i) (fun i j ↦ c t i j - c s i j) P := by
    refine ⟨h.gauss.of_isGaussianProcess fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · classical
      exact ⟨{(t, i), (s, i)}, ContinuousLinearMap.proj ⟨(t, i), by simp⟩ - ContinuousLinearMap.proj ⟨(s, i), by simp⟩, fun w ↦ rfl⟩
    · rw [integral_sub (h.gauss.hasGaussianLaw_eval (t, i)).integrable (h.gauss.hasGaussianLaw_eval (s, i)).integrable]
      rw [h.mean (t, i), h.mean (s, i), sub_zero]
    · rw [covariance_increment h, inf_idem, inf_idem, inf_eq_right.2 hst, inf_eq_left.2 hst]
      ring
  have hm : Measurable fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ w t - w s :=
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  refine ⟨hm.aemeasurable, Measure.ext_of_charFun (funext fun a ↦ ?_)⟩
  refine (hZ.charFun_eq a).trans ?_
  rw [charFun_multivariateGaussian (hcl.posSemidef s trivial t trivial hst)]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply, Matrix.sub_apply, inner_zero_right, mul_assoc]
  have e2 : ∑ k, ∑ l, a k * (a l * (c t k l - c s k l)) = ∑ k, ∑ l, a k * ((c t k l - c s k l) * a l) :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [e2]
  simp [neg_div]

private lemma hasIndepIncrements_eval {c : ℝ≥0 → Fin d → Fin d → ℝ} {P : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (h : IsCentered (fun (p : ℝ≥0 × Fin d) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w p.1 p.2) (cov c) P) :
    HasIndepIncrements (fun t (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w t) P := by
  have hP := h.gauss.isProbabilityMeasure
  intro n t ht
  refine (isGaussianProcess_eval h).hasGaussianLaw_increments.iIndepFun_of_covariance_inner fun k l hkl x y ↦ ?_
  have e (z : EuclideanSpace ℝ (Fin d)) (a b : ℝ≥0) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
      inner ℝ z (w a - w b) = ∑ i, z i * (w a i - w b i) := by
    simp [PiLp.inner_apply, mul_comm]
  have hm (z : EuclideanSpace ℝ (Fin d)) (a b : ℝ≥0) (i : Fin d) :
      MemLp (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ z i * (w a i - w b i)) 2 P :=
    ((h.gauss.hasGaussianLaw_eval (a, i)).memLp_two.sub (h.gauss.hasGaussianLaw_eval (b, i)).memLp_two).const_mul _
  simp only [e]
  rw [covariance_fun_sum_fun_sum (fun i ↦ hm x _ _ i) fun j ↦ hm y _ _ j]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_increment h]
  rcases lt_or_gt_of_ne hkl with hlt | hlt
  · have h1 : t k.succ ≤ t l.castSucc := ht (Fin.succ_le_castSucc_iff.2 hlt)
    have h2 : t k.castSucc ≤ t k.succ := ht (Fin.castSucc_le_succ k)
    have h3 : t l.castSucc ≤ t l.succ := ht (Fin.castSucc_le_succ l)
    rw [inf_eq_left.2 (h1.trans h3), inf_eq_left.2 h1, inf_eq_left.2 (h2.trans (h1.trans h3)), inf_eq_left.2 (h2.trans h1)]
    ring
  · have h1 : t l.succ ≤ t k.castSucc := ht (Fin.succ_le_castSucc_iff.2 hlt)
    have h2 : t k.castSucc ≤ t k.succ := ht (Fin.castSucc_le_succ k)
    have h3 : t l.castSucc ≤ t l.succ := ht (Fin.castSucc_le_succ l)
    rw [inf_eq_right.2 (h1.trans h2), inf_eq_right.2 (h3.trans (h1.trans h2)), inf_eq_right.2 h1, inf_eq_right.2 (h3.trans h1)]
    ring

/-- For a continuous matrix clock `c` with `c 0 = 0` and positive semidefinite increments,
`GaussianPaths.law d c` is the law of a continuous centered Gaussian process with independent
increments, the increment from `s` to `t` has the law `N(0, c t - c s)`, and the law of the path
stopped at `t` depends only on the clock stopped at `t`. -/
theorem spec (c : ℝ≥0 → Fin d → Fin d → ℝ) (hz : c 0 = 0) (hc : Continuous c)
    (hp : ∀ s t, s ≤ t → (Matrix.of (c t) - Matrix.of (c s)).PosSemidef) :
    IsContinuousGaussianAdditive (fun t w ↦ w t) (law d c) ∧
    (∀ s t, s ≤ t → HasLaw (fun w ↦ w t - w s) (multivariateGaussian 0 (Matrix.of (c t) - Matrix.of (c s))) (law d c)) ∧
    ∀ t, (law d c).map (fun w s ↦ w (s ⊓ t)) = (law d (fun s ↦ c (s ⊓ t))).map (fun w s ↦ w (s ⊓ t)) := by
  have hcl : IsClockOn Set.univ c := ⟨hz, trivial, fun s _ t _ ↦ hp s t⟩
  have h := isCentered_law hcl hc
  refine ⟨⟨isGaussianProcess_eval h, fun t ↦ ?_, ae_of_all _ fun w ↦ w.continuous, hasIndepIncrements_eval h, ?_⟩,
    fun s t hst ↦ hasLaw_increment hcl h hst, fun t ↦ ?_⟩
  · ext i
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm
      ((isGaussianProcess_eval h).hasGaussianLaw_eval t).integrable
    exact h1.symm.trans (h.mean (t, i))
  · have h1 (i : Fin d) : ∀ᵐ w ∂law d c, w 0 i = 0 := by
      have h2 := (h.gauss.hasGaussianLaw_eval (0, i)).map_eq_gaussianReal
      have h3 : Var[fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ w 0 i; law d c] = 0 := by
        rw [← covariance_self (measurable_coord (0, i)).aemeasurable]
        exact (h.cov_eq (0, i) (0, i)).trans (by simp [cov, hz])
      rw [h.mean (0, i), h3, Real.toNNReal_zero, gaussianReal_zero_var] at h2
      exact HasLaw.ae_eq_of_dirac ⟨(measurable_coord (0, i)).aemeasurable, h2⟩
    filter_upwards [ae_all_iff.2 h1] with w hw
    ext i
    exact hw i
  · have hcl' : IsClockOn Set.univ fun s ↦ c (s ⊓ t) :=
      ⟨by simp [hz], trivial, fun r _ s _ hrs ↦ hp _ _ (inf_le_inf_right t hrs)⟩
    have h' := isCentered_law hcl' (by fun_prop)
    have h1 := h.comp fun p : ℝ≥0 × Fin d ↦ (p.1 ⊓ t, p.2)
    have h2 := h'.comp fun p : ℝ≥0 × Fin d ↦ (p.1 ⊓ t, p.2)
    have e : (fun p q : ℝ≥0 × Fin d ↦ cov (fun s ↦ c (s ⊓ t)) (p.1 ⊓ t, p.2) (q.1 ⊓ t, q.2)) =
        fun p q ↦ cov c (p.1 ⊓ t, p.2) (q.1 ⊓ t, q.2) := by
      funext p q
      simp only [cov]
      rw [inf_eq_left.2 (inf_le_left.trans inf_le_right : p.1 ⊓ t ⊓ (q.1 ⊓ t) ≤ t)]
    rw [e] at h2
    have h3 := h1.map_eq h2 (fun p ↦ measurable_coord (p.1 ⊓ t, p.2)) fun p ↦ measurable_coord (p.1 ⊓ t, p.2)
    have hu : Measurable fun (x : ℝ≥0 × Fin d → ℝ) (s : ℝ≥0) ↦ (WithLp.toLp 2 fun i ↦ x (s, i) : EuclideanSpace ℝ (Fin d)) :=
      measurable_pi_iff.2 fun s ↦ (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (s, i))
    have hm : Measurable fun (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (p : ℝ≥0 × Fin d) ↦ w (p.1 ⊓ t) p.2 :=
      measurable_pi_iff.2 fun p ↦ measurable_coord (p.1 ⊓ t, p.2)
    have h4 := congrArg (Measure.map fun (x : ℝ≥0 × Fin d → ℝ) (s : ℝ≥0) ↦ (WithLp.toLp 2 fun i ↦ x (s, i) : EuclideanSpace ℝ (Fin d))) h3
    rw [Measure.map_map hu hm, Measure.map_map hu hm] at h4
    exact h4

end Law

end Kallenberg.Internal.Semimartingales.GaussianPaths
