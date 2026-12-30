/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Kallenberg.Internal.Exchangeability.FinitePatternExchangeability
public import Kallenberg.Conditioning.Disintegration

/-! # Auxiliary results

Orthogonal transformations of independent Gaussian variables; extension of rotatable arrays to ℤ²;
examples.

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RotationSymmetries`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Standard Gaussian families and orthogonal mixing -/

/-- The mean of a standard Gaussian real variable is zero. -/
private lemma integral_stdGaussian {ξ : Ω → ℝ} (h : HasLaw ξ (gaussianReal 0 1) P) :
    ∫ ω, ξ ω ∂P = 0 := by
  rw [h.integral_eq, integral_id_gaussianReal]

/-- The variance of a standard Gaussian real variable is one. -/
private lemma variance_stdGaussian {ξ : Ω → ℝ} (h : HasLaw ξ (gaussianReal 0 1) P) :
    Var[ξ; P] = 1 := by
  have hvar := variance_map (μ := P) (Y := ξ) (X := id)
    (by rw [h.map_eq]; exact measurable_id.aemeasurable) h.aemeasurable
  rw [h.map_eq] at hvar
  have h' : Var[id; gaussianReal 0 1] = Var[ξ; P] := by
    simpa [Function.comp_def] using hvar
  rw [← h', variance_id_gaussianReal]
  simp

open Classical in
/-- The covariance of two entries of a standard Gaussian family is the Kronecker delta. -/
private lemma cov_stdGaussian {ι : Type*} {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (i j : ι) :
    cov[ξ i, ξ j; P] = if i = j then 1 else 0 := by
  classical
  by_cases hij : i = j
  · subst hij
    rw [covariance_self (hξ.measurable i).aemeasurable, variance_stdGaussian (hξ.hasLaw i)]
    simp
  · have h := (hξ.iIndepFun.indepFun hij).covariance_eq_zero
      ((hξ.hasLaw i).hasGaussianLaw.memLp_two) ((hξ.hasLaw j).hasGaussianLaw.memLp_two)
    simpa [hij] using h

/-- A finite linear combination of a jointly Gaussian family is Gaussian. -/
private lemma hasGaussianLaw_sum_mul_finset {ι : Type*} [Fintype ι] {ξ : ι → Ω → ℝ}
    (hjoint : HasGaussianLaw (fun ω (i : ι) => ξ i ω) P) (a : ι → ℝ) :
    HasGaussianLaw (fun ω => ∑ i : ι, a i * ξ i ω) P := by
  let L : (ι → ℝ) →L[ℝ] ℝ := ∑ i : ι, (a i) • ContinuousLinearMap.proj i
  have h := hjoint.map L
  have hfun : (L ∘ (fun ω (i : ι) => ξ i ω)) = fun ω => ∑ i : ι, a i * ξ i ω := by
    ext ω
    simp [L, mul_comm]
  rwa [hfun] at h

/-- The mean of a finite linear combination of independent standard Gaussians is zero. -/
private lemma integral_sum_mul_stdGaussian {ι : Type*} [Fintype ι] {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (a : ι → ℝ) :
    ∫ ω, (∑ i : ι, a i * ξ i ω) ∂P = 0 := by
  have hint : ∀ i : ι, Integrable (fun ω => a i * ξ i ω) P := fun i =>
    (hξ.hasLaw i).hasGaussianLaw.integrable.const_mul (a i)
  calc ∫ ω, (∑ i : ι, a i * ξ i ω) ∂P
      = ∑ i : ι, ∫ ω, a i * ξ i ω ∂P := by
        simpa using integral_finsetSum (Finset.univ : Finset ι) (fun i _ => hint i)
    _ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_const_mul, integral_stdGaussian (hξ.hasLaw i), mul_zero]

/-- The covariance of two finite linear combinations of independent standard Gaussians. -/
private lemma cov_sum_mul_stdGaussian {ι : Type*} [Fintype ι] {ξ : ι → Ω → ℝ}
    (hξ : IsStandardGaussianFamily ξ P) (a b : ι → ℝ) :
    cov[fun ω => ∑ i : ι, a i * ξ i ω, fun ω => ∑ j : ι, b j * ξ j ω; P] =
      ∑ i : ι, a i * b i := by
  classical
  have hP : IsProbabilityMeasure P := hξ.iIndepFun.isProbabilityMeasure
  have hmem : ∀ i : ι, MemLp (fun ω => a i * ξ i ω) 2 P := fun i =>
    (hξ.hasLaw i).hasGaussianLaw.memLp_two.const_mul (a i)
  have hmem2 : ∀ j : ι, MemLp (fun ω => b j * ξ j ω) 2 P := fun j =>
    (hξ.hasLaw j).hasGaussianLaw.memLp_two.const_mul (b j)
  rw [covariance_fun_sum_fun_sum hmem hmem2]
  have hterm : ∀ i j : ι, cov[fun ω => a i * ξ i ω, fun ω => b j * ξ j ω; P] =
      a i * b j * (if i = j then 1 else 0) := by
    intro i j
    rw [covariance_const_mul_left, covariance_const_mul_right, cov_stdGaussian hξ i j]
    ring
  simp_rw [hterm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- A Gaussian random variable with mean zero and variance one has law `N(0, 1)`. -/
private lemma hasLaw_gaussianReal_zero_one_of_hasGaussianLaw {Y : Ω → ℝ}
    (hY : HasGaussianLaw Y P) (hmean : ∫ ω, Y ω ∂P = 0) (hvar : Var[Y; P] = 1) :
    HasLaw Y (gaussianReal 0 1) P := by
  refine ⟨hY.aemeasurable, ?_⟩
  rw [hY.map_eq_gaussianReal, hmean, hvar]
  simp

/-- Orthogonal mixing of a finite standard Gaussian family gives another standard Gaussian family.
-/
private lemma isStandardGaussianFamily_sum_mul_fintype {ι κ : Type*} [Fintype ι]
    {ξ : ι → Ω → ℝ} {a : κ → ι → ℝ} (hξ : IsStandardGaussianFamily ξ P)
    (hdiag : ∀ k, ∑ i : ι, a k i * a k i = 1)
    (hoff : ∀ k l, k ≠ l → ∑ i : ι, a k i * a l i = 0) :
    IsStandardGaussianFamily (fun k ω => ∑ i : ι, a k i * ξ i ω) P := by
  classical
  have hjoint : HasGaussianLaw (fun ω (i : ι) => ξ i ω) P :=
    hξ.iIndepFun.hasGaussianLaw (fun i => (hξ.hasLaw i).hasGaussianLaw)
  have hY_law : ∀ k : κ, HasLaw (fun ω => ∑ i : ι, a k i * ξ i ω) (gaussianReal 0 1) P := by
    intro k
    have hgk : HasGaussianLaw (fun ω => ∑ i : ι, a k i * ξ i ω) P :=
      hasGaussianLaw_sum_mul_finset hjoint (a k)
    exact hasLaw_gaussianReal_zero_one_of_hasGaussianLaw hgk
      (integral_sum_mul_stdGaussian hξ (a k))
      (by
        rw [← covariance_self hgk.aemeasurable, cov_sum_mul_stdGaussian hξ (a k) (a k), hdiag k])
  refine ⟨?_, hY_law, ?_⟩
  · intro k
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hξ.measurable i)
  · rw [iIndepFun_iff_finset]
    intro s
    let L : (ι → ℝ) →L[ℝ] (s → ℝ) :=
      ContinuousLinearMap.pi fun k : s =>
        ∑ i : ι, (a (k : κ) i) • ContinuousLinearMap.proj i
    have hYs : HasGaussianLaw (fun ω (k : s) => ∑ i : ι, a (k : κ) i * ξ i ω) P := by
      have h := hjoint.map L
      have hfun : (L ∘ (fun ω (i : ι) => ξ i ω)) =
          fun ω (k : s) => ∑ i : ι, a (k : κ) i * ξ i ω := by
        ext ω k
        simp [L, mul_comm]
      rwa [hfun] at h
    have hcov : ∀ k l : s, k ≠ l →
        cov[fun ω => ∑ i : ι, a (k : κ) i * ξ i ω,
          fun ω => ∑ i : ι, a (l : κ) i * ξ i ω; P] = 0 := by
      intro k l hkl
      rw [cov_sum_mul_stdGaussian hξ (a (k : κ)) (a (l : κ))]
      exact hoff (k : κ) (l : κ) (fun h => hkl (Subtype.ext h))
    exact hYs.iIndepFun_of_covariance_eq_zero hcov

private lemma finsupp_sum_mul_eq_sum {ι : Type*} (a : ι →₀ ℝ) (b : ι → ℝ) :
    a.sum (fun i c => c * b i) = ∑ i ∈ a.support, a i * b i := rfl

/-- Orthogonal mixing of a standard Gaussian family, indexed by any type, along rows of finite
support. A linear combination `∑ i, a k i * ξ i` has the law of a standard Gaussian family whenever
the coefficient rows `a k` are orthonormal for the finite-support inner product. -/
theorem isStandardGaussianFamily_sum_mul {ι κ : Type*} [DecidableEq κ]
    {ξ : ι → Ω → ℝ} {a : κ → ι →₀ ℝ}
    (hξ : IsStandardGaussianFamily ξ P)
    (horth : ∀ k l, (a k).sum (fun i c => c * a l i) = if k = l then 1 else 0) :
    IsStandardGaussianFamily (fun k ω => (a k).sum (fun i c => c * ξ i ω)) P := by
  classical
  have hsum_eq : ∀ (s : Finset κ) (k : s) (ω : Ω),
      (a (k : κ)).sum (fun i c => c * ξ i ω) =
        ∑ i : (s.biUnion (fun k => (a k).support)), (a (k : κ)) i * ξ i ω := by
    intro s k ω
    rw [finsupp_sum_mul_eq_sum (a (k : κ)) (fun i => ξ i ω)]
    let T : Finset ι := s.biUnion (fun k => (a k).support)
    have hsub : (a (k : κ)).support ⊆ T := by
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨k, k.2, hi⟩
    have h1 : ∑ i ∈ (a (k : κ)).support, (a (k : κ)) i * ξ i ω =
        ∑ i ∈ T, (a (k : κ)) i * ξ i ω := by
      refine Finset.sum_subset hsub ?_
      intro i _ hi
      simp [Finsupp.notMem_support_iff.mp hi]
    rw [h1, Finset.sum_coe_sort T (fun i => (a (k : κ)) i * ξ i ω)]
  have hfam : ∀ s : Finset κ,
      IsStandardGaussianFamily (fun (k : s) (ω : Ω) =>
        ∑ i : (s.biUnion (fun k => (a k).support)), (a (k : κ)) i * ξ i ω) P := by
    intro s
    let T : Finset ι := s.biUnion (fun k => (a k).support)
    have hξT : IsStandardGaussianFamily (fun (i : T) (ω : Ω) => ξ i ω) P := by
      refine ⟨fun i => hξ.measurable i, fun i => hξ.hasLaw i, ?_⟩
      exact hξ.iIndepFun.precomp Subtype.val_injective
    have hinner : ∀ k l : s, ∑ i : T, (a (k : κ)) i * (a (l : κ)) i =
        (a (k : κ)).sum (fun i c => c * a (l : κ) i) := by
      intro k l
      rw [Finset.sum_coe_sort T (fun i => (a (k : κ)) i * (a (l : κ)) i)]
      have hsub : (a (k : κ)).support ⊆ T := by
        intro i hi
        exact Finset.mem_biUnion.mpr ⟨k, k.2, hi⟩
      rw [← Finset.sum_subset hsub (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])]
      exact (finsupp_sum_mul_eq_sum (a (k : κ)) (fun i => (a (l : κ)) i)).symm
    have hdiagT : ∀ k : s, ∑ i : T, (a (k : κ)) i * (a (k : κ)) i = 1 := by
      intro k
      rw [hinner k k, horth (k : κ) (k : κ)]
      simp
    have hoffT : ∀ k l : s, k ≠ l → ∑ i : T, (a (k : κ)) i * (a (l : κ)) i = 0 := by
      intro k l hkl
      rw [hinner k l, horth (k : κ) (l : κ)]
      have hne : (k : κ) ≠ (l : κ) := fun h => hkl (Subtype.ext h)
      simp [hne]
    exact isStandardGaussianFamily_sum_mul_fintype hξT hdiagT hoffT
  refine ⟨?_, ?_, ?_⟩
  · intro k
    let s : Finset κ := {k}
    let k' : s := ⟨k, Finset.mem_singleton_self k⟩
    have hm := (hfam s).measurable k'
    have hfun : (fun ω => (a k).sum (fun i c => c * ξ i ω)) =
        fun ω => ∑ i : (s.biUnion (fun k => (a k).support)),
          (a (k' : κ)) i * ξ i ω := by
      ext ω
      exact hsum_eq s k' ω
    rw [hfun]
    exact hm
  · intro k
    let s : Finset κ := {k}
    let k' : s := ⟨k, Finset.mem_singleton_self k⟩
    have hlaw := (hfam s).hasLaw k'
    have hfun : (fun ω => (a k).sum (fun i c => c * ξ i ω)) =
        fun ω => ∑ i : (s.biUnion (fun k => (a k).support)),
          (a (k' : κ)) i * ξ i ω := by
      ext ω
      exact hsum_eq s k' ω
    rw [hfun]
    exact hlaw
  · rw [iIndepFun_iff_finset]
    intro s
    have hind := (hfam s).iIndepFun
    convert hind using 1
    ext k ω
    change (a (k : κ)).sum (fun i c => c * ξ i ω) = _
    exact hsum_eq s k ω

/-- Two standard Gaussian families with the same index set have the same law. -/
theorem identDistrib_of_isStandardGaussianFamily {ι : Type*}
    {X Y : ι → Ω → ℝ} {P Q : Measure Ω}
    (hX : IsStandardGaussianFamily X P) (hY : IsStandardGaussianFamily Y Q) :
    IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) P Q := by
  have hPX : P.map (fun ω i => X i ω) = Measure.infinitePi (fun _ : ι => gaussianReal 0 1) := by
    rw [hX.iIndepFun.map_fun_eq_infinitePi_map hX.measurable]
    simp_rw [fun i => (hX.hasLaw i).map_eq]
  have hPY : Q.map (fun ω i => Y i ω) = Measure.infinitePi (fun _ : ι => gaussianReal 0 1) := by
    rw [hY.iIndepFun.map_fun_eq_infinitePi_map hY.measurable]
    simp_rw [fun i => (hY.hasLaw i).map_eq]
  exact ⟨(measurable_pi_iff.2 hX.measurable).aemeasurable,
    (measurable_pi_iff.2 hY.measurable).aemeasurable, hPX.trans hPY.symm⟩

/-- A standard Gaussian family on `ℕ²` is separately rotatable, by orthogonal mixing of finitely
many of its entries. -/
theorem isSeparatelyRotatable_of_isStandardGaussianFamily {ζ : ℕ → ℕ → Ω → ℝ}
    (hζ : IsStandardGaussianFamily (fun t : ℕ × ℕ => ζ t.1 t.2) P) :
    IsSeparatelyRotatable ζ P := by
  intro n n' k l U V
  classical
  let η : Fin n × Fin n' → Ω → ℝ := fun q ω => ζ (k q.1) (l q.2) ω
  have hinj : Function.Injective (fun q : Fin n × Fin n' => (k q.1, l q.2)) := by
    intro p q h
    have h1 : k p.1 = k q.1 := congrArg Prod.fst h
    have h2 : l p.2 = l q.2 := congrArg Prod.snd h
    exact Prod.ext (k.injective h1) (l.injective h2)
  have hη : IsStandardGaussianFamily η P := by
    refine ⟨fun q => hζ.measurable (k q.1, l q.2), fun q => hζ.hasLaw (k q.1, l q.2), ?_⟩
    exact hζ.iIndepFun.precomp hinj
  let a : (Fin n × Fin n') → (Fin n × Fin n') → ℝ := fun t q =>
    (U : Matrix (Fin n) (Fin n) ℝ) t.1 q.1 * (V : Matrix (Fin n') (Fin n') ℝ) t.2 q.2
  let af : (Fin n × Fin n') → (Fin n × Fin n') →₀ ℝ := fun t =>
    Finsupp.equivFunOnFinite.symm (a t)
  have hUrow : ∀ i i' : Fin n,
      ∑ j : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) i j * (U : Matrix (Fin n) (Fin n) ℝ) i' j =
        if i = i' then 1 else 0 := by
    intro i i'
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 U.2) i) i'
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using h
  have hVrow : ∀ i i' : Fin n',
      ∑ j : Fin n', (V : Matrix (Fin n') (Fin n') ℝ) i j * (V : Matrix (Fin n') (Fin n') ℝ) i' j =
        if i = i' then 1 else 0 := by
    intro i i'
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n') ℝ).1 V.2) i) i'
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using h
  have hsum_orth : ∀ t t' : Fin n × Fin n',
      ∑ q : Fin n × Fin n', a t q * a t' q = if t = t' then 1 else 0 := by
    intro t t'
    simp only [a]
    rw [Fintype.sum_prod_type]
    calc
      ∑ i : Fin n, ∑ j : Fin n',
          ((U : Matrix (Fin n) (Fin n) ℝ) t.1 i * (V : Matrix (Fin n') (Fin n') ℝ) t.2 j) *
            ((U : Matrix (Fin n) (Fin n) ℝ) t'.1 i * (V : Matrix (Fin n') (Fin n') ℝ) t'.2 j)
        = ∑ i : Fin n, ((U : Matrix (Fin n) (Fin n) ℝ) t.1 i *
              (U : Matrix (Fin n) (Fin n) ℝ) t'.1 i) *
              ∑ j : Fin n', ((V : Matrix (Fin n') (Fin n') ℝ) t.2 j *
                (V : Matrix (Fin n') (Fin n') ℝ) t'.2 j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = (∑ i : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) t.1 i *
              (U : Matrix (Fin n) (Fin n) ℝ) t'.1 i) *
              ∑ j : Fin n', ((V : Matrix (Fin n') (Fin n') ℝ) t.2 j *
                (V : Matrix (Fin n') (Fin n') ℝ) t'.2 j) := by
          rw [Finset.sum_mul]
      _ = (if t.1 = t'.1 then 1 else 0) * (if t.2 = t'.2 then 1 else 0) := by
          rw [hUrow t.1 t'.1, hVrow t.2 t'.2]
      _ = if t = t' then 1 else 0 := by
          by_cases h1 : t.1 = t'.1 <;> by_cases h2 : t.2 = t'.2 <;>
            simp [h1, h2, Prod.ext_iff]
  have horth : ∀ t t', (af t).sum (fun q c => c * af t' q) = if t = t' then 1 else 0 := by
    intro t t'
    rw [Finsupp.sum_fintype (af t) (fun q c => c * af t' q) (fun q => by simp)]
    simpa only [af, Finsupp.coe_equivFunOnFinite_symm] using hsum_orth t t'
  have hYstd : IsStandardGaussianFamily
      (fun t ω => (af t).sum (fun q c => c * η q ω)) P :=
    isStandardGaussianFamily_sum_mul hη horth
  have hident := identDistrib_of_isStandardGaussianFamily hYstd hη
  have hsum_fun : ∀ (t : Fin n × Fin n') (ω : Ω),
      (af t).sum (fun q c => c * η q ω) =
        ∑ a' : Fin n, ∑ b' : Fin n',
          (U : Matrix (Fin n) (Fin n) ℝ) t.1 a' * (V : Matrix (Fin n') (Fin n') ℝ) t.2 b' *
            ζ (k a') (l b') ω := by
    intro t ω
    rw [Finsupp.sum_fintype (af t) (fun q c => c * η q ω) (fun q => by simp)]
    rw [show (∑ q : Fin n × Fin n', af t q * η q ω) =
        ∑ a' : Fin n, ∑ b' : Fin n',
          (U : Matrix (Fin n) (Fin n) ℝ) t.1 a' * (V : Matrix (Fin n') (Fin n') ℝ) t.2 b' *
            ζ (k a') (l b') ω by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      simp [af, a, η]]
  simpa only [hsum_fun, η] using hident

/-- Check of the difference between the two notions: the array `δ_{ij}` is jointly, not separately
rotatable. -/
theorem isJointlyRotatable_and_not_isSeparatelyRotatable_indicator [IsProbabilityMeasure P] :
    IsJointlyRotatable (fun (i j : ℕ) (_ : Ω) ↦ if i = j then (1 : ℝ) else 0) P ∧
      ¬ IsSeparatelyRotatable (fun (i j : ℕ) (_ : Ω) ↦ if i = j then (1 : ℝ) else 0) P := by
  classical
  let X : ℕ → ℕ → Ω → ℝ := fun i j _ => if i = j then (1 : ℝ) else 0
  constructor
  · intro n k U
    have hval : ∀ (t : Fin n × Fin n) (ω : Ω),
        (∑ a : Fin n, ∑ b : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) t.1 a *
          (U : Matrix (Fin n) (Fin n) ℝ) t.2 b * X (k a) (k b) ω) =
          if t.1 = t.2 then 1 else 0 := by
      intro t ω
      have hXeq : ∀ a b : Fin n, X (k a) (k b) ω = if a = b then 1 else 0 := by
        intro a b
        simp only [X, k.injective.eq_iff]
      simp_rw [hXeq]
      calc
        ∑ a : Fin n, ∑ b : Fin n,
            (U : Matrix (Fin n) (Fin n) ℝ) t.1 a * (U : Matrix (Fin n) (Fin n) ℝ) t.2 b *
              (if a = b then 1 else 0)
          = ∑ a : Fin n, (U : Matrix (Fin n) (Fin n) ℝ) t.1 a *
              (U : Matrix (Fin n) (Fin n) ℝ) t.2 a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp_rw [mul_ite, mul_one, mul_zero]
            rw [Finset.sum_ite_eq]
            simp
        _ = if t.1 = t.2 then 1 else 0 := by
            have hU := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 U.2) t.1) t.2
            simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using hU
    have hLHSconst : (fun ω (t : Fin n × Fin n) => ∑ a : Fin n, ∑ b : Fin n,
        (U : Matrix (Fin n) (Fin n) ℝ) t.1 a * (U : Matrix (Fin n) (Fin n) ℝ) t.2 b *
          X (k a) (k b) ω) =
        fun _ (t : Fin n × Fin n) => if t.1 = t.2 then 1 else 0 := by
      ext ω t
      exact hval t ω
    have hRHSconst : (fun ω (t : Fin n × Fin n) => X (k t.1) (k t.2) ω) =
        fun _ (t : Fin n × Fin n) => if t.1 = t.2 then 1 else 0 := by
      ext ω t
      simp [X, k.injective.eq_iff]
    rw [hLHSconst, hRHSconst]
    exact IdentDistrib.refl aemeasurable_const
  · intro hrot
    let k0 : Fin 1 ↪ ℕ := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
    let U : Matrix.orthogonalGroup (Fin 1) ℝ := 1
    let V : Matrix.orthogonalGroup (Fin 1) ℝ := ⟨-1, by
      rw [Matrix.mem_orthogonalGroup_iff]
      simp⟩
    have h := hrot 1 1 k0 k0 U V
    have hLval : ∀ ω : Ω,
        (∑ a : Fin 1, ∑ b : Fin 1, (U : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1) a *
          (V : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1) b *
            (fun i j _ => if i = j then (1 : ℝ) else 0) (k0 a) (k0 b) ω) = -1 := by
      intro ω
      simp [U, V, k0]
    have hRval : ∀ ω : Ω,
        (fun i j _ => if i = j then (1 : ℝ) else 0) (k0 (0 : Fin 1)) (k0 (0 : Fin 1)) ω = 1 := by
      intro ω
      simp [k0]
    let s : Set (Fin 1 × Fin 1 → ℝ) := {x | x (0, 0) = 1}
    have hs : MeasurableSet s := by
      have hset : s = (fun x : Fin 1 × Fin 1 → ℝ => x ((0 : Fin 1), (0 : Fin 1))) ⁻¹' {1} := by
        ext x
        simp [s]
      rw [hset]
      exact MeasurableSet.preimage (measurableSet_singleton (1 : ℝ))
        (measurable_pi_apply ((0 : Fin 1), (0 : Fin 1)))
    have hpre := h.measure_mem_eq hs
    have hLpre : (fun (ω : Ω) (t : Fin 1 × Fin 1) => ∑ a : Fin 1, ∑ b : Fin 1,
        (U : Matrix (Fin 1) (Fin 1) ℝ) t.1 a * (V : Matrix (Fin 1) (Fin 1) ℝ) t.2 b *
          (fun i j _ => if i = j then (1 : ℝ) else 0) (k0 a) (k0 b) ω) ⁻¹' s = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, s, Set.mem_ofPred_eq]
      change ¬ (∑ a : Fin 1, ∑ b : Fin 1, (U : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1) a *
        (V : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1) b *
          (fun i j _ => if i = j then (1 : ℝ) else 0) (k0 a) (k0 b) ω) = 1
      rw [hLval ω]
      norm_num
    have hRpre : (fun (ω : Ω) (t : Fin 1 × Fin 1) =>
        (fun i j _ => if i = j then (1 : ℝ) else 0) (k0 t.1) (k0 t.2) ω) ⁻¹' s = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, s, Set.mem_ofPred_eq]
      change (fun i j _ => if i = j then (1 : ℝ) else 0) (k0 (0 : Fin 1)) (k0 (0 : Fin 1)) ω = 1
      exact hRval ω
    rw [hLpre, hRpre] at hpre
    simp only [measure_empty, measure_univ] at hpre
    exact zero_ne_one hpre

/-- Comparison of `IsStandardGaussianFamily` with `IsStandardGaussianSequence`, for a sequence of
vectors in `ℝᵈ`. -/
theorem isStandardGaussianSequence_iff_isStandardGaussianFamily {d : ℕ}
    {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : ∀ n, Measurable (ζ n)) :
    IsStandardGaussianSequence ζ P ↔
      IsStandardGaussianFamily (fun (t : ℕ × Fin d) ω => ζ t.1 ω t.2) P := by
  constructor
  · intro hseq
    refine ⟨?_, fun t => hseq.hasLaw t.1 t.2, hseq.iIndepFun⟩
    intro t
    have hcoord : Measurable (fun x : EuclideanSpace ℝ (Fin d) => x t.2) := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) (i := t.2)).continuous.measurable
      simpa [EuclideanSpace.coe_proj] using h
    exact hcoord.comp (hζ t.1)
  · intro hfam
    exact ⟨fun n k => hfam.hasLaw (n, k), hfam.iIndepFun⟩

/-- Separate rotatability is preserved under an identity in law of the whole array. -/
private lemma IsSeparatelyRotatable.of_identDistrib {T : Type*} {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    {X : T → T → Ω → ℝ} {Y : T → T → Ω' → ℝ}
    (hX : IsSeparatelyRotatable X P)
    (h : IdentDistrib (fun ω i j => X i j ω) (fun ω i j => Y i j ω) P P') :
    IsSeparatelyRotatable Y P' := by
  intro n n' k l U V
  classical
  let Φ : (T → T → ℝ) → ((Fin n × Fin n') → ℝ) := fun x t =>
    ∑ a : Fin n, ∑ b : Fin n',
      (U : Matrix (Fin n) (Fin n) ℝ) t.1 a * (V : Matrix (Fin n') (Fin n') ℝ) t.2 b *
        x (k a) (l b)
  let Ψ : (T → T → ℝ) → ((Fin n × Fin n') → ℝ) := fun x t => x (k t.1) (l t.2)
  have hΦ : Measurable Φ := by
    refine measurable_pi_iff.2 fun t => ?_
    refine Finset.measurable_sum _ fun a _ => ?_
    refine Finset.measurable_sum _ fun b _ => ?_
    have hx : Measurable (fun x : T → T → ℝ => x (k a) (l b)) :=
      (measurable_pi_apply (l b)).comp (measurable_pi_apply (k a))
    have hc : Measurable (fun _ : T → T → ℝ =>
        (U : Matrix (Fin n) (Fin n) ℝ) t.1 a * (V : Matrix (Fin n') (Fin n') ℝ) t.2 b) :=
      measurable_const
    exact hc.mul hx
  have hΨ : Measurable Ψ := by
    refine measurable_pi_iff.2 fun t => ?_
    exact (measurable_pi_apply (l t.2)).comp (measurable_pi_apply (k t.1))
  let Xarr : Ω → (T → T → ℝ) := fun ω i j => X i j ω
  let Yarr : Ω' → (T → T → ℝ) := fun ω i j => Y i j ω
  have h' : IdentDistrib Xarr Yarr P P' := h
  have hXrot : IdentDistrib (Φ ∘ Xarr) (Ψ ∘ Xarr) P P := by
    have h0 := hX n n' k l U V
    simpa [Function.comp_def, Φ, Ψ, Xarr] using h0
  have hcomp := h'.comp hΦ
  have hsymm := (h'.symm.comp hΨ).symm
  have hres := hcomp.symm.trans (hXrot.trans hsymm)
  simpa [Function.comp_def, Φ, Ψ, Yarr] using hres

/-- Two rectangular patterns of the same size in a separately rotatable array have the same law. -/
private lemma identDistrib_patterns_of_isSeparatelyRotatable {T : Type*} [DecidableEq T]
    {X : T → T → Ω → ℝ} {P : Measure Ω} (hrot : IsSeparatelyRotatable X P)
    {n n' : ℕ} (k₁ k₂ : Fin n ↪ T) (l₁ l₂ : Fin n' ↪ T) :
    IdentDistrib (fun ω (t : Fin n × Fin n') => X (k₁ t.1) (l₁ t.2) ω)
      (fun ω (t : Fin n × Fin n') => X (k₂ t.1) (l₂ t.2) ω) P P := by
  classical
  let A : Finset T := Finset.univ.image k₁ ∪ Finset.univ.image k₂
  let B : Finset T := Finset.univ.image l₁ ∪ Finset.univ.image l₂
  let m : ℕ := Fintype.card A
  let m' : ℕ := Fintype.card B
  let eA : Fin m ≃ A := (Fintype.equivFin A).symm
  let eB : Fin m' ≃ B := (Fintype.equivFin B).symm
  let k : Fin m ↪ T := ⟨fun i => (eA i).val, fun i j h => eA.injective (Subtype.ext h)⟩
  let l : Fin m' ↪ T := ⟨fun i => (eB i).val, fun i j h => eB.injective (Subtype.ext h)⟩
  have hk₁A : ∀ a, k₁ a ∈ A := fun a => by
    refine Finset.mem_union_left _ ?_
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  have hk₂A : ∀ a, k₂ a ∈ A := fun a => by
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  have hl₁B : ∀ b, l₁ b ∈ B := fun b => by
    refine Finset.mem_union_left _ ?_
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
  have hl₂B : ∀ b, l₂ b ∈ B := fun b => by
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
  let f₁ : Fin n → Fin m := fun a => eA.symm ⟨k₁ a, hk₁A a⟩
  let f₂ : Fin n → Fin m := fun a => eA.symm ⟨k₂ a, hk₂A a⟩
  let g₁ : Fin n' → Fin m' := fun b => eB.symm ⟨l₁ b, hl₁B b⟩
  let g₂ : Fin n' → Fin m' := fun b => eB.symm ⟨l₂ b, hl₂B b⟩
  have hf₁ : Function.Injective f₁ := by
    intro a b hab
    have h := congrArg (fun i : Fin m => (eA i : T)) hab
    have h' : k₁ a = k₁ b := by simpa [f₁] using h
    exact k₁.injective h'
  have hf₂ : Function.Injective f₂ := by
    intro a b hab
    have h := congrArg (fun i : Fin m => (eA i : T)) hab
    have h' : k₂ a = k₂ b := by simpa [f₂] using h
    exact k₂.injective h'
  have hg₁ : Function.Injective g₁ := by
    intro a b hab
    have h := congrArg (fun i : Fin m' => (eB i : T)) hab
    have h' : l₁ a = l₁ b := by simpa [g₁] using h
    exact l₁.injective h'
  have hg₂ : Function.Injective g₂ := by
    intro a b hab
    have h := congrArg (fun i : Fin m' => (eB i : T)) hab
    have h' : l₂ a = l₂ b := by simpa [g₂] using h
    exact l₂.injective h'
  have hkf₁ : ∀ a, k (f₁ a) = k₁ a := fun a => by
    change (eA (eA.symm ⟨k₁ a, hk₁A a⟩)).val = k₁ a
    simp
  have hkf₂ : ∀ a, k (f₂ a) = k₂ a := fun a => by
    change (eA (eA.symm ⟨k₂ a, hk₂A a⟩)).val = k₂ a
    simp
  have hlg₁ : ∀ b, l (g₁ b) = l₁ b := fun b => by
    change (eB (eB.symm ⟨l₁ b, hl₁B b⟩)).val = l₁ b
    simp
  have hlg₂ : ∀ b, l (g₂ b) = l₂ b := fun b => by
    change (eB (eB.symm ⟨l₂ b, hl₂B b⟩)).val = l₂ b
    simp
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f₂ f₁ hf₂ hf₁
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair g₂ g₁ hg₂ hg₁
  let U : Matrix.orthogonalGroup (Fin m) ℝ := ⟨σ.permMatrix ℝ, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
    simp⟩
  let V : Matrix.orthogonalGroup (Fin m') ℝ := ⟨τ.permMatrix ℝ, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
    simp⟩
  have hrot' := hrot m m' k l U V
  have hUapp : ∀ (i : Fin m) (v : Fin m → ℝ),
      ∑ a : Fin m, (σ.permMatrix ℝ) i a * v a = v (σ i) := by
    intro i v
    have h := congrFun (Matrix.permMatrix_mulVec (σ := σ) (R := ℝ) (v := v)) i
    rw [Matrix.mulVec_apply_eq_sum] at h
    exact h
  have hVapp : ∀ (i : Fin m') (v : Fin m' → ℝ),
      ∑ b : Fin m', (τ.permMatrix ℝ) i b * v b = v (τ i) := by
    intro i v
    have h := congrFun (Matrix.permMatrix_mulVec (σ := τ) (R := ℝ) (v := v)) i
    rw [Matrix.mulVec_apply_eq_sum] at h
    exact h
  have hLHS : (fun ω (t : Fin m × Fin m') =>
      ∑ a : Fin m, ∑ b : Fin m', (U : Matrix (Fin m) (Fin m) ℝ) t.1 a *
        (V : Matrix (Fin m') (Fin m') ℝ) t.2 b * X (k a) (l b) ω) =
      fun ω (t : Fin m × Fin m') => X (k (σ t.1)) (l (τ t.2)) ω := by
    ext ω ⟨i, j⟩
    change (∑ a : Fin m, ∑ b : Fin m', (σ.permMatrix ℝ) i a * (τ.permMatrix ℝ) j b *
      X (k a) (l b) ω) = X (k (σ i)) (l (τ j)) ω
    calc
      ∑ a : Fin m, ∑ b : Fin m', (σ.permMatrix ℝ) i a * (τ.permMatrix ℝ) j b *
          X (k a) (l b) ω
          = ∑ a : Fin m, (σ.permMatrix ℝ) i a * X (k a) (l (τ j)) ω := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← hVapp j (fun b => X (k a) (l b) ω), Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            ring
      _ = X (k (σ i)) (l (τ j)) ω := by
            rw [hUapp i (fun a => X (k a) (l (τ j)) ω)]
  rw [hLHS] at hrot'
  let res : ((Fin m × Fin m') → ℝ) → ((Fin n × Fin n') → ℝ) :=
    fun x t => x (f₂ t.1, g₂ t.2)
  have hres : Measurable res := by
    refine measurable_pi_iff.2 fun t => ?_
    exact measurable_pi_apply (f₂ t.1, g₂ t.2)
  have hcomp := hrot'.comp hres
  have hleft : (res ∘ fun ω (t : Fin m × Fin m') => X (k (σ t.1)) (l (τ t.2)) ω) =
      fun ω (t : Fin n × Fin n') => X (k₁ t.1) (l₁ t.2) ω := by
    ext ω ⟨a, b⟩
    change X (k (σ (f₂ a))) (l (τ (g₂ b))) ω = X (k₁ a) (l₁ b) ω
    rw [hσ a, hτ b, hkf₁ a, hlg₁ b]
  have hright : (res ∘ fun ω (t : Fin m × Fin m') => X (k t.1) (l t.2) ω) =
      fun ω (t : Fin n × Fin n') => X (k₂ t.1) (l₂ t.2) ω := by
    ext ω ⟨a, b⟩
    change X (k (f₂ a)) (l (g₂ b)) ω = X (k₂ a) (l₂ b) ω
    rw [hkf₂ a, hlg₂ b]
  rw [hleft, hright] at hcomp
  exact hcomp

/-- [kallenberg2021], Lemma 28.20, the rotatable extension used there: a separately rotatable array
on `ℕ²` extends, on an extension of the probability space, to a separately rotatable array on `ℤ²`.
-/
theorem exists_extension_int_of_isSeparatelyRotatable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ i j, Measurable (X i j))
    (hrot : IsSeparatelyRotatable X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : ℤ → ℤ → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ i j, Measurable (Z i j)) ∧
        IsSeparatelyRotatable Z P' ∧ ∀ (i j : ℕ) (ω : Ω'), Z i j ω = X i j (π ω) := by
  classical
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  let Y : ℤ → ℤ → Ω → ℝ := fun i j ω => X (e i) (e j) ω
  have hYrot : IsSeparatelyRotatable Y P := by
    intro n n' k l U V
    have h := hrot n n' (k.trans e.toEmbedding) (l.trans e.toEmbedding) U V
    simpa [Y] using h
  let eNat : ℕ → ℕ := fun i => e (Int.ofNat i)
  have heNat_inj : Function.Injective eNat := fun a b h =>
    Int.ofNat.inj (e.injective h)
  let eNatEmb : ℕ ↪ ℕ := ⟨eNat, heNat_inj⟩
  have hX_pattern : ∀ {n n' : ℕ} (k₁ k₂ : Fin n ↪ ℕ) (l₁ l₂ : Fin n' ↪ ℕ),
      IdentDistrib (fun ω (t : Fin n × Fin n') => X (k₁ t.1) (l₁ t.2) ω)
        (fun ω (t : Fin n × Fin n') => X (k₂ t.1) (l₂ t.2) ω) P P :=
    fun k₁ k₂ l₁ l₂ => identDistrib_patterns_of_isSeparatelyRotatable hrot k₁ k₂ l₁ l₂
  have hrect : ∀ n n' : ℕ,
      IdentDistrib (fun ω (t : Fin n × Fin n') => X t.1 t.2 ω)
        (fun ω (t : Fin n × Fin n') => X (eNat t.1) (eNat t.2) ω) P P := by
    intro n n'
    simpa [eNatEmb] using hX_pattern Fin.valEmbedding (Fin.valEmbedding.trans eNatEmb)
      Fin.valEmbedding (Fin.valEmbedding.trans eNatEmb)
  have hfin : ∀ I : Finset (ℕ × ℕ),
      IdentDistrib (fun ω (t : I) => X t.1.1 t.1.2 ω)
        (fun ω (t : I) => Y (Int.ofNat t.1.1) (Int.ofNat t.1.2) ω) P P := by
    intro I
    let n : ℕ := I.sup (fun t : ℕ × ℕ => t.1 + 1)
    let n' : ℕ := I.sup (fun t : ℕ × ℕ => t.2 + 1)
    have hlt1 : ∀ t : I, t.1.1 < n := by
      intro t
      have h := Finset.le_sup (s := I) (f := fun u : ℕ × ℕ => u.1 + 1) (b := t.1) t.2
      omega
    have hlt2 : ∀ t : I, t.1.2 < n' := by
      intro t
      have h := Finset.le_sup (s := I) (f := fun u : ℕ × ℕ => u.2 + 1) (b := t.1) t.2
      omega
    let resI : ((Fin n × Fin n') → ℝ) → (I → ℝ) :=
      fun x (t : I) => x ((⟨t.1.1, hlt1 t⟩ : Fin n), (⟨t.1.2, hlt2 t⟩ : Fin n'))
    have hresI : Measurable resI := by
      refine measurable_pi_iff.2 fun t => ?_
      exact measurable_pi_apply ((⟨t.1.1, hlt1 t⟩ : Fin n), (⟨t.1.2, hlt2 t⟩ : Fin n'))
    have hcomp := (hrect n n').comp hresI
    have hleft : (resI ∘ fun ω (t : Fin n × Fin n') => X t.1 t.2 ω) =
        fun ω (t : I) => X t.1.1 t.1.2 ω := by
      ext ω t
      simp [resI]
    have hright : (resI ∘ fun ω (t : Fin n × Fin n') => X (eNat t.1) (eNat t.2) ω) =
        fun ω (t : I) => Y (Int.ofNat t.1.1) (Int.ofNat t.1.2) ω := by
      ext ω t
      simp [resI, Y, eNat]
    rw [hleft, hright] at hcomp
    exact hcomp
  have hfam : IdentDistrib (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω)
      (fun ω (t : ℕ × ℕ) => Y (Int.ofNat t.1) (Int.ofNat t.2) ω) P P := by
    have hX_fam_meas : AEMeasurable (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) P :=
      (measurable_pi_iff.2 fun (t : ℕ × ℕ) => hX t.1 t.2).aemeasurable
    have hY_fam_meas : AEMeasurable (fun ω (t : ℕ × ℕ) => Y (Int.ofNat t.1) (Int.ofNat t.2) ω) P := by
      refine (measurable_pi_iff.2 fun (t : ℕ × ℕ) => ?_).aemeasurable
      simpa [Y] using hX (e (Int.ofNat t.1)) (e (Int.ofNat t.2))
    refine identDistrib_pi_of_forall_finset hX_fam_meas hY_fam_meas ?_
    intro I
    simpa [Prod.fst, Prod.snd] using hfin I
  let ξ' : Ω → ((ℕ × ℕ) → ℝ) := fun ω t => X t.1 t.2 ω
  let ξ : Ω → ((ℕ × ℕ) → ℝ) := fun ω t => Y (Int.ofNat t.1) (Int.ofNat t.2) ω
  let η : Ω → ((ℤ × ℤ) → ℝ) := fun ω t => Y t.1 t.2 ω
  have hξ'meas : Measurable ξ' := measurable_pi_iff.2 fun (t : ℕ × ℕ) => hX t.1 t.2
  have hξmeas : Measurable ξ := by
    refine measurable_pi_iff.2 fun (t : ℕ × ℕ) => ?_
    simpa [ξ, Y] using hX (e (Int.ofNat t.1)) (e (Int.ofNat t.2))
  have hηmeas : Measurable η := by
    refine measurable_pi_iff.2 fun (t : ℤ × ℤ) => ?_
    simpa [η, Y] using hX (e t.1) (e t.2)
  have hidentX : IdentDistrib ξ' ξ P P := by simpa [ξ', ξ] using hfam
  let ζunit : Ω → Unit := fun _ => ()
  have hζunit : Measurable ζunit := measurable_const
  obtain ⟨Ω', mΩ', P', π, η', hP', hπ, hsurj, hη'meas, hpair, -⟩ :=
    Kallenberg.exists_extension_transfer (P := P) (Ω₀ := Ω) (P₀ := P)
      (S := (ℕ × ℕ) → ℝ) (T := (ℤ × ℤ) → ℝ) (U := Unit)
      hξmeas hηmeas hξ'meas hζunit hidentX
  have hη'law : IdentDistrib η' η P' P := by
    have h := hpair.comp measurable_snd
    simpa [Function.comp_def] using h
  have hae_ij : ∀ i j : ℕ, ∀ᵐ ω ∂P', η' ω (Int.ofNat i, Int.ofNat j) = X i j (π ω) := by
    intro i j
    let D : Set (((ℕ × ℕ) → ℝ) × ((ℤ × ℤ) → ℝ)) :=
      {p | p.2 (Int.ofNat i, Int.ofNat j) = p.1 (i, j)}
    have hD : MeasurableSet D := by
      refine measurableSet_eq_fun ?_ ?_
      · exact (measurable_pi_apply (Int.ofNat i, Int.ofNat j)).comp measurable_snd
      · exact (measurable_pi_apply (i, j)).comp measurable_fst
    have hmem : ∀ᵐ ω ∂P, (fun ω : Ω => (ξ ω, η ω)) ω ∈ D := by
      refine Filter.Eventually.of_forall fun ω => ?_
      change η ω (Int.ofNat i, Int.ofNat j) = ξ ω (i, j)
      simp [ξ, η, Y]
    have h := hpair.symm.ae_mem_snd hD hmem
    simpa [D, ξ'] using h
  have hae_all : ∀ᵐ ω ∂P', ∀ i j : ℕ, η' ω (Int.ofNat i, Int.ofNat j) = X i j (π ω) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact hae_ij i
  let Z : ℤ → ℤ → Ω' → ℝ := fun i j ω =>
    if 0 ≤ i ∧ 0 ≤ j then X i.toNat j.toNat (π ω) else η' ω (i, j)
  have hZmeas : ∀ i j : ℤ, Measurable (Z i j) := by
    intro i j
    by_cases h : 0 ≤ i ∧ 0 ≤ j
    · have hfun : Z i j = fun ω => X i.toNat j.toNat (π ω) := by
        funext ω
        simp [Z, h]
      rw [hfun]
      exact (hX i.toNat j.toNat).comp hπ.measurable
    · have hfun : Z i j = fun ω => η' ω (i, j) := by
        funext ω
        simp [Z, h]
      rw [hfun]
      exact (measurable_pi_apply (i, j)).comp hη'meas
  have hZpoint : ∀ᵐ ω ∂P', ∀ i j : ℤ, Z i j ω = η' ω (i, j) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases h : 0 ≤ i ∧ 0 ≤ j
    · have hi : (i.toNat : ℤ) = i := Int.toNat_of_nonneg h.1
      have hj : (j.toNat : ℤ) = j := Int.toNat_of_nonneg h.2
      filter_upwards [hae_all] with ω hω
      simp only [Z, ite_eq_left h]
      rw [← hi, ← hj]
      exact (hω i.toNat j.toNat).symm
    · refine Filter.Eventually.of_forall fun ω => ?_
      simp [Z, h]
  have hZcurry_ae : (fun (ω : Ω') (i j : ℤ) => Z i j ω) =ᵐ[P']
      (fun (ω : Ω') (i j : ℤ) => η' ω (i, j)) := by
    filter_upwards [hZpoint] with ω hω
    ext i j
    exact hω i j
  have hZarr_meas : Measurable (fun (ω : Ω') (i j : ℤ) => Z i j ω) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => hZmeas i j
  have hZident_same : IdentDistrib (fun (ω : Ω') (i j : ℤ) => Z i j ω)
      (fun (ω : Ω') (i j : ℤ) => η' ω (i, j)) P' P' :=
    IdentDistrib.of_ae_eq hZarr_meas.aemeasurable hZcurry_ae
  have hcurry : IdentDistrib (fun (ω : Ω) (i j : ℤ) => Y i j ω)
      (fun (ω : Ω') (i j : ℤ) => η' ω (i, j)) P P' := by
    have h := hη'law.symm.comp (MeasurableEquiv.curry ℤ ℤ ℝ).measurable
    convert h using 1
    · ext ω i j
      simp [Y, η]
    · ext ω i j
      rfl
  have hZY : IdentDistrib (fun (ω : Ω) (i j : ℤ) => Y i j ω)
      (fun (ω : Ω') (i j : ℤ) => Z i j ω) P P' :=
    hcurry.trans hZident_same.symm
  have hZrot : IsSeparatelyRotatable Z P' := IsSeparatelyRotatable.of_identDistrib hYrot hZY
  have hZ_nonneg : ∀ (i j : ℕ) (ω : Ω'), Z (Int.ofNat i) (Int.ofNat j) ω = X i j (π ω) := by
    intro i j ω
    simp [Z]
  refine ⟨Ω', mΩ', P', π, Z, hP', hπ, hsurj, hZmeas, hZrot, ?_⟩
  intro i j ω
  exact hZ_nonneg i j ω
