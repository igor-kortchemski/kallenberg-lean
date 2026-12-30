/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.AtlasSeries
public import Kallenberg.Internal.StochasticGeometry.BracketAlgebra
public import Kallenberg.Internal.StochasticGeometry.BracketVersions
public import Kallenberg.Internal.StochasticGeometry.FormBundles

/-! # Auxiliary results: Uniqueness of additive assignments

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus
open Kallenberg.Internal.StochasticEquations

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace BracketAssignment

/-! ### Forms and sums of forms -/

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The normed group of continuous linear forms, named to help instance search. -/
noncomputable local instance bracketAssignmentNormedAddCommGroupDual :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

/-- The normed group of continuous bilinear forms, named to help instance search. -/
noncomputable local instance bracketAssignmentNormedAddCommGroupDoubleDual :
    NormedAddCommGroup (E →L[ℝ] (E →L[ℝ] ℝ)) := inferInstance

/-- The normed space of continuous linear forms, named to help instance search. -/
noncomputable local instance bracketAssignmentNormedSpaceDual :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

/-- The normed space of continuous bilinear forms, named to help instance search. -/
noncomputable local instance bracketAssignmentNormedSpaceDoubleDual :
    NormedSpace ℝ (E →L[ℝ] (E →L[ℝ] ℝ)) := inferInstance

/-- The tensor product of the differentials of two smooth functions is represented by a smooth
bilinear form. -/
private lemma exists_smoothBilinearForm_eq_mvfderiv_mul (f g : C^∞⟮I, S; ℝ⟯) :
    ∃ b : SmoothBilinearForm I S, ∀ (x : S) (u v : TangentSpace I x),
      b x u v = mvfderiv I f x u * mvfderiv I g x v := by
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) f
  obtain ⟨β, hβ⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) g
  obtain ⟨b, hb⟩ := exists_smoothBilinearForm_eq_tensorForm (I := I) (S := S) α β
  refine ⟨b, fun x u v ↦ ?_⟩
  rw [(hb x).2 u v, hα x, hβ x]

/-- A smooth bilinear form with the pointwise formula of `df ⊗ dg` equals the tensor form. -/
private lemma tensor_condition (f g : C^∞⟮I, S; ℝ⟯) (T : SmoothBilinearForm I S)
    (hT : ∀ (x : S) (u v : TangentSpace I x),
      T x u v = mvfderiv I f x u * mvfderiv I g x v) :
    ∀ x, T x = tensorForm I (fun x ↦ mvfderiv I f x) (fun x ↦ mvfderiv I g x) x := by
  intro x
  ext u v
  rw [hT x u v]
  simp [tensorForm, ContinuousLinearMap.smulRight_apply]

/-- A representation of a smooth bilinear form as a finite sum determines it as a sum of smooth
bilinear forms. -/
private lemma mulTwo_eq_sum {N : ℕ} (q : C^∞⟮I, S; ℝ⟯) (b : SmoothBilinearForm I S)
    (a f g : Fin N → C^∞⟮I, S; ℝ⟯) (T : Fin N → SmoothBilinearForm I S)
    (hrep : ∀ (x : S) (u v : TangentSpace I x),
      q x * b x u v = ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v))
    (hT : ∀ i (x : S) (u v : TangentSpace I x),
      T i x u v = mvfderiv I (f i) x u * mvfderiv I (g i) x v) :
    FormBundles.mulTwo q b = ∑ i : Fin N, FormBundles.mulTwo (a i) (T i) := by
  ext x : 1
  ext u v
  have hsum_apply : (∑ i : Fin N, FormBundles.mulTwo (a i) (T i) : SmoothBilinearForm I S) x
      = ∑ i : Fin N, (FormBundles.mulTwo (a i) (T i)) x := by
    rw [← ContMDiffSection.coeAddHom_apply (I := I) (F := E →L[ℝ] E →L[ℝ] ℝ) (n := ∞)
      (V := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)]
    rw [map_sum]
    simp
  rw [hsum_apply]
  rw [sum_apply]
  rw [sum_apply]
  simp only [FormBundles.mulTwo_apply, smul_apply, smul_eq_mul]
  rw [hrep x u v]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hT i x u v]

end Forms

/-! ### Additivity on finite sums -/

section Assignment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The normed group of continuous linear forms, named to help instance search. -/
noncomputable local instance bracketAssignmentAssignNormedAddCommGroupDual :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

/-- The normed group of continuous bilinear forms, named to help instance search. -/
noncomputable local instance bracketAssignmentAssignNormedAddCommGroupDoubleDual :
    NormedAddCommGroup (E →L[ℝ] (E →L[ℝ] ℝ)) := inferInstance

/-- The normed space of continuous linear forms, named to help instance search. -/
noncomputable local instance bracketAssignmentAssignNormedSpaceDual :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

/-- The normed space of continuous bilinear forms, named to help instance search. -/
noncomputable local instance bracketAssignmentAssignNormedSpaceDoubleDual :
    NormedSpace ℝ (E →L[ℝ] (E →L[ℝ] ℝ)) := inferInstance

/-- An additive assignment of covariations satisfies `B 0 = 0` almost surely. -/
private lemma assignment_zero {X : ℝ≥0 → Ω → S} {B : SmoothBilinearForm I S → ℝ≥0 → Ω → ℝ}
    (hB : IsCovariationAssignment I 𝓕 P X B) :
    Indistinguishable P (B 0) (fun _ _ ↦ (0 : ℝ)) := by
  have h := hB.add 0 0
  have h' : Indistinguishable P (B (0 : SmoothBilinearForm I S))
      (fun t ω ↦ B 0 t ω + B 0 t ω) := by
    simpa using h
  filter_upwards [h'] with ω hω t
  have h2 := hω t
  linarith

/-- Additivity of an assignment of covariations extends to finite sums of smooth bilinear forms. -/
private lemma assignment_add_sum {X : ℝ≥0 → Ω → S} {B : SmoothBilinearForm I S → ℝ≥0 → Ω → ℝ}
    (hB : IsCovariationAssignment I 𝓕 P X B) {ι : Type*} (c : ι → SmoothBilinearForm I S)
    (F : Finset ι) :
    Indistinguishable P (B (∑ i ∈ F, c i)) (fun t ω ↦ ∑ i ∈ F, B (c i) t ω) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have h0 := assignment_zero hB
    simpa using h0
  | insert j s hj ih =>
    have hsum_c : (∑ i ∈ insert j s, c i) = c j + ∑ i ∈ s, c i := Finset.sum_insert hj
    rw [hsum_c]
    have hadd := hB.add (c j) (∑ i ∈ s, c i)
    have htail : Indistinguishable P
        (fun t ω ↦ B (c j) t ω + B (∑ i ∈ s, c i) t ω)
        (fun t ω ↦ ∑ i ∈ insert j s, B (c i) t ω) := by
      filter_upwards [ih] with ω hω t
      rw [Finset.sum_insert hj, hω t]
    exact hadd.trans htail

/-- Finite sums of indistinguishable processes are indistinguishable. -/
private lemma indistinguishable_finset_sum {ι : Type*} (F : Finset ι)
    {U W : ι → ℝ≥0 → Ω → ℝ} (h : ∀ i, Indistinguishable P (U i) (W i)) :
    Indistinguishable P (fun t ω ↦ ∑ i ∈ F, U i t ω) (fun t ω ↦ ∑ i ∈ F, W i t ω) := by
  have h' : ∀ᵐ ω ∂P, ∀ i : F, ∀ t, U i.1 t ω = W i.1 t ω :=
    ae_all_iff.2 fun i ↦ h i.1
  filter_upwards [h'] with ω hω t
  exact Finset.sum_congr rfl fun i hi ↦ hω ⟨i, hi⟩ t

end Assignment

/-! ### The two implications -/

section Covariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- The normed group of continuous linear forms, named to help instance search. -/
noncomputable local instance bracketAssignmentCovNormedAddCommGroupDual :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

/-- The normed group of continuous bilinear forms, named to help instance search. -/
noncomputable local instance bracketAssignmentCovNormedAddCommGroupDoubleDual :
    NormedAddCommGroup (E →L[ℝ] (E →L[ℝ] ℝ)) := inferInstance

/-- The normed space of continuous linear forms, named to help instance search. -/
noncomputable local instance bracketAssignmentCovNormedSpaceDual :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

/-- The normed space of continuous bilinear forms, named to help instance search. -/
noncomputable local instance bracketAssignmentCovNormedSpaceDoubleDual :
    NormedSpace ℝ (E →L[ℝ] (E →L[ℝ] ℝ)) := inferInstance

/-- A map satisfying the axioms of an assignment of covariations maps every smooth bilinear form to
a version of its covariation. -/
private lemma isManifoldCovariation_of_assignment (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) {B : SmoothBilinearForm I S → ℝ≥0 → Ω → ℝ}
    (hB : IsCovariationAssignment I 𝓕 P X B) (b : SmoothBilinearForm I S) :
    IsManifoldCovariation I 𝓕 P X b (B b) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : Nonempty S := ⟨X 0 ω₀⟩
  obtain ⟨q, hq1, hq⟩ := BracketVersions.exists_plateaus (I := I) (S := S) b
  obtain ⟨V, hV⟩ := BracketVersions.existence h𝓕 hX hq1 hq
  have hqkeep := hq
  choose N a f g hrep using hq
  have hexT : ∀ n (i : Fin (N n)), ∃ T : SmoothBilinearForm I S,
      ∀ (x : S) (u v : TangentSpace I x),
        T x u v = mvfderiv I (f n i) x u * mvfderiv I (g n i) x v :=
    fun n i ↦ exists_smoothBilinearForm_eq_mvfderiv_mul (f n i) (g n i)
  choose T hT using hexT
  have hTensor : ∀ n (i : Fin (N n)), IsSemimartingaleCovariation 𝓕 P
      (fun t ω ↦ f n i (X t ω)) (fun t ω ↦ g n i (X t ω)) (B (T n i)) := by
    intro n i
    exact hB.tensor (f n i) (g n i) (T n i) (tensor_condition (f n i) (g n i) (T n i) (hT n i))
  have hbn_sum : ∀ n, FormBundles.mulTwo (q n) b =
      ∑ i : Fin (N n), FormBundles.mulTwo (a n i) (T n i) :=
    fun n ↦ mulTwo_eq_sum (q n) b (a n) (f n) (g n) (T n) (hrep n) (hT n)
  have h1 : ∀ n, Indistinguishable P
      (finiteVariationIntegral (fun t ω ↦ q n (X t ω)) (B b))
      (finiteVariationIntegral (fun t ω ↦ q n (X t ω)) V) := by
    intro n
    let bn : SmoothBilinearForm I S := FormBundles.mulTwo (q n) b
    let dn : Fin (N n) → SmoothBilinearForm I S := fun i ↦ FormBundles.mulTwo (a n i) (T n i)
    have hbn_def : Indistinguishable P (B bn)
        (finiteVariationIntegral (fun t ω ↦ q n (X t ω)) (B b)) := by
      have h := hB.smul (q n) b bn (fun x ↦ rfl)
      simpa [bn] using h
    have hsumB : Indistinguishable P (B bn)
        (fun t ω ↦ ∑ i : Fin (N n), B (dn i) t ω) := by
      rw [show bn = ∑ i : Fin (N n), dn i from hbn_sum n]
      exact assignment_add_sum hB dn Finset.univ
    have hsmul : ∀ i : Fin (N n), Indistinguishable P (B (dn i))
        (finiteVariationIntegral (fun s ω ↦ a n i (X s ω)) (B (T n i))) := by
      intro i
      exact hB.smul (a n i) (T n i) (dn i) (fun x ↦ rfl)
    have hsumsmul : Indistinguishable P
        (fun t ω ↦ ∑ i : Fin (N n), B (dn i) t ω)
        (fun t ω ↦ ∑ i : Fin (N n),
          finiteVariationIntegral (fun s ω ↦ a n i (X s ω)) (B (T n i)) t ω) :=
      indistinguishable_finset_sum Finset.univ hsmul
    have hVint := hV.integral_eq (N n) (q n) (a n) (f n) (g n)
      (fun i ↦ B (T n i)) (hrep n) (hTensor n)
    exact hbn_def.symm.trans (hsumB.trans (hsumsmul.trans hVint.symm))
  have hone : Indistinguishable P (B b)
      (finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) (B b)) := by
    have h := hB.smul (1 : C^∞⟮I, S; ℝ⟯) b b (fun x ↦ by simp)
    simpa using h
  have hind : Indistinguishable P (B b) V := by
    filter_upwards [hX.continuous, hV.continuous, hV.zero, hV.hasLocallyFiniteVariation,
      ae_all_iff.2 h1, hone] with ω cX cV zV vV hqn honeω t
    obtain ⟨M, hM⟩ := hq1 ((fun s ↦ X s ω) '' Set.Icc 0 t) (isCompact_Icc.image cX)
    have hqM : ∀ s, 0 < s → s ≤ t → q M (X s ω) = 1 := fun s hs0 hst ↦
      hM M le_rfl _ ⟨s, ⟨zero_le, hst⟩, rfl⟩
    have hB_path : finiteVariationIntegral (fun t ω ↦ q M (X t ω)) (B b) t ω
        = finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) (B b) t ω := by
      simp only [finiteVariationIntegral]
      exact pathIntegral_congr (fun s ↦ B b s ω) (fun s hs0 hst ↦ hqM s hs0 hst)
    have hV_path : finiteVariationIntegral (fun t ω ↦ q M (X t ω)) V t ω
        = finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) V t ω := by
      simp only [finiteVariationIntegral]
      exact pathIntegral_congr (fun s ↦ V s ω) (fun s hs0 hst ↦ hqM s hs0 hst)
    have hV_one : finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) V t ω = V t ω := by
      simp only [finiteVariationIntegral]
      rw [(pathIntegral_spec vV cV.isRightContinuous).2.1 t, zV, sub_zero]
    calc
      B b t ω = finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) (B b) t ω := honeω t
      _ = finiteVariationIntegral (fun t ω ↦ q M (X t ω)) (B b) t ω := hB_path.symm
      _ = finiteVariationIntegral (fun t ω ↦ q M (X t ω)) V t ω := hqn M t
      _ = finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) V t ω := hV_path
      _ = V t ω := hV_one
  have hstrong : StronglyAdapted 𝓕 (B b) :=
    stronglyAdapted_of_indistinguishable h𝓕 hV.adapted.stronglyAdapted hind.symm
  exact (BracketVersions.version_iff h𝓕 hq1 hqkeep hV).2 ⟨hstrong.adapted, hind⟩

/-- A map sending every smooth bilinear form to a version of its covariation satisfies the axioms of
an assignment. -/
private lemma isCovariationAssignment_of_isManifoldCovariation (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    {B : SmoothBilinearForm I S → ℝ≥0 → Ω → ℝ}
    (hB : ∀ b : SmoothBilinearForm I S, IsManifoldCovariation I 𝓕 P X b (B b)) :
    IsCovariationAssignment I 𝓕 P X B := by
  refine ⟨fun b ↦ (hB b).hasLocallyFiniteVariation, ?_, ?_, ?_⟩
  · intro b b'
    have h := isManifoldCovariation_smul_add_smul h𝓕 (hB b) (hB b') 1 1
    have h' : IsManifoldCovariation I 𝓕 P X (b + b')
        (fun t ω ↦ B b t ω + B b' t ω) := by
      simpa using h
    obtain ⟨-, huniq⟩ := exists_isManifoldCovariation_and_unique h𝓕 hX (b + b')
    exact ((huniq (B (b + b')) (fun t ω ↦ B b t ω + B b' t ω) (hB (b + b'))).mp h').2.symm
  · intro f g b hb
    have hbeq : (tensorForm I (fun x ↦ mvfderiv I f x) (fun x ↦ mvfderiv I g x)) = ⇑b :=
      funext fun x ↦ (hb x).symm
    rw [← isManifoldCovariation_tensorForm_iff h𝓕 hX f g (B b), hbeq]
    exact hB b
  · intro f b b' hb'
    have h := isManifoldCovariation_smul_iff h𝓕 (hB b) f (B b')
    have hleft : IsManifoldCovariation I 𝓕 P X (fun x ↦ f x • b x) (B b') := by
      have hb'eq : (fun x ↦ f x • b x) = ⇑b' := funext fun x ↦ (hb' x).symm
      rw [hb'eq]
      exact hB b'
    exact (h.mp hleft).2

end Covariation

end BracketAssignment

/-! ### Target -/

section Target

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 35.1, last sentence: the map `b ↦ b[X]` is determined almost surely by
(i), (ii) and its linearity. A map `B` from bilinear forms to processes of locally finite variation
is additive and satisfies (i) and (ii) iff `B(b)` is a version of `b[X]` for every `b`. So two such
maps agree almost surely, at all times together, for each `b`. -/
theorem isCovariationAssignment_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (B : SmoothBilinearForm I S → ℝ≥0 → Ω → ℝ) :
    IsCovariationAssignment I 𝓕 P X B ↔ ∀ b : SmoothBilinearForm I S, IsManifoldCovariation I 𝓕 P X b (B b) :=
  ⟨fun hB b ↦ BracketAssignment.isManifoldCovariation_of_assignment h𝓕 hX hB b,
    fun hB ↦ BracketAssignment.isCovariationAssignment_of_isManifoldCovariation h𝓕 hX hB⟩

end Target

end Kallenberg.Internal.StochasticGeometry
