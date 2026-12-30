/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
import Kallenberg.Internal.StochasticGeometry.AtlasSeries
import Kallenberg.Internal.StochasticGeometry.BracketVersions
import Kallenberg.Internal.StochasticGeometry.FormBundles

/-! # Auxiliary results: Linear combinations, tensors and multiplication

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus
open Kallenberg.Internal.StochasticEquations

attribute [local instance] isLocallyFiniteMeasure_pathVariationMeasure

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace BracketAlgebra

/-! ### General helper lemmas -/

/-- The Stieltjes integral of the constant function `1` against a process that starts at `0` is the
process itself. -/
private lemma finiteVariationIntegral_one_eq_self {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {V : ℝ≥0 → Ω → ℝ} (hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω)
    (hV0 : ∀ᵐ ω ∂P, V 0 ω = 0) (hVv : HasLocallyFiniteVariation P V) :
    Indistinguishable P (finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) V) V := by
  filter_upwards [hVc, hV0, hVv] with ω hc h0 hv t
  simp only [finiteVariationIntegral]
  rw [(pathIntegral_spec hv hc.isRightContinuous).2.1 t, h0, sub_zero]

/-- Scaling an integrand scales the finite-variation integral pointwise in time. -/
private lemma finiteVariationIntegral_const_mul_integrand {Ω : Type*} {V v : ℝ≥0 → Ω → ℝ} (c : ℝ) :
    finiteVariationIntegral (fun t ω ↦ c * v t ω) V =
      fun t ω ↦ c * finiteVariationIntegral v V t ω := by
  funext t ω
  simp only [finiteVariationIntegral]
  exact pathIntegral_const_mul c (fun s ↦ v s ω) (fun s ↦ V s ω) t

/-- The finite-variation integral is linear in the integrator, for continuous integrands. -/
private lemma finiteVariationIntegral_linear_combination {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {k V V' : ℝ≥0 → Ω → ℝ} {c c' : ℝ}
    (hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) (hVv : HasLocallyFiniteVariation P V)
    (hVc' : ∀ᵐ ω ∂P, Continuous fun t ↦ V' t ω) (hVv' : HasLocallyFiniteVariation P V')
    (hk : ∀ᵐ ω ∂P, Continuous fun t ↦ k t ω) :
    Indistinguishable P (finiteVariationIntegral k fun t ω ↦ c * V t ω + c' * V' t ω)
      fun t ω ↦ c * finiteVariationIntegral k V t ω + c' * finiteVariationIntegral k V' t ω := by
  filter_upwards [hVc, hVv, hVc', hVv', hk] with ω hc hv hc' hv' hkω t
  simp only [finiteVariationIntegral]
  have h1 := locallyBoundedVariationOn_const_mul hv c
  have h2 := locallyBoundedVariationOn_const_mul hv' c'
  have hi1 : IntegrableOn (fun s ↦ k s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ c * V s ω) :=
    hkω.integrableOn_Ioc
  have hi2 : IntegrableOn (fun s ↦ k s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ c' * V' s ω) :=
    hkω.integrableOn_Ioc
  rw [pathIntegral_add_integrator h1 (hc.isRightContinuous.const_smul c) h2
      (hc'.isRightContinuous.const_smul c') hi1 hi2,
    pathIntegral_const_mul_integrator c (fun s ↦ k s ω) hv hc.isRightContinuous t,
    pathIntegral_const_mul_integrator c' (fun s ↦ k s ω) hv' hc'.isRightContinuous t]

/-- If two processes pass all prefix tests of a partition of unity, then they are indistinguishable.
-/
private lemma indistinguishable_of_prefix_tests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {p : ℕ → C^∞⟮I, S; ℝ⟯}
    (hsum : ∀ K : Set S, IsCompact K → ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ K, ∑ r ∈ Finset.range m, p r x = 1)
    {X : ℝ≥0 → Ω → S} (hX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    {V V' : ℝ≥0 → Ω → ℝ}
    (hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) (hV0 : ∀ᵐ ω ∂P, V 0 ω = 0)
    (hVv : HasLocallyFiniteVariation P V)
    (hV'c : ∀ᵐ ω ∂P, Continuous fun t ↦ V' t ω) (hV'0 : ∀ᵐ ω ∂P, V' 0 ω = 0)
    (hV'v : HasLocallyFiniteVariation P V')
    (h : ∀ m, Indistinguishable P
      (finiteVariationIntegral (fun t ω ↦ (∑ r ∈ Finset.range m, p r) (X t ω)) V)
      (finiteVariationIntegral (fun t ω ↦ (∑ r ∈ Finset.range m, p r) (X t ω)) V')) :
    Indistinguishable P V V' := by
  filter_upwards [hX, hVc, hV0, hVv, hV'c, hV'0, hV'v, ae_all_iff.2 h] with
    ω hXω hc h0 hv hc' h0' hv' hω t
  obtain ⟨N, hN⟩ := hsum ((fun s ↦ X s ω) '' Set.Icc 0 t) (isCompact_Icc.image hXω)
  have hq : ∀ s ≤ t, (∑ r ∈ Finset.range N, p r) (X s ω) = 1 := by
    intro s hs
    rw [BracketVersions.prefix_apply]
    exact hN N le_rfl (X s ω) ⟨s, ⟨zero_le, hs⟩, rfl⟩
  have h1 : finiteVariationIntegral (fun t ω ↦ (∑ r ∈ Finset.range N, p r) (X t ω)) V t ω =
      V t ω := by
    simp only [finiteVariationIntegral]
    rw [pathIntegral_congr (fun s ↦ V s ω) (fun s _ hs ↦ hq s hs),
      (pathIntegral_spec hv hc.isRightContinuous).2.1 t, h0, sub_zero]
  have h2 : finiteVariationIntegral (fun t ω ↦ (∑ r ∈ Finset.range N, p r) (X t ω)) V' t ω =
      V' t ω := by
    simp only [finiteVariationIntegral]
    rw [pathIntegral_congr (fun s ↦ V' s ω) (fun s _ hs ↦ hq s hs),
      (pathIntegral_spec hv' hc'.isRightContinuous).2.1 t, h0', sub_zero]
  exact h1.symm.trans ((hω N t).trans h2)

end BracketAlgebra

/-! ### Covariation of a smooth bilinear form -/

section Covariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 35.1 (i): `(df ⊗ dg)[X] = [f(X), g(X)]`: the two sides have the same
versions. -/
theorem isManifoldCovariation_tensorForm_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (f g : C^∞⟮I, S; ℝ⟯) (V : ℝ≥0 → Ω → ℝ) :
    IsManifoldCovariation I 𝓕 P X (tensorForm I (fun x ↦ mvfderiv I f x) fun x ↦ mvfderiv I g x) V ↔
      IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ g (X t ω)) V := by
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) f
  obtain ⟨β, hβ⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) g
  obtain ⟨b, hb⟩ := exists_smoothBilinearForm_eq_tensorForm (I := I) (S := S) α β
  have hbt : (tensorForm I (fun x ↦ mvfderiv I f x) (fun x ↦ mvfderiv I g x)) =
      (b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
    funext x
    ext u v
    rw [((hb x).2) u v, hα x, hβ x]
    rfl
  have hsum_one : ∀ (x : S) (u v : TangentSpace I x),
      b x u v = ∑ i : Fin 1, (1 : C^∞⟮I, S; ℝ⟯) x *
        (mvfderiv I f x u * mvfderiv I g x v) := by
    intro x u v
    rw [Fin.sum_univ_one]
    change b x u v = (1 : ℝ) * (mvfderiv I f x u * mvfderiv I g x v)
    rw [one_mul]
    have hαx := hα x
    have hβx := hβ x
    simpa [hαx, hβx] using (hb x).2 u v
  have hiff := (isManifoldCovariation_iff_of_eq_sum h𝓕 hX hsum_one).2
  obtain ⟨⟨C0, hC0⟩, -⟩ := exists_isSemimartingaleCovariation_and_unique h𝓕
    (hX.isContinuousSemimartingale f) (hX.isContinuousSemimartingale g)
  have hC0integral : Indistinguishable P
      (finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) C0) C0 :=
    BracketAlgebra.finiteVariationIntegral_one_eq_self
      (Kallenberg.Internal.StochasticEquations.IsSemimartingaleCovariation.continuous hC0)
      (Kallenberg.Internal.StochasticEquations.IsSemimartingaleCovariation.zero_time hC0)
      (Kallenberg.Internal.StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation hC0)
  constructor
  · intro hV
    rw [hbt] at hV
    have hV' := (hiff (fun _ : Fin 1 ↦ C0) (fun _ ↦ hC0) V).mp hV
    have hone : (fun s ω ↦ (1 : C^∞⟮I, S; ℝ⟯) (X s ω)) = fun _ _ ↦ (1 : ℝ) := by
      funext s ω
      rfl
    have hsum_ind : Indistinguishable P V
        (fun t ω ↦ ∑ i : Fin 1, finiteVariationIntegral
          (fun s ω ↦ (1 : C^∞⟮I, S; ℝ⟯) (X s ω)) C0 t ω) := by
      filter_upwards [hV'.2] with ω hω t
      simpa using hω t
    have hsum_eq : (fun t ω ↦ ∑ i : Fin 1, finiteVariationIntegral
        (fun s ω ↦ (1 : C^∞⟮I, S; ℝ⟯) (X s ω)) C0 t ω) =
        finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) C0 := by
      funext t ω
      rw [Fin.sum_univ_one, hone]
    rw [hsum_eq] at hsum_ind
    exact isSemimartingaleCovariation_congr h𝓕 hC0 (Indistinguishable.refl P _)
      (Indistinguishable.refl P _) (hsum_ind.trans hC0integral).symm
  · intro hC
    rw [hbt]
    refine (hiff (fun _ : Fin 1 ↦ V) (fun _ ↦ hC) V).mpr ⟨IsSemimartingaleCovariation.adapted hC, ?_⟩
    have hone : (fun s ω ↦ (1 : C^∞⟮I, S; ℝ⟯) (X s ω)) = fun _ _ ↦ (1 : ℝ) := by
      funext s ω
      rfl
    have hsum_eq : (fun t ω ↦ ∑ i : Fin 1, finiteVariationIntegral
        (fun s ω ↦ (1 : C^∞⟮I, S; ℝ⟯) (X s ω)) V t ω) =
        finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) V := by
      funext t ω
      rw [Fin.sum_univ_one, hone]
    rw [hsum_eq]
    exact (BracketAlgebra.finiteVariationIntegral_one_eq_self
      (Kallenberg.Internal.StochasticEquations.IsSemimartingaleCovariation.continuous hC)
      (Kallenberg.Internal.StochasticEquations.IsSemimartingaleCovariation.zero_time hC)
      (Kallenberg.Internal.StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation hC)).symm

/-- [kallenberg2021], Theorem 35.1, linearity: `(c b + c' b')[X] = c b[X] + c' b'[X]`, for real
numbers `c` and `c'`. -/
theorem isManifoldCovariation_smul_add_smul (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {b b' : SmoothBilinearForm I S} {V V' : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation I 𝓕 P X b V) (hV' : IsManifoldCovariation I 𝓕 P X b' V') (c c' : ℝ) :
    IsManifoldCovariation I 𝓕 P X (c • b + c' • b') fun t ω ↦ c * V t ω + c' * V' t ω := by
  have hX : IsManifoldSemimartingale I 𝓕 P X := hV.isManifoldSemimartingale
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : Nonempty S := ⟨X 0 ω₀⟩
  obtain ⟨p, z, F, hp0, hps, hF, hsum⟩ := AtlasSeries.atlas (I := I) (S := S)
  let q : ℕ → C^∞⟮I, S; ℝ⟯ := fun m ↦ ∑ r ∈ Finset.range m, p r
  have hq_apply : ∀ m x, q m x = ∑ r ∈ Finset.range m, p r x :=
    fun m x ↦ BracketVersions.prefix_apply p m x
  have hq1 : ∀ K : Set S, IsCompact K → ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ K, q n x = 1 := by
    intro K hK
    obtain ⟨M, hM⟩ := hsum K hK
    exact ⟨M, fun n hn x hx ↦ (hq_apply n x).trans (hM n hn x hx)⟩
  have hrep_b : ∀ m, ∃ (N : ℕ) (a f g : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u v : TangentSpace I x),
      q m x * b x u v = ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v) :=
    fun m ↦ BracketVersions.prefixRep (fun r ↦ (hps r).2) hF b m
  have hrep_b' : ∀ m, ∃ (N : ℕ) (a f g : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u v : TangentSpace I x),
      q m x * b' x u v = ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v) :=
    fun m ↦ BracketVersions.prefixRep (fun r ↦ (hps r).2) hF b' m
  have hqrep : ∀ m, ∃ (N : ℕ) (a f g : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u v : TangentSpace I x),
      q m x * (c • b + c' • b') x u v =
        ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v) := by
    intro m
    obtain ⟨N, a, f, g, hb⟩ := hrep_b m
    obtain ⟨N', a', f', g', hb'⟩ := hrep_b' m
    let e := Fintype.equivFin (Fin N ⊕ Fin N')
    let aC : Fin (Fintype.card (Fin N ⊕ Fin N')) → C^∞⟮I, S; ℝ⟯ := fun k ↦
      match e.symm k with
      | Sum.inl i => c • a i
      | Sum.inr j => c' • a' j
    let fC : Fin (Fintype.card (Fin N ⊕ Fin N')) → C^∞⟮I, S; ℝ⟯ := fun k ↦
      match e.symm k with
      | Sum.inl i => f i
      | Sum.inr j => f' j
    let gC : Fin (Fintype.card (Fin N ⊕ Fin N')) → C^∞⟮I, S; ℝ⟯ := fun k ↦
      match e.symm k with
      | Sum.inl i => g i
      | Sum.inr j => g' j
    refine ⟨Fintype.card (Fin N ⊕ Fin N'), aC, fC, gC, fun x u v ↦ ?_⟩
    let gc : Fin N ⊕ Fin N' → ℝ := fun t ↦
      match t with
      | Sum.inl i => (c • a i) x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v)
      | Sum.inr j => (c' • a' j) x * (mvfderiv I (f' j) x u * mvfderiv I (g' j) x v)
    have hcomp_lhs : (∑ k, aC k x * (mvfderiv I (fC k) x u * mvfderiv I (gC k) x v)) =
        ∑ k, gc (e.symm k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases h : e.symm k with i | j <;> simp [aC, fC, gC, gc, h]
    have hcomp : (∑ k, aC k x * (mvfderiv I (fC k) x u * mvfderiv I (gC k) x v)) =
        ∑ t : Fin N ⊕ Fin N', gc t :=
      hcomp_lhs.trans (e.symm.sum_comp gc)
    calc
      q m x * ((c • b + c' • b') x) u v
          = c * (q m x * b x u v) + c' * (q m x * b' x u v) := by
              rw [show ((c • b + c' • b') x) u v = c * (b x u v) + c' * (b' x u v) from rfl]
              ring
      _ = c * (∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v)) +
            c' * (∑ j, a' j x * (mvfderiv I (f' j) x u * mvfderiv I (g' j) x v)) := by
              rw [hb x u v, hb' x u v]
      _ = ∑ k, aC k x * (mvfderiv I (fC k) x u * mvfderiv I (gC k) x v) := by
              rw [hcomp, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                dsimp only [gc]
                rw [show (c • a i) x = c * a i x from rfl]
                ring
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                dsimp only [gc]
                rw [show (c' • a' j) x = c' * a' j x from rfl]
                ring
  obtain ⟨W₀, hW₀⟩ := BracketVersions.existence h𝓕 hX hq1 hqrep
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ c * V t ω + c' * V' t ω
  have hprefix : ∀ m, Indistinguishable P
      (finiteVariationIntegral (fun t ω ↦ q m (X t ω)) W₀)
      (finiteVariationIntegral (fun t ω ↦ q m (X t ω)) W) := by
    intro m
    obtain ⟨N, a, f, g, hb⟩ := hrep_b m
    obtain ⟨N', a', f', g', hb'⟩ := hrep_b' m
    choose C hC using fun i ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕
      (hX.isContinuousSemimartingale (f i)) (hX.isContinuousSemimartingale (g i))).1
    choose C' hC' using fun j ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕
      (hX.isContinuousSemimartingale (f' j)) (hX.isContinuousSemimartingale (g' j))).1
    have h1 := hV.integral_eq N (q m) a f g C hb hC
    have h2 := hV'.integral_eq N' (q m) a' f' g' C' hb' hC'
    let aC : Fin N ⊕ Fin N' → C^∞⟮I, S; ℝ⟯ := fun t ↦
      match t with
      | Sum.inl i => c • a i
      | Sum.inr j => c' • a' j
    let fC : Fin N ⊕ Fin N' → C^∞⟮I, S; ℝ⟯ := fun t ↦
      match t with
      | Sum.inl i => f i
      | Sum.inr j => f' j
    let gC : Fin N ⊕ Fin N' → C^∞⟮I, S; ℝ⟯ := fun t ↦
      match t with
      | Sum.inl i => g i
      | Sum.inr j => g' j
    let CC : Fin N ⊕ Fin N' → ℝ≥0 → Ω → ℝ := fun t ↦
      match t with
      | Sum.inl i => C i
      | Sum.inr j => C' j
    have hCcomb : ∀ t, IsSemimartingaleCovariation 𝓕 P
        (fun τ ω ↦ fC t (X τ ω)) (fun τ ω ↦ gC t (X τ ω)) (CC t) := by
      rintro (i | j)
      · exact hC i
      · exact hC' j
    have hrep_comb : ∀ (x : S) (u v : TangentSpace I x),
        q m x * ((c • b + c' • b') x) u v =
          ∑ t, aC t x * (mvfderiv I (fC t) x u * mvfderiv I (gC t) x v) := by
      intro x u v
      calc
        q m x * ((c • b + c' • b') x) u v
            = c * (q m x * b x u v) + c' * (q m x * b' x u v) := by
                rw [show ((c • b + c' • b') x) u v = c * (b x u v) + c' * (b' x u v) from rfl]
                ring
        _ = c * (∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v)) +
              c' * (∑ j, a' j x * (mvfderiv I (f' j) x u * mvfderiv I (g' j) x v)) := by
                rw [hb x u v, hb' x u v]
        _ = ∑ t, aC t x * (mvfderiv I (fC t) x u * mvfderiv I (gC t) x v) := by
                rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
                congr 1
                · refine Finset.sum_congr rfl fun i _ ↦ ?_
                  dsimp only [aC, fC, gC]
                  rw [show (c • a i) x = c * a i x from rfl]
                  ring
                · refine Finset.sum_congr rfl fun j _ ↦ ?_
                  dsimp only [aC, fC, gC]
                  rw [show (c' • a' j) x = c' * a' j x from rfl]
                  ring
    have h3 := BracketVersions.integral_eq hW₀ (k := q m) (a := aC) (f := fC) (g := gC)
      (C := CC) hrep_comb hCcomb
    have hsum_comb_eq : (fun t ω ↦ ∑ s : Fin N ⊕ Fin N',
        finiteVariationIntegral (fun τ ω ↦ aC s (X τ ω)) (CC s) t ω) =
        fun t ω ↦ c * (∑ i, finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (C i) t ω) +
          c' * (∑ j, finiteVariationIntegral (fun s ω ↦ a' j (X s ω)) (C' j) t ω) := by
      funext t ω
      rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [aC, CC]
        exact congrFun (congrFun (BracketAlgebra.finiteVariationIntegral_const_mul_integrand
          (V := C i) (v := fun s ω ↦ a i (X s ω)) c) t) ω
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [aC, CC]
        exact congrFun (congrFun (BracketAlgebra.finiteVariationIntegral_const_mul_integrand
          (V := C' j) (v := fun s ω ↦ a' j (X s ω)) c') t) ω
    rw [hsum_comb_eq] at h3
    have hsum1 : Indistinguishable P
        (fun t ω ↦ c * (∑ i, finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (C i) t ω) +
          c' * (∑ j, finiteVariationIntegral (fun s ω ↦ a' j (X s ω)) (C' j) t ω))
        (fun t ω ↦ c * finiteVariationIntegral (fun s ω ↦ q m (X s ω)) V t ω +
          c' * finiteVariationIntegral (fun s ω ↦ q m (X s ω)) V' t ω) := by
      filter_upwards [h1, h2] with ω h1ω h2ω t
      rw [h1ω t, h2ω t]
    have hlin := BracketAlgebra.finiteVariationIntegral_linear_combination (P := P)
      (k := fun t ω ↦ q m (X t ω)) (V := V) (V' := V') (c := c) (c' := c')
      hV.continuous hV.hasLocallyFiniteVariation hV'.continuous hV'.hasLocallyFiniteVariation
      (FiniteBracket.continuous_comp hX (q m))
    exact h3.trans (hsum1.trans hlin.symm)
  have hW₀W : Indistinguishable P W₀ W :=
    BracketAlgebra.indistinguishable_of_prefix_tests hsum hX.continuous hW₀.continuous hW₀.zero
      hW₀.hasLocallyFiniteVariation (by
        filter_upwards [hV.continuous, hV'.continuous] with ω hc hc'
        exact (continuous_const.mul hc).add (continuous_const.mul hc')) (by
        filter_upwards [hV.zero, hV'.zero] with ω h0 h0'
        dsimp only [W]
        rw [h0, h0', mul_zero, mul_zero, add_zero]) (by
        filter_upwards [hV.hasLocallyFiniteVariation, hV'.hasLocallyFiniteVariation] with ω hv hv'
        exact locallyBoundedVariationOn_add (locallyBoundedVariationOn_const_mul hv c)
          (locallyBoundedVariationOn_const_mul hv' c')) hprefix
  have hWad : Adapted 𝓕 W := by
    intro t
    exact ((hV.adapted t).const_mul c).add ((hV'.adapted t).const_mul c')
  exact FiniteBracket.congr hW₀ hWad hW₀W.symm

/-- [kallenberg2021], Theorem 35.1 (ii): `(f b)[X] = f(X) · b[X]`, a Stieltjes integral along the
path, for almost every `ω`. Here `V = b[X]`. -/
theorem isManifoldCovariation_smul_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {b : SmoothBilinearForm I S} {V : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation I 𝓕 P X b V) (f : C^∞⟮I, S; ℝ⟯) (W : ℝ≥0 → Ω → ℝ) :
    IsManifoldCovariation I 𝓕 P X (fun x ↦ f x • b x) W ↔
      Adapted 𝓕 W ∧ Indistinguishable P W (finiteVariationIntegral (fun t ω ↦ f (X t ω)) V) := by
  have hX : IsManifoldSemimartingale I 𝓕 P X := hV.isManifoldSemimartingale
  let bnew : SmoothBilinearForm I S := FormBundles.mulTwo f b
  change IsManifoldCovariation I 𝓕 P X bnew W ↔
    Adapted 𝓕 W ∧ Indistinguishable P W (finiteVariationIntegral (fun t ω ↦ f (X t ω)) V)
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : Nonempty S := ⟨X 0 ω₀⟩
  obtain ⟨p, z, F, hp0, hps, hF, hsum⟩ := AtlasSeries.atlas (I := I) (S := S)
  let q : ℕ → C^∞⟮I, S; ℝ⟯ := fun m ↦ ∑ r ∈ Finset.range m, p r
  have hq_apply : ∀ m x, q m x = ∑ r ∈ Finset.range m, p r x :=
    fun m x ↦ BracketVersions.prefix_apply p m x
  have hq1 : ∀ K : Set S, IsCompact K → ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ K, q n x = 1 := by
    intro K hK
    obtain ⟨M, hM⟩ := hsum K hK
    exact ⟨M, fun n hn x hx ↦ (hq_apply n x).trans (hM n hn x hx)⟩
  have hrep_b : ∀ m, ∃ (N : ℕ) (a f' g' : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u v : TangentSpace I x),
      q m x * b x u v = ∑ i, a i x * (mvfderiv I (f' i) x u * mvfderiv I (g' i) x v) :=
    fun m ↦ BracketVersions.prefixRep (fun r ↦ (hps r).2) hF b m
  have hqrep : ∀ m, ∃ (N : ℕ) (a f' g' : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u v : TangentSpace I x),
      q m x * bnew x u v = ∑ i, a i x * (mvfderiv I (f' i) x u * mvfderiv I (g' i) x v) := by
    intro m
    obtain ⟨N, a, f', g', hb⟩ := hrep_b m
    refine ⟨N, fun i ↦ f * a i, f', g', fun x u v ↦ ?_⟩
    calc
      q m x * bnew x u v = q m x * (f x * (b x u v)) := by
        rw [show bnew x u v = f x * (b x u v) by simp [bnew, FormBundles.mulTwo_apply]]
      _ = f x * (q m x * b x u v) := by ring
      _ = f x * (∑ i, a i x * (mvfderiv I (f' i) x u * mvfderiv I (g' i) x v)) := by
        rw [hb x u v]
      _ = ∑ i, (f * a i) x * (mvfderiv I (f' i) x u * mvfderiv I (g' i) x v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (f * a i) x = f x * a i x from rfl]
        ring
  obtain ⟨W₀, hW₀⟩ := BracketVersions.existence h𝓕 hX hq1 hqrep
  let V' : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun t ω ↦ f (X t ω)) V
  have hfX_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ f (X t ω) := FiniteBracket.continuous_comp hX f
  have hV'c : ∀ᵐ ω ∂P, Continuous fun t ↦ V' t ω := by
    filter_upwards [hV.continuous, hV.hasLocallyFiniteVariation, hfX_cont] with ω hc hv hfω
    simpa [V', finiteVariationIntegral] using
      continuous_pathIntegral (x := fun t ↦ V t ω) (v := fun t ↦ f (X t ω)) hv hc
        (fun t ↦ hfω.integrableOn_Ioc (b := t))
  have hV'0 : ∀ᵐ ω ∂P, V' 0 ω = 0 := by
    filter_upwards with ω
    simp only [V', finiteVariationIntegral]
    exact pathIntegral_zero_time _ _
  have hV'v : HasLocallyFiniteVariation P V' := by
    filter_upwards [hV.continuous, hV.hasLocallyFiniteVariation, hfX_cont] with ω hc hv hfω
    simpa [V', finiteVariationIntegral] using
      locallyBoundedVariationOn_pathIntegral (x := fun t ↦ V t ω) (v := fun t ↦ f (X t ω))
        hv hc.isRightContinuous (fun t ↦ hfω.integrableOn_Ioc (b := t))
  have hprefix : ∀ m, Indistinguishable P
      (finiteVariationIntegral (fun t ω ↦ q m (X t ω)) W₀)
      (finiteVariationIntegral (fun t ω ↦ q m (X t ω)) V') := by
    intro m
    obtain ⟨N, a, f', g', hb⟩ := hrep_b m
    choose C hC using fun i ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕
      (hX.isContinuousSemimartingale (f' i)) (hX.isContinuousSemimartingale (g' i))).1
    have h1 := hV.integral_eq N (q m) a f' g' C hb hC
    have hbnew : ∀ (x : S) (u v : TangentSpace I x),
        q m x * bnew x u v = ∑ i, (f * a i) x *
          (mvfderiv I (f' i) x u * mvfderiv I (g' i) x v) := by
      intro x u v
      calc
        q m x * bnew x u v = q m x * (f x * (b x u v)) := by
          rw [show bnew x u v = f x * (b x u v) by simp [bnew, FormBundles.mulTwo_apply]]
        _ = f x * (q m x * b x u v) := by ring
        _ = f x * (∑ i, a i x * (mvfderiv I (f' i) x u * mvfderiv I (g' i) x v)) := by
          rw [hb x u v]
        _ = ∑ i, (f * a i) x * (mvfderiv I (f' i) x u * mvfderiv I (g' i) x v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show (f * a i) x = f x * a i x from rfl]
          ring
    have hrep_fb : ∀ (x : S) (u v : TangentSpace I x),
        (q m * f) x * b x u v = ∑ i, (f * a i) x *
          (mvfderiv I (f' i) x u * mvfderiv I (g' i) x v) := by
      intro x u v
      rw [show (q m * f) x = q m x * f x from rfl]
      calc
        q m x * f x * b x u v = q m x * (f x * (b x u v)) := by ring
        _ = q m x * bnew x u v := by
          rw [show bnew x u v = f x * (b x u v) by simp [bnew, FormBundles.mulTwo_apply]]
        _ = ∑ i, (f * a i) x * (mvfderiv I (f' i) x u * mvfderiv I (g' i) x v) := hbnew x u v
    have h2 := hV.integral_eq N (q m * f) (fun i ↦ f * a i) f' g' C hrep_fb hC
    have h3 := BracketVersions.integral_eq hW₀ (k := q m) (a := fun i ↦ f * a i)
      (f := f') (g := g') (C := C) hbnew hC
    have hassoc := FiniteBracket.association (A := V) (f := fun t ω ↦ f (X t ω))
      (g := fun t ω ↦ q m (X t ω)) hV.continuous hV.hasLocallyFiniteVariation hfX_cont
      (FiniteBracket.continuous_comp hX (q m))
    have hassoc' : Indistinguishable P
        (finiteVariationIntegral (fun t ω ↦ q m (X t ω)) V')
        (finiteVariationIntegral (fun t ω ↦ (q m * f) (X t ω)) V) := by
      filter_upwards [hassoc] with ω hω t
      exact hω t
    exact (h3.trans h2.symm).trans hassoc'.symm
  have hW₀V' : Indistinguishable P W₀ V' :=
    BracketAlgebra.indistinguishable_of_prefix_tests hsum hX.continuous hW₀.continuous hW₀.zero
      hW₀.hasLocallyFiniteVariation hV'c hV'0 hV'v hprefix
  have hver : IsManifoldCovariation I 𝓕 P X bnew W ↔
      Adapted 𝓕 W ∧ Indistinguishable P W W₀ :=
    BracketVersions.version_iff h𝓕 hq1 hqrep hW₀
  rw [hver]
  constructor
  · rintro ⟨had, hind⟩
    exact ⟨had, hind.trans hW₀V'⟩
  · rintro ⟨had, hind⟩
    exact ⟨had, hind.trans hW₀V'.symm⟩

end Covariation

end Kallenberg.Internal.StochasticGeometry
