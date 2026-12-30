/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.IntegralOrder
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationConstruction
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! # Auxiliary results: A common event for bracket positivity

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MatrixOrder Matrix

namespace Kallenberg.Internal.StochasticGeometry.PositiveMatrix

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [𝓕.IsRightContinuous] in
private lemma zero_decomposition :
    IsContinuousSemimartingaleDecomposition 𝓕 P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ 0) (fun _ _ ↦ 0) where
  adapted := adapted_const 𝓕 0
  isContinuousLocalMartingale :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ (0 : ℝ)) measurable_const).1
  adapted_variation := adapted_const 𝓕 0
  continuous_variation := .of_forall fun _ ↦ continuous_const
  zero_variation := .of_forall fun _ ↦ rfl
  hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
  indistinguishable := .of_forall fun _ _ ↦ by simp

private lemma semimartingale_weightedSum (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {Y : ℝ≥0 → Ω → Fin d → ℝ} (hY : IsVectorContinuousSemimartingale 𝓕 P Y)
    (S : Finset (Fin d)) (v : Fin d → ℝ) :
    IsContinuousSemimartingale 𝓕 P (fun t ω ↦ ∑ i ∈ S, v i * Y t ω i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, ?_⟩
      simpa using (zero_decomposition (P := P) (𝓕 := 𝓕))
  | @insert i S hi ih =>
      obtain ⟨M, A, hM⟩ := ih
      obtain ⟨Mi, Ai, hYi⟩ := hY i
      refine ⟨fun t ω ↦ v i * Mi t ω + M t ω, fun t ω ↦ v i * Ai t ω + A t ω, ?_⟩
      simpa only [Finset.sum_insert hi] using
        IsContinuousSemimartingaleDecomposition.add h𝓕
          (IsContinuousSemimartingaleDecomposition.const_mul (v i) hYi) hM

private lemma covariation_weightedSum_left (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {Y : ℝ≥0 → Ω → Fin d → ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsContinuousSemimartingale 𝓕 P Z) (S : Finset (Fin d)) (v : Fin d → ℝ)
    {C : Fin d → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i ∈ S, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ Y t ω i) Z (C i)) :
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ ∑ i ∈ S, v i * Y t ω i) Z
      (fun t ω ↦ ∑ i ∈ S, v i * C i t ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have hzero := isSemimartingaleCovariation_of_finiteVariation h𝓕 hZ
        (zero_decomposition (P := P) (𝓕 := 𝓕)) (.of_forall fun _ _ ↦ rfl)
      simpa using isSemimartingaleCovariation_comm.mp hzero
  | @insert i S hi ih =>
      have hlin := isSemimartingaleCovariation_linear h𝓕
        (hC i (Finset.mem_insert_self i S))
        (ih fun j hj ↦ hC j (Finset.mem_insert_of_mem hj)) (v i) 1
      simpa only [Finset.sum_insert hi, one_mul] using hlin

private lemma selfCovariation_linearCombination (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {Y : ℝ≥0 → Ω → Fin d → ℝ} (hY : IsVectorContinuousSemimartingale 𝓕 P Y)
    {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ Y t ω i) (fun t ω ↦ Y t ω j) (C i j))
    (v : Fin d → ℝ) :
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ ∑ i, v i * Y t ω i)
      (fun t ω ↦ ∑ i, v i * Y t ω i)
      (fun t ω ↦ ∑ i, ∑ j, v i * v j * C i j t ω) := by
  classical
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, v i * Y t ω i
  let D : Fin d → ℝ≥0 → Ω → ℝ := fun j t ω ↦ ∑ i, v i * C i j t ω
  have hZ : IsContinuousSemimartingale 𝓕 P Z :=
    semimartingale_weightedSum h𝓕 hY Finset.univ v
  have hleft (j : Fin d) : IsSemimartingaleCovariation 𝓕 P Z (fun t ω ↦ Y t ω j) (D j) := by
    exact covariation_weightedSum_left h𝓕 (hY j) Finset.univ v fun i _ ↦ hC i j
  have hright (j : Fin d) : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ Y t ω j) Z (D j) :=
    isSemimartingaleCovariation_comm.mp (hleft j)
  have hdouble := covariation_weightedSum_left h𝓕 hZ Finset.univ v fun j _ ↦ hright j
  change IsSemimartingaleCovariation 𝓕 P Z Z _
  convert hdouble using 1
  funext t ω
  dsimp [D]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma ae_monotone_linearCombination (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {Y : ℝ≥0 → Ω → Fin d → ℝ} (hY : IsVectorContinuousSemimartingale 𝓕 P Y)
    {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ Y t ω i) (fun t ω ↦ Y t ω j) (C i j))
    (v : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ ∑ i, ∑ j, v i * v j * C i j t ω := by
  obtain ⟨M, A, N, B, hZ, hZ', hcov⟩ := selfCovariation_linearCombination h𝓕 hY hC v
  obtain ⟨hNM, -⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hZ' hZ
  have hcov' : IsCovariation 𝓕 P M M (fun t ω ↦ ∑ i, ∑ j, v i * v j * C i j t ω) :=
    IsCovariation.congr h𝓕 hcov (.of_forall fun _ _ ↦ rfl) hNM (.of_forall fun _ _ ↦ rfl)
  exact (isCovariation_self_monotone h𝓕 hZ.isContinuousLocalMartingale).1 _ hcov'

private lemma ae_bracket_regular (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {Y : ℝ≥0 → Ω → Fin d → ℝ} (hY : IsVectorContinuousSemimartingale 𝓕 P Y)
    {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ Y t ω i) (fun t ω ↦ Y t ω j) (C i j)) :
    ∀ᵐ ω ∂P, (∀ i j, Continuous (fun t ↦ C i j t ω) ∧ C i j 0 ω = 0 ∧
      LocallyBoundedVariationOn (fun t ↦ C i j t ω) Set.univ) ∧
      ∀ i j t, C i j t ω = C j i t ω := by
  have hreg : ∀ p : Fin d × Fin d, ∀ᵐ ω ∂P,
      Continuous (fun t ↦ C p.1 p.2 t ω) ∧ C p.1 p.2 0 ω = 0 ∧
        LocallyBoundedVariationOn (fun t ↦ C p.1 p.2 t ω) Set.univ := by
    intro p
    obtain ⟨M, A, N, B, hM, hN, hcov⟩ := hC p.1 p.2
    exact hcov.continuous.and (hcov.zero.and hcov.hasLocallyFiniteVariation)
  have hsym : ∀ p : Fin d × Fin d, ∀ᵐ ω ∂P, ∀ t, C p.1 p.2 t ω = C p.2 p.1 t ω := by
    intro p
    exact (exists_isSemimartingaleCovariation_and_unique h𝓕 (hY p.1) (hY p.2)).2
      (C p.1 p.2) (C p.2 p.1) (hC p.1 p.2)
      (isSemimartingaleCovariation_comm.mp (hC p.2 p.1))
  filter_upwards [ae_all_iff.2 hreg, ae_all_iff.2 hsym] with ω hregω hsymω
  exact ⟨fun i j ↦ hregω (i, j), fun i j ↦ hsymω (i, j)⟩

private lemma nonneg_increments_of_rational {d : ℕ} {C : Fin d → Fin d → ℝ≥0 → ℝ}
    (hmono : ∀ q : Fin d → ℚ, Monotone fun t ↦
      ∑ i, ∑ j, (q i : ℝ) * (q j : ℝ) * C i j t)
    (v : Fin d → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    0 ≤ ∑ i, ∑ j, v i * v j * (C i j t - C i j s) := by
  let castVec : (Fin d → ℚ) → (Fin d → ℝ) := fun q i ↦ (q i : ℝ)
  let F : (Fin d → ℝ) → ℝ := fun w ↦ ∑ i, ∑ j, w i * w j * (C i j t - C i j s)
  have hFcont : Continuous F := by
    dsimp [F]
    fun_prop
  have hdense : DenseRange castVec := by
    change DenseRange (Pi.map fun _ : Fin d ↦ fun q : ℚ ↦ (q : ℝ))
    exact DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  have hrange : Set.range castVec ⊆ {w | 0 ≤ F w} := by
    rintro _ ⟨q, rfl⟩
    have hq : 0 ≤ F (castVec q) := by
      dsimp [F, castVec]
      simp_rw [mul_sub]
      simp only [Finset.sum_sub_distrib]
      exact sub_nonneg.mpr (hmono q hst)
    exact hq
  have hclosed : IsClosed {w | 0 ≤ F w} := isClosed_le continuous_const hFcont
  have hv : v ∈ closure (Set.range castVec) := by
    rw [hdense.closure_range]
    trivial
  exact closure_minimal hrange hclosed hv

private lemma star_dotProduct_mulVec_eq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    star v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, A i j * (v i * v j) := by
  rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.star_apply, star_trivial]
  ring

private lemma quadratic_symmetric_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (∑ i, ∑ j, ((2 : ℝ)⁻¹ • (A + Aᴴ)) i j * (v i * v j)) =
      ∑ i, ∑ j, A i j * (v i * v j) := by
  have hswap : (∑ i, ∑ j, A j i * (v i * v j)) = ∑ i, ∑ j, A i j * (v i * v j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, star_trivial,
    smul_eq_mul]
  calc
    (∑ i, ∑ j, 2⁻¹ * (A i j + A j i) * (v i * v j)) =
        2⁻¹ * ((∑ i, ∑ j, A i j * (v i * v j)) + ∑ i, ∑ j, A j i * (v i * v j)) := by
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      ring_nf
    _ = _ := by rw [hswap]; ring

private lemma nonneg_contraction_increment {d : ℕ} (A D : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ v : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, A i j * (v i * v j))
    (hD : ∀ i j, D i j = D j i)
    (hquad : ∀ v : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * D i j) :
    0 ≤ ∑ i, ∑ j, A i j * D i j := by
  classical
  let S : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ)⁻¹ • (A + Aᴴ)
  have hSpsd : S.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (Matrix.isHermitian_add_transpose_self A).smul (by simp)
    · intro v
      rw [star_dotProduct_mulVec_eq_sum, show S = (2 : ℝ)⁻¹ • (A + Aᴴ) from rfl,
        quadratic_symmetric_eq]
      exact hA v
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr hSpsd)
  have hSentry (i j : Fin d) : S i j = ∑ k, R k i * R k j := by
    rw [hR]
    simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
  have hAS : (∑ i, ∑ j, A i j * D i j) = ∑ i, ∑ j, S i j * D i j := by
    have hswap : (∑ i, ∑ j, A j i * D i j) = ∑ i, ∑ j, A i j * D i j := by
      calc
        (∑ i, ∑ j, A j i * D i j) = ∑ i, ∑ j, A i j * D j i := by
          rw [Finset.sum_comm]
        _ = _ := by simp_rw [hD]
    change (∑ i, ∑ j, A i j * D i j) = ∑ i, ∑ j, 2⁻¹ * (A i j + A j i) * D i j
    calc
      (∑ i, ∑ j, A i j * D i j) =
          2⁻¹ * ((∑ i, ∑ j, A i j * D i j) + ∑ i, ∑ j, A j i * D i j) := by rw [hswap]; ring
      _ = (∑ i, ∑ j, 2⁻¹ * (A i j + A j i) * D i j) := by
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
        simp only [Finset.mul_sum]
        ring_nf
  rw [hAS]
  have heq : (∑ i, ∑ j, S i j * D i j) =
      ∑ k, ∑ i, ∑ j, R k i * R k j * D i j := by
    simp_rw [hSentry, Finset.sum_mul]
    calc
      (∑ i, ∑ j, ∑ k, (R k i * R k j) * D i j) =
          ∑ i, ∑ k, ∑ j, (R k i * R k j) * D i j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [heq]
  exact Finset.sum_nonneg fun k _ ↦ by
    simpa only [mul_assoc] using hquad (fun i ↦ R k i)

private lemma pathIntegral_const_eq_increment {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hcont : Continuous x) (c : ℝ) (t : ℝ≥0) :
    pathIntegral (fun _ ↦ c) x t = c * (x t - x 0) := by
  calc
    pathIntegral (fun _ ↦ c) x t = pathIntegral (fun _ ↦ c * (1 : ℝ)) x t := by simp
    _ = c * pathIntegral (fun _ ↦ 1) x t := pathIntegral_const_mul c (fun _ ↦ 1) x t
    _ = c * (x t - x 0) := by rw [(pathIntegral_spec hx hcont.isRightContinuous).2.1]

private lemma monotone_constant_contraction {d : ℕ} {C : Fin d → Fin d → ℝ≥0 → ℝ}
    (hreg : ∀ i j, Continuous (C i j) ∧ C i j 0 = 0 ∧
      LocallyBoundedVariationOn (C i j) Set.univ)
    (hsym : ∀ i j t, C i j t = C j i t)
    (hquad : ∀ (v : Fin d → ℝ) {s t : ℝ≥0}, s ≤ t →
      0 ≤ ∑ i, ∑ j, v i * v j * (C i j t - C i j s))
    (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ v : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, A i j * (v i * v j)) :
    Monotone fun t ↦ ∑ i, ∑ j, pathIntegral (fun _ ↦ A i j) (C i j) t := by
  intro s t hst
  beta_reduce
  have hzero (i j : Fin d) : C i j 0 = 0 := (hreg i j).2.1
  have hcollapse (u : ℝ≥0) : (∑ i, ∑ j, pathIntegral (fun _ ↦ A i j) (C i j) u) =
      ∑ i, ∑ j, A i j * C i j u := by
    calc
      (∑ i, ∑ j, pathIntegral (fun _ ↦ A i j) (C i j) u) =
          ∑ i, ∑ j, A i j * (C i j u - C i j 0) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact pathIntegral_const_eq_increment (hreg i j).2.2 (hreg i j).1 (A i j) u
      _ = _ := by simp only [hzero, sub_zero]
  have hnonneg : 0 ≤ ∑ i, ∑ j, A i j * (C i j t - C i j s) :=
    nonneg_contraction_increment A (fun i j ↦ C i j t - C i j s) hA
      (fun i j ↦ by rw [hsym i j t, hsym i j s]) (fun v ↦ hquad v hst)
  rw [hcollapse s, hcollapse t]
  apply sub_nonneg.mp
  calc
    0 ≤ ∑ i, ∑ j, A i j * (C i j t - C i j s) := hnonneg
    _ = (∑ i, ∑ j, A i j * C i j t) - ∑ i, ∑ j, A i j * C i j s := by
      simp_rw [mul_sub]
      simp only [Finset.sum_sub_distrib]

/-- [kallenberg2021], Theorem 35.1 (iv): the covariation contracted with a continuous nonnegative
quadratic form is almost surely nondecreasing. -/
theorem positive (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {Y : ℝ≥0 → Ω → Fin d → ℝ}
    (hY : IsVectorContinuousSemimartingale 𝓕 P Y) {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ Y t ω i) (fun t ω ↦ Y t ω j) (C i j)) :
    ∀ᵐ ω ∂P, ∀ a : Fin d → Fin d → ℝ≥0 → ℝ, (∀ i j, Continuous (a i j)) →
      (∀ t (v : Fin d → ℝ), 0 ≤ ∑ i, ∑ j, a i j t * (v i * v j)) →
      Monotone fun t ↦ ∑ i, ∑ j, pathIntegral (a i j) (fun s ↦ C i j s ω) t := by
  classical
  have hrational : ∀ q : Fin d → ℚ, ∀ᵐ ω ∂P, Monotone fun t ↦
      ∑ i, ∑ j, (q i : ℝ) * (q j : ℝ) * C i j t ω := by
    intro q
    exact ae_monotone_linearCombination h𝓕 hY hC (fun i ↦ (q i : ℝ))
  filter_upwards [ae_bracket_regular h𝓕 hY hC, ae_all_iff.2 hrational] with ω hregω hmono
  intro a ha hapos
  let A : (Fin d × Fin d) → ℝ≥0 → ℝ := fun p s ↦ C p.1 p.2 s ω
  let f : (Fin d × Fin d) → ℝ≥0 → ℝ := fun p ↦ a p.1 p.2
  have htransfer : Monotone (fun u ↦ ∑ p, pathIntegral (f p) (A p) u) := by
    apply Kallenberg.Internal.StochasticGeometry.IntegralOrder.transfer A
      (fun p ↦ (hregω.1 p.1 p.2).1) (fun p ↦ (hregω.1 p.1 p.2).2.2) f
      (fun p ↦ ha p.1 p.2)
    intro t ε hε
    let g : (Fin d × Fin d) → ℝ≥0 → ℝ := fun p _ ↦ a p.1 p.2 t
    refine ⟨g, fun _ ↦ continuous_const, fun p ↦ by simp [f, g, hε], ?_⟩
    have hconst : Monotone (fun u ↦ ∑ i, ∑ j,
        pathIntegral (fun _ ↦ a i j t) (fun s ↦ C i j s ω) u) := by
      apply monotone_constant_contraction (C := fun i j s ↦ C i j s ω)
        (fun i j ↦ hregω.1 i j) hregω.2
      · intro v s t hst
        exact nonneg_increments_of_rational hmono v hst
      · exact hapos t
    simpa only [g, A, Fintype.sum_prod_type] using hconst
  simpa only [A, f, Fintype.sum_prod_type] using htransfer

end Kallenberg.Internal.StochasticGeometry.PositiveMatrix
