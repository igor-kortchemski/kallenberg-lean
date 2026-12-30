/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Instances.Matrix
public import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
public import Kallenberg.Internal.BrownianCalculus.StandardExtensionProperties
public import Kallenberg.Internal.BrownianCalculus.LevyBrownianCriterion
public import Kallenberg.Internal.BrownianCalculus.BrownianIntegralRepresentation
public import Kallenberg.Internal.BrownianCalculus.BrownianDefinitionChecks
public import Kallenberg.Internal.BrownianCalculus.IdentityPath

/-! # Auxiliary results: Doob's representation by a Brownian motion on an extension

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Representation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology MatrixOrder

universe u

namespace Kallenberg.Internal.BrownianCalculus

section MatrixPseudoInverse

variable {d n : ℕ}

private lemma hermitian_mul_self_transpose (V : Matrix (Fin d) (Fin n) ℝ) :
    (V * Vᵀ).IsHermitian := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose V).1
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma mul_self_transpose_posSemidef (V : Matrix (Fin d) (Fin n) ℝ) :
    (V * Vᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_self_mul_conjTranspose V : (V * Vᴴ).PosSemidef)

private noncomputable def pinv (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    Matrix (Fin d) (Fin d) ℝ :=
  hA.cfc fun x : ℝ => if x = 0 then 0 else x⁻¹

private noncomputable def proj (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    Matrix (Fin d) (Fin d) ℝ :=
  hA.cfc fun x : ℝ => if x = 0 then 0 else 1

private lemma cfc_cont (A : Matrix (Fin d) (Fin d) ℝ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) := by
  classical
  exact (Set.toFinite (spectrum ℝ A)).continuousOn f

private lemma pinv_eq_cfc (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    pinv A hA = cfc (fun x : ℝ => if x = 0 then 0 else x⁻¹) A := by
  rw [Matrix.IsHermitian.cfc_eq]
  rfl

private lemma proj_eq_cfc (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    proj A hA = cfc (fun x : ℝ => if x = 0 then 0 else 1) A := by
  rw [Matrix.IsHermitian.cfc_eq]
  rfl

private lemma mul_pinv_eq_proj (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    A * pinv A hA = proj A hA := by
  rw [pinv_eq_cfc, proj_eq_cfc]
  conv_lhs => enter [1]; rw [show A = cfc (fun x : ℝ => x) A from (cfc_id ℝ A hA.isSelfAdjoint).symm]
  rw [← cfc_mul (fun x : ℝ => x) (fun x : ℝ => if x = 0 then 0 else x⁻¹) A (cfc_cont _ _) (cfc_cont _ _)]
  congr 1
  funext x
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx]

private lemma pinv_mul_eq_proj (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    pinv A hA * A = proj A hA := by
  rw [pinv_eq_cfc, proj_eq_cfc]
  conv_lhs => enter [2]; rw [show A = cfc (fun x : ℝ => x) A from (cfc_id ℝ A hA.isSelfAdjoint).symm]
  rw [← cfc_mul (fun x : ℝ => if x = 0 then 0 else x⁻¹) (fun x : ℝ => x) A (cfc_cont _ _) (cfc_cont _ _)]
  congr 1
  funext x
  by_cases hx : x = 0
  · simp [hx]
  · simp [hx]

private lemma proj_mul_self (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    proj A hA * proj A hA = proj A hA := by
  rw [proj_eq_cfc, ← cfc_mul (fun x : ℝ => if x = 0 then 0 else 1)
    (fun x : ℝ => if x = 0 then 0 else 1) A (cfc_cont _ _) (cfc_cont _ _)]
  congr 1
  funext x
  by_cases hx : x = 0 <;> simp [hx]

private lemma proj_mul_pinv (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    proj A hA * pinv A hA = pinv A hA := by
  rw [pinv_eq_cfc, proj_eq_cfc, ← cfc_mul (fun x : ℝ => if x = 0 then 0 else 1)
    (fun x : ℝ => if x = 0 then 0 else x⁻¹) A (cfc_cont _ _) (cfc_cont _ _)]
  congr 1
  funext x
  by_cases hx : x = 0 <;> simp [hx]

private lemma pinv_mul_self_mul (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    pinv A hA * A * pinv A hA = pinv A hA := by
  rw [pinv_mul_eq_proj, proj_mul_pinv]

private lemma pinv_transpose (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    (pinv A hA)ᵀ = pinv A hA := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [pinv_eq_cfc]
  have h := cfc_star (R := ℝ) (fun x : ℝ => if x = 0 then 0 else x⁻¹) A (p := IsSelfAdjoint)
  have h' : star (cfc (fun x : ℝ => if x = 0 then 0 else x⁻¹) A) =
      cfc (fun x : ℝ => if x = 0 then 0 else x⁻¹) A := by
    simpa using h.symm
  exact h'

private lemma proj_transpose (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    (proj A hA)ᵀ = proj A hA := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [proj_eq_cfc]
  have h := cfc_star (R := ℝ) (fun x : ℝ => if x = 0 then 0 else 1) A (p := IsSelfAdjoint)
  have h' : star (cfc (fun x : ℝ => if x = 0 then 0 else 1) A) =
      cfc (fun x : ℝ => if x = 0 then 0 else 1) A := by
    simpa using h.symm
  exact h'

private lemma proj_eq_diag (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    proj A hA = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℝ) else 1) *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  simp only [proj, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

private lemma pinv_eq_diag (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    pinv A hA = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      diagonal (fun i => if hA.eigenvalues i = 0 then (0 : ℝ) else (hA.eigenvalues i)⁻¹) *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  simp only [pinv, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

private lemma unitary_mul_transpose (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
  set U := hA.eigenvectorUnitary
  have h := Unitary.coe_mul_star_self U
  rw [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

private lemma unitary_transpose_mul (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ).transpose *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  set U := hA.eigenvectorUnitary
  have h := Unitary.coe_star_mul_self U
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

private lemma proj_mul_V_eq (V : Matrix (Fin d) (Fin n) ℝ) :
    proj (V * Vᵀ) ((hermitian_mul_self_transpose V)) * V = V := by
  set A := V * Vᵀ with hAdef
  set hA := (hermitian_mul_self_transpose V)
  set U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lam : Fin d → ℝ := hA.eigenvalues
  have hU : U * Uᵀ = 1 := unitary_mul_transpose _ hA
  have hUt : Uᵀ * U = 1 := unitary_transpose_mul _ hA
  rw [proj_eq_diag]
  let m : Fin d → ℝ := fun i => if lam i = 0 then 0 else 1
  have hdiag : diagonal m * (Uᵀ * V) = Uᵀ * V := by
    ext j k
    rw [Matrix.diagonal_mul]
    by_cases hj : lam j = 0
    · have hzero : (Uᵀ * V) j k = 0 := by
        have hAu : A *ᵥ Matrix.col U j = 0 := by
          have heig := hA.mulVec_eigenvectorBasis j
          have hcol : Matrix.col U j = (hA.eigenvectorBasis j).ofLp := by
            simp [U]
          rw [hcol, heig, show hA.eigenvalues j = 0 from hj, zero_smul]
        let u : Fin d → ℝ := Matrix.col U j
        let w : Fin n → ℝ := Vᵀ *ᵥ u
        have hw : w ⬝ᵥ w = 0 := by
          have huAu : u ⬝ᵥ (A *ᵥ u) = 0 := by
            rw [hAu]
            simp
          have hcalc : u ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (V *ᵥ w) := by
            simp [A, hAdef, u, w, Matrix.mulVec_mulVec]
          rw [hcalc] at huAu
          have htr : u ⬝ᵥ (V *ᵥ w) = w ⬝ᵥ w := by
            rw [Matrix.dotProduct_mulVec]
            have hvw : u ᵥ* V = w := by
              dsimp [w]
              rw [Matrix.mulVec_transpose]
            rw [hvw]
          rwa [htr] at huAu
        have hw0 : w = 0 := dotProduct_self_eq_zero.mp hw
        have := congr_fun hw0 k
        simpa [w, u, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using this
      simp [m, hj, hzero]
    · simp [m, hj]
  calc
    U * diagonal m * Uᵀ * V = (U * diagonal m) * (Uᵀ * V) := by
      rw [Matrix.mul_assoc (U * diagonal m) Uᵀ V]
    _ = U * (diagonal m * (Uᵀ * V)) := by
      rw [Matrix.mul_assoc U (diagonal m) (Uᵀ * V)]
    _ = U * (Uᵀ * V) := by rw [hdiag]
    _ = (U * Uᵀ) * V := by rw [Matrix.mul_assoc U Uᵀ V]
    _ = V := by rw [hU]; exact Matrix.one_mul V

private noncomputable def matG (V : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Vᵀ * pinv (V * Vᵀ) ((hermitian_mul_self_transpose V))

private noncomputable def matPi (V : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  matG V * V

private lemma matG_transpose (V : Matrix (Fin d) (Fin n) ℝ) :
    (matG V)ᵀ = pinv (V * Vᵀ) ((hermitian_mul_self_transpose V)) * V := by
  rw [matG, Matrix.transpose_mul, Matrix.transpose_transpose,
    pinv_transpose (V * Vᵀ) ((hermitian_mul_self_transpose V))]

private lemma V_mul_matG_eq_proj (V : Matrix (Fin d) (Fin n) ℝ) :
    V * matG V = proj (V * Vᵀ) ((hermitian_mul_self_transpose V)) := by
  rw [matG, ← Matrix.mul_assoc, mul_pinv_eq_proj]

private lemma V_mul_matPi_eq (V : Matrix (Fin d) (Fin n) ℝ) : V * matPi V = V := by
  rw [matPi, ← Matrix.mul_assoc, V_mul_matG_eq_proj]
  exact proj_mul_V_eq V

private lemma matPi_transpose (V : Matrix (Fin d) (Fin n) ℝ) : (matPi V)ᵀ = matPi V := by
  rw [matPi, Matrix.transpose_mul, matG_transpose]
  rw [← Matrix.mul_assoc]
  rfl

private lemma matPi_mul_self (V : Matrix (Fin d) (Fin n) ℝ) : matPi V * matPi V = matPi V := by
  set A := V * Vᵀ
  set hA := (hermitian_mul_self_transpose V)
  set P := pinv A hA
  calc
    matPi V * matPi V = (matG V * V) * (matG V * V) := rfl
    _ = (matG V * (V * matG V)) * V := by
      rw [← Matrix.mul_assoc (matG V * V) (matG V) V,
        Matrix.mul_assoc (matG V) V (matG V)]
    _ = (matG V * proj A hA) * V := by rw [V_mul_matG_eq_proj]
    _ = ((Vᵀ * P) * (A * P)) * V := by
      rw [matG, mul_pinv_eq_proj]
    _ = (Vᵀ * (P * (A * P))) * V := by
      rw [Matrix.mul_assoc Vᵀ P (A * P)]
    _ = (Vᵀ * (P * A * P)) * V := by
      rw [← Matrix.mul_assoc P A P]
    _ = (Vᵀ * P) * V := by rw [pinv_mul_self_mul]
    _ = matPi V := rfl

private lemma A_mul_matG_transpose_eq_V (V : Matrix (Fin d) (Fin n) ℝ) :
    (V * Vᵀ) * (matG V)ᵀ = V := by
  rw [matG_transpose]
  calc
    (V * Vᵀ) * (pinv (V * Vᵀ) ((hermitian_mul_self_transpose V)) * V)
        = ((V * Vᵀ) * pinv (V * Vᵀ) ((hermitian_mul_self_transpose V))) * V := by
          rw [← Matrix.mul_assoc]
    _ = proj (V * Vᵀ) ((hermitian_mul_self_transpose V)) * V := by
      rw [mul_pinv_eq_proj]
    _ = V := proj_mul_V_eq V

private lemma matG_mul_A_mul_matG_transpose (V : Matrix (Fin d) (Fin n) ℝ) :
    matG V * (V * Vᵀ) * (matG V)ᵀ = matPi V := by
  set A := V * Vᵀ
  set hA := (hermitian_mul_self_transpose V)
  set P := pinv A hA
  have hG : matG V = Vᵀ * P := rfl
  have hGt : (matG V)ᵀ = P * V := matG_transpose V
  calc
    matG V * A * (matG V)ᵀ = (Vᵀ * P) * A * (P * V) := by
      rw [hGt, hG]
    _ = (Vᵀ * (P * A * P)) * V := by
      rw [Matrix.mul_assoc Vᵀ P A, Matrix.mul_assoc Vᵀ (P * A) (P * V),
        Matrix.mul_assoc P A (P * V), ← Matrix.mul_assoc A P V,
        ← Matrix.mul_assoc P (A * P) V, ← Matrix.mul_assoc P A P,
        Matrix.mul_assoc Vᵀ (P * A * P) V, pinv_mul_self_mul]
    _ = (Vᵀ * P) * V := by rw [pinv_mul_self_mul]
    _ = matPi V := rfl

private lemma symm_idempotent_diag_nonneg {P : Matrix (Fin n) (Fin n) ℝ} (hPsym : Pᵀ = P)
    (hPidem : P * P = P) (k : Fin n) : 0 ≤ P k k := by
  have hdiag := congr_fun (congr_fun hPidem k) k
  rw [← hdiag, Matrix.mul_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  have hcomm : P k i = P i k := by
    have := congr_fun (congr_fun hPsym i) k
    simpa [Matrix.transpose_apply] using this
  rw [hcomm]
  exact mul_self_nonneg _

private lemma symm_idempotent_diag_le_one {P : Matrix (Fin n) (Fin n) ℝ} (hPsym : Pᵀ = P)
    (hPidem : P * P = P) (k : Fin n) : P k k ≤ 1 := by
  have hQsym : (1 - P)ᵀ = 1 - P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPsym]
  have hQidem : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul]
    rw [hPidem]
    ext i j
    simp only [Matrix.sub_apply]
    ring_nf
  have h0 := symm_idempotent_diag_nonneg hQsym hQidem k
  simpa [Matrix.sub_apply, Matrix.one_apply] using h0

private lemma matPi_diag_nonneg (V : Matrix (Fin d) (Fin n) ℝ) (k : Fin n) :
    0 ≤ matPi V k k :=
  symm_idempotent_diag_nonneg (matPi_transpose V) (matPi_mul_self V) k

private lemma matPi_diag_le_one (V : Matrix (Fin d) (Fin n) ℝ) (k : Fin n) :
    matPi V k k ≤ 1 :=
  symm_idempotent_diag_le_one (matPi_transpose V) (matPi_mul_self V) k

private lemma matPi_diag_abs_le_one (V : Matrix (Fin d) (Fin n) ℝ) (k : Fin n) :
    |matPi V k k| ≤ 1 := by
  have h0 := matPi_diag_nonneg V k
  have h1 := matPi_diag_le_one V k
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma spectral_diag (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      diagonal (fun i => hA.eigenvalues i) *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  conv_lhs => rw [hA.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

private noncomputable def matGeps (ε : ℝ) (V : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Vᵀ * (V * Vᵀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹

private lemma A_add_smul_one_eq_diag (V : Matrix (Fin d) (Fin n) ℝ) (ε : ℝ) :
    V * Vᵀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ) =
      ((hermitian_mul_self_transpose V).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        diagonal (fun i => (hermitian_mul_self_transpose V).eigenvalues i + ε) *
          ((hermitian_mul_self_transpose V).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  set A := V * Vᵀ
  set hA := (hermitian_mul_self_transpose V)
  set U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU : U * Uᵀ = 1 := unitary_mul_transpose A hA
  have hsm : U * (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) * Uᵀ = ε • 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  change A + ε • 1 = U * diagonal (fun i => hA.eigenvalues i + ε) * Uᵀ
  rw [spectral_diag A hA]
  calc
    U * diagonal (fun i => hA.eigenvalues i) * Uᵀ + ε • 1
        = U * diagonal (fun i => hA.eigenvalues i) * Uᵀ +
            U * (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) * Uᵀ := by rw [hsm]
    _ = U * (diagonal (fun i => hA.eigenvalues i) + ε • 1) * Uᵀ := by
          rw [← Matrix.add_mul (U * diagonal (fun i => hA.eigenvalues i))
            (U * (ε • (1 : Matrix (Fin d) (Fin d) ℝ))) Uᵀ,
            ← Matrix.mul_add U (diagonal (fun i => hA.eigenvalues i))
            (ε • (1 : Matrix (Fin d) (Fin d) ℝ))]
    _ = U * (diagonal (fun i => hA.eigenvalues i) + diagonal (fun _ => ε)) * Uᵀ := by
          rw [Matrix.smul_one_eq_diagonal]
    _ = U * diagonal (fun i => hA.eigenvalues i + ε) * Uᵀ := by
          rw [← Matrix.diagonal_add]

private lemma inv_A_add_smul_one_eq_diag (V : Matrix (Fin d) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    (V * Vᵀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      ((hermitian_mul_self_transpose V).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        diagonal (fun i => ((hermitian_mul_self_transpose V).eigenvalues i + ε)⁻¹) *
          ((hermitian_mul_self_transpose V).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  set A := V * Vᵀ
  set hA := (hermitian_mul_self_transpose V)
  set U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU : U * Uᵀ = 1 := unitary_mul_transpose A hA
  have hpos : ∀ i, hA.eigenvalues i + ε ≠ 0 := by
    intro i
    have hnonneg : 0 ≤ hA.eigenvalues i :=
      ((mul_self_transpose_posSemidef V)).eigenvalues_nonneg i
    linarith
  have hdiag : diagonal (fun i => hA.eigenvalues i + ε) *
      diagonal (fun i => (hA.eigenvalues i + ε)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hpos i]
    · simp [hij]
  apply Matrix.inv_eq_right_inv
  rw [A_add_smul_one_eq_diag]
  calc
    (U * diagonal (fun i => hA.eigenvalues i + ε) * Uᵀ) *
        (U * diagonal (fun i => (hA.eigenvalues i + ε)⁻¹) * Uᵀ)
        = ((U * diagonal (fun i => hA.eigenvalues i + ε)) * Uᵀ) *
            (U * (diagonal (fun i => (hA.eigenvalues i + ε)⁻¹) * Uᵀ)) := by
          rw [Matrix.mul_assoc U (diagonal (fun i => (hA.eigenvalues i + ε)⁻¹)) Uᵀ]
    _ = (U * diagonal (fun i => hA.eigenvalues i + ε)) *
          (Uᵀ * (U * (diagonal (fun i => (hA.eigenvalues i + ε)⁻¹) * Uᵀ))) := by
          rw [Matrix.mul_assoc (U * diagonal (fun i => hA.eigenvalues i + ε)) Uᵀ
            (U * (diagonal (fun i => (hA.eigenvalues i + ε)⁻¹) * Uᵀ))]
    _ = (U * diagonal (fun i => hA.eigenvalues i + ε)) *
          (diagonal (fun i => (hA.eigenvalues i + ε)⁻¹) * Uᵀ) := by
          rw [← Matrix.mul_assoc Uᵀ U (diagonal (fun i => (hA.eigenvalues i + ε)⁻¹) * Uᵀ),
            unitary_transpose_mul A hA, Matrix.one_mul]
    _ = (U * diagonal (fun i => hA.eigenvalues i + ε)) *
          diagonal (fun i => (hA.eigenvalues i + ε)⁻¹) * Uᵀ := by
          rw [← Matrix.mul_assoc (U * diagonal (fun i => hA.eigenvalues i + ε))
            (diagonal (fun i => (hA.eigenvalues i + ε)⁻¹)) Uᵀ]
    _ = (U * (diagonal (fun i => hA.eigenvalues i + ε) *
          diagonal (fun i => (hA.eigenvalues i + ε)⁻¹))) * Uᵀ := by
          rw [Matrix.mul_assoc U (diagonal (fun i => hA.eigenvalues i + ε))
            (diagonal (fun i => (hA.eigenvalues i + ε)⁻¹))]
    _ = (U * 1) * Uᵀ := by rw [hdiag]
    _ = 1 := by rw [Matrix.mul_one, unitary_mul_transpose A hA]

private lemma matG_eq_diag (V : Matrix (Fin d) (Fin n) ℝ) :
    matG V = (Vᵀ * ((hermitian_mul_self_transpose V).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)) *
      diagonal (fun i => if (hermitian_mul_self_transpose V).eigenvalues i = 0 then (0 : ℝ)
        else ((hermitian_mul_self_transpose V).eigenvalues i)⁻¹) *
        ((hermitian_mul_self_transpose V).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  rw [matG, pinv_eq_diag]
  simp only [Matrix.mul_assoc]

private lemma matGeps_eq_diag (V : Matrix (Fin d) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    matGeps ε V = (Vᵀ * ((hermitian_mul_self_transpose V).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)) *
      diagonal (fun i => ((hermitian_mul_self_transpose V).eigenvalues i + ε)⁻¹) *
        ((hermitian_mul_self_transpose V).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
  rw [matGeps, inv_A_add_smul_one_eq_diag V hε]
  simp only [Matrix.mul_assoc]

private lemma V_transpose_mul_eigenvector_col_zero (V : Matrix (Fin d) (Fin n) ℝ) (j : Fin d)
    (hj : (hermitian_mul_self_transpose V).eigenvalues j = 0) :
    Vᵀ *ᵥ Matrix.col ((hermitian_mul_self_transpose V).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) j = 0 := by
  set A := V * Vᵀ with hAdef
  set hA := (hermitian_mul_self_transpose V)
  set U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hAu : A *ᵥ Matrix.col U j = 0 := by
    have heig := hA.mulVec_eigenvectorBasis j
    have hcol : Matrix.col U j = (hA.eigenvectorBasis j).ofLp := by
      simp [U]
    rw [hcol, heig, show hA.eigenvalues j = 0 from hj, zero_smul]
  let u : Fin d → ℝ := Matrix.col U j
  let w : Fin n → ℝ := Vᵀ *ᵥ u
  have hw : w ⬝ᵥ w = 0 := by
    have huAu : u ⬝ᵥ (A *ᵥ u) = 0 := by rw [hAu]; simp
    have hcalc : u ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (V *ᵥ w) := by
      simp [A, hAdef, u, w, Matrix.mulVec_mulVec]
    rw [hcalc] at huAu
    have htr : u ⬝ᵥ (V *ᵥ w) = w ⬝ᵥ w := by
      rw [Matrix.dotProduct_mulVec]
      have hvw : u ᵥ* V = w := by
        dsimp [w]
        rw [Matrix.mulVec_transpose]
      rw [hvw]
    rwa [htr] at huAu
  have hw0 : w = 0 := dotProduct_self_eq_zero.mp hw
  exact hw0

private lemma V_transpose_mul_eigenvector_eq_zero (V : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) (j : Fin d)
    (hj : (hermitian_mul_self_transpose V).eigenvalues j = 0) :
    (Vᵀ * ((hermitian_mul_self_transpose V).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)) i j = 0 := by
  have h := congr_fun (V_transpose_mul_eigenvector_col_zero V j hj) i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col] using h

private lemma matGeps_tendsto (V : Matrix (Fin d) (Fin n) ℝ) :
    Tendsto (fun m : ℕ => matGeps ((1 : ℝ) / ((m : ℝ) + 1)) V) atTop (𝓝 (matG V)) := by
  set A := V * Vᵀ
  set hA := (hermitian_mul_self_transpose V)
  set U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set W : Matrix (Fin n) (Fin d) ℝ := Vᵀ * U
  set lam : Fin d → ℝ := hA.eigenvalues
  let f : Fin d → ℝ := fun j => if lam j = 0 then 0 else (lam j)⁻¹
  let g : ℕ → Fin d → ℝ := fun m j => (lam j + (1 : ℝ) / ((m : ℝ) + 1))⁻¹
  have hscalar (i : Fin n) (j : Fin d) :
      Tendsto (fun m : ℕ => W i j * g m j) atTop (𝓝 (W i j * f j)) := by
    by_cases hj : lam j = 0
    · have hWij : W i j = 0 := by
        simpa [W, U, hA, lam] using V_transpose_mul_eigenvector_eq_zero V i j hj
      simp [g, f, hj, hWij]
    · have hden : Tendsto (fun m : ℕ => lam j + (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (lam j)) := by
        simpa using tendsto_const_nhds (x := lam j) |>.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hinv : Tendsto (fun m : ℕ => (lam j + (1 : ℝ) / ((m : ℝ) + 1))⁻¹) atTop (𝓝 (lam j)⁻¹) :=
        hden.inv₀ hj
      have hmul := hinv.const_mul (W i j)
      simpa [g, f, hj, mul_comm] using hmul
  have heq (i : Fin n) (l : Fin d) (h : Fin d → ℝ) : (W * diagonal h * Uᵀ) i l =
      ∑ j, (W i j * h j) * U l j := by
    calc
      (W * diagonal h * Uᵀ) i l = ∑ j, (W * diagonal h) i j * Uᵀ j l := by
        rw [Matrix.mul_apply]
      _ = ∑ j, (W i j * h j) * U l j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hentry (i : Fin n) (l : Fin d) :
      Tendsto (fun m : ℕ => (W * diagonal (g m) * Uᵀ) i l) atTop (𝓝 ((W * diagonal f * Uᵀ) i l)) := by
    have hsum : Tendsto (fun m : ℕ => ∑ j, (W i j * g m j) * U l j) atTop
        (𝓝 (∑ j, (W i j * f j) * U l j)) :=
      tendsto_finsetSum Finset.univ fun j _ => (hscalar i j).mul_const (U l j)
    simpa only [heq i l] using hsum
  have hmat : Tendsto (fun m : ℕ => W * diagonal (g m) * Uᵀ) atTop (𝓝 (W * diagonal f * Uᵀ)) := by
    change Tendsto (fun m (i : Fin n) (l : Fin d) => (W * diagonal (g m) * Uᵀ) i l) atTop
      (𝓝 (fun (i : Fin n) (l : Fin d) => (W * diagonal f * Uᵀ) i l))
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro l
    exact hentry i l
  have hGeps : ∀ m : ℕ, matGeps ((1 : ℝ) / ((m : ℝ) + 1)) V = W * diagonal (g m) * Uᵀ := by
    intro m
    have hpos : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    have h := matGeps_eq_diag V hpos
    simpa [W, U, hA, lam, g] using h
  have hG : matG V = W * diagonal f * Uᵀ := by
    simpa [W, U, hA, lam, f] using matG_eq_diag V
  rw [hG]
  exact hmat.congr fun m => (hGeps m).symm

private lemma continuous_matGeps (ε : ℝ) (hε : 0 < ε) :
    Continuous (fun V : Matrix (Fin d) (Fin n) ℝ => matGeps ε V) := by
  have hposdef : ∀ V : Matrix (Fin d) (Fin n) ℝ,
      (V * Vᵀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
    intro V
    have hApsd : (V * Vᵀ).PosSemidef := (mul_self_transpose_posSemidef V)
    have hεone : (ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hε
    exact Matrix.PosDef.posSemidef_add hApsd hεone
  have hdet : ∀ V : Matrix (Fin d) (Fin n) ℝ,
      (V * Vᵀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0 := by
    intro V
    have h1 := (hposdef V).posSemidef
    exact h1.posDef_iff_det_ne_zero.mp (hposdef V)
  have hB : Continuous (fun V : Matrix (Fin d) (Fin n) ℝ =>
      V * Vᵀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) := by fun_prop
  have hinv : Continuous (fun V : Matrix (Fin d) (Fin n) ℝ =>
      (V * Vᵀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro V0
    have hcont : ContinuousAt Ring.inverse
        (V0 * V0ᵀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
      have := continuousAt_inv₀ (x := (V0 * V0ᵀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det) (hdet V0)
      simpa [Ring.inverse_eq_inv] using this
    exact ContinuousAt.comp (g := Inv.inv)
      (f := fun V : Matrix (Fin d) (Fin n) ℝ =>
        V * Vᵀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ))
      (continuousAt_matrix_inv (V0 * V0ᵀ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) hcont)
      hB.continuousAt
  have htrans : Continuous (fun V : Matrix (Fin d) (Fin n) ℝ => Vᵀ) :=
    continuous_id.matrix_transpose
  exact htrans.matrix_mul hinv

private lemma measurable_matG :
    Measurable (fun V : Matrix (Fin d) (Fin n) ℝ => matG V) := by
  apply measurable_pi_iff.mpr
  intro k
  apply measurable_pi_iff.mpr
  intro i
  refine measurable_of_tendsto_metrizable
    (f := fun m V => matGeps ((1 : ℝ) / ((m : ℝ) + 1)) V k i)
    (g := fun V => matG V k i) ?_ ?_
  · intro m
    exact ((continuous_matGeps ((1 : ℝ) / ((m : ℝ) + 1)) (by positivity)).matrix_elem k i).measurable
  · refine tendsto_pi_nhds.mpr fun V => ?_
    exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp (matGeps_tendsto V)) k)) i

end MatrixPseudoInverse

section StochasticSetup

variable {Ω : Type u} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {d n : ℕ}
  {V : Fin d → Fin n → ℝ≥0 → Ω → ℝ}

private noncomputable def Vmat (V : Fin d → Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i k => V i k t ω

private noncomputable def Gmat (V : Fin d → Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Matrix (Fin n) (Fin d) ℝ :=
  matG (Vmat V t ω)

set_option linter.style.haveILetI false in
private lemma measurable_Vmat_prog (hV : ∀ i k, IsStronglyProgressive 𝓕 (V i k)) (s : ℝ≥0) :
    @Measurable (Set.Iic s × Ω) (Matrix (Fin d) (Fin n) ℝ)
      (@MeasurableSpace.prod (Set.Iic s) Ω Subtype.instMeasurableSpace (𝓕 s)) inferInstance
      (fun p : Set.Iic s × Ω => Vmat V p.1 p.2) := by
  letI : MeasurableSpace (Set.Iic s × Ω) :=
    @MeasurableSpace.prod (Set.Iic s) Ω Subtype.instMeasurableSpace (𝓕 s)
  refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
  exact (hV i k s).measurable

private lemma measurable_Gmat_prog (hV : ∀ i k, IsStronglyProgressive 𝓕 (V i k)) (s : ℝ≥0) :
    @Measurable (Set.Iic s × Ω) (Matrix (Fin n) (Fin d) ℝ)
      (@MeasurableSpace.prod (Set.Iic s) Ω Subtype.instMeasurableSpace (𝓕 s)) inferInstance
      (fun p : Set.Iic s × Ω => Gmat V p.1 p.2) :=
  measurable_matG.comp (measurable_Vmat_prog hV s)

private lemma isStronglyProgressive_Gmat (hV : ∀ i k, IsStronglyProgressive 𝓕 (V i k))
    (k : Fin n) (i : Fin d) :
    IsStronglyProgressive 𝓕 (fun t ω => Gmat V t ω k i) := by
  intro s
  have hmeas : @Measurable (Set.Iic s × Ω) ℝ
      (@MeasurableSpace.prod (Set.Iic s) Ω Subtype.instMeasurableSpace (𝓕 s)) inferInstance
      (fun p : Set.Iic s × Ω => Gmat V p.1 p.2 k i) := by
    have h1 : Measurable (fun M : Matrix (Fin n) (Fin d) ℝ => M k i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply k)
    exact h1.comp (measurable_Gmat_prog hV s)
  exact hmeas.stronglyMeasurable

end StochasticSetup

open Kallenberg.Internal.StochasticCalculus

/-! ### Covariations with a density -/

section Density

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma integrableOn_pathVariationMeasure_density_iff {a : ℝ≥0 → ℝ}
    (ha : ∀ t, IntegrableOn a (Set.Ioc 0 t) lebesgueNNReal) (u : ℝ≥0 → ℝ) (t : ℝ≥0) :
    IntegrableOn u (Set.Ioc 0 t) (pathVariationMeasure fun t ↦ ∫ s in Set.Ioc 0 t, a s ∂lebesgueNNReal) ↔
      IntegrableOn (fun s ↦ u s * a s) (Set.Ioc 0 t) lebesgueNNReal := by
  rw [setIntegral_eq_pathIntegral, integrableOn_pathVariationMeasure_pathIntegral_iff locallyBoundedVariationOn_coe
    NNReal.continuous_coe.isRightContinuous (by simpa only [pathVariationMeasure_coe] using ha), pathVariationMeasure_coe]

/-- `M` and `N` are continuous local martingales, and `[M, N]_t = ∫_0^t a_s ds`. -/
private structure HasCovDensity (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M N a : ℝ≥0 → Ω → ℝ) : Prop where
  left : IsContinuousLocalMartingale 𝓕 P M
  right : IsContinuousLocalMartingale 𝓕 P N
  integrableOn : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 t) lebesgueNNReal
  isCovariation : IsCovariation 𝓕 P M N fun t ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal

namespace HasCovDensity

variable {M M' N U I a b : ℝ≥0 → Ω → ℝ}

private lemma symm (h : HasCovDensity 𝓕 P M N a) : HasCovDensity 𝓕 P N M a :=
  ⟨h.right, h.left, h.integrableOn, isCovariation_comm.1 h.isCovariation⟩

private lemma congr (h : HasCovDensity 𝓕 P M N a) (hab : ∀ t ω, a t ω = b t ω) : HasCovDensity 𝓕 P M N b := by
  obtain rfl : a = b := funext fun t ↦ funext fun ω ↦ hab t ω
  exact h

private lemma measurable_section (hU : IsStronglyProgressive 𝓕 U) (ω : Ω) : Measurable fun s ↦ U s ω :=
  (IsStronglyProgressive.measurable_uncurry hU).comp (measurable_id.prodMk measurable_const)

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- The density of `[U · M, N]` is `U a`, if `a` is the density of `[M, N]`. -/
private lemma integral_left (h𝓕 : 𝓕.IsCompleteFor P) (h : HasCovDensity 𝓕 P M N a) (hI : IsStochasticIntegral 𝓕 P M U I) :
    HasCovDensity 𝓕 P I N fun t ω ↦ U t ω * a t ω := by
  have hv := isVariationIntegrand_covariation h𝓕 h.left h.right hI.integrand h.isCovariation
  have hint : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ U s ω * a s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hv.lt_top, h.integrableOn] with ω h1 h2 t
    exact (integrableOn_pathVariationMeasure_density_iff h2 _ t).1
      (integrableOn_of_lintegral_lt_top (measurable_section hI.integrand.isStronglyProgressive ω) (h1 t))
  refine ⟨hI.isContinuousLocalMartingale, h.right, hint, ?_⟩
  refine IsCovariation.congr h𝓕 (hI.isCovariation N _ h.right h.isCovariation) (.of_forall fun _ _ ↦ rfl)
    (.of_forall fun _ _ ↦ rfl) ?_
  filter_upwards [hint, h.integrableOn] with ω h1 h2 t
  exact pathIntegral_density h2 (h1 t)

private lemma sum_left (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} [Fintype ι] {M a : ι → ℝ≥0 → Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (h : ∀ i, HasCovDensity 𝓕 P (M i) N (a i)) :
    HasCovDensity 𝓕 P (fun t ω ↦ ∑ i, M i t ω) N fun t ω ↦ ∑ i, a i t ω := by
  have h1 := isCovariation_sum_left h𝓕 (fun i ↦ (h i).left) hN (fun i ↦ (h i).isCovariation) Finset.univ
  have h2 := ae_all_iff.2 fun i ↦ (h i).integrableOn
  refine ⟨h1.1, hN, ?_, IsCovariation.congr h𝓕 h1.2 (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) ?_⟩
  · filter_upwards [h2] with ω h2 t
    exact integrable_finsetSum _ fun i _ ↦ h2 i t
  · filter_upwards [h2] with ω h2 t
    exact (integral_finsetSum _ fun i _ ↦ h2 i t).symm

private lemma add_mul (h𝓕 : 𝓕.IsCompleteFor P) (h : HasCovDensity 𝓕 P M N a) (h' : HasCovDensity 𝓕 P M' N b) (c : ℝ) :
    HasCovDensity 𝓕 P (fun t ω ↦ M t ω + c * M' t ω) N fun t ω ↦ a t ω + c * b t ω := by
  refine ⟨IsContinuousLocalMartingale.add h𝓕 h.left (IsContinuousLocalMartingale.const_mul h'.left c), h.right, ?_,
    IsCovariation.congr h𝓕 (isCovariation_linear h𝓕 h.left h'.left h.right h.isCovariation h'.isCovariation 1 c)
      (.of_forall fun _ _ ↦ by simp only [one_mul]) (.of_forall fun _ _ ↦ rfl) ?_⟩
  · filter_upwards [h.integrableOn, h'.integrableOn] with ω h1 h2 t
    exact (h1 t).add ((h2 t).const_mul c)
  · filter_upwards [h.integrableOn, h'.integrableOn] with ω h1 h2 t
    rw [one_mul, integral_add (h1 t) ((h2 t).const_mul c), integral_const_mul]

/-- A progressive process `U` is in `L(M)` if `U² a` is locally integrable, for the density `a` of
`[M]`. -/
private lemma isMartingaleIntegrand (h𝓕 : 𝓕.IsCompleteFor P) (h : HasCovDensity 𝓕 P M M a) (hU : IsStronglyProgressive 𝓕 U)
    (hfin : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ U s ω * U s ω * a s ω) (Set.Ioc 0 t) lebesgueNNReal) :
    IsMartingaleIntegrand 𝓕 P M U := by
  refine ((isMartingaleIntegrand_iff_and_stepProcess h𝓕 h.left h.isCovariation).1 U).2 ⟨hU, ?_⟩
  filter_upwards [(isCovariation_self_monotone h𝓕 h.left).1 _ h.isCovariation, h.isCovariation.continuous,
    h.isCovariation.hasLocallyFiniteVariation, h.integrableOn, hfin] with ω h1 h2 h3 h4 h5 t
  have h6 := ((integrableOn_pathVariationMeasure_density_iff h4 (fun s ↦ U s ω * U s ω) t).2 (h5 t)).2
  rw [((pathIntegral_spec h3 h2.isRightContinuous).2.2.2 h1).1] at h6
  refine lt_of_eq_of_lt ?_ h6
  simp only [increasingIntegral, enorm_mul, sq]

private lemma indistinguishable_zero (h𝓕 : 𝓕.IsCompleteFor P) (h : HasCovDensity 𝓕 P M M fun _ _ ↦ 0)
    (h0 : ∀ᵐ ω ∂P, M 0 ω = 0) : Indistinguishable P M fun _ _ ↦ 0 := by
  have hz : IsCovariation 𝓕 P M M fun _ _ ↦ 0 := by simpa using h.isCovariation
  have hsq := (lintegral_sq_le_of_covariation h𝓕 h.left h0 hz).2
  have hT : ∫⁻ ω, terminalValue (fun _ _ ↦ (0 : ℝ)) ω ∂P = 0 := by simp [terminalValue]
  rw [hT, mul_zero] at hsq
  have hmeas : AEMeasurable (fun ω ↦ (totalSup M ω) ^ 2) P :=
    (aemeasurable_totalSup M (fun t ↦ ((h.left.stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
      (h.left.continuous.mono fun ω h ↦ h.isRightContinuous)).pow_const 2
  filter_upwards [(lintegral_eq_zero_iff' hmeas).1 (le_antisymm hsq zero_le)] with ω hω t
  have h1 : totalSup M ω = 0 := by simpa using hω
  have h2 : ‖M t ω‖ₑ ≤ totalSup M ω := le_iSup (fun s ↦ ‖M s ω‖ₑ) t
  rw [h1] at h2
  exact enorm_eq_zero.1 (le_antisymm h2 zero_le)

end HasCovDensity

private lemma integrableOn_of_abs_le {f : ℝ≥0 → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ s, |f s| ≤ C) (t : ℝ≥0) :
    IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal := by
  refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable (.of_forall hC)
  rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  simp

end Density

/-! ### The integral of the pseudo-inverse and the Brownian motion -/

section Representation

variable {d n : ℕ}

/-- The combined integral `N = ∫ G dM` for the pseudo-inverse `G` of `V`. The integrand `c G`, where
`c = 1 / (1 + ∑ |G|)`, is bounded, and then `N = ∫ c⁻¹ d(∫ c G dM)` exists since its bracket has the
bounded density `G V`. -/
private lemma exists_normalized {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M : Fin d → ℝ≥0 → Ω → ℝ} {V : Fin d → Fin n → ℝ≥0 → Ω → ℝ}
    {G : Fin n → Fin d → ℝ≥0 → Ω → ℝ} (hV : ∀ i k, IsStronglyProgressive 𝓕 (V i k)) (hG : ∀ k i, IsStronglyProgressive 𝓕 (G k i))
    (hM : ∀ i j, HasCovDensity 𝓕 P (M i) (M j) fun t ω ↦ ∑ k, V i k t ω * V j k t ω)
    (hGA : ∀ t ω k i, ∑ j, G k j t ω * ∑ l, V j l t ω * V i l t ω = V i k t ω)
    (hGV : ∀ t ω k, |∑ i, G k i t ω * V i k t ω| ≤ 1) :
    ∃ N : Fin n → ℝ≥0 → Ω → ℝ, (∀ k, ∀ᵐ ω ∂P, N k 0 ω = 0) ∧
      (∀ k l, HasCovDensity 𝓕 P (N k) (N l) fun t ω ↦ ∑ i, G k i t ω * V i l t ω) ∧
        ∀ k i, HasCovDensity 𝓕 P (N k) (M i) (V i k) := by
  let c : ℝ≥0 → Ω → ℝ := fun t ω ↦ (1 + ∑ k, ∑ i, |G k i t ω|)⁻¹
  have hpos (t : ℝ≥0) (ω : Ω) : 0 < 1 + ∑ k, ∑ i, |G k i t ω| :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hc0 (t : ℝ≥0) (ω : Ω) : c t ω ≠ 0 := (inv_pos.2 (hpos t ω)).ne'
  have hip : IsStronglyProgressive 𝓕 fun t ω ↦ 1 + ∑ k, ∑ i, |G k i t ω| :=
    (isStronglyProgressive_const 𝓕 (1 : ℝ)).add
      (IsStronglyProgressive.finsetSum fun k _ ↦ IsStronglyProgressive.finsetSum fun i _ ↦ (hG k i).norm)
  have hcp : IsStronglyProgressive 𝓕 c := fun t ↦ (hip t).measurable.inv.stronglyMeasurable
  have hcip : IsStronglyProgressive 𝓕 fun t ω ↦ (c t ω)⁻¹ := by simpa only [c, inv_inv] using hip
  have hb (t : ℝ≥0) (ω : Ω) (k : Fin n) (i : Fin d) : |c t ω * G k i t ω| ≤ 1 := by
    have h1 : |G k i t ω| ≤ 1 + ∑ k, ∑ i, |G k i t ω| :=
      ((Finset.single_le_sum (f := fun i ↦ |G k i t ω|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun k ↦ ∑ i, |G k i t ω|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ k))).trans (le_add_of_nonneg_left zero_le_one)
    rw [abs_mul, abs_of_pos (inv_pos.2 (hpos t ω)), ← div_eq_inv_mul]
    exact (div_le_one (hpos t ω)).2 h1
  choose I hI _ using fun (k : Fin n) (i : Fin d) ↦ exists_isStochasticIntegral h𝓕 (hM i i).left
    (isMartingaleIntegrand_of_bounded h𝓕 (hM i i).left (hcp.mul (hG k i)) (.of_forall fun ω _ ↦ ⟨1, fun s _ ↦ hb s ω k i⟩))
  let L : Fin n → ℝ≥0 → Ω → ℝ := fun k t ω ↦ ∑ i, I k i t ω
  have hL (k : Fin n) (Y : ℝ≥0 → Ω → ℝ) (a : Fin d → ℝ≥0 → Ω → ℝ) (hY : IsContinuousLocalMartingale 𝓕 P Y)
      (h : ∀ i, HasCovDensity 𝓕 P (M i) Y (a i)) :
      HasCovDensity 𝓕 P (L k) Y fun t ω ↦ c t ω * ∑ i, G k i t ω * a i t ω :=
    (HasCovDensity.sum_left h𝓕 hY fun i ↦ (h i).integral_left h𝓕 (hI k i)).congr fun t ω ↦ by
      simp only [Finset.mul_sum, mul_assoc]
  have hL0 := isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
  have hLc (k : Fin n) : IsContinuousLocalMartingale 𝓕 P (L k) :=
    (isCovariation_sum_left h𝓕 (fun i ↦ (hI k i).isContinuousLocalMartingale) hL0.1
      (fun i ↦ isCovariation_comm.1 (hL0.2.2 _ (hI k i).isContinuousLocalMartingale)) Finset.univ).1
  have hLM (k : Fin n) (i : Fin d) : HasCovDensity 𝓕 P (L k) (M i) fun t ω ↦ c t ω * V i k t ω :=
    (hL k (M i) _ (hM i i).left fun j ↦ hM j i).congr fun t ω ↦ by rw [hGA]
  have hLL (k l : Fin n) : HasCovDensity 𝓕 P (L k) (L l) fun t ω ↦ c t ω * (c t ω * ∑ i, G k i t ω * V i l t ω) :=
    (hL k (L l) _ (hLc l) fun i ↦ (hLM l i).symm).congr fun t ω ↦ by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hNi (k : Fin n) : IsMartingaleIntegrand 𝓕 P (L k) fun t ω ↦ (c t ω)⁻¹ := by
    refine (hLL k k).isMartingaleIntegrand h𝓕 hcip (.of_forall fun ω t ↦ ?_)
    have e : (fun s ↦ (c s ω)⁻¹ * (c s ω)⁻¹ * (c s ω * (c s ω * ∑ i, G k i s ω * V i k s ω))) =
        fun s ↦ ∑ i, G k i s ω * V i k s ω := by
      funext s
      have := hc0 s ω
      field_simp
    rw [e]
    exact integrableOn_of_abs_le (Finset.measurable_fun_sum _ fun i _ ↦
      (HasCovDensity.measurable_section (hG k i) ω).mul (HasCovDensity.measurable_section (hV i k) ω)) (fun s ↦ hGV s ω k) t
  choose N hN _ using fun k ↦ exists_isStochasticIntegral h𝓕 (hLc k) (hNi k)
  have hNL (k l : Fin n) : HasCovDensity 𝓕 P (N k) (L l) fun t ω ↦ c t ω * ∑ i, G k i t ω * V i l t ω :=
    ((hLL k l).integral_left h𝓕 (hN k)).congr fun t ω ↦ inv_mul_cancel_left₀ (hc0 t ω) _
  refine ⟨N, fun k ↦ (hN k).zero, fun k l ↦ ?_, fun k i ↦ ?_⟩
  · exact (((hNL k l).symm.integral_left h𝓕 (hN l)).congr fun t ω ↦ inv_mul_cancel_left₀ (hc0 t ω) _).symm
  · exact ((hLM k i).integral_left h𝓕 (hN k)).congr fun t ω ↦ inv_mul_cancel_left₀ (hc0 t ω) _

/-- [kallenberg2021], Theorem 19.13, for a given version `G` of the pseudo-inverse of `V`:
`G A = Vᵀ` for `A = V Vᵀ`, and `R = 1 - G V` is a symmetric idempotent matrix. -/
private lemma exists_brownian_of_pseudoInverse {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M : Fin d → ℝ≥0 → Ω → ℝ} {V : Fin d → Fin n → ℝ≥0 → Ω → ℝ} {G : Fin n → Fin d → ℝ≥0 → Ω → ℝ} {R : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hV : ∀ i k, IsStronglyProgressive 𝓕 (V i k)) (hG : ∀ k i, IsStronglyProgressive 𝓕 (G k i))
    (hV2 : ∀ i k, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V i k s ω * V i k s ω) (Set.Ioc 0 t) lebesgueNNReal)
    (hM0 : ∀ i, ∀ᵐ ω ∂P, M i 0 ω = 0)
    (hM : ∀ i j, HasCovDensity 𝓕 P (M i) (M j) fun t ω ↦ ∑ k, V i k t ω * V j k t ω)
    (hGA : ∀ t ω k i, ∑ j, G k j t ω * ∑ l, V j l t ω * V i l t ω = V i k t ω)
    (hGV : ∀ t ω k, |∑ i, G k i t ω * V i k t ω| ≤ 1)
    (hR : ∀ t ω k l, R k l t ω = (if k = l then 1 else 0) - ∑ i, G k i t ω * V i l t ω)
    (hRR : ∀ t ω k l, ∑ j, R k j t ω * R l j t ω = R k l t ω) (hR1 : ∀ t ω k l, |R k l t ω| ≤ 1) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓖 : Filtration ℝ≥0 m') (π : Ω' → Ω)
      (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)) (J : Fin d → Fin n → ℝ≥0 → Ω' → ℝ), IsProbabilityMeasure P' ∧
        IsStandardExtensionBy 𝓕 P 𝓖 P' π ∧ IsFiltrationBrownianVec 𝓖 P' B ∧
          (∀ i k, IsStochasticIntegral 𝓖 P' (fun t ω ↦ B t ω k) (fun t ω ↦ V i k t (π ω)) (J i k)) ∧
            ∀ i, Indistinguishable P' (fun t ω ↦ M i t (π ω)) fun t ω ↦ ∑ k, J i k t ω := by
  obtain ⟨N, hN0, hNN, hNM⟩ := exists_normalized h𝓕 hV hG hM hGA hGV
  obtain ⟨Ω', m', P', 𝓖, π, X, hP', hext, hX, hind⟩ := exists_isStandardExtensionBy_brownian (P := P) (𝓕 := 𝓕) n
  have hrc : 𝓖.IsRightContinuous := hext.isRightContinuous
  have h𝓖 := hext.isCompleteFor
  have hπ := hext.measurePreserving.quasiMeasurePreserving
  have hprog {U : ℝ≥0 → Ω → ℝ} (hU : IsStronglyProgressive 𝓕 U) : IsStronglyProgressive 𝓖 fun t ω ↦ U t (π ω) := by
    intro t
    have hπt : Measurable[𝓖 t, 𝓕 t] π := Measurable.of_comap_le (hext.isStandardExtension.le t)
    have h1 : Measurable[Subtype.instMeasurableSpace.prod (𝓖 t), Subtype.instMeasurableSpace.prod (𝓕 t)]
        fun p : Set.Iic t × Ω' ↦ (p.1, π p.2) :=
      Measurable.prodMk (@measurable_fst _ _ _ (𝓖 t)) (hπt.comp (@measurable_snd _ _ _ (𝓖 t)))
    exact ((hU t).measurable.comp h1).stronglyMeasurable
  have hcomp {Y Z a : ℝ≥0 → Ω → ℝ} (h : HasCovDensity 𝓕 P Y Z a) :
      HasCovDensity 𝓖 P' (fun t ω ↦ Y t (π ω)) (fun t ω ↦ Z t (π ω)) fun t ω ↦ a t (π ω) := by
    have h1 := isContinuousLocalMartingale_comp_of_isStandardExtensionBy (V := a) (J := a) h𝓕 hext h.left h.right
      (C := fun t ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal)
    have h2 := isContinuousLocalMartingale_comp_of_isStandardExtensionBy (V := a) (J := a) (C := a) h𝓕 hext h.right h.left
    exact ⟨h1.1, h2.1, hπ.ae h.integrableOn, h1.2.1 h.isCovariation⟩
  obtain ⟨hXc, hXX⟩ := isCovariation_coord_of_isFiltrationBrownianVec h𝓖 hX
  have hint (p : Prop) [Decidable p] (t : ℝ≥0) :
      ∫ _ in Set.Ioc 0 t, (if p then (1 : ℝ) else 0) ∂lebesgueNNReal = if p then (t : ℝ) else 0 := by
    split_ifs
    · rw [← pathIntegral_coe_eq, (pathIntegral_spec locallyBoundedVariationOn_coe
        NNReal.continuous_coe.isRightContinuous).2.1 t]
      simp
    · simp
  have hXd (k l : Fin n) : HasCovDensity 𝓖 P' (fun t ω ↦ X t ω k) (fun t ω ↦ X t ω l) fun _ _ ↦ if k = l then 1 else 0 :=
    ⟨hXc k, hXc l, .of_forall fun ω t ↦ integrableOn_of_abs_le measurable_const (C := 1) (fun s ↦ by split_ifs <;> simp) t,
      by simpa only [hint] using hXX k l⟩
  have hXY {Y Z a : ℝ≥0 → Ω → ℝ} (hY : HasCovDensity 𝓕 P Y Z a) (k : Fin n) :
      HasCovDensity 𝓖 P' (fun t ω ↦ X t ω k) (fun t ω ↦ Y t (π ω)) fun _ _ ↦ 0 := by
    have h1 := isCovariation_zero_of_indep h𝓕 hext hY.left
      (isFiltrationBrownianReal_apply_and_isFiltrationBrownianVec_induced.1 hX k)
      (hind.comp (φ := fun (f : ℝ≥0 → EuclideanSpace ℝ (Fin n)) t ↦ f t k) (ψ := id)
        (Measurable.of_eval fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).measurable.comp (measurable_pi_apply t)) measurable_id)
    exact ⟨hXc k, (hcomp hY).left, .of_forall fun _ _ ↦ integrableOn_zero, by simpa using isCovariation_comm.1 h1⟩
  -- the integrals of the projection on the kernel
  have hRp (k l : Fin n) : IsStronglyProgressive 𝓕 (R k l) := by
    have e : R k l = fun t ω ↦ (if k = l then 1 else 0) - ∑ i, G k i t ω * V i l t ω :=
      funext fun t ↦ funext fun ω ↦ hR t ω k l
    rw [e]
    exact (isStronglyProgressive_const 𝓕 _).sub (IsStronglyProgressive.finsetSum fun i _ ↦ (hG k i).mul (hV i l))
  choose K hK _ using fun k l : Fin n ↦ exists_isStochasticIntegral h𝓖 (hXc l)
    (isMartingaleIntegrand_of_bounded h𝓖 (hXc l) (hprog (hRp k l)) (.of_forall fun ω _ ↦ ⟨1, fun s _ ↦ hR1 s (π ω) k l⟩))
  let S : Fin n → ℝ≥0 → Ω' → ℝ := fun k t ω ↦ ∑ l, K k l t ω
  have hS (k : Fin n) (Y : ℝ≥0 → Ω' → ℝ) (a : Fin n → ℝ≥0 → Ω' → ℝ) (hY : IsContinuousLocalMartingale 𝓖 P' Y)
      (h : ∀ l, HasCovDensity 𝓖 P' (fun t ω ↦ X t ω l) Y (a l)) :
      HasCovDensity 𝓖 P' (S k) Y fun t ω ↦ ∑ l, R k l t (π ω) * a l t ω :=
    HasCovDensity.sum_left h𝓖 hY fun l ↦ (h l).integral_left h𝓖 (hK k l)
  have hSX (k l : Fin n) : HasCovDensity 𝓖 P' (S k) (fun t ω ↦ X t ω l) fun t ω ↦ R k l t (π ω) :=
    (hS k _ _ (hXc l) fun j ↦ hXd j l).congr fun t ω ↦ by simp
  have hSS (k l : Fin n) : HasCovDensity 𝓖 P' (S k) (S l) fun t ω ↦ R k l t (π ω) :=
    (hS k _ _ (hSX l l).left fun j ↦ (hSX l j).symm).congr fun t ω ↦ hRR t (π ω) k l
  have hSY (k : Fin n) {Y Z a : ℝ≥0 → Ω → ℝ} (hY : HasCovDensity 𝓕 P Y Z a) :
      HasCovDensity 𝓖 P' (S k) (fun t ω ↦ Y t (π ω)) fun _ _ ↦ 0 :=
    (hS k _ _ (hcomp hY).left fun j ↦ hXY hY j).congr fun t ω ↦ by simp
  -- the Brownian motion
  let b : Fin n → ℝ≥0 → Ω' → ℝ := fun k t ω ↦ N k t (π ω) + 1 * S k t ω
  have hbM (k : Fin n) (i : Fin d) : HasCovDensity 𝓖 P' (b k) (fun t ω ↦ M i t (π ω)) fun t ω ↦ V i k t (π ω) :=
    ((hcomp (hNM k i)).add_mul h𝓖 (hSY k (hM i i)) 1).congr fun t ω ↦ by simp
  have hbN (k l : Fin n) : HasCovDensity 𝓖 P' (b k) (fun t ω ↦ N l t (π ω)) fun t ω ↦ ∑ i, G k i t (π ω) * V i l t (π ω) :=
    ((hcomp (hNN k l)).add_mul h𝓖 (hSY k (hNN l l)) 1).congr fun t ω ↦ by simp
  have hbS (k l : Fin n) : HasCovDensity 𝓖 P' (b k) (S l) fun t ω ↦ R k l t (π ω) :=
    ((hSY l (hNN k k)).symm.add_mul h𝓖 (hSS k l) 1).congr fun t ω ↦ by simp
  have hbb (k l : Fin n) : HasCovDensity 𝓖 P' (b k) (b l) fun _ _ ↦ if k = l then 1 else 0 :=
    ((hbN k l).symm.add_mul h𝓖 (hbS k l).symm 1).symm.congr fun t ω ↦ by rw [hR]; ring
  let B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n) := fun t ω ↦ WithLp.toLp 2 fun k ↦ b k t ω
  have hBc : IsContinuousLocalMartingale 𝓖 P' B := (isContinuousLocalMartingale_euclidean_iff h𝓖).2 fun k ↦ (hbb k k).left
  have hB0 : ∀ᵐ ω ∂P', B 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun k ↦ hπ.ae (hN0 k), ae_all_iff.2 fun k ↦ ae_all_iff.2 fun l ↦ (hK k l).zero] with ω h1 h2
    ext k
    simp [B, b, S, h1, h2]
  have hB : IsFiltrationBrownianVec 𝓖 P' B := (isFiltrationBrownianVec_iff_isCovariation h𝓖 hBc.continuous hB0).2
    ⟨hBc.toIsLocalMartingale, fun k l ↦ by simpa only [hint] using (hbb k l).isCovariation⟩
  -- the integrals of `V` for this Brownian motion
  choose J hJ _ using fun (i : Fin d) (k : Fin n) ↦ exists_isStochasticIntegral h𝓖 (hbb k k).left
    ((hbb k k).isMartingaleIntegrand h𝓖 (hprog (hV i k)) (by simpa using hπ.ae (hV2 i k)))
  refine ⟨Ω', m', P', 𝓖, π, B, J, hP', hext, hB, hJ, fun i ↦ ?_⟩
  let T : ℝ≥0 → Ω' → ℝ := fun t ω ↦ ∑ k, J i k t ω
  have hT (Y : ℝ≥0 → Ω' → ℝ) (a : Fin n → ℝ≥0 → Ω' → ℝ) (hY : IsContinuousLocalMartingale 𝓖 P' Y)
      (h : ∀ k, HasCovDensity 𝓖 P' (b k) Y (a k)) :
      HasCovDensity 𝓖 P' T Y fun t ω ↦ ∑ k, V i k t (π ω) * a k t ω :=
    HasCovDensity.sum_left h𝓖 hY fun k ↦ (h k).integral_left h𝓖 (hJ i k)
  have hMM := hcomp (hM i i)
  have hTM := hT _ _ hMM.left fun k ↦ hbM k i
  have hTb (k : Fin n) : HasCovDensity 𝓖 P' T (b k) fun t ω ↦ V i k t (π ω) :=
    (hT _ _ (hbb k k).left fun j ↦ hbb j k).congr fun t ω ↦ by simp
  have hTT := hT T _ hTM.left fun k ↦ (hTb k).symm
  have hDM := hMM.add_mul h𝓖 hTM (-1)
  have hDT := hTM.symm.add_mul h𝓖 hTT (-1)
  have hDD := (hDM.symm.add_mul h𝓖 hDT.symm (-1)).congr (b := fun _ _ ↦ 0) fun t ω ↦ by ring
  have h0 : ∀ᵐ ω ∂P', M i 0 (π ω) + -1 * T 0 ω = 0 := by
    filter_upwards [hπ.ae (hM0 i), ae_all_iff.2 fun k ↦ (hJ i k).zero] with ω h1 h2
    simp [T, h1, h2]
  filter_upwards [hDD.indistinguishable_zero h𝓖 h0] with ω hω t
  have := hω t
  simp only [T] at this ⊢
  linarith

/-- [kallenberg2021], Theorem 19.13 (Doob): let `M` be a continuous local `𝓕`-martingale in `ℝ^d`
with `M 0 = 0` and `[M^i, M^j]_t = ∑_{k ≤ n} ∫_0^t V^i_k V^j_k ds`, for progressive processes
`V^i_k`, `i ≤ d`, `k ≤ n`, locally square integrable. On a standard extension `(Ω', 𝓖)` of `(Ω, 𝓕)`
there is a `𝓖`-Brownian motion `B` in `ℝ^n` with `M^i = ∑_k V^i_k · B^k` almost surely. -/
theorem exists_isStandardExtensionBy_brownian_isStochasticIntegral {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {d n : ℕ}
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    {V : Fin d → Fin n → ℝ≥0 → Ω → ℝ} (hV : ∀ i k, IsStronglyProgressive 𝓕 (V i k))
    (hV2 : ∀ i k, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖V i k s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞)
    (hcov : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j)
      fun t ω ↦ ∑ k, ∫ s in Set.Ioc 0 t, V i k s ω * V j k s ω ∂lebesgueNNReal) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓖 : Filtration ℝ≥0 m') (π : Ω' → Ω)
      (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)) (J : Fin d → Fin n → ℝ≥0 → Ω' → ℝ), IsProbabilityMeasure P' ∧
        IsStandardExtensionBy 𝓕 P 𝓖 P' π ∧ IsFiltrationBrownianVec 𝓖 P' B ∧
          (∀ i k, IsStochasticIntegral 𝓖 P' (fun t ω ↦ B t ω k) (fun t ω ↦ V i k t (π ω)) (J i k)) ∧
            ∀ i, Indistinguishable P' (fun t ω ↦ M t (π ω) i) fun t ω ↦ ∑ k, J i k t ω := by
  have hms (i : Fin d) (k : Fin n) (ω : Ω) := HasCovDensity.measurable_section (hV i k) ω
  have hsq (i : Fin d) (k : Fin n) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (fun s ↦ V i k s ω * V i k s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hV2 i k] with ω h t
    refine integrableOn_of_lintegral_lt_top ((hms i k ω).mul (hms i k ω)) ?_
    simpa only [enorm_mul, sq] using h t
  have hprod (i j : Fin d) : ∀ᵐ ω ∂P, ∀ k, ∀ t : ℝ≥0,
      IntegrableOn (fun s ↦ V i k s ω * V j k s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [ae_all_iff.2 fun k ↦ hsq i k, ae_all_iff.2 fun k ↦ hsq j k] with ω h1 h2 k t
    refine ((h1 k t).add (h2 k t)).mono' ((hms i k ω).mul (hms j k ω)).aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
    constructor <;> nlinarith [sq_nonneg (V i k s ω + V j k s ω), sq_nonneg (V i k s ω - V j k s ω),
      mul_self_nonneg (V i k s ω), mul_self_nonneg (V j k s ω)]
  have hMc := (isContinuousLocalMartingale_euclidean_iff h𝓕).1 hM
  have hMd (i j : Fin d) : HasCovDensity 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) fun t ω ↦ ∑ k, V i k t ω * V j k t ω := by
    refine ⟨hMc i, hMc j, ?_, IsCovariation.congr h𝓕 (hcov i j) (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) ?_⟩
    · filter_upwards [hprod i j] with ω h t
      exact integrable_finsetSum _ fun k _ ↦ h k t
    · filter_upwards [hprod i j] with ω h t
      exact (integral_finsetSum _ fun k _ ↦ h k t).symm
  have hPi (t : ℝ≥0) (ω : Ω) (k l : Fin n) : ∑ i, Gmat V t ω k i * V i l t ω = matPi (Vmat V t ω) k l := by
    rw [matPi, Matrix.mul_apply]
    rfl
  have hPT (t : ℝ≥0) (ω : Ω) : (1 - matPi (Vmat V t ω))ᵀ = 1 - matPi (Vmat V t ω) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, matPi_transpose]
  have hPP (t : ℝ≥0) (ω : Ω) : (1 - matPi (Vmat V t ω)) * (1 - matPi (Vmat V t ω)) = 1 - matPi (Vmat V t ω) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, matPi_mul_self,
      sub_self, sub_zero]
  have hRR (t : ℝ≥0) (ω : Ω) (k l : Fin n) : ∑ j, (1 - matPi (Vmat V t ω)) k j * (1 - matPi (Vmat V t ω)) l j =
      (1 - matPi (Vmat V t ω)) k l := by
    have h := congrFun (congrFun (hPP t ω) k) l
    rw [Matrix.mul_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
    rw [← Matrix.transpose_apply (1 - matPi (Vmat V t ω)) j l, hPT]
  refine exists_brownian_of_pseudoInverse h𝓕 (M := fun i t ω ↦ M t ω i) (G := fun k i t ω ↦ Gmat V t ω k i)
    (R := fun k l t ω ↦ (1 - matPi (Vmat V t ω)) k l) hV (isStronglyProgressive_Gmat hV) hsq (fun i ↦ ?_) hMd ?_ ?_ ?_ hRR ?_
  · filter_upwards [hM0] with ω h
    simp [h]
  · intro t ω k i
    have h := congrFun (congrFun (A_mul_matG_transpose_eq_V (Vmat V t ω)) i) k
    rw [Matrix.mul_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
    rw [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    exact congrArg (· * _) (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _)
  · intro t ω k
    rw [hPi]
    exact matPi_diag_abs_le_one _ k
  · intro t ω k l
    rw [hPi, Matrix.sub_apply, Matrix.one_apply]
  · intro t ω k l
    have h1 : (1 - matPi (Vmat V t ω)) k k ≤ 1 := symm_idempotent_diag_le_one (hPT t ω) (hPP t ω) k
    have h2 := Finset.single_le_sum (f := fun j ↦ (1 - matPi (Vmat V t ω)) k j * (1 - matPi (Vmat V t ω)) k j)
      (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ l)
    rw [hRR] at h2
    exact abs_le_one_iff_mul_self_le_one.2 (h2.trans h1)

end Representation

end Kallenberg.Internal.BrownianCalculus
