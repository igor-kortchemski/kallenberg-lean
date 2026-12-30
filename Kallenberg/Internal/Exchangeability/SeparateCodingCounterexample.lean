/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.ArrayUniform
public import Kallenberg.Exchangeability.DefinitionsArray

/-! # Auxiliary results: a counterexample to the literal reading of the separate representation

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArrayRepresentation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Corollary 28.2, the literal reading does not hold: if the coding variables are
indexed by the plain sequences of at most `d` indices, without the coordinate they belong to, then
the row `i` and the column `i` share their variable, and `X_k = f (ξ̂_k)` need not be separately
exchangeable. For `d = 2` take `X_{ij} = ξ_i - ξ_j`: then `X_{00} = 0`, while `X_{01} ≠ 0` almost
surely. -/
theorem exists_not_isSeparatelyExchangeable_of_isUniformFamily {ξ : List ℕ → Ω → I}
    (hξ : IsUniformFamily ξ P) :
    ∃ f : (Finset (Fin 2) → I) → ℝ, Measurable f ∧
      ¬ IsSeparatelyExchangeable (fun (k : Fin 2 → ℕ) ω ↦ f fun A ↦ ξ (A.sort.map k) ω) P := by
  let f : (Finset (Fin 2) → I) → ℝ := fun y ↦ (y {0} : ℝ) - (y {1} : ℝ)
  have hf : Measurable f := by
    exact (measurable_subtype_coe.comp (measurable_pi_apply ({0} : Finset (Fin 2)))).sub
      (measurable_subtype_coe.comp (measurable_pi_apply ({1} : Finset (Fin 2))))
  refine ⟨f, hf, ?_⟩
  intro hEx
  have : IsProbabilityMeasure P := hξ.iIndepFun.isProbabilityMeasure
  let X : (Fin 2 → ℕ) → Ω → ℝ := fun k ω ↦ f fun A ↦ ξ (A.sort.map k) ω
  have hX_apply : ∀ (k : Fin 2 → ℕ) (ω : Ω),
      X k ω = (ξ [k 0] ω : ℝ) - (ξ [k 1] ω : ℝ) := by
    intro k ω
    simp [X, f, Finset.sort_singleton]
  let pG : Fin 2 → Equiv.Perm ℕ := fun _ ↦ Equiv.refl ℕ
  let pF : Fin 2 → Equiv.Perm ℕ := fun i ↦ if i = 0 then Equiv.refl ℕ else Equiv.swap 0 1
  let gMap : (Fin 2 → ℕ) → (Fin 2 → ℕ) := fun k i ↦ pG i (k i)
  let fMap : (Fin 2 → ℕ) → (Fin 2 → ℕ) := fun k i ↦ pF i (k i)
  have hgMem : gMap ∈ Set.range
      (fun (p : Fin 2 → Equiv.Perm ℕ) (k : Fin 2 → ℕ) (i : Fin 2) ↦ p i (k i)) :=
    ⟨pG, rfl⟩
  have hfMem : fMap ∈ Set.range
      (fun (p : Fin 2 → Equiv.Perm ℕ) (k : Fin 2 → ℕ) (i : Fin 2) ↦ p i (k i)) :=
    ⟨pF, rfl⟩
  have hdist : IdentDistrib (fun ω (k : Fin 2 → ℕ) ↦ X (gMap k) ω)
      (fun ω (k : Fin 2 → ℕ) ↦ X (fMap k) ω) P P :=
    hEx gMap hgMem fMap hfMem
  let k₀ : Fin 2 → ℕ := fun _ ↦ 0
  let k₁ : Fin 2 → ℕ := fun i ↦ if i = 0 then 0 else 1
  let eval₀ : ((Fin 2 → ℕ) → ℝ) → ℝ := fun y ↦ y k₀
  have heval₀ : Measurable eval₀ := measurable_pi_apply k₀
  have hg0 : gMap k₀ = k₀ := by
    funext i
    rfl
  have hf0 : fMap k₀ = k₁ := by
    funext i
    fin_cases i <;> simp [fMap, pF, k₀, k₁]
  have hcomp : IdentDistrib (fun ω ↦ X k₀ ω) (fun ω ↦ X k₁ ω) P P := by
    have h := hdist.comp heval₀
    simpa [Function.comp_def, eval₀, hg0, hf0] using h
  have hXk0 : ∀ ω, X k₀ ω = 0 := by
    intro ω
    simp [hX_apply, k₀]
  have hXk1 : ∀ ω, X k₁ ω = (ξ [0] ω : ℝ) - (ξ [1] ω : ℝ) := by
    intro ω
    simp [hX_apply, k₁]
  have hzero_ae : ∀ᵐ ω ∂P, X k₁ ω = 0 := by
    have hmem := (hcomp.ae_mem_snd (measurableSet_singleton (0 : ℝ))
      (Eventually.of_forall (fun ω ↦ by simp [hXk0 ω])))
    filter_upwards [hmem] with ω hω
    simpa using hω
  have heq : ∀ᵐ ω ∂P, ξ [0] ω = ξ [1] ω := by
    filter_upwards [hzero_ae] with ω hω
    have hsub : (ξ [0] ω : ℝ) - (ξ [1] ω : ℝ) = 0 := by
      rw [← hXk1 ω, hω]
    exact Subtype.ext (sub_eq_zero.mp hsub)
  have hne : ∀ᵐ ω ∂P, ξ [0] ω ≠ ξ [1] ω :=
    ae_ne_of_isUniformFamily hξ (by decide : ([0] : List ℕ) ≠ [1])
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [heq, hne] with ω hωeq hωne
    exact hωne hωeq
  have hzero : P Set.univ = 0 := by
    simpa using (ae_iff.mp hfalse)
  have hone : P Set.univ = 1 := measure_univ
  exact one_ne_zero (hone.symm.trans hzero)

end Kallenberg.Internal.Exchangeability
