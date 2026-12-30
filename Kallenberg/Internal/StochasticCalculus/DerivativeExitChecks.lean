/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.Order.Monotone

/-! # Auxiliary results: checks of the partial derivatives and of the exit time

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-- Auxiliary result for [kallenberg2021], Corollary 18.19. When `fderiv ℝ f` is differentiable at
`x`, a second partial derivative of `f` at `x` is the second Fréchet derivative of `f`, evaluated on
the corresponding coordinate vectors. -/
theorem partialDeriv_partialDeriv {d : ℕ} (i j : Fin d) {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hx : DifferentiableAt ℝ (fderiv ℝ f) x) :
    partialDeriv i (partialDeriv j f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have h := hx.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (Pi.single j 1) x)
  change fderiv ℝ (fun y => (fderiv ℝ f y) (Pi.single j 1)) x (Pi.single i 1) = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]

/-- Auxiliary result for [kallenberg2021], Corollary 18.19. If `f` is of class `C^n` and
`m + 1 ≤ n`, then each partial derivative of `f` is of class `C^m`. -/
theorem contDiff_partialDeriv {d : ℕ} (i : Fin d) {f : (Fin d → ℝ) → ℝ} {m n : WithTop ℕ∞}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) : ContDiff ℝ m (partialDeriv i f) := by
  have h := (hf.fderiv_right hmn).clm_apply (contDiff_const (c := Pi.single i 1))
  exact h

/-- Auxiliary result for [kallenberg2021], Corollary 18.19. Every partial derivative of a function
of class `C^1` is continuous. -/
theorem continuous_partialDeriv {d : ℕ} (i : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (partialDeriv i f) := by
  simpa using (contDiff_partialDeriv (m := 0) (n := 1) i hf (by simp)).continuous

/-- Check of `partialDeriv`: for a differentiable function, it is the derivative in the coordinate
`i`, the others being fixed. For a function of class `C²`, the second derivatives are symmetric. -/
theorem partialDeriv_spec {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    (∀ (x : Fin d → ℝ) (i : Fin d), DifferentiableAt ℝ f x →
      partialDeriv i f x = deriv (fun h ↦ f (Function.update x i h)) (x i)) ∧
      (ContDiff ℝ 2 f → ∀ (x : Fin d → ℝ) (i j : Fin d),
        partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x) := by
  constructor
  · intro x i hx
    have hupd : HasDerivAt (Function.update x i) (Pi.single i (1 : ℝ)) (x i) :=
      hasDerivAt_update x i (x i)
    have hx' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
      rw [Function.update_eq_self]
      exact hx.hasFDerivAt
    have hcomp := hx'.comp_hasDerivAt (x i) hupd
    rw [partialDeriv]
    simpa [Function.comp_def] using hcomp.deriv.symm
  · intro hf x i j
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x := by
      have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
      exact (h1.differentiable (by simp)) x
    rw [partialDeriv_partialDeriv i j hfd, partialDeriv_partialDeriv j i hfd]
    have hsymm : IsSymmSndFDerivAt ℝ f x := by
      apply hf.contDiffAt.isSymmSndFDerivAt
      simp
    exact IsSymmSndFDerivAt.eq hsymm (Pi.single i 1) (Pi.single j 1)

/-- Check of `firstExitTime`: before this time the path is in `D`. If the path is continuous and `D`
is open, then at this time, if it is finite, the path is not in `D`. -/
theorem firstExitTime_spec {Ω : Type*} {d : ℕ} (X : ℝ≥0 → Ω → Fin d → ℝ) (D : Set (Fin d → ℝ))
    (ω : Ω) :
    (∀ t : ℝ≥0, t < firstExitTime X D ω → X t ω ∈ D) ∧
      (IsOpen D → (Continuous fun t ↦ X t ω) → ∀ t : ℝ≥0, firstExitTime X D ω = t → X t ω ∉ D) := by
  constructor
  · intro t ht
    by_contra hmem
    have hmem' :
        (t : WithTop ℝ≥0) ∈ (fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' {s : ℝ≥0 | X s ω ∉ D} :=
      ⟨t, hmem, rfl⟩
    have hle : firstExitTime X D ω ≤ (t : WithTop ℝ≥0) := by
      unfold firstExitTime debut
      exact sInf_le hmem'
    exact not_lt_of_ge hle ht
  · intro hD hcont t ht
    let S : Set ℝ≥0 := {s : ℝ≥0 | X s ω ∉ D}
    have hSclosed : IsClosed S := by
      have : S = (fun s : ℝ≥0 => X s ω) ⁻¹' Dᶜ := rfl
      rw [this]
      exact hD.isClosed_compl.preimage hcont
    have hinf :
        firstExitTime X D ω = sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' S) := rfl
    have hne : S.Nonempty := by
      by_contra hS
      have hempty : ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' S) = ∅ := by
        rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.image_empty]
      have htop : firstExitTime X D ω = (⊤ : WithTop ℝ≥0) := by
        rw [hinf, hempty]
        exact WithTop.sInf_empty
      rw [ht] at htop
      exact WithTop.coe_ne_top htop
    have hcoe : ((sInf S : ℝ≥0) : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := by
      rw [WithTop.coe_sInf' hne (OrderBot.bddBelow S)]
      rw [← hinf]
      exact ht
    have hsInf : sInf S = t := WithTop.coe_injective hcoe
    have hmem : sInf S ∈ S := hSclosed.csInf_mem hne (OrderBot.bddBelow S)
    rw [hsInf] at hmem
    exact hmem

end Kallenberg.Internal.StochasticCalculus
