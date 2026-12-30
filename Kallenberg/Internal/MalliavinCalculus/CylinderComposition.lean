/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationChainRule
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # Auxiliary results: Composition of finite cylinder graphs

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace Kallenberg.Internal.MalliavinCalculus.CylinderComposition

noncomputable section

private lemma partialDeriv_comp_blocks {n : ℕ} {d : Fin n → ℕ} (f : (Fin n → ℝ) → ℝ)
    (g : ∀ i, (Fin (d i) → ℝ) → ℝ) (hf : Differentiable ℝ f)
    (hg : ∀ i, Differentiable ℝ (g i))
    (z : Fin (Fintype.card (Σ i, Fin (d i))) → ℝ) (i : Fin n) (k : Fin (d i)) :
    partialDeriv (Fintype.equivFin (Σ i, Fin (d i)) ⟨i, k⟩)
        (fun z ↦ f (fun j ↦ g j (fun l ↦ z (Fintype.equivFin (Σ i, Fin (d i)) ⟨j, l⟩)))) z =
      partialDeriv i f (fun j ↦ g j (fun l ↦ z (Fintype.equivFin (Σ i, Fin (d i)) ⟨j, l⟩))) *
        partialDeriv k (g i) (fun l ↦ z (Fintype.equivFin (Σ i, Fin (d i)) ⟨i, l⟩)) := by
  let e := Fintype.equivFin (Σ i, Fin (d i))
  let π : (j : Fin n) → (Fin (Fintype.card (Σ i, Fin (d i))) → ℝ) → (Fin (d j) → ℝ) :=
    fun j z l ↦ z (e ⟨j, l⟩)
  let G : (Fin (Fintype.card (Σ i, Fin (d i))) → ℝ) → (Fin n → ℝ) :=
    fun z j ↦ g j (π j z)
  let F : (Fin (Fintype.card (Σ i, Fin (d i))) → ℝ) → ℝ := fun z ↦ f (G z)
  change partialDeriv (e ⟨i, k⟩) F z = partialDeriv i f (G z) * partialDeriv k (g i) (π i z)
  have hπ (j : Fin n) : Differentiable ℝ (π j) := by
    apply differentiable_pi.2
    intro l
    exact differentiable_apply (𝕜 := ℝ) (e ⟨j, l⟩)
  have hG : Differentiable ℝ G := by
    apply differentiable_pi.2
    intro j
    exact (hg j).comp (hπ j)
  have hπderiv (j : Fin n) (v : Fin (Fintype.card (Σ i, Fin (d i))) → ℝ) :
      fderiv ℝ (π j) z v = fun l ↦ v (e ⟨j, l⟩) := by
    change fderiv ℝ (fun z l ↦ z (e ⟨j, l⟩)) z v = _
    rw [fderiv_pi (fun l ↦ (differentiable_apply (𝕜 := ℝ) (e ⟨j, l⟩)).differentiableAt)]
    ext l
    simp only [ContinuousLinearMap.pi_apply]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) (e ⟨j, l⟩) z).fderiv]
    rfl
  have hGsingle (j : Fin n) (v : Fin (Fintype.card (Σ i, Fin (d i))) → ℝ) :
      fderiv ℝ G z v j = fderiv ℝ (g j) (π j z) (fderiv ℝ (π j) z v) := by
    change fderiv ℝ (fun z j ↦ g j (π j z)) z v j = _
    rw [fderiv_pi (φ := fun j z ↦ g j (π j z)) (fun j ↦ ((hg j).comp (hπ j)).differentiableAt)]
    simp only [ContinuousLinearMap.pi_apply]
    change fderiv ℝ (g j ∘ π j) z v = _
    rw [fderiv_comp (f := π j) (g := g j) (x := z) (hg j).differentiableAt (hπ j).differentiableAt]
    rfl
  rw [partialDeriv]
  change fderiv ℝ F z (Pi.single (e ⟨i, k⟩) (1 : ℝ)) = _
  rw [show F = f ∘ G from rfl, fderiv_comp (f := G) (g := f) (x := z) hf.differentiableAt hG.differentiableAt]
  change fderiv ℝ f (G z) (fderiv ℝ G z (Pi.single (e ⟨i, k⟩) (1 : ℝ))) = _
  rw [Kallenberg.Internal.StochasticCalculus.fderiv_eq_sum_partialDeriv]
  rw [Fintype.sum_eq_single i]
  · rw [hGsingle, hπderiv]
    have hs : (fun l ↦ (Pi.single (e ⟨i, k⟩) (1 : ℝ) :
        Fin (Fintype.card (Σ i, Fin (d i))) → ℝ) (e ⟨i, l⟩)) = Pi.single k 1 := by
      ext l
      simp [Pi.single_apply, e.injective.eq_iff]
    rw [hs]
    change partialDeriv k (g i) (π i z) * partialDeriv i f (G z) = _
    rw [mul_comm]
  · intro j hj
    rw [hGsingle, hπderiv]
    have hs : (fun l ↦ (Pi.single (e ⟨i, k⟩) (1 : ℝ) :
        Fin (Fintype.card (Σ i, Fin (d i))) → ℝ) (e ⟨j, l⟩)) = 0 := by
      ext l
      simp [e.injective.eq_iff, hj]
    rw [hs]
    simp

/-- The partial derivatives of a compactly supported `C¹` function on a finite real coordinate
space have a common bound. -/
theorem compactBound {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hc : HasCompactSupport f)
    (hf : ContDiff ℝ 1 f) : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (contDiff_one_iff_fderiv.mp hf).2
  refine ⟨C, fun i x ↦ ?_⟩
  rw [partialDeriv]
  calc
    ‖fderiv ℝ f x ((Pi.single i (1 : ℝ) : Fin n → ℝ))‖ ≤ ‖fderiv ℝ f x‖ * ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ :=
      (fderiv ℝ f x).le_opNorm ((Pi.single i (1 : ℝ) : Fin n → ℝ))
    _ = ‖fderiv ℝ f x‖ := by simp [Pi.norm_single]
    _ ≤ C := hC x

/-- A differentiable function on a finite real coordinate space whose partial derivatives have a
common bound is Lipschitz, with a uniform operator-norm bound on its Fréchet derivative. -/
theorem bound {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (hb : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C) :
    ∃ L : ℝ≥0, LipschitzWith L f ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ L := by
  obtain ⟨C, hC⟩ := hb
  let L : ℝ≥0 := ⟨n * |C|, by positivity⟩
  have hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ (L : ℝ) := by
    intro x
    apply ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg
    intro v
    rw [Kallenberg.Internal.StochasticCalculus.fderiv_eq_sum_partialDeriv]
    calc
      ‖∑ i, v i * partialDeriv i f x‖ ≤ ∑ i, ‖v i * partialDeriv i f x‖ :=
        norm_sum_le _ _
      _ = ∑ i, ‖v i‖ * ‖partialDeriv i f x‖ := by simp only [norm_mul]
      _ ≤ ∑ _i : Fin n, ‖v‖ * |C| := by
        gcongr with i
        · exact norm_le_pi_norm v i
        · exact (hC i x).trans (le_abs_self C)
      _ = (L : ℝ) * ‖v‖ := by
        change (∑ _i : Fin n, ‖v‖ * |C|) = (n * |C| : ℝ) * ‖v‖
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  refine ⟨L, lipschitzWith_of_nnnorm_fderiv_le hf fun x ↦ ?_, hbound⟩
  exact_mod_cast hbound x

/-- Composition with a bounded-derivative `C¹` function preserves smooth cylinder derivatives.  The
common presentation uses the disjoint union of the input coordinate families. -/
theorem compose {Ω : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} {n : ℕ} {X : Fin n → Ω → ℝ} {U : Fin n → Ω → H}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hb : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C)
    (h : ∀ i, IsSmoothCylinderDerivative ζ (X i) (U i)) :
    IsSmoothCylinderDerivative ζ (fun w ↦ f (fun i ↦ X i w))
      (fun w ↦ ∑ i, partialDeriv i f (fun j ↦ X j w) • U i w) := by
  classical
  choose d a g hg_cont hg_bound hX hU using h
  let e := Fintype.equivFin (Σ i, Fin (d i))
  let π : (j : Fin n) → (Fin (Fintype.card (Σ i, Fin (d i))) → ℝ) → (Fin (d j) → ℝ) :=
    fun j z l ↦ z (e ⟨j, l⟩)
  let G : (Fin (Fintype.card (Σ i, Fin (d i))) → ℝ) → (Fin n → ℝ) :=
    fun z j ↦ g j (π j z)
  let F : (Fin (Fintype.card (Σ i, Fin (d i))) → ℝ) → ℝ := fun z ↦ f (G z)
  let b : Fin (Fintype.card (Σ i, Fin (d i))) → H := fun q ↦ a (e.symm q).1 (e.symm q).2
  have hbcoord (i : Fin n) (k : Fin (d i)) : b (e ⟨i, k⟩) = a i k := by
    simp only [b]
    rw [e.symm_apply_apply]
  let Z : Ω → (Fin (Fintype.card (Σ i, Fin (d i))) → ℝ) := fun w q ↦ ζ (b q) w
  have hπ_cont (j : Fin n) : ContDiff ℝ 1 (π j) := by
    apply contDiff_pi.2
    intro l
    exact contDiff_apply ℝ (fun _ : Fin (Fintype.card (Σ i, Fin (d i))) ↦ ℝ) (e ⟨j, l⟩)
  have hG_cont : ContDiff ℝ 1 G := by
    apply contDiff_pi.2
    intro j
    exact (hg_cont j).fun_comp (hπ_cont j)
  have hF_cont : ContDiff ℝ 1 F := hf.fun_comp hG_cont
  have hpartial (z : Fin (Fintype.card (Σ i, Fin (d i))) → ℝ) (i : Fin n) (k : Fin (d i)) :
      partialDeriv (e ⟨i, k⟩) F z =
        partialDeriv i f (G z) * partialDeriv k (g i) (π i z) := by
    exact partialDeriv_comp_blocks f g hf.differentiable_one
      (fun j ↦ (hg_cont j).differentiable_one) z i k
  have hF_bound : ∃ C : ℝ, ∀ q z, ‖partialDeriv q F z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb
    choose c hc using hg_bound
    refine ⟨|C| * ∑ i, |c i|, fun q z ↦ ?_⟩
    rcases hσ : e.symm q with ⟨i, k⟩
    have hq : q = e ⟨i, k⟩ := by
      calc
        q = e (e.symm q) := (e.apply_symm_apply q).symm
        _ = e ⟨i, k⟩ := congrArg e hσ
    rw [hq, hpartial]
    calc
      ‖partialDeriv i f (G z) * partialDeriv k (g i) (π i z)‖ =
          ‖partialDeriv i f (G z)‖ * ‖partialDeriv k (g i) (π i z)‖ := norm_mul _ _
      _ ≤ |C| * |c i| :=
        mul_le_mul ((hC i (G z)).trans (le_abs_self C))
          ((hc i k (π i z)).trans (le_abs_self (c i))) (norm_nonneg _) (abs_nonneg _)
      _ ≤ |C| * ∑ j, |c j| := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
        exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_univ i)
  have hZX (w : Ω) : G (Z w) = fun j ↦ X j w := by
    funext j
    change g j (π j (Z w)) = X j w
    rw [hX j]
    apply congrArg (g j)
    funext k
    simp only [π, Z, hbcoord]
  refine ⟨_, b, F, hF_cont, hF_bound, ?_, ?_⟩
  · funext w
    change f (fun j ↦ X j w) = f (G (Z w))
    rw [hZX w]
  · funext w
    change (fun w ↦ ∑ i, partialDeriv i f (fun j ↦ X j w) • U i w) w =
      (∑ q, partialDeriv q F (Z w) • b q)
    symm
    calc
      (∑ q, partialDeriv q F (Z w) • b q) =
          ∑ a : Σ i, Fin (d i), partialDeriv (e a) F (Z w) • b (e a) :=
        (Equiv.sum_comp e (fun q ↦ partialDeriv q F (Z w) • b q)).symm
      _ = ∑ i, ∑ k, partialDeriv (e ⟨i, k⟩) F (Z w) • b (e ⟨i, k⟩) :=
        Fintype.sum_sigma _
      _ = ∑ i, ∑ k, (partialDeriv i f (G (Z w)) *
          partialDeriv k (g i) (π i (Z w))) • a i k := by
        apply Finset.sum_congr rfl
        intro i _hi
        apply Finset.sum_congr rfl
        intro k _hk
        rw [hpartial]
        rw [hbcoord]
      _ = ∑ i, partialDeriv i f (G (Z w)) •
          ∑ k, partialDeriv k (g i) (π i (Z w)) • a i k := by
        simp only [Finset.smul_sum, mul_smul]
      _ = ∑ i, partialDeriv i f (fun j ↦ X j w) • U i w := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hZX w, hU i]
        simp only [π, Z, hbcoord]

end
end Kallenberg.Internal.MalliavinCalculus.CylinderComposition
