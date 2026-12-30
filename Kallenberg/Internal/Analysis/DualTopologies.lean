/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Appendix.DefinitionsReflexive
public import Kallenberg.Conditioning.Definitions
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Auxiliary results: The three topologies on the dual of a normed space

Lemmas for the proofs of the statements of `Kallenberg.Appendix.HilbertOperators`. -/

@[expose] public section

open TopologicalSpace
open scoped InnerProductSpace

namespace Kallenberg.Internal.Analysis

/-- Check of the definition: every Hilbert space is reflexive. -/
theorem isReflexive_of_innerProductSpace (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    NormedSpace.IsReflexive 𝕜 H := by
  intro F
  let g : StrongDual 𝕜 H := LinearMap.mkContinuous
    { toFun := fun x ↦ (starRingEnd 𝕜) (F (InnerProductSpace.toDual 𝕜 H x))
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp [map_smulₛₗ] } ‖F‖ fun x ↦ by
        simpa using F.le_opNorm (InnerProductSpace.toDual 𝕜 H x)
  have hg : ∀ x, g x = (starRingEnd 𝕜) (F (InnerProductSpace.toDual 𝕜 H x)) := fun _ ↦ rfl
  refine ⟨(InnerProductSpace.toDual 𝕜 H).symm g, ?_⟩
  ext f
  obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual 𝕜 H).surjective f
  rw [NormedSpace.dual_def, InnerProductSpace.toDual_apply_apply, ← inner_conj_symm,
    InnerProductSpace.toDual_symm_apply, hg]
  simp

/-- [kallenberg2021], Lemma A3.5 (i). On the dual `X*` of a normed space, the weak-star topology is
contained in the weak topology, which is contained in the norm topology. The two inequalities are
written in this order, with `≤` for "finer than". -/
theorem weakTopology_le_weakStarTopology_and_normTopology_le_weakTopology (𝕜 X : Type*)
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    TopologicalSpace.induced (toWeakSpace 𝕜 (StrongDual 𝕜 X)) inferInstance ≤
        TopologicalSpace.induced (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) inferInstance ∧
      (inferInstance : TopologicalSpace (StrongDual 𝕜 X)) ≤
        TopologicalSpace.induced (toWeakSpace 𝕜 (StrongDual 𝕜 X)) inferInstance := by
  constructor
  · have h : Continuous fun a : WeakSpace 𝕜 (StrongDual 𝕜 X) ↦
        StrongDual.toWeakDual ((toWeakSpace 𝕜 (StrongDual 𝕜 X)).symm a) :=
      WeakDual.continuous_of_continuous_eval fun y ↦
        WeakBilin.eval_continuous (topDualPairing 𝕜 (StrongDual 𝕜 X)).flip
          (NormedSpace.inclusionInDoubleDual 𝕜 X y)
    refine (induced_mono h.le_induced).trans_eq ?_
    rw [induced_compose]
    rfl
  · exact (toWeakSpaceCLM 𝕜 (StrongDual 𝕜 X)).continuous.le_induced

/-- For [kallenberg2021], Lemma A3.5 (ii), the weak-star and weak topologies on the continuous dual
`X*` of a normed space over a nontrivially normed field agree if and only if `X` is reflexive. For a
reflexive space where the norm topology differs from both, see
`Kallenberg.not_forall_isReflexive_dualTopologies_eq`. -/
theorem weakStarTopology_eq_weakTopology_iff_isReflexive (𝕜 X : Type*)
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    TopologicalSpace.induced (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) inferInstance =
        TopologicalSpace.induced (toWeakSpace 𝕜 (StrongDual 𝕜 X)) inferInstance ↔
      NormedSpace.IsReflexive 𝕜 X := by
  constructor
  · intro h F
    have hF : Continuous fun a : WeakDual 𝕜 X ↦ F (WeakDual.toStrongDual a) := by
      have h1 : Continuous fun a : WeakSpace 𝕜 (StrongDual 𝕜 X) ↦
          F ((toWeakSpace 𝕜 (StrongDual 𝕜 X)).symm a) :=
        WeakBilin.eval_continuous (topDualPairing 𝕜 (StrongDual 𝕜 X)).flip F
      have h2 : Continuous fun a : WeakDual 𝕜 X ↦
          toWeakSpace 𝕜 (StrongDual 𝕜 X) (WeakDual.toStrongDual a) := by
        rw [continuous_iff_le_induced]
        have h3 := congrArg (TopologicalSpace.induced (WeakDual.toStrongDual (𝕜 := 𝕜) (E := X))) h
        rw [induced_compose, induced_compose] at h3
        exact (induced_id.symm.trans h3).le
      exact h1.comp h2
    obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing 𝕜 X)
      ⟨F.toLinearMap.comp (WeakDual.toStrongDual (𝕜 := 𝕜) (E := X)).toLinearMap, hF⟩
    refine ⟨x, ?_⟩
    ext f
    exact DFunLike.congr_fun hx (StrongDual.toWeakDual f)
  · intro h
    refine le_antisymm ?_
      (weakTopology_le_weakStarTopology_and_normTopology_le_weakTopology 𝕜 X).1
    have h1 : Continuous fun a : WeakDual 𝕜 X ↦
        toWeakSpace 𝕜 (StrongDual 𝕜 X) (WeakDual.toStrongDual a) := by
      refine WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 (StrongDual 𝕜 X)).flip
        fun F ↦ ?_
      obtain ⟨x, rfl⟩ := h F
      exact WeakDual.eval_continuous x
    refine (induced_mono h1.le_induced).trans_eq ?_
    rw [induced_compose]
    rfl

/-- If the weak topology of a normed space is the norm topology, then the space has finite
dimension. -/
private theorem finiteDimensional_of_norm_le_weak (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y]
    (h : TopologicalSpace.induced (toWeakSpace 𝕜 Y) inferInstance ≤
      (inferInstance : TopologicalSpace Y)) : FiniteDimensional 𝕜 Y := by
  have h1 : Continuous (toWeakSpace 𝕜 Y).symm := by
    rw [continuous_iff_le_induced]
    refine le_trans (le_of_eq ?_) (induced_mono h)
    rw [induced_compose]
    exact induced_id.symm
  have h2 : (toWeakSpace 𝕜 Y).symm ⁻¹' Metric.ball 0 1 ∈ nhds (0 : WeakSpace 𝕜 Y) :=
    h1.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (0 : Y) one_pos)
  obtain ⟨U, hU, hsub⟩ := ((topDualPairing 𝕜 Y).flip.hasBasis_weakBilin).mem_iff.1 h2
  obtain ⟨s, r, hr, rfl⟩ := (SeminormFamily.basisSets_iff _).1 hU
  let L : Y →ₗ[𝕜] (s → 𝕜) := LinearMap.pi fun F ↦ F.1.toLinearMap
  refine FiniteDimensional.of_injective L ((injective_iff_map_eq_zero L).2 fun y hy ↦ ?_)
  have hy' : ∀ F ∈ s, F y = 0 := fun F hF ↦ congrFun hy ⟨F, hF⟩
  by_contra hy0
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hball : ((‖y‖⁻¹ : ℝ) : 𝕜) • y ∈
      (s.sup (topDualPairing 𝕜 Y).flip.toSeminormFamily).ball 0 r := by
    refine (Seminorm.mem_ball_zero _).2 (Seminorm.finset_sup_apply_lt hr fun F hF ↦ ?_)
    change ‖F (((‖y‖⁻¹ : ℝ) : 𝕜) • y)‖ < r
    rw [map_smul, hy' F hF, smul_zero, norm_zero]
    exact hr
  have : ‖((‖y‖⁻¹ : ℝ) : 𝕜) • y‖ < 1 := mem_ball_zero_iff.1 (hsub hball)
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hyn), inv_mul_cancel₀ hyn.ne'] at this
  exact lt_irrefl _ this

/-- As a supplement to [kallenberg2021], Lemma A3.5 (ii), let `X` be a real or complex normed space.
On its continuous dual `X*`, the weak topology equals the norm topology if and only if `X` is
finite-dimensional, and the same holds for the weak-star topology. Thus the three topologies agree
if and only if `X` is finite-dimensional. -/
theorem dualTopologies_eq_normTopology_iff_finiteDimensional (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    (TopologicalSpace.induced (toWeakSpace 𝕜 (StrongDual 𝕜 X)) inferInstance =
        (inferInstance : TopologicalSpace (StrongDual 𝕜 X)) ↔ FiniteDimensional 𝕜 X) ∧
      (TopologicalSpace.induced (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) inferInstance =
          (inferInstance : TopologicalSpace (StrongDual 𝕜 X)) ↔
        FiniteDimensional 𝕜 X) := by
  obtain ⟨h1, h2⟩ := weakTopology_le_weakStarTopology_and_normTopology_le_weakTopology 𝕜 X
  have key : TopologicalSpace.induced (toWeakSpace 𝕜 (StrongDual 𝕜 X)) inferInstance ≤
      (inferInstance : TopologicalSpace (StrongDual 𝕜 X)) → FiniteDimensional 𝕜 X := by
    intro h
    have : FiniteDimensional 𝕜 (StrongDual 𝕜 X) := finiteDimensional_of_norm_le_weak 𝕜 _ h
    let T : X →ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 X) := (topDualPairing 𝕜 X).flip
    have hT : Function.Injective T := fun x y hxy ↦
      (NormedSpace.inclusionInDoubleDualLi (E := X) 𝕜).injective
        (ContinuousLinearMap.ext fun f ↦ DFunLike.congr_fun hxy f)
    exact Module.Finite.of_injective T hT
  have key2 : FiniteDimensional 𝕜 X →
      TopologicalSpace.induced (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) inferInstance ≤
        (inferInstance : TopologicalSpace (StrongDual 𝕜 X)) := by
    intro h
    have : FiniteDimensional 𝕜 (StrongDual 𝕜 X) := Module.Finite.equiv LinearMap.toContinuousLinearMap
    have : FiniteDimensional 𝕜 (WeakDual 𝕜 X) :=
      Module.Finite.equiv (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X))
    have hc : Continuous (WeakDual.toStrongDual (𝕜 := 𝕜) (E := X)) :=
      LinearMap.continuous_of_finiteDimensional
        (WeakDual.toStrongDual (𝕜 := 𝕜) (E := X)).toLinearMap
    refine (induced_mono hc.le_induced).trans_eq ?_
    rw [induced_compose]
    exact induced_id
  exact ⟨⟨fun h ↦ key h.le, fun h ↦ le_antisymm (h1.trans (key2 h)) h2⟩,
    ⟨fun h ↦ key (h1.trans h.le), fun h ↦ le_antisymm (key2 h) (h2.trans h1)⟩⟩

/-- The space `l²` has infinite dimension. -/
private theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro h
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  exact not_finite_iff_infinite.2 inferInstance b.orthonormal.linearIndependent.finite

/-- A counterexample for the reading of [kallenberg2021], Lemma A3.5 (ii), in which reflexivity
implies agreement of the weak-star, weak and norm topologies on `X*`. For the real Hilbert space
`X = l²`, the weak-star and weak topologies on `X*` agree and the norm topology differs from both.
-/
theorem not_forall_isReflexive_dualTopologies_eq :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X], NormedSpace.IsReflexive ℝ X →
      TopologicalSpace.induced (StrongDual.toWeakDual (𝕜 := ℝ) (E := X)) inferInstance =
          TopologicalSpace.induced (toWeakSpace ℝ (StrongDual ℝ X)) inferInstance ∧
        TopologicalSpace.induced (toWeakSpace ℝ (StrongDual ℝ X)) inferInstance =
          (inferInstance : TopologicalSpace (StrongDual ℝ X)) := by
  intro h
  exact not_finiteDimensional_l2 ((dualTopologies_eq_normTopology_iff_finiteDimensional ℝ _).1.1
    (h (lp (fun _ : ℕ ↦ ℝ) 2) (isReflexive_of_innerProductSpace ℝ _)).2)

end Kallenberg.Internal.Analysis
