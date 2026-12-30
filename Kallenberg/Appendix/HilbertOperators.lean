/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Appendix.DefinitionsReflexive
public import Kallenberg.Internal.Analysis.DualTopologies
public import Kallenberg.Internal.Analysis.ProjectionCriteria
public import Kallenberg.Internal.Analysis.SeparableHilbert
public import Kallenberg.Conditioning.Definitions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Topologies on the dual, separable Hilbert spaces, unitary operators and projections

[kallenberg2021], A3.5, A3.8, A4.4, A4.5, A4.8. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

universe u v

/-! ### Reflexive spaces -/

namespace Kallenberg

/-- Check of the definition: every Hilbert space is reflexive. -/
theorem isReflexive_of_innerProductSpace (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    NormedSpace.IsReflexive 𝕜 H := by
  exact Kallenberg.Internal.Analysis.isReflexive_of_innerProductSpace 𝕜 H

/-! ### Lemma A3.5: topologies on the dual -/

section DualTopologies

/-- [kallenberg2021], Lemma A3.5 (i). On the dual `X*` of a normed space, the weak-star topology is
contained in the weak topology, which is contained in the norm topology. The two inequalities are
written in this order, with `≤` for "finer than". -/
theorem weakTopology_le_weakStarTopology_and_normTopology_le_weakTopology (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    TopologicalSpace.induced (toWeakSpace 𝕜 (StrongDual 𝕜 X)) inferInstance ≤ TopologicalSpace.induced (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) inferInstance ∧
      (inferInstance : TopologicalSpace (StrongDual 𝕜 X)) ≤ TopologicalSpace.induced (toWeakSpace 𝕜 (StrongDual 𝕜 X)) inferInstance := by
  exact Kallenberg.Internal.Analysis.weakTopology_le_weakStarTopology_and_normTopology_le_weakTopology 𝕜 X

/-- For [kallenberg2021], Lemma A3.5 (ii), the weak-star and weak topologies on the continuous dual
`X*` of a normed space over a nontrivially normed field agree if and only if `X` is reflexive. For a
reflexive space where the norm topology differs from both, see
`Kallenberg.not_forall_isReflexive_dualTopologies_eq`. -/
theorem weakStarTopology_eq_weakTopology_iff_isReflexive (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    TopologicalSpace.induced (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) inferInstance = TopologicalSpace.induced (toWeakSpace 𝕜 (StrongDual 𝕜 X)) inferInstance ↔
      NormedSpace.IsReflexive 𝕜 X := by
  exact Kallenberg.Internal.Analysis.weakStarTopology_eq_weakTopology_iff_isReflexive 𝕜 X

/-- As a supplement to [kallenberg2021], Lemma A3.5 (ii), let `X` be a real or complex normed space.
On its continuous dual `X*`, the weak topology equals the norm topology if and only if `X` is
finite-dimensional, and the same holds for the weak-star topology. Thus the three topologies agree
if and only if `X` is finite-dimensional. -/
theorem dualTopologies_eq_normTopology_iff_finiteDimensional (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    (TopologicalSpace.induced (toWeakSpace 𝕜 (StrongDual 𝕜 X)) inferInstance = (inferInstance : TopologicalSpace (StrongDual 𝕜 X)) ↔ FiniteDimensional 𝕜 X) ∧
      (TopologicalSpace.induced (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) inferInstance = (inferInstance : TopologicalSpace (StrongDual 𝕜 X)) ↔
        FiniteDimensional 𝕜 X) := by
  exact Kallenberg.Internal.Analysis.dualTopologies_eq_normTopology_iff_finiteDimensional 𝕜 X

/-- A counterexample for the reading of [kallenberg2021], Lemma A3.5 (ii), in which reflexivity
implies agreement of the weak-star, weak and norm topologies on `X*`. For the real Hilbert space
`X = l²`, the weak-star and weak topologies on `X*` agree and the norm topology differs from both.
-/
theorem not_forall_isReflexive_dualTopologies_eq :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X], NormedSpace.IsReflexive ℝ X →
      TopologicalSpace.induced (StrongDual.toWeakDual (𝕜 := ℝ) (E := X)) inferInstance = TopologicalSpace.induced (toWeakSpace ℝ (StrongDual ℝ X)) inferInstance ∧
        TopologicalSpace.induced (toWeakSpace ℝ (StrongDual ℝ X)) inferInstance = (inferInstance : TopologicalSpace (StrongDual ℝ X)) := by
  exact Kallenberg.Internal.Analysis.not_forall_isReflexive_dualTopologies_eq

end DualTopologies

/-! ### Lemma A3.8: separable Hilbert spaces -/

section SeparableHilbert

/-- For [kallenberg2021], Lemma A3.8, let `H` be an infinite-dimensional real Hilbert space. The
following conditions are equivalent. * The first condition, (i), is that `H` is separable. * The
second and third conditions correspond to (ii). Some ONB of `H` is countably infinite. Every ONB of
`H` is countably infinite. The index types are in the universe of `H`, which suffices to index every
ONB by its set of vectors. * The fourth condition, (iii), is that `H` is linearly isometric to `l²`
by a surjective map. * The last two conditions correspond to (iv). For every measure `μ` such that
`L²(μ)` is separable and infinite-dimensional, there is a surjective linear isometry from `H` to
`L²(μ)`. The same holds for every σ-finite measure `μ` that is not carried by a finite set on a
space `S` with a countably generated σ-field containing all singletons, for instance a standard
Borel space. For an infinite-dimensional `L²(μ)` that is nonseparable even though `μ` is a
probability measure and is not carried by a finite set, see
`Kallenberg.exists_isProbabilityMeasure_isEmpty_l2_linearIsometryEquiv_Lp`. -/
theorem separableSpace_hilbert_tfae (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (hH : ¬ FiniteDimensional ℝ H) :
    List.TFAE [
      SeparableSpace H,
      ∃ (ι : Type u) (_ : HilbertBasis ι ℝ H), Countable ι ∧ Infinite ι,
      ∀ (ι : Type u) (_ : HilbertBasis ι ℝ H), Countable ι ∧ Infinite ι,
      Nonempty (H ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2),
      ∀ (S : Type v) [MeasurableSpace S] (μ : Measure S), SeparableSpace (Lp ℝ 2 μ) → ¬ FiniteDimensional ℝ (Lp ℝ 2 μ) →
        Nonempty (H ≃ₗᵢ[ℝ] Lp ℝ 2 μ),
      ∀ (S : Type v) [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] [MeasurableSingletonClass S] (μ : Measure S) [SigmaFinite μ],
        (∀ F : Set S, F.Finite → μ Fᶜ ≠ 0) → Nonempty (H ≃ₗᵢ[ℝ] Lp ℝ 2 μ)] := by
  exact Kallenberg.Internal.Analysis.separableSpace_hilbert_tfae H hH

/-- [kallenberg2021], Lemma A3.8, the equivalence of (i) and (iv) for one given measure. If `L²(μ)`
is separable and has infinite dimension, a real Hilbert space `H` is isomorphic to `L²(μ)` iff it is
separable and has infinite dimension. -/
theorem nonempty_linearIsometryEquiv_Lp_two_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [SeparableSpace (Lp ℝ 2 μ)] (hμ : ¬ FiniteDimensional ℝ (Lp ℝ 2 μ)) :
    Nonempty (H ≃ₗᵢ[ℝ] Lp ℝ 2 μ) ↔ SeparableSpace H ∧ ¬ FiniteDimensional ℝ H := by
  exact Kallenberg.Internal.Analysis.nonempty_linearIsometryEquiv_Lp_two_iff H μ hμ

/-- A measure-theoretic interpretation of infinite support in
[kallenberg2021], Lemma A3.8 (iv). For a σ-finite measure on a countably
separated measurable space, for instance a standard Borel space, `L²(μ)`
has finite dimension iff `μ` is carried by a finite set. This can fail on
other spaces. A probability measure on an infinite set with the trivial
σ-field has one-dimensional `L²` and no finite measurable set of full measure. -/
theorem finiteDimensional_Lp_two_iff_exists_finite {S : Type*} [MeasurableSpace S] [MeasurableSpace.CountablySeparated S] (μ : Measure S) [SigmaFinite μ] :
    FiniteDimensional ℝ (Lp ℝ 2 μ) ↔ ∃ F : Set S, F.Finite ∧ μ Fᶜ = 0 := by
  exact Kallenberg.Internal.Analysis.finiteDimensional_Lp_two_iff_exists_finite μ

/-- A counterexample for the reading of [kallenberg2021], Lemma A3.8 (iv), in which an
infinite-dimensional `L²(μ)` may be used without a separability condition. The law `μ` of
independent fair coins indexed by `ℝ` is a probability measure that is not carried by a finite set.
Its real `L²(μ)` is infinite-dimensional and admits no surjective linear isometry from `l²`. -/
theorem exists_isProbabilityMeasure_isEmpty_l2_linearIsometryEquiv_Lp :
    ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S), IsProbabilityMeasure μ ∧ (∀ F : Set S, F.Finite → μ Fᶜ ≠ 0) ∧
      ¬ FiniteDimensional ℝ (Lp ℝ 2 μ) ∧ IsEmpty (lp (fun _ : ℕ ↦ ℝ) 2 ≃ₗᵢ[ℝ] Lp ℝ 2 μ) := by
  exact Kallenberg.Internal.Analysis.exists_isProbabilityMeasure_isEmpty_l2_linearIsometryEquiv_Lp

end SeparableHilbert

/-! ### Lemma A4.4: unitary operators -/

section Unitary

/-- For [kallenberg2021], Lemma A4.4, let `U` be a bounded linear operator on a real or complex
Hilbert space `H`. The following conditions are equivalent. * The first two conditions correspond to
(i). The operator `U` belongs to Mathlib's group of unitary elements. Equivalently,
`U U* = U* U = I`. * The third condition corresponds to (ii). The operator `U` is a surjective
isometry. For a counterexample without surjectivity, see
`Kallenberg.not_unitaryIffIsometryWithoutSurjectivity`. * The last three conditions correspond to
(iii). For every ONB `(b_i)`, the family `(U b_i)` is an ONB with the same index type. For every ONB
`(b_i)`, the set of vectors `U b_i` is the set of vectors of an ONB. For some ONB `(b_i)`, the
family `(U b_i)` is an ONB with the same index type. For an example where the images only belong to
an ONB, see `Kallenberg.not_unitaryIffMapsHilbertBasisIntoHilbertBasis`. The index types are in the
universe of `H`, as in `Kallenberg.separableSpace_hilbert_tfae`. -/
theorem unitary_tfae {𝕜 : Type*} [RCLike 𝕜] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (U : H →L[𝕜] H) :
    List.TFAE [
      U ∈ unitary (H →L[𝕜] H),
      U ∘L ContinuousLinearMap.adjoint U = .id 𝕜 H ∧ ContinuousLinearMap.adjoint U ∘L U = .id 𝕜 H,
      Isometry U ∧ Function.Surjective U,
      ∀ (ι : Type u) (b : HilbertBasis ι 𝕜 H), ∃ c : HilbertBasis ι 𝕜 H, ⇑c = U ∘ b,
      ∀ (ι : Type u) (b : HilbertBasis ι 𝕜 H), ∃ (κ : Type u) (c : HilbertBasis κ 𝕜 H), range c = range (U ∘ b),
      ∃ (ι : Type u) (b c : HilbertBasis ι 𝕜 H), ⇑c = U ∘ b] := by
  exact Kallenberg.Internal.Analysis.unitary_tfae U

end Unitary

/-! ### Lemma A4.5: orthogonal decomposition -/

section Decomposition

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (M : ClosedSubmodule 𝕜 H)

/-- For [kallenberg2021], Lemma A4.5 (i), let `M` be a closed subspace of the Hilbert space `H`.
Every `x` has a unique decomposition `x = y + z` with `y ∈ M` and `z ∈ M^⊥`. These conditions hold
exactly when `y = π_M x` and `z = π_{M^⊥} x`, with the orthogonal projections given by Mathlib's
`starProjection`. -/
theorem existsUnique_add_mem_orthogonal_and_iff_eq_starProjection (x : H) :
    (∃! p : H × H, p.1 ∈ M ∧ p.2 ∈ M.toSubmoduleᗮ ∧ x = p.1 + p.2) ∧
      ∀ y z : H, (y ∈ M ∧ z ∈ M.toSubmoduleᗮ ∧ x = y + z) ↔ y = M.toSubmodule.starProjection x ∧ z = M.toSubmoduleᗮ.starProjection x := by
  exact Kallenberg.Internal.Analysis.existsUnique_add_mem_orthogonal_and_iff_eq_starProjection M x

/-- [kallenberg2021], Lemma A4.5 (ii). The element `y = π_M x` of the decomposition is the unique
element of `M` that minimizes the distance to `x`. -/
theorem existsUnique_norm_sub_le_and_iff_eq_starProjection (x : H) :
    (∃! y : H, y ∈ M ∧ ∀ w ∈ M, ‖x - y‖ ≤ ‖x - w‖) ∧
      ∀ y : H, (y ∈ M ∧ ∀ w ∈ M, ‖x - y‖ ≤ ‖x - w‖) ↔ y = M.toSubmodule.starProjection x := by
  exact Kallenberg.Internal.Analysis.existsUnique_norm_sub_le_and_iff_eq_starProjection M x

/-- [kallenberg2021], Lemma A4.5 (iii). The projection `π_M` is a bounded linear operator on `H`, by
its type, with norm at most `1`, and `π_M + π_{M^⊥} = I`. -/
theorem norm_starProjection_le_one_and_add_orthogonal_eq_id :
    ‖M.toSubmodule.starProjection‖ ≤ 1 ∧ M.toSubmodule.starProjection + M.toSubmoduleᗮ.starProjection = .id 𝕜 H := by
  exact Kallenberg.Internal.Analysis.norm_starProjection_le_one_and_add_orthogonal_eq_id M

end Decomposition

/-! ### Lemma A4.8: commuting projections -/

section Commutativity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (M N : ClosedSubmodule ℝ H)

/-- [kallenberg2021], Lemma A4.8. For closed subspaces `M` and `N` of a real Hilbert space, the
following conditions are equivalent.
* First condition, (i): `M` and `N` are conditionally orthogonal given `M ∩ N`, that is, the
  projections of `M` and `N` on `(M ∩ N)^⊥` are orthogonal.
* Second condition, (ii): `π_M π_N = π_N π_M`.
* Last two conditions, (iii): `π_M π_N = π_R` for some closed subspace `R`; the same for
  `R = M ∩ N`. -/
theorem condOrthogonal_inf_tfae_starProjection_comp :
    List.TFAE [
      (M ⊓ N).toSubmodule.CondOrthogonal M.toSubmodule N.toSubmodule,
      M.toSubmodule.starProjection ∘L N.toSubmodule.starProjection = N.toSubmodule.starProjection ∘L M.toSubmodule.starProjection,
      ∃ R : ClosedSubmodule ℝ H, M.toSubmodule.starProjection ∘L N.toSubmodule.starProjection = R.toSubmodule.starProjection,
      M.toSubmodule.starProjection ∘L N.toSubmodule.starProjection = (M ⊓ N).toSubmodule.starProjection] := by
  exact Kallenberg.Internal.Analysis.condOrthogonal_inf_tfae_starProjection_comp M N

/-- [kallenberg2021], Lemma A4.8, last sentence: if `π_M π_N = π_R` for a closed subspace `R`, then
`R = M ∩ N`. -/
theorem eq_inf_of_starProjection_comp_eq_starProjection (R : ClosedSubmodule ℝ H)
    (h : M.toSubmodule.starProjection ∘L N.toSubmodule.starProjection = R.toSubmodule.starProjection) : R = M ⊓ N := by
  exact Kallenberg.Internal.Analysis.eq_inf_of_starProjection_comp_eq_starProjection M N R h

end Commutativity

end Kallenberg
