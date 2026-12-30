/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsSemigroup
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Feller processes: continuous functions vanishing at infinity

Shared lemmas on `C₀(S, ℝ)` and on the filter `cocompact`, for the proofs of the statements of
`Kallenberg.Internal.Feller`. -/

@[expose] public section

open Filter
open scoped Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

section Norm

variable {S : Type*} [TopologicalSpace S]

/-- The values of a function in `C₀(S)` are bounded by its norm. -/
theorem norm_apply_le_norm_zeroAtInfty (f : C₀(S, ℝ)) (x : S) : ‖f x‖ ≤ ‖f‖ :=
  f.toBCF.norm_coe_le_norm x

/-- The value `f x` is a continuous function of the pair `(f, x)`, for `f ∈ C₀(S)` and `x ∈ S`. -/
theorem continuous_eval_zeroAtInfty : Continuous fun q : C₀(S, ℝ) × S ↦ q.1 q.2 := by
  refine continuous_iff_continuousAt.mpr fun ⟨f, x⟩ ↦ ?_
  have h1 : Tendsto (fun q : C₀(S, ℝ) × S ↦ (q.1 - f) q.2) (𝓝 (f, x)) (𝓝 0) :=
    squeeze_zero_norm (fun q ↦ norm_apply_le_norm_zeroAtInfty (q.1 - f) q.2)
      (tendsto_iff_norm_sub_tendsto_zero.mp (continuous_fst.tendsto (f, x)))
  have h2 : Tendsto (fun q : C₀(S, ℝ) × S ↦ f q.2) (𝓝 (f, x)) (𝓝 (f x)) :=
    (f.continuous.comp continuous_snd).tendsto (f, x)
  simpa [ContinuousAt] using h1.add h2

/-- The extension of `f ∈ C₀(S)` by `0` at `∞` is bounded by the norm of `f`. -/
theorem abs_toOnePoint_le [R1Space S] (f : C₀(S, ℝ)) (y : OnePoint S) : |f.toOnePoint y| ≤ ‖f‖ := by
  induction y using OnePoint.rec with
  | infty => simp
  | coe x => exact norm_apply_le_norm_zeroAtInfty f x

/-- Evaluation at a point of `S ∪ {∞}`, as a continuous linear form on `C₀(S)`. -/
noncomputable def evalOnePointCLM [R1Space S] (y : OnePoint S) : C₀(S, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f : C₀(S, ℝ) ↦ f.toOnePoint y
      map_add' := fun f g ↦ by rw [ZeroAtInftyContinuousMap.toOnePoint_add, ContinuousMap.add_apply]
      map_smul' := fun c f ↦ by rw [ZeroAtInftyContinuousMap.toOnePoint_smul, ContinuousMap.smul_apply, RingHom.id_apply] }
    1 fun f ↦ by simpa using abs_toOnePoint_le f y

end Norm

section PosPart

variable {S : Type*} [TopologicalSpace S]

/-- The positive part `max (f x) 0` of a function `f` in `C₀(S)`. -/
noncomputable def zeroAtInftyPosPart (f : C₀(S, ℝ)) : C₀(S, ℝ) where
  toFun x := max (f x) 0
  continuous_toFun := f.continuous.max continuous_const
  zero_at_infty' := (zero_at_infty f).max_left

/-- The values of the positive part. -/
theorem zeroAtInftyPosPart_apply (f : C₀(S, ℝ)) (x : S) : zeroAtInftyPosPart f x = max (f x) 0 := rfl

/-- The positive part is nonnegative. -/
theorem zeroAtInftyPosPart_nonneg (f : C₀(S, ℝ)) (x : S) : 0 ≤ zeroAtInftyPosPart f x := le_max_right _ _

/-- A function in `C₀(S)` is below its positive part. -/
theorem le_zeroAtInftyPosPart (f : C₀(S, ℝ)) (x : S) : f x ≤ zeroAtInftyPosPart f x := le_max_left _ _

/-- A function `f` in `C₀(S)` is the difference of the positive parts of `f` and `-f`. -/
theorem zeroAtInftyPosPart_sub_zeroAtInftyPosPart_neg (f : C₀(S, ℝ)) :
    zeroAtInftyPosPart f - zeroAtInftyPosPart (-f) = f := by
  ext x
  change max (f x) 0 - max (-f x) 0 = f x
  rcases le_total 0 (f x) with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

/-- The norm of the positive part is at most the norm of the function. -/
theorem norm_zeroAtInftyPosPart_le (f : C₀(S, ℝ)) : ‖zeroAtInftyPosPart f‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro x
  change |max (f x) 0| ≤ ‖f‖
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (norm_apply_le_norm_zeroAtInfty f x)) (norm_nonneg f)

end PosPart

section OnePoint

/-- The constant function `1` on the one-point compactification, viewed as an element of `C₀`. -/
noncomputable def compactifiedOne (S : Type*) [TopologicalSpace S] : C₀(OnePoint S, ℝ) :=
  ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (ContinuousMap.const (OnePoint S) (1 : ℝ))

/-- The function `compactifiedOne S` takes the value `1` everywhere. -/
theorem compactifiedOne_apply {S : Type*} [TopologicalSpace S] (z : OnePoint S) : compactifiedOne S z = 1 := rfl

end OnePoint

section Cocompact

/-- Translation by a fixed vector maps the filter `cocompact` to itself. -/
theorem tendsto_add_right_cocompact {E : Type*} [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] (y : E) :
    Tendsto (fun x : E ↦ x + y) (cocompact E) (cocompact E) :=
  (Homeomorph.addRight y).map_cocompact.le

/-- In a normed group whose closed balls are compact, the filter `cocompact` is countably generated.
-/
theorem isCountablyGenerated_cocompact (E : Type*) [NormedAddCommGroup E] [ProperSpace E] :
    (cocompact E).IsCountablyGenerated :=
  (comap_dist_left_atTop_eq_cocompact (0 : E)).symm ▸ inferInstance

end Cocompact

end Kallenberg.Internal.Feller
