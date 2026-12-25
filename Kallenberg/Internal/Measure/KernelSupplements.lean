/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Auxiliary results for `Kallenberg.Kernel.Supplements`

* `ProbabilityTheory.Kernel.isSFiniteKernel_withDensity_of_measurable`: the density kernel of an
  s-finite kernel with respect to any jointly measurable `ℝ≥0∞`-valued density is s-finite.
* `ProbabilityTheory.Kernel.exists_isSFiniteKernel_map_section`: the fiberwise image of an s-finite
  kernel under a jointly measurable map is an s-finite kernel.
* `HilbertBasis.lift_cardinal_mk_le`: the index type of a Hilbert basis of a real Hilbert space is
  not larger than the index type of any other Hilbert basis. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

/-- The density kernel of an s-finite kernel with respect to a jointly measurable density with
values in `ℝ≥0∞` (possibly infinite) is s-finite. Mathlib's `IsSFiniteKernel.withDensity` covers
finite-valued densities; here the density is written as a countable sum of finite-valued ones. -/
theorem isSFiniteKernel_withDensity_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (κ : Kernel α β) [IsSFiniteKernel κ] {f : α → β → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) : IsSFiniteKernel (κ.withDensity f) := by
  classical
  let g : ℕ → α → β → ℝ≥0∞ := fun n a b =>
    if f a b = ∞ then 1 else if n = 0 then f a b else 0
  have hg : ∀ n, Measurable (Function.uncurry (g n)) := by
    intro n
    change Measurable fun p : α × β =>
      if f p.1 p.2 = ∞ then (1 : ℝ≥0∞) else if n = 0 then f p.1 p.2 else 0
    refine Measurable.ite (hf (measurableSet_singleton ∞)) measurable_const ?_
    by_cases hn : n = 0
    · simp only [hn, ite_true]
      exact hf
    · simp only [hn, ite_false]
      exact measurable_const
  have hsum : (∑' n, g n) = f := by
    ext a b
    have hs : Summable g := Pi.summable.mpr fun _ => Pi.summable.mpr fun _ => ENNReal.summable
    have h1 : (∑' n, g n) a = ∑' n, g n a := Pi.tsum_apply hs
    rw [h1, ENNReal.tsum_apply]
    by_cases h : f a b = ∞
    · simp only [g, h, ite_true]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    · simp [g, h]
  rw [← hsum, withDensity_tsum κ hg]
  refine isSFiniteKernel_sum (hκs := fun n => IsSFiniteKernel.withDensity κ fun a b => ?_)
  simp only [g]
  split_ifs with h1 h2
  · exact ENNReal.one_ne_top
  · exact h1
  · exact ENNReal.zero_ne_top

/-- The fiberwise image `a ↦ (κ a).map (f (a, ·))` of an s-finite kernel `κ` under a jointly
measurable map `f` is an s-finite kernel; it is the image of `deterministic id ×ₖ κ` under `f`. -/
theorem exists_isSFiniteKernel_map_section {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {f : α × β → γ} (hf : Measurable f) :
    ∃ η : Kernel α γ, IsSFiniteKernel η ∧ ∀ a, η a = (κ a).map (fun b ↦ f (a, b)) := by
  refine ⟨((Kernel.deterministic id measurable_id) ×ₖ κ).map f, inferInstance, fun a => ?_⟩
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod,
    Measure.map_map hf measurable_prodMk_left]
  rfl

end ProbabilityTheory.Kernel

namespace HilbertBasis

universe u v w

/-- In a real Hilbert space, the index type of a Hilbert basis `b'` has cardinality at most that
of the index type of any Hilbert basis `b`. For finite `b` this is linear algebra (`b` is then an
algebraic basis); for infinite `b`, each `b i` has nonzero inner product with only countably many
`b' j`, and each `b' j` has nonzero inner product with some `b i`. -/
theorem lift_cardinal_mk_le {H : Type w} {ι : Type u} {ι' : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ι ℝ H)
    (b' : HilbertBasis ι' ℝ H) :
    Cardinal.lift.{u} (Cardinal.mk ι') ≤ Cardinal.lift.{v} (Cardinal.mk ι) := by
  rcases finite_or_infinite ι with hι | hι
  · have := Fintype.ofFinite ι
    have h1 := b'.orthonormal.linearIndependent.cardinal_lift_le_rank
    have h2 := b.toOrthonormalBasis.toBasis.mk_eq_rank
    rw [← Cardinal.lift_le.{w}, Cardinal.lift_lift, Cardinal.lift_lift]
    have h1' := Cardinal.lift_le.{u}.2 h1
    have h2' := congrArg Cardinal.lift.{v} h2
    simp only [Cardinal.lift_lift] at h1' h2'
    exact h1'.trans h2'.symm.le
  · have hex : ∀ j, ∃ i, inner ℝ (b i) (b' j) ≠ 0 := by
      intro j
      by_contra! h
      have hs := b.hasSum_repr (b' j)
      simp only [b.repr_apply_apply, h, zero_smul] at hs
      have h0 : b' j = 0 := hs.unique hasSum_zero
      have hn := b'.orthonormal.1 j
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    choose c hc using hex
    have hfib : ∀ i, Cardinal.lift.{u} (Cardinal.mk (c ⁻¹' {i})) ≤ Cardinal.aleph0 := by
      intro i
      rw [Cardinal.lift_le_aleph0]
      have hsum := b'.orthonormal.inner_products_summable (x := b i)
      refine Set.Countable.le_aleph0 (hsum.countable_support.mono ?_)
      intro j hj
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hj
      have := hc j
      rw [hj, real_inner_comm] at this
      simpa [Function.mem_support] using this
    calc Cardinal.lift.{u} (Cardinal.mk ι')
        ≤ Cardinal.lift.{v} (Cardinal.mk ι) * Cardinal.aleph0 :=
          Cardinal.lift_mk_le_lift_mk_mul_of_lift_mk_preimage_le c hfib
      _ = Cardinal.lift.{v} (Cardinal.mk ι) :=
          Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_lift.2 (Cardinal.aleph0_le_mk ι))

end HilbertBasis
