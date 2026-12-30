/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Passage from the rational levels to all levels

The rational numbers accumulate at every real number from the right. So the properties of a function
of the level that is right-continuous, uniformly on bounded time intervals, pass from the rational
levels to all levels. Everything here is about one fixed path. -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- The rational numbers accumulate at every real number from the right. -/
theorem neBot_nhdsGT_inf_principal_range_ratCast (a : ℝ) : (𝓝[>] a ⊓ 𝓟 (Set.range ((↑) : ℚ → ℝ))).NeBot := by
  rw [(nhdsGT_basis a).inf_principal_neBot_iff]
  intro u hu
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hu
  exact ⟨q, ⟨hq1, hq2⟩, q, rfl⟩

/-- A property that holds at all rational numbers holds eventually along the rational numbers that
decrease to `a`. -/
theorem eventually_nhdsGT_inf_principal_range_ratCast {p : ℝ → Prop} (hp : ∀ q : ℚ, p q) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a ⊓ 𝓟 (Set.range ((↑) : ℚ → ℝ)), p b := by
  refine Filter.mem_inf_of_right (mem_principal.2 ?_)
  rintro _ ⟨q, rfl⟩
  exact hp q

/-- Two functions on `ℝ` that agree at the rational numbers have the same right limit at `a`, if
both have one. -/
theorem eq_of_tendsto_nhdsGT_of_eq_rat {E : Type*} [TopologicalSpace E] [T2Space E] {f g : ℝ → E} {a : ℝ} {x y : E}
    (hf : Tendsto f (𝓝[>] a) (𝓝 x)) (hg : Tendsto g (𝓝[>] a) (𝓝 y)) (h : ∀ q : ℚ, f q = g q) : x = y := by
  have := neBot_nhdsGT_inf_principal_range_ratCast a
  exact tendsto_nhds_unique
    ((hf.mono_left inf_le_left).congr' (eventually_nhdsGT_inf_principal_range_ratCast (p := fun b ↦ f b = g b) h a))
    (hg.mono_left inf_le_left)

variable {x : ℝ≥0 → ℝ} {l : ℝ → ℝ≥0 → ℝ}

/-- The values at the level `a` are the limits of the values at the rational levels that decrease to
`a`. -/
theorem tendsto_nhdsGT_inf_principal_range_ratCast
    (hr : ∀ (a : ℝ) (T : ℝ≥0), TendstoUniformlyOn l (l a) (𝓝[>] a) (Set.Iic T)) (a : ℝ) (t : ℝ≥0) :
    Tendsto (fun b ↦ l b t) (𝓝[>] a ⊓ 𝓟 (Set.range ((↑) : ℚ → ℝ))) (𝓝 (l a t)) :=
  ((hr a t).tendsto_at (Set.mem_Iic.2 le_rfl)).mono_left inf_le_left

/-- If `l` is constant at each rational level on the time intervals on which the continuous path `x`
avoids this level, then the same holds at each real level. -/
theorem eq_of_forall_ne_of_forall_rat (hx : Continuous x)
    (hn : ∀ (q : ℚ) (p r : ℝ≥0), p ≤ r → (∀ s ∈ Set.Icc p r, x s ≠ q) → l q r = l q p)
    (hr : ∀ (a : ℝ) (T : ℝ≥0), TendstoUniformlyOn l (l a) (𝓝[>] a) (Set.Iic T))
    {a : ℝ} {p r : ℝ≥0} (hpr : p ≤ r) (ha : ∀ s ∈ Set.Icc p r, x s ≠ a) : l a r = l a p := by
  have := neBot_nhdsGT_inf_principal_range_ratCast a
  have hopen : (x '' Set.Icc p r)ᶜ ∈ 𝓝 a := by
    refine (isCompact_Icc.image hx).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨s, hs, hsa⟩
    exact ha s hs hsa
  have h1 : ∀ᶠ b in 𝓝[>] a ⊓ 𝓟 (Set.range ((↑) : ℚ → ℝ)), b ∈ (x '' Set.Icc p r)ᶜ :=
    (inf_le_left.trans nhdsWithin_le_nhds) hopen
  have h2 := eventually_nhdsGT_inf_principal_range_ratCast
    (p := fun b ↦ ∀ p r : ℝ≥0, p ≤ r → (∀ s ∈ Set.Icc p r, x s ≠ b) → l b r = l b p) hn a
  refine tendsto_nhds_unique ((tendsto_nhdsGT_inf_principal_range_ratCast hr a r).congr' ?_)
    (tendsto_nhdsGT_inf_principal_range_ratCast hr a p)
  filter_upwards [h1, h2] with b hb1 hb2
  exact hb2 p r hpr fun s hs hsb ↦ hb1 ⟨s, hs, hsb⟩

/-- Monotonicity in time passes from the rational levels to all levels. -/
theorem monotone_of_forall_rat (hm : ∀ q : ℚ, Monotone (l q))
    (hr : ∀ (a : ℝ) (T : ℝ≥0), TendstoUniformlyOn l (l a) (𝓝[>] a) (Set.Iic T)) (a : ℝ) : Monotone (l a) := by
  have := neBot_nhdsGT_inf_principal_range_ratCast a
  intro s t hst
  refine le_of_tendsto_of_tendsto (tendsto_nhdsGT_inf_principal_range_ratCast hr a s)
    (tendsto_nhdsGT_inf_principal_range_ratCast hr a t) ?_
  filter_upwards [eventually_nhdsGT_inf_principal_range_ratCast (p := fun b ↦ Monotone (l b)) hm a] with b hb
  exact hb hst

/-- Continuity in time passes from the rational levels to all levels. -/
theorem continuous_of_forall_rat (hc : ∀ q : ℚ, Continuous (l q))
    (hr : ∀ (a : ℝ) (T : ℝ≥0), TendstoUniformlyOn l (l a) (𝓝[>] a) (Set.Iic T)) (a : ℝ) : Continuous (l a) := by
  have := neBot_nhdsGT_inf_principal_range_ratCast a
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  have h1 : TendstoUniformlyOn l (l a) (𝓝[>] a ⊓ 𝓟 (Set.range ((↑) : ℚ → ℝ))) (Set.Iic (t + 1)) :=
    fun u hu ↦ (hr a (t + 1) u hu).filter_mono inf_le_left
  have h2 : ContinuousOn (l a) (Set.Iic (t + 1)) := by
    refine h1.continuousOn (Eventually.frequently ?_)
    filter_upwards [eventually_nhdsGT_inf_principal_range_ratCast (p := fun b ↦ Continuous (l b)) hc a] with b hb
    exact hb.continuousOn
  exact h2.continuousAt (Iic_mem_nhds (lt_add_one t))

/-- If `l` vanishes at time `0` at all rational levels, then it vanishes at time `0` at all levels.
-/
theorem eq_zero_of_forall_rat (h0 : ∀ q : ℚ, l q 0 = 0)
    (hr : ∀ (a : ℝ) (T : ℝ≥0), TendstoUniformlyOn l (l a) (𝓝[>] a) (Set.Iic T)) (a : ℝ) : l a 0 = 0 :=
  eq_of_tendsto_nhdsGT_of_eq_rat (g := fun _ ↦ 0) ((hr a 0).tendsto_at (Set.mem_Iic.2 le_rfl)) tendsto_const_nhds h0

end Kallenberg.Internal.LocalTime
