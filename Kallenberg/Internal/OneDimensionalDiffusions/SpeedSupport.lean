/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Auxiliary results: Local mass, support and exceptional atoms

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`: a
measure which is carried by the closure of an interval, and is positive and finite on the compact
segments of its interior, is s-finite, has its singular set among the endpoints, and charges every
neighborhood of every point of the closure. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace SpeedSupport

variable {I : Set ℝ} {ν : Measure ℝ}

/-- The static conditions on a speed measure `ν` of an interval `I` with interior points: `ν` is `0`
outside the closure of `I`, and `ν [a, b] ∈ (0, ∞)` for all `a < b` in the interior of `I`. Nothing
is imposed on the masses of the endpoints. -/
def Base (I : Set ℝ) (ν : Measure ℝ) : Prop :=
  I.OrdConnected ∧ (interior I).Nonempty ∧ ν (closure I)ᶜ = 0 ∧
    ∀ a ∈ interior I, ∀ b ∈ interior I, a < b → 0 < ν (Set.Icc a b) ∧ ν (Set.Icc a b) < ∞

/-- Every interior point has a neighborhood of finite mass. -/
private theorem exists_nhds_lt_top (h : Base I ν) {x : ℝ} (hx : x ∈ interior I) : ∃ U ∈ 𝓝 x, ν U < ∞ := by
  obtain ⟨hI, hne, -, hseg⟩ := h
  obtain ⟨a, b, hab, hun⟩ := IntervalEnds.exhaust hI hne
  rw [hun] at hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
  exact ⟨Set.Icc (a n) (b n), Icc_mem_nhds hn.1 hn.2, (hseg _ (hab n).1 _ (hab n).2.1 (hab n).2.2.1).2⟩

/-- A measure that satisfies `Base I ν` is finite on the compact subsets of the interior of `I`. -/
theorem finiteCompact (h : Base I ν) {K : Set ℝ} (hk : IsCompact K) (hi : K ⊆ interior I) : ν K < ∞ := by
  refine hk.measure_lt_top_of_nhdsWithin fun x hx ↦ ?_
  obtain ⟨U, hU, hlt⟩ := exists_nhds_lt_top h (hi hx)
  exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hlt⟩

/-- The closure of an interval with interior points has at most two points outside the interior. -/
private theorem exists_closure_subset (hI : I.OrdConnected) (hne : (interior I).Nonempty) :
    ∃ l r : ℝ, closure I ⊆ interior I ∪ {l, r} := by
  obtain ⟨a, b, -, -, hint, hcl, -⟩ := IntervalEnds.ends hI hne
  refine ⟨a.toReal, b.toReal, fun x hx ↦ ?_⟩
  rw [hcl] at hx
  obtain ⟨hax, hxb⟩ : a ≤ (x : EReal) ∧ (x : EReal) ≤ b := hx
  rcases hax.eq_or_lt with rfl | hax
  · simp
  rcases hxb.eq_or_lt with rfl | hxb
  · simp
  have hmem : (x : EReal) ∈ ((↑) '' interior I : Set EReal) := by
    rw [hint]
    exact ⟨hax, hxb⟩
  obtain ⟨y, hy, hyx⟩ := hmem
  exact Or.inl (EReal.coe_injective hyx ▸ hy)

/-- A measure that satisfies `Base I ν` is s-finite, even if an endpoint has infinite mass: it is
absolutely continuous with respect to the sum of its restrictions to countably many segments and of
two unit masses. -/
private theorem sFinite (h : Base I ν) : SFinite ν := by
  obtain ⟨hI, hne, hcompl, hseg⟩ := h
  obtain ⟨a, b, hab, hun⟩ := IntervalEnds.exhaust hI hne
  obtain ⟨l, r, hlr⟩ := exists_closure_subset hI hne
  have hfin : ∀ n, IsFiniteMeasure (ν.restrict (Set.Ioo (a n) (b n))) := fun n ↦
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Set.Ioo_subset_Icc_self).trans_lt
        (hseg _ (hab n).1 _ (hab n).2.1 (hab n).2.2.1).2⟩
  have hac : ν ≪ Measure.sum (fun n ↦ ν.restrict (Set.Ioo (a n) (b n))) + (Measure.dirac l + Measure.dirac r) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    simp only [Measure.add_apply, add_eq_zero, Measure.sum_apply _ hs, ENNReal.tsum_eq_zero,
      Measure.restrict_apply hs, Measure.dirac_apply' _ hs, Set.indicator_apply_eq_zero, Pi.one_apply,
      one_ne_zero, imp_false] at h0
    obtain ⟨hn, hl, hr⟩ := h0
    have hsub : s ⊆ (⋃ n, s ∩ Set.Ioo (a n) (b n)) ∪ (closure I)ᶜ := by
      intro x hx
      by_cases hxc : x ∈ closure I
      · rcases hlr hxc with hxi | rfl | rfl
        · rw [hun] at hxi
          obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 hxi
          exact Or.inl (Set.mem_iUnion.2 ⟨n, hx, hxn⟩)
        · exact absurd hx hl
        · exact absurd hx hr
      · exact Or.inr hxc
    exact measure_mono_null hsub (measure_union_null (measure_iUnion_null hn) hcompl)
  exact sfinite_of_absolutelyContinuous hac

/-- A measure that satisfies `Base I ν` charges every neighborhood of every point of the closure of
`I`. -/
private theorem measure_nhds_pos (h : Base I ν) {x : ℝ} (hx : x ∈ closure I) {U : Set ℝ} (hU : U ∈ 𝓝 x) : 0 < ν U := by
  obtain ⟨hI, hne, -, hseg⟩ := h
  have hconv : Convex ℝ I := hI.convex
  rw [← hconv.closure_interior_eq_closure_of_nonempty_interior hne] at hx
  obtain ⟨y, hyU, hyI⟩ := mem_closure_iff_nhds.1 hx _ (interior_mem_nhds.2 hU)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_interior) y ⟨hyU, hyI⟩
  have hsub : Set.Icc y (y + ε / 2) ⊆ interior U ∩ interior I := by
    intro z hz
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hlt : y < y + ε / 2 := by linarith
  exact (hseg y hyI _ (hsub (Set.right_mem_Icc.2 hlt.le)).2 hlt).1.trans_le
    (measure_mono fun z hz ↦ interior_subset (hsub hz).1)

/-- Local mass, support and exceptional atoms of a measure `ν` that satisfies `Base I ν`: it is
s-finite and not `0`, its singular set contains no interior point of `I` and is contained in the
closure of `I`, and it charges every neighborhood of every point of the closure of `I`. -/
theorem facts (h : Base I ν) :
    SFinite ν ∧ ν ≠ 0 ∧ Disjoint (interior I) ν.singularitySet ∧ ν.singularitySet ⊆ closure I ∧
      ∀ x ∈ closure I, ∀ U ∈ 𝓝 x, 0 < ν U := by
  refine ⟨sFinite h, ?_, ?_, ?_, fun x hx U hU ↦ measure_nhds_pos h hx hU⟩
  · rintro rfl
    obtain ⟨x, hx⟩ := h.2.1
    simpa using measure_nhds_pos h (subset_closure (interior_subset hx)) univ_mem
  · refine Set.disjoint_left.2 fun x hx hs ↦ ?_
    obtain ⟨U, hU, hlt⟩ := exists_nhds_lt_top h hx
    exact hlt.ne (hs U hU)
  · intro x hs
    by_contra hx
    have htop : ν (closure I)ᶜ = ∞ := hs _ (isClosed_closure.isOpen_compl.mem_nhds hx)
    rw [h.2.2.1] at htop
    exact ENNReal.zero_ne_top htop

end SpeedSupport

end Kallenberg.Internal.OneDimensionalDiffusions
