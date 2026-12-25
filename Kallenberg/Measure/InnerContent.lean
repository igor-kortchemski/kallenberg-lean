/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Kallenberg.Measure.PositiveFunctional

/-! # Inner contents on open sets

[kallenberg2021], 2.27.

An inner content is a function of the open sets. Mathlib's `MeasureTheory.Content` is a function of
the compact sets. -/

@[expose] public section

open MeasureTheory TopologicalSpace Set
open scoped ENNReal NNReal CompactlySupported

namespace MeasureTheory

variable {S : Type*} [TopologicalSpace S]

/-- [kallenberg2021], before Lemma 2.27: an inner content is a nondecreasing function
`μ : 𝒢 → [0, ∞]` of the open sets, finite on the open sets with compact closure, finitely additive
and countably subadditive, with the inner continuity (7): `μ G` is the supremum of `μ U` over the
open sets `U` with compact closure contained in `G`. The value at `∅` is `0`, see
`IsInnerContent.empty`. -/
structure IsInnerContent (μ : Opens S → ℝ≥0∞) : Prop where
  mono : Monotone μ
  lt_top_of_isCompact_closure : ∀ G : Opens S, IsCompact (closure (G : Set S)) → μ G < ∞
  sup_eq_add_of_disjoint : ∀ G H : Opens S, Disjoint (G : Set S) H → μ (G ⊔ H) = μ G + μ H
  iSup_le_tsum : ∀ G : ℕ → Opens S, μ (⨆ n, G n) ≤ ∑' n, μ (G n)
  eq_iSup_of_closure_subset : ∀ G : Opens S,
    μ G = ⨆ (U : Opens S) (_ : IsCompact (closure (U : Set S))) (_ : closure (U : Set S) ⊆ G), μ U

/-- An inner content vanishes on `∅`. -/
theorem IsInnerContent.empty {μ : Opens S → ℝ≥0∞} (hμ : IsInnerContent μ) : μ ⊥ = 0 := by
  have h := hμ.sup_eq_add_of_disjoint ⊥ ⊥ (by simp)
  have hfin := hμ.lt_top_of_isCompact_closure ⊥ (by simp)
  rw [sup_idem] at h
  exact (ENNReal.add_right_inj hfin.ne).1 (h.symm.trans (add_zero _).symm)

/-- [kallenberg2021], before Lemma 2.26: `f ≺ V` means that `f` is a continuous function with
compact support and values in `[0, 1]`, and that its support is contained in the interior of `V`.
The support is the closure of `{f > 0}`. -/
def IsSubordinateTo (f : C_c(S, ℝ≥0)) (V : Set S) : Prop :=
  (∀ x, f x ≤ 1) ∧ tsupport f ⊆ interior V

/-- [kallenberg2021], Lemma 2.27: the function `ν G = sup {μ f ; f ≺ G}` of the open sets, for a
functional `μ` on `Ĉ₊(S)`. -/
noncomputable def functionalContent (Λ : C_c(S, ℝ≥0) → ℝ≥0) (G : Opens S) : ℝ≥0∞ :=
  ⨆ (f : C_c(S, ℝ≥0)) (_ : IsSubordinateTo f G), (Λ f : ℝ≥0∞)

end MeasureTheory

namespace Kallenberg

variable {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]

/-- The value of `functionalContent Λ` on an open set is that of the Riesz measure of `Λ`. -/
theorem functionalContent_eq_rieszMeasure [MeasurableSpace S] [BorelSpace S] (L : C_c(S, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0) (G : Opens S) :
    functionalContent L G = NNRealRMK.rieszMeasure L G := by
  refine le_antisymm (iSup₂_le fun f hf ↦ ?_) ?_
  · rw [← NNRealRMK.lintegral_rieszMeasure L f]
    have hsub : tsupport f ⊆ (G : Set S) := by simpa [G.isOpen.interior_eq] using hf.2
    calc ∫⁻ x, f x ∂NNRealRMK.rieszMeasure L ≤ ∫⁻ x, (G : Set S).indicator 1 x ∂NNRealRMK.rieszMeasure L := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ (G : Set S)
          · simpa [hx] using hf.1 x
          · have : f x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsub h)
            simp [this]
      _ = NNRealRMK.rieszMeasure L G := lintegral_indicator_one G.isOpen.measurableSet
  · rw [G.isOpen.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKG ↦ iSup_le fun hK ↦ ?_
    obtain ⟨g, hg1, hgc, hgs, hg01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK G.isOpen hKG
    let f : C_c(S, ℝ≥0) := ⟨⟨fun x ↦ (g x).toNNReal, by fun_prop⟩, HasCompactSupport.comp_left hgc (g := Real.toNNReal) (by simp)⟩
    have hf : IsSubordinateTo f G := by
      refine ⟨fun x ↦ by simpa [f] using (hg01 x).2, ?_⟩
      rw [G.isOpen.interior_eq]
      refine (closure_mono fun x hx ↦ ?_).trans hgs
      intro h0
      exact hx (by simp [f, show g x = 0 from h0])
    refine le_trans ?_ (le_iSup₂_of_le f hf le_rfl)
    rw [← NNRealRMK.lintegral_rieszMeasure L f, ← lintegral_indicator_one hK.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ K
    · simp [hx, f, hg1 hx]
    · simp [hx]

/-- [kallenberg2021], Lemma 2.27: for a positive linear functional `Λ` on `Ĉ₊(S)`, that is, an
additive map into `[0, ∞)`, the function `ν G = sup {Λ f ; f ≺ G}` is an inner content. The space is
locally compact and Hausdorff; it need not be second countable. -/
theorem isInnerContent_functionalContent (Λ : C_c(S, ℝ≥0) → ℝ≥0) (hΛ : ∀ f g, Λ (f + g) = Λ f + Λ g) :
    IsInnerContent (functionalContent Λ) := by
  obtain ⟨L, hL⟩ := NNRealRMK.exists_linearMap_of_additive Λ hΛ
  obtain rfl : (L : C_c(S, ℝ≥0) → ℝ≥0) = Λ := funext hL
  borelize S
  have hν : functionalContent L = fun G : Opens S ↦ NNRealRMK.rieszMeasure L G :=
    funext fun G ↦ functionalContent_eq_rieszMeasure L G
  rw [hν]
  refine ⟨fun G H h ↦ measure_mono h, fun G hG ↦ (measure_mono subset_closure).trans_lt hG.measure_lt_top,
    fun G H h ↦ measure_union h H.isOpen.measurableSet, fun G ↦ ?_, fun G ↦ ?_⟩
  · simpa using measure_iUnion_le fun n ↦ (G n : Set S)
  · refine le_antisymm ?_ (iSup_le fun U ↦ iSup₂_le fun _ hU ↦ measure_mono (subset_closure.trans hU))

    rw [G.isOpen.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKG ↦ iSup_le fun hK ↦ ?_
    obtain ⟨V, hVo, hKV, hVG, hVc⟩ := exists_open_between_and_isCompact_closure hK G.isOpen hKG
    exact (measure_mono hKV).trans (le_iSup_of_le ⟨V, hVo⟩ (le_iSup₂_of_le hVc hVG le_rfl))

end Kallenberg
