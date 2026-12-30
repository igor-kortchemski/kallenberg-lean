/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.ExponentialRateCalculus
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Separation.Regular

/-! # Auxiliary results: Regularization and uniqueness of the rate

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.ContractionPrinciples`. -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal Topology

namespace Kallenberg.Internal.LargeDeviations

section RateRegularization

variable {S : Type*} [TopologicalSpace S] {I : S → ℝ≥0∞}

/-- The limit inferior of a function at `x`, where the point `x` itself is allowed, is at most its
value at `x`. -/
private lemma liminf_nhds_le {x : S} : liminf I (𝓝 x) ≤ I x := by
  refine liminf_le_of_frequently_le' (f := 𝓝 x) (u := I) (x := I x) ?_
  rw [Filter.frequently_iff]
  intro s hs
  exact ⟨x, mem_of_mem_nhds hs, le_rfl⟩

/-- On an open set, the function `x ↦ liminf_{y → x} I y`, where `y = x` is allowed, has the same
infimum as `I`. -/
theorem iInf_liminf_nhds_eq_iInf_of_isOpen {G : Set S} (hG : IsOpen G) :
    (⨅ x ∈ G, liminf I (𝓝 x)) = ⨅ x ∈ G, I x := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
    exact (biInf_le (fun y ↦ liminf I (𝓝 y)) hx).trans (liminf_nhds_le (I := I) (x := x))
  · refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hG.mem_nhds hx] with y hy
    exact biInf_le (fun z ↦ I z) hy

/-- For every function `I` with values in `[0, ∞]`, the function `x ↦ liminf_{y → x} I y`, where
`y = x` is allowed, is lower semicontinuous. -/
private lemma lowerSemicontinuous_liminf_nhds : LowerSemicontinuous fun x ↦ liminf I (𝓝 x) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  have hset : (fun x : S ↦ liminf I (𝓝 x)) ⁻¹' Set.Ioi c = {x | c < liminf I (𝓝 x)} := rfl
  rw [hset]
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change c < liminf I (𝓝 x) at hx
  obtain ⟨c', hcc', hc'x⟩ := exists_between hx
  have hev : ∀ᶠ y in 𝓝 x, c' < I y := eventually_lt_of_lt_liminf hc'x
  obtain ⟨U, hUsub, hUo, hUX⟩ := eventually_nhds_iff.1 hev
  refine Filter.mem_of_superset (hUo.mem_nhds hUX) ?_
  intro y hy
  exact lt_of_lt_of_le hcc' (le_liminf_of_le (f := 𝓝 y) (u := I) (a := c') (by isBoundedDefault) (by
    filter_upwards [hUo.mem_nhds hy] with z hz
    exact le_of_lt (hUsub z hz)))

end RateRegularization

section Principle

variable {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : ι → Measure S} {ε : ι → ℝ}
  {l : Filter ι} {I J : S → ℝ≥0∞}

/-- [kallenberg2021], Lemma 24.8 (i): the rate can be chosen lower semicontinuous. Precisely,
`x ↦ liminf_{y → x} I y`, where `y = x` is allowed, is lower semicontinuous, at most `I`, and again
a rate for the same laws. -/
theorem hasLargeDeviationPrinciple_liminf_nhds (h : HasLargeDeviationPrinciple μ ε l I) :
    LowerSemicontinuous (fun x ↦ liminf I (𝓝 x)) ∧ (∀ x, liminf I (𝓝 x) ≤ I x) ∧
      HasLargeDeviationPrinciple μ ε l fun x ↦ liminf I (𝓝 x) := by
  refine ⟨lowerSemicontinuous_liminf_nhds, fun x ↦ liminf_nhds_le (I := I) (x := x), ?_⟩
  refine ⟨h.tendsto_speed, ?_, ?_⟩
  · intro G hG
    rw [iInf_liminf_nhds_eq_iInf_of_isOpen hG]
    exact h.le_liminf_of_isOpen G hG
  · intro F hF
    have hinf : (⨅ x ∈ F, liminf I (𝓝 x)) ≤ ⨅ x ∈ F, I x := by
      refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
      exact (biInf_le (fun y ↦ liminf I (𝓝 y)) hx).trans (liminf_nhds_le (I := I) (x := x))
    have hcoe : ((⨅ x ∈ F, liminf I (𝓝 x) : ℝ≥0∞) : EReal) ≤
        ((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) :=
      EReal.coe_ennreal_le_coe_ennreal_iff.2 hinf
    have hneg : -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) ≤
        -((⨅ x ∈ F, liminf I (𝓝 x) : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.2 hcoe
    exact (h.limsup_le_of_isClosed F hF).trans hneg

/-- For two rates satisfying the large deviation principle, if the second is lower semicontinuous,
then it is pointwise at most the first. -/
private lemma le_of_hasLargeDeviationPrinciple [RegularSpace S] [l.NeBot]
    (hI : HasLargeDeviationPrinciple μ ε l I) (hJ : HasLargeDeviationPrinciple μ ε l J)
    (hJ' : LowerSemicontinuous J) : J ≤ I := by
  intro x
  by_contra hnot
  have hlt : I x < J x := not_le.mp hnot
  obtain ⟨c, hIxc, hcJx⟩ := exists_between hlt
  have hsuper : IsOpen (J ⁻¹' Set.Ioi c) := hJ'.isOpen_preimage c
  obtain ⟨t, ht_mem, ht_closed, ht_sub⟩ :=
    exists_mem_nhds_isClosed_subset (hsuper.mem_nhds hcJx)
  set U : Set S := interior t
  have hU_nhds : U ∈ 𝓝 x := interior_mem_nhds.2 ht_mem
  have hxU : x ∈ U := mem_of_mem_nhds hU_nhds
  have hU_open : IsOpen U := isOpen_interior
  have hclosure_sub : closure U ⊆ J ⁻¹' Set.Ioi c :=
    (closure_minimal interior_subset ht_closed).trans ht_sub
  have hinfU_le : (⨅ y ∈ U, I y) ≤ I x := biInf_le (fun y ↦ I y) hxU
  have hinf_closure_ge : c ≤ ⨅ y ∈ closure U, J y :=
    le_iInf fun y ↦ le_iInf fun hy ↦ le_of_lt (hclosure_sub hy)
  have hstep1 : -((I x : ℝ≥0∞) : EReal) ≤ -((⨅ y ∈ U, I y : ℝ≥0∞) : EReal) :=
    EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hinfU_le)
  have hstep2 : -((⨅ y ∈ U, I y : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i U)) l :=
    hI.le_liminf_of_isOpen U hU_open
  have hstep3 : liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i U)) l ≤
      limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i (closure U))) l :=
    (liminf_mul_log_measure_mono hI.tendsto_speed subset_closure).trans
      (liminf_le_limsup (f := l) (u := fun i ↦ (ε i : EReal) * ENNReal.log (μ i (closure U))))
  have hstep4 : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i (closure U))) l ≤
      -((⨅ y ∈ closure U, J y : ℝ≥0∞) : EReal) :=
    hJ.limsup_le_of_isClosed (closure U) isClosed_closure
  have hstep5 : -((⨅ y ∈ closure U, J y : ℝ≥0∞) : EReal) ≤ -((c : ℝ≥0∞) : EReal) :=
    EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hinf_closure_ge)
  have hchain : -((I x : ℝ≥0∞) : EReal) ≤ -((c : ℝ≥0∞) : EReal) :=
    hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))
  have hc_le_Ix : c ≤ I x := by
    have h1 : ((c : ℝ≥0∞) : EReal) ≤ ((I x : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.1 hchain
    exact EReal.coe_ennreal_le_coe_ennreal_iff.1 h1
  exact hIxc.not_ge hc_le_Ix

/-- [kallenberg2021], Lemma 24.8 (ii): there is at most one lower semicontinuous rate. The space is
regular, for instance metrizable. -/
theorem eq_of_hasLargeDeviationPrinciple [RegularSpace S] [l.NeBot] (hI : HasLargeDeviationPrinciple μ ε l I)
    (hJ : HasLargeDeviationPrinciple μ ε l J) (hI' : LowerSemicontinuous I) (hJ' : LowerSemicontinuous J) : I = J := by
  funext x
  apply le_antisymm
  · exact le_of_hasLargeDeviationPrinciple hJ hI hI' x
  · exact le_of_hasLargeDeviationPrinciple hI hJ hJ' x

/-- [kallenberg2021], Lemma 24.9 (i), first part, formula (16): under a large deviation principle,
`ε log μ(B)` tends to `-inf_B I` for every set `B` with `inf_{B°} I = inf_{B̄} I`. The set need not
be measurable, and `I` may be a raw rate. -/
theorem tendsto_log_measure_of_iInf_interior_eq_iInf_closure (h : HasLargeDeviationPrinciple μ ε l I) {B : Set S}
    (hB : (⨅ x ∈ interior B, I x) = (⨅ x ∈ closure B, I x)) :
    Tendsto (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l (𝓝 (-((⨅ x ∈ B, I x : ℝ≥0∞) : EReal))) := by
  have hε : Tendsto ε l (𝓝[>] 0) := h.tendsto_speed
  have hiB : (⨅ x ∈ interior B, I x) = (⨅ x ∈ B, I x) := by
    refine le_antisymm ?_ (biInf_mono interior_subset)
    exact hB.le.trans (biInf_mono subset_closure)
  have hBi : (⨅ x ∈ B, I x) = (⨅ x ∈ closure B, I x) := by
    refine le_antisymm ?_ (biInf_mono subset_closure)
    exact (biInf_mono interior_subset).trans hB.le
  have hinf : -((⨅ x ∈ B, I x : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l := by
    have h1 := h.le_liminf_of_isOpen (interior B) isOpen_interior
    have h2 := liminf_mul_log_measure_mono (μ := μ) hε (A := interior B) (B := B) interior_subset
    rw [hiB] at h1
    exact h1.trans h2
  have hsup : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i B)) l ≤
      -((⨅ x ∈ B, I x : ℝ≥0∞) : EReal) := by
    have h1 := h.limsup_le_of_isClosed (closure B) isClosed_closure
    have h2 := limsup_mul_log_measure_mono (μ := μ) hε (A := B) (B := closure B) subset_closure
    rw [← hBi] at h1
    exact h2.trans h1
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup

end Principle

end Kallenberg.Internal.LargeDeviations
