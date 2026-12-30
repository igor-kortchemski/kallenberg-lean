/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmDiracShift
public import Kallenberg.Internal.PalmMeasures.PalmMeasureVersion
public import Kallenberg.Internal.PalmMeasures.ReducedCampbellMeasure
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.Internal.PointProcesses.PointMeasure

/-! # Condition (Σ) and tail densities of marked point processes

Proof of Lemma 31.17 (iii) of [kallenberg2021], stated in `Kallenberg.PalmMeasures.GibbsKernels`,
and steps for the Cox criterion, Theorem 31.18.

For the Cox criterion, `insertPoint μ s` is the measure `μ + δ_s` in `𝓜_S`, and `tailDensity A μ` is
the upper limit of `μ((0, n] × A) / n`. If a law on `𝓜_{ℝ × T}` satisfies the insertion identity
`E ∫ F(s, μ) μ(ds) = E ∫ F(s, μ + δ_s) (λ ⊗ V(μ))(ds)`, then `V(μ)(A)` is almost surely the tail
density of `μ`, see `ae_tendsto_window_and_tailDensity_eq`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### Condition (Σ) -/

section Sigma

/-- [kallenberg2021], Lemma 31.17 (iii): under condition (Σ), an event `A` that depends only on
`1_{Bᶜ} ξ`, and that contains `{ξ B = 0}` up to a null event, has probability `1`. The process need
not be simple. The book also assumes that `ξ` is a point process on a localized space; only the
measurability of `ξ` is needed. -/
theorem measure_eq_one_of_hasPosCondVoidProb {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] [Bornology S] {ξ : Ω → Measure S} (hξ : Measurable ξ) (hpos : HasPosCondVoidProb ξ P)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict Bᶜ) inferInstance] A) (hAB : ∀ᵐ ω ∂P, ξ ω B = 0 → ω ∈ A) :
    P A = 1 := by
  have hle : MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict Bᶜ) inferInstance ≤ m :=
    ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB.compl).comp hξ).comap_le
  have hAm : MeasurableSet A := hle _ hA
  have hV : MeasurableSet {ω | ξ ω B = 0} :=
    ((Measure.measurable_coe hB).comp hξ) (measurableSet_singleton 0)
  have h0 : ∫⁻ ω in Aᶜ, condVoidProb ξ B P ω ∂P = 0 := by
    rw [condVoidProb, setLIntegral_condLExp hle P _ hA.compl, lintegral_indicator_one hV,
      Measure.restrict_apply hV]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hAB] with ω hω h
    exact h.2 (hω h.1)
  have hmeas : Measurable (condVoidProb ξ B P) := measurable_condLExp' _ _ _
  rw [lintegral_eq_zero_iff hmeas] at h0
  have h1 : P Aᶜ = 0 := by
    rw [← Measure.restrict_eq_zero, ← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
    filter_upwards [h0, ae_restrict_of_ae (hpos B hB hBb)] with ω h2 h3
    exact h3.ne' h2
  exact (prob_compl_eq_zero_iff hAm).1 h1

end Sigma

/-! ### Insertion of a point -/

section Insertion

variable {S : Type*} [MeasurableSpace S] [Bornology S]

/-- The insertion of a point `s` in a measure `μ` that is finite on bounded sets: the measure
`μ + δ_s`. -/
noncomputable def insertPoint (μ : BoundedlyFiniteMeasure S) (s : S) : BoundedlyFiniteMeasure S :=
  ((μ : Measure S) + Measure.dirac s).boundedlyFiniteVersion

/-- The measure `insertPoint μ s` is `μ + δ_s`. -/
theorem coe_insertPoint (μ : BoundedlyFiniteMeasure S) (s : S) :
    (insertPoint μ s : Measure S) = (μ : Measure S) + Measure.dirac s :=
  Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite (isBoundedlyFinite_add_dirac μ.2 s)

/-- The insertion of a point is jointly measurable in the measure and the point. -/
theorem measurable_insertPoint [LocalizedSpace S] :
    Measurable fun p : BoundedlyFiniteMeasure S × S ↦ insertPoint p.1 p.2 :=
  Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp ((measurable_add_dirac measurable_toMeasure).comp measurable_swap)

/-- For a point measure `μ` that is finite on bounded sets, `δ_s ≤ μ` for `μ`-almost every point
`s`. -/
theorem ae_dirac_le_of_isPointMeasure [StandardBorelSpace S] [LocalizedSpace S] {μ : Measure S} (hb : μ.IsBoundedlyFinite)
    (hp : μ.IsPointMeasure) : ∀ᵐ s ∂μ, Measure.dirac s ≤ μ := by
  obtain ⟨ι, _, σ, hσ⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hb hp
  have h : ∀ᵐ s ∂(Measure.sum fun i ↦ Measure.dirac (σ i)), Measure.dirac s ≤ μ := by
    rw [Measure.ae_sum_iff]
    intro i
    rw [ae_dirac_eq]
    change Measure.dirac (σ i) ≤ μ
    rw [← hσ]
    exact Measure.le_sum (fun i ↦ Measure.dirac (σ i)) i
  rwa [hσ] at h

/-- If `δ_s ≤ μ`, the insertion of `s` in `μ - δ_s` gives `μ`. -/
theorem insertPoint_boundedlyFiniteVersion_sub_dirac {μ : Measure S} (hb : μ.IsBoundedlyFinite) {s : S}
    (hs : Measure.dirac s ≤ μ) :
    insertPoint (μ - Measure.dirac s).boundedlyFiniteVersion s = μ.boundedlyFiniteVersion := by
  rw [insertPoint, Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite (isBoundedlyFinite_sub_dirac hb s),
    Measure.sub_add_cancel_of_le hs]

end Insertion

/-! ### Tail densities -/

section TailDensity

variable {T : Type*} [MeasurableSpace T] [Bornology T]

/-- The mean mass per unit of time of a measure `μ` on `ℝ × T`, for the set of marks `A`: the upper
limit of `μ((0, n] × A) / n`. -/
noncomputable def tailDensity (A : Set T) (μ : BoundedlyFiniteMeasure (ℝ × T)) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) n ×ˢ A) / n) atTop

/-- The tail density is measurable. -/
theorem measurable_tailDensity {A : Set T} (hA : MeasurableSet A) :
    Measurable (tailDensity A) :=
  Measurable.limsup fun _ ↦
    (measurable_boundedlyFiniteMeasure_apply (measurableSet_Ioc.prod hA)).div_const _

/-- The insertion of a point does not change the tail density. -/
theorem tailDensity_insertPoint (A : Set T) (μ : BoundedlyFiniteMeasure (ℝ × T)) (s : ℝ × T) :
    tailDensity A (insertPoint μ s) = tailDensity A μ := by
  have hlim : Tendsto (fun n : ℕ ↦ Measure.dirac s (Set.Ioc (0 : ℝ) n ×ˢ A) / (n : ℝ≥0∞)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun _ ↦ ?_
    simp only [ENNReal.div_eq_inv_mul]
    exact mul_le_of_le_one_right' prob_le_one
  have h := ENNReal.limsup_add_of_right_tendsto_zero hlim
    fun n : ℕ ↦ (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) n ×ˢ A) / n
  rw [tailDensity, tailDensity, ← h]
  congr 1
  funext n
  simp only [coe_insertPoint, Measure.add_apply, ENNReal.add_div, Pi.add_apply]

variable [LocalizedSpace T] {L : Measure (BoundedlyFiniteMeasure (ℝ × T))}
  {V : BoundedlyFiniteMeasure (ℝ × T) → BoundedlyFiniteMeasure T}

/-- The insertion identity for a set `I × A` and a test function that becomes `G'` when a point of
`I × A` is inserted. -/
private lemma lintegral_mul_eq_of_insertion (hV : Measurable V)
    (hI : ∀ F : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞, Measurable F →
      ∫⁻ μ, ∫⁻ s, F (s, μ) ∂(μ : Measure (ℝ × T)) ∂L =
        ∫⁻ μ, ∫⁻ s, F (s, insertPoint μ s) ∂((volume : Measure ℝ).prod (V μ : Measure T)) ∂L)
    {I : Set ℝ} (hIm : MeasurableSet I) {A : Set T} (hA : MeasurableSet A)
    {G G' : BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞} (hG : Measurable G) (hG' : Measurable G')
    (h : ∀ μ, ∀ s ∈ I ×ˢ A, G (insertPoint μ s) = G' μ) :
    ∫⁻ μ, (μ : Measure (ℝ × T)) (I ×ˢ A) * G μ ∂L = volume I * ∫⁻ μ, (V μ : Measure T) A * G' μ ∂L := by
  have hIA : MeasurableSet (I ×ˢ A) := hIm.prod hA
  have h1 := hI (fun p ↦ (I ×ˢ A).indicator (fun _ ↦ G p.2) p.1) <| by
    have : (fun p : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) ↦ (I ×ˢ A).indicator (fun _ ↦ G p.2) p.1) =
        (Prod.fst ⁻¹' (I ×ˢ A)).indicator fun p ↦ G p.2 := rfl
    rw [this]
    exact (hG.comp measurable_snd).indicator (measurable_fst hIA)
  have h2 (μ : BoundedlyFiniteMeasure (ℝ × T)) :
      ∫⁻ s, (I ×ˢ A).indicator (fun _ ↦ G μ) s ∂(μ : Measure (ℝ × T)) = (μ : Measure (ℝ × T)) (I ×ˢ A) * G μ := by
    rw [lintegral_indicator_const hIA, mul_comm]
  have h3 (μ : BoundedlyFiniteMeasure (ℝ × T)) :
      ∫⁻ s, (I ×ˢ A).indicator (fun _ ↦ G (insertPoint μ s)) s ∂((volume : Measure ℝ).prod (V μ : Measure T)) =
        volume I * ((V μ : Measure T) A * G' μ) := by
    have := Measure.sigmaFinite_of_isBoundedlyFinite (V μ : Measure T)
    have he : (fun s ↦ (I ×ˢ A).indicator (fun _ ↦ G (insertPoint μ s)) s) = (I ×ˢ A).indicator fun _ ↦ G' μ := by
      funext s
      by_cases hs : s ∈ I ×ˢ A
      · simp only [Set.indicator_of_mem hs, h μ s hs]
      · simp only [Set.indicator_of_notMem hs]
    rw [he, lintegral_indicator_const hIA, Measure.prod_prod]
    ring
  simp only [h2, h3] at h1
  rw [h1, lintegral_const_mul]
  exact ((measurable_boundedlyFiniteMeasure_apply hA).comp hV).mul hG'

/-- The masses of the windows `(0, n + j] × A`, for `j ≥ 0`. -/
private noncomputable def tailCounts (A : Set T) (n : ℕ) (μ : BoundedlyFiniteMeasure (ℝ × T)) (j : ℕ) : ℝ≥0∞ :=
  (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) ((n + j : ℕ) : ℝ) ×ˢ A)

omit [LocalizedSpace T] in
private lemma measurable_tailCounts {A : Set T} (hA : MeasurableSet A) (n : ℕ) : Measurable (tailCounts A n) :=
  measurable_pi_iff.2 fun _ ↦ measurable_boundedlyFiniteMeasure_apply (measurableSet_Ioc.prod hA)

omit [LocalizedSpace T] in
private lemma window_ne_top {A : Set T} (hAb : Bornology.IsBounded A) (a b : ℝ) (μ : BoundedlyFiniteMeasure (ℝ × T)) :
    (μ : Measure (ℝ × T)) (Set.Ioc a b ×ˢ A) ≠ ∞ :=
  (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded ((Metric.isBounded_Ioc a b).prod hAb)).ne

/-- The two bounded tests: the integrals of `u = 1 / (1 + X)` and of
`(1 + (n - 1) 1{X > 0}) / (1 + S_n)` agree on the events that depend on the counts `S_j`, `j ≥ n`.
Here `X * X⁻¹` is the indicator of `{X > 0}`. -/
private lemma setLIntegral_tests (hV : Measurable V)
    (hI : ∀ F : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞, Measurable F →
      ∫⁻ μ, ∫⁻ s, F (s, μ) ∂(μ : Measure (ℝ × T)) ∂L =
        ∫⁻ μ, ∫⁻ s, F (s, insertPoint μ s) ∂((volume : Measure ℝ).prod (V μ : Measure T)) ∂L)
    {A : Set T} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) {n : ℕ} (hn : 1 ≤ n) {D : Set (ℕ → ℝ≥0∞)}
    (hD : MeasurableSet D) :
    ∫⁻ μ in tailCounts A n ⁻¹' D, (1 + (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) 1 ×ˢ A))⁻¹ ∂L =
      ∫⁻ μ in tailCounts A n ⁻¹' D, (1 + (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) n ×ˢ A))⁻¹ *
        (1 + ((n - 1 : ℕ) : ℝ≥0∞) * ((μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) 1 ×ˢ A) *
          ((μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) 1 ×ˢ A))⁻¹)) ∂L := by
  classical
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let X : BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞ := fun μ ↦ (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) 1 ×ˢ A)
  let Y : BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞ := fun μ ↦ (μ : Measure (ℝ × T)) (Set.Ioc (1 : ℝ) n ×ˢ A)
  let N : BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞ := fun μ ↦ (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) n ×ˢ A)
  have hXm : Measurable X := measurable_boundedlyFiniteMeasure_apply (measurableSet_Ioc.prod hA)
  have hYm : Measurable Y := measurable_boundedlyFiniteMeasure_apply (measurableSet_Ioc.prod hA)
  have hNm : Measurable N := measurable_boundedlyFiniteMeasure_apply (measurableSet_Ioc.prod hA)
  have hXt (μ) : X μ ≠ ∞ := window_ne_top hAb _ _ μ
  have hNt (μ) : N μ ≠ ∞ := window_ne_top hAb _ _ μ
  have hXYN (μ) : X μ + Y μ = N μ := by
    simp only [X, Y, N]
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hn', Set.union_prod,
      measure_union _ (measurableSet_Ioc.prod hA)]
    exact Set.Disjoint.set_prod_left (Set.Ioc_disjoint_Ioc_of_le le_rfl) _ _
  -- the indicator of the event, and its value after an insertion
  let h : (ℕ → ℝ≥0∞) → ℝ≥0∞ := D.indicator 1
  have hh : Measurable h := measurable_one.indicator hD
  let H : BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞ := fun μ ↦ h (tailCounts A n μ)
  let H' : BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞ := fun μ ↦ h fun j ↦ tailCounts A n μ j + 1
  have hHm : Measurable H := hh.comp (measurable_tailCounts hA n)
  have hHm' : Measurable H' :=
    hh.comp (measurable_pi_iff.2 fun j ↦ (measurable_pi_iff.1 (measurable_tailCounts hA n) j).add_const 1)
  have hins (μ : BoundedlyFiniteMeasure (ℝ × T)) {s : ℝ × T} (hs : s ∈ Set.Ioc (0 : ℝ) n ×ˢ A) :
      H (insertPoint μ s) = H' μ := by
    simp only [H, H']
    congr 1
    funext j
    have hs' : s ∈ Set.Ioc (0 : ℝ) ((n + j : ℕ) : ℝ) ×ˢ A :=
      ⟨⟨hs.1.1, hs.1.2.trans (by exact_mod_cast Nat.le_add_right n j)⟩, hs.2⟩
    simp only [tailCounts, coe_insertPoint, Measure.add_apply, Measure.dirac_apply_of_mem hs']
  have hNins (μ : BoundedlyFiniteMeasure (ℝ × T)) {s : ℝ × T} (hs : s ∈ Set.Ioc (0 : ℝ) n ×ˢ A) :
      N (insertPoint μ s) = N μ + 1 := by
    simp only [N, coe_insertPoint, Measure.add_apply, Measure.dirac_apply_of_mem hs]
  have hsub1 : Set.Ioc (0 : ℝ) 1 ×ˢ A ⊆ Set.Ioc (0 : ℝ) n ×ˢ A :=
    Set.prod_mono (Set.Ioc_subset_Ioc_right hn') subset_rfl
  have hsub2 : Set.Ioc (1 : ℝ) n ×ˢ A ⊆ Set.Ioc (0 : ℝ) n ×ˢ A :=
    Set.prod_mono (Set.Ioc_subset_Ioc_left zero_le_one) subset_rfl
  have e1 := lintegral_mul_eq_of_insertion (L := L) hV hI (I := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc hA
    (G := fun μ ↦ H μ * ((X μ)⁻¹ * (1 + N μ)⁻¹)) (G' := fun μ ↦ H' μ * ((1 + X μ)⁻¹ * (1 + (N μ + 1))⁻¹))
    (by fun_prop) (by fun_prop) fun μ s hs ↦ by
      have : X (insertPoint μ s) = 1 + X μ := by
        simp only [X, coe_insertPoint, Measure.add_apply, Measure.dirac_apply_of_mem hs, add_comm]
      rw [hins μ (hsub1 hs), hNins μ (hsub1 hs), this]
  have e2 := lintegral_mul_eq_of_insertion (L := L) hV hI (I := Set.Ioc (1 : ℝ) n) measurableSet_Ioc hA
    (G := fun μ ↦ H μ * ((1 + X μ)⁻¹ * (1 + N μ)⁻¹)) (G' := fun μ ↦ H' μ * ((1 + X μ)⁻¹ * (1 + (N μ + 1))⁻¹))
    (by fun_prop) (by fun_prop) fun μ s hs ↦ by
      have hs1 : s ∉ Set.Ioc (0 : ℝ) 1 ×ˢ A := fun h ↦ absurd h.1.2 (not_le.2 hs.1.1)
      have : X (insertPoint μ s) = X μ := by
        simp only [X, coe_insertPoint, Measure.add_apply,
          Measure.dirac_apply' _ (measurableSet_Ioc.prod hA), Set.indicator_of_notMem hs1, add_zero]
      rw [hins μ (hsub2 hs), hNins μ (hsub2 hs), this]
  have hvol1 : volume (Set.Ioc (0 : ℝ) 1) = 1 := by simp
  have hvol2 : volume (Set.Ioc (1 : ℝ) n) = ((n - 1 : ℕ) : ℝ≥0∞) := by
    rw [Real.volume_Ioc, ← ENNReal.ofReal_natCast, Nat.cast_sub hn, Nat.cast_one]
  rw [hvol1, one_mul] at e1
  rw [hvol2, ← e1] at e2
  have hE : MeasurableSet (tailCounts A n ⁻¹' D) := measurable_tailCounts hA n hD
  have hind (f : BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞) :
      ∫⁻ μ in tailCounts A n ⁻¹' D, f μ ∂L = ∫⁻ μ, H μ * f μ ∂L := by
    rw [← lintegral_indicator hE]
    refine lintegral_congr fun μ ↦ ?_
    by_cases hμ : tailCounts A n μ ∈ D
    · simp [H, h, hμ]
    · simp [H, h, hμ]
  have hpt (μ) : H μ * (1 + X μ)⁻¹ = H μ * (1 + N μ)⁻¹ + Y μ * (H μ * ((1 + X μ)⁻¹ * (1 + N μ)⁻¹)) := by
    have hc : (1 + X μ)⁻¹ * (1 + X μ) = 1 :=
      ENNReal.inv_mul_cancel (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hXt μ⟩)
    have hd : (1 + N μ)⁻¹ * (1 + N μ) = 1 :=
      ENNReal.inv_mul_cancel (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hNt μ⟩)
    calc H μ * (1 + X μ)⁻¹ = H μ * (1 + X μ)⁻¹ * ((1 + N μ)⁻¹ * (1 + N μ)) := by rw [hd, mul_one]
      _ = H μ * (1 + X μ)⁻¹ * ((1 + N μ)⁻¹ * (1 + (X μ + Y μ))) := by rw [hXYN μ]
      _ = H μ * (1 + N μ)⁻¹ * ((1 + X μ)⁻¹ * (1 + X μ)) + Y μ * (H μ * ((1 + X μ)⁻¹ * (1 + N μ)⁻¹)) := by ring
      _ = _ := by rw [hc, mul_one]
  have hpt' (μ) : H μ * ((1 + N μ)⁻¹ * (1 + ((n - 1 : ℕ) : ℝ≥0∞) * (X μ * (X μ)⁻¹))) =
      H μ * (1 + N μ)⁻¹ + ((n - 1 : ℕ) : ℝ≥0∞) * (X μ * (H μ * ((X μ)⁻¹ * (1 + N μ)⁻¹))) := by ring
  rw [hind, hind]
  calc ∫⁻ μ, H μ * (1 + X μ)⁻¹ ∂L
      = ∫⁻ μ, H μ * (1 + N μ)⁻¹ ∂L + ∫⁻ μ, Y μ * (H μ * ((1 + X μ)⁻¹ * (1 + N μ)⁻¹)) ∂L := by
        simp only [hpt]
        exact lintegral_add_left (by fun_prop) _
    _ = ∫⁻ μ, H μ * (1 + N μ)⁻¹ ∂L + ((n - 1 : ℕ) : ℝ≥0∞) * ∫⁻ μ, X μ * (H μ * ((X μ)⁻¹ * (1 + N μ)⁻¹)) ∂L :=
        congrArg _ e2
    _ = ∫⁻ μ, H μ * ((1 + N μ)⁻¹ * (1 + ((n - 1 : ℕ) : ℝ≥0∞) * (X μ * (X μ)⁻¹))) ∂L := by
        simp only [hpt']
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]

/-- The decreasing σ-fields generated by the counts of the windows `(0, j] × A`, for `j ≥ n`. -/
private noncomputable def tailField {A : Set T} (hA : MeasurableSet A) :
    Filtration ℕᵒᵈ (inferInstance : MeasurableSpace (BoundedlyFiniteMeasure (ℝ × T))) where
  seq n := MeasurableSpace.comap (tailCounts A (OrderDual.ofDual n)) inferInstance
  mono' := by
    intro i j hij
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (OrderDual.ofDual_le_ofDual.2 hij)
    have h : tailCounts A (OrderDual.ofDual i) =
        (fun x : ℕ → ℝ≥0∞ ↦ fun l ↦ x (k + l)) ∘ tailCounts A (OrderDual.ofDual j) := by
      funext μ l
      simp only [tailCounts, Function.comp_apply, hk, add_assoc]
    change MeasurableSpace.comap (tailCounts A (OrderDual.ofDual i)) inferInstance ≤
      MeasurableSpace.comap (tailCounts A (OrderDual.ofDual j)) inferInstance
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.2 fun l ↦ measurable_pi_apply (k + l) : Measurable fun x : ℕ → ℝ≥0∞ ↦ fun l ↦ x (k + l)).comap_le
  le' _ := (measurable_tailCounts hA _).comap_le

/-- The conditional form of the two bounded tests:
`E[u | 𝓖_n] = (1 + (n - 1) E[1{X > 0} | 𝓖_n]) / (1 + S_n)`. -/
private lemma condExp_tests [IsProbabilityMeasure L] (hV : Measurable V)
    (hI : ∀ F : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞, Measurable F →
      ∫⁻ μ, ∫⁻ s, F (s, μ) ∂(μ : Measure (ℝ × T)) ∂L =
        ∫⁻ μ, ∫⁻ s, F (s, insertPoint μ s) ∂((volume : Measure ℝ).prod (V μ : Measure T)) ∂L)
    {A : Set T} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ μ ∂L,
      (L[fun μ ↦ ((1 + (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) 1 ×ˢ A))⁻¹).toReal | tailField hA (OrderDual.toDual n)]) μ =
        (1 + ((μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) n ×ˢ A)).toReal)⁻¹ * (1 + ((n - 1 : ℕ) : ℝ) *
          (L[fun μ ↦ ((μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) 1 ×ˢ A) *
            ((μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) 1 ×ˢ A))⁻¹).toReal | tailField hA (OrderDual.toDual n)]) μ) := by
  let X : BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞ := fun μ ↦ (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) 1 ×ˢ A)
  let N : BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞ := fun μ ↦ (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) n ×ˢ A)
  have hXm : Measurable X := measurable_boundedlyFiniteMeasure_apply (measurableSet_Ioc.prod hA)
  have hNm : Measurable N := measurable_boundedlyFiniteMeasure_apply (measurableSet_Ioc.prod hA)
  have hNt (μ) : N μ ≠ ∞ := window_ne_top hAb _ _ μ
  have hle := (tailField hA).le (OrderDual.toDual n)
  let u : BoundedlyFiniteMeasure (ℝ × T) → ℝ := fun μ ↦ ((1 + X μ)⁻¹).toReal
  let v : BoundedlyFiniteMeasure (ℝ × T) → ℝ := fun μ ↦ (X μ * (X μ)⁻¹).toReal
  let a : BoundedlyFiniteMeasure (ℝ × T) → ℝ := fun μ ↦ (1 + (N μ).toReal)⁻¹
  let c : ℝ := ((n - 1 : ℕ) : ℝ)
  have hu1 (μ) : (1 + X μ)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_self_add
  have hv1 (μ) : X μ * (X μ)⁻¹ ≤ 1 := ENNReal.mul_inv_le_one _
  have ha1 (μ) : (1 + N μ)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_self_add
  have hum : Measurable u := by fun_prop
  have hvm : Measurable v := by fun_prop
  have ham : Measurable a := by fun_prop
  have hui : Integrable u L := by
    refine Integrable.of_bound hum.aestronglyMeasurable 1 (.of_forall fun μ ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
  have hvi : Integrable v L := by
    refine Integrable.of_bound hvm.aestronglyMeasurable 1 (.of_forall fun μ ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
  let w : BoundedlyFiniteMeasure (ℝ × T) → ℝ := fun μ ↦ 1 + c * v μ
  have hwi : Integrable w L := (integrable_const 1).add (hvi.const_mul c)
  have hawi : Integrable (a * w) L := by
    refine hwi.bdd_mul (c := 1) ham.aestronglyMeasurable (.of_forall fun μ ↦ ?_)
    have h0 : (0 : ℝ) ≤ (N μ).toReal := ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  -- the equality of the integrals on the events of the σ-field
  have hset (s : Set (BoundedlyFiniteMeasure (ℝ × T))) (hs : MeasurableSet[tailField hA (OrderDual.toDual n)] s) :
      ∫ μ in s, u μ ∂L = ∫ μ in s, (a * w) μ ∂L := by
    obtain ⟨D, hD, rfl⟩ := hs
    have h := setLIntegral_tests hV hI hA hAb hn hD
    have haw (μ) : (a * w) μ = ((1 + N μ)⁻¹ * (1 + ((n - 1 : ℕ) : ℝ≥0∞) * (X μ * (X μ)⁻¹))).toReal := by
      have h1 : ((n - 1 : ℕ) : ℝ≥0∞) * (X μ * (X μ)⁻¹) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_top_of_le_ne_top ENNReal.one_ne_top (hv1 μ))
      simp only [a, w, v, c, Pi.mul_apply]
      rw [ENNReal.toReal_mul (a := (1 + N μ)⁻¹), ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top (hNt μ),
        ENNReal.toReal_add ENNReal.one_ne_top h1, ENNReal.toReal_mul (a := ((n - 1 : ℕ) : ℝ≥0∞)),
        ENNReal.toReal_natCast, ENNReal.toReal_one]
    simp only [haw, u]
    rw [integral_toReal (by fun_prop) (.of_forall fun μ ↦ (hu1 μ).trans_lt ENNReal.one_lt_top),
      integral_toReal (by fun_prop) (.of_forall fun μ ↦ ENNReal.mul_lt_top
        ((ha1 μ).trans_lt ENNReal.one_lt_top) (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
          ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ((hv1 μ).trans_lt ENNReal.one_lt_top)⟩))]
    exact congrArg ENNReal.toReal h
  have h1 : L[a * w | tailField hA (OrderDual.toDual n)] =ᵐ[L] L[u | tailField hA (OrderDual.toDual n)] :=
    ae_eq_condExp_of_forall_setIntegral_eq hle hui (fun _ _ _ ↦ integrable_condExp.integrableOn)
      (fun s hs _ ↦ by rw [setIntegral_condExp hle hawi hs, hset s hs]) stronglyMeasurable_condExp.aestronglyMeasurable
  have haG : StronglyMeasurable[tailField hA (OrderDual.toDual n)] a := by
    have h2 : Measurable[tailField hA (OrderDual.toDual n)] N := by
      have h3 : N = (fun x : ℕ → ℝ≥0∞ ↦ x 0) ∘ tailCounts A n := by
        funext μ
        simp only [N, tailCounts, Function.comp_apply, add_zero]
      rw [h3]
      exact (measurable_pi_apply 0).comp (comap_measurable _)
    exact (Measurable.inv (measurable_const.add h2.ennreal_toReal)).stronglyMeasurable
  have h2 : L[a * w | tailField hA (OrderDual.toDual n)] =ᵐ[L] a * L[w | tailField hA (OrderDual.toDual n)] :=
    condExp_mul_of_stronglyMeasurable_left haG hawi hwi
  have h3 : L[w | tailField hA (OrderDual.toDual n)] =ᵐ[L]
      L[(fun _ ↦ (1 : ℝ)) | tailField hA (OrderDual.toDual n)] + L[c • v | tailField hA (OrderDual.toDual n)] :=
    condExp_add (integrable_const 1) (hvi.const_mul c) _
  have h4 : L[c • v | tailField hA (OrderDual.toDual n)] =ᵐ[L] c • L[v | tailField hA (OrderDual.toDual n)] :=
    condExp_smul c v _
  filter_upwards [h1, h2, h3, h4] with μ e1 e2 e3 e4
  rw [condExp_const hle] at e3
  change (L[u | tailField hA (OrderDual.toDual n)]) μ = a μ * (1 + c * (L[v | tailField hA (OrderDual.toDual n)]) μ)
  rw [← e1, e2, Pi.mul_apply, e3, Pi.add_apply, e4, Pi.smul_apply, smul_eq_mul]

/-- The counts of the windows `(0, n] × A`, divided by `n`, converge almost surely to a finite
limit. -/
private lemma ae_exists_tendsto_window [IsProbabilityMeasure L] (hV : Measurable V)
    (hI : ∀ F : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞, Measurable F →
      ∫⁻ μ, ∫⁻ s, F (s, μ) ∂(μ : Measure (ℝ × T)) ∂L =
        ∫⁻ μ, ∫⁻ s, F (s, insertPoint μ s) ∂((volume : Measure ℝ).prod (V μ : Measure T)) ∂L)
    {A : Set T} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    ∀ᵐ μ : BoundedlyFiniteMeasure (ℝ × T) ∂L, ∃ c : ℝ,
      Tendsto (fun n : ℕ ↦ ((μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) n ×ˢ A)).toReal / n) atTop (𝓝 c) := by
  let X : BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞ := fun μ ↦ (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) 1 ×ˢ A)
  have hXm : Measurable X := measurable_boundedlyFiniteMeasure_apply (measurableSet_Ioc.prod hA)
  let u : BoundedlyFiniteMeasure (ℝ × T) → ℝ := fun μ ↦ ((1 + X μ)⁻¹).toReal
  let v : BoundedlyFiniteMeasure (ℝ × T) → ℝ := fun μ ↦ (X μ * (X μ)⁻¹).toReal
  have hum : Measurable u := by fun_prop
  have hvm : Measurable v := by fun_prop
  have hui : Integrable u L := by
    refine Integrable.of_bound hum.aestronglyMeasurable 1 (.of_forall fun μ ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
  have hvi : Integrable v L := by
    refine Integrable.of_bound hvm.aestronglyMeasurable 1 (.of_forall fun μ ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
  have hup (μ) : 0 < u μ := ENNReal.toReal_pos
    (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, window_ne_top hAb _ _ μ⟩)) (by simp)
  have hle : ⨅ t, tailField hA t ≤ (inferInstance : MeasurableSpace (BoundedlyFiniteMeasure (ℝ × T))) :=
    (iInf_le _ (OrderDual.toDual 0)).trans ((tailField hA).le _)
  have hq := Kallenberg.Internal.PointProcesses.condExp_pos_of_ae_pos hle hui (.of_forall hup)
  have hall := ae_all_iff.2 fun n : ℕ ↦ condExp_tests (L := L) hV hI hA hAb (Nat.le_add_left 1 n)
  filter_upwards [(Kallenberg.tendsto_condExp_atBot (tailField hA) hui).1,
    (Kallenberg.tendsto_condExp_atBot (tailField hA) hvi).1, hq, hall] with μ h1 h2 h3 h4
  have hd : Tendsto (OrderDual.toDual : ℕ → ℕᵒᵈ) atTop atBot :=
    tendsto_atBot.2 fun b ↦ (eventually_ge_atTop (OrderDual.ofDual b)).mono fun _ h ↦ h
  have h1' : Tendsto (fun n : ℕ ↦ (L[u | tailField hA (OrderDual.toDual (n + 1))]) μ) atTop
      (𝓝 ((L[u | ⨅ t, tailField hA t]) μ)) :=
    (h1.comp hd).comp (tendsto_add_atTop_nat 1)
  have h2' : Tendsto (fun n : ℕ ↦ (L[v | tailField hA (OrderDual.toDual (n + 1))]) μ) atTop
      (𝓝 ((L[v | ⨅ t, tailField hA t]) μ)) :=
    (h2.comp hd).comp (tendsto_add_atTop_nat 1)
  refine ⟨(L[v | ⨅ t, tailField hA t]) μ / (L[u | ⨅ t, tailField hA t]) μ, ?_⟩
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have hz : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := ((hz.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hz |>.mul h2')).div h1' h3.ne').sub hz
  simp only [sub_zero, one_mul, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [h1'.eventually (lt_mem_nhds h3)] with n hn
  have h5 := h4 n
  have hs : (0 : ℝ) ≤ ((μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) ×ˢ A)).toReal := ENNReal.toReal_nonneg
  set S := ((μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) ×ˢ A)).toReal
  change (L[u | tailField hA (OrderDual.toDual (n + 1))]) μ =
    (1 + S)⁻¹ * (1 + ((n + 1 - 1 : ℕ) : ℝ) * (L[v | tailField hA (OrderDual.toDual (n + 1))]) μ) at h5
  set q := (L[u | tailField hA (OrderDual.toDual (n + 1))]) μ
  set p := (L[v | tailField hA (OrderDual.toDual (n + 1))]) μ
  rw [Nat.add_sub_cancel] at h5
  have hS : 1 + S ≠ 0 := by positivity
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have h6 : (1 + S) * q = 1 + n * p := by rw [h5]; field_simp
  push_cast
  have h7 : 1 / ((n : ℝ) + 1) + (1 - 1 / ((n : ℝ) + 1)) * p = (1 + S) * q / (n + 1) := by
    rw [h6]; field_simp; ring
  change (1 / ((n : ℝ) + 1) + (1 - 1 / ((n : ℝ) + 1)) * p) / q - 1 / ((n : ℝ) + 1) = S / (n + 1)
  rw [h7]
  field_simp [hn.ne']
  ring

omit [LocalizedSpace T] in
/-- If the counts of the windows `(0, n] × A`, divided by `n`, converge to a finite limit, the
counts of the windows `(k, k + j] × A`, divided by `j`, converge to the same limit. -/
private lemma tendsto_shifted_window {A : Set T} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    {μ : BoundedlyFiniteMeasure (ℝ × T)} {c : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ ((μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) n ×ˢ A)).toReal / n) atTop (𝓝 c)) (k : ℕ) :
    Tendsto (fun j : ℕ ↦ (μ : Measure (ℝ × T)) (Set.Ioc (k : ℝ) (k + j : ℕ) ×ˢ A) / j) atTop (𝓝 (ENNReal.ofReal c)) := by
  let s : ℕ → ℝ := fun n ↦ ((μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) n ×ˢ A)).toReal
  have hs (j : ℕ) : s (j + k) - s k = ((μ : Measure (ℝ × T)) (Set.Ioc (k : ℝ) (k + j : ℕ) ×ˢ A)).toReal := by
    have h1 : (k : ℝ) ≤ ((k + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k j
    have h2 : (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) (k + j : ℕ) ×ˢ A) =
        (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) k ×ˢ A) + (μ : Measure (ℝ × T)) (Set.Ioc (k : ℝ) (k + j : ℕ) ×ˢ A) := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg k) h1, Set.union_prod,
        measure_union _ (measurableSet_Ioc.prod hA)]
      exact Set.Disjoint.set_prod_left (Set.Ioc_disjoint_Ioc_of_le le_rfl) _ _
    simp only [s, add_comm j k]
    rw [h2, ENNReal.toReal_add (window_ne_top hAb _ _ μ) (window_ne_top hAb _ _ μ), add_sub_cancel_left]
  have h1 : Tendsto (fun j : ℕ ↦ s (j + k) / ((j + k : ℕ) : ℝ)) atTop (𝓝 c) := (tendsto_add_atTop_iff_nat k).2 hc
  have h2 := (h1.mul ((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).const_add 1)).sub
    (tendsto_const_div_atTop_nhds_zero_nat (s k))
  simp only [add_zero, mul_one, sub_zero] at h2
  refine (ENNReal.tendsto_ofReal h2).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h3 : s (j + k) / ((j + k : ℕ) : ℝ) * (1 + k / j) - s k / j = (s (j + k) - s k) / j := by
    push_cast
    field_simp
  rw [h3, hs, ENNReal.ofReal_div_of_pos hj', ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (window_ne_top hAb _ _ μ)]

omit [LocalizedSpace T] in
/-- If the counts of the windows `(0, n] × A`, divided by `n`, converge to a finite limit, this
limit is the tail density. -/
private lemma tailDensity_eq_ofReal {A : Set T} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    {μ : BoundedlyFiniteMeasure (ℝ × T)} {c : ℝ}
    (hc : Tendsto (fun n : ℕ ↦ ((μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) n ×ˢ A)).toReal / n) atTop (𝓝 c)) :
    tailDensity A μ = ENNReal.ofReal c := by
  have h := tendsto_shifted_window hA hAb hc 0
  simp only [Nat.cast_zero, zero_add] at h
  exact h.limsup_eq

/-- The localized identification: on the events `H` that do not depend on the points after the time
`k`, and where the tail density is at most `r`, the integrals of `V(·)(A)` and of the tail density
agree. -/
private lemma setLIntegral_eq_tailDensity [IsProbabilityMeasure L] (hV : Measurable V)
    (hI : ∀ F : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞, Measurable F →
      ∫⁻ μ, ∫⁻ s, F (s, μ) ∂(μ : Measure (ℝ × T)) ∂L =
        ∫⁻ μ, ∫⁻ s, F (s, insertPoint μ s) ∂((volume : Measure ℝ).prod (V μ : Measure T)) ∂L)
    {A : Set T} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) {H : Set (BoundedlyFiniteMeasure (ℝ × T))}
    (hH : MeasurableSet H) {k : ℕ} (hHk : ∀ μ, ∀ s : ℝ × T, (k : ℝ) < s.1 → (insertPoint μ s ∈ H ↔ μ ∈ H)) (r : ℕ) :
    ∫⁻ μ in H ∩ {μ | tailDensity A μ ≤ r}, (V μ : Measure T) A ∂L =
      ∫⁻ μ in H ∩ {μ | tailDensity A μ ≤ r}, tailDensity A μ ∂L := by
  classical
  let E : Set (BoundedlyFiniteMeasure (ℝ × T)) := H ∩ {μ | tailDensity A μ ≤ r}
  have hE : MeasurableSet E := hH.inter (measurable_tailDensity hA measurableSet_Iic)
  have hEk (μ) (s : ℝ × T) (hs : (k : ℝ) < s.1) : insertPoint μ s ∈ E ↔ μ ∈ E := by
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, hHk μ s hs, tailDensity_insertPoint]
  let Y : ℕ → BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞ := fun j μ ↦
    (μ : Measure (ℝ × T)) (Set.Ioc (k : ℝ) (k + j : ℕ) ×ˢ A) / j
  have hYm (j) : Measurable (Y j) :=
    (measurable_boundedlyFiniteMeasure_apply (measurableSet_Ioc.prod hA)).div_const _
  have hWm : Measurable fun μ ↦ (V μ : Measure T) A := (measurable_boundedlyFiniteMeasure_apply hA).comp hV
  let G : ℕ → BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞ := fun j ↦ (E ∩ {μ | Y j μ ≤ r + 1}).indicator 1
  let G' : ℕ → BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞ := fun j ↦ (E ∩ {μ | Y j μ + (j : ℝ≥0∞)⁻¹ ≤ r + 1}).indicator 1
  have hGm (j) : Measurable (G j) := measurable_one.indicator (hE.inter (hYm j measurableSet_Iic))
  have hGm' (j) : Measurable (G' j) :=
    measurable_one.indicator (hE.inter ((hYm j).add_const _ measurableSet_Iic))
  -- the insertion identity
  have hkey (j : ℕ) (hj : 1 ≤ j) : ∫⁻ μ, Y j μ * G j μ ∂L = ∫⁻ μ, (V μ : Measure T) A * G' j μ ∂L := by
    have hj0 : (j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hj)
    have h1 := lintegral_mul_eq_of_insertion (L := L) hV hI (I := Set.Ioc (k : ℝ) (k + j : ℕ)) measurableSet_Ioc hA
      (hGm j) (hGm' j) fun μ s hs ↦ by
        have h2 : Y j (insertPoint μ s) = Y j μ + (j : ℝ≥0∞)⁻¹ := by
          simp only [Y, coe_insertPoint, Measure.add_apply, Measure.dirac_apply_of_mem hs, ENNReal.add_div, one_div]
        have h3 : insertPoint μ s ∈ E ∩ {μ | Y j μ ≤ r + 1} ↔ μ ∈ E ∩ {μ | Y j μ + (j : ℝ≥0∞)⁻¹ ≤ r + 1} := by
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hEk μ s hs.1.1, h2]
        simp only [G, G', Set.indicator_apply, h3, Pi.one_apply]
    have hvol : volume (Set.Ioc (k : ℝ) (k + j : ℕ)) = (j : ℝ≥0∞) := by
      rw [Real.volume_Ioc, ← ENNReal.ofReal_natCast]
      congr 1
      push_cast
      ring
    rw [hvol] at h1
    calc ∫⁻ μ, Y j μ * G j μ ∂L
        = ∫⁻ μ, (j : ℝ≥0∞)⁻¹ * ((μ : Measure (ℝ × T)) (Set.Ioc (k : ℝ) (k + j : ℕ) ×ˢ A) * G j μ) ∂L := by
          refine lintegral_congr fun μ ↦ ?_
          simp only [Y, ENNReal.div_eq_inv_mul, mul_assoc]
      _ = (j : ℝ≥0∞)⁻¹ * ((j : ℝ≥0∞) * ∫⁻ μ, (V μ : Measure T) A * G' j μ ∂L) := by
          exact (lintegral_const_mul _
            ((measurable_boundedlyFiniteMeasure_apply (measurableSet_Ioc.prod hA)).mul (hGm j))).trans (congrArg _ h1)
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hj0 (ENNReal.natCast_ne_top j), one_mul]
  have hae : ∀ᵐ μ ∂L, Tendsto (fun j ↦ Y j μ) atTop (𝓝 (tailDensity A μ)) := by
    filter_upwards [ae_exists_tendsto_window hV hI hA hAb] with μ ⟨c, hc⟩
    rw [tailDensity_eq_ofReal hA hAb hc]
    exact tendsto_shifted_window hA hAb hc k
  have hr : (r : ℝ≥0∞) < r + 1 := ENNReal.lt_add_right (ENNReal.natCast_ne_top r) one_ne_zero
  -- the limit of the left-hand sides
  have hlim1 : Tendsto (fun j ↦ ∫⁻ μ, Y j μ * G j μ ∂L) atTop (𝓝 (∫⁻ μ, E.indicator (tailDensity A) μ ∂L)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (r : ℝ≥0∞) + 1) (fun j ↦ (hYm j).mul (hGm j))
      (fun j ↦ .of_forall fun μ ↦ ?_) (by simp) ?_
    · by_cases hμ : μ ∈ E ∩ {μ | Y j μ ≤ r + 1}
      · simp only [G, Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
        exact hμ.2
      · simp only [G, Set.indicator_of_notMem hμ, mul_zero, zero_le]
    · filter_upwards [hae] with μ hμ
      by_cases hμE : μ ∈ E
      · rw [Set.indicator_of_mem hμE]
        refine hμ.congr' ?_
        filter_upwards [hμ.eventually (gt_mem_nhds (lt_of_le_of_lt hμE.2 hr))] with j hj
        have : μ ∈ E ∩ {μ | Y j μ ≤ r + 1} := ⟨hμE, hj.le⟩
        simp only [G, Set.indicator_of_mem this, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem hμE]
        refine tendsto_const_nhds.congr fun j ↦ ?_
        have : μ ∉ E ∩ {μ | Y j μ ≤ r + 1} := fun h ↦ hμE h.1
        simp only [G, Set.indicator_of_notMem this, mul_zero]
  have hlim2 : Tendsto (fun j ↦ ∫⁻ μ, (V μ : Measure T) A * G' j μ ∂L) atTop
      (𝓝 (∫⁻ μ, E.indicator (tailDensity A) μ ∂L)) :=
    hlim1.congr' ((eventually_ge_atTop 1).mono hkey)
  change ∫⁻ μ in E, (V μ : Measure T) A ∂L = ∫⁻ μ in E, tailDensity A μ ∂L
  rw [← lintegral_indicator hE, ← lintegral_indicator hE]
  refine le_antisymm ?_ (le_of_tendsto' hlim2 fun j ↦ lintegral_mono fun μ ↦ ?_)
  · calc ∫⁻ μ, E.indicator (fun μ ↦ (V μ : Measure T) A) μ ∂L
        ≤ ∫⁻ μ, liminf (fun j ↦ (V μ : Measure T) A * G' j μ) atTop ∂L := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with μ hμ
          by_cases hμE : μ ∈ E
          · rw [Set.indicator_of_mem hμE]
            have h1 := hμ.add ENNReal.tendsto_inv_nat_nhds_zero
            rw [add_zero] at h1
            refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).ge
            filter_upwards [h1.eventually (gt_mem_nhds (lt_of_le_of_lt hμE.2 hr))] with j hj
            have : μ ∈ E ∩ {μ | Y j μ + (j : ℝ≥0∞)⁻¹ ≤ r + 1} := ⟨hμE, hj.le⟩
            simp only [G', Set.indicator_of_mem this, Pi.one_apply, mul_one]
          · rw [Set.indicator_of_notMem hμE]
            exact zero_le
      _ ≤ liminf (fun j ↦ ∫⁻ μ, (V μ : Measure T) A * G' j μ ∂L) atTop :=
          lintegral_liminf_le fun j ↦ hWm.mul (hGm' j)
      _ = _ := hlim2.liminf_eq
  · by_cases hμ : μ ∈ E ∩ {μ | Y j μ + (j : ℝ≥0∞)⁻¹ ≤ r + 1}
    · simp only [G', Set.indicator_of_mem hμ, Set.indicator_of_mem hμ.1, Pi.one_apply, mul_one, le_refl]
    · simp only [G', Set.indicator_of_notMem hμ, mul_zero, zero_le]

/-- The events that depend on the restriction of the measure to one set of the chosen exhaustion. -/
private def localEvents (S : Type*) [MeasurableSpace S] [Bornology S] [LocalizedSpace S] (k : ℕ) :
    Set (Set (BoundedlyFiniteMeasure S)) :=
  {H | MeasurableSet[MeasurableSpace.comap
    (fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict (LocalizedSpace.seq S k)) inferInstance] H}

private lemma isPiSystem_iUnion_localEvents (S : Type*) [MeasurableSpace S] [Bornology S] [LocalizedSpace S] :
    IsPiSystem (⋃ k, localEvents S k) := by
  refine isPiSystem_iUnion_of_monotone _ (fun k ↦ @MeasurableSpace.isPiSystem_measurableSet _ (_)) fun i j hij ↦ ?_
  have h : (fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict (LocalizedSpace.seq S i)) =
      (fun ν : Measure S ↦ ν.restrict (LocalizedSpace.seq S i)) ∘
        fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).restrict (LocalizedSpace.seq S j) := by
    funext μ
    exact (Measure.restrict_restrict_of_subset (LocalizedSpace.monotone_seq hij)).symm
  intro H hH
  simp only [localEvents, Set.mem_ofPred_eq] at hH ⊢
  rw [h, ← MeasurableSpace.comap_comp] at hH
  exact MeasurableSpace.comap_mono
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (LocalizedSpace.measurableSet_seq i)).comap_le H hH

private lemma measurableSet_of_mem_localEvents {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {k : ℕ}
    {H : Set (BoundedlyFiniteMeasure S)} (hH : H ∈ localEvents S k) : MeasurableSet H :=
  ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (LocalizedSpace.measurableSet_seq k)).comp
    measurable_subtype_coe).comap_le H hH

private lemma generateFrom_iUnion_localEvents (S : Type*) [MeasurableSpace S] [Bornology S] [LocalizedSpace S] :
    BoundedlyFiniteMeasure.instMeasurableSpace = MeasurableSpace.generateFrom (⋃ k, localEvents S k) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun H hH ↦ ?_)
  · have h : @Measurable _ _ (MeasurableSpace.generateFrom (⋃ k, localEvents S k)) _
        (id : BoundedlyFiniteMeasure S → BoundedlyFiniteMeasure S) := by
      refine (@BoundedlyFiniteMeasure.measurable_iff S _ _ _ _ (MeasurableSpace.generateFrom (⋃ k, localEvents S k)) _).2
        fun B hB hBb t ht ↦ ?_
      obtain ⟨k, hk⟩ := LocalizedSpace.exists_subset_seq hBb
      refine MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.2 ⟨k, (fun ν : Measure S ↦ ν B) ⁻¹' t,
        Measure.measurable_coe hB ht, ?_⟩)
      ext μ
      simp only [Set.mem_preimage, Measure.restrict_apply hB, Set.inter_eq_left.2 hk]
      rfl
    exact fun H hH ↦ h hH
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hH
    exact measurableSet_of_mem_localEvents hk

/-- Step for Theorem 31.18 of [kallenberg2021]: let `L` be a law on `𝓜_{ℝ × T}` that satisfies the
insertion identity `∫ L(dμ) ∫ μ(ds) F(s, μ) = ∫ L(dμ) ∫ (λ ⊗ V(μ))(ds) F(s, μ + δ_s)`. For a bounded
measurable set of marks `A`, almost surely `μ((0, n] × A) / n → V(μ)(A)`, and `V(μ)(A)` is the tail
density. The measures `μ` need not be point measures. -/
theorem ae_tendsto_window_and_tailDensity_eq [IsProbabilityMeasure L] (hV : Measurable V)
    (hI : ∀ F : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞, Measurable F →
      ∫⁻ μ, ∫⁻ s, F (s, μ) ∂(μ : Measure (ℝ × T)) ∂L =
        ∫⁻ μ, ∫⁻ s, F (s, insertPoint μ s) ∂((volume : Measure ℝ).prod (V μ : Measure T)) ∂L)
    {A : Set T} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    ∀ᵐ μ : BoundedlyFiniteMeasure (ℝ × T) ∂L,
      Tendsto (fun n : ℕ ↦ (μ : Measure (ℝ × T)) (Set.Ioc (0 : ℝ) n ×ˢ A) / n) atTop (𝓝 ((V μ : Measure T) A)) ∧
        tailDensity A μ = (V μ : Measure T) A := by
  have hWm : Measurable fun μ ↦ (V μ : Measure T) A := (measurable_boundedlyFiniteMeasure_apply hA).comp hV
  have hℓm := measurable_tailDensity hA
  have hr (r : ℕ) : ∀ᵐ μ ∂L, tailDensity A μ ≤ r → (V μ : Measure T) A = tailDensity A μ := by
    have hD : MeasurableSet {μ | tailDensity A μ ≤ r} := hℓm measurableSet_Iic
    let L' : Measure (BoundedlyFiniteMeasure (ℝ × T)) := L.restrict {μ | tailDensity A μ ≤ r}
    have hset {H : Set (BoundedlyFiniteMeasure (ℝ × T))} (hH : MeasurableSet H)
        (h : ∃ k : ℕ, ∀ μ, ∀ s : ℝ × T, (k : ℝ) < s.1 → (insertPoint μ s ∈ H ↔ μ ∈ H)) :
        L'.withDensity (fun μ ↦ (V μ : Measure T) A) H = L'.withDensity (tailDensity A) H := by
      obtain ⟨k, hk⟩ := h
      rw [withDensity_apply _ hH, withDensity_apply _ hH, Measure.restrict_restrict hH]
      exact setLIntegral_eq_tailDensity hV hI hA hAb hH hk r
    have huniv := hset MeasurableSet.univ ⟨0, fun _ _ _ ↦ by simp⟩
    have hfin : ∫⁻ μ, tailDensity A μ ∂L' ≠ ∞ := by
      have h1 : ∫⁻ μ, tailDensity A μ ∂L' ≤ ∫⁻ _, (r : ℝ≥0∞) ∂L' :=
        lintegral_mono_ae (ae_restrict_mem hD)
      refine ne_top_of_le_ne_top ?_ h1
      rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top r) (measure_ne_top _ _)
    have hfin' : ∫⁻ μ, (V μ : Measure T) A ∂L' ≠ ∞ := by
      rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
      rwa [huniv]
    have hF : IsFiniteMeasure (L'.withDensity fun μ ↦ (V μ : Measure T) A) := isFiniteMeasure_withDensity hfin'
    have heq : L'.withDensity (fun μ ↦ (V μ : Measure T) A) = L'.withDensity (tailDensity A) := by
      refine ext_of_generate_finite _ (generateFrom_iUnion_localEvents (ℝ × T)) (isPiSystem_iUnion_localEvents (ℝ × T))
        (fun H hH ↦ ?_) huniv
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hH
      refine hset (measurableSet_of_mem_localEvents hk) ?_
      obtain ⟨b, hb⟩ := (LocalizedSpace.isBounded_seq (S := ℝ × T) k).image_fst.bddAbove
      obtain ⟨N, hN⟩ := exists_nat_ge b
      refine ⟨N, fun μ s hs ↦ ?_⟩
      have hsK : s ∉ LocalizedSpace.seq (ℝ × T) k := fun h ↦
        absurd ((hb (Set.mem_image_of_mem Prod.fst h)).trans hN) (not_le.2 hs)
      obtain ⟨D, _, rfl⟩ := hk
      have h0 : (Measure.dirac s).restrict (LocalizedSpace.seq (ℝ × T) k) = 0 := by
        rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ (LocalizedSpace.measurableSet_seq k),
          Set.indicator_of_notMem hsK]
      simp only [Set.mem_preimage, coe_insertPoint, Measure.restrict_add, h0, add_zero]
    have h2 := (withDensity_eq_iff hWm.aemeasurable hℓm.aemeasurable hfin').1 heq
    exact (ae_restrict_iff' hD).1 h2
  filter_upwards [ae_all_iff.2 hr, ae_exists_tendsto_window hV hI hA hAb] with μ h1 ⟨c, hc⟩
  have h2 := tailDensity_eq_ofReal hA hAb hc
  obtain ⟨r, hr'⟩ := ENNReal.exists_nat_gt (h2 ▸ ENNReal.ofReal_ne_top : tailDensity A μ ≠ ∞)
  have h3 := h1 r hr'.le
  have h4 := tendsto_shifted_window hA hAb hc 0
  simp only [Nat.cast_zero, zero_add] at h4
  rw [h3]
  exact ⟨h2 ▸ h4, rfl⟩

end TailDensity

/-! ### Determining sets, and the insertion identity of a point process -/

section Deletion

/-- On a localized space with a countably generated σ-field, countably many bounded measurable sets
determine the measures that are finite on bounded sets. -/
theorem exists_seq_isBounded_determining (T : Type*) [MeasurableSpace T] [MeasurableSpace.CountablyGenerated T] [Bornology T]
    [LocalizedSpace T] :
    ∃ B : ℕ → Set T, (∀ n, MeasurableSet (B n)) ∧ (∀ n, Bornology.IsBounded (B n)) ∧
      ∀ μ ν : BoundedlyFiniteMeasure T, (∀ n, (μ : Measure T) (B n) = (ν : Measure T) (B n)) → μ = ν := by
  let 𝒜 : Set (Set T) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet T)
  have hgen : ‹MeasurableSpace T› = MeasurableSpace.generateFrom 𝒜 := by
    rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have halg : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  obtain ⟨e, he⟩ := (countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet (α := T))).exists_eq_range
    ⟨∅, halg.empty_mem⟩
  have heA (i : ℕ) : MeasurableSet (e i) := by
    have h1 : e i ∈ 𝒜 := he.symm.subset (Set.mem_range_self i)
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom h1
  refine ⟨fun n ↦ e n.unpair.1 ∩ LocalizedSpace.seq T n.unpair.2,
    fun n ↦ (heA _).inter (LocalizedSpace.measurableSet_seq _),
    fun n ↦ (LocalizedSpace.isBounded_seq _).subset Set.inter_subset_right, fun μ ν h ↦ Subtype.ext ?_⟩
  have h' (i k : ℕ) : (μ : Measure T) (e i ∩ LocalizedSpace.seq T k) = (ν : Measure T) (e i ∩ LocalizedSpace.seq T k) := by
    simpa only [Nat.unpair_pair] using h (Nat.pair i k)
  refine Measure.ext_of_iUnion_eq_univ LocalizedSpace.iUnion_seq fun k ↦ ?_
  have hfin : IsFiniteMeasure (μ.1.restrict (LocalizedSpace.seq T k)) :=
    isFiniteMeasure_restrict.2 (μ.2.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq k)).ne
  have hA (s : Set T) (hs : s ∈ 𝒜) :
      μ.1.restrict (LocalizedSpace.seq T k) s = ν.1.restrict (LocalizedSpace.seq T k) s := by
    obtain ⟨i, rfl⟩ : s ∈ Set.range e := he ▸ hs
    rw [Measure.restrict_apply (heA i), Measure.restrict_apply (heA i)]
    exact h' i k
  exact ext_of_generate_finite 𝒜 hgen (fun s hs t ht _ ↦ halg.inter_mem hs ht) hA (hA _ halg.univ_mem)

/-- A property that holds almost everywhere for the reduced Campbell measure of a point process `ξ`
holds, almost surely, for the pairs `(s, ξ - δ_s)` of almost every point `s` of `ξ`. -/
theorem ae_ae_of_ae_reducedCampbellMeasure {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} (hξ : IsPointProcess ξ P)
    {p : S × BoundedlyFiniteMeasure S → Prop} (h : ∀ᵐ z ∂(reducedCampbellMeasure ξ P), p z) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(ξ ω), p (s, (ξ ω - Measure.dirac s).boundedlyFiniteVersion) := by
  rw [reducedCampbellMeasure] at h
  filter_upwards [Measure.ae_ae_of_ae_bind (aemeasurable_map_sub_dirac hξ) h, hξ.ae_isBoundedlyFinite] with ω hω hb
  have hsub : Measurable (fun s : S ↦
      (((ξ ω).boundedlyFiniteVersion : Measure S) - Measure.dirac s).boundedlyFiniteVersion) := by
    apply Measurable.comp
      (g := fun p : BoundedlyFiniteMeasure S × S ↦ ((p.1 : Measure S) - Measure.dirac p.2).boundedlyFiniteVersion)
      (f := fun s : S ↦ ((ξ ω).boundedlyFiniteVersion, s))
    · exact measurable_boundedlyFiniteVersion_sub_dirac
    · exact measurable_const.prodMk measurable_id
  rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hb] at hsub
  exact ae_of_ae_map (measurable_id.prodMk hsub).aemeasurable hω

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T]
  [LocalizedSpace T] {ζ : Ω → Measure (ℝ × T)} {V : BoundedlyFiniteMeasure (ℝ × T) → BoundedlyFiniteMeasure T}

/-- For a point process `ζ` on `ℝ × T`, the deletion identity
`E ∫ ζ(ds) F(s, ζ - δ_s) = E ∫ (λ ⊗ V(ζ))(ds) F(s, ζ)` implies the insertion identity
`E ∫ ζ(ds) F(s, ζ) = E ∫ (λ ⊗ V(ζ))(ds) F(s, ζ + δ_s)`, written here for the law of `ζ`. -/
theorem lintegral_map_eq_lintegral_insertPoint (hζ : IsPointProcess ζ P) (hV : Measurable V)
    (hD : ∀ F : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞, Measurable F →
      ∫⁻ ω, ∫⁻ s, F (s, (ζ ω - Measure.dirac s).boundedlyFiniteVersion) ∂(ζ ω) ∂P =
        ∫⁻ ω, ∫⁻ s, F (s, (ζ ω).boundedlyFiniteVersion)
          ∂((volume : Measure ℝ).prod (V (ζ ω).boundedlyFiniteVersion : Measure T)) ∂P)
    {F : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ μ, ∫⁻ s, F (s, μ) ∂(μ : Measure (ℝ × T)) ∂(P.map fun ω ↦ (ζ ω).boundedlyFiniteVersion) =
      ∫⁻ μ, ∫⁻ s, F (s, insertPoint μ s) ∂((volume : Measure ℝ).prod (V μ : Measure T))
        ∂(P.map fun ω ↦ (ζ ω).boundedlyFiniteVersion) := by
  have hZ : Measurable fun ω ↦ (ζ ω).boundedlyFiniteVersion :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hζ.measurable
  have hF' : Measurable fun p : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) ↦ F (p.1, insertPoint p.2 p.1) :=
    hF.comp (measurable_fst.prodMk (measurable_insertPoint.comp (measurable_snd.prodMk measurable_fst)))
  have hm1 : Measurable fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦ ∫⁻ s, F (s, μ) ∂(μ : Measure (ℝ × T)) :=
    measurable_lintegral_boundedlyFiniteMeasure measurable_id (hF.comp measurable_swap)
  have hm2 : Measurable fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦
      ∫⁻ s, F (s, insertPoint μ s) ∂((volume : Measure ℝ).prod (V μ : Measure T)) := by
    have := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := T)
    let κ : Kernel (BoundedlyFiniteMeasure (ℝ × T)) (ℝ × T) :=
      (Kernel.const _ (volume : Measure ℝ)).prod ((BoundedlyFiniteMeasure.evalKernel (S := T)).comap V hV)
    have h := (hF'.comp measurable_swap).lintegral_kernel_prod_right' (κ := κ)
    have hκ (μ : BoundedlyFiniteMeasure (ℝ × T)) : κ μ = (volume : Measure ℝ).prod (V μ : Measure T) := by
      simp only [κ, Kernel.prod_apply, Kernel.const_apply, Kernel.comap_apply]
      rfl
    simp only [hκ] at h
    exact h
  rw [lintegral_map hm1 hZ, lintegral_map hm2 hZ, ← hD _ hF']
  refine lintegral_congr_ae ?_
  filter_upwards [hζ.ae_isBoundedlyFinite, hζ.ae_isPointMeasure] with ω hb hp
  rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hb]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_dirac_le_of_isPointMeasure hb hp] with s hs
  rw [insertPoint_boundedlyFiniteVersion_sub_dirac hb hs]

end Deletion

end Kallenberg.Internal.PalmMeasures
