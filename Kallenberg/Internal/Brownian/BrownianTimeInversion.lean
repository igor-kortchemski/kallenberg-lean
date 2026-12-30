/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Auxiliary results ([kallenberg2021], 14.6)

Results of Chapter 14 that proofs of Chapters 11 to 13 use. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Brownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma dense_range_real_toNNReal_rat :
    Dense (Set.range fun q : ℚ ↦ Real.toNNReal q) := by
  intro t
  rw [Metric.mem_closure_iff]
  intro ε hε
  let ε' : ℝ≥0 := ⟨ε, hε.le⟩
  obtain ⟨q, hq, htq, hqt⟩ := (NNReal.lt_iff_exists_rat_btwn t (t + ε')).1
    (lt_add_of_pos_right t (by exact_mod_cast hε))
  refine ⟨Real.toNNReal q, ⟨q, rfl⟩, ?_⟩
  have hqR : (0 : ℝ) ≤ q := by exact_mod_cast hq
  rw [NNReal.dist_eq, Real.coe_toNNReal q hqR]
  have htqR : (t : ℝ) < (q : ℝ) := by
    rw [← Real.coe_toNNReal q hqR]
    exact_mod_cast htq
  have hqtR : (q : ℝ) < (t : ℝ) + ε := by
    rw [← Real.coe_toNNReal q hqR]
    exact_mod_cast hqt
  rw [abs_of_neg (sub_neg.mpr htqR)]
  linarith

/-- If two processes have the same law on a countable dense set of times, almost-sure convergence
of the first process to zero at zero transfers to the second process, provided the second process
is continuous at positive times and vanishes at zero. -/
theorem ae_continuousAt_zero_of_identDistrib_on {X Y : ℝ≥0 → Ω → ℝ} {S : Set ℝ≥0}
    (hS : Dense S) [Countable S]
    (hXY : IdentDistrib (fun ω (t : S) ↦ X t.1 ω) (fun ω (t : S) ↦ Y t.1 ω) P P)
    (hX : ∀ᵐ ω ∂P, Tendsto (X · ω) (𝓝 0) (𝓝 0))
    (hY : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Ioi 0))
    (hY0 : ∀ ω, Y 0 ω = 0) :
    ∀ᵐ ω ∂P, ContinuousAt (Y · ω) 0 := by
  have hmeas : MeasurableSet {x : S → ℝ |
      Tendsto x (comap Subtype.val (𝓝 0)) (𝓝 0)} :=
    measurableSet_tendsto (𝓝 0) (fun _ ↦ by fun_prop)
  have hYrat : ∀ᵐ ω ∂P, Tendsto (fun (t : S) ↦ Y t.1 ω)
      (comap Subtype.val (𝓝 0)) (𝓝 0) := by
    apply hXY.ae_snd hmeas
    filter_upwards [hX] with ω hω
    exact hω.comp tendsto_comap
  filter_upwards [hYrat, hY] with ω hlim hcont
  let f : S → ℝ := fun t ↦ Y t.1 ω
  have hcont' : ContinuousAt (hS.extend f) 0 := hS.continuousAt_extend (.of_forall fun t ↦ by
    by_cases ht : t = 0
    · exact ⟨0, by simpa only [ht] using hlim⟩
    · have htpos : 0 < t := pos_of_ne_zero ht
      have hc : ContinuousAt (Y · ω) t := hcont.continuousAt (isOpen_Ioi.mem_nhds htpos)
      exact ⟨Y t ω, Filter.Tendsto.comp hc tendsto_comap⟩)
  have heq : hS.extend f = (Y · ω) := by
    funext t
    by_cases ht : t = 0
    · subst t
      rw [hS.extend_eq_of_tendsto hlim, hY0]
    · have htpos : 0 < t := pos_of_ne_zero ht
      have hc : ContinuousAt (Y · ω) t := hcont.continuousAt (isOpen_Ioi.mem_nhds htpos)
      exact hS.extend_unique_at (.of_forall fun _ ↦ rfl) hc
  rw [← heq]
  exact hcont'

/-- [kallenberg2021], Lemma 14.6 (i), first assertion: Brownian motion is invariant under
time inversion. -/
theorem isBrownianReal_inversion [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) : IsBrownianReal (fun t ω ↦ t * B (1 / t) ω) P := by
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ t * B (1 / t) ω
  let S : Set ℝ≥0 := Set.range fun q : ℚ ↦ Real.toNNReal q
  let _ : Countable S := (Set.countable_range fun q : ℚ ↦ Real.toNNReal q).to_subtype
  have hpre : IsPreBrownianReal Y P := hB.toIsPreBrownianReal.inv
  have hXm : AEMeasurable (fun ω (t : S) ↦ B t.1 ω) P := .of_eval fun t ↦ hB.aemeasurable t
  have hYm : AEMeasurable (fun ω (t : S) ↦ Y t.1 ω) P := .of_eval fun t ↦ hpre.aemeasurable t
  have hXY : IdentDistrib (fun ω (t : S) ↦ B t.1 ω) (fun ω (t : S) ↦ Y t.1 ω) P P := by
    apply (identDistrib_iff_forall_finset_identDistrib hXm hYm).2
    intro I
    let emb : S ↪ ℝ≥0 := Function.Embedding.subtype _
    let J : Finset ℝ≥0 := I.map emb
    let eI : I ≃ J := I.equivMap emb
    let r : (J → ℝ) → (I → ℝ) := fun x i ↦ x (eI i)
    have heI (i : I) : ((eI i : J) : ℝ≥0) = i.1 := rfl
    have h := ((hB.toIsPreBrownianReal.hasLaw J).identDistrib (hpre.hasLaw J)).comp
      (u := r) (by fun_prop)
    simpa only [Function.comp_def, Finset.restrict_def, r, heI] using h
  have hY : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Ioi 0) := by
    filter_upwards [hB.cont] with ω hω
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    fun_prop
  have hY0 : ∀ ω, Y 0 ω = 0 := by simp [Y]
  have hzero : ∀ᵐ ω ∂P, ContinuousAt (Y · ω) 0 :=
    ae_continuousAt_zero_of_identDistrib_on dense_range_real_toNNReal_rat hXY
      hB.tendsto_nhds_zero hY hY0
  refine ⟨hpre, ?_⟩
  filter_upwards [hY, hzero] with ω hpos h0
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst t
    exact h0
  · have htpos : (0 : ℝ≥0) < t := pos_of_ne_zero ht
    exact hpos.continuousAt (isOpen_Ioi.mem_nhds htpos)

end Kallenberg.Internal.Brownian
