/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.RegularUnions
public import Kallenberg.Internal.LocalTime.PointHittingTimes
-- `import all` for the private `mem_closure_of_hittingPos`
import all Kallenberg.Internal.LocalTime.PointHittingTimes
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.HittingKernelChecks
import Mathlib.MeasureTheory.Measure.Restrict

/-! # Auxiliary results: Hitting a relative closed set

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Sweeping`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace TraceHit

/-- Exiting from `D \ B` is the earlier of exiting from `D` and hitting `B`. -/
theorem minExit {E : Type*} [TopologicalSpace E] (D B : Set E) (ω : ContinuousPath E) :
    domainExitTime (D \ B) ω = min (domainExitTime D ω)
      (hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) B ω) := by
  rw [domainExitTime, domainExitTime, hittingPos]
  apply le_antisymm
  · refine le_min ?_ ?_
    · refine le_sInf ?_
      rintro y ⟨s, ⟨hs0, hsD⟩, rfl⟩
      exact sInf_le ⟨s, ⟨hs0, fun h => hsD h.1⟩, rfl⟩
    · refine le_sInf ?_
      rintro y ⟨s, ⟨hs0, hsB⟩, rfl⟩
      exact sInf_le ⟨s, ⟨hs0, fun h => h.2 hsB⟩, rfl⟩
  · refine le_sInf ?_
    rintro y ⟨s, ⟨hs0, hsnot⟩, rfl⟩
    have hcases : ω.1 s ∉ D ∨ ω.1 s ∈ B := by
      by_cases hD : ω.1 s ∈ D
      · exact Or.inr (by_contra fun hB => hsnot ⟨hD, hB⟩)
      · exact Or.inl hD
    rcases hcases with hD | hB
    · exact (min_le_left _ _).trans (sInf_le ⟨s, ⟨hs0, hD⟩, rfl⟩)
    · exact (min_le_right _ _).trans (sInf_le ⟨s, ⟨hs0, hB⟩, rfl⟩)

/-- If a set is hit at arbitrarily small positive times, its positive hitting time is `0`. -/
private lemma hittingPos_eq_zero_of_forall_exists {E Ω : Type*}
    {X : ℝ≥0 → Ω → E} {B : Set E} {ω : Ω}
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ s : ℝ≥0, 0 < s ∧ s < ε ∧ X s ω ∈ B) :
    hittingPos X B ω = 0 := by
  let u : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  have hu_pos (n : ℕ) : 0 < u n := by simp [u]
  have hu_lim : Tendsto (fun n ↦ (u n : WithTop ℝ≥0)) atTop (𝓝 0) := by
    apply (WithTop.continuous_coe.tendsto 0).comp
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hle (n : ℕ) : hittingPos X B ω ≤ (u n : WithTop ℝ≥0) := by
    rw [hittingPos]
    obtain ⟨s, hs0, hslt, hsB⟩ := h (u n) (hu_pos n)
    have hmem : (s : WithTop ℝ≥0) ∈
        ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ X t ω ∈ B}) :=
      ⟨s, ⟨hs0, hsB⟩, rfl⟩
    exact (sInf_le hmem).trans (WithTop.coe_le_coe.2 hslt.le)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' hu_lim hle)

/-- Starting in the interior of `B`, a continuous path hits `B` at arbitrarily small positive
times. -/
private lemma exists_hit_of_mem_interior {E : Type*} [PseudoMetricSpace E] {B : Set E}
    {ω : ContinuousPath E} {x : E} (hxint : x ∈ interior B) (hω0 : ω.1 0 = x) :
    ∀ ε : ℝ≥0, 0 < ε → ∃ s : ℝ≥0, 0 < s ∧ s < ε ∧ ω.1 s ∈ B := by
  intro ε hε
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hxint
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.1 (ω.2.continuousAt (x := (0 : ℝ≥0))) r hrpos
  let δ' : ℝ≥0 := ⟨δ, hδpos.le⟩
  have hδ'pos : 0 < δ' := by exact_mod_cast hδpos
  let s : ℝ≥0 := min (δ' / 2) (ε / 2)
  have hs0 : 0 < s := lt_min (half_pos hδ'pos) (half_pos hε)
  have hs_lt_ε : s < ε := (min_le_right _ _).trans_lt (NNReal.half_lt_self hε.ne')
  have hs_lt_δ' : s < δ' := (min_le_left _ _).trans_lt (NNReal.half_lt_self hδ'pos.ne')
  have hs_δ : dist s (0 : ℝ≥0) < δ := by
    rw [NNReal.dist_eq]
    have hcast : ((s : ℝ) - ((0 : ℝ≥0) : ℝ)) = (s : ℝ) := by simp
    rw [hcast, abs_of_nonneg (NNReal.coe_nonneg s)]
    have hs_lt_δ : (s : ℝ) < δ := by
      exact_mod_cast hs_lt_δ'
    exact hs_lt_δ
  have hmem_ball : ω.1 s ∈ Metric.ball x r := by
    rw [Metric.mem_ball]
    have hdist := hδ hs_δ
    rwa [hω0] at hdist
  exact ⟨s, hs0, hs_lt_ε, interior_subset (hball hmem_ball)⟩

/-- If `B` is closed in an open set `D` with regular boundary and `x ∈ B`, then almost surely
under `Q x` the path hits `B` immediately and leaves `D` at a positive time. -/
theorem instant {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D B : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hB : IsRegularClosedIn Q D B)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ B) :
    ∀ᵐ ω ∂Q x, hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) B ω = 0 ∧
      0 < domainExitTime D ω := by
  have hQtrans : Kallenberg.Internal.LocalTime.IsTranslationFamily Q :=
    Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hBD : B ⊆ D := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB).1
  have hxD : x ∈ D := hBD hx
  by_cases hxint : x ∈ interior B
  · filter_upwards [hQtrans.ae_eval_zero x] with ω hω0
    refine ⟨?_, ?_⟩
    · exact hittingPos_eq_zero_of_forall_exists (exists_hit_of_mem_interior hxint hω0)
    · exact domainExitTime_pos_of_mem hD (by rw [hω0]; exact hxD)
  · have hfront : x ∈ frontier B ∩ D := by
      refine ⟨?_, hxD⟩
      rw [frontier]
      exact ⟨subset_closure hx, hxint⟩
    filter_upwards [hQtrans.ae_eval_zero x, hB.ae_hittingPos_eq_zero x hfront] with ω hω0 hhit
    refine ⟨hhit, ?_⟩
    exact domainExitTime_pos_of_mem hD (by rw [hω0]; exact hxD)

/-- A point where a path hits `B` before leaving `D` lies in `B`, provided the path starts at a
point of `D`. -/
private lemma mem_of_mem_hittingPos_lt_exitTime {E : Type*} [TopologicalSpace E]
    {D C B : Set E} (hCcl : IsClosed C) (hCD : C ∩ D = B) {x : E} (hxD : x ∈ D)
    {ω : ContinuousPath E} (hω0 : ω.1 0 = x)
    (hωS : hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) B ω < domainExitTime D ω) :
    ω.1 ((hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) B ω).untopD 0) ∈ B := by
  let X : ℝ≥0 → ContinuousPath E → E := fun t ω ↦ ω.1 t
  have hτfin : hittingPos X B ω < ⊤ := lt_of_lt_of_le hωS le_top
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hτfin)
  have hτ : hittingPos X B ω = (r : WithTop ℝ≥0) := hr.symm
  have hτlt : (r : WithTop ℝ≥0) < domainExitTime D ω := by
    have h := hωS
    rw [show hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) B ω = (r : WithTop ℝ≥0) from hτ] at h
    exact h
  have hclB : ω.1 r ∈ closure B :=
    Kallenberg.Internal.LocalTime.mem_closure_of_hittingPos (X := X) (B := B) (ω := ω) (r := r)
      ω.2.isRightContinuous hτ
  have hclC : ω.1 r ∈ C := by
    have hsub : B ⊆ C := by
      rw [← hCD]
      exact Set.inter_subset_left
    simpa [hCcl.closure_eq] using closure_mono hsub hclB
  have hDmem : ω.1 r ∈ D := by
    by_cases hr0 : r = 0
    · rw [hr0, hω0]
      exact hxD
    · exact domainExitTime_mem_of_lt ω (bot_lt_iff_ne_bot.2 hr0) hτlt
  have hmem : ω.1 r ∈ B := by
    rw [← hCD]
    exact ⟨hclC, hDmem⟩
  change ω.1 ((hittingPos X B ω).untopD 0) ∈ B
  rw [hτ, WithTop.untopD_coe]
  exact hmem

/-- The hitting kernel of a set `B` closed in an open set `D` with regular boundary is carried by
`B`, has total mass at most `1`, and agrees with the law of the path at the exit time of `D \ B`
restricted to exiting from `D \ B` before `D`. -/
theorem law {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D B : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hB : IsRegularClosedIn Q D B)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B) x Bᶜ = 0 ∧
    (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B) x Set.univ ≤ 1 ∧
    (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) B) x =
      ((Q x).restrict {ω | domainExitTime (D \ B) ω < domainExitTime D ω}).map
        (fun ω ↦ ω.1 ((domainExitTime (D \ B) ω).untopD 0)) := by
  classical
  let X : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ ω.1 t
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | hittingPos X B ω < domainExitTime D ω}
  let f : ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ X ((hittingPos X B ω).untopD 0) ω
  let S' : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | domainExitTime (D \ B) ω < domainExitTime D ω}
  let g : ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ω.1 ((domainExitTime (D \ B) ω).untopD 0)
  have hQtrans : Kallenberg.Internal.LocalTime.IsTranslationFamily Q :=
    Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  obtain ⟨C, hCcl, hCD⟩ := hB.exists_isClosed_inter_eq
  obtain ⟨hmeasSC, hmeasfC⟩ :=
    measurableSet_hittingPos_lt_domainExitTime_and_measurable_eval hD hCcl
  have hmeasS : MeasurableSet S := by
    simpa [S, X, hCD] using hmeasSC
  have hmeasf : Measurable f := by
    simpa [f, X, hCD] using hmeasfC
  have hK : (hittingKernel Q X (domainExitTime D) B) x = ((Q x).restrict S).map f :=
    hittingKernel_apply_of_measurable Q (X := X) (ζ := domainExitTime D) (B := B) hmeasS hmeasf x
  have hS_eq : S = S' := by
    ext ω
    simp only [S, S', Set.mem_ofPred_eq]
    rw [minExit D B ω]
    simp [X, min_lt_iff]
  have hfg_on : ∀ ω ∈ S, f ω = g ω := by
    intro ω hωS
    have hσ : domainExitTime (D \ B) ω = hittingPos X B ω := by
      rw [minExit D B ω]
      exact min_eq_right (le_of_lt hωS)
    dsimp only [f, g, X]
    rw [hσ]
  have hae_fg : f =ᵐ[(Q x).restrict S] g := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine measure_mono_null (t := Sᶜ) ?_ ?_
    · intro ω hω hωS
      exact hω (hfg_on ω hωS)
    · rw [Measure.restrict_apply hmeasS.compl]
      simp
  have hzero0 : (Q x) {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ¬ ω.1 0 = x} = 0 := by
    have h := hQtrans.ae_eval_zero x
    rwa [MeasureTheory.ae_iff] at h
  have hBmeas : MeasurableSet B := by
    rw [← hCD]
    exact hCcl.measurableSet.inter hD.measurableSet
  have hpre : MeasurableSet (f ⁻¹' Bᶜ) := hBmeas.compl.preimage hmeasf
  have hsub_bad : (f ⁻¹' Bᶜ) ∩ S ⊆
      {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ¬ ω.1 0 = x} := by
    rintro ω ⟨hωBc, hωS⟩ hω0
    exact hωBc (mem_of_mem_hittingPos_lt_exitTime hCcl hCD hx hω0 hωS)
  have hsupport : (hittingKernel Q X (domainExitTime D) B) x Bᶜ = 0 := by
    rw [hK, Measure.map_apply hmeasf hBmeas.compl]
    rw [Measure.restrict_apply hpre]
    exact measure_mono_null hsub_bad hzero0
  have hmass : (hittingKernel Q X (domainExitTime D) B) x Set.univ ≤ 1 := by
    have hprob : IsProbabilityMeasure (Q x) := hQtrans.isMarkovKernel.isProbabilityMeasure x
    have hle : (Q x) S ≤ 1 := by
      calc (Q x) S ≤ (Q x) Set.univ := measure_mono (Set.subset_univ S)
        _ = 1 := hprob.measure_univ
    calc (hittingKernel Q X (domainExitTime D) B) x Set.univ
        = (((Q x).restrict S).map f) Set.univ := by rw [hK]
      _ = ((Q x).restrict S) (f ⁻¹' Set.univ) := Measure.map_apply hmeasf MeasurableSet.univ
      _ = ((Q x).restrict S) Set.univ := by rw [Set.preimage_univ]
      _ = (Q x) S := Measure.restrict_apply_univ S
      _ ≤ 1 := hle
  have hlaw : (hittingKernel Q X (domainExitTime D) B) x =
      ((Q x).restrict S').map g := by
    rw [hK, hS_eq]
    exact Measure.map_congr (by rwa [hS_eq] at hae_fg)
  exact ⟨hsupport, hmass, hlaw⟩

end TraceHit

end Kallenberg.Internal.PotentialTheory
