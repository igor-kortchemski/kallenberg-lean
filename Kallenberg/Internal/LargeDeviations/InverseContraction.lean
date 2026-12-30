/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.WeakPrincipleTightness
public import Kallenberg.Internal.LargeDeviations.ExponentialRateCalculus

/-! # Auxiliary results: The inverse contraction principle

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.ContractionPrinciples`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

section Contraction

variable {ι S T : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] [TopologicalSpace T] [MeasurableSpace T]
  [BorelSpace T] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} {f : S → T}

/-- [kallenberg2021], Theorem 24.11 (ii) (Ioffe): let the laws `μ i` be exponentially tight, here in
the sequential sense, let `f` be continuous and injective, and let the images under `f` satisfy a
weak large deviation principle with a lower semicontinuous rate `J`. Then the laws `μ i` satisfy the
large deviation principle with the good rate `J ∘ f`. -/
theorem hasLargeDeviationPrinciple_comp_of_injective [T2Space S] [T2Space T] [l.NeBot] [l.IsCountablyGenerated]
    (hμ : IsSequentiallyExponentiallyTight μ ε l) (hf : Continuous f) (hf' : Function.Injective f) {J : T → ℝ≥0∞}
    (h : HasWeakLargeDeviationPrinciple (fun i ↦ (μ i).map f) ε l J) (hJ : LowerSemicontinuous J) :
    HasLargeDeviationPrinciple μ ε l (J ∘ f) ∧ IsGoodRateFunction (J ∘ f) := by
  have hI_lsc : LowerSemicontinuous (J ∘ f) := hJ.comp hf
  have hweak : HasWeakLargeDeviationPrinciple μ ε l (J ∘ f) := by
    refine ⟨h.tendsto_speed, ?_, ?_⟩
    · intro G hG
      rw [neg_iInf_mem_le_iff]
      intro x hxG
      change -((J (f x) : ℝ≥0∞) : EReal) ≤
        liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i G)) l
      by_contra hle
      have hlt : liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i G)) l <
          -((J (f x) : ℝ≥0∞) : EReal) := not_le.1 hle
      obtain ⟨t, hLt, htj⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      have hfreq : ∃ᶠ i in l, (ε i : EReal) * ENNReal.log (μ i G) < (t : EReal) :=
        Filter.frequently_lt_of_liminf_lt (h := hLt)
      obtain ⟨u, hu, huG⟩ := Filter.exists_seq_forall_of_frequently hfreq
      have hwu : HasWeakLargeDeviationPrinciple (fun n ↦ (μ (u n)).map f) (fun n ↦ ε (u n)) atTop J :=
        hasWeakLargeDeviationPrinciple_comp h hu
      have hεu : Tendsto (fun n ↦ ε (u n)) atTop (𝓝[>] 0) := hwu.tendsto_speed
      obtain ⟨K, hK_compact, hK_limsup⟩ :=
        (isExponentiallyTight_iff.1 (hμ u hu)) (1 - t)
      have hL_compact : IsCompact (K \ G) := hK_compact.diff hG
      have hfL_compact : IsCompact (f '' (K \ G)) := hL_compact.image hf
      let V : Set T := (f '' (K \ G))ᶜ
      have hV_open : IsOpen V := hfL_compact.isClosed.isOpen_compl
      have hfxV : f x ∈ V := by
        simp only [V, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
        intro s hsK hfs
        have hsx : s = x := hf' hfs
        have hsG : s ∈ G := by simpa [hsx] using hxG
        exact hsK.2 hsG
      have hpre_subset : f ⁻¹' V ⊆ G ∪ Kᶜ := by
        intro s hs
        by_cases hsG : s ∈ G
        · exact Or.inl hsG
        · exact Or.inr (by
            intro hsK
            exact hs ⟨s, ⟨hsK, hsG⟩, rfl⟩)
      have h_bound : ∀ n, μ (u n) (f ⁻¹' V) ≤ μ (u n) G + μ (u n) Kᶜ := by
        intro n
        calc
          μ (u n) (f ⁻¹' V) ≤ μ (u n) (G ∪ Kᶜ) := measure_mono hpre_subset
          _ ≤ μ (u n) G + μ (u n) Kᶜ := measure_union_le _ _
      have hV_meas : MeasurableSet V := hV_open.measurableSet
      have hf_meas : Measurable f := hf.measurable
      have h_map_eq : ∀ n, (μ (u n)).map f V = μ (u n) (f ⁻¹' V) := fun n ↦
        Measure.map_apply hf_meas hV_meas
      have h_img_lower :
          -((⨅ y ∈ V, J y : ℝ≥0∞) : EReal) ≤
            liminf (fun n ↦ (ε (u n) : EReal) * ENNReal.log (μ (u n) (f ⁻¹' V))) atTop := by
        have h0 := hwu.le_liminf_of_isOpen V hV_open
        simpa only [h_map_eq] using h0
      have hj_le :
          -((J (f x) : ℝ≥0∞) : EReal) ≤
            liminf (fun n ↦ (ε (u n) : EReal) * ENNReal.log (μ (u n) (f ⁻¹' V))) atTop :=
        (EReal.neg_le_neg_iff.2
          (EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le (f x) hfxV))).trans h_img_lower
      obtain ⟨d, htd_ereal, hdj⟩ := EReal.lt_iff_exists_real_btwn.1 htj
      have htd : t < d := EReal.coe_lt_coe_iff.1 htd_ereal
      have h_tail_lt_d :
          limsup (fun n ↦ (ε (u n) : EReal) * ENNReal.log (μ (u n) Kᶜ)) atTop < (d : EReal) :=
        hK_limsup.trans (EReal.coe_lt_coe_iff.2 (by linarith))
      have hV_lower_d :
          (d : EReal) ≤ liminf (fun n ↦ (ε (u n) : EReal) * ENNReal.log (μ (u n) (f ⁻¹' V))) atTop :=
        hdj.le.trans hj_le
      have hG_lower :
          (d : EReal) ≤ liminf (fun n ↦ (ε (u n) : EReal) * ENNReal.log (μ (u n) G)) atTop :=
        le_liminf_mul_log_of_le_add hεu (Filter.Eventually.of_forall h_bound) h_tail_lt_d hV_lower_d
      have h_limsup_le_t :
          limsup (fun n ↦ (ε (u n) : EReal) * ENNReal.log (μ (u n) G)) atTop ≤ (t : EReal) :=
        Filter.limsup_le_of_le (h := Filter.Eventually.of_forall fun n ↦ (huG n).le)
      have h_liminf_le_t :
          liminf (fun n ↦ (ε (u n) : EReal) * ENNReal.log (μ (u n) G)) atTop ≤ (t : EReal) :=
        (liminf_le_limsup).trans h_limsup_le_t
      exact (not_lt_of_ge (hG_lower.trans h_liminf_le_t) htd_ereal).elim
    · intro K hK
      have hKf_compact : IsCompact (f '' K) := hK.image hf
      have hKf_meas : MeasurableSet (f '' K) := hKf_compact.isClosed.measurableSet
      have hpre : f ⁻¹' (f '' K) = K := by
        ext s
        constructor
        · rintro ⟨k, hkK, hks⟩
          have hks' : k = s := hf' hks
          exact hks' ▸ hkK
        · intro hs
          exact ⟨s, hs, rfl⟩
      have hmap : ∀ i, (μ i).map f (f '' K) = μ i K := by
        intro i
        rw [Measure.map_apply hf.measurable hKf_meas, hpre]
      have hiInf_eq : (⨅ y ∈ f '' K, J y : ℝ≥0∞) = ⨅ x ∈ K, (J ∘ f) x := by
        simp only [iInf_image, Function.comp_apply]
      calc
        limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i K)) l
            = limsup (fun i ↦ (ε i : EReal) * ENNReal.log ((μ i).map f (f '' K))) l := by
                simp only [hmap]
        _ ≤ -((⨅ y ∈ f '' K, J y : ℝ≥0∞) : EReal) :=
            h.limsup_le_of_isCompact (f '' K) hKf_compact
        _ = -((⨅ x ∈ K, (J ∘ f) x : ℝ≥0∞) : EReal) := by rw [hiInf_eq]
  have hfull := isGoodRateFunction_and_hasLargeDeviationPrinciple_of_weak hμ hweak hI_lsc
  exact ⟨hfull.2, hfull.1⟩

end Contraction

end Kallenberg.Internal.LargeDeviations
