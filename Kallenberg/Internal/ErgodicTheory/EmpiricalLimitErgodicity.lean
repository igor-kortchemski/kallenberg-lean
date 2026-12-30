/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.Measure.OrbitMeasures
public import Kallenberg.Internal.ErgodicTheory.SingularMeasureContactSet

/-! # Auxiliary results: Constant empirical limits imply ergodicity; existence of conditional laws

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ErgodicDecomposition`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

variable {d : ℕ} {S : Type*} [MeasurableSpace S] {T : EuclideanSpace ℝ (Fin d) → S → S}

/-- The conditional law of a random element of a Borel space exists, given any σ-field `𝓖`: there is
a version `η`, measurable for `𝓖`, whose values are probability measures. -/
theorem exists_version_hasConditionalLaw {Ω : Type*} {𝓖 m : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) {P : Measure Ω}
    [IsProbabilityMeasure P] [StandardBorelSpace S] {ξ : Ω → S} (hξ : Measurable ξ) :
    ∃ η : Ω → Measure S, Measurable[𝓖] η ∧ (∀ ω, IsProbabilityMeasure (η ω)) ∧ HasConditionalLaw 𝓖 ξ η P := by
  have hne : Nonempty S := (nonempty_of_isProbabilityMeasure P).map ξ
  have hid : @Measurable Ω Ω m 𝓖 id := measurable_id.mono h𝓖 le_rfl
  refine ⟨fun ω ↦ @condDistrib Ω Ω S _ _ _ m 𝓖 ξ id P _ ω, @Kernel.measurable Ω S 𝓖 _ _, fun ω ↦ inferInstance,
    hξ.aemeasurable, fun B hB ↦ ?_⟩
  have h := @condDistrib_ae_eq_condExp Ω Ω S _ _ _ m P _ id ξ 𝓖 B hid hξ hB
  rw [MeasurableSpace.comap_id] at h
  exact h.symm

/-- In a countably generated measurable space, there is a sequence of measurable sets forming a
π-system that generates the σ-field, hence measure-determining. -/
theorem exists_measureDetermining_sequence (S : Type*) [mS : MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] :
    ∃ A : ℕ → Set S, (∀ k, MeasurableSet (A k)) ∧ IsPiSystem (Set.range A) ∧
      mS = MeasurableSpace.generateFrom (Set.range A) ∧ IsMeasureDetermining (Set.range A) := by
  obtain ⟨C, hCc, hCpi, hCgen⟩ := Kallenberg.Internal.Measure.exists_countable_isPiSystem_generateFrom S
  have hCc' : (insert Set.univ C).Countable := hCc.insert _
  have hCne : (insert Set.univ C).Nonempty := ⟨Set.univ, Set.mem_insert _ _⟩
  obtain ⟨A, hArange⟩ := Set.Countable.exists_eq_range hCc' hCne
  have hCm : ∀ s ∈ C, MeasurableSet s := by
    intro s hs
    rw [hCgen]
    exact MeasurableSpace.measurableSet_generateFrom hs
  have hpi : IsPiSystem (insert Set.univ C) := by
    intro s hs t ht hst
    rcases Set.mem_insert_iff.1 hs with rfl | hs'
    · simpa using ht
    rcases Set.mem_insert_iff.1 ht with rfl | ht'
    · simpa using hs
    · exact Set.mem_insert_of_mem _ (hCpi s hs' t ht' hst)
  have hgen' : mS = MeasurableSpace.generateFrom (insert Set.univ C) := by
    rw [hCgen]
    apply le_antisymm
    · exact MeasurableSpace.generateFrom_mono (Set.subset_insert _ _)
    · apply MeasurableSpace.generateFrom_le
      rintro s (rfl | hs)
      · exact MeasurableSet.univ
      · exact MeasurableSpace.measurableSet_generateFrom hs
  have hpiA : IsPiSystem (Set.range A) := hArange ▸ hpi
  have hgenA : mS = MeasurableSpace.generateFrom (Set.range A) := by
    rw [← hArange]
    exact hgen'
  have hAm : ∀ k, MeasurableSet (A k) := by
    intro k
    have hk : A k ∈ insert Set.univ C := hArange ▸ Set.mem_range_self k
    rcases Set.mem_insert_iff.1 hk with h | h
    · rw [h]
      exact MeasurableSet.univ
    · exact hCm (A k) h
  exact ⟨A, hAm, hpiA, hgenA, Kallenberg.Internal.ErgodicTheory.isMeasureDetermining_of_isPiSystem hpiA hgenA⟩

/-- If a measurable flow on `ℝ^d` preserves a finite measure `μ` for Lebesgue-almost every time, it
preserves `μ` for every time. -/
theorem measurePreserving_of_ae_measurePreserving {μ : Measure S} [IsFiniteMeasure μ]
    (hT : IsMeasurableFlow T)
    (hμ : ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), μ.map (T s) = μ) :
    ∀ s, MeasurePreserving (T s) μ μ := by
  have hmeas : ∀ s, Measurable (T s) := fun s ↦
    hT.measurable_uncurry.comp (measurable_id.prodMk measurable_const)
  let G : Set (EuclideanSpace ℝ (Fin d)) := {s | μ.map (T s) = μ}
  have hG_ae : ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), s ∈ G := hμ
  have hGc : volume Gᶜ = 0 := by
    have h := ae_iff.mp hG_ae
    simpa [G, Set.compl_ofPred] using h
  have hadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G := by
    intro a ha b hb
    change μ.map (T (a + b)) = μ
    rw [hT.add a b, ← Measure.map_map (hmeas a) (hmeas b), hb, ha]
  have hvol_ne : (volume : Measure (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    rw [← Measure.measure_univ_pos]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos)
      (measure_mono (Set.subset_univ _))
  have : (ae (volume : Measure (EuclideanSpace ℝ (Fin d)))).NeBot := ae_neBot.2 hvol_ne
  intro h
  let G' : Set (EuclideanSpace ℝ (Fin d)) := (fun s ↦ h - s) ⁻¹' G
  have hG'_ae : ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), h - s ∈ G := by
    rw [ae_iff]
    exact (volume.measurePreserving_sub_left h).preimage_null hGc
  have hmem : ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), s ∈ G ∧ h - s ∈ G := by
    filter_upwards [hG_ae, hG'_ae] with s hs hs'
    exact ⟨hs, hs'⟩
  obtain ⟨s, hsG, hsG'⟩ := hmem.exists
  refine ⟨hmeas h, ?_⟩
  have hsub : h = (h - s) + s := by abel
  rw [hsub]
  exact hadd (h - s) hsG' s hsG

/-- [kallenberg2021], Lemma 25.23: let the maps of a measurable flow `(T_s)`, `s ∈ ℝ^d`, preserve
the law of `ξ`, let `A_0, A_1, …` be a measure-determining sequence of measurable sets, and let
`B_n` be as in Theorem 25.14. If the empirical distributions satisfy
`(λ^d B_n)⁻¹ ∫_{B_n} 1{T_s ξ ∈ A_k} ds → P {ξ ∈ A_k}` almost surely for every `k`, then `ξ` is
ergodic. The space `S` need not be a Borel space. -/
theorem ergodicFamily_of_ae_tendsto_empirical {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → S}
    (hξ : Measurable ξ) (hT : IsMeasurableFlow T) (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ))
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B) {A : ℕ → Set S} (hA : ∀ k, MeasurableSet (A k))
    (hdet : IsMeasureDetermining (Set.range A))
    (hlim : ∀ k, ∀ᵐ ω ∂P, Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, (A k).indicator 1 (T s (ξ ω))) atTop
      (𝓝 (P (ξ ⁻¹' A k)))) :
    ErgodicFamily T (P.map ξ) := by
  let Q : Measure S := P.map ξ
  change ErgodicFamily T Q
  refine ⟨hTξ, ?_⟩
  intro I hI hIinv
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have hQ_le_one : ∀ s : Set S, Q s ≤ 1 := by
    intro s
    calc Q s ≤ Q Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  let g : ℕ → S → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun k x s ↦ (A k).indicator (1 : S → ℝ≥0∞) (T s x)
  let a : ℕ → S → ℕ → ℝ≥0∞ :=
    fun k x n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, g k x s ∂volume
  have hind_meas : ∀ k, Measurable ((A k).indicator (1 : S → ℝ≥0∞)) := fun k ↦
    (measurable_const : Measurable fun _ : S ↦ (1 : ℝ≥0∞)).indicator (hA k)
  have hg_meas : ∀ k, Measurable (Function.uncurry (g k)) := fun k ↦
    (hind_meas k).comp hT.measurable_uncurry
  have ha_meas : ∀ k n, Measurable fun x ↦ a k x n := by
    intro k n
    exact measurable_const.mul ((hg_meas k).lintegral_prod_right' (ν := volume.restrict (B n)))
  have hg_le_one : ∀ k x s, g k x s ≤ 1 := by
    intro k x s
    by_cases h : T s x ∈ A k <;> simp [g, h]
  have ha_le_one : ∀ k n x, a k x n ≤ 1 := by
    intro k n x
    have hle : ∫⁻ s in B n, g k x s ∂volume ≤ volume (B n) := by
      calc ∫⁻ s in B n, g k x s ∂volume ≤ ∫⁻ _ in B n, (1 : ℝ≥0∞) ∂volume :=
            lintegral_mono fun s ↦ hg_le_one k x s
        _ = volume (B n) := setLIntegral_one _
    calc a k x n = (volume (B n))⁻¹ * ∫⁻ s in B n, g k x s ∂volume := rfl
      _ ≤ (volume (B n))⁻¹ * volume (B n) := mul_le_mul_right hle _
      _ ≤ 1 := by
        by_cases h0 : volume (B n) = 0
        · simp [h0]
        · by_cases htop : volume (B n) = ∞
          · simp [htop]
          · rw [ENNReal.inv_mul_cancel h0 htop]
  have hvol_eventually : ∀ᶠ n in atTop, volume (B n) ≠ 0 ∧ volume (B n) ≠ ∞ := by
    have hpos : ∀ᶠ n in atTop, volume (B n) ≠ 0 := by
      filter_upwards [hB.eventually_ball_subset 1] with n hn
      obtain ⟨x, hx⟩ := hn
      have hball : 0 < volume (Metric.ball x (1 : ℝ)) := Metric.measure_ball_pos volume x one_pos
      exact ne_of_gt (lt_of_lt_of_le hball (measure_mono hx))
    have hfin : ∀ n, volume (B n) ≠ ∞ := fun n ↦
      (hB.isBounded n).measure_lt_top.ne
    exact hpos.and (Eventually.of_forall hfin)
  have h_int_eq : ∀ k, ∀ᶠ n in atTop, ∫⁻ x in I, a k x n ∂Q = Q (I ∩ A k) := by
    intro k
    filter_upwards [hvol_eventually] with n hvol
    have hconst : ∫⁻ x in I, a k x n ∂Q =
        (volume (B n))⁻¹ * ∫⁻ x in I, ∫⁻ s in B n, g k x s ∂volume ∂Q := by
      have h := lintegral_const_mul (μ := Q.restrict I) (volume (B n))⁻¹
        (f := fun x ↦ ∫⁻ s, g k x s ∂(volume.restrict (B n)))
        ((hg_meas k).lintegral_prod_right' (ν := volume.restrict (B n)))
      simpa [a] using h
    have hswap := lintegral_lintegral_swap (μ := Q.restrict I) (ν := volume.restrict (B n))
      (f := fun x s ↦ g k x s) (hg_meas k).aemeasurable
    have hinner : ∀ s, ∫⁻ x in I, g k x s ∂Q = Q (I ∩ A k) := by
      intro s
      have hTmeas : Measurable (T s) :=
        hT.measurable_uncurry.comp (measurable_id.prodMk measurable_const)
      have hpre : MeasurableSet ((T s) ⁻¹' A k) := hTmeas (hA k)
      have hind : (fun x ↦ g k x s) = ((T s) ⁻¹' (A k)).indicator (1 : S → ℝ≥0∞) := rfl
      rw [hind, lintegral_indicator_one hpre, Measure.restrict_apply hpre, Set.inter_comm]
      have hset : I ∩ (T s) ⁻¹' A k = (T s) ⁻¹' (I ∩ A k) := by
        rw [Set.preimage_inter, hIinv s]
      rw [hset]
      calc Q ((T s) ⁻¹' (I ∩ A k)) = (Q.map (T s)) (I ∩ A k) :=
            (Measure.map_apply hTmeas (hI.inter (hA k))).symm
        _ = Q (I ∩ A k) := by rw [(hTξ s).map_eq]
    have hBintegral : ∫⁻ s in B n, ∫⁻ x in I, g k x s ∂Q ∂volume =
        ∫⁻ s in B n, Q (I ∩ A k) ∂volume := by
      exact lintegral_congr fun s ↦ hinner s
    calc ∫⁻ x in I, a k x n ∂Q
        = (volume (B n))⁻¹ * ∫⁻ x in I, ∫⁻ s in B n, g k x s ∂volume ∂Q := hconst
      _ = (volume (B n))⁻¹ * ∫⁻ s in B n, ∫⁻ x in I, g k x s ∂Q ∂volume := by rw [hswap]
      _ = (volume (B n))⁻¹ * ∫⁻ s in B n, Q (I ∩ A k) ∂volume := by rw [hBintegral]
      _ = (volume (B n))⁻¹ * (Q (I ∩ A k) * volume (B n)) := by rw [setLIntegral_const]
      _ = (volume (B n))⁻¹ * (volume (B n) * Q (I ∩ A k)) := by rw [mul_comm (Q (I ∩ A k))]
      _ = ((volume (B n))⁻¹ * volume (B n)) * Q (I ∩ A k) := by rw [← mul_assoc]
      _ = Q (I ∩ A k) := by rw [ENNReal.inv_mul_cancel hvol.1 hvol.2, one_mul]
  have h_inter : ∀ k, Q (I ∩ A k) = Q I * Q (A k) := by
    intro k
    let F : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ a k (ξ ω) n
    let f : Ω → ℝ≥0∞ := fun _ ↦ Q (A k)
    have hF_meas : ∀ n, Measurable (F n) := fun n ↦ (ha_meas k n).comp hξ
    have hF_bound : ∀ n, F n ≤ᵐ[P.restrict (ξ ⁻¹' I)] fun _ ↦ (1 : ℝ≥0∞) := fun n ↦
      Eventually.of_forall fun ω ↦ ha_le_one k n (ξ ω)
    have hbound_fin : ∫⁻ ω, (1 : ℝ≥0∞) ∂(P.restrict (ξ ⁻¹' I)) ≠ ∞ := by
      rw [show ∫⁻ ω, (1 : ℝ≥0∞) ∂(P.restrict (ξ ⁻¹' I)) =
        ∫⁻ ω in ξ ⁻¹' I, (1 : ℝ≥0∞) ∂P from rfl, setLIntegral_one]
      have hle : P (ξ ⁻¹' I) ≤ 1 := by
        calc P (ξ ⁻¹' I) ≤ P Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    have hconv : ∀ᵐ ω ∂(P.restrict (ξ ⁻¹' I)), Tendsto (fun n ↦ F n ω) atTop (𝓝 (f ω)) := by
      filter_upwards [ae_restrict_of_ae (hlim k)] with ω hω
      have hmap : P (ξ ⁻¹' A k) = Q (A k) := (Measure.map_apply hξ (hA k)).symm
      rw [hmap] at hω
      simpa [F, f, a] using hω
    have hTendsto : Tendsto (fun n ↦ ∫⁻ ω in ξ ⁻¹' I, F n ω ∂P) atTop
        (𝓝 (∫⁻ ω in ξ ⁻¹' I, f ω ∂P)) :=
      tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞)) hF_meas hF_bound hbound_fin hconv
    have hchange : ∀ n, ∫⁻ ω in ξ ⁻¹' I, F n ω ∂P = ∫⁻ x in I, a k x n ∂Q := by
      intro n
      rw [← lintegral_map (ha_meas k n) hξ]
      rw [show Q = P.map ξ from rfl, Measure.restrict_map hξ hI]
    have hlim_int : ∫⁻ ω in ξ ⁻¹' I, f ω ∂P = Q (A k) * Q I := by
      simp only [f]
      rw [setLIntegral_const, ← Measure.map_apply hξ hI]
    have hTendsto' : Tendsto (fun n ↦ ∫⁻ x in I, a k x n ∂Q) atTop (𝓝 (Q (A k) * Q I)) := by
      rw [← hlim_int]
      exact hTendsto.congr hchange
    have hconst_tendsto : Tendsto (fun n ↦ ∫⁻ x in I, a k x n ∂Q) atTop (𝓝 (Q (I ∩ A k))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h_int_eq k] with n hn
      exact hn.symm
    have hlim_eq : Q (A k) * Q I = Q (I ∩ A k) := tendsto_nhds_unique hTendsto' hconst_tendsto
    exact hlim_eq.symm.trans (mul_comm (Q (A k)) (Q I))
  by_cases hQI : Q I = 0
  · exact Or.inl hQI
  · right
    have hQIfin : Q I ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hQ_le_one I)
    set ν : Measure S := ProbabilityTheory.cond Q I with hνdef
    have hν_prob : IsProbabilityMeasure ν := by
      rw [hνdef]
      exact ProbabilityTheory.cond_isProbabilityMeasure hQI
    have hν_eq : ν = Q := by
      refine hdet.2 ν Q hν_prob hQ_prob fun B hB ↦ ?_
      obtain ⟨k, rfl⟩ := hB
      have hcond : ν (A k) = (Q I)⁻¹ * Q (I ∩ A k) := by
        rw [hνdef]
        exact cond_apply hI Q (A k)
      rw [hcond, h_inter k, ← mul_assoc, ENNReal.inv_mul_cancel hQI hQIfin, one_mul]
    have hνI : ν Iᶜ = 0 := by
      have hcond : ν Iᶜ = (Q I)⁻¹ * Q (I ∩ Iᶜ) := by
        rw [hνdef]
        exact cond_apply hI Q Iᶜ
      rw [hcond]
      simp
    rw [← hν_eq]
    exact hνI

end Kallenberg.Internal.ErgodicTheory
