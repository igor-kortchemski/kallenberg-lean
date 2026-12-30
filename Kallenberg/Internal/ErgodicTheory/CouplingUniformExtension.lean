/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Conditioning.Extension
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # A uniform variable on an extension, from a conditional tail

If the conditional tail of `M` given a σ-field `𝓖` is `r ↦ (Y / r) ∧ 1`, then `M = Y / σ` on an
extension of the probability space, for a uniform variable `σ` that is independent of `𝓖`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.ErgodicTheory

private lemma volume_unitInterval_lt_ofReal (t : ℝ≥0∞) :
    volume {u : unitInterval | ENNReal.ofReal (u : ℝ) < t} = min t 1 := by
  by_cases ht : t = ∞
  · subst ht
    have hset : {u : unitInterval | ENNReal.ofReal (u : ℝ) < (∞ : ℝ≥0∞)} = Set.univ := by
      ext u
      simp
    rw [hset, measure_univ]
    simp
  · have ht_ne : t ≠ ∞ := ht
    set a : ℝ := t.toReal with ha_def
    have ha_nonneg : 0 ≤ a := ENNReal.toReal_nonneg
    have ht_ofReal : ENNReal.ofReal a = t := ENNReal.ofReal_toReal ht_ne
    have hset : {u : unitInterval | ENNReal.ofReal (u : ℝ) < t} =
        {u : unitInterval | (u : ℝ) < a} := by
      ext u
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← ht_ofReal]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg u.2.1
    rw [hset]
    rcases lt_or_ge a 1 with ha1 | ha1
    · let b : unitInterval := ⟨a, ha_nonneg, ha1.le⟩
      have hset2 : {u : unitInterval | (u : ℝ) < a} = Set.Iio b := by
        ext u
        rw [Set.mem_ofPred_eq, Set.mem_Iio]
        change (u : ℝ) < (b : ℝ) ↔ u < b
        exact Subtype.coe_lt_coe
      rw [hset2, unitInterval.volume_Iio]
      have hle : t ≤ 1 := by
        rw [← ht_ofReal]
        exact ENNReal.ofReal_le_one.2 ha1.le
      rw [min_eq_left hle]
      have hb : (b : ℝ) = a := rfl
      rw [hb, ht_ofReal]
    · have hle1 : (1 : ℝ≥0∞) ≤ t := by
        rw [← ht_ofReal, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ha1
      rw [min_eq_right hle1]
      have hsub : Set.Iio (1 : unitInterval) ⊆ {u : unitInterval | (u : ℝ) < a} := by
        intro u hu
        have hlt : (u : ℝ) < 1 := by
          simpa using Subtype.coe_lt_coe.mp hu
        exact hlt.trans_le ha1
      have h1 : volume (Set.Iio (1 : unitInterval)) = 1 := by
        rw [unitInterval.volume_Iio]
        norm_num
      apply le_antisymm
      · calc volume {u : unitInterval | (u : ℝ) < a} ≤ volume (Set.univ : Set unitInterval) :=
              measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      · calc (1 : ℝ≥0∞) = volume (Set.Iio (1 : unitInterval)) := h1.symm
          _ ≤ volume {u : unitInterval | (u : ℝ) < a} := measure_mono hsub

private lemma ofReal_lt_div_iff_of_unitInterval (y : ℝ≥0∞) {r : ℝ} (hr : 0 < r) (u : unitInterval) :
    ENNReal.ofReal r < y / ENNReal.ofReal (u : ℝ) ↔
      ENNReal.ofReal (u : ℝ) < y / ENNReal.ofReal r := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hrtop : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  by_cases hy : y = ∞
  · subst hy
    by_cases hu : (u : ℝ) = 0
    · have hu0 : ENNReal.ofReal (u : ℝ) = 0 := by simp [hu]
      rw [hu0, ENNReal.top_div_of_ne_top (by simp : (0 : ℝ≥0∞) ≠ ∞)]
      rw [ENNReal.top_div_of_ne_top hrtop]
      simp
    · have hupos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
      have hu0 : ENNReal.ofReal (u : ℝ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hupos
      have hutop : ENNReal.ofReal (u : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
      rw [ENNReal.top_div_of_ne_top hutop, ENNReal.top_div_of_ne_top hrtop]
      simp
  · by_cases hy0 : y = 0
    · subst hy0
      rw [ENNReal.zero_div, ENNReal.zero_div]
      exact iff_of_false (not_lt.mpr (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal r))
        (not_lt.mpr (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (u : ℝ)))
    · by_cases hu : (u : ℝ) = 0
      · have hu0 : ENNReal.ofReal (u : ℝ) = 0 := by simp [hu]
        rw [hu0, ENNReal.div_zero hy0]
        rw [show (0 : ℝ≥0∞) = ENNReal.ofReal (u : ℝ) by simp [hu]]
        constructor
        · intro _
          simpa [hu0] using ENNReal.div_pos hy0 hrtop
        · intro _
          exact ENNReal.ofReal_lt_top
      · have hupos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
        have hu0 : ENNReal.ofReal (u : ℝ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hupos
        have hutop : ENNReal.ofReal (u : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl hu0) (Or.inl hutop),
          ENNReal.lt_div_iff_mul_lt (Or.inl hr0) (Or.inl hrtop)]
        rw [mul_comm]

private lemma volume_unitInterval_tail_div (y : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    volume {u : unitInterval | ENNReal.ofReal r < y / ENNReal.ofReal (u : ℝ)} =
      min (y / ENNReal.ofReal r) 1 := by
  have hset : {u : unitInterval | ENNReal.ofReal r < y / ENNReal.ofReal (u : ℝ)} =
      {u : unitInterval | ENNReal.ofReal (u : ℝ) < y / ENNReal.ofReal r} := by
    ext u
    exact ofReal_lt_div_iff_of_unitInterval y hr u
  rw [hset, volume_unitInterval_lt_ofReal]

private lemma ioi_zero_eq_iUnion :
    (Set.Ioi (0 : ℝ≥0∞)) = ⋃ n : ℕ, Set.Ioi (ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))) := by
  ext x
  simp only [Set.mem_Ioi, Set.mem_iUnion]
  constructor
  · intro hx
    rcases eq_or_ne x ∞ with rfl | hx_top
    · refine ⟨0, ?_⟩
      simp
    · have hxpos : 0 < x.toReal := ENNReal.toReal_pos hx.ne' hx_top
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / x.toReal)
      refine ⟨n, ?_⟩
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hxeq : ENNReal.ofReal x.toReal = x := ENNReal.ofReal_toReal hx_top
      rw [← hxeq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
      have hlt : 1 < ((n : ℝ) + 1) * x.toReal := by
        have h1 : 1 / x.toReal < (n : ℝ) := hn
        have h2 : 1 < (n : ℝ) * x.toReal := (div_lt_iff₀ hxpos).1 h1
        nlinarith [hxpos]
      exact (div_lt_iff₀ hpos).2 (by linarith)
  · rintro ⟨n, hn⟩
    exact lt_trans (ENNReal.ofReal_pos.2 (by positivity)) hn

/-- Step for [kallenberg2021], Theorem 25.27: let `Y` be measurable for a σ-field `𝓖`, and let `M`
be a random variable in `[0, ∞]` with `P(A ∩ {M > r}) = E[(Y / r) ∧ 1 ; A]` for all `A ∈ 𝓖` and
`r > 0`. On an extension of the probability space there is a uniform variable `σ`, independent of
`𝓖`, with `σ M = Y` almost surely. -/
theorem exists_extension_uniform_mul_eq_of_tail_eq {Ω : Type u} {𝓖 : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) {P : @Measure Ω m} [IsProbabilityMeasure P]
    {Y : Ω → ℝ≥0∞} (hY : Measurable[𝓖] Y) {M : Ω → ℝ≥0∞} (hM : Measurable[m] M)
    (h : ∀ A, MeasurableSet[𝓖] A → ∀ r : ℝ, 0 < r →
      P (A ∩ {ω | ENNReal.ofReal r < M ω}) =
        ∫⁻ ω in A, min (Y ω / ENNReal.ofReal r) 1 ∂P) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : @Measure Ω' m') (π : Ω' → Ω) (σ : Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable σ ∧ HasLaw σ volume P' ∧
        Indep (MeasurableSpace.comap σ inferInstance) (𝓖.comap π) P' ∧
        ∀ᵐ ω ∂P', ENNReal.ofReal (σ ω) * M (π ω) = Y (π ω) := by
  let mPair : MeasurableSpace (Ω × ℝ≥0∞) :=
    @Prod.instMeasurableSpace Ω ℝ≥0∞ 𝓖 inferInstance
  let mSwap : MeasurableSpace (unitInterval × Ω) :=
    @Prod.instMeasurableSpace unitInterval Ω inferInstance 𝓖
  let mTriple : MeasurableSpace ((Ω × ℝ≥0∞) × unitInterval) :=
    @Prod.instMeasurableSpace (Ω × ℝ≥0∞) unitInterval mPair inferInstance
  let P₀ : @Measure (Ω × unitInterval) (@Prod.instMeasurableSpace Ω unitInterval m inferInstance) :=
    P.prod (volume : Measure unitInterval)
  let P𝓖 : @Measure Ω 𝓖 := P.trim h𝓖
  let f : Ω → Ω × ℝ≥0∞ := fun ω ↦ (ω, M ω)
  let g : Ω × unitInterval → Ω × ℝ≥0∞ := fun p ↦ (p.1, Y p.1 / ENNReal.ofReal (p.2 : ℝ))
  have hidG : Measurable[m, 𝓖] (id : Ω → Ω) := by
    intro s hs
    simpa using h𝓖 s hs
  have hf : Measurable[m, mPair] f := by
    exact @Measurable.prodMk Ω m Ω ℝ≥0∞ 𝓖 inferInstance (fun ω : Ω ↦ ω)
      (fun ω : Ω ↦ M ω) hidG hM
  have hp1 : Measurable[@Prod.instMeasurableSpace Ω unitInterval m inferInstance, 𝓖]
      (fun p : Ω × unitInterval ↦ p.1) := by
    have hfst : Measurable[@Prod.instMeasurableSpace Ω unitInterval m inferInstance, m]
        (Prod.fst : Ω × unitInterval → Ω) := measurable_fst
    exact hidG.comp hfst
  have hden : Measurable[@Prod.instMeasurableSpace Ω unitInterval m inferInstance,
      (inferInstance : MeasurableSpace ℝ≥0∞)]
      (fun p : Ω × unitInterval ↦ ENNReal.ofReal (p.2 : ℝ)) := by
    have hsnd : Measurable[@Prod.instMeasurableSpace Ω unitInterval m inferInstance,
        (inferInstance : MeasurableSpace unitInterval)]
        (Prod.snd : Ω × unitInterval → unitInterval) := measurable_snd
    exact (measurable_subtype_coe.comp hsnd).ennreal_ofReal
  have hg : Measurable[@Prod.instMeasurableSpace Ω unitInterval m inferInstance, mPair] g := by
    have h2 : Measurable[@Prod.instMeasurableSpace Ω unitInterval m inferInstance,
        (inferInstance : MeasurableSpace ℝ≥0∞)]
        (fun p : Ω × unitInterval ↦ Y p.1 / ENNReal.ofReal (p.2 : ℝ)) :=
      (hY.comp hp1).div hden
    exact @Measurable.prodMk (Ω × unitInterval) (@Prod.instMeasurableSpace Ω unitInterval m inferInstance)
      Ω ℝ≥0∞ 𝓖 inferInstance
      (fun p : Ω × unitInterval ↦ p.1)
      (fun p : Ω × unitInterval ↦ Y p.1 / ENNReal.ofReal (p.2 : ℝ)) hp1 h2
  have hmodel_tail : ∀ A, MeasurableSet[𝓖] A → ∀ r : ℝ, 0 < r →
      P₀ (g ⁻¹' (A ×ˢ Set.Ioi (ENNReal.ofReal r))) =
        ∫⁻ ω in A, min (Y ω / ENNReal.ofReal r) 1 ∂P := by
    intro A hA r hr
    have hA_m : MeasurableSet[m] A := h𝓖 A hA
    have hpre : MeasurableSet[@Prod.instMeasurableSpace Ω unitInterval m inferInstance]
        (g ⁻¹' (A ×ˢ Set.Ioi (ENNReal.ofReal r))) :=
      hg (MeasurableSet.prod hA measurableSet_Ioi)
    rw [Measure.prod_apply hpre]
    have hpre_eq : ∀ ω : Ω,
        volume (Prod.mk ω ⁻¹' (g ⁻¹' (A ×ˢ Set.Ioi (ENNReal.ofReal r)))) =
          volume {u : unitInterval | ω ∈ A ∧ ENNReal.ofReal r < Y ω / ENNReal.ofReal (u : ℝ)} := by
      intro ω
      apply congrArg volume
      ext u
      simp [g]
    simp_rw [hpre_eq]
    have hind : (fun ω : Ω ↦ volume {u : unitInterval |
          ω ∈ A ∧ ENNReal.ofReal r < Y ω / ENNReal.ofReal (u : ℝ)}) =
        A.indicator (fun ω : Ω ↦ volume {u : unitInterval |
          ENNReal.ofReal r < Y ω / ENNReal.ofReal (u : ℝ)}) := by
      funext ω
      by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]
    rw [hind, lintegral_indicator hA_m]
    refine setLIntegral_congr_fun hA_m fun ω _ ↦ ?_
    exact volume_unitInterval_tail_div (Y ω) hr
  let C : Set (Set (Ω × ℝ≥0∞)) :=
    {s | ∃ A : Set Ω, MeasurableSet[𝓖] A ∧ s = A ×ˢ Set.univ} ∪
      {s | ∃ (A : Set Ω) (r : ℝ), MeasurableSet[𝓖] A ∧ 0 < r ∧
        s = A ×ˢ Set.Ioi (ENNReal.ofReal r)}
  have hCgen : mPair = MeasurableSpace.generateFrom C := by
    have hmem_snd : ∀ a : ℝ≥0∞,
        MeasurableSet[MeasurableSpace.generateFrom C]
          (Prod.snd ⁻¹' Set.Ioi a : Set (Ω × ℝ≥0∞)) := by
      intro a
      rcases eq_or_ne a 0 with rfl | ha0
      · have hset : (Prod.snd ⁻¹' Set.Ioi (0 : ℝ≥0∞) : Set (Ω × ℝ≥0∞)) =
            ⋃ n : ℕ, Set.univ ×ˢ Set.Ioi (ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))) := by
          ext p
          rw [Set.mem_preimage, ioi_zero_eq_iUnion]
          simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, true_and]
        rw [hset]
        refine MeasurableSpace.measurableSet_iUnion (MeasurableSpace.generateFrom C)
          (fun n : ℕ ↦ Set.univ ×ˢ Set.Ioi (ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)))) ?_
        intro n
        exact MeasurableSpace.measurableSet_generateFrom
          (Or.inr ⟨Set.univ, (1 : ℝ) / ((n : ℝ) + 1), MeasurableSet.univ, by positivity, rfl⟩)
      · rcases eq_or_ne a ∞ with rfl | htop
        · have hset : (Prod.snd ⁻¹' Set.Ioi (∞ : ℝ≥0∞) : Set (Ω × ℝ≥0∞)) = ∅ := by
            ext p
            simp
          rw [hset]
          exact MeasurableSpace.measurableSet_empty (MeasurableSpace.generateFrom C)
        · have hpos : 0 < a.toReal := ENNReal.toReal_pos ha0 htop
          have haeq : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal htop
          have hset : (Prod.snd ⁻¹' Set.Ioi a : Set (Ω × ℝ≥0∞)) =
              Set.univ ×ˢ Set.Ioi (ENNReal.ofReal a.toReal) := by
            ext p
            simp [haeq]
          rw [hset]
          exact MeasurableSpace.measurableSet_generateFrom
            (Or.inr ⟨Set.univ, a.toReal, MeasurableSet.univ, hpos, rfl⟩)
    apply le_antisymm
    · change (@Prod.instMeasurableSpace Ω ℝ≥0∞ 𝓖 inferInstance) ≤ MeasurableSpace.generateFrom C
      unfold Prod.instMeasurableSpace
      rw [MeasurableSpace.prod]
      refine sup_le ?_ ?_
      · rw [MeasurableSpace.comap_le_iff_le_map]
        intro A hA
        change MeasurableSet[MeasurableSpace.generateFrom C] (Prod.fst ⁻¹' A)
        have hset : (Prod.fst : (Ω × ℝ≥0∞) → Ω) ⁻¹' A = A ×ˢ (Set.univ : Set ℝ≥0∞) := by
          ext p
          simp
        rw [hset]
        exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨A, hA, rfl⟩)
      · rw [MeasurableSpace.comap_le_iff_le_map]
        have hb : (inferInstance : MeasurableSpace ℝ≥0∞) = borel ℝ≥0∞ :=
          (inferInstance : BorelSpace ℝ≥0∞).measurable_eq
        rw [hb, borel_eq_generateFrom_Ioi]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨a, rfl⟩
        exact hmem_snd a
    · refine MeasurableSpace.generateFrom_le ?_
      intro s hs
      rcases hs with ⟨A, hA, rfl⟩ | ⟨A, r, hA, hr, rfl⟩
      · exact MeasurableSet.prod hA MeasurableSet.univ
      · exact MeasurableSet.prod hA measurableSet_Ioi
  have hCpi : IsPiSystem C := by
    rintro s hs t ht _
    rcases hs with ⟨A, hA, rfl⟩ | ⟨A, r, hA, hr, rfl⟩ <;>
      rcases ht with ⟨B, hB, rfl⟩ | ⟨B, q, hB, hq, rfl⟩
    · refine Or.inl ⟨A ∩ B, hA.inter hB, ?_⟩
      ext p
      simp
    · refine Or.inr ⟨A ∩ B, q, hA.inter hB, hq, ?_⟩
      ext p
      simp [and_assoc]
    · refine Or.inr ⟨A ∩ B, r, hA.inter hB, hr, ?_⟩
      ext p
      simp [and_assoc, and_comm]
    · refine Or.inr ⟨A ∩ B, max r q, hA.inter hB, lt_max_of_lt_left hr, ?_⟩
      ext p
      simp [Set.mem_Ioi, ENNReal.ofReal_max, max_lt_iff, and_assoc]
      tauto
  have hmap : @Measure.map Ω (Ω × ℝ≥0∞) m mPair f P =
      @Measure.map (Ω × unitInterval) (Ω × ℝ≥0∞)
        (@Prod.instMeasurableSpace Ω unitInterval m inferInstance) mPair g P₀ := by
    have hfin : IsFiniteMeasure (@Measure.map Ω (Ω × ℝ≥0∞) m mPair f P) :=
      Measure.isFiniteMeasure_map P f
    have hμν : ∀ s ∈ C,
        (@Measure.map Ω (Ω × ℝ≥0∞) m mPair f P) s =
        (@Measure.map (Ω × unitInterval) (Ω × ℝ≥0∞)
          (@Prod.instMeasurableSpace Ω unitInterval m inferInstance) mPair g P₀) s := by
      intro s hs
      rcases hs with ⟨A, hA, rfl⟩ | ⟨A, r, hA, hr, rfl⟩
      · have hmeas : MeasurableSet[mPair] (A ×ˢ (Set.univ : Set ℝ≥0∞)) :=
          MeasurableSet.prod hA MeasurableSet.univ
        rw [Measure.map_apply hf hmeas, Measure.map_apply hg hmeas]
        have hpref : f ⁻¹' (A ×ˢ Set.univ) = A := by
          ext ω
          simp [f]
        have hpreg : g ⁻¹' (A ×ˢ Set.univ) = Prod.fst ⁻¹' A := by
          ext p
          simp [g]
        rw [hpref, hpreg]
        have hmapfst : P₀.map Prod.fst = P :=
          (measurePreserving_fst (μ := P) (ν := (volume : Measure unitInterval))).map_eq
        rw [← Measure.map_apply (μ := P₀) measurable_fst (h𝓖 A hA), hmapfst]
      · have hmeas : MeasurableSet[mPair]
            (A ×ˢ Set.Ioi (ENNReal.ofReal r)) :=
          MeasurableSet.prod hA measurableSet_Ioi
        rw [Measure.map_apply hf hmeas, Measure.map_apply hg hmeas]
        have hpref : f ⁻¹' (A ×ˢ Set.Ioi (ENNReal.ofReal r)) =
            A ∩ {ω | ENNReal.ofReal r < M ω} := by
          ext ω
          simp [f]
        rw [hpref, h A hA r hr]
        exact (hmodel_tail A hA r hr).symm
    refine @MeasureTheory.ext_of_generate_finite (Ω × ℝ≥0∞) mPair
      (@Measure.map Ω (Ω × ℝ≥0∞) m mPair f P) _
      C hCgen hCpi hfin hμν ?_
    rw [Measure.map_apply hf MeasurableSet.univ, Measure.map_apply hg MeasurableSet.univ]
    simp
  have hident : IdentDistrib f g P P₀ := ⟨hf.aemeasurable, hg.aemeasurable, hmap⟩
  let ζ : Ω → Unit := fun _ ↦ ()
  obtain ⟨Ω', mΩ', P', π, σ, hP', hπ, hsurj, hσ, hσident, -⟩ :=
    Kallenberg.Internal.Conditioning.exists_extension_transfer
      (P := P) (Ω₀ := Ω × unitInterval) (P₀ := P₀)
      (S := Ω × ℝ≥0∞) (T := unitInterval) (U := Unit)
      (ξ := g) (η := fun p : Ω × unitInterval ↦ p.2)
      (ξ' := f) (ζ := ζ)
      hg measurable_snd hf measurable_const hident
  have hσlaw : P'.map σ = volume := by
    have h1 := (hσident.comp measurable_snd).map_eq
    have h2 : P₀.map (Prod.snd : Ω × unitInterval → unitInterval) = volume :=
      (measurePreserving_snd (μ := P) (ν := (volume : Measure unitInterval))).map_eq
    exact h1.trans h2
  let πG : Ω' → Ω := fun ω' ↦ π ω'
  have hπG : Measurable[mΩ', 𝓖] πG := hidG.comp hπ.measurable
  have hπGlaw : @Measure.map Ω' Ω mΩ' 𝓖 πG P' = P𝓖 := by
    refine @Measure.ext Ω 𝓖 _ _ ?_
    intro A hA
    rw [Measure.map_apply hπG hA]
    change P' (π ⁻¹' A) = (P.trim h𝓖) A
    rw [MeasureTheory.trim_measurableSet_eq h𝓖 hA]
    rw [← Measure.map_apply hπ.measurable (h𝓖 A hA), hπ.map_eq]
  have hswap : Measurable[@Prod.instMeasurableSpace Ω unitInterval m inferInstance, mSwap]
      (fun p : Ω × unitInterval ↦ (p.2, p.1)) := by
    have h1 : Measurable[@Prod.instMeasurableSpace Ω unitInterval m inferInstance,
        (inferInstance : MeasurableSpace unitInterval)]
        (Prod.snd : Ω × unitInterval → unitInterval) := measurable_snd
    have h2 : Measurable[@Prod.instMeasurableSpace Ω unitInterval m inferInstance, 𝓖]
        (Prod.fst : Ω × unitInterval → Ω) := by
      have hfst : Measurable[@Prod.instMeasurableSpace Ω unitInterval m inferInstance, m]
          (Prod.fst : Ω × unitInterval → Ω) := measurable_fst
      exact hidG.comp hfst
    exact @Measurable.prodMk (Ω × unitInterval) (@Prod.instMeasurableSpace Ω unitInterval m inferInstance)
      unitInterval Ω (inferInstance : MeasurableSpace unitInterval) 𝓖
      (fun p : Ω × unitInterval ↦ p.2) (fun p : Ω × unitInterval ↦ p.1) h1 h2
  have hmodelInd :
      @Measure.map (Ω × unitInterval) (unitInterval × Ω)
        (@Prod.instMeasurableSpace Ω unitInterval m inferInstance) mSwap
        (fun p : Ω × unitInterval ↦ (p.2, p.1)) P₀ =
      @Measure.prod unitInterval Ω inferInstance 𝓖 (volume : Measure unitInterval) P𝓖 := by
    symm
    refine @Measure.prod_eq unitInterval Ω inferInstance 𝓖 (volume : Measure unitInterval) _ P𝓖 _ _ ?_
    intro s t hs ht
    rw [Measure.map_apply hswap (MeasurableSet.prod hs ht)]
    have hpre : (fun p : Ω × unitInterval ↦ (p.2, p.1)) ⁻¹' (s ×ˢ t) = t ×ˢ s := by
      ext p
      simp [and_comm]
    rw [hpre]
    change (P.prod (volume : Measure unitInterval)) (t ×ˢ s) = volume s * P𝓖 t
    rw [Measure.prod_prod, MeasureTheory.trim_measurableSet_eq h𝓖 ht]
    exact mul_comm _ _
  have hq11G : Measurable[mTriple, 𝓖]
      (fun q : (Ω × ℝ≥0∞) × unitInterval ↦ q.1.1) := by
    have h1 : Measurable[mTriple, mPair]
        (Prod.fst : (Ω × ℝ≥0∞) × unitInterval → Ω × ℝ≥0∞) := measurable_fst
    have h2 : Measurable[mPair, 𝓖] (Prod.fst : Ω × ℝ≥0∞ → Ω) := measurable_fst
    exact h2.comp h1
  have hprojInd : Measurable[mTriple, mSwap]
      (fun q : (Ω × ℝ≥0∞) × unitInterval ↦ (q.2, q.1.1)) := by
    have hq2 : Measurable[mTriple, (inferInstance : MeasurableSpace unitInterval)]
        (fun q : (Ω × ℝ≥0∞) × unitInterval ↦ q.2) := measurable_snd
    exact @Measurable.prodMk ((Ω × ℝ≥0∞) × unitInterval) mTriple
      unitInterval Ω (inferInstance : MeasurableSpace unitInterval) 𝓖
      (fun q : (Ω × ℝ≥0∞) × unitInterval ↦ q.2)
      (fun q : (Ω × ℝ≥0∞) × unitInterval ↦ q.1.1) hq2 hq11G
  have hjoint :
      @Measure.map Ω' (unitInterval × Ω) mΩ' mSwap
        (fun ω' ↦ (σ ω', πG ω')) P' =
      @Measure.map (Ω × unitInterval) (unitInterval × Ω)
        (@Prod.instMeasurableSpace Ω unitInterval m inferInstance) mSwap
        (fun p : Ω × unitInterval ↦ (p.2, p.1)) P₀ := by
    have h := (hσident.comp hprojInd).map_eq
    simpa [Function.comp_def, f, g, πG] using h
  have hprodInd :
      @Measure.map Ω' (unitInterval × Ω) mΩ' mSwap
        (fun ω' ↦ (σ ω', πG ω')) P' =
      @Measure.prod unitInterval Ω inferInstance 𝓖 (volume : Measure unitInterval) P𝓖 :=
    hjoint.trans hmodelInd
  have hind_fun : @IndepFun Ω' unitInterval Ω mΩ' inferInstance 𝓖 σ πG P' := by
    rw [@indepFun_iff_map_prod_eq_prod_map_map Ω' unitInterval Ω mΩ' P' σ πG
      (inferInstance : MeasurableSpace unitInterval) 𝓖 (inferInstance : IsFiniteMeasure P')
      (hσ.aemeasurable : @AEMeasurable Ω' unitInterval inferInstance mΩ' σ P')
      (@Measurable.aemeasurable Ω' Ω mΩ' 𝓖 πG P' hπG)]
    rw [hprodInd, hσlaw, hπGlaw]
  have hind : Indep (MeasurableSpace.comap σ inferInstance) (𝓖.comap π) P' := by
    have h := (@IndepFun_iff_Indep Ω' unitInterval Ω mΩ' inferInstance 𝓖 σ πG P').1 hind_fun
    simpa [πG] using h
  let projEq : (Ω × ℝ≥0∞) × unitInterval → (ℝ≥0∞ × ℝ≥0∞) × unitInterval :=
    fun q ↦ ((q.1.2, Y q.1.1), q.2)
  have hprojEq : Measurable[mTriple] projEq := by
    have hfirst : Measurable[mTriple] (fun q : (Ω × ℝ≥0∞) × unitInterval ↦ q.1.2) :=
      measurable_snd.comp measurable_fst
    have hsecond : Measurable[mTriple] (fun q : (Ω × ℝ≥0∞) × unitInterval ↦ Y q.1.1) :=
      hY.comp hq11G
    have hpair : Measurable[mTriple]
        (fun q : (Ω × ℝ≥0∞) × unitInterval ↦ (q.1.2, Y q.1.1)) :=
      Measurable.prodMk hfirst hsecond
    exact Measurable.prodMk hpair measurable_snd
  let Q : Set ((ℝ≥0∞ × ℝ≥0∞) × unitInterval) :=
    {q | ENNReal.ofReal (q.2 : ℝ) * q.1.1 = q.1.2}
  have hQ : MeasurableSet Q := by
    have hσq : Measurable
        (fun q : (ℝ≥0∞ × ℝ≥0∞) × unitInterval ↦ ENNReal.ofReal (q.2 : ℝ)) :=
      (measurable_subtype_coe.comp measurable_snd).ennreal_ofReal
    have hMq : Measurable (fun q : (ℝ≥0∞ × ℝ≥0∞) × unitInterval ↦ q.1.1) :=
      measurable_fst.comp measurable_fst
    have hYq : Measurable (fun q : (ℝ≥0∞ × ℝ≥0∞) × unitInterval ↦ q.1.2) :=
      measurable_snd.comp measurable_fst
    exact measurableSet_eq_fun (hσq.mul hMq) hYq
  have hmodelQ : ∀ᵐ p ∂P₀,
      ((Y p.1 / ENNReal.ofReal (p.2 : ℝ), Y p.1), p.2) ∈ Q := by
    have hvol : ∀ᵐ u : unitInterval ∂volume, ENNReal.ofReal (u : ℝ) ≠ 0 := by
      rw [ae_iff]
      have hset : {u : unitInterval | ¬ ENNReal.ofReal (u : ℝ) ≠ 0} = {0} := by
        ext u
        simp [ENNReal.ofReal_eq_zero]
      rw [hset]
      exact measure_singleton (0 : unitInterval)
    have hP₀ : ∀ᵐ p ∂P₀, ENNReal.ofReal (p.2 : ℝ) ≠ 0 :=
      (measurePreserving_snd (μ := P) (ν := (volume : Measure unitInterval))).quasiMeasurePreserving.ae hvol
    filter_upwards [hP₀] with p hp
    change ENNReal.ofReal (p.2 : ℝ) * (Y p.1 / ENNReal.ofReal (p.2 : ℝ)) = Y p.1
    exact ENNReal.mul_div_cancel hp ENNReal.ofReal_ne_top
  have haeEq : ∀ᵐ ω' ∂P', ENNReal.ofReal (σ ω') * M (π ω') = Y (π ω') := by
    have h := (hσident.comp hprojEq).symm.ae_mem_snd hQ hmodelQ
    simpa [Function.comp_def, projEq, f, Q] using h
  exact ⟨Ω', mΩ', P', π, σ, hP', hπ, hsurj, hσ, ⟨hσ.aemeasurable, hσlaw⟩, hind, haeEq⟩

end Kallenberg.Internal.ErgodicTheory
