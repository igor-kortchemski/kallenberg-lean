/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.Atomless

/-! # QuantileMap

Every atomless probability measure on a standard Borel space admits a measurable cumulative
distribution map to the unit interval together with a measurable quantile inverse. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval Asymptotics

namespace Kallenberg.Internal.PointProcesses

private lemma countable_cdf_levels {ν : Measure ℝ} :
    {c : ℝ | ∃ y z : ℝ, y ≠ z ∧ cdf ν y = c ∧ cdf ν z = c}.Countable := by
  have hmono : Monotone (cdf ν) := monotone_cdf ν
  let E : Set ℝ := {c | ∃ y z : ℝ, y ≠ z ∧ cdf ν y = c ∧ cdf ν z = c}
  have hsub : E ⊆ cdf ν '' Set.range ((↑) : ℚ → ℝ) := by
    rintro c ⟨y, z, hyz, hy, hz⟩
    rcases lt_or_gt_of_ne hyz with hlt | hgt
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hFq : cdf ν (q : ℝ) = c := by
        apply le_antisymm
        · rw [← hz]
          exact hmono hq2.le
        · rw [← hy]
          exact hmono hq1.le
      exact ⟨(q : ℝ), ⟨q, rfl⟩, hFq⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
      have hFq : cdf ν (q : ℝ) = c := by
        apply le_antisymm
        · rw [← hy]
          exact hmono hq2.le
        · rw [← hz]
          exact hmono hq1.le
      exact ⟨(q : ℝ), ⟨q, rfl⟩, hFq⟩
  exact Set.Countable.mono hsub (Set.Countable.image (Set.countable_range _) (cdf ν))

/-- Every atomless probability measure on a standard Borel space admits a measurable cumulative
distribution map to the unit interval and a measurable quantile inverse. -/
lemma exists_cdfMap_and_quantile {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {m : Measure S} [IsProbabilityMeasure m] [NullSingletonClass m] :
    ∃ (g : S → I) (N : Set S) (q : I → S),
      Measurable g ∧ MeasurePreserving g m volume ∧
      MeasurableSet N ∧ m N = 0 ∧ Set.InjOn g Nᶜ ∧
      Measurable q ∧ MeasurePreserving q volume m ∧
      ∀ᵐ u ∂volume, g (q u) = u := by
  classical
  let e : S → ℝ := embeddingReal S
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal S
  let ν : Measure ℝ := m.map e
  have hνprob : IsProbabilityMeasure ν := ⟨by
    rw [Measure.map_apply he.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure ν := hνprob
  have hνns : NullSingletonClass ν :=
    nullSingletonClass_map_of_injective he.injective he.measurable
  let F := cdf ν
  have hFcont : Continuous F := continuous_cdf_of_nullSingletonClass
  let gR : S → ℝ := fun x => F (e x)
  have hgR_meas : Measurable gR := hFcont.measurable.comp he.measurable
  let g : S → I := fun x => (⟨F (e x), cdf_nonneg ν (e x), cdf_le_one ν (e x)⟩ : I)
  have hg_meas : Measurable g := hgR_meas.subtype_mk
  have hcdf_mp : MeasurePreserving (fun y : ℝ => (⟨F y, cdf_nonneg ν y, cdf_le_one ν y⟩ : I)) ν volume :=
    measurePreserving_cdfMap (ν := ν)
  have hg_mp : MeasurePreserving g m volume := by
    have hcomp := hcdf_mp.comp (show MeasurePreserving e m ν from ⟨he.measurable, rfl⟩)
    simpa [g, F, e, ν, Function.comp_def] using hcomp
  let D : Set ℝ := {c | ∃ y z : ℝ, y ≠ z ∧ F y = c ∧ F z = c}
  have hDcount : D.Countable := countable_cdf_levels (ν := ν)
  let N : Set S := gR ⁻¹' D
  have hDmeas : MeasurableSet D := hDcount.measurableSet
  have hN_meas : MeasurableSet N := hgR_meas hDmeas
  have hN0 : m N = 0 := by
    let E : Set I := {u : I | u.val ∈ D}
    have hEmeas : MeasurableSet E := measurable_subtype_coe hDmeas
    have hNpre : N = g ⁻¹' E := by
      ext x
      simp [N, E, gR, g, F]
    have hvolE : volume E = 0 := by
      rw [unitInterval.volume_apply]
      have hsub : Subtype.val '' E ⊆ D := by
        rintro c ⟨u, hu, rfl⟩
        exact hu
      exact measure_mono_null hsub (hDcount.measure_zero _)
    calc m N = m (g ⁻¹' E) := by rw [hNpre]
      _ = (m.map g) E := (Measure.map_apply hg_meas hEmeas).symm
      _ = volume E := by rw [hg_mp.map_eq]
      _ = 0 := hvolE
  have hInj : Set.InjOn g Nᶜ := by
    intro x hx y hy hxy
    by_contra hne
    have hc : F (e x) = F (e y) := congrArg Subtype.val hxy
    have hex : e x ≠ e y := fun h => hne (he.injective h)
    have hmem : gR x ∈ D := ⟨e x, e y, hex, rfl, hc.symm⟩
    exact hx hmem
  have hg_image_measure (B : Set S) (hB : MeasurableSet B) (hBN : B ⊆ Nᶜ) :
      volume (g '' B) = m B := by
    let E : Set {x : S // x ∉ N} := {x | x.1 ∈ B}
    have hE : MeasurableSet E := measurable_subtype_coe hB
    have : StandardBorelSpace {x : S // x ∉ N} := hN_meas.compl.standardBorel
    let gs0 : {x : S // x ∉ N} → I := fun x => g x.1
    have hgs0_meas : Measurable gs0 := hg_meas.comp measurable_subtype_coe
    have hgs0_inj : Function.Injective gs0 := by
      intro x y hxy
      exact Subtype.ext (hInj x.2 y.2 hxy)
    have hgs0_emb : MeasurableEmbedding gs0 := hgs0_meas.measurableEmbedding hgs0_inj
    have himg_eq : g '' B = gs0 '' E := by
      ext u
      constructor
      · rintro ⟨x, hxB, rfl⟩
        exact ⟨⟨x, hBN hxB⟩, hxB, rfl⟩
      · rintro ⟨x, hxE, rfl⟩
        exact ⟨x.1, hxE, rfl⟩
    have h_img_meas : MeasurableSet (g '' B) := by
      rw [himg_eq]
      exact hgs0_emb.measurableSet_image' hE
    have hpre_Nc : g ⁻¹' (g '' B) ∩ Nᶜ = B := by
      ext x
      constructor
      · rintro ⟨hxpre, hxNc⟩
        obtain ⟨y, hyB, hxy⟩ := hxpre
        have hyNc : y ∈ Nᶜ := hBN hyB
        have hyx : y = x := hInj hyNc hxNc hxy
        rwa [← hyx]
      · intro hxB
        exact ⟨⟨x, hxB, rfl⟩, hBN hxB⟩
    have hsplit : g ⁻¹' (g '' B) = (g ⁻¹' (g '' B) ∩ N) ∪ B := by
      ext x
      constructor
      · intro hx
        by_cases hxN : x ∈ N
        · exact Or.inl ⟨hx, hxN⟩
        · exact Or.inr ((Set.ext_iff.mp hpre_Nc x).mp ⟨hx, hxN⟩)
      · rintro (⟨hx, _⟩ | hxB)
        · exact hx
        · exact ⟨x, hxB, rfl⟩
    have hdisj : Disjoint (g ⁻¹' (g '' B) ∩ N) B := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hBN hx2 hx1.2
    calc volume (g '' B) = (m.map g) (g '' B) := by rw [hg_mp.map_eq]
      _ = m (g ⁻¹' (g '' B)) := Measure.map_apply hg_meas h_img_meas
      _ = m ((g ⁻¹' (g '' B) ∩ N) ∪ B) := by rw [← hsplit]
      _ = m (g ⁻¹' (g '' B) ∩ N) + m B :=
        measure_union hdisj hB
      _ = 0 + m B := by
        rw [measure_mono_null (Set.inter_subset_right) hN0]
      _ = m B := zero_add _
  let Nc := {x : S // x ∉ N}
  have hNc_nonempty : Nonempty Nc := by
    by_contra h
    have hNuniv : N = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      exact h ⟨⟨x, hx⟩⟩
    have h1 : m Set.univ = 0 := by rw [← hNuniv, hN0]
    rw [measure_univ] at h1
    exact one_ne_zero h1
  let _ : Nonempty Nc := hNc_nonempty
  have : StandardBorelSpace Nc := hN_meas.compl.standardBorel
  let gs : Nc → I := fun x => g x.1
  have hgs_meas : Measurable gs := hg_meas.comp measurable_subtype_coe
  have hgs_inj : Function.Injective gs := by
    intro x y hxy
    exact Subtype.ext (hInj x.2 y.2 hxy)
  have hgs_emb : MeasurableEmbedding gs := hgs_meas.measurableEmbedding hgs_inj
  let q : I → S := fun u => (hgs_emb.invFun u).1
  have hq_meas : Measurable q := measurable_subtype_coe.comp hgs_emb.measurable_invFun
  have hrange_vol : volume (Set.range gs) = 1 := by
    have hrange_eq : Set.range gs = g '' Nᶜ := by
      ext u
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [hrange_eq, hg_image_measure Nᶜ hN_meas.compl (fun x hx => hx)]
    rw [measure_compl hN_meas (measure_ne_top m N), hN0, measure_univ]
    simp
  have hrange_meas : MeasurableSet (Set.range gs) := hgs_emb.measurableSet_range
  have hcomp_zero : volume (Set.range gs)ᶜ = 0 := by
    rw [measure_compl hrange_meas (measure_ne_top volume _), hrange_vol]
    simp
  have hq_mp : MeasurePreserving q volume m := by
    refine ⟨hq_meas, ?_⟩
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hq_meas hA]
    let E_A : Set Nc := {x : Nc | x.1 ∈ A}
    have hEA : MeasurableSet E_A := measurable_subtype_coe hA
    have him_eq : q ⁻¹' A ∩ Set.range gs = gs '' E_A := by
      ext u
      constructor
      · rintro ⟨huA, ⟨x, rfl⟩⟩
        have hinv : hgs_emb.invFun (gs x) = x := hgs_emb.leftInverse_invFun x
        refine ⟨x, ?_, rfl⟩
        simpa [E_A, q, hinv] using huA
      · rintro ⟨x, hxA, rfl⟩
        constructor
        · simpa [E_A, q, hgs_emb.leftInverse_invFun x] using hxA
        · exact ⟨x, rfl⟩
    have hdiff_zero : volume (q ⁻¹' A \ Set.range gs) = 0 :=
      measure_mono_null (fun u hu => hu.2) hcomp_zero
    have hsplit : q ⁻¹' A = (q ⁻¹' A ∩ Set.range gs) ∪ (q ⁻¹' A \ Set.range gs) := by
      ext u
      constructor
      · intro hu
        by_cases h : u ∈ Set.range gs
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hq_pre_meas : MeasurableSet (q ⁻¹' A) := hq_meas hA
    calc volume (q ⁻¹' A) = volume ((q ⁻¹' A ∩ Set.range gs) ∪ (q ⁻¹' A \ Set.range gs)) := by
          rw [← hsplit]
      _ = volume (q ⁻¹' A ∩ Set.range gs) + volume (q ⁻¹' A \ Set.range gs) :=
          measure_union (by rw [Set.disjoint_left]; intro u hu1 hu2; exact hu2.2 hu1.2) (hq_pre_meas.diff hrange_meas)
      _ = volume (gs '' E_A) + 0 := by rw [him_eq, hdiff_zero]
      _ = volume (gs '' E_A) := add_zero _
      _ = m A := by
          have hgs_image : gs '' E_A = g '' (A ∩ Nᶜ) := by
            ext u
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact ⟨x.1, ⟨hx, x.2⟩, rfl⟩
            · rintro ⟨x, hx, rfl⟩
              exact ⟨⟨x, hx.2⟩, hx.1, rfl⟩
          rw [hgs_image, hg_image_measure (A ∩ Nᶜ) (hA.inter hN_meas.compl) Set.inter_subset_right]
          symm
          have hAeq : A = (A ∩ N) ∪ (A ∩ Nᶜ) := by
            ext x
            by_cases hx : x ∈ N <;> simp
          have hdisj : Disjoint (A ∩ N) (A ∩ Nᶜ) := by
            rw [Set.disjoint_left]
            intro x hx1 hx2
            exact hx2.2 hx1.2
          calc m A = m ((A ∩ N) ∪ (A ∩ Nᶜ)) := by rw [← hAeq]
            _ = m (A ∩ N) + m (A ∩ Nᶜ) :=
                measure_union hdisj (hA.inter hN_meas.compl)
            _ = 0 + m (A ∩ Nᶜ) := by
                rw [measure_mono_null (Set.inter_subset_right) hN0]
            _ = m (A ∩ Nᶜ) := zero_add _
  have hgq : ∀ᵐ u ∂volume, g (q u) = u := by
    have hae : ∀ᵐ u ∂volume, u ∈ Set.range gs := by
      rw [ae_iff]
      have hset : {u : I | ¬ u ∈ Set.range gs} = (Set.range gs)ᶜ := by
        ext u
        simp
      rw [hset]
      exact hcomp_zero
    filter_upwards [hae] with u hu
    obtain ⟨x, rfl⟩ := hu
    have hinv : hgs_emb.invFun (gs x) = x := hgs_emb.leftInverse_invFun x
    simp [q, gs, hinv]
  exact ⟨g, N, q, hg_meas, hg_mp, hN_meas, hN0, hInj, hq_meas, hq_mp, hgq⟩

end Kallenberg.Internal.PointProcesses
