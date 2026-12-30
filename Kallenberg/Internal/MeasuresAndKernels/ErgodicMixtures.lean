/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.OrbitMeasures

/-! # Auxiliary results: Ergodic and extreme mixtures for all mixing measures

Lemmas for the proofs of the statements of `Kallenberg.Invariance.ErgodicMixtures`. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace Kallenberg.Internal.MeasuresAndKernels

/-- A nonzero measure for which every measurable set or its complement is null, on a space with a
countable separating family of measurable sets, is an (possibly infinite) multiple of a Dirac
mass. -/
private theorem exists_eq_smul_dirac_of_null_or_null_compl_ennreal {X : Type*} [MeasurableSpace X]
    {𝓔 : Set (Set X)} (h𝓔c : 𝓔.Countable) (h𝓔m : ∀ E ∈ 𝓔, MeasurableSet E)
    (hsep : ∀ x y : X, (∀ E ∈ 𝓔, x ∈ E ↔ y ∈ E) → x = y)
    (μ : Measure X) (hμ : μ ≠ 0)
    (h01 : ∀ M, MeasurableSet M → μ M = 0 ∨ μ Mᶜ = 0) :
    ∃ m : X, μ = (μ univ) • Measure.dirac m := by
  classical
  have huniv_pos : 0 < μ univ := Measure.measure_univ_pos.2 hμ
  let T : Set X → Set X := fun E ↦ if μ Eᶜ = 0 then E else Eᶜ
  have hTnull : ∀ E ∈ 𝓔, μ (T E)ᶜ = 0 := by
    intro E hE
    by_cases h : μ Eᶜ = 0
    · simp [T, h]
    · simpa [T, h] using (h01 E (h𝓔m E hE)).resolve_right h
  let D := ⋂ E ∈ 𝓔, T E
  have hDc : μ Dᶜ = 0 := by
    simp only [D, compl_iInter]
    exact (measure_biUnion_null_iff h𝓔c).2 hTnull
  have hDne : D.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    rw [hcon, compl_empty] at hDc
    exact huniv_pos.ne' hDc
  obtain ⟨m, hm⟩ := hDne
  have hDsub : ∀ y ∈ D, y = m := by
    intro y hy
    refine hsep y m fun E hE ↦ ?_
    have hy' := mem_iInter₂.1 hy E hE
    have hm' := mem_iInter₂.1 hm E hE
    by_cases h : μ Eᶜ = 0
    · simp [T, h] at hy' hm'
      exact ⟨fun _ ↦ hm', fun _ ↦ hy'⟩
    · simp [T, h] at hy' hm'
      exact ⟨fun h' ↦ absurd h' hy', fun h' ↦ absurd h' hm'⟩
  refine ⟨m, ?_⟩
  ext A hA
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases hmA : m ∈ A
  · rw [indicator_of_mem hmA, Pi.one_apply, mul_one]
    have hsub : Aᶜ ⊆ Dᶜ := by
      intro y hy hyD
      apply hy
      rw [hDsub y hyD]
      exact hmA
    have hAc : μ Aᶜ = 0 := measure_mono_null hsub hDc
    rw [← measure_add_measure_compl hA, hAc, add_zero]
  · rw [indicator_of_notMem hmA, mul_zero]
    have hsub : A ⊆ Dᶜ := by
      intro y hy hyD
      apply hmA
      rw [← hDsub y hyD]
      exact hy
    exact measure_mono_null hsub hDc

/-- An extended multiple of an orbit measure is ergodic. -/
private theorem isErgodicOnInvariantSets_smul_orbit {G S : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
    {lam : Measure G} [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam] {g : S → ℝ≥0}
    (hg : lam.IsNormalizing g) (m : OrbitMeasureRange lam g) (c : ℝ≥0∞) :
    (c • (m : Measure S)).IsErgodicOnInvariantSets G := by
  obtain ⟨_, s, rfl⟩ := m
  intro I hI hinv
  rcases Kallenberg.Internal.Measure.orbitKernel_null_or_null_compl lam hg hI hinv s with h | h
  · left
    change (c • lam.orbitKernel g s) I = 0
    rw [Measure.smul_apply, h, smul_zero]
  · right
    change (c • lam.orbitKernel g s) Iᶜ = 0
    rw [Measure.smul_apply, h, smul_zero]

/-- [kallenberg2021], Theorem 3.12 (iv), for ergodic measures and every mixing measure `μ`: the
mixture of the orbit measures by `μ` is ergodic iff `μ` is zero, or a positive multiple of a
Dirac measure, finite or infinite. -/
theorem isErgodicOnInvariantSets_mix_iff {G S : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] [MulAction G S] [MeasurableSMul₂ G S]
    {lam : Measure G} [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam] {g : S → ℝ≥0}
    (hg : lam.IsNormalizing g) (μ : Measure (OrbitMeasureRange lam g)) :
    (mix lam g μ).IsErgodicOnInvariantSets G ↔
      μ = 0 ∨ FiniteDegenerate μ ∨ ∃ m : OrbitMeasureRange lam g, μ = (∞ : ℝ≥0∞) • dirac m := by
  constructor
  · intro herg
    by_cases hμ0 : μ = 0
    · exact Or.inl hμ0
    · obtain ⟨𝓔, h𝓔c, h𝓔m, hsep⟩ :=
        Kallenberg.Internal.Measure.exists_countable_separating_orbitRange lam hg
      obtain ⟨m, hm⟩ := exists_eq_smul_dirac_of_null_or_null_compl_ennreal h𝓔c h𝓔m hsep μ hμ0
        (fun M hM ↦ Kallenberg.Internal.Measure.null_or_null_compl_of_isErgodic lam hg μ herg hM)
      have huniv_ne : μ univ ≠ 0 := (Measure.measure_univ_pos.2 hμ0).ne'
      by_cases htop : μ univ = ∞
      · refine Or.inr (Or.inr ⟨m, ?_⟩)
        rw [hm, htop]
      · refine Or.inr (Or.inl ⟨m, (μ univ).toNNReal, ENNReal.toNNReal_pos huniv_ne htop, ?_⟩)
        have hc : ((μ univ).toNNReal : ℝ≥0) • Measure.dirac m =
            (μ univ) • Measure.dirac m := by
          rw [← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal htop]
        exact hm.trans hc.symm
  · rintro (rfl | ⟨m, c, hc, rfl⟩ | ⟨m, rfl⟩)
    · intro I _ _
      left
      simp [mix]
    · have hμ0 : c • Measure.dirac m ≠ 0 := by
        intro h0
        have h := congrArg (fun ν : Measure (OrbitMeasureRange lam g) ↦ ν univ) h0
        have h' : (c : ℝ≥0∞) = 0 := by
          simpa [Measure.smul_apply, Measure.nnreal_smul_coe_apply,
            Measure.dirac_apply' _ MeasurableSet.univ] using h
        exact (ENNReal.coe_ne_zero.2 hc.ne') h'
      exact (Kallenberg.Internal.Measure.isErgodicOnInvariantSets_bind_val_iff lam hg
        (c • Measure.dirac m) hμ0).2 ⟨m, c, hc, rfl⟩
    · have hmix : mix lam g ((∞ : ℝ≥0∞) • Measure.dirac m) = (∞ : ℝ≥0∞) • (m : Measure S) := by
        rw [mix, Measure.bind_smul (∞ : ℝ≥0∞) _ measurable_subtype_coe.aemeasurable,
          Measure.dirac_bind measurable_subtype_coe]
      rw [hmix]
      exact isErgodicOnInvariantSets_smul_orbit hg m (∞ : ℝ≥0∞)

/-- [kallenberg2021], Theorem 3.12 (iv), for extreme measures and every mixing measure `μ`: the
mixture of the orbit measures by `μ` is extreme iff `μ` is a positive finite multiple of a
Dirac measure. -/
theorem isExtremeInvariantRay_mix_iff {G S : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] [MulAction G S] [MeasurableSMul₂ G S]
    {lam : Measure G} [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam] {g : S → ℝ≥0}
    (hg : lam.IsNormalizing g) (μ : Measure (OrbitMeasureRange lam g)) :
    IsExtremeInvariantRay G (mix lam g μ) ↔ FiniteDegenerate μ := by
  constructor
  · intro hext
    obtain ⟨hν0, hext'⟩ := hext
    have hμ0 : μ ≠ 0 := by
      intro h0
      apply hν0
      simp [mix, h0]
    have h01 : ∀ M, MeasurableSet M → μ M = 0 ∨ μ Mᶜ = 0 := by
      intro M hM
      by_contra hcon
      push Not at hcon
      have hsum : μ.bind Subtype.val =
          (μ.restrict M).bind Subtype.val + (μ.restrict Mᶜ).bind Subtype.val := by
        rw [← Kallenberg.Internal.Measure.bind_add_of_measurable _ _ measurable_subtype_coe,
          Measure.restrict_add_restrict_compl hM]
      obtain ⟨c₁, c₂, h₁, -⟩ := hext' _ _
        (Kallenberg.Internal.Measure.smulInvariantMeasure_bind_val lam hg _)
        (Kallenberg.Internal.Measure.smulInvariantMeasure_bind_val lam hg _) hsum
      rw [mix, ← Measure.coe_nnreal_smul] at h₁
      have key := congrArg (fun ν : Measure S ↦
        (ν.withDensity (fun s ↦ (g s : ℝ≥0∞))).map
          (Set.rangeFactorization (lam.orbitKernel g))) h₁
      rw [Kallenberg.Internal.Measure.map_withDensity_bind_val lam hg,
        withDensity_smul_measure,
        Measure.map_smul _
          (Kallenberg.Internal.Measure.measurable_rangeFactorization_orbitKernel lam g).aemeasurable,
        Kallenberg.Internal.Measure.map_withDensity_bind_val lam hg] at key
      have e1 := congrArg (fun m : Measure _ ↦ m Mᶜ) key
      simp only [Measure.restrict_apply hM.compl, compl_inter_self, measure_empty,
        Measure.smul_apply, smul_eq_mul] at e1
      have hc₁ : (c₁ : ℝ≥0∞) = 0 := (mul_eq_zero.1 e1.symm).resolve_right hcon.2
      have e2 := congrArg (fun m : Measure _ ↦ m M) key
      simp only [Measure.restrict_apply hM, inter_self, Measure.smul_apply, smul_eq_mul,
        hc₁, zero_mul] at e2
      exact hcon.1 e2
    obtain ⟨𝓔, h𝓔c, h𝓔m, hsep⟩ :=
      Kallenberg.Internal.Measure.exists_countable_separating_orbitRange lam hg
    obtain ⟨m, hm⟩ := exists_eq_smul_dirac_of_null_or_null_compl_ennreal h𝓔c h𝓔m hsep μ hμ0 h01
    have huniv_ne : μ univ ≠ 0 := (Measure.measure_univ_pos.2 hμ0).ne'
    by_cases htop : μ univ = ∞
    · exfalso
      have hμeq : μ = (∞ : ℝ≥0∞) • Measure.dirac m := by rw [hm, htop]
      have hmix : mix lam g μ = (∞ : ℝ≥0∞) • (m : Measure S) := by
        rw [hμeq, mix, Measure.bind_smul (∞ : ℝ≥0∞) _ measurable_subtype_coe.aemeasurable,
          Measure.dirac_bind measurable_subtype_coe]
      have hinv₁ : SMulInvariantMeasure G S (m : Measure S) := by
        have := Kallenberg.Internal.Measure.smulInvariantMeasure_bind_val lam hg (Measure.dirac m)
        rwa [Measure.dirac_bind measurable_subtype_coe] at this
      have hinv₂ : SMulInvariantMeasure G S ((∞ : ℝ≥0∞) • (m : Measure S)) := by
        have := Kallenberg.Internal.Measure.smulInvariantMeasure_bind_val lam hg
          ((∞ : ℝ≥0∞) • Measure.dirac m)
        rwa [Measure.bind_smul (∞ : ℝ≥0∞) _ measurable_subtype_coe.aemeasurable,
          Measure.dirac_bind measurable_subtype_coe] at this
      have hsum : mix lam g μ = (m : Measure S) + (∞ : ℝ≥0∞) • (m : Measure S) := by
        rw [hmix]
        simpa using add_smul (1 : ℝ≥0∞) ∞ (m : Measure S)
      obtain ⟨c₁, -, h₁, -⟩ := hext' _ _ hinv₁ hinv₂ hsum
      have hlint := congrArg (fun ν : Measure S ↦ ∫⁻ y, (g y : ℝ≥0∞) ∂ν) h₁
      rw [Kallenberg.Internal.Measure.lintegral_coe_orbitRange lam hg m, hmix,
        lintegral_smul_measure, lintegral_smul_measure,
        Kallenberg.Internal.Measure.lintegral_coe_orbitRange lam hg m] at hlint
      have hlint' : (1 : ℝ≥0∞) = (c₁ : ℝ≥0∞) * ∞ := by
        have h2 : (∞ : ℝ≥0∞) • (1 : ℝ≥0∞) = ∞ := by
          rw [smul_eq_mul, mul_one]
        rw [h2] at hlint
        exact hlint
      have hc0 : (c₁ : ℝ≥0∞) = 0 := by
        by_contra hcne
        rw [ENNReal.mul_top hcne] at hlint'
        exact ENNReal.one_ne_top hlint'
      rw [hc0, zero_mul] at hlint'
      exact one_ne_zero hlint'
    · refine ⟨m, (μ univ).toNNReal, ENNReal.toNNReal_pos huniv_ne htop, ?_⟩
      have hc : ((μ univ).toNNReal : ℝ≥0) • Measure.dirac m =
          (μ univ) • Measure.dirac m := by
        rw [← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal htop]
      exact hm.trans hc.symm
  · rintro ⟨m, c, hc, rfl⟩
    have hμ0 : c • Measure.dirac m ≠ 0 := by
      intro h0
      have h := congrArg (fun ν : Measure (OrbitMeasureRange lam g) ↦ ν univ) h0
      have h' : (c : ℝ≥0∞) = 0 := by
        simpa [Measure.smul_apply, Measure.nnreal_smul_coe_apply,
          Measure.dirac_apply' _ MeasurableSet.univ] using h
      exact (ENNReal.coe_ne_zero.2 hc.ne') h'
    exact (Kallenberg.Internal.Measure.isExtremeRay_bind_val_iff lam hg
      (c • Measure.dirac m) hμ0).2 ⟨m, c, hc, rfl⟩

end Kallenberg.Internal.MeasuresAndKernels
