/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Groups
public import Kallenberg.Kernel.Disintegration
public import Kallenberg.Measure.Localized

/-! # Auxiliary results for `Kallenberg.Invariance.OrbitMeasures` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Kallenberg.Internal.Measure

section General

/-- A countably generated measurable space has a countable generating π-system: the finite
intersections of a countable generating family. -/
theorem exists_countable_isPiSystem_generateFrom (X : Type*) [m : MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] :
    ∃ P : Set (Set X), P.Countable ∧ IsPiSystem P ∧ m = MeasurableSpace.generateFrom P := by
  set C := MeasurableSpace.countableGeneratingSet X with hC
  have : Countable C := MeasurableSpace.countable_countableGeneratingSet.to_subtype
  have hCm : ∀ c ∈ C, MeasurableSet c := by
    intro c hc
    have h : MeasurableSet[MeasurableSpace.generateFrom C] c :=
      MeasurableSpace.measurableSet_generateFrom hc
    rwa [hC, MeasurableSpace.generateFrom_countableGeneratingSet] at h
  refine ⟨Set.range (fun t : Finset C ↦ ⋂ i ∈ t, (i : Set X)), Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    refine ⟨a ∪ b, ?_⟩
    ext x
    simp only [mem_iInter, mem_inter_iff, Finset.mem_union]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩,
      fun h i hi ↦ hi.elim (h.1 i) (h.2 i)⟩
  · apply le_antisymm
    · calc m = MeasurableSpace.generateFrom C :=
            (MeasurableSpace.generateFrom_countableGeneratingSet (α := X)).symm
        _ ≤ _ := by
            refine MeasurableSpace.generateFrom_mono ?_
            intro c hc
            exact ⟨{⟨c, hc⟩}, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨t, rfl⟩
      exact Finset.measurableSet_biInter t fun i _ ↦ hCm i i.2

/-- A nonzero σ-finite measure for which every measurable set or its complement is null, on a
space with a countable separating family of measurable sets, is a positive finite multiple of a
Dirac mass. -/
theorem exists_eq_smul_dirac_of_null_or_null_compl {X : Type*} [MeasurableSpace X]
    {𝓔 : Set (Set X)} (h𝓔c : 𝓔.Countable) (h𝓔m : ∀ E ∈ 𝓔, MeasurableSet E)
    (hsep : ∀ x y : X, (∀ E ∈ 𝓔, x ∈ E ↔ y ∈ E) → x = y)
    (μ : Measure X) [SigmaFinite μ] (hμ : μ ≠ 0)
    (h01 : ∀ M, MeasurableSet M → μ M = 0 ∨ μ Mᶜ = 0) :
    ∃ (m : X) (c : ℝ≥0), 0 < c ∧ μ = c • Measure.dirac m := by
  classical
  have huniv_pos : 0 < μ univ := Measure.measure_univ_pos.2 hμ
  obtain ⟨n, hn⟩ := (Measure.exists_measure_inter_spanningSets_pos (μ := μ) univ).2 huniv_pos
  rw [univ_inter] at hn
  have hF := measurableSet_spanningSets μ n
  have hFc : μ (spanningSets μ n)ᶜ = 0 := (h01 _ hF).resolve_left hn.ne'
  have huniv_top : μ univ ≠ ∞ := by
    rw [← measure_add_measure_compl hF, hFc, add_zero]
    exact (measure_spanningSets_lt_top μ n).ne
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
  refine ⟨m, (μ univ).toNNReal, ENNReal.toNNReal_pos huniv_pos.ne' huniv_top, ?_⟩
  ext A hA
  rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply, Measure.dirac_apply' _ hA,
    ENNReal.coe_toNNReal huniv_top]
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

/-- Pushing a sum of measures through a measurable family of measures (`bind`) is additive. -/
theorem bind_add_of_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ μ₂ : Measure X) {f : X → Measure Y} (hf : Measurable f) :
    (μ₁ + μ₂).bind f = μ₁.bind f + μ₂.bind f := by
  ext A hA
  rw [Measure.add_apply, Measure.bind_apply hA hf.aemeasurable,
    Measure.bind_apply hA hf.aemeasurable, Measure.bind_apply hA hf.aemeasurable,
    lintegral_add_measure]

/-- Mixing measures on a set of measures preserves absolute continuity. -/
theorem bind_val_absolutelyContinuous {X : Type*} [MeasurableSpace X] {R : Set (Measure X)}
    {μ₁ μ₂ : Measure R} (h : μ₁ ≪ μ₂) :
    μ₁.bind Subtype.val ≪ μ₂.bind Subtype.val := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
  have hval : Measurable fun x : R ↦ (x : Measure X) A :=
    (Measure.measurable_coe hA).comp measurable_subtype_coe
  rw [Measure.bind_apply hA measurable_subtype_coe.aemeasurable,
    lintegral_eq_zero_iff hval] at hA0 ⊢
  exact h.ae_le hA0

/-- Weighting by a positive finite density and then by its inverse gives back the measure. -/
theorem withDensity_inv_withDensity {X : Type*} [MeasurableSpace X] {h : X → ℝ≥0}
    (hm : Measurable h) (hpos : ∀ x, 0 < h x) (m : Measure X) :
    (m.withDensity fun x ↦ (h x : ℝ≥0∞)).withDensity (fun x ↦ (h x : ℝ≥0∞)⁻¹) = m := by
  have h1 : Measurable fun x ↦ (h x : ℝ≥0∞) := hm.coe_nnreal_ennreal
  have h2 : Measurable fun x ↦ (h x : ℝ≥0∞)⁻¹ := h1.inv
  have h3 : (fun x ↦ (h x : ℝ≥0∞)) * (fun x ↦ (h x : ℝ≥0∞)⁻¹) = 1 := by
    funext x
    simp only [Pi.mul_apply, Pi.one_apply]
    exact ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 (hpos x).ne') ENNReal.coe_ne_top
  rw [← withDensity_mul m h1 h2, h3, withDensity_one]

/-- A measure below a finite multiple of a Dirac mass is a finite multiple of that Dirac mass. -/
theorem eq_smul_dirac_of_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : X} {c : ℝ≥0}
    (h : μ ≤ c • Measure.dirac m) : μ = (μ univ).toNNReal • Measure.dirac m := by
  have hle : ∀ A, MeasurableSet A → μ A ≤ c * A.indicator 1 m := by
    intro A hA
    have := Measure.le_iff.1 h A hA
    rwa [Measure.smul_apply, Measure.nnreal_smul_coe_apply, Measure.dirac_apply' _ hA] at this
  have htop : μ univ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (hle univ MeasurableSet.univ)
    simp
  ext A hA
  rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply, Measure.dirac_apply' _ hA,
    ENNReal.coe_toNNReal htop]
  by_cases hmA : m ∈ A
  · rw [indicator_of_mem hmA, Pi.one_apply, mul_one]
    have hAc : μ Aᶜ = 0 := by
      have := hle Aᶜ hA.compl
      rwa [indicator_of_notMem (by simpa using hmA), mul_zero, nonpos_iff_eq_zero] at this
    rw [← measure_add_measure_compl hA, hAc, add_zero]
  · rw [indicator_of_notMem hmA, mul_zero]
    have := hle A hA
    rwa [indicator_of_notMem hmA, mul_zero, nonpos_iff_eq_zero] at this

end General

section Orbit

variable {G S : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
  (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]
  {g : S → ℝ≥0}

/-- The orbit normalizer `∫ g(r s) λ(dr)` of a normalizing function is nonzero, for a nonzero
measure `λ`; this is the denominator of the orbit measures before [kallenberg2021], Lemma 3.11. -/
theorem orbitNormalizer_ne_zero (hg : lam.IsNormalizing g) (s : S) :
    ∫⁻ r, (g (r • s) : ℝ≥0∞) ∂lam ≠ 0 := by
  have hgs : Measurable fun r : G ↦ (g (r • s) : ℝ≥0∞) :=
    (hg.measurable.comp (measurable_smul_const s)).coe_nnreal_ennreal
  intro h0
  rw [lintegral_eq_zero_iff hgs] at h0
  have hF : ∀ᵐ r ∂lam, False :=
    h0.mono fun r hr ↦ (hg.pos (r • s)).ne' (by simpa using hr)
  exact NeZero.ne lam (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hF))

/-- Moving the base point of the orbit normalizer by `r` multiplies it by the modular function
at `r`, as in the proof of [kallenberg2021], Lemma 3.11. -/
theorem orbitNormalizer_smul (hg : lam.IsNormalizing g) (r : G) (s : S) :
    ∫⁻ q, (g (q • (r • s)) : ℝ≥0∞) ∂lam =
      (lam.modularHom r : ℝ≥0∞) * ∫⁻ q, (g (q • s) : ℝ≥0∞) ∂lam := by
  have hmap : lam.map (· • (r • s)) = (lam.modularHom r : ℝ≥0∞) • lam.map (· • s) := by
    calc lam.map (· • (r • s)) = (lam.map (· * r)).map (· • s) := by
          rw [Measure.map_map (measurable_smul_const s) (measurable_mul_const r)]
          congr 1
          funext q
          simp [mul_smul]
      _ = (lam.modularHom r : ℝ≥0∞) • lam.map (· • s) := by
          rw [lam.map_mul_right_eq_modularHom_smul r, ← Measure.coe_nnreal_smul,
            Measure.map_smul _ (measurable_smul_const s).aemeasurable]
  calc ∫⁻ q, (g (q • (r • s)) : ℝ≥0∞) ∂lam
        = ∫⁻ y, (g y : ℝ≥0∞) ∂(lam.map (· • (r • s))) := by
        rw [lintegral_map hg.measurable.coe_nnreal_ennreal (measurable_smul_const _)]
    _ = _ := by
        rw [hmap, lintegral_smul_measure, smul_eq_mul,
          lintegral_map hg.measurable.coe_nnreal_ennreal (measurable_smul_const s)]

/-- Integrals against an orbit measure, written on the group: `φ_s f = λ(f ∘ π_s) / λ(g ∘ π_s)`,
the defining formula (10) before [kallenberg2021], Lemma 3.11. -/
theorem lintegral_orbitKernel_eq (hg : lam.IsNormalizing g) {f : S → ℝ≥0∞} (hf : Measurable f)
    (s : S) :
    ∫⁻ t, f t ∂(lam.orbitKernel g s) =
      (∫⁻ q, (g (q • s) : ℝ≥0∞) ∂lam)⁻¹ * ∫⁻ r, f (r • s) ∂lam := by
  rw [Measure.orbitKernel_apply lam hg, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hf (measurable_smul_const s)]

/-- The Fubini core of [kallenberg2021], Theorem 3.12 (i): an s-finite invariant measure
integrates every measurable function as the `g`-weighted mixture of the orbit measures. -/
theorem lintegral_eq_lintegral_orbitKernel (hg : lam.IsNormalizing g) (ν : Measure S)
    [SFinite ν] [SMulInvariantMeasure G S ν] {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂ν = ∫⁻ s, (g s : ℝ≥0∞) * ∫⁻ t, f t ∂(lam.orbitKernel g s) ∂ν := by
  set c : S → ℝ≥0∞ := fun s ↦ ∫⁻ q, (g (q • s) : ℝ≥0∞) ∂lam with hc_def
  have hgm : Measurable fun s ↦ (g s : ℝ≥0∞) := hg.measurable.coe_nnreal_ennreal
  have hcm : Measurable c := by
    have h : Measurable fun p : G × S ↦ (g (p.1 • p.2) : ℝ≥0∞) :=
      (hg.measurable.comp (measurable_fst.smul measurable_snd)).coe_nnreal_ennreal
    exact h.lintegral_prod_left'
  have hc0 : ∀ s, c s ≠ 0 := orbitNormalizer_ne_zero lam hg
  have hct : ∀ s, c s ≠ ∞ := fun s ↦ (hg.lintegral_lt_top s).ne
  set H : S → ℝ≥0∞ := fun s ↦ (g s : ℝ≥0∞) * (c s)⁻¹ with hH_def
  have hHm : Measurable H := hgm.mul hcm.inv
  have hΔm : Measurable fun r : G ↦ (lam.modularHom r : ℝ≥0∞) :=
    lam.measurable_modularHom.coe_nnreal_ennreal
  -- the key normalization: `∫ Δ(r) H(r s) λ(dr) = 1`
  have hkey : ∀ s, ∫⁻ r, (lam.modularHom r : ℝ≥0∞) * H (r • s) ∂lam = 1 := by
    intro s
    have hpt : ∀ r : G, (lam.modularHom r : ℝ≥0∞) * H (r • s) = (g (r • s) : ℝ≥0∞) * (c s)⁻¹ := by
      intro r
      have hΔ0 : (lam.modularHom r : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.2 (lam.modularHom_pos r).ne'
      have hΔt : (lam.modularHom r : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
      simp only [hH_def, hc_def]
      rw [orbitNormalizer_smul lam hg r s, ENNReal.mul_inv (Or.inl hΔ0) (Or.inl hΔt)]
      calc (lam.modularHom r : ℝ≥0∞) * ((g (r • s) : ℝ≥0∞) *
            ((lam.modularHom r : ℝ≥0∞)⁻¹ * (∫⁻ q, (g (q • s) : ℝ≥0∞) ∂lam)⁻¹))
          = ((lam.modularHom r : ℝ≥0∞) * (lam.modularHom r : ℝ≥0∞)⁻¹) *
            ((g (r • s) : ℝ≥0∞) * (∫⁻ q, (g (q • s) : ℝ≥0∞) ∂lam)⁻¹) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel hΔ0 hΔt, one_mul]
    simp_rw [hpt]
    have hm : Measurable fun r : G ↦ (g (r • s) : ℝ≥0∞) :=
      (hg.measurable.comp (measurable_smul_const s)).coe_nnreal_ennreal
    rw [lintegral_mul_const _ hm]
    exact ENNReal.mul_inv_cancel (hc0 s) (hct s)
  symm
  calc ∫⁻ s, (g s : ℝ≥0∞) * ∫⁻ t, f t ∂(lam.orbitKernel g s) ∂ν
      = ∫⁻ s, ∫⁻ r, H s * f (r • s) ∂lam ∂ν := by
        refine lintegral_congr fun s ↦ ?_
        have hHt : H s ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.2 (hc0 s))
        rw [lintegral_orbitKernel_eq lam hg hf s, lintegral_const_mul' _ _ hHt]
        simp only [hH_def, hc_def]
        ring
    _ = ∫⁻ r, ∫⁻ s, H s * f (r • s) ∂ν ∂lam := by
        refine lintegral_lintegral_swap ?_
        exact ((hHm.comp measurable_fst).mul
          (hf.comp (measurable_snd.smul measurable_fst))).aemeasurable
    _ = ∫⁻ r, ∫⁻ s, H s * f (r⁻¹ • s) ∂ν ∂lam.inv := by
        have h := lintegral_map_equiv (μ := lam.inv)
          (fun r ↦ ∫⁻ s, H s * f (r • s) ∂ν) (MeasurableEquiv.inv G)
        rw [show Measure.map (MeasurableEquiv.inv G) lam.inv = lam from lam.inv_inv] at h
        exact h
    _ = ∫⁻ r, (lam.modularHom r : ℝ≥0∞) * ∫⁻ s, H s * f (r⁻¹ • s) ∂ν ∂lam := by
        rw [lam.inv_eq_withDensity_modularHom,
          lintegral_withDensity_eq_lintegral_mul_non_measurable _ hΔm
            (Filter.Eventually.of_forall fun r ↦ ENNReal.coe_lt_top)]
        rfl
    _ = ∫⁻ r, (lam.modularHom r : ℝ≥0∞) * ∫⁻ s, H (r • s) * f s ∂ν ∂lam := by
        refine lintegral_congr fun r ↦ ?_
        congr 1
        conv_lhs => rw [← (measurePreserving_smul r ν).map_eq]
        rw [show (fun x : S ↦ r • x) = ⇑(MeasurableEquiv.smul r : S ≃ᵐ S) from rfl,
          lintegral_map_equiv]
        simp only [MeasurableEquiv.smul_apply, inv_smul_smul]
    _ = ∫⁻ r, ∫⁻ s, (lam.modularHom r : ℝ≥0∞) * H (r • s) * f s ∂ν ∂lam := by
        refine lintegral_congr fun r ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        simp only [mul_assoc]
    _ = ∫⁻ s, ∫⁻ r, (lam.modularHom r : ℝ≥0∞) * H (r • s) * f s ∂lam ∂ν := by
        refine lintegral_lintegral_swap ?_
        exact (((hΔm.comp measurable_fst).mul (hHm.comp (measurable_fst.smul measurable_snd))).mul
          (hf.comp measurable_snd)).aemeasurable
    _ = ∫⁻ s, f s ∂ν := by
        refine lintegral_congr fun s ↦ ?_
        have hm : Measurable fun r : G ↦ (lam.modularHom r : ℝ≥0∞) * H (r • s) :=
          hΔm.mul (hHm.comp (measurable_smul_const s))
        rw [lintegral_mul_const _ hm, hkey s, one_mul]

/-- [kallenberg2021], Theorem 3.12 (i), measure form: an s-finite invariant measure is the join
of its `g`-weighted pushforward along the orbit kernel. -/
theorem eq_join_map_orbitKernel (hg : lam.IsNormalizing g) (ν : Measure S) [SFinite ν]
    [SMulInvariantMeasure G S ν] :
    ν = ((ν.withDensity (fun s ↦ (g s : ℝ≥0∞))).map (lam.orbitKernel g)).join := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hgm : Measurable fun s ↦ (g s : ℝ≥0∞) := hg.measurable.coe_nnreal_ennreal
  have hF : Measurable fun m : Measure S ↦ ∫⁻ t, f t ∂m := Measure.measurable_lintegral hf
  have hφf : Measurable fun s ↦ ∫⁻ t, f t ∂(lam.orbitKernel g s) :=
    hF.comp (lam.orbitKernel g).measurable
  rw [Measure.lintegral_join hf.aemeasurable, lintegral_map hF (lam.orbitKernel g).measurable,
    lintegral_withDensity_eq_lintegral_mul _ hgm hφf]
  exact lintegral_eq_lintegral_orbitKernel lam hg ν hf

/-- The orbit index `s ↦ φ_s`, valued in the range of the orbit kernel, is measurable. -/
theorem measurable_rangeFactorization_orbitKernel (g : S → ℝ≥0) :
    Measurable (Set.rangeFactorization (lam.orbitKernel g)) :=
  (lam.orbitKernel g).measurable.subtype_mk

/-- Every point of the orbit-measure range integrates the normalizing function to one. -/
theorem lintegral_coe_orbitRange (hg : lam.IsNormalizing g)
    (x : Set.range (lam.orbitKernel g)) :
    ∫⁻ y, (g y : ℝ≥0∞) ∂(x : Measure S) = 1 := by
  obtain ⟨_, s, rfl⟩ := x
  exact Measure.lintegral_orbitKernel lam hg s

/-- Every point of the orbit-measure range is a nonzero measure. -/
theorem coe_orbitRange_ne_zero (hg : lam.IsNormalizing g) (x : Set.range (lam.orbitKernel g)) :
    (x : Measure S) ≠ 0 := by
  intro h
  have h1 := lintegral_coe_orbitRange lam hg x
  rw [h, lintegral_zero_measure] at h1
  exact zero_ne_one h1

/-- The orbit index is constant along orbits ([kallenberg2021], Lemma 3.11 (ii)). -/
theorem rangeFactorization_orbitKernel_smul (hg : lam.IsNormalizing g) (r : G) (s : S) :
    Set.rangeFactorization (lam.orbitKernel g) (r • s) =
      Set.rangeFactorization (lam.orbitKernel g) s :=
  Subtype.ext ((MeasureTheory.Measure.IsNormalizing.orbitKernel_spec lam hg).2.2.2 r s)

/-- Preimages under the orbit index are invariant sets. -/
theorem smul_mem_preimage_rangeFactorization_iff (hg : lam.IsNormalizing g)
    (M : Set (Set.range (lam.orbitKernel g))) (r : G) (s : S) :
    r • s ∈ Set.rangeFactorization (lam.orbitKernel g) ⁻¹' M ↔
      s ∈ Set.rangeFactorization (lam.orbitKernel g) ⁻¹' M := by
  simp only [mem_preimage, rangeFactorization_orbitKernel_smul lam hg]

/-- Integrating an indicator of an invariant set against an orbit measure: the orbit measure
`φ_s` lives on the orbit of `s`, which lies inside or outside the invariant set. -/
theorem lintegral_orbitKernel_indicator (hg : lam.IsNormalizing g) {A : Set S}
    (hA : MeasurableSet A) (hinv : ∀ (r : G) (s : S), r • s ∈ A ↔ s ∈ A) {f : S → ℝ≥0∞}
    (hf : Measurable f) (s : S) :
    ∫⁻ y, A.indicator f y ∂(lam.orbitKernel g s) =
      A.indicator (fun s ↦ ∫⁻ y, f y ∂(lam.orbitKernel g s)) s := by
  rw [lintegral_orbitKernel_eq lam hg (hf.indicator hA)]
  by_cases hs : s ∈ A
  · rw [indicator_of_mem hs, lintegral_orbitKernel_eq lam hg hf]
    congr 1
    refine lintegral_congr fun r ↦ ?_
    rw [indicator_of_mem ((hinv r s).2 hs)]
  · rw [indicator_of_notMem hs]
    have h0 : ∀ r : G, A.indicator f (r • s) = 0 :=
      fun r ↦ indicator_of_notMem (fun h ↦ hs ((hinv r s).1 h)) f
    simp only [h0, lintegral_zero, mul_zero]

/-- The `g`-weighted mass that a mixture of orbit measures gives to the preimage of a set of
orbit measures is the mixing mass of that set ([kallenberg2021], Theorem 3.12, proof of (ii)). -/
theorem setLIntegral_bind_val (hg : lam.IsNormalizing g)
    (μ : Measure (Set.range (lam.orbitKernel g))) {M : Set (Set.range (lam.orbitKernel g))}
    (hM : MeasurableSet M) :
    ∫⁻ s in Set.rangeFactorization (lam.orbitKernel g) ⁻¹' M, (g s : ℝ≥0∞)
      ∂(μ.bind Subtype.val) = μ M := by
  have hι := measurable_rangeFactorization_orbitKernel lam g
  have hgm : Measurable fun s ↦ (g s : ℝ≥0∞) := hg.measurable.coe_nnreal_ennreal
  have hA : MeasurableSet (Set.rangeFactorization (lam.orbitKernel g) ⁻¹' M) := hι hM
  rw [← lintegral_indicator hA,
    Measure.lintegral_bind measurable_subtype_coe.aemeasurable (hgm.indicator hA).aemeasurable,
    ← lintegral_indicator_one hM]
  refine lintegral_congr fun x ↦ ?_
  obtain ⟨_, s, rfl⟩ := x
  change ∫⁻ y, (Set.rangeFactorization (lam.orbitKernel g) ⁻¹' M).indicator
      (fun s ↦ (g s : ℝ≥0∞)) y ∂(lam.orbitKernel g s) =
    M.indicator 1 (Set.rangeFactorization (lam.orbitKernel g) s)
  rw [lintegral_orbitKernel_indicator lam hg hA
    (smul_mem_preimage_rangeFactorization_iff lam hg M) hgm s]
  by_cases hs : Set.rangeFactorization (lam.orbitKernel g) s ∈ M
  · rw [indicator_of_mem (show s ∈ Set.rangeFactorization (lam.orbitKernel g) ⁻¹' M from hs),
      indicator_of_mem hs, Pi.one_apply]
    exact Measure.lintegral_orbitKernel lam hg s
  · rw [indicator_of_notMem (show s ∉ Set.rangeFactorization (lam.orbitKernel g) ⁻¹' M from hs),
      indicator_of_notMem hs]

/-- Unmixing a mixture of orbit measures recovers the mixing measure
([kallenberg2021], Theorem 3.12 (ii) from (i)). -/
theorem map_withDensity_bind_val (hg : lam.IsNormalizing g)
    (μ : Measure (Set.range (lam.orbitKernel g))) :
    ((μ.bind Subtype.val).withDensity (fun s ↦ (g s : ℝ≥0∞))).map
      (Set.rangeFactorization (lam.orbitKernel g)) = μ := by
  have hι := measurable_rangeFactorization_orbitKernel lam g
  ext M hM
  rw [Measure.map_apply hι hM, withDensity_apply _ (hι hM)]
  exact setLIntegral_bind_val lam hg μ hM

/-- Mixing the unmixed measure of an s-finite invariant measure gives it back
([kallenberg2021], Theorem 3.12 (i)). -/
theorem bind_val_map_withDensity (hg : lam.IsNormalizing g) (ν : Measure S) [SFinite ν]
    [SMulInvariantMeasure G S ν] :
    ((ν.withDensity (fun s ↦ (g s : ℝ≥0∞))).map
      (Set.rangeFactorization (lam.orbitKernel g))).bind Subtype.val = ν := by
  have hι := measurable_rangeFactorization_orbitKernel lam g
  rw [Measure.bind, Measure.map_map measurable_subtype_coe hι]
  exact (eq_join_map_orbitKernel lam hg ν).symm

/-- Mixtures of orbit measures are invariant ([kallenberg2021], Lemma 3.11 (ii)). -/
theorem smulInvariantMeasure_bind_val (hg : lam.IsNormalizing g)
    (μ : Measure (Set.range (lam.orbitKernel g))) :
    SMulInvariantMeasure G S (μ.bind Subtype.val) := by
  refine ⟨fun r A hA ↦ ?_⟩
  have hA' : MeasurableSet ((fun x : S ↦ r • x) ⁻¹' A) := measurable_const_smul r hA
  rw [Measure.bind_apply hA' measurable_subtype_coe.aemeasurable,
    Measure.bind_apply hA measurable_subtype_coe.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  obtain ⟨_, s, rfl⟩ := x
  change (lam.orbitKernel g s) ((fun x : S ↦ r • x) ⁻¹' A) = (lam.orbitKernel g s) A
  rw [← Measure.map_apply (measurable_const_smul r) hA,
    (MeasureTheory.Measure.IsNormalizing.orbitKernel_spec lam hg).2.2.1 r s]

/-- Mixtures of orbit measures by s-finite mixing measures are s-finite: weighting by `g` turns
the orbit measures into probabilities. -/
theorem sFinite_bind_val (hg : lam.IsNormalizing g)
    (μ : Measure (Set.range (lam.orbitKernel g))) [SFinite μ] :
    SFinite (μ.bind Subtype.val) := by
  have hgm : Measurable fun s ↦ (g s : ℝ≥0∞) := hg.measurable.coe_nnreal_ennreal
  let κ : Kernel (Set.range (lam.orbitKernel g)) S :=
    { toFun := fun x : Set.range (lam.orbitKernel g) ↦
        (x : Measure S).withDensity (fun s ↦ (g s : ℝ≥0∞))
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
        have h : (fun x : Set.range (lam.orbitKernel g) ↦
            ((x : Measure S).withDensity (fun s ↦ (g s : ℝ≥0∞))) A) =
            fun x : Set.range (lam.orbitKernel g) ↦
              ∫⁻ y, A.indicator (fun s ↦ (g s : ℝ≥0∞)) y ∂(x : Measure S) := by
          funext x
          rw [withDensity_apply _ hA, lintegral_indicator hA]
        rw [h]
        exact (Measure.measurable_lintegral (hgm.indicator hA)).comp (f := Subtype.val)
          measurable_subtype_coe }
  have : IsMarkovKernel κ := ⟨fun x ↦ ⟨by
    change ((x : Measure S).withDensity (fun s ↦ (g s : ℝ≥0∞))) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_coe_orbitRange lam hg x⟩⟩
  have hginv : Measurable fun s ↦ (g s : ℝ≥0∞)⁻¹ := hgm.inv
  have heq : μ.bind Subtype.val = (μ.bind κ).withDensity (fun s ↦ (g s : ℝ≥0∞)⁻¹) := by
    ext A hA
    rw [Measure.bind_apply hA measurable_subtype_coe.aemeasurable, withDensity_apply _ hA,
      ← lintegral_indicator hA, Measure.lintegral_bind κ.measurable.aemeasurable
        (hginv.indicator hA).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    change (x : Measure S) A = ∫⁻ y, A.indicator (fun s ↦ (g s : ℝ≥0∞)⁻¹) y
      ∂((x : Measure S).withDensity (fun s ↦ (g s : ℝ≥0∞)))
    rw [lintegral_withDensity_eq_lintegral_mul _ hgm (hginv.indicator hA),
      ← lintegral_indicator_one hA]
    refine lintegral_congr fun y ↦ ?_
    simp only [Pi.mul_apply]
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem hy, Pi.one_apply]
      exact (ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 (hg.pos y).ne')
        ENNReal.coe_ne_top).symm
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  rw [heq]
  infer_instance

/-- A mixing measure on the orbit-measure range and its mixture are simultaneously σ-finite
([kallenberg2021], Theorem 3.12 (iii)). -/
theorem sigmaFinite_iff_sigmaFinite_bind_val (hg : lam.IsNormalizing g)
    (μ : Measure (Set.range (lam.orbitKernel g))) :
    SigmaFinite μ ↔ SigmaFinite (μ.bind Subtype.val) := by
  have hι := measurable_rangeFactorization_orbitKernel lam g
  have hgm : Measurable fun s ↦ (g s : ℝ≥0∞) := hg.measurable.coe_nnreal_ennreal
  constructor
  · intro hμ
    let B : ℕ × ℕ → Set S := fun p ↦ {s | ((p.2 : ℝ≥0∞) + 1)⁻¹ ≤ (g s : ℝ≥0∞)} ∩
      Set.rangeFactorization (lam.orbitKernel g) ⁻¹' spanningSets μ p.1
    refine Measure.sigmaFinite_of_countable (S := range B) (countable_range B) ?_ ?_
    · rintro _ ⟨⟨n, k⟩, rfl⟩
      have hε0 : ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 := by simp
      have hεt : ((k : ℝ≥0∞) + 1)⁻¹ ≠ ∞ := by simp
      set A := Set.rangeFactorization (lam.orbitKernel g) ⁻¹' spanningSets μ n with hA_def
      calc (μ.bind Subtype.val) (B (n, k))
          = ((μ.bind Subtype.val).restrict A) {s | ((k : ℝ≥0∞) + 1)⁻¹ ≤ (g s : ℝ≥0∞)} := by
            rw [Measure.restrict_apply (measurableSet_le measurable_const hgm)]
        _ ≤ (∫⁻ s in A, (g s : ℝ≥0∞) ∂(μ.bind Subtype.val)) / ((k : ℝ≥0∞) + 1)⁻¹ :=
            meas_ge_le_lintegral_div hgm.aemeasurable hε0 hεt
        _ < ∞ := by
            rw [hA_def, setLIntegral_bind_val lam hg μ (measurableSet_spanningSets μ n)]
            exact ENNReal.div_lt_top (measure_spanningSets_lt_top μ n).ne hε0
    · rw [sUnion_range, eq_univ_iff_forall]
      intro s
      have hs : Set.rangeFactorization (lam.orbitKernel g) s ∈ ⋃ n, spanningSets μ n := by
        rw [iUnion_spanningSets]
        trivial
      obtain ⟨n, hn⟩ := mem_iUnion.1 hs
      have hy : (g s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (hg.pos s).ne'
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hy
      exact mem_iUnion.2 ⟨(n, k), (ENNReal.inv_le_inv.2 le_self_add).trans hk.le, hn⟩
  · intro hν
    have hval : ∀ A, MeasurableSet A →
        Measurable fun x : Set.range (lam.orbitKernel g) ↦ (x : Measure S) A :=
      fun A hA ↦ (Measure.measurable_coe hA).comp measurable_subtype_coe
    let M : ℕ × ℕ → Set (Set.range (lam.orbitKernel g)) := fun p ↦
      {x | ((p.2 : ℝ≥0∞) + 1)⁻¹ ≤ (x : Measure S) (spanningSets (μ.bind Subtype.val) p.1)}
    refine Measure.sigmaFinite_of_countable (S := range M) (countable_range M) ?_ ?_
    · rintro _ ⟨⟨n, k⟩, rfl⟩
      have hε0 : ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 := by simp
      have hεt : ((k : ℝ≥0∞) + 1)⁻¹ ≠ ∞ := by simp
      have hBn := measurableSet_spanningSets (μ.bind Subtype.val) n
      refine (meas_ge_le_lintegral_div (hval _ hBn).aemeasurable hε0 hεt).trans_lt ?_
      rw [← Measure.bind_apply hBn measurable_subtype_coe.aemeasurable]
      exact ENNReal.div_lt_top (measure_spanningSets_lt_top _ n).ne hε0
    · rw [sUnion_range, eq_univ_iff_forall]
      intro x
      have hpos : ∃ n, (x : Measure S) (spanningSets (μ.bind Subtype.val) n) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply coe_orbitRange_ne_zero lam hg x
        rw [← Measure.measure_univ_eq_zero, ← iUnion_spanningSets (μ.bind Subtype.val)]
        exact measure_iUnion_null hcon
      obtain ⟨n, hn⟩ := hpos
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hn
      exact mem_iUnion.2 ⟨(n, k), (ENNReal.inv_le_inv.2 le_self_add).trans hk.le⟩

/-- [kallenberg2021], Theorem 3.12 (v): an s-finite invariant measure is equivalent to a
σ-finite invariant one, obtained by mixing again with a finite measure equivalent to the
mixing measure. -/
theorem exists_sigmaFinite_invariant_equiv (hg : lam.IsNormalizing g) (ν : Measure S)
    [SFinite ν] [SMulInvariantMeasure G S ν] :
    ∃ ν' : Measure S, SigmaFinite ν' ∧ SMulInvariantMeasure G S ν' ∧ ν' ≪ ν ∧ ν ≪ ν' := by
  set μ := (ν.withDensity (fun s ↦ (g s : ℝ≥0∞))).map
    (Set.rangeFactorization (lam.orbitKernel g)) with hμ_def
  have hν : μ.bind Subtype.val = ν := bind_val_map_withDensity lam hg ν
  refine ⟨μ.toFinite.bind Subtype.val,
    (sigmaFinite_iff_sigmaFinite_bind_val lam hg _).1 inferInstance,
    smulInvariantMeasure_bind_val lam hg _, ?_, ?_⟩
  · have h := bind_val_absolutelyContinuous (toFinite_absolutelyContinuous μ)
    rwa [hν] at h
  · have h := bind_val_absolutelyContinuous (absolutelyContinuous_toFinite μ)
    rwa [hν] at h

/-- Mixing a finite multiple of a Dirac mass gives the corresponding multiple of the point. -/
theorem bind_val_smul_dirac (x : Set.range (lam.orbitKernel g)) (c : ℝ≥0) :
    (c • Measure.dirac x).bind Subtype.val = c • (x : Measure S) := by
  rw [Measure.bind_smul _ _ measurable_subtype_coe.aemeasurable,
    Measure.dirac_bind measurable_subtype_coe]

/-- Orbit measures are ergodic: an invariant measurable set or its complement is null
([kallenberg2021], Theorem 3.12, proof of (iv)). -/
theorem orbitKernel_null_or_null_compl (hg : lam.IsNormalizing g) {I : Set S}
    (hI : MeasurableSet I) (hinv : ∀ r : G, (r • ·) ⁻¹' I = I) (s : S) :
    lam.orbitKernel g s I = 0 ∨ lam.orbitKernel g s Iᶜ = 0 := by
  have hmem : ∀ r : G, r • s ∈ I ↔ s ∈ I := fun r ↦
    Iff.of_eq (congrArg (fun B : Set S ↦ s ∈ B) (hinv r))
  rw [Measure.orbitKernel_apply lam hg, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply (measurable_smul_const s) hI,
    Measure.map_apply (measurable_smul_const s) hI.compl]
  by_cases hs : s ∈ I
  · right
    have h : (· • s) ⁻¹' Iᶜ = (∅ : Set G) := by
      ext r
      simp [hmem r, hs]
    rw [h, measure_empty, smul_zero]
  · left
    have h : (· • s) ⁻¹' I = (∅ : Set G) := by
      ext r
      simp [hmem r, hs]
    rw [h, measure_empty, smul_zero]

/-- For a standard Borel (countably generated) state space, the orbit-measure range has a countable
separating family of measurable sets, built from the normalized probabilities `g · m`. Used for
[kallenberg2021], Theorem 3.12 (iv). -/
theorem exists_countable_separating_orbitRange (hg : lam.IsNormalizing g)
    [MeasurableSpace.CountablyGenerated S] :
    ∃ 𝓔 : Set (Set (Set.range (lam.orbitKernel g))), 𝓔.Countable ∧
      (∀ E ∈ 𝓔, MeasurableSet E) ∧
      ∀ x y : Set.range (lam.orbitKernel g), (∀ E ∈ 𝓔, x ∈ E ↔ y ∈ E) → x = y := by
  obtain ⟨P, hPc, hPpi, hPgen⟩ := exists_countable_isPiSystem_generateFrom S
  have hgm : Measurable fun s ↦ (g s : ℝ≥0∞) := hg.measurable.coe_nnreal_ennreal
  have hPm : ∀ B ∈ P, MeasurableSet B := fun B hB ↦ by
    rw [hPgen]
    exact MeasurableSpace.measurableSet_generateFrom hB
  let F : Set S → Set.range (lam.orbitKernel g) → ℝ≥0∞ :=
    fun B x ↦ ((x : Measure S).withDensity fun s ↦ (g s : ℝ≥0∞)) B
  have hFm : ∀ B, MeasurableSet B → Measurable (F B) := by
    intro B hB
    have h : F B = fun x : Set.range (lam.orbitKernel g) ↦
        ∫⁻ y, B.indicator (fun s ↦ (g s : ℝ≥0∞)) y ∂(x : Measure S) := by
      funext x
      simp only [F]
      rw [withDensity_apply _ hB, lintegral_indicator hB]
    rw [h]
    exact (Measure.measurable_lintegral (hgm.indicator hB)).comp (f := Subtype.val)
      measurable_subtype_coe
  refine ⟨Set.image2 (fun B (q : ℚ) ↦ {x | F B x < (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞)})
    P Set.univ, hPc.image2 Set.countable_univ _, ?_, ?_⟩
  · rintro _ ⟨B, hB, q, -, rfl⟩
    exact measurableSet_lt (hFm B (hPm B hB)) measurable_const
  · intro x y hxy
    have hP : ∀ B ∈ P, F B x = F B y := by
      intro B hB
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
        have h := (hxy _ ⟨B, hB, q, Set.mem_univ _, rfl⟩).1 hq1
        exact lt_asymm hq2 h
      · obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
        have h := (hxy _ ⟨B, hB, q, Set.mem_univ _, rfl⟩).2 hq1
        exact lt_asymm hq2 h
    have hfin : ∀ z : Set.range (lam.orbitKernel g),
        ((z : Measure S).withDensity fun s ↦ (g s : ℝ≥0∞)) univ = 1 := by
      intro z
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_coe_orbitRange lam hg z]
    have : IsFiniteMeasure ((x : Measure S).withDensity fun s ↦ (g s : ℝ≥0∞)) :=
      ⟨by rw [hfin x]; exact ENNReal.one_lt_top⟩
    have heq : (x : Measure S).withDensity (fun s ↦ (g s : ℝ≥0∞)) =
        (y : Measure S).withDensity (fun s ↦ (g s : ℝ≥0∞)) :=
      ext_of_generate_finite P hPgen hPpi hP (by rw [hfin x, hfin y])
    apply Subtype.ext
    rw [← withDensity_inv_withDensity hg.measurable hg.pos (x : Measure S),
      ← withDensity_inv_withDensity hg.measurable hg.pos (y : Measure S), heq]

/-- A mixing measure whose mixture is ergodic gives each measurable set of orbit measures or
its complement zero mass ([kallenberg2021], Theorem 3.12, proof of (iv)). -/
theorem null_or_null_compl_of_isErgodic (hg : lam.IsNormalizing g)
    (μ : Measure (Set.range (lam.orbitKernel g)))
    (herg : (μ.bind Subtype.val).IsErgodicOnInvariantSets G)
    {M : Set (Set.range (lam.orbitKernel g))} (hM : MeasurableSet M) :
    μ M = 0 ∨ μ Mᶜ = 0 := by
  have hι := measurable_rangeFactorization_orbitKernel lam g
  have hinv : ∀ r : G, (r • ·) ⁻¹' (Set.rangeFactorization (lam.orbitKernel g) ⁻¹' M) =
      Set.rangeFactorization (lam.orbitKernel g) ⁻¹' M := by
    intro r
    ext s
    exact smul_mem_preimage_rangeFactorization_iff lam hg M r s
  rcases herg (hι hM) hinv with h | h
  · left
    rw [← setLIntegral_bind_val lam hg μ hM]
    exact setLIntegral_measure_zero _ _ h
  · right
    rw [← setLIntegral_bind_val lam hg μ hM.compl, preimage_compl]
    exact setLIntegral_measure_zero _ _ h

/-- [kallenberg2021], Theorem 3.12 (iv), ergodic clause, for a nonzero σ-finite mixing measure
on a countably generated state space. -/
theorem isErgodicOnInvariantSets_bind_val_iff (hg : lam.IsNormalizing g)
    [MeasurableSpace.CountablyGenerated S] (μ : Measure (Set.range (lam.orbitKernel g)))
    [SigmaFinite μ] (hμ : μ ≠ 0) :
    (μ.bind Subtype.val).IsErgodicOnInvariantSets G ↔
      ∃ (m : Set.range (lam.orbitKernel g)) (c : ℝ≥0), 0 < c ∧ μ = c • Measure.dirac m := by
  constructor
  · intro herg
    obtain ⟨𝓔, h𝓔c, h𝓔m, hsep⟩ := exists_countable_separating_orbitRange lam hg
    exact exists_eq_smul_dirac_of_null_or_null_compl h𝓔c h𝓔m hsep μ hμ
      fun M hM ↦ null_or_null_compl_of_isErgodic lam hg μ herg hM
  · rintro ⟨m, c, -, rfl⟩
    intro I hI hinv
    rw [bind_val_smul_dirac]
    obtain ⟨_, s, rfl⟩ := m
    rcases orbitKernel_null_or_null_compl lam hg hI hinv s with h | h
    · left
      change (c • lam.orbitKernel g s) I = 0
      rw [Measure.smul_apply, h, smul_zero]
    · right
      change (c • lam.orbitKernel g s) Iᶜ = 0
      rw [Measure.smul_apply, h, smul_zero]

/-- An s-finite invariant measure below a finite multiple of a point of the orbit-measure range
is a finite multiple of that point. -/
theorem exists_eq_smul_of_le_smul_orbitRange (hg : lam.IsNormalizing g)
    (x : Set.range (lam.orbitKernel g)) (c : ℝ≥0) (ν : Measure S) [SFinite ν]
    [SMulInvariantMeasure G S ν] (hle : ν ≤ c • (x : Measure S)) :
    ∃ c' : ℝ≥0, ν = c' • (x : Measure S) := by
  have hι := measurable_rangeFactorization_orbitKernel lam g
  set μ := (ν.withDensity (fun s ↦ (g s : ℝ≥0∞))).map
    (Set.rangeFactorization (lam.orbitKernel g)) with hμ_def
  have hμle : μ ≤ c • Measure.dirac x := by
    refine Measure.le_iff.2 fun M hM ↦ ?_
    rw [hμ_def, Measure.map_apply hι hM, withDensity_apply _ (hι hM),
      ← setLIntegral_bind_val lam hg (c • Measure.dirac x) hM, bind_val_smul_dirac]
    exact lintegral_mono' (Measure.restrict_mono subset_rfl hle) le_rfl
  refine ⟨(μ univ).toNNReal, ?_⟩
  rw [← bind_val_map_withDensity lam hg ν, ← hμ_def, ← bind_val_smul_dirac]
  congr 1
  exact eq_smul_dirac_of_le hμle

/-- [kallenberg2021], Theorem 3.12 (iv), extreme-ray clause, for a nonzero σ-finite mixing
measure on a countably generated state space. -/
theorem isExtremeRay_bind_val_iff (hg : lam.IsNormalizing g)
    [MeasurableSpace.CountablyGenerated S] (μ : Measure (Set.range (lam.orbitKernel g)))
    [SigmaFinite μ] (hμ : μ ≠ 0) :
    (μ.bind Subtype.val ≠ 0 ∧ ∀ ν₁ ν₂ : Measure S, SMulInvariantMeasure G S ν₁ →
      SMulInvariantMeasure G S ν₂ → μ.bind Subtype.val = ν₁ + ν₂ →
        ∃ c₁ c₂ : ℝ≥0, ν₁ = c₁ • μ.bind Subtype.val ∧ ν₂ = c₂ • μ.bind Subtype.val) ↔
      ∃ (m : Set.range (lam.orbitKernel g)) (c : ℝ≥0), 0 < c ∧ μ = c • Measure.dirac m := by
  have hι := measurable_rangeFactorization_orbitKernel lam g
  constructor
  · rintro ⟨-, hext⟩
    obtain ⟨𝓔, h𝓔c, h𝓔m, hsep⟩ := exists_countable_separating_orbitRange lam hg
    refine exists_eq_smul_dirac_of_null_or_null_compl h𝓔c h𝓔m hsep μ hμ fun M hM ↦ ?_
    by_contra hcon
    push Not at hcon
    have hsum : μ.bind Subtype.val =
        (μ.restrict M).bind Subtype.val + (μ.restrict Mᶜ).bind Subtype.val := by
      rw [← bind_add_of_measurable _ _ measurable_subtype_coe,
        Measure.restrict_add_restrict_compl hM]
    obtain ⟨c₁, c₂, h₁, -⟩ := hext _ _ (smulInvariantMeasure_bind_val lam hg _)
      (smulInvariantMeasure_bind_val lam hg _) hsum
    rw [← Measure.coe_nnreal_smul] at h₁
    have key := congrArg (fun ν : Measure S ↦
      (ν.withDensity (fun s ↦ (g s : ℝ≥0∞))).map (Set.rangeFactorization (lam.orbitKernel g))) h₁
    rw [map_withDensity_bind_val lam hg, withDensity_smul_measure,
      Measure.map_smul _ hι.aemeasurable, map_withDensity_bind_val lam hg] at key
    have e1 := congrArg (fun m : Measure _ ↦ m Mᶜ) key
    simp only [Measure.restrict_apply hM.compl, compl_inter_self, measure_empty,
      Measure.smul_apply, smul_eq_mul] at e1
    have hc₁ : (c₁ : ℝ≥0∞) = 0 := (mul_eq_zero.1 e1.symm).resolve_right hcon.2
    have e2 := congrArg (fun m : Measure _ ↦ m M) key
    simp only [Measure.restrict_apply hM, inter_self, Measure.smul_apply, smul_eq_mul,
      hc₁, zero_mul] at e2
    exact hcon.1 e2
  · rintro ⟨m, c, hc, rfl⟩
    have hσ : SigmaFinite ((c • Measure.dirac m).bind Subtype.val) :=
      (sigmaFinite_iff_sigmaFinite_bind_val lam hg _).1 inferInstance
    rw [bind_val_smul_dirac] at hσ ⊢
    refine ⟨?_, fun ν₁ ν₂ h₁ h₂ hsum ↦ ?_⟩
    · intro h0
      have h1 : (c • (m : Measure S)) univ = 0 := by rw [h0]; rfl
      rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply] at h1
      rcases mul_eq_zero.1 h1 with h | h
      · exact hc.ne' (by exact_mod_cast h)
      · exact coe_orbitRange_ne_zero lam hg m (Measure.measure_univ_eq_zero.1 h)
    · have hle₁ : ν₁ ≤ c • (m : Measure S) := hsum ▸ Measure.le_add_right le_rfl
      have hle₂ : ν₂ ≤ c • (m : Measure S) := hsum ▸ Measure.le_add_left le_rfl
      have : SigmaFinite ν₁ := Measure.sigmaFinite_of_le _ hle₁
      have : SigmaFinite ν₂ := Measure.sigmaFinite_of_le _ hle₂
      obtain ⟨c₁, hc₁⟩ := exists_eq_smul_of_le_smul_orbitRange lam hg m c ν₁ hle₁
      obtain ⟨c₂, hc₂⟩ := exists_eq_smul_of_le_smul_orbitRange lam hg m c ν₂ hle₂
      refine ⟨c₁ / c, c₂ / c, ?_, ?_⟩
      · rw [hc₁, smul_smul, div_mul_cancel₀ c₁ hc.ne']
      · rw [hc₂, smul_smul, div_mul_cancel₀ c₂ hc.ne']

end Orbit

end Kallenberg.Internal.Measure
