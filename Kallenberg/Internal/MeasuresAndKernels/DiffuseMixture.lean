/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.OrbitMeasures
import Mathlib.Analysis.Real.Cardinality

/-! # Auxiliary results: The countable and co-countable measure as a mixture of Dirac measures

Lemmas for the proofs of the statements of `Kallenberg.Counterexamples.OrbitMixtures`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MeasureTheory.Measure ProbabilityTheory.Kernel
open scoped ENNReal NNReal

namespace Kallenberg.Internal.MeasuresAndKernels

/-- A type synonym for the real line, with a measurable space defined below. -/
private structure CSReal where
  val : ℝ

private def csRealEquiv : CSReal ≃ ℝ where
  toFun := CSReal.val
  invFun := fun x => ⟨x⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun _ => rfl

@[instance_reducible]
private def csRealMeasurableSpace : MeasurableSpace CSReal where
  MeasurableSet' B := B.Countable ∨ Bᶜ.Countable
  measurableSet_empty := Or.inl Set.countable_empty
  measurableSet_compl := by
    intro B hB
    rcases hB with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  measurableSet_iUnion := by
    intro s hs
    by_cases h : ∃ i, (s i)ᶜ.Countable
    · obtain ⟨i, hi⟩ := h
      right
      refine hi.mono ?_
      intro x hx hxi
      exact hx (Set.mem_iUnion.2 ⟨i, hxi⟩)
    · left
      refine Set.countable_iUnion fun i => ?_
      rcases hs i with hi | hi
      · exact hi
      · exact False.elim (h ⟨i, hi⟩)

private instance diffuseMixtureCSRealInstMeasurableSpace : MeasurableSpace CSReal := csRealMeasurableSpace

private lemma measurableSet_of_countable {B : Set CSReal} (hB : B.Countable) : MeasurableSet B :=
  Or.inl hB

private lemma measurableSet_of_countable_compl {B : Set CSReal} (hB : Bᶜ.Countable) :
    MeasurableSet B :=
  Or.inr hB

private instance diffuseMixtureCSRealInstMeasurableSingletonClass : MeasurableSingletonClass CSReal where
  measurableSet_singleton x := measurableSet_of_countable (Set.countable_singleton x)

private lemma not_countable_univ_csReal : ¬ (Set.univ : Set CSReal).Countable := by
  intro h
  have hc : Countable ℝ := @Countable.of_equiv ℝ CSReal (Set.countable_univ_iff.1 h) csRealEquiv
  exact Cardinal.not_countable_real (Set.countable_univ_iff.2 hc)

private lemma not_countable_of_compl_countable {B : Set CSReal} (hB : Bᶜ.Countable) :
    ¬ B.Countable := by
  intro hc
  have huniv : (Set.univ : Set CSReal).Countable := by
    rw [← Set.union_compl_self B]
    exact hc.union hB
  exact not_countable_univ_csReal huniv

private instance diffuseMixtureCSRealInstMeasurableSMul₂Unit : MeasurableSMul₂ Unit CSReal where
  measurable_smul := by
    have h : (Function.uncurry (· • ·) : Unit × CSReal → CSReal) = Prod.snd := by
      funext p
      obtain ⟨u, s⟩ := p
      cases u
      rfl
    rw [h]
    exact measurable_snd

private noncomputable def csRealMeasure : Measure CSReal := by
  classical
  exact
    Measure.ofMeasurable (fun B _ => if B.Countable then 0 else 1)
      (by simp)
      (by
        intro s hs hdisj
        by_cases h : ∃ i, (s i)ᶜ.Countable
        · obtain ⟨i, hi⟩ := h
          have hni : ¬ (s i).Countable := not_countable_of_compl_countable hi
          have hunion : ¬ (⋃ j, s j).Countable := fun hc =>
            hni (hc.mono (Set.subset_iUnion _ i))
          rw [ite_eq_right hunion, tsum_eq_single i]
          · simp [hni]
          · intro j hj
            have hsub : s j ⊆ (s i)ᶜ := by
              intro x hx hxi
              exact Set.disjoint_left.1 (hdisj (Ne.symm hj)) hxi hx
            simp [hi.mono hsub]
        · have hall : ∀ i, (s i).Countable := by
            intro i
            rcases hs i with hi | hi
            · exact hi
            · exact False.elim (h ⟨i, hi⟩)
          rw [ite_eq_left (Set.countable_iUnion hall)]
          simp [hall])

private lemma csRealMeasure_apply_of_countable {B : Set CSReal} (hB : B.Countable) :
    csRealMeasure B = 0 := by
  rw [csRealMeasure, Measure.ofMeasurable_apply _ (measurableSet_of_countable hB)]
  simp [hB]

private lemma csRealMeasure_apply_of_countable_compl {B : Set CSReal} (hB : Bᶜ.Countable) :
    csRealMeasure B = 1 := by
  rw [csRealMeasure, Measure.ofMeasurable_apply _ (measurableSet_of_countable_compl hB)]
  simp [not_countable_of_compl_countable hB]

private lemma csRealMeasure_univ : csRealMeasure Set.univ = 1 := by
  rw [csRealMeasure, Measure.ofMeasurable_apply _ MeasurableSet.univ]
  simp [not_countable_univ_csReal]

private instance diffuseMixtureCSRealMeasureIsProbability : IsProbabilityMeasure csRealMeasure :=
  ⟨csRealMeasure_univ⟩

private instance diffuseMixtureCSRealMeasureSMulInvariant :
    SMulInvariantMeasure Unit CSReal csRealMeasure where
  measure_preimage_smul := by
    intro c s _hs
    have hc : c = () := Subsingleton.elim c ()
    subst hc
    congr 1

private noncomputable def lamUnit : Measure Unit := Measure.dirac ()

private instance diffuseMixtureLamUnitSigmaFinite : SigmaFinite lamUnit := by
  unfold lamUnit
  infer_instance

private instance diffuseMixtureLamUnitIsMulLeftInvariant : lamUnit.IsMulLeftInvariant where
  map_mul_left_eq_self := by
    intro g
    have hg : g = () := Subsingleton.elim g ()
    subst hg
    simp [lamUnit]

private instance diffuseMixtureLamUnitNeZero : NeZero lamUnit where
  out := by
    intro h
    have h1 : lamUnit Set.univ = 0 := by rw [h]; rfl
    simp [lamUnit] at h1

private def gOne : CSReal → ℝ≥0 := fun _ => 1

private lemma lamUnit_isNormalizing : lamUnit.IsNormalizing gOne where
  measurable := measurable_const
  pos := fun _ => zero_lt_one
  lintegral_lt_top := by
    intro s
    simp [lamUnit, gOne]

private lemma orbitKernel_eq_dirac (s : CSReal) :
    lamUnit.orbitKernel gOne s = Measure.dirac s := by
  rw [Measure.orbitKernel_apply lamUnit lamUnit_isNormalizing s]
  have hmap : lamUnit.map (fun r : Unit => r • s) = Measure.dirac s := by
    rw [lamUnit, Measure.map_dirac]
    congr 1
  have hint : ∫⁻ (r : Unit), (gOne (r • s) : ℝ≥0∞) ∂lamUnit = 1 := by
    simp [lamUnit, gOne]
  rw [hint, hmap]
  simp

private noncomputable def muMix : Measure (lamUnit.OrbitMeasureRange gOne) :=
  csRealMeasure.map (lamUnit.orbitIndex gOne)

private lemma mix_eq : mix lamUnit gOne muMix = csRealMeasure := by
  rw [mix, muMix, Measure.bind_map (Measure.measurable_orbitIndex lamUnit).aemeasurable
    measurable_subtype_coe.aemeasurable]
  have hfun : (fun s : CSReal => (lamUnit.orbitIndex gOne s : Measure CSReal)) =
      (fun s : CSReal => Measure.dirac s) := by
    funext s
    exact orbitKernel_eq_dirac s
  rw [hfun]
  exact Measure.bind_dirac

private instance diffuseMixtureMuIsProbability : IsProbabilityMeasure muMix := by
  constructor
  rw [muMix, Measure.map_apply (Measure.measurable_orbitIndex lamUnit) MeasurableSet.univ]
  simp

private instance diffuseMixtureMixIsProbability : IsProbabilityMeasure (mix lamUnit gOne muMix) := by
  rw [mix_eq]
  infer_instance

private instance diffuseMixtureMixSMulInvariant : SMulInvariantMeasure Unit CSReal (mix lamUnit gOne muMix) := by
  rw [mix_eq]
  infer_instance

private lemma mix_ergodic : (mix lamUnit gOne muMix).IsErgodicOnInvariantSets Unit := by
  rw [mix_eq]
  intro I hI _hInv
  rcases hI with hI | hI
  · exact Or.inl (csRealMeasure_apply_of_countable hI)
  · exact Or.inr (csRealMeasure_apply_of_countable hI)

private lemma csRealMeasure_extreme :
    IsExtremeInvariantRay Unit csRealMeasure := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : csRealMeasure Set.univ = 0 := by rw [h]; rfl
    rw [csRealMeasure_univ] at h1
    exact one_ne_zero h1
  · intro ν₁ ν₂ _hν₁ _hν₂ hsum
    have hsum_apply : ∀ A : Set CSReal, ν₁ A + ν₂ A = csRealMeasure A := by
      intro A
      have := congrArg (fun m : Measure CSReal => m A) hsum
      simpa [Measure.coe_add, Pi.add_apply] using this.symm
    have hle₁ : ∀ A : Set CSReal, ν₁ A ≤ csRealMeasure A := by
      intro A
      rw [← hsum_apply A]
      exact le_self_add
    have hle₂ : ∀ A : Set CSReal, ν₂ A ≤ csRealMeasure A := by
      intro A
      rw [← hsum_apply A]
      exact le_add_self
    have hfin₁ : ν₁ Set.univ ≠ ∞ := by
      have := hle₁ Set.univ
      rw [csRealMeasure_univ] at this
      exact ne_top_of_le_ne_top ENNReal.one_ne_top this
    have hfin₂ : ν₂ Set.univ ≠ ∞ := by
      have := hle₂ Set.univ
      rw [csRealMeasure_univ] at this
      exact ne_top_of_le_ne_top ENNReal.one_ne_top this
    have hcount₁ : ∀ A : Set CSReal, A.Countable → ν₁ A = 0 := by
      intro A hA
      have h0 := hle₁ A
      rw [csRealMeasure_apply_of_countable hA] at h0
      exact le_bot_iff.1 h0
    have hcount₂ : ∀ A : Set CSReal, A.Countable → ν₂ A = 0 := by
      intro A hA
      have h0 := hle₂ A
      rw [csRealMeasure_apply_of_countable hA] at h0
      exact le_bot_iff.1 h0
    refine ⟨(ν₁ Set.univ).toNNReal, (ν₂ Set.univ).toNNReal, ?_, ?_⟩
    · ext A hAm
      rcases hAm with hAc | hAc
      · simp [hcount₁ A hAc, csRealMeasure_apply_of_countable hAc]
      · have hcompl : ν₁ Aᶜ = 0 := hcount₁ Aᶜ hAc
        have hcomp : ν₁ A + ν₁ Aᶜ = ν₁ Set.univ :=
          measure_add_measure_compl (measurableSet_of_countable_compl hAc)
        have hν₁A : ν₁ A = ν₁ Set.univ := by
          rw [hcompl, add_zero] at hcomp
          exact hcomp
        rw [hν₁A]
        simp [csRealMeasure_apply_of_countable_compl hAc, ENNReal.coe_toNNReal hfin₁]
    · ext A hAm
      rcases hAm with hAc | hAc
      · simp [hcount₂ A hAc, csRealMeasure_apply_of_countable hAc]
      · have hcompl : ν₂ Aᶜ = 0 := hcount₂ Aᶜ hAc
        have hcomp : ν₂ A + ν₂ Aᶜ = ν₂ Set.univ :=
          measure_add_measure_compl (measurableSet_of_countable_compl hAc)
        have hν₂A : ν₂ A = ν₂ Set.univ := by
          rw [hcompl, add_zero] at hcomp
          exact hcomp
        rw [hν₂A]
        simp [csRealMeasure_apply_of_countable_compl hAc, ENNReal.coe_toNNReal hfin₂]

private lemma mix_extreme : IsExtremeInvariantRay Unit (mix lamUnit gOne muMix) := by
  rw [mix_eq]
  exact csRealMeasure_extreme

private lemma orbitIndex_injective : Function.Injective (lamUnit.orbitIndex gOne) := by
  intro s t hst
  have hval : lamUnit.orbitKernel gOne s = lamUnit.orbitKernel gOne t :=
    congrArg Subtype.val hst
  rw [orbitKernel_eq_dirac s, orbitKernel_eq_dirac t] at hval
  exact MeasureTheory.dirac_eq_dirac_iff.mp hval

private lemma orbitMeasureRange_singleton_measurable
    (m : lamUnit.OrbitMeasureRange gOne) :
    MeasurableSet ({m} : Set (lamUnit.OrbitMeasureRange gOne)) := by
  obtain ⟨s₀, hs₀⟩ := m.property
  have hm : m = lamUnit.orbitIndex gOne s₀ := Subtype.ext hs₀.symm
  rw [hm]
  have hmeas : Measurable (fun x : lamUnit.OrbitMeasureRange gOne =>
      (x : Measure CSReal) {s₀}) :=
    (Measure.measurable_coe (measurableSet_singleton s₀)).comp measurable_subtype_coe
  have hset : ({lamUnit.orbitIndex gOne s₀} : Set (lamUnit.OrbitMeasureRange gOne)) =
      {x : lamUnit.OrbitMeasureRange gOne | (x : Measure CSReal) {s₀} = 1} := by
    ext x
    constructor
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      change (lamUnit.orbitIndex gOne s₀ : Measure CSReal) {s₀} = 1
      change (lamUnit.orbitKernel gOne s₀) {s₀} = 1
      rw [orbitKernel_eq_dirac s₀]
      exact (Measure.dirac_apply' s₀ (measurableSet_singleton s₀)).trans (by simp)
    · intro hx
      change (x : Measure CSReal) {s₀} = 1 at hx
      obtain ⟨t, ht⟩ := x.property
      have hdirac : (Measure.dirac t) {s₀} = 1 := by
        rw [← orbitKernel_eq_dirac t, ht]
        exact hx
      have ht_mem : t ∈ ({s₀} : Set CSReal) := by
        rw [Measure.dirac_apply' t (measurableSet_singleton s₀)] at hdirac
        by_contra hnot
        simp [hnot] at hdirac
      have hts : t = s₀ := Set.mem_singleton_iff.1 ht_mem
      subst hts
      rw [Set.mem_singleton_iff]
      exact Subtype.ext ht.symm
  rw [hset]
  exact hmeas (measurableSet_singleton (1 : ℝ≥0∞))

private lemma muMix_singleton_zero (m : lamUnit.OrbitMeasureRange gOne) : muMix {m} = 0 := by
  have hmeas := orbitMeasureRange_singleton_measurable m
  rw [muMix, Measure.map_apply (Measure.measurable_orbitIndex lamUnit) hmeas]
  obtain ⟨s₀, hs₀⟩ := m.property
  have hm : m = lamUnit.orbitIndex gOne s₀ := Subtype.ext hs₀.symm
  have hpre : (lamUnit.orbitIndex gOne) ⁻¹' {m} = {s₀} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact orbitIndex_injective (h.trans hm)
    · intro h
      rw [h, hm]
  rw [hpre]
  exact csRealMeasure_apply_of_countable (Set.countable_singleton s₀)

private lemma muMix_not_finiteDegenerate : ¬ FiniteDegenerate muMix := by
  rintro ⟨m, c, hc, hmuMix⟩
  have hzero := muMix_singleton_zero m
  have hmeas := orbitMeasureRange_singleton_measurable m
  have hpos : muMix {m} ≠ 0 := by
    rw [hmuMix, Measure.smul_apply]
    rw [Measure.dirac_apply' m hmeas]
    simp only [Set.indicator_of_mem, Set.mem_singleton_iff, Pi.one_apply]
    simp [hc.ne']
  exact hpos hzero

/-- A counterexample for [kallenberg2021], Theorem 3.12 (iv), without a countably generated σ-field
on the target. On the real line with the countable-cocountable σ-field, take the trivial group with
its unit mass and the constant normalizing function `1`. The mixing measure is a probability measure
and gives mass `0` to each singleton. Its mixture is the invariant probability measure giving mass
`0` to countable sets and mass `1` to their complements. The mixture is ergodic on invariant sets
and spans an extreme invariant ray, while the mixing measure is not a finite positive multiple of a
Dirac measure. -/
theorem exists_mix_isErgodicOnInvariantSets_isExtremeInvariantRay_not_finiteDegenerate :
    ∃ (G S : Type) (_ : Group G) (_ : MeasurableSpace G) (_ : MeasurableMul₂ G) (_ : MeasurableInv G)
      (_ : MeasurableSpace S) (_ : MeasurableSingletonClass S) (_ : MulAction G S) (_ : MeasurableSMul₂ G S)
      (lam : Measure G) (_ : SigmaFinite lam) (_ : lam.IsMulLeftInvariant) (_ : NeZero lam)
      (g : S → ℝ≥0) (μ : Measure (OrbitMeasureRange lam g)),
      lam.IsNormalizing g ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure (mix lam g μ) ∧
      SMulInvariantMeasure G S (mix lam g μ) ∧
      (mix lam g μ).IsErgodicOnInvariantSets G ∧ IsExtremeInvariantRay G (mix lam g μ) ∧
      (∀ m, μ {m} = 0) ∧ ¬ FiniteDegenerate μ := by
  refine ⟨Unit, CSReal, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    lamUnit, inferInstance, inferInstance, inferInstance,
    gOne, muMix, lamUnit_isNormalizing, inferInstance, inferInstance, inferInstance,
    mix_ergodic, mix_extreme, muMix_singleton_zero, muMix_not_finiteDegenerate⟩

end Kallenberg.Internal.MeasuresAndKernels
