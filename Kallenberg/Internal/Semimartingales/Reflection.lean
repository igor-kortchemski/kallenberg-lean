/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsTangential
public import Kallenberg.Internal.Semimartingales.CanonicalTriple
public import Kallenberg.Internal.Semimartingales.TripleVersions
import Kallenberg.LevyProcesses.DefinitionChecks
import Kallenberg.Internal.LevyProcesses.JumpSets
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.Semimartingales.Predictability
import Kallenberg.Internal.Semimartingales.LocallyIntegrableVariation

/-! # Auxiliary results: Reflected marks and zero drift

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalCharacteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Function
open Kallenberg.Internal.LevyProcesses

namespace Kallenberg.Internal.Semimartingales

/-! ### The reflection of jump marks -/

private lemma leftLim_neg {d : ℕ} {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (t : ℝ≥0) :
    Function.leftLim (fun s ↦ -x s) t = -Function.leftLim x t := by
  classical
  by_cases hbot : 𝓝[<] t = ⊥
  · rw [leftLim_eq_of_eq_bot _ hbot, leftLim_eq_of_eq_bot _ hbot]
  · have : (𝓝[<] t).NeBot := neBot_iff.mpr hbot
    by_cases hlim : ∃ y, Tendsto x (𝓝[<] t) (𝓝 y)
    · obtain ⟨y, hy⟩ := hlim
      have hneglim : Tendsto (fun s ↦ -x s) (𝓝[<] t) (𝓝 (-y)) :=
        (continuous_neg.tendsto y).comp hy
      rw [leftLim_eq_of_tendsto hneglim, leftLim_eq_of_tendsto hy]
    · have hnegl : ¬ ∃ z, Tendsto (fun s ↦ -x s) (𝓝[<] t) (𝓝 z) := by
        rintro ⟨z, hz⟩
        apply hlim
        refine ⟨-z, ?_⟩
        have h := (continuous_neg.tendsto z).comp hz
        simpa [Function.comp_def] using h
      rw [leftLim_eq_of_not_tendsto _ hnegl, leftLim_eq_of_not_tendsto _ hlim]

private lemma pathJump_neg {d : ℕ} {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (t : ℝ≥0) :
    pathJump (fun s ↦ -x s) t = -pathJump x t := by
  rw [pathJump, pathJump, leftLim_neg]
  abel

private def negJump {d : ℕ} : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) →
    ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) :=
  fun p ↦ (p.1, ⟨-p.2.val, neg_ne_zero.mpr p.2.2⟩)

private def negJumpMark {d : ℕ} :
    JumpVector (EuclideanSpace ℝ (Fin d)) → JumpVector (EuclideanSpace ℝ (Fin d)) :=
  fun z ↦ ⟨-z.val, neg_ne_zero.mpr z.2⟩

private lemma measurable_negJump {d : ℕ} : Measurable (negJump (d := d)) := by
  have h1 : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ -p.2.val :=
    continuous_neg.measurable.comp (JumpVector.measurable_val.comp measurable_snd)
  exact measurable_fst.prodMk (Measurable.subtype_mk h1
    (p := fun x : EuclideanSpace ℝ (Fin d) => x ≠ 0) (h := fun p => neg_ne_zero.mpr p.2.2))

private lemma measurable_negJumpMark {d : ℕ} : Measurable (negJumpMark (d := d)) := by
  have h1 : Measurable fun p : JumpVector (EuclideanSpace ℝ (Fin d)) ↦ -p.val :=
    continuous_neg.measurable.comp JumpVector.measurable_val
  exact Measurable.subtype_mk h1 (p := fun x : EuclideanSpace ℝ (Fin d) => x ≠ 0)
    (h := fun p => neg_ne_zero.mpr p.2)

private lemma negJump_preimage_prod {d : ℕ} {A : Set ℝ≥0}
    {B : Set (JumpVector (EuclideanSpace ℝ (Fin d)))} :
    negJump ⁻¹' (A ×ˢ B) = A ×ˢ (negJumpMark ⁻¹' B) := by
  ext p
  simp only [Set.mem_preimage, Set.mem_prod, negJump, negJumpMark]

private lemma jumpPointMeasure_neg {d : ℕ} {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} :
    jumpPointMeasure (fun t ↦ -x t) = (jumpPointMeasure x).map negJump := by
  let e : {t : ℝ≥0 // 0 < t ∧ pathJump (fun s ↦ -x s) t ≠ 0} ≃
      {t : ℝ≥0 // 0 < t ∧ pathJump x t ≠ 0} :=
    { toFun := fun t => ⟨t.1, t.2.1, by
        have hl : pathJump (fun s ↦ -x s) t.1 = -pathJump x t.1 := pathJump_neg t.1
        intro h0
        apply t.2.2
        rw [hl, h0, neg_zero]⟩
      invFun := fun t => ⟨t.1, t.2.1, by
        have hl : pathJump (fun s ↦ -x s) t.1 = -pathJump x t.1 := pathJump_neg t.1
        rw [hl]
        exact neg_ne_zero.mpr t.2.2⟩
      left_inv := fun t => Subtype.ext rfl
      right_inv := fun t => Subtype.ext rfl }
  let μ : {t : ℝ≥0 // 0 < t ∧ pathJump x t ≠ 0} →
      Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := fun t =>
    Measure.dirac (negJump ((t : ℝ≥0), (⟨pathJump x t.1, t.2.2⟩ : JumpVector (EuclideanSpace ℝ (Fin d)))))
  have h1 : jumpPointMeasure (fun t ↦ -x t) =
      Measure.sum (fun u : {t : ℝ≥0 // 0 < t ∧ pathJump (fun s ↦ -x s) t ≠ 0} =>
        Measure.dirac ((u : ℝ≥0), (⟨pathJump (fun s ↦ -x s) u.1, u.2.2⟩ :
          JumpVector (EuclideanSpace ℝ (Fin d))))) := rfl
  have h2 : Measure.sum (fun u : {t : ℝ≥0 // 0 < t ∧ pathJump (fun s ↦ -x s) t ≠ 0} =>
        Measure.dirac ((u : ℝ≥0), (⟨pathJump (fun s ↦ -x s) u.1, u.2.2⟩ :
          JumpVector (EuclideanSpace ℝ (Fin d))))) = Measure.sum (μ ∘ e) := by
    apply congrArg Measure.sum
    funext u
    have hpt : negJump (((e u) : ℝ≥0), (⟨pathJump x (e u).1, (e u).2.2⟩ :
          JumpVector (EuclideanSpace ℝ (Fin d)))) =
        ((u : ℝ≥0), (⟨pathJump (fun s ↦ -x s) u.1, u.2.2⟩ :
          JumpVector (EuclideanSpace ℝ (Fin d)))) := by
      refine Prod.ext rfl ?_
      apply Subtype.ext
      change -pathJump x u.1 = pathJump (fun s ↦ -x s) u.1
      exact (pathJump_neg u.1).symm
    simp only [μ, Function.comp_apply]
    exact congrArg Measure.dirac hpt.symm
  have h3 : Measure.sum (μ ∘ e) = Measure.sum μ := Measure.sum_comp_equiv e μ
  have h4 : Measure.sum μ = (jumpPointMeasure x).map negJump := by
    rw [jumpPointMeasure, Measure.map_sum measurable_negJump.aemeasurable]
    exact congrArg Measure.sum (funext fun t => (Measure.map_dirac' measurable_negJump _).symm)
  rw [h1, h2, h3, h4]

private lemma jumpMeasure_neg {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    jumpMeasure (fun t ω ↦ -X t ω) ω = (jumpMeasure X ω).map negJump :=
  jumpPointMeasure_neg

private lemma isBounded_preimage_negJumpMark {d : ℕ}
    {B : Set (JumpVector (EuclideanSpace ℝ (Fin d)))} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (negJumpMark ⁻¹' B) := by
  rw [JumpVector.isBounded_iff] at hB ⊢
  obtain ⟨r, hrpos, hr⟩ := hB
  refine ⟨r, hrpos, fun x hx => ?_⟩
  have hx' : r ≤ ‖(negJumpMark x).val‖ := hr _ hx
  change r ≤ ‖(-x.val : EuclideanSpace ℝ (Fin d))‖ at hx'
  simpa [norm_neg] using hx'

private lemma isBounded_Iic_nnreal (T : ℝ≥0) : Bornology.IsBounded (Set.Iic T : Set ℝ≥0) :=
  (Metric.isBounded_Icc (0 : ℝ≥0) T).subset fun x hx => ⟨by positivity, hx⟩

private lemma isBounded_preimage_negJump {d : ℕ}
    {B : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (negJump ⁻¹' B) := by
  obtain ⟨T, hT⟩ := hB.image_fst.bddAbove
  obtain ⟨r, hrpos, hr⟩ := (JumpVector.isBounded_iff (Prod.snd '' B)).1 hB.image_snd
  have hsub : negJump ⁻¹' B ⊆
      Set.Iic T ×ˢ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | r ≤ ‖x.val‖} := by
    intro p hp
    have hpB : negJump p ∈ B := hp
    have h1 : p.1 ≤ T := hT ⟨negJump p, hpB, rfl⟩
    have h2 : r ≤ ‖(negJump p).2.val‖ := hr (negJump p).2 ⟨negJump p, hpB, rfl⟩
    refine ⟨h1, ?_⟩
    change r ≤ ‖(-p.2.val : EuclideanSpace ℝ (Fin d))‖ at h2
    simpa [norm_neg] using h2
  have hmark : Bornology.IsBounded {x : JumpVector (EuclideanSpace ℝ (Fin d)) | r ≤ ‖x.val‖} :=
    (JumpVector.isBounded_iff _).2 ⟨r, hrpos, fun x hx => hx⟩
  exact ((isBounded_Iic_nnreal T).prod hmark).subset hsub

private lemma isMarkedRandomMeasure_map_negJump {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hξ : IsMarkedRandomMeasure ξ) :
    IsMarkedRandomMeasure (fun ω ↦ (ξ ω).map negJump) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Measure.measurable_map negJump measurable_negJump).comp hξ.measurable
  · intro ω
    rw [Measure.map_apply measurable_negJump ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)]
    have hpre : negJump (d := d) ⁻¹' (({0} : Set ℝ≥0) ×ˢ
          (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) =
        ({0} : Set ℝ≥0) ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d)))) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      rfl
    rw [hpre]
    exact hξ.measure_zero ω
  · intro ω
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro B hB hBb
    rw [Measure.map_apply measurable_negJump hB]
    exact (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded (isBounded_preimage_negJump hBb)

private lemma markProcess_map_negJump {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {B : Set (JumpVector (EuclideanSpace ℝ (Fin d)))} (hB : MeasurableSet B) :
    markProcess (fun ω ↦ (ξ ω).map negJump) B = markProcess ξ (negJumpMark ⁻¹' B) := by
  funext t ω
  simp only [markProcess]
  rw [Measure.map_apply measurable_negJump (measurableSet_Ioc.prod hB), negJump_preimage_prod]

private theorem exists_isCompensatorMeasure_neg_of_symmetric {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {ξ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hξeq : ∀ᵐ ω ∂P, ξ ω = jumpMeasure X ω)
    (hcomp : IsCompensatorMeasure 𝓕 P ξ ν)
    (hνsym : ∀ᵐ ω ∂P, (ν ω).map negJump = ν ω) :
    ∃ ξ' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ ω ∂P, ξ' ω = jumpMeasure (fun t ω ↦ -X t ω) ω) ∧ IsCompensatorMeasure 𝓕 P ξ' ν := by
  let ξ' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := fun ω ↦ (ξ ω).map negJump
  have hξ'm : IsMarkedRandomMeasure ξ' := isMarkedRandomMeasure_map_negJump hcomp.source
  have hξeq' : ∀ᵐ ω ∂P, ξ' ω = jumpMeasure (fun t ω ↦ -X t ω) ω := by
    filter_upwards [hξeq] with ω hω
    simp only [ξ', hω]
    exact (jumpMeasure_neg X ω).symm
  refine ⟨ξ', hξeq', ⟨hξ'm, hcomp.isMarkedRandomMeasure, fun B hB hBb => ?_⟩⟩
  set pre : Set (JumpVector (EuclideanSpace ℝ (Fin d))) := negJumpMark ⁻¹' B
  have hpre_meas : MeasurableSet pre := measurable_negJumpMark hB
  have hpre_bdd : Bornology.IsBounded pre := isBounded_preimage_negJumpMark hBb
  have hBcomp := hcomp.isCompensator pre hpre_meas hpre_bdd
  have hBbase := hcomp.isCompensator B hB hBb
  have hmarkξ : markProcess ξ' B = markProcess ξ pre := markProcess_map_negJump hB
  refine ⟨hBbase.isIncreasingProcess, hBbase.hasLocallyIntegrableLimit, hBbase.isPredictable, ?_, ?_⟩
  · have hind : Indistinguishable P
        (fun t ω ↦ markProcess ξ pre t ω - markProcess ν pre t ω)
        (fun t ω ↦ markProcess ξ' B t ω - markProcess ν B t ω) := by
      have hmarkν : ∀ᵐ ω ∂P, ∀ t, markProcess ν pre t ω = markProcess ν B t ω := by
        filter_upwards [hνsym] with ω hω t
        have hmap := congrArg (fun μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) =>
          μ (Set.Ioc 0 t ×ˢ B)) hω
        rw [Measure.map_apply measurable_negJump (measurableSet_Ioc.prod hB)] at hmap
        rw [negJump_preimage_prod] at hmap
        simp only [markProcess, pre]
        rw [hmap]
      filter_upwards [hmarkν] with ω hω t
      rw [hmarkξ, hω t]
    exact Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.congr_indistinguishable h𝓕
      hBcomp.isLocalMartingale hind
  · filter_upwards [hBcomp.isRightContinuous] with ω hω
    rwa [hmarkξ]

/-! ### Reflection of the local characteristics of a semimartingale -/

private lemma isStronglyPredictable_neg {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyPredictable 𝓕 V) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ -V t ω) := by
  have h : Function.uncurry (fun t ω ↦ -V t ω) = fun p : ℝ≥0 × Ω ↦ -(Function.uncurry V p) := rfl
  rw [IsStronglyPredictable, h]
  exact hV.neg

private lemma isPredictableProcess_neg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → ℝ} (hV : IsPredictableProcess 𝓕 P V) :
    IsPredictableProcess 𝓕 P (fun t ω ↦ -V t ω) := by
  obtain ⟨V', hV', hVV'⟩ := hV
  refine ⟨fun t ω ↦ -V' t ω, isStronglyPredictable_neg hV', ?_⟩
  filter_upwards [hVV'] with ω hω t
  simp [hω t]

private lemma hasLocallyFiniteVariation_neg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {A : ℝ≥0 → Ω → ℝ} (hA : HasLocallyFiniteVariation P A) :
    HasLocallyFiniteVariation P (fun t ω ↦ -A t ω) := by
  filter_upwards [hA] with ω hω
  have h := Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_const_mul hω (-1)
  convert h using 2 with t
  ring

private lemma hasLocallyIntegrableVariation_neg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ} (hA : HasLocallyIntegrableVariation 𝓕 P A) :
    HasLocallyIntegrableVariation 𝓕 P (fun t ω ↦ -A t ω) := by
  refine ⟨hasLocallyFiniteVariation_neg hA.hasLocallyFiniteVariation, ?_⟩
  obtain ⟨τ, hτ, hint⟩ := hA.exists_localizing
  refine ⟨τ, hτ, fun n => ?_⟩
  have hωfun : ∀ ω, (fun t ↦ stoppedProcess (fun s ω ↦ -A s ω) (τ n) t ω) =
      fun t ↦ -stoppedProcess A (τ n) t ω := by
    intro ω
    funext t
    simp [stoppedProcess]
  have hcongr : (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess (fun s ω ↦ -A s ω) (τ n) t ω) Set.univ) =
      fun ω ↦ eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ := by
    funext ω
    rw [hωfun ω]
    exact Kallenberg.Internal.Measure.eVariationOn_neg (fun t => stoppedProcess A (τ n) t ω) Set.univ
  rw [hcongr]
  exact hint n

private lemma isSemimartingale_neg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) :
    IsSemimartingale 𝓕 P (fun t ω ↦ -X t ω) := by
  obtain ⟨M, A, hdec⟩ := hX
  refine ⟨fun t ω ↦ -M t ω, fun t ω ↦ -A t ω, ?_⟩
  exact
    { adapted := fun t => (hdec.adapted t).neg
      isLocalMartingale := Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.neg hdec.isLocalMartingale
      isCadlag_martingale := by
        filter_upwards [hdec.isCadlag_martingale] with ω hω
        exact hω.continuous_comp continuous_neg
      adapted_variation := fun t => (hdec.adapted_variation t).neg
      isCadlag_variation := by
        filter_upwards [hdec.isCadlag_variation] with ω hω
        exact hω.continuous_comp continuous_neg
      zero_variation := by
        filter_upwards [hdec.zero_variation] with ω hω
        simp [hω]
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_neg hdec.hasLocallyFiniteVariation
      indistinguishable := by
        filter_upwards [hdec.indistinguishable] with ω hω t
        rw [hω t]
        ring }

private lemma runningSup_neg {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) (ω : Ω) :
    runningSup (fun s ω ↦ -f s ω) t ω = runningSup f t ω := by
  simp only [runningSup, enorm_neg]

private lemma isPurelyDiscontinuousSemimartingale_neg {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsPurelyDiscontinuousSemimartingale 𝓕 P X) :
    IsPurelyDiscontinuousSemimartingale 𝓕 P (fun t ω ↦ -X t ω) := by
  obtain ⟨M, A, hdec, N, hN, htend⟩ := hX
  refine ⟨fun t ω ↦ -M t ω, fun t ω ↦ -A t ω, ?_, fun n t ω ↦ -N n t ω, ?_, ?_⟩
  · exact
      { adapted := fun t => (hdec.adapted t).neg
        isLocalMartingale := Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.neg hdec.isLocalMartingale
        isCadlag_martingale := by
          filter_upwards [hdec.isCadlag_martingale] with ω hω
          exact hω.continuous_comp continuous_neg
        adapted_variation := fun t => (hdec.adapted_variation t).neg
        isCadlag_variation := by
          filter_upwards [hdec.isCadlag_variation] with ω hω
          exact hω.continuous_comp continuous_neg
        zero_variation := by
          filter_upwards [hdec.zero_variation] with ω hω
          simp [hω]
        hasLocallyFiniteVariation := hasLocallyFiniteVariation_neg hdec.hasLocallyFiniteVariation
        indistinguishable := by
          filter_upwards [hdec.indistinguishable] with ω hω t
          rw [hω t]
          ring }
  · intro n
    refine ⟨Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.neg (hN n).1, ?_, ?_⟩
    · filter_upwards [(hN n).2.1] with ω hω
      exact hω.continuous_comp continuous_neg
    · exact hasLocallyFiniteVariation_neg (hN n).2.2
  · intro t ht
    have hcongr : ∀ n, (∫⁻ ω, runningSup (fun s ω ↦ (fun t ω => -M t ω) s ω -
          (fun n t ω => -N n t ω) n s ω) t ω ^ 2 ∂P) =
        ∫⁻ ω, runningSup (fun s ω ↦ M s ω - N n s ω) t ω ^ 2 ∂P := by
      intro n
      refine lintegral_congr fun ω => ?_
      have hsup : runningSup (fun s ω ↦ (fun t ω => -M t ω) s ω -
            (fun n t ω => -N n t ω) n s ω) t ω =
          runningSup (fun s ω ↦ M s ω - N n s ω) t ω := by
        have hf : (fun s ω ↦ (fun t ω => -M t ω) s ω - (fun n t ω => -N n t ω) n s ω) =
            fun s ω ↦ -(M s ω - N n s ω) := by
          funext s ω
          ring
        rw [hf]
        exact runningSup_neg t ω
      rw [hsup]
    simp_rw [hcongr]
    exact htend t ht

private lemma largeJumpSum_neg {d : ℕ} {Ω : Type*}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    largeJumpSum (fun t ω ↦ -X t ω) t ω = -largeJumpSum X t ω := by
  unfold largeJumpSum
  rw [jumpMeasure_neg]
  rw [setIntegral_map (measurableSet_largeJumps (EuclideanSpace ℝ (Fin d)) t)
    (measurable_jump_val (E := EuclideanSpace ℝ (Fin d))).aestronglyMeasurable
    measurable_negJump.aemeasurable]
  have hpre : negJump ⁻¹' largeJumps (EuclideanSpace ℝ (Fin d)) t =
      largeJumps (EuclideanSpace ℝ (Fin d)) t := by
    ext p
    constructor
    · intro hp
      simp only [Set.mem_preimage, largeJumps, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have h2 : 1 < ‖(-p.2.val : EuclideanSpace ℝ (Fin d))‖ := hp.2
      simpa [norm_neg] using h2
    · intro hp
      simp only [Set.mem_preimage, largeJumps, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have h2 : 1 < ‖(p.2.val : EuclideanSpace ℝ (Fin d))‖ := hp.2
      change 1 < ‖(-p.2.val : EuclideanSpace ℝ (Fin d))‖
      simpa [norm_neg] using h2
  have hval : (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ (negJump p).2.val) =
      fun p => -p.2.val := by
    funext p
    rfl
  rw [hpre, hval]
  rw [integral_neg]

private theorem IsLocalCharacteristics.neg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hLC : IsLocalCharacteristics 𝓕 P X ν C A) :
    IsLocalCharacteristics 𝓕 P (fun t ω ↦ -X t ω)
      (fun ω ↦ (ν ω).map negJump) C (fun t ω ↦ -A t ω) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ξ, hξeq, hcomp⟩ := hLC.exists_isCompensatorMeasure
    refine ⟨fun ω ↦ (ξ ω).map negJump, ?_,
      ⟨isMarkedRandomMeasure_map_negJump hcomp.source,
        isMarkedRandomMeasure_map_negJump hcomp.isMarkedRandomMeasure, fun B hB hBb => ?_⟩⟩
    · filter_upwards [hξeq] with ω hω
      simp only [hω]
      exact (jumpMeasure_neg X ω).symm
    · have hpre_meas : MeasurableSet (negJumpMark ⁻¹' B) := measurable_negJumpMark hB
      have hpre_bdd : Bornology.IsBounded (negJumpMark ⁻¹' B) := isBounded_preimage_negJumpMark hBb
      have hBc := hcomp.isCompensator (negJumpMark ⁻¹' B) hpre_meas hpre_bdd
      rw [markProcess_map_negJump (d := d) (ξ := ξ) hB,
        markProcess_map_negJump (d := d) (ξ := ν) hB]
      exact hBc
  · obtain ⟨M, hMpart, hMcov⟩ := hLC.exists_isContinuousMartingalePart
    refine ⟨fun t ω ↦ -M t ω, fun i => ?_, fun i j => ?_⟩
    · have hcoord : ∀ v : EuclideanSpace ℝ (Fin d), (-v) i = -v i := fun v => by simp
      refine
        { isSemimartingale := ?_
          isContinuousLocalMartingale := ?_
          zero := ?_
          isPurelyDiscontinuous := ?_ }
      · have hfun : (fun t ω ↦ (-X t ω) i) = fun t ω ↦ -X t ω i := by
          funext t ω
          exact hcoord _
        rw [hfun]
        exact isSemimartingale_neg (hMpart i).isSemimartingale
      · have hfun : (fun t ω ↦ (-M t ω) i) = fun t ω ↦ -M t ω i := by
          funext t ω
          exact hcoord _
        rw [hfun]
        simpa [neg_one_mul] using
          Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.const_mul
            (hMpart i).isContinuousLocalMartingale (-1)
      · filter_upwards [(hMpart i).zero] with ω hω
        rw [hcoord (M 0 ω)]
        simp [hω]
      · have hfun : (fun t ω ↦ (-X t ω) i - (-X 0 ω) i - (-M t ω) i) =
            fun t ω ↦ -(X t ω i - X 0 ω i - M t ω i) := by
          funext t ω
          simp only [hcoord]
          ring
        rw [hfun]
        exact isPurelyDiscontinuousSemimartingale_neg (hMpart i).isPurelyDiscontinuous
    · have hcoord : ∀ v : EuclideanSpace ℝ (Fin d), (-v) i = -v i := fun v => by simp
      have hcoordj : ∀ v : EuclideanSpace ℝ (Fin d), (-v) j = -v j := fun v => by simp
      have hMi : (fun t ω ↦ (-M t ω) i) = fun t ω ↦ -M t ω i := by
        funext t ω; exact hcoord _
      have hMj : (fun t ω ↦ (-M t ω) j) = fun t ω ↦ -M t ω j := by
        funext t ω; exact hcoordj _
      rw [hMi, hMj]
      have hprod : (fun t ω ↦ (-M t ω i) * (-M t ω j) - C t ω i j) =
          fun t ω ↦ M t ω i * M t ω j - C t ω i j := by
        funext t ω
        ring
      refine ⟨(hMcov i j).continuous, (hMcov i j).zero, (hMcov i j).hasLocallyFiniteVariation, ?_⟩
      rw [hprod]
      exact (hMcov i j).isLocalMartingale
  · intro i
    obtain ⟨N, hN⟩ := hLC.exists_isSpecialSemimartingaleDecomposition i
    have hcoord : ∀ v : EuclideanSpace ℝ (Fin d), (-v) i = -v i := fun v => by simp
    have hProc : (fun t ω ↦ (-X t ω) i - (-X 0 ω) i -
          largeJumpSum (fun t ω ↦ -X t ω) t ω i) =
        fun t ω ↦ -(X t ω i - X 0 ω i - largeJumpSum X t ω i) := by
      funext t ω
      rw [largeJumpSum_neg]
      simp only [hcoord]
      ring
    refine ⟨fun t ω ↦ -N t ω, ?_⟩
    rw [hProc]
    exact
      { adapted := fun t => (hN.adapted t).neg
        isLocalMartingale := Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.neg hN.isLocalMartingale
        isCadlag_martingale := by
          filter_upwards [hN.isCadlag_martingale] with ω hω
          exact hω.continuous_comp continuous_neg
        adapted_variation := fun t => (hN.adapted_variation t).neg
        isCadlag_variation := by
          filter_upwards [hN.isCadlag_variation] with ω hω
          exact hω.continuous_comp continuous_neg
        zero_variation := by
          filter_upwards [hN.zero_variation] with ω hω
          rw [hcoord (A 0 ω)]
          simp [hω]
        hasLocallyFiniteVariation := hasLocallyFiniteVariation_neg hN.hasLocallyFiniteVariation
        indistinguishable := by
          filter_upwards [hN.indistinguishable] with ω hω t
          rw [hω t]
          simp only [hcoord]
          ring
        isPredictableProcess := isPredictableProcess_neg hN.isPredictableProcess
        hasLocallyIntegrableVariation :=
          hasLocallyIntegrableVariation_neg hN.hasLocallyIntegrableVariation }

private lemma map_negJump_eq_iff {d : ℕ}
    (ν : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :
    (ν.map (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ (p.1, -p.2.val)) =
        ν.map (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ (p.1, p.2.val))) ↔
      ν.map negJump = ν := by
  let valMap : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) →
      ℝ≥0 × EuclideanSpace ℝ (Fin d) :=
    Prod.map id (JumpVector.val : JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
  let negMap : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ≥0 × EuclideanSpace ℝ (Fin d) :=
    fun q ↦ (q.1, -q.2)
  have hval_emb : MeasurableEmbedding valMap :=
    MeasurableEmbedding.id.prodMap
      (measurableEmbedding_jumpVector_val (E := EuclideanSpace ℝ (Fin d)))
  have hmeas_val : Measurable valMap :=
    measurable_fst.prodMk (JumpVector.measurable_val.comp measurable_snd)
  have hmeas_neg : Measurable negMap :=
    measurable_fst.prodMk (continuous_neg.measurable.comp measurable_snd)
  have hcomp1 : (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ (p.1, -p.2.val)) =
      negMap ∘ valMap := by
    funext p
    rfl
  have hcomp2 : valMap ∘ (negJump (d := d)) = negMap ∘ valMap := by
    funext p
    refine Prod.ext rfl ?_
    rfl
  constructor
  · intro h
    have hmap : (ν.map (negJump (d := d))).map valMap = ν.map valMap := by
      rw [Measure.map_map hmeas_val measurable_negJump, hcomp2]
      rw [← Measure.map_map hmeas_neg hmeas_val]
      rw [hcomp1] at h
      rw [← Measure.map_map hmeas_neg hmeas_val] at h
      exact h
    exact MeasurableEmbedding.map_injective hval_emb hmap
  · intro h
    have hmap : (ν.map valMap).map negMap = ν.map valMap := by
      rw [Measure.map_map hmeas_neg hmeas_val, ← hcomp2,
        ← Measure.map_map hmeas_val measurable_negJump, h]
    rw [hcomp1]
    change ν.map (negMap ∘ valMap) = ν.map valMap
    exact (Measure.map_map hmeas_neg hmeas_val).symm.trans hmap

private theorem IsLocalCharacteristics.congr_drift {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A A' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h𝓕 : 𝓕.IsCompleteFor P) (hLC : IsLocalCharacteristics 𝓕 P X ν C A)
    (hAA' : Indistinguishable P A A') :
    IsLocalCharacteristics 𝓕 P X ν C A' := by
  refine ⟨hLC.exists_isCompensatorMeasure, hLC.exists_isContinuousMartingalePart, fun i => ?_⟩
  obtain ⟨N, hN⟩ := hLC.exists_isSpecialSemimartingaleDecomposition i
  have hcoord : ∀ᵐ ω ∂P, ∀ t, A t ω i = A' t ω i := by
    filter_upwards [hAA'] with ω hω t
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) (hω t)
    simpa using this
  have hind : Indistinguishable P (fun t ω ↦ A t ω i) (fun t ω ↦ A' t ω i) := by
    filter_upwards [hcoord] with ω hω t
    exact hω t
  refine ⟨N, ?_⟩
  exact
    { adapted := hN.adapted
      isLocalMartingale := hN.isLocalMartingale
      isCadlag_martingale := hN.isCadlag_martingale
      adapted_variation := fun t =>
        measurable_of_ae_eq_of_measurable h𝓕 (hN.adapted_variation t) (by
          filter_upwards [hcoord] with ω hω
          exact (hω t).symm)
      isCadlag_variation := by
        filter_upwards [hN.isCadlag_variation, hcoord] with ω hcad hc
        have hfun : (fun t ↦ A' t ω i) = fun t ↦ A t ω i := funext fun t => (hc t).symm
        rwa [hfun]
      zero_variation := by
        filter_upwards [hN.zero_variation, hcoord] with ω h0 hc
        rw [← hc 0]
        exact h0
      hasLocallyFiniteVariation := by
        filter_upwards [hN.hasLocallyFiniteVariation, hcoord] with ω hvar hc
        have hfun : (fun t ↦ A' t ω i) = fun t ↦ A t ω i := funext fun t => (hc t).symm
        rwa [hfun]
      indistinguishable := by
        filter_upwards [hN.indistinguishable, hcoord] with ω hindω hc t
        rw [hindω t, hc t]
      isPredictableProcess := isPredictableProcess_congr hN.isPredictableProcess hind
      hasLocallyIntegrableVariation :=
        hasLocallyIntegrableVariation_congr hN.hasLocallyIntegrableVariation hind }

/-- Check of `IsLocallySymmetric`: a semi-martingale `X` is locally symmetric iff `X` and `-X` are
tangential. -/
theorem isLocallySymmetric_iff_isTangential_neg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (h𝓕 : 𝓕.IsCompleteFor P) :
    IsLocallySymmetric 𝓕 P X ↔ IsTangential 𝓕 P X fun t ω ↦ -X t ω := by
  constructor
  · rintro ⟨ν, C, hLC, hsym⟩
    have hνsym : ∀ᵐ ω ∂P, (ν ω).map negJump = ν ω := by
      filter_upwards [hsym] with ω hω
      exact (map_negJump_eq_iff (ν ω)).1 hω
    have hneg := IsLocalCharacteristics.neg hLC
    have hAA : Indistinguishable P
        (fun (t : ℝ≥0) (ω : Ω) ↦ -(0 : EuclideanSpace ℝ (Fin d)))
        (fun (t : ℝ≥0) (ω : Ω) ↦ (0 : EuclideanSpace ℝ (Fin d))) := by
      filter_upwards with ω t
      simp
    have hneg0 : IsLocalCharacteristics 𝓕 P (fun t ω ↦ -X t ω)
        (fun ω ↦ (ν ω).map negJump) C (fun _ _ ↦ 0) :=
      IsLocalCharacteristics.congr_drift h𝓕 hneg hAA
    obtain ⟨ξ, hξeq, hcomp⟩ := hLC.exists_isCompensatorMeasure
    have hcompν := exists_isCompensatorMeasure_neg_of_symmetric h𝓕 hξeq hcomp hνsym
    have hLCneg : IsLocalCharacteristics 𝓕 P (fun t ω ↦ -X t ω) ν C (fun _ _ ↦ 0) :=
      ⟨hcompν, hneg0.exists_isContinuousMartingalePart,
        hneg0.exists_isSpecialSemimartingaleDecomposition⟩
    exact ⟨ν, C, fun _ _ ↦ 0, hLC, hLCneg⟩
  · rintro ⟨ν, C, A, hX, hnegX⟩
    have hneg := IsLocalCharacteristics.neg hX
    obtain ⟨Mneg, hMneg, -⟩ := hnegX.exists_isContinuousMartingalePart
    have hVecNeg : IsVectorSemimartingale 𝓕 P (fun t ω i ↦ (-X t ω) i) := fun i =>
      (hMneg i).isSemimartingale
    obtain ⟨ν0, C0, A0, -, hUniq⟩ :=
      exists_isLocalCharacteristics_and_ae_unique h𝓕 hVecNeg
    have h1 := hUniq ν C A hnegX
    have h2 := hUniq (fun ω ↦ (ν ω).map negJump) C (fun t ω ↦ -A t ω) hneg
    have hνsym : ∀ᵐ ω ∂P, (ν ω).map negJump = ν ω := by
      filter_upwards [h1, h2] with ω hω1 hω2
      rw [hω2.1, hω1.1]
    have hAzero : ∀ᵐ ω ∂P, ∀ t, A t ω = 0 := by
      filter_upwards [h1, h2] with ω hω1 hω2
      intro t
      have hA1 : A t ω = A0 t ω := (hω1.2 t).2
      have hA2 : -A t ω = A0 t ω := by
        have := (hω2.2 t).2
        simpa using this
      have hAeq : A t ω = -A t ω := hA1.trans hA2.symm
      have h2A : (2 : ℝ) • A t ω = 0 := by
        have hsum : A t ω + A t ω = -A t ω + A t ω :=
          congrArg (fun v : EuclideanSpace ℝ (Fin d) => v + A t ω) hAeq
        rw [two_smul, hsum, neg_add_cancel]
      exact (smul_eq_zero.mp h2A).resolve_left (by norm_num)
    have hsym : ∀ᵐ ω ∂P, (ν ω).map (fun p ↦ (p.1, -p.2.val)) =
        (ν ω).map (fun p ↦ (p.1, p.2.val)) := by
      filter_upwards [hνsym] with ω hω
      exact (map_negJump_eq_iff (ν ω)).2 hω
    have hAind : Indistinguishable P A (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) := by
      filter_upwards [hAzero] with ω hω t
      exact hω t
    have hX0 : IsLocalCharacteristics 𝓕 P X ν C (fun _ _ ↦ 0) :=
      IsLocalCharacteristics.congr_drift h𝓕 hX hAind
    exact ⟨ν, C, hX0, hsym⟩

end Kallenberg.Internal.Semimartingales
