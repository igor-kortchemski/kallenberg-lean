/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.AverageKernels
import Kallenberg.Internal.PalmMeasures.StationaryShifts
import Kallenberg.Internal.PalmMeasures.StationaryTranslations
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Auxiliary results: A nonconstant trivial-action mark

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

namespace InvariantBit

/-- The trivial action of `ℝ^d` on `Bool`. -/
private instance addActionBool (d : ℕ) : AddAction (EuclideanSpace ℝ (Fin d)) Bool where
  vadd := fun _ t => t
  add_vadd := fun _ _ _ => rfl
  zero_vadd := fun _ => rfl

/-- The trivial action of `ℝ^d` on `Bool` is measurable. -/
private instance measurableVAddBool (d : ℕ) :
    MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) Bool where
  measurable_vadd := measurable_snd

/-- The probability measure on `Bool` giving mass `1/2` to each point. -/
private noncomputable def bitMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

/-- `bitMeasure` has total mass `1`. -/
private theorem bitMeasure_univ : bitMeasure Set.univ = 1 := by
  rw [bitMeasure, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply_of_mem (by trivial), Measure.dirac_apply_of_mem (by trivial), smul_eq_mul]
  rw [show (1 + 1 : ℝ≥0∞) = 2 by norm_num, mul_comm,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- `bitMeasure` is a probability measure. -/
private instance bitMeasureIsProbabilityMeasure : IsProbabilityMeasure bitMeasure :=
  ⟨bitMeasure_univ⟩

/-- Each point of `Bool` has positive mass for `bitMeasure`. -/
private theorem bitMeasure_singleton_ne_zero (b : Bool) : bitMeasure {b} ≠ 0 := by
  cases b <;> simp [bitMeasure]

/-- The indicator of the point `true` on `Bool`. -/
private abbrev bitIndicator : Bool → ℝ := fun t => if t then 1 else 0

/-- The volume on `ℝ^d` is finite on bounded sets. -/
private theorem volume_isBoundedlyFinite (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).IsBoundedlyFinite :=
  ⟨fun _B hB => hB.measure_lt_top⟩

/-- The constant random measure equal to the volume on `ℝ^d` is a random measure. -/
private theorem isRandomMeasure_volume (d : ℕ) :
    IsRandomMeasure (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))) bitMeasure := by
  refine ⟨measurable_const, ?_⟩
  filter_upwards with ω
  exact volume_isBoundedlyFinite d

/-- The joint shift by `-x` fixes the constant volume measure paired with a point of `Bool`. -/
private theorem vaddPair_neg_volume (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (b : Bool) :
    Measure.vaddPair (-x) ((volume : Measure (EuclideanSpace ℝ (Fin d))), b) =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))), b) := by
  refine Prod.ext ?_ ?_
  · rw [Kallenberg.Internal.PalmMeasures.vaddPair_fst, map_add_left_eq_self]
  · rfl

/-- The sample intensity of the constant volume random measure is `1`. -/
private theorem sampleIntensity_volume_eq_one (d : ℕ) :
    sampleIntensity (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))) bitMeasure =
      fun _ => 1 := by
  unfold sampleIntensity
  have hfun : (fun ω : Bool => (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))) ω
      (Kallenberg.euclideanCube (d := d) 1)) = fun _ => (1 : ℝ≥0∞) := by
    funext ω
    exact volume_euclideanCube_one d
  rw [hfun]
  have hle := Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le
    (Ω := Bool) (m := Bool.instMeasurableSpace) (d := d)
    (ξ := fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (measurable_const : Measurable (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))))
  have hSigma : SigmaFinite (bitMeasure.trim hle) := by
    have hFin : IsFiniteMeasure (bitMeasure.trim hle) := isFiniteMeasure_trim hle
    infer_instance
  exact condLExp_eq_self hle bitMeasure (mΩ := (MeasurableSpace.jointInvariants
      (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap
        (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d))))) measurable_const

/-- The sample intensity of the constant volume random measure is positive and finite. -/
private theorem sampleIntensity_volume_pos_finite (d : ℕ) :
    ∀ᵐ ω ∂bitMeasure,
      0 < sampleIntensity (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))) bitMeasure ω ∧
        sampleIntensity (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))) bitMeasure ω < ∞ := by
  rw [sampleIntensity_volume_eq_one d]
  filter_upwards with ω
  simp

/-- The constant volume random measure with the identity mark on `Bool` is stationary for the
trivial action. -/
private theorem isVAddStationaryPair_volume (d : ℕ) :
    IsVAddStationaryPair (EuclideanSpace ℝ (Fin d))
      (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))) (id : Bool → Bool) bitMeasure := by
  intro r
  refine ⟨?_, ?_, ?_⟩
  · exact ((Kallenberg.Internal.PalmMeasures.measurable_vaddPair_const r).comp (measurable_const.prodMk measurable_id)).aemeasurable
  · exact (measurable_const.prodMk measurable_id).aemeasurable
  · apply Measure.map_congr
    filter_upwards with ω
    refine Prod.ext ?_ ?_
    · rw [Kallenberg.Internal.PalmMeasures.vaddPair_fst, map_add_left_eq_self]
    · rfl

/-- The translations act ergodically on the Dirac law of the constant volume random measure. -/
private theorem ergodicFamily_translate_volume (d : ℕ) :
    ErgodicFamily (Measure.translate (E := EuclideanSpace ℝ (Fin d)))
      (bitMeasure.map fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have hmapξ : bitMeasure.map (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      Measure.dirac (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [Measure.map_const, IsProbabilityMeasure.measure_univ, one_smul]
  have htrans : ∀ t : EuclideanSpace ℝ (Fin d),
      Measurable (Measure.translate (E := EuclideanSpace ℝ (Fin d)) t) := by
    intro t
    convert (Measure.measurable_map (fun x : EuclideanSpace ℝ (Fin d) => x + t)
      (measurable_add_const t)) using 1
    ext μ
    rfl
  have hvol : ∀ t : EuclideanSpace ℝ (Fin d),
      (volume : Measure (EuclideanSpace ℝ (Fin d))).translate t = volume := by
    intro t
    rw [Measure.translate]
    have h : (fun x : EuclideanSpace ℝ (Fin d) => x + t) = fun x => t + x := by
      funext x; exact add_comm x t
    rw [h, map_add_left_eq_self]
  refine ⟨?_, ?_⟩
  · intro t
    rw [hmapξ]
    refine ⟨htrans t, ?_⟩
    rw [Measure.map_dirac' (htrans t), hvol t]
  · intro I hI _hInv
    by_cases h : (volume : Measure (EuclideanSpace ℝ (Fin d))) ∈ I
    · right
      rw [hmapξ, Measure.dirac_apply' _ hI.compl]
      simp [h]
    · left
      rw [hmapξ, Measure.dirac_apply' _ hI]
      simp [h]

/-- The modified Palm distribution of the constant volume random measure with the identity mark is
its own law. -/
private theorem modifiedPalmDistribution_volume_eq_map (d : ℕ) :
    modifiedPalmDistribution (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (id : Bool → Bool) bitMeasure
      = bitMeasure.map (fun ω : Bool => ((volume : Measure (EuclideanSpace ℝ (Fin d))), ω)) := by
  have hξ : IsRandomMeasure (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))) bitMeasure :=
    isRandomMeasure_volume d
  have hη : AEMeasurable (id : Bool → Bool) bitMeasure := measurable_id.aemeasurable
  have hpair_meas : Measurable (fun ω : Bool =>
      ((volume : Measure (EuclideanSpace ℝ (Fin d))), ω)) :=
    measurable_const.prodMk measurable_id
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hpair_meas hA]
  let g : Measure (EuclideanSpace ℝ (Fin d)) × Bool → ℝ≥0∞ :=
    A.indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × Bool → ℝ≥0∞)
  have hg : Measurable g :=
    (measurable_const : Measurable fun _ : Measure (EuclideanSpace ℝ (Fin d)) × Bool => (1 : ℝ≥0∞)).indicator hA
  have hlin := lintegral_modifiedPalmDistribution (P := bitMeasure)
    (ξ := fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (η := (id : Bool → Bool)) hξ hη (f := g) hg
  rw [show ∫⁻ z, g z ∂(modifiedPalmDistribution
      (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))) (id : Bool → Bool) bitMeasure)
      = modifiedPalmDistribution (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (id : Bool → Bool) bitMeasure A from lintegral_indicator_one hA] at hlin
  rw [hlin]
  have hSI := sampleIntensity_volume_eq_one d
  have hinner : ∀ ω : Bool,
      ∫⁻ x in Kallenberg.euclideanCube (d := d) 1,
          g (Measure.vaddPair (-x) ((volume : Measure (EuclideanSpace ℝ (Fin d))), id ω)) ∂volume
        = g ((volume : Measure (EuclideanSpace ℝ (Fin d))), ω) := by
    intro ω
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) =>
        g (Measure.vaddPair (-x) ((volume : Measure (EuclideanSpace ℝ (Fin d))), id ω)))
        = fun _ => g ((volume : Measure (EuclideanSpace ℝ (Fin d))), ω) := by
      funext x
      change g (Measure.vaddPair (-x) ((volume : Measure (EuclideanSpace ℝ (Fin d))), ω)) =
        g ((volume : Measure (EuclideanSpace ℝ (Fin d))), ω)
      rw [vaddPair_neg_volume d x ω]
    rw [hfun, setLIntegral_const, volume_euclideanCube_one, mul_one]
  have hR : (∫⁻ ω : Bool, (sampleIntensity (fun _ : Bool =>
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) bitMeasure ω)⁻¹ *
        ∫⁻ x in Kallenberg.euclideanCube (d := d) 1,
          g (Measure.vaddPair (-x) ((volume : Measure (EuclideanSpace ℝ (Fin d))), id ω)) ∂volume ∂bitMeasure)
      = ∫⁻ ω : Bool, g ((volume : Measure (EuclideanSpace ℝ (Fin d))), id ω) ∂bitMeasure := by
    refine lintegral_congr fun ω => ?_
    rw [hinner ω, hSI]
    simp
  rw [hR]
  have hset : (fun ω : Bool => g ((volume : Measure (EuclideanSpace ℝ (Fin d))), id ω))
      = ((fun ω : Bool => ((volume : Measure (EuclideanSpace ℝ (Fin d))), ω)) ⁻¹' A).indicator
          (1 : Bool → ℝ≥0∞) := by
    funext ω
    by_cases h : ((volume : Measure (EuclideanSpace ℝ (Fin d))), ω) ∈ A
    · simp [g, Set.indicator, h]
    · simp [g, Set.indicator, h]
  rw [hset, lintegral_indicator_one (hpair_meas hA)]

/-- The constant volume random measure with the identity mark on `Bool` is its own modified Palm
version. -/
private theorem isModifiedPalmVersion_volume (d : ℕ) :
    IsModifiedPalmVersion (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (id : Bool → Bool) bitMeasure
      (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))) (id : Bool → Bool) bitMeasure := by
  unfold IsModifiedPalmVersion
  refine ⟨(measurable_const.prodMk measurable_id).aemeasurable, ?_⟩
  rw [modifiedPalmDistribution_volume_eq_map d]
  rfl

/-- A constant sequence equal to the indicator of `true` cannot converge in measure to a constant.
-/
private theorem not_tendstoInMeasure_indicator_const (c : ℝ) :
    ¬ TendstoInMeasure bitMeasure (fun _ : ℕ => bitIndicator) atTop (fun _ : Bool => c) := by
  intro hT
  obtain ⟨ns, -, hns⟩ := hT.exists_seq_tendsto_ae
  have hae : ∀ᵐ ω ∂bitMeasure, bitIndicator ω = c := by
    filter_upwards [hns] with ω hω
    have hconst : Tendsto (fun _ : ℕ => bitIndicator ω) atTop (𝓝 (bitIndicator ω)) :=
      tendsto_const_nhds
    have hlim : Tendsto (fun _ : ℕ => bitIndicator ω) atTop (𝓝 c) := by
      simpa using hω
    exact tendsto_nhds_unique hconst hlim
  have hnull : bitMeasure {ω : Bool | ¬ (bitIndicator ω = c)} = 0 := ae_iff.mp hae
  have hfalse : bitIndicator false = c := by
    by_contra h
    have hsub : ({false} : Set Bool) ⊆ {ω : Bool | ¬ (bitIndicator ω = c)} := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact h
    exact bitMeasure_singleton_ne_zero false (measure_mono_null hsub hnull)
  have htrue : bitIndicator true = c := by
    by_contra h
    have hsub : ({true} : Set Bool) ⊆ {ω : Bool | ¬ (bitIndicator ω = c)} := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact h
    exact bitMeasure_singleton_ne_zero true (measure_mono_null hsub hnull)
  simp [bitIndicator] at hfalse htrue
  linarith

end InvariantBit

/-- A counterexample for [kallenberg2021], Theorem 31.6 (i) and (ii), for the reading in which the
limit is the unconditional mean without joint ergodicity. Let `ξ` be Lebesgue measure, let `η` be
`0` or `1` with probability `1/2`, let `ℝ^d` act trivially on `{0, 1}`, and let `f(1) = 1`,
`f(0) = 0`. The random measure `ξ` is ergodic, and `(ξ, η)` is its own modified Palm version. Both
the spatial averages and the point averages are `f(η)`, which does not converge in probability to
`E f(η) = 1/2`. This holds for all probability measures `μ_n` and all weight functions `p_n`. Either
sign of the point shift gives the same average because the action is trivial. -/
theorem exists_not_tendstoInMeasure_average_integral (d : ℕ) :
    ∃ (T : Type) (_ : MeasurableSpace T) (_ : StandardBorelSpace T) (_ : AddAction (EuclideanSpace ℝ (Fin d)) T)
      (_ : MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (η : Ω → T) (f : T → ℝ),
      IsProbabilityMeasure P ∧ IsRandomMeasure ξ P ∧ Measurable η ∧ IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P ∧
        ErgodicFamily (Measure.translate (E := EuclideanSpace ℝ (Fin d))) (P.map ξ) ∧
        (∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) ∧ IsModifiedPalmVersion ξ η P ξ η P ∧
        Measurable f ∧ (∀ t, |f t| ≤ 1) ∧
        (∀ μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)), (∀ n, IsProbabilityMeasure (μ n)) →
          ¬ TendstoInMeasure P (fun n ω ↦ ⨍ x, f (x +ᵥ η ω) ∂μ n) atTop fun _ ↦ ∫ ω, f (η ω) ∂P) ∧
        ∀ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0, (∀ n, IsWeightFunction (p n)) →
          ¬ TendstoInMeasure P (fun n ω ↦ ⨍ x, f (-x +ᵥ η ω) ∂(ξ ω).withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop
            fun _ ↦ ∫ ω, f (η ω) ∂P := by
  classical
  refine ⟨Bool, Bool.instMeasurableSpace, inferInstance, InvariantBit.addActionBool d,
    InvariantBit.measurableVAddBool d, Bool, Bool.instMeasurableSpace, InvariantBit.bitMeasure,
    (fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))), (id : Bool → Bool),
    InvariantBit.bitIndicator, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact InvariantBit.bitMeasureIsProbabilityMeasure
  · exact InvariantBit.isRandomMeasure_volume d
  · exact measurable_id
  · exact InvariantBit.isVAddStationaryPair_volume d
  · exact InvariantBit.ergodicFamily_translate_volume d
  · exact InvariantBit.sampleIntensity_volume_pos_finite d
  · exact InvariantBit.isModifiedPalmVersion_volume d
  · exact measurable_of_finite InvariantBit.bitIndicator
  · intro t
    cases t <;> simp [InvariantBit.bitIndicator]
  · intro μ hμ
    have hFun : (fun (n : ℕ) (ω : Bool) =>
        ⨍ x, InvariantBit.bitIndicator (x +ᵥ (id : Bool → Bool) ω) ∂μ n)
        = fun (_ : ℕ) (ω : Bool) => InvariantBit.bitIndicator ω := by
      funext n ω
      have hprob : IsProbabilityMeasure (μ n) := hμ n
      have hconst : (fun x : EuclideanSpace ℝ (Fin d) =>
          InvariantBit.bitIndicator (x +ᵥ (id : Bool → Bool) ω)) =
          fun _ => InvariantBit.bitIndicator ω := by
        funext x
        rfl
      rw [hconst, average_eq_integral, integral_const]
      simp
    rw [hFun]
    exact InvariantBit.not_tendstoInMeasure_indicator_const
      (∫ ω, InvariantBit.bitIndicator (id ω) ∂InvariantBit.bitMeasure)
  · intro p hp
    have hFun : (fun (n : ℕ) (ω : Bool) =>
        ⨍ x, InvariantBit.bitIndicator (-x +ᵥ (id : Bool → Bool) ω) ∂
          ((fun _ : Bool => (volume : Measure (EuclideanSpace ℝ (Fin d)))) ω).withDensity
            (fun x => (p n x : ℝ≥0∞)))
        = fun (_ : ℕ) (ω : Bool) => InvariantBit.bitIndicator ω := by
      funext n ω
      have hprob : IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
          (fun x => (p n x : ℝ≥0∞))) := by
        constructor
        rw [withDensity_apply _ MeasurableSet.univ]
        simpa using (hp n).lintegral_eq_one
      have hconst : (fun x : EuclideanSpace ℝ (Fin d) =>
          InvariantBit.bitIndicator (-x +ᵥ (id : Bool → Bool) ω)) =
          fun _ => InvariantBit.bitIndicator ω := by
        funext x
        rfl
      rw [hconst, average_eq_integral, integral_const]
      simp
    rw [hFun]
    exact InvariantBit.not_tendstoInMeasure_indicator_const
      (∫ ω, InvariantBit.bitIndicator (id ω) ∂InvariantBit.bitMeasure)

end Kallenberg.Internal.PalmMeasures
