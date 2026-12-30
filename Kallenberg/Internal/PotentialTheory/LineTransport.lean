/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
-- `import all` for the private `isBrownianReal_map`
import all Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
-- `import all` for the private `isAdditiveLocalTime_occDensity`
import all Kallenberg.Internal.LocalTime.BrownianOccupationDensity
import Kallenberg.Internal.LocalTime.ContinuousOccupationDensity
-- `import all` for the private `DenseCarrier.toEuclideanOne`, `DenseCarrier.continuous_toEuclideanOne`, `DenseCarrier.toEuclideanOne_surjective`
import all Kallenberg.Internal.ParticleSystems.DenseCarrier
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.LocalTime.RevuzMeasures
import Kallenberg.Markov.Definitions
import Kallenberg.Markov.PathSpaceDefinitions
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.Composition.MapComap

/-! # Auxiliary results: The scalar local time clock in one dimension

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.LineTransport

private noncomputable def coord (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

private noncomputable def axisVector : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private abbrev axisEmbed (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  Kallenberg.Internal.ParticleSystems.DenseCarrier.toEuclideanOne r

private noncomputable def pathCoord (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) : ContinuousPath ℝ :=
  ⟨fun t ↦ coord (ω.1 t),
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp ω.2⟩

private lemma coord_axisEmbed (r : ℝ) : coord (axisEmbed r) = r := by
  simp [coord, axisEmbed, Kallenberg.Internal.ParticleSystems.DenseCarrier.toEuclideanOne]

private lemma axisEmbed_coord (x : EuclideanSpace ℝ (Fin 1)) : axisEmbed (coord x) = x := by
  obtain ⟨r, hr⟩ := Kallenberg.Internal.ParticleSystems.DenseCarrier.toEuclideanOne_surjective x
  have hcoord : coord x = r := by
    rw [← hr]
    simp [coord, Kallenberg.Internal.ParticleSystems.DenseCarrier.toEuclideanOne]
  rw [hcoord]
  exact hr

private lemma coord_injective : Function.Injective (coord : EuclideanSpace ℝ (Fin 1) → ℝ) := by
  intro x y hxy
  rw [← axisEmbed_coord x, ← axisEmbed_coord y, hxy]

private lemma measurable_coord : Measurable (coord : EuclideanSpace ℝ (Fin 1) → ℝ) :=
  (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).measurable

private lemma norm_axisVector : ‖axisVector‖ = 1 := by
  rw [show axisVector = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) from rfl,
    PiLp.norm_eq_of_L2]
  norm_num

private lemma enorm_axisVector : ‖axisVector‖ₑ = 1 := by
  have hnorm := norm_axisVector
  have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := by norm_num
  rw [enorm_eq_nnnorm, h1, ENNReal.coe_inj, ← NNReal.coe_inj, coe_nnnorm, NNReal.coe_one, hnorm]

private lemma volume_eq_map_axisEmbed :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) =
      (volume : Measure ℝ).map (axisEmbed : ℝ → EuclideanSpace ℝ (Fin 1)) := by
  have hv0 : axisVector ≠ 0 := by
    intro h
    have hc := congrArg coord h
    simp [coord, axisVector] at hc
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have h := MeasureTheory.volume_eq_of_finrank_eq_one (E := EuclideanSpace ℝ (Fin 1)) hfin
    (v := axisVector) hv0
  rw [enorm_axisVector, one_smul] at h
  have haxis : (fun r : ℝ => r • axisVector) = (axisEmbed : ℝ → EuclideanSpace ℝ (Fin 1)) := by
    funext r
    ext i
    fin_cases i
    simp [axisVector, axisEmbed, Kallenberg.Internal.ParticleSystems.DenseCarrier.toEuclideanOne,
      PiLp.smul_apply]
  rwa [haxis] at h

private lemma measurable_pathCoord : Measurable (pathCoord : ContinuousPath (EuclideanSpace ℝ (Fin 1)) → ContinuousPath ℝ) := by
  refine Kallenberg.Internal.LocalTime.measurable_continuousPath_of_eval fun t ↦ ?_
  exact measurable_coord.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t)

private lemma pathCoord_shift (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) (s : ℝ≥0) :
    pathCoord (ω.shift s) = (pathCoord ω).shift s := by
  ext t
  rfl

private noncomputable def scalarKernel
    (Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))) :
    Kernel ℝ (ContinuousPath ℝ) :=
  (Q.comap (axisEmbed : ℝ → EuclideanSpace ℝ (Fin 1)) Kallenberg.Internal.ParticleSystems.DenseCarrier.continuous_toEuclideanOne.measurable).map
    (pathCoord : ContinuousPath (EuclideanSpace ℝ (Fin 1)) → ContinuousPath ℝ)

private lemma scalarKernel_apply
    (Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))) (r : ℝ) :
    scalarKernel Q r = (Q (axisEmbed r)).map pathCoord := by
  rw [scalarKernel, Kernel.map_apply _ measurable_pathCoord, Kernel.comap_apply]

private lemma isRealBrownianFamily_scalarKernel
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) : IsRealBrownianFamily (scalarKernel Q) := by
  intro r
  rw [scalarKernel_apply]
  have hbr := (hQ (axisEmbed r)).isBrownianReal (0 : Fin 1)
  have hcomp : IsBrownianReal
      (fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦ (pathCoord ω).1 t - r)
      (Q (axisEmbed r)) := by
    have hrcoord : (axisEmbed r) 0 = r := by
      simpa [coord] using coord_axisEmbed r
    simpa [pathCoord, coord, hrcoord] using hbr
  refine Kallenberg.Internal.LocalTime.isBrownianReal_map measurable_pathCoord ?_ ?_ hcomp
  · intro t
    exact (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t).sub_const r
  · intro ω
    exact ω.2.sub continuous_const

private lemma pathCoord_measurable_induced (u : ℝ≥0) :
    @Measurable (ContinuousPath (EuclideanSpace ℝ (Fin 1))) (ContinuousPath ℝ)
      ((Filtration.induced (fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦ ω.1 t)
          Kallenberg.Internal.LocalTime.measurable_continuousPath_eval) u)
      ((Filtration.induced (fun (t : ℝ≥0) (ω : ContinuousPath ℝ) ↦ ω.1 t)
          Kallenberg.Internal.LocalTime.measurable_continuousPath_eval) u)
      pathCoord := by
  rw [measurable_iff_comap_le]
  change (⨆ s, ⨆ (_ : s ≤ u),
    MeasurableSpace.comap (fun (ω : ContinuousPath ℝ) ↦ ω.1 s) inferInstance).comap
      (pathCoord : ContinuousPath (EuclideanSpace ℝ (Fin 1)) → ContinuousPath ℝ) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun s ↦ ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hs ↦ ?_
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  have heval : Measurable[(Filtration.induced (fun (t : ℝ≥0)
      (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦ ω.1 t)
      Kallenberg.Internal.LocalTime.measurable_continuousPath_eval) u]
      (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)) ↦ ω.1 s) := by
    rw [measurable_iff_comap_le]
    exact le_iSup₂_of_le s hs le_rfl
  have hcomp : ((fun (ω : ContinuousPath ℝ) ↦ ω.1 s) ∘ pathCoord) =
      coord ∘ (fun (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦ ω.1 s) := by
    funext ω
    rfl
  rw [hcomp]
  exact measurable_coord.comp heval

private lemma adapted_occDensity_pathCoord (y : ℝ) :
    Adapted (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin 1)) Continuous)
      (fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦
        Kallenberg.Internal.LocalTime.occDensity y t (pathCoord ω)) := by
  intro t
  let 𝓘E := Filtration.induced (fun (t : ℝ≥0)
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦ ω.1 t)
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval
  let 𝓘R := Filtration.induced (fun (t : ℝ≥0) (ω : ContinuousPath ℝ) ↦ ω.1 t)
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval
  have hR : Measurable[(Filtration.pathRightCont (S := ℝ) Continuous) t]
      (fun (ω : ContinuousPath ℝ) ↦ Kallenberg.Internal.LocalTime.occDensity y t ω) :=
    Kallenberg.Internal.LocalTime.adapted_occDensity y t
  have hRind (u : ℝ≥0) (hu : t < u) :
      Measurable[𝓘R u] (fun (ω : ContinuousPath ℝ) ↦ Kallenberg.Internal.LocalTime.occDensity y t ω) := by
    refine hR.mono ?_ le_rfl
    change (Filtration.induced (fun (t : ℝ≥0) (ω : ContinuousPath ℝ) ↦ ω.1 t)
      Kallenberg.Internal.LocalTime.measurable_continuousPath_eval).rightCont t ≤ 𝓘R u
    rw [Filtration.rightCont_eq]
    exact iInf₂_le u hu
  have hEind (u : ℝ≥0) (hu : t < u) :
      Measurable[𝓘E u]
        (fun (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦
          Kallenberg.Internal.LocalTime.occDensity y t (pathCoord ω)) := by
    exact (hRind u hu).comp (pathCoord_measurable_induced u)
  change Measurable[(𝓘E.rightCont) t]
    (fun (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦
      Kallenberg.Internal.LocalTime.occDensity y t (pathCoord ω))
  rw [Filtration.rightCont_eq]
  intro s hs
  rw [MeasurableSpace.measurableSet_iInf]
  intro u
  rw [MeasurableSpace.measurableSet_iInf]
  intro hu
  exact hEind u hu hs

private lemma scalarKernel_apply_coord
    (Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1))))
    (x : EuclideanSpace ℝ (Fin 1)) :
    scalarKernel Q (coord x) = (Q x).map pathCoord := by
  rw [scalarKernel_apply, axisEmbed_coord]

private lemma ae_of_scalarKernel
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (x : EuclideanSpace ℝ (Fin 1)) {p : ContinuousPath ℝ → Prop}
    (h : ∀ᵐ η ∂scalarKernel Q (coord x), p η) :
    ∀ᵐ ω ∂Q x, p (pathCoord ω) := by
  rw [scalarKernel_apply_coord] at h
  exact ae_of_ae_map measurable_pathCoord.aemeasurable h

private lemma ae_pathCoord_isOccGood
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin 1)) :
    ∀ᵐ ω ∂Q x, Kallenberg.Internal.LocalTime.IsOccGood (pathCoord ω) := by
  have hR : IsRealBrownianFamily (scalarKernel Q) := isRealBrownianFamily_scalarKernel hQ
  exact ae_of_scalarKernel x (Kallenberg.Internal.LocalTime.ae_isOccGood hR (coord x))

private lemma ae_clock_occupation_map
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) (a : EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) :
    ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, ∃ l : ℝ → ℝ,
      Continuous l ∧ (∀ y, 0 ≤ l y) ∧
        l (a 0) = Kallenberg.Internal.LocalTime.occDensity (a 0) t (pathCoord ω) ∧
        (lebesgueNNReal.restrict (Set.Iic t)).map (fun s ↦ ω.1 s 0) =
          volume.withDensity (fun y ↦ ENNReal.ofReal (l y)) := by
  filter_upwards [ae_pathCoord_isOccGood hQ x] with ω hω
  intro t
  refine ⟨fun y ↦ Kallenberg.Internal.LocalTime.occDensity y t (pathCoord ω), ?_, ?_, rfl, ?_⟩
  · exact Kallenberg.Internal.LocalTime.continuous_occDensity_spatial hω t
  · intro y
    exact Kallenberg.Internal.LocalTime.occDensity_nonneg y t (pathCoord ω)
  · have hocc := ((Kallenberg.Internal.LocalTime.isOccGood_iff (pathCoord ω)).1 hω).2.2 t
    simpa [Kallenberg.Internal.LocalTime.occ, pathCoord, coord] using hocc

private lemma measurable_occDensity_ennreal_one (y : ℝ) :
    Measurable fun η : ContinuousPath ℝ ↦
      ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity y 1 η) := by
  have hbase : Measurable fun η : ContinuousPath ℝ ↦
      Kallenberg.Internal.LocalTime.occDensity y 1 η :=
    (Kallenberg.Internal.LocalTime.adapted_occDensity y 1).mono
      ((Filtration.pathRightCont (S := ℝ) Continuous).le 1) le_rfl
  exact ENNReal.continuous_ofReal.measurable.comp hbase

private lemma pathMeasure_occDensity_Iic_one {ω : ContinuousPath ℝ}
    (hω : Kallenberg.Internal.LocalTime.IsOccGood ω) (y : ℝ) :
    MeasureTheory.pathMeasure (fun t : ℝ≥0 ↦ Kallenberg.Internal.LocalTime.occDensity y t ω)
        (Set.Iic 1) =
      ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity y 1 ω) := by
  have hmono : Monotone (fun t : ℝ≥0 ↦ Kallenberg.Internal.LocalTime.occDensity y t ω) :=
    fun s t hst ↦ Kallenberg.Internal.LocalTime.occDensity_mono hω y hst
  have hcont : Continuous (fun t : ℝ≥0 ↦ Kallenberg.Internal.LocalTime.occDensity y t ω) :=
    Kallenberg.Internal.LocalTime.continuous_occDensity_time hω y
  have hspec := Kallenberg.Internal.Compensator.pathMeasure_spec hmono hcont.isRightContinuous
  have hset : Set.Iic (1 : ℝ≥0) = Set.Ioc 0 1 ∪ {0} := by
    ext t
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · intro ht
      by_cases h0 : t = 0
      · exact Or.inr h0
      · exact Or.inl ⟨pos_iff_ne_zero.mpr h0, ht⟩
    · rintro (⟨_, ht⟩ | rfl)
      · exact ht
      · norm_num
  have hdisj : Disjoint (Set.Ioc 0 1) ({0} : Set ℝ≥0) := by
    rw [Set.disjoint_singleton_right]
    simp
  rw [hset, measure_union hdisj (measurableSet_singleton (0 : ℝ≥0)),
    hspec.1 0 1, hspec.2.1 0, Kallenberg.Internal.Compensator.pathJump_zero,
    Kallenberg.Internal.LocalTime.occDensity_zero_time y ω]
  simp

private lemma lintegral_lintegral_clock_one
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) (a : EuclideanSpace ℝ (Fin 1)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 1),
        ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
          ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity (a 0) 1 (pathCoord ω)) ∂Q x
      ∂volume = 1 := by
  let y : ℝ := a 0
  have hR : IsRealBrownianFamily (scalarKernel Q) := isRealBrownianFamily_scalarKernel hQ
  have hg : Measurable fun η : ContinuousPath ℝ ↦
      ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity y 1 η) :=
    measurable_occDensity_ennreal_one y
  have hf : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)) ↦
      ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity y 1 (pathCoord ω)) :=
    hg.comp measurable_pathCoord
  have hH : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦
      ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
        ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity y 1 (pathCoord ω)) ∂Q x :=
    hf.lintegral_kernel
  have hinner (r : ℝ) :
      ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
          ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity y 1 (pathCoord ω)) ∂Q (axisEmbed r) =
        ∫⁻ η : ContinuousPath ℝ,
          ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity y 1 η) ∂scalarKernel Q r := by
    rw [scalarKernel_apply]
    exact (lintegral_map hg measurable_pathCoord).symm
  calc
    ∫⁻ x : EuclideanSpace ℝ (Fin 1),
        ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
          ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity y 1 (pathCoord ω)) ∂Q x
      ∂volume
        = ∫⁻ x : EuclideanSpace ℝ (Fin 1),
            ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
              ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity y 1 (pathCoord ω)) ∂Q x
          ∂(Measure.map axisEmbed volume) := by
            rw [volume_eq_map_axisEmbed]
    _ = ∫⁻ r : ℝ,
          ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
            ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity y 1 (pathCoord ω)) ∂Q (axisEmbed r)
        ∂volume :=
          lintegral_map hH Kallenberg.Internal.ParticleSystems.DenseCarrier.continuous_toEuclideanOne.measurable
    _ = ∫⁻ r : ℝ,
          ∫⁻ η : ContinuousPath ℝ,
            ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity y 1 η) ∂scalarKernel Q r
        ∂volume :=
          lintegral_congr fun r ↦ hinner r
    _ = 1 := Kallenberg.Internal.LocalTime.lintegral_lintegral_occDensity hR y

private lemma isContinuousPathAdditiveFunctional_clock
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) (a : EuclideanSpace ℝ (Fin 1)) :
    IsContinuousPathAdditiveFunctional Q
      (fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦
        Kallenberg.Internal.LocalTime.occDensity (a 0) t (pathCoord ω)) := by
  let y : ℝ := a 0
  have hR : IsRealBrownianFamily (scalarKernel Q) := isRealBrownianFamily_scalarKernel hQ
  have hL := Kallenberg.Internal.LocalTime.isAdditiveLocalTime_occDensity hR y
  have hCAF := hL.isPerfectAdditiveFunctional
  refine
    { adapted := adapted_occDensity_pathCoord y
      ae_zero := ?_
      ae_monotone := ?_
      ae_continuous := ?_
      ae_eq_of_lifetime_le := ?_
      ae_add := ?_ }
  · intro x
    exact Filter.Eventually.of_forall fun ω ↦
      Kallenberg.Internal.LocalTime.occDensity_zero_time y (pathCoord ω)
  · intro x
    exact ae_of_scalarKernel x (hCAF.ae_monotone (coord x))
  · intro x
    exact ae_of_scalarKernel x (hCAF.ae_continuous (coord x))
  · intro x
    filter_upwards with ω s t h _
    exact (WithTop.not_top_le_coe s h).elim
  · intro x s
    have h := ae_of_scalarKernel x (hCAF.ae_add (coord x) s)
    filter_upwards [h] with ω hω
    intro t _
    rw [pathCoord_shift]
    exact hω t (WithTop.coe_lt_top s)

private lemma pathMeasure_clock_compl_eq_zero
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))} {a : EuclideanSpace ℝ (Fin 1)}
    (hω : Kallenberg.Internal.LocalTime.IsOccGood (pathCoord ω)) :
    MeasureTheory.pathMeasure
        (fun t : ℝ≥0 ↦ Kallenberg.Internal.LocalTime.occDensity (a 0) t (pathCoord ω))
        {t : ℝ≥0 | ω.1 t = a}ᶜ = 0 := by
  have hcomp := Kallenberg.Internal.LocalTime.pathMeasure_occDensity_compl_eq_zero_of_isOccGood
    hω (a 0)
  have hlevel : {t : ℝ≥0 | (pathCoord ω).1 t = a 0} = {t : ℝ≥0 | ω.1 t = a} := by
    ext t
    exact coord_injective.eq_iff
  rwa [hlevel] at hcomp

private lemma lintegral_clock_indicator
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))} {a : EuclideanSpace ℝ (Fin 1)}
    (hω : Kallenberg.Internal.LocalTime.IsOccGood (pathCoord ω))
    {S : Set (EuclideanSpace ℝ (Fin 1))} (hS : MeasurableSet S) :
    ∫⁻ t in Set.Iic (1 : ℝ≥0),
        S.indicator (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ≥0∞)) (ω.1 t)
      ∂MeasureTheory.pathMeasure
        (fun t : ℝ≥0 ↦ Kallenberg.Internal.LocalTime.occDensity (a 0) t (pathCoord ω)) =
      S.indicator
        (fun _ : EuclideanSpace ℝ (Fin 1) =>
          ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity (a 0) 1 (pathCoord ω))) a := by
  let μ := MeasureTheory.pathMeasure
    (fun t : ℝ≥0 ↦ Kallenberg.Internal.LocalTime.occDensity (a 0) t (pathCoord ω))
  let A : Set ℝ≥0 := {t | ω.1 t ∈ S}
  have hAmeas : MeasurableSet A := ω.2.measurable hS
  have hint_eq : ∫⁻ t in Set.Iic (1 : ℝ≥0),
        S.indicator (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ≥0∞)) (ω.1 t) ∂μ = μ (A ∩ Set.Iic 1) := by
    have hfun : (fun t : ℝ≥0 ↦ S.indicator (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ≥0∞)) (ω.1 t)) =
        A.indicator (fun _ : ℝ≥0 => (1 : ℝ≥0∞)) := by
      funext t
      by_cases ht : ω.1 t ∈ S <;> simp [A, Set.indicator, ht]
    rw [hfun, setLIntegral_indicator hAmeas (fun _ : ℝ≥0 => (1 : ℝ≥0∞)), setLIntegral_one]
  rw [hint_eq]
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha]
    have hsub : Set.Iic (1 : ℝ≥0) \ (A ∩ Set.Iic 1) ⊆ {t : ℝ≥0 | ω.1 t = a}ᶜ := by
      intro t ht
      have htA : t ∉ A := fun hmem ↦ ht.2 ⟨hmem, ht.1⟩
      change ω.1 t ∉ S at htA
      intro hta
      exact htA (hta ▸ ha)
    have hnull : μ (Set.Iic (1 : ℝ≥0) \ (A ∩ Set.Iic 1)) = 0 :=
      measure_mono_null hsub (pathMeasure_clock_compl_eq_zero hω)
    have hEq : μ (A ∩ Set.Iic 1) = μ (Set.Iic 1) :=
      measure_eq_measure_of_null_sdiff Set.inter_subset_right hnull
    rw [hEq]
    exact pathMeasure_occDensity_Iic_one hω (a 0)
  · rw [Set.indicator_of_notMem ha]
    have hsub : A ∩ Set.Iic 1 ⊆ {t : ℝ≥0 | ω.1 t = a}ᶜ := by
      intro t ht hta
      have hmem : ω.1 t ∈ S := ht.1
      exact ha (hta ▸ hmem)
    exact measure_mono_null hsub (pathMeasure_clock_compl_eq_zero hω)

private lemma revuzMeasure_clock_eq_dirac
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) (a : EuclideanSpace ℝ (Fin 1)) :
    revuzMeasure volume Q (fun t ω ↦ ω.1 t)
        (fun t ω ↦ Kallenberg.Internal.LocalTime.occDensity (a 0) t (pathCoord ω)) =
      Measure.dirac a := by
  let B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun t ω ↦ Kallenberg.Internal.LocalTime.occDensity (a 0) t (pathCoord ω)
  have hB : IsContinuousPathAdditiveFunctional Q B :=
    isContinuousPathAdditiveFunctional_clock hQ a
  apply Measure.ext
  intro S hS
  have hg : Measurable (S.indicator (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS
  have hlin := Kallenberg.lintegral_revuzMeasure hQ hB hg
  have hν : revuzMeasure volume Q (fun t ω ↦ ω.1 t) B S =
      ∫⁻ y, S.indicator (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ≥0∞)) y
        ∂revuzMeasure volume Q (fun t ω ↦ ω.1 t) B :=
    (lintegral_indicator_one hS).symm
  have hinner_eq (x : EuclideanSpace ℝ (Fin 1)) :
      ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
          (∫⁻ t in Set.Iic (1 : ℝ≥0),
            S.indicator (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ≥0∞)) (ω.1 t)
              ∂MeasureTheory.pathMeasure (fun t ↦ B t ω)) ∂Q x =
        ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
          S.indicator (fun _ : EuclideanSpace ℝ (Fin 1) => ENNReal.ofReal (B 1 ω)) a
            ∂Q x := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pathCoord_isOccGood hQ x] with ω hω
    exact lintegral_clock_indicator (a := a) hω hS
  have houter :
      ∫⁻ x : EuclideanSpace ℝ (Fin 1),
          ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
            (∫⁻ t in Set.Iic (1 : ℝ≥0),
              S.indicator (fun _ : EuclideanSpace ℝ (Fin 1) => (1 : ℝ≥0∞)) (ω.1 t)
                ∂MeasureTheory.pathMeasure (fun t ↦ B t ω)) ∂Q x
        = ∫⁻ x : EuclideanSpace ℝ (Fin 1),
            ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
              S.indicator (fun _ : EuclideanSpace ℝ (Fin 1) => ENNReal.ofReal (B 1 ω)) a
                ∂Q x :=
    lintegral_congr fun x ↦ hinner_eq x
  rw [hν, hlin, houter]
  by_cases ha : a ∈ S
  · have hcongr :
        ∫⁻ x : EuclideanSpace ℝ (Fin 1),
            ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
              S.indicator (fun _ : EuclideanSpace ℝ (Fin 1) => ENNReal.ofReal (B 1 ω)) a
                ∂Q x =
          ∫⁻ x : EuclideanSpace ℝ (Fin 1),
            ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
              ENNReal.ofReal (B 1 ω) ∂Q x := by
      refine lintegral_congr fun x ↦ lintegral_congr fun ω ↦ ?_
      exact Set.indicator_of_mem ha _
    rw [hcongr]
    have h1 := lintegral_lintegral_clock_one hQ a
    change ∫⁻ x : EuclideanSpace ℝ (Fin 1),
        ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
          ENNReal.ofReal (Kallenberg.Internal.LocalTime.occDensity (a 0) 1 (pathCoord ω)) ∂Q x
        ∂volume = Measure.dirac a S
    rw [h1, Measure.dirac_apply_of_mem ha]
  · have hcongr :
        ∫⁻ x : EuclideanSpace ℝ (Fin 1),
            ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
              S.indicator (fun _ : EuclideanSpace ℝ (Fin 1) => ENNReal.ofReal (B 1 ω)) a
                ∂Q x =
          ∫⁻ x : EuclideanSpace ℝ (Fin 1),
            ∫⁻ ω : ContinuousPath (EuclideanSpace ℝ (Fin 1)),
              (0 : ℝ≥0∞) ∂Q x := by
      refine lintegral_congr fun x ↦ lintegral_congr fun ω ↦ ?_
      exact Set.indicator_of_notMem ha _
    rw [hcongr]
    simp only [lintegral_zero]
    have hd : Measure.dirac a S = 0 := by
      rw [Measure.dirac_apply' a hS]
      exact Set.indicator_of_notMem ha _
    rw [hd]

/-- Every Brownian motion in dimension one, started at `a`, admits the canonical occupation-density
clock at level `a 0`: a continuous additive functional whose Revuz measure is the Dirac mass at `a`,
and whose occupation measures are given by its local times. -/
theorem exists_clock_revuzMeasure_eq_dirac_and_occupation
    {Q : Kernel (EuclideanSpace ℝ (Fin 1)) (ContinuousPath (EuclideanSpace ℝ (Fin 1)))}
    (hQ : IsBrownianFamily Q) (a : EuclideanSpace ℝ (Fin 1)) :
    ∃ B, IsContinuousPathAdditiveFunctional Q B ∧
      revuzMeasure volume Q (fun t ω ↦ ω.1 t) B = Measure.dirac a ∧
      ∀ x, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, ∃ l : ℝ → ℝ,
        Continuous l ∧ (∀ y, 0 ≤ l y) ∧ l (a 0) = B t ω ∧
        (lebesgueNNReal.restrict (Set.Iic t)).map (fun s ↦ ω.1 s 0) =
          volume.withDensity (fun y ↦ ENNReal.ofReal (l y)) := by
  refine ⟨fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin 1))) ↦
      Kallenberg.Internal.LocalTime.occDensity (a 0) t (pathCoord ω),
    isContinuousPathAdditiveFunctional_clock hQ a,
    revuzMeasure_clock_eq_dirac hQ a, ?_⟩
  intro x
  exact ae_clock_occupation_map hQ a x

end Kallenberg.Internal.PotentialTheory.LineTransport
