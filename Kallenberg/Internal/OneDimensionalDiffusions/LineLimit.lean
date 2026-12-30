/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.PositiveReturn
import Kallenberg.Internal.OneDimensionalDiffusions.ShiftDistance
-- `import all` for the private `shiftKernel`
import all Kallenberg.Internal.OneDimensionalDiffusions.ShiftDistance
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
-- `import all` for the private `measurable_continuousPath_eval_EReal`
import all Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.ErgodicTheory.AbstractMeanErgodicTheorem
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Auxiliary results: Ergodic dichotomy on the line

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Limits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

/-- Shifting a continuous path in the extended line by a fixed time is measurable. -/
private lemma measurable_shift_ereal (t : ℝ≥0) :
    Measurable fun ω : ContinuousPath EReal ↦ ω.shift t :=
  TimeValues.shift.comp (measurable_const.prodMk measurable_id)

/-- Integrating the value at zero of the shifted path against a shifted measure gives the integral
of the value at time `t`. -/
private lemma integral_shift_eval_bcf (f : BoundedContinuousFunction ℝ ℝ) (t : ℝ≥0)
    (κ : Measure (ContinuousPath EReal)) :
    ∫ w, f ((w.1 0).toReal) ∂(κ.map (ContinuousPath.shift t))
      = ∫ ω, f ((ω.1 t).toReal) ∂κ := by
  have hmeas : Measurable fun w : ContinuousPath EReal ↦ f ((w.1 0).toReal) :=
    f.continuous.measurable.comp (measurable_ereal_toReal.comp (TimeValues.measurable_continuousPath_eval_EReal 0))
  rw [integral_map (measurable_shift_ereal t).aemeasurable hmeas.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  simp [ContinuousPath.shift, MeasureTheory.shiftPath]

/-- For a measure `μ` on `I` whose image is an invariant measure on the extended line, the time-`t`
integral against the lifted diffusion is the integral against the invariant measure. -/
private lemma integral_eval_bind_comap {π : Measure ℝ} (hπ : IsInvariantDiffusionLaw I P π)
    {μ : Measure I}
    (hμmap : μ.map (fun y : I ↦ ((y : ℝ) : EReal))
      = π.map (fun y : ℝ ↦ (y : EReal)))
    (f : BoundedContinuousFunction ℝ ℝ) (t : ℝ≥0) :
    ∫ ω, f ((ω.1 t).toReal) ∂(μ.bind (shiftKernel I P))
      = ∫ y, f y ∂π := by
  let ev : ContinuousPath EReal → EReal := fun ω ↦ ω.1 t
  let qI : I → EReal := fun y ↦ ((y : ℝ) : EReal)
  let Psub := shiftKernel I P
  have hq : Measurable qI := measurable_coe_real_ereal.comp measurable_subtype_coe
  have hEv : AEMeasurable ev (μ.bind Psub) := (TimeValues.measurable_continuousPath_eval_EReal t).aemeasurable
  have hmap : (μ.bind Psub).map ev = π.map (fun y : ℝ ↦ (y : EReal)) := by
    calc
      (μ.bind Psub).map ev
          = μ.bind (fun y : I ↦ (Psub y).map ev) :=
              Measure.map_bind Psub.aemeasurable hEv
      _ = μ.bind (fun y : I ↦ (P.map ev) (qI y)) := by
              congr 1
              funext y
              rw [Kernel.map_apply P (TimeValues.measurable_continuousPath_eval_EReal t) (qI y)]
              rfl
      _ = (μ.map qI).bind (P.map ev) := by
              exact (Measure.bind_map hq.aemeasurable (Kernel.aemeasurable (P.map ev))).symm
      _ = (π.map (fun y : ℝ ↦ (y : EReal))).bind (P.map ev) := by
              rw [hμmap]
      _ = π.map (fun y : ℝ ↦ (y : EReal)) :=
              (hπ.isInvariantLaw.invariant t).def
  have hToReal : Measurable fun z : EReal ↦ f z.toReal :=
    f.continuous.measurable.comp measurable_ereal_toReal
  calc
    ∫ ω, f ((ω.1 t).toReal) ∂(μ.bind Psub)
        = ∫ z, f (z.toReal) ∂((μ.bind Psub).map ev) := by
            rw [integral_map (TimeValues.measurable_continuousPath_eval_EReal t).aemeasurable hToReal.aestronglyMeasurable]
    _ = ∫ z, f (z.toReal) ∂(π.map (fun y : ℝ ↦ (y : EReal))) := by rw [hmap]
    _ = ∫ y, f y ∂π := by
            rw [integral_map measurable_coe_real_ereal.aemeasurable hToReal.aestronglyMeasurable]
            exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp)

namespace LineLimit

/-- [kallenberg2021], Theorem 33.15: a regular, recurrent diffusion which is a time-changed Brownian
motion with measure `ν` is `ν`-ergodic if `ν I < ∞`, and null-recurrent if `ν I = ∞`. -/
theorem dichotomy (hp : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    (hv : IsTimeChangeMeasure I P ν) :
    (ν I < ∞ → IsErgodicDiffusion I P ν) ∧ (ν I = ∞ → IsNullRecurrentDiffusion I P) := by
  classical
  have htfae := tfae_isPositiveRecurrentDiffusion hp hr hv
  have h12 : (ν I < ∞ ↔ IsPositiveRecurrentDiffusion I P) := htfae.out 1 2
  refine ⟨fun hfin ↦ ?_, fun hinf ↦ ?_⟩
  · have h13 : (ν I < ∞ ↔ ∃ π : Measure ℝ, IsInvariantDiffusionLaw I P π) := htfae.out 1 3
    obtain ⟨π, hπ⟩ := h13.mp hfin
    have hπeq : π = (ν I)⁻¹ • ν := eq_smul_of_isInvariantDiffusionLaw hp hr hv hπ
    refine ⟨hr, ?_⟩
    intro x hx f
    rw [← hπeq]
    have hIclosed : IsClosed I :=
      ((NaturalReturn.classify hp (isOnNaturalScale_of_isTimeChangeMeasure hp hv)).mp hr).1
    have hImeas : MeasurableSet I := hIclosed.measurableSet
    have hπ_ae : ∀ᵐ y ∂π, y ∈ I := by
      rw [ae_iff]
      change π Iᶜ = 0
      exact hπ.measure_compl
    have hπ_restrict : π.restrict I = π := Measure.restrict_eq_self_of_ae_mem hπ_ae
    have hπ_univ : π Set.univ = 1 := by
      have hprob := hπ.isInvariantLaw.isProbabilityMeasure.measure_univ
      rw [Measure.map_apply measurable_coe_real_ereal MeasurableSet.univ] at hprob
      simpa using hprob
    have hπ_I : π I = 1 := by
      have hsum := measure_add_measure_compl hImeas (μ := π)
      rw [hπ.measure_compl, add_zero, hπ_univ] at hsum
      exact hsum
    let μ : Measure I := Measure.comap ((↑) : I → ℝ) π
    have hμmap_sub : μ.map ((↑) : I → ℝ) = π := by
      rw [map_comap_subtype_coe hImeas, hπ_restrict]
    have hμ_univ : μ Set.univ = 1 := by
      have h := congrArg (fun η : Measure ℝ ↦ η Set.univ) hμmap_sub
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] at h
      simpa [hπ_univ] using h
    have hμprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
    have hμmap_E : μ.map (fun y : I ↦ ((y : ℝ) : EReal))
        = π.map (fun y : ℝ ↦ (y : EReal)) := by
      have hcomp : (fun y : I ↦ ((y : ℝ) : EReal))
          = (fun y : ℝ ↦ (y : EReal)) ∘ ((↑) : I → ℝ) := rfl
      rw [hcomp, ← Measure.map_map measurable_coe_real_ereal measurable_subtype_coe, hμmap_sub]
    let Psub := shiftKernel I P
    let δx : Measure I := Measure.dirac (⟨x, hx⟩ : I)
    have hPmarkov : IsMarkovKernel P := hp.toIsDiffusion.isMarkovKernel
    have hPsub_markov : IsMarkovKernel Psub :=
      { isProbabilityMeasure := fun z ↦ by
          change IsProbabilityMeasure (P (((z : I) : ℝ) : EReal))
          exact hPmarkov.isProbabilityMeasure (((z : I) : ℝ) : EReal) }
    have hδprob : IsProbabilityMeasure δx := inferInstance
    have hμbindprob : IsProbabilityMeasure (μ.bind Psub) :=
      isProbabilityMeasure_bind Psub.aemeasurable
        (Eventually.of_forall fun z ↦ hPsub_markov.isProbabilityMeasure z)
    have hδbindprob : IsProbabilityMeasure (δx.bind Psub) :=
      isProbabilityMeasure_bind Psub.aemeasurable
        (Eventually.of_forall fun z ↦ hPsub_markov.isProbabilityMeasure z)
    have hstrong := isStronglyErgodic_of_isRecurrentDiffusion (I := I) (P := P) hp hr
    have hEtv : Tendsto (fun t : ℝ≥0 ↦
        etvDist ((μ.bind Psub).map (ContinuousPath.shift t))
          ((δx.bind Psub).map (ContinuousPath.shift t))) atTop (𝓝 0) :=
      hstrong μ δx
    let h : ContinuousPath EReal → ℝ := fun w ↦ f ((w.1 0).toReal)
    have hh_meas : Measurable h := by
      have h1 : Measurable fun w : ContinuousPath EReal ↦ (w.1 0).toReal :=
        measurable_ereal_toReal.comp (TimeValues.measurable_continuousPath_eval_EReal 0)
      exact f.continuous.measurable.comp h1
    have hh_bound : ∀ w : ContinuousPath EReal, |h w| ≤ ‖f‖ := by
      intro w
      have := f.norm_coe_le_norm ((w.1 0).toReal)
      simpa [h, Real.norm_eq_abs] using this
    have hA : ∀ t : ℝ≥0,
        ∫ w, h w ∂((μ.bind Psub).map (ContinuousPath.shift t)) = ∫ y, f y ∂π := by
      intro t
      rw [integral_shift_eval_bcf f t (μ.bind Psub)]
      exact integral_eval_bind_comap hπ hμmap_E f t
    have hB : ∀ t : ℝ≥0,
        ∫ w, h w ∂((δx.bind Psub).map (ContinuousPath.shift t))
          = ∫ ω, f ((ω.1 t).toReal) ∂P (x : EReal) := by
      intro t
      rw [integral_shift_eval_bcf f t (δx.bind Psub)]
      have hdirac : δx.bind Psub = P (x : EReal) := by
        rw [Measure.dirac_bind Psub.measurable]
        rfl
      rw [hdirac]
    have hbound : ∀ t : ℝ≥0,
        ‖(∫ w, h w ∂((μ.bind Psub).map (ContinuousPath.shift t)))
          - (∫ w, h w ∂((δx.bind Psub).map (ContinuousPath.shift t)))‖ₑ
          ≤ ENNReal.ofReal (2 * ‖f‖) * etvDist ((μ.bind Psub).map (ContinuousPath.shift t))
            ((δx.bind Psub).map (ContinuousPath.shift t)) := by
      intro t
      exact Kallenberg.Internal.ErgodicTheory.enorm_integral_sub_integral_le_mul_etvDist
        _ _ hh_meas hh_bound
    have hlim : Tendsto (fun t : ℝ≥0 ↦
        ENNReal.ofReal (2 * ‖f‖) * etvDist ((μ.bind Psub).map (ContinuousPath.shift t))
          ((δx.bind Psub).map (ContinuousPath.shift t))) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * ‖f‖)) hEtv
        (Or.inr ENNReal.ofReal_ne_top)
      simpa using h1
    have hEnorm : Tendsto (fun t : ℝ≥0 ↦
        ‖(∫ w, h w ∂((μ.bind Psub).map (ContinuousPath.shift t)))
          - (∫ w, h w ∂((δx.bind Psub).map (ContinuousPath.shift t)))‖ₑ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hbound
    have hEnorm' : Tendsto (fun t : ℝ≥0 ↦
        |(∫ w, h w ∂((μ.bind Psub).map (ContinuousPath.shift t)))
          - (∫ w, h w ∂((δx.bind Psub).map (ContinuousPath.shift t)))|) atTop (𝓝 0) := by
      have hof : Tendsto (fun t : ℝ≥0 ↦ ENNReal.ofReal
          |(∫ w, h w ∂((μ.bind Psub).map (ContinuousPath.shift t)))
            - (∫ w, h w ∂((δx.bind Psub).map (ContinuousPath.shift t)))|) atTop (𝓝 0) := by
        refine hEnorm.congr fun t ↦ ?_
        exact Real.enorm_eq_ofReal_abs _
      have hto : Tendsto (fun t : ℝ≥0 ↦
          (ENNReal.ofReal
            |(∫ w, h w ∂((μ.bind Psub).map (ContinuousPath.shift t)))
              - (∫ w, h w ∂((δx.bind Psub).map (ContinuousPath.shift t)))|).toReal)
          atTop (𝓝 0) :=
        (ENNReal.tendsto_toReal_zero_iff
          (f := fun t : ℝ≥0 ↦ ENNReal.ofReal
            |(∫ w, h w ∂((μ.bind Psub).map (ContinuousPath.shift t)))
              - (∫ w, h w ∂((δx.bind Psub).map (ContinuousPath.shift t)))|)).mpr hof
      refine hto.congr fun t ↦ ?_
      rw [ENNReal.toReal_ofReal (abs_nonneg _)]
    have hDiff : Tendsto (fun t : ℝ≥0 ↦
        |(∫ y, f y ∂π) - (∫ ω, f ((ω.1 t).toReal) ∂P (x : EReal))|) atTop (𝓝 0) := by
      refine hEnorm'.congr fun t ↦ ?_
      rw [hA t, hB t]
    have hDiff' : Tendsto (fun t : ℝ≥0 ↦
        (∫ y, f y ∂π) - (∫ ω, f ((ω.1 t).toReal) ∂P (x : EReal))) atTop (𝓝 0) :=
      (tendsto_zero_iff_abs_tendsto_zero
        (fun t : ℝ≥0 ↦ (∫ y, f y ∂π) - (∫ ω, f ((ω.1 t).toReal) ∂P (x : EReal)))).mpr hDiff
    have hB_tendsto : Tendsto (fun t : ℝ≥0 ↦ ∫ ω, f ((ω.1 t).toReal) ∂P (x : EReal))
        atTop (𝓝 (∫ y, f y ∂π)) := by
      have h1 : Tendsto (fun t : ℝ≥0 ↦ (∫ y, f y ∂π) -
          ((∫ y, f y ∂π) - (∫ ω, f ((ω.1 t).toReal) ∂P (x : EReal)))) atTop
          (𝓝 ((∫ y, f y ∂π) - 0)) :=
        tendsto_const_nhds.sub hDiff'
      simpa using h1
    simpa [h] using hB_tendsto
  · have hnotfin : ¬ (ν I < ∞) := by
      rw [hinf]
      exact fun h ↦ lt_irrefl _ h
    have hnotpos : ¬ IsPositiveRecurrentDiffusion I P := fun hpos ↦ hnotfin (h12.mpr hpos)
    by_contra hnull
    exact hnotpos ⟨hr, hnull⟩

end LineLimit

/-- [kallenberg2021], Theorem 33.15, case `(-∞, ∞)`: the diffusion is `ν`-ergodic if `ν` is bounded,
and otherwise null-recurrent. -/
theorem isErgodicDiffusion_or_isNullRecurrentDiffusion_line (hP : IsRegularDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) (hI : interior I = Set.univ) :
    (ν I < ∞ → IsErgodicDiffusion I P ν) ∧ (ν I = ∞ → IsNullRecurrentDiffusion I P) := by
  have hIuniv : I = Set.univ := by
    apply Set.Subset.antisymm
    · exact Set.subset_univ _
    · rw [← hI]
      exact interior_subset
  have hs : IsOnNaturalScale I P := isOnNaturalScale_of_isTimeChangeMeasure hP hν
  have hclosed : IsClosed I := by
    rw [hIuniv]
    exact isClosed_univ
  have hrefl : ∀ e ∈ closure I \ interior I, IsReflectingPoint P (e : EReal) := by
    intro e he
    have hempty : closure I \ interior I = ∅ := by
      rw [hI, hIuniv, closure_univ, Set.sdiff_self]
    rw [hempty] at he
    exact (Set.notMem_empty e he).elim
  have hr : IsRecurrentDiffusion I P := (NaturalReturn.classify hP hs).mpr ⟨hclosed, hrefl⟩
  exact LineLimit.dichotomy hP hr hν

end Kallenberg.Internal.OneDimensionalDiffusions
