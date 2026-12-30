/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.PointProcesses.PoissonIntegralChecks
public import Kallenberg.Internal.PointProcesses.CompensatorFromIncrements
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.LevyProcesses.LebesgueTime

/-! # The compensator of a unit rate Poisson process

A Poisson process on the half-line with intensity `c` times the Lebesgue measure is stationary. On
the completed probability space, a unit rate Poisson process agrees almost surely with a simple
point process whose compensator is the Lebesgue measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

/-! ### Stationarity -/

/-- A random element keeps its law on the completed probability space. -/
lemma hasLaw_completion {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {μ : Measure β} {f : Ω → β} (h : HasLaw f μ P) :
    @HasLaw (NullMeasurableSpace Ω P) β NullMeasurableSpace.instMeasurableSpace _ f μ
      P.completion := by
  exact ⟨Kallenberg.Internal.BrownianCalculus.aemeasurable_completion h.aemeasurable,
    (Kallenberg.Internal.BrownianCalculus.map_completion_eq P h.aemeasurable).trans h.map_eq⟩

/-- The image in `ℝ` of `c` times the Lebesgue measure of `ℝ≥0` is `c` times the Lebesgue measure
restricted to `[0, ∞)`. -/
private lemma map_coe_smul_lebesgue (c : ℝ≥0) :
    (c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ) =
      (c : ℝ≥0∞) • volume.restrict (Set.Ici (0 : ℝ)) := by
  rw [Measure.map_smul _ measurable_coe_nnreal_real.aemeasurable,
    Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_map_coe, ENNReal.smul_def]

/-- For `t ≥ 0`, the future after `t` of `c` times the Lebesgue measure on `[0, ∞)` is `c` times the
Lebesgue measure of `ℝ≥0`. -/
private lemma futureFrom_smul_lebesgue {c : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t) :
    (c • volume.restrict (Set.Ici (0 : ℝ))).futureFrom t = c • lebesgueNNReal := by
  apply Measure.ext
  intro B hB
  have hBimg : MeasurableSet ((fun x : ℝ≥0 ↦ (x : ℝ) + t) '' B) :=
    (Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_add_const t).measurableSet_image.mpr hB
  rw [(Kallenberg.Internal.Renewal.futureFrom_apply _ t hB).1, Measure.smul_apply, smul_eq_mul,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hBimg]
  have hsub : (fun x : ℝ≥0 ↦ (x : ℝ) + t) '' B ⊆ Set.Ici (0 : ℝ) := by
    rintro y ⟨x, -, rfl⟩
    exact Set.mem_Ici.mpr (by have := x.coe_nonneg; linarith)
  rw [Set.inter_eq_left.mpr hsub]
  congr 1
  calc volume ((fun x : ℝ≥0 ↦ (x : ℝ) + t) '' B) =
        (volume : Measure ℝ).futureFrom t B :=
      (Kallenberg.Internal.Renewal.futureFrom_apply volume t hB).1.symm
    _ = lebesgueNNReal B := by rw [Kallenberg.Internal.Renewal.futureFrom_volume t]

/-- The future after `t` of `c` times the Lebesgue measure of `ℝ≥0`, seen in `ℝ`, is the same
measure. -/
private lemma futureFrom_map_coe_smul (c t : ℝ≥0) :
    (((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)).futureFrom (t : ℝ)) =
      c • lebesgueNNReal := by
  rw [map_coe_smul_lebesgue, futureFrom_smul_lebesgue t.coe_nonneg, ← ENNReal.smul_def]

/-- The future after `t` of a Poisson process with intensity `c` times the Lebesgue measure is again
such a process. -/
lemma isPoissonProcess_futureFrom {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : Ω → Measure ℝ≥0} {c : ℝ≥0}
    (hpois : IsPoissonProcess ξ (c • lebesgueNNReal) P) (t : ℝ≥0) :
    IsPoissonProcess (fun ω ↦ ((ξ ω).map ((↑) : ℝ≥0 → ℝ)).futureFrom (t : ℝ))
      (c • lebesgueNNReal) P := by
  have : SigmaFinite (c • lebesgueNNReal) := by
    have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
    infer_instance
  have mapSigmaFinite : SigmaFinite ((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)) :=
    Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.sigmaFinite_map
  have hreal : IsPoissonProcess (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ))
      ((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)) P :=
    Kallenberg.Internal.PointProcesses.isPoissonProcess_map_of_measurable measurable_coe_nnreal_real hpois
  refine ⟨(Kallenberg.Internal.Renewal.measurable_futureFrom (t : ℝ)).comp hreal.measurable,
    inferInstance, ?_, ?_⟩
  · intro B hB hfin
    let A : Set ℝ := (fun x : ℝ≥0 ↦ (x : ℝ) + (t : ℝ)) '' B
    have hA : MeasurableSet A :=
      (Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_add_const (t : ℝ)).measurableSet_image.mpr hB
    have hμA : ((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)) A =
        (c • lebesgueNNReal) B := by
      rw [← (Kallenberg.Internal.Renewal.futureFrom_apply _ (t : ℝ) hB).1,
        futureFrom_map_coe_smul]
    have hfinA : ((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)) A ≠ ∞ := by
      rw [hμA]
      exact hfin
    have hl := hreal.hasLaw_apply A hA hfinA
    simpa only [Kallenberg.Internal.Renewal.futureFrom_apply_eq_image, hμA] using hl
  · intro n B hB hfin hdisj
    let A : Fin n → Set ℝ := fun i ↦ (fun x : ℝ≥0 ↦ (x : ℝ) + (t : ℝ)) '' B i
    have hA : ∀ i, MeasurableSet (A i) := fun i ↦
      (Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_add_const (t : ℝ)).measurableSet_image.mpr
        (hB i)
    have hμA : ∀ i, ((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)) (A i) =
        (c • lebesgueNNReal) (B i) := by
      intro i
      rw [← (Kallenberg.Internal.Renewal.futureFrom_apply _ (t : ℝ) (hB i)).1,
        futureFrom_map_coe_smul]
    have hfinA : ∀ i, ((c • lebesgueNNReal).map ((↑) : ℝ≥0 → ℝ)) (A i) ≠ ∞ := by
      intro i
      rw [hμA]
      exact hfin i
    have hdA : Pairwise (Function.onFun Disjoint A) := by
      intro i j hij
      exact Set.disjoint_image_of_injective
        (Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_add_const (t : ℝ)).injective
        (hdisj hij)
    simpa only [Kallenberg.Internal.Renewal.futureFrom_apply_eq_image] using
      hreal.iIndepFun_apply n A hA hfinA hdA

/-- A Poisson process with intensity `c` times the Lebesgue measure is stationary on the half-line.
-/
lemma isStationaryOnHalfLine_of_isPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} {c : ℝ≥0}
    (hpois : IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P := by
  intro t
  exact Kallenberg.Internal.PointProcesses.identDistrib_of_isPoissonProcess
    (isPoissonProcess_futureFrom hpois t) (isPoissonProcess_futureFrom hpois 0)

/-! ### The unit compensator -/

/-- On the completed probability space, a Poisson process with Lebesgue intensity agrees almost
surely with a simple point process whose compensator, for some filtration, is the Lebesgue measure.
-/
lemma exists_isTimeCompensator_lebesgueNNReal_of_isPoissonProcess
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {ζ : Ω' → Measure ℝ≥0}
    (hζ : IsPoissonProcess ζ lebesgueNNReal P') :
    ∃ (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω' P')))
      (ξ' : NullMeasurableSpace Ω' P' → Measure ℝ≥0),
      IsProbabilityMeasure P'.completion ∧
      IsTimeCompensator 𝓕 P'.completion ξ' (fun _ => lebesgueNNReal) ∧
      (∀ ω, (ξ' ω).IsSimplePointMeasure) ∧
      (∀ᵐ ω : NullMeasurableSpace Ω' P' ∂P'.completion, ξ' ω = ζ ω) := by
  have hP' : IsProbabilityMeasure P' := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hζ
  have hbfLeb : lebesgueNNReal.IsBoundedlyFinite :=
    Kallenberg.Internal.LevyProcesses.isBoundedlyFinite_lebesgueNNReal
  have hPc : IsProbabilityMeasure P'.completion := ⟨by change P' Set.univ = 1; simp⟩
  have hpoint : IsPointProcess ζ P' := isPointProcess_of_isPoissonProcess hζ
  have hζ1 : IsPoissonProcess ζ ((1 : ℝ≥0) • lebesgueNNReal) P' := by simpa using hζ
  have hsimple₀ : ∀ᵐ ω ∂P', (ζ ω).IsSimplePointMeasure :=
    Kallenberg.Internal.JumpProcess.ae_isSimplePointMeasure_of_isPoissonProcess hζ1
  have hst : IsStationaryOnHalfLine (fun ω ↦ (ζ ω).map ((↑) : ℝ≥0 → ℝ)) P' :=
    isStationaryOnHalfLine_of_isPoissonProcess hζ1
  obtain ⟨c, hcomp₀⟩ := Kallenberg.Internal.PointProcesses.isCompensator_of_isPoissonProcess
    hpoint hsimple₀ hst ⟨1, hζ1⟩
  let ξ : Ω' → Measure ℝ≥0 := Kallenberg.Internal.PointProcesses.goodVersion ζ
  let ξ' : NullMeasurableSpace Ω' P' → Measure ℝ≥0 := ξ
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω' P')) :=
    (Filtration.ofTimeMeasure ζ hζ.measurable).augmentation P'
  have hright : 𝓕.IsRightContinuous := (Kallenberg.Internal.Martingale.augmentation_isLeast _ P').1.1
  have hcomplete : 𝓕.IsCompleteFor P'.completion :=
    (Kallenberg.Internal.Martingale.augmentation_isLeast _ P').1.2.1
  have h0 : ∀ᵐ ω ∂P', ζ ω {0} = 0 :=
    Kallenberg.Internal.PointProcesses.ae_measure_singleton_zero_of_bind hζ.measurable 0
      (Kallenberg.Internal.PointProcesses.bind_singleton_eq_zero_of_isStationaryOnHalfLine
        hpoint.toIsRandomMeasure hst 0)
  have hξξ₀ : ∀ᵐ ω ∂P', ξ ω = ζ ω :=
    Kallenberg.Internal.PointProcesses.goodVersion_eq_ae hpoint hsimple₀ h0
  have hξξ₀' : ∀ᵐ ω : NullMeasurableSpace Ω' P' ∂P'.completion, ξ' ω = ζ ω := hξξ₀
  have hξmeas' : Measurable ξ' :=
    (Kallenberg.Internal.PointProcesses.goodVersion_measurable hζ.measurable).nullMeasurable.measurable'
  have hξtime : IsTimeRandomMeasure ξ' := {
    measurable := hξmeas'
    measure_zero := Kallenberg.Internal.PointProcesses.goodVersion_zero_at_zero ζ
    isBoundedlyFinite := fun ω =>
      (Kallenberg.Internal.PointProcesses.goodVersion_isTimeRandomMeasure hζ.measurable).isBoundedlyFinite ω }
  have hadapt : Adapted 𝓕 (massProcess ξ') :=
    Kallenberg.Internal.PointProcesses.massProcess_adapted_of_ae_eq hζ.measurable hξξ₀
  have hXeq : ∀ᵐ ω : NullMeasurableSpace Ω' P' ∂P'.completion, ∀ t : ℝ≥0,
      massProcess ξ' t ω = massProcess ζ t ω := by
    filter_upwards [hξξ₀'] with ω hω t
    simp [massProcess, hω]
  have hXrc : ∀ᵐ ω : NullMeasurableSpace Ω' P' ∂P'.completion,
      IsRightContinuous fun t => massProcess ξ' t ω :=
    ae_of_all _ fun ω => Kallenberg.Internal.PointProcesses.rightContinuous_Ioc_toReal_of_isBoundedlyFinite
      (hξtime.isBoundedlyFinite ω)
  have hcomp_c : IsCompensator 𝓕 P'.completion (massProcess ξ')
      (fun t (_ : NullMeasurableSpace Ω' P') => (c : ℝ) * (t : ℝ)) :=
    Kallenberg.Internal.PointProcesses.isCompensator_of_ae_eq hcomplete hcomp₀ hXeq hXrc
  have hmean_comp : ∫ ω : NullMeasurableSpace Ω' P', massProcess ξ' 1 ω ∂P'.completion = (c : ℝ) := by
    have hmean := Kallenberg.Internal.PointProcesses.integral_exp_leftLim_eq_of_isCompensator
      hright hcomplete hξtime hadapt c hcomp_c 0 le_rfl 0 1 zero_le Set.univ MeasurableSet.univ
    simpa [massProcess, measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc] using hmean
  have hlaw_one : HasLaw (fun ω : NullMeasurableSpace Ω' P' => ξ' ω (Set.Ioc 0 1))
      ((poissonMeasure (1 * (1 - 0))).map fun n : ℕ => (n : ℝ≥0∞)) P'.completion := by
    have hl := hasLaw_completion
      (Kallenberg.Internal.JumpProcess.hasLaw_Ioc_of_isPoissonProcess (c := (1 : ℝ≥0)) hζ1 0 1)
    exact hl.congr (hξξ₀'.mono fun ω hω => by simp [hω])
  have hlin_one : ∫⁻ ω : NullMeasurableSpace Ω' P', ξ' ω (Set.Ioc 0 1) ∂P'.completion = 1 := by
    have hl := hlaw_one.lintegral_comp aemeasurable_id
    simpa using hl.trans (Kallenberg.Internal.PointProcesses.lintegral_map_poissonMeasure (1 * (1 - 0)))
  have hmean_pois : ∫ ω : NullMeasurableSpace Ω' P', massProcess ξ' 1 ω ∂P'.completion = 1 := by
    have hmeas : Measurable (massProcess ξ' 1) :=
      ENNReal.measurable_toReal.comp ((Measure.measurable_coe measurableSet_Ioc).comp hξmeas')
    change (∫ ω : NullMeasurableSpace Ω' P', (ξ' ω (Set.Ioc 0 1)).toReal ∂P'.completion) = 1
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => ENNReal.toReal_nonneg) hmeas.aestronglyMeasurable]
    have hof : ∀ ω : NullMeasurableSpace Ω' P',
        ENNReal.ofReal ((ξ' ω (Set.Ioc 0 1)).toReal) = ξ' ω (Set.Ioc 0 1) := by
      intro ω
      exact ENNReal.ofReal_toReal
        ((hξtime.isBoundedlyFinite ω).measure_lt_top_of_isBounded
          (Metric.isBounded_Ioc 0 1)).ne
    rw [lintegral_congr hof]
    simpa using congrArg ENNReal.toReal hlin_one
  have hc : c = 1 := by
    have hreal : (c : ℝ) = 1 := by rw [← hmean_comp, hmean_pois]
    exact_mod_cast hreal
  subst c
  let ζh : NullMeasurableSpace Ω' P' → Measure ℝ≥0 := fun _ => lebesgueNNReal
  have hpath : pathMeasure (fun t : ℝ≥0 => (t : ℝ)) = lebesgueNNReal :=
    Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal
  have hAinc : IsIncreasingProcess 𝓕
      (fun (t : ℝ≥0) (_ : NullMeasurableSpace Ω' P') => (t : ℝ)) := by
    simpa using Kallenberg.Internal.PointProcesses.isIncreasingProcess_const_mul_time (𝓕 := 𝓕) (1 : ℝ≥0)
  have hζh_time_mass := (Kallenberg.Internal.Compensator.isTimeRandomMeasure_pathMeasure_and_massProcess).1
    (fun (t : ℝ≥0) (_ : NullMeasurableSpace Ω' P') => (t : ℝ)) hAinc
  have hζh_time : IsTimeRandomMeasure ζh := by
    simpa [ζh, hpath] using hζh_time_mass.1
  have hζh_mass : massProcess ζh = fun (t : ℝ≥0) (_ : NullMeasurableSpace Ω' P') => (t : ℝ) := by
    simpa [ζh, hpath] using hζh_time_mass.2
  have hcomp_unit : IsCompensator 𝓕 P'.completion (massProcess ξ')
      (fun (t : ℝ≥0) (_ : NullMeasurableSpace Ω' P') => (t : ℝ)) := by
    simpa using hcomp_c
  have htc : IsTimeCompensator 𝓕 P'.completion ξ' ζh :=
    ⟨hξtime, hζh_time, by rw [hζh_mass]; exact hcomp_unit⟩
  refine ⟨𝓕, ξ', hPc, htc, fun ω => Kallenberg.Internal.PointProcesses.goodVersion_isSimplePointMeasure ζ ω, hξξ₀'⟩

end Kallenberg.Internal.StochasticIntegrators
