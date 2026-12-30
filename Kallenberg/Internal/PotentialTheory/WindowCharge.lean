/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.WindowLimit
public import Kallenberg.Internal.PotentialTheory.FiniteLastExit
public import Kallenberg.Internal.PotentialTheory.GreenSymmetry
public import Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
-- `import all` for the private `measurableSet_lt_domainExitTime_pathRightCont`
import all Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Auxiliary results: Terminal windows under an initial measure

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.EquilibriumMeasures`.

The rate `rate Q D K e y` is the probability, under the law started at `y`, that the last exit time
from `K` lies in `(0, e]`, divided by `e`. Under a finite initial measure `ρ` carried by `D`, the
measures with density `greenPotential Q D ρ * rate Q D K e` converge, as `e → 0`, to the quitting
law `ρ.bind (quittingKernel Q D K)`, on bounded functions that are continuous at the points of the
boundary of `K`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.WindowCharge

section Rate

variable {E : Type*}

/-- The probability, under the law `Q y`, that the last exit time from `K` before the exit from `D`
lies in `(0, e]`, divided by `e`. Meant for `e > 0`. -/
noncomputable def rate [TopologicalSpace E] [MeasurableSpace E] (Q : Kernel E (ContinuousPath E)) (D K : Set E) (e : ℝ≥0) (y : E) :
    ℝ≥0∞ :=
  (e : ℝ≥0∞)⁻¹ * Q y {ω | 0 < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑e}

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {D K : Set E}

/-- The event that the last exit time lies in `(a, b]` is measurable. -/
private lemma measurableSet_window (hD : IsOpen D) (hK : IsClosed K) (a b : ℝ≥0) :
    MeasurableSet {ω : ContinuousPath E | (a : WithTop ℝ≥0) < lastExitTime D K ω ∧
      lastExitTime D K ω ≤ ↑b} :=
  (measurableSet_lt measurable_const (RandomEvaluation.last hD hK)).inter
    (measurableSet_le (RandomEvaluation.last hD hK) measurable_const)

/-- For an open set `D` and a closed set `K`, the function `rate Q D K e` of the starting point is
measurable. -/
theorem meas (Q : Kernel E (ContinuousPath E)) (hD : IsOpen D) (hK : IsClosed K) (e : ℝ≥0) : Measurable (rate Q D K e) :=
  (Q.measurable_coe (measurableSet_window hD hK 0 e)).const_mul _

end Rate

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D K : Set (EuclideanSpace ℝ (Fin d))}

/-- Occupation identity under an initial measure `ρ` carried by `D`: the integral of `J` over the
path shifted by `s`, on the event that the path has not left `D` at the time `s`, integrated in `s`,
is the integral of `y ↦ E_y J` for the measure with density `greenPotential Q D ρ`. -/
theorem occupy (hQ : IsBrownianFamily Q) (hD : IsOpen D) (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] (hρ : ρ Dᶜ = 0)
    {J : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hj : Measurable J) :
    (∫⁻ s, ∫⁻ ω in {ω | (s : WithTop ℝ≥0) < domainExitTime D ω}, J (ω.shift s) ∂ρ.bind Q ∂lebesgueNNReal) =
      ∫⁻ y, greenPotential Q D ρ y * ∫⁻ w, J w ∂Q y := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hM : IsMarkovKernel Q := hT.isMarkovKernel
  let u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ ∫⁻ w, J w ∂Q y
  have hu : Measurable u := hj.lintegral_kernel
  have hS : ∀ s : ℝ≥0, MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (s : WithTop ℝ≥0) < domainExitTime D ω} :=
    fun s ↦ measurableSet_lt measurable_const (measurable_domainExitTime hD)
  -- the joint survival event and the joint integrand
  let S : Set (ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d))) := {p | (p.1 : WithTop ℝ≥0) < domainExitTime D p.2}
  have hSm : MeasurableSet S :=
    measurableSet_lt (WithTop.measurable_coe.comp measurable_fst) ((measurable_domainExitTime hD).comp measurable_snd)
  let G : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun s ω ↦ S.indicator (fun p ↦ u (p.2.1 p.1)) (s, ω)
  have hG : Measurable (Function.uncurry G) :=
    (hu.comp (measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
      (fun ω ↦ ω.2) Internal.LocalTime.measurable_continuousPath_eval)).indicator hSm
  -- the Markov property at the time `s`
  have hmarkov : ∀ s : ℝ≥0, ∫⁻ ω in {ω | (s : WithTop ℝ≥0) < domainExitTime D ω}, J (ω.shift s) ∂ρ.bind Q =
      ∫⁻ ω, G s ω ∂ρ.bind Q := fun s ↦ by
    have hsh : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ J (ω.shift s) :=
      hj.comp (Internal.LocalTime.measurable_continuousPath_shift measurable_const)
    have hGs : Measurable (G s) := hG.comp measurable_prodMk_left
    rw [← lintegral_indicator (hS s), Measure.lintegral_bind Q.aemeasurable (hsh.indicator (hS s)).aemeasurable,
      Measure.lintegral_bind Q.aemeasurable hGs.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [lintegral_indicator (hS s),
      hT.setLIntegral_shift_const x s (measurableSet_lt_domainExitTime_pathRightCont hD s) hj, ← lintegral_indicator (hS s)]
    rfl
  have hG' : Measurable fun ω ↦ ∫⁻ s, G s ω ∂lebesgueNNReal := Measurable.lintegral_prod_left' hG
  have hg : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ greenFunction Q D p.1 p.2 * u p.2 :=
    (measurable_greenFunction hQ hD).mul (hu.comp measurable_snd)
  have hρD : ∀ᵐ x ∂ρ, x ∈ D := hρ
  calc
    _ = ∫⁻ s, ∫⁻ ω, G s ω ∂ρ.bind Q ∂lebesgueNNReal := lintegral_congr hmarkov
    _ = ∫⁻ ω, ∫⁻ s, G s ω ∂lebesgueNNReal ∂ρ.bind Q := lintegral_lintegral_swap hG.aemeasurable
    _ = ∫⁻ x, ∫⁻ ω, ∫⁻ s, G s ω ∂lebesgueNNReal ∂Q x ∂ρ := Measure.lintegral_bind Q.aemeasurable hG'.aemeasurable
    _ = ∫⁻ x, ∫⁻ y, greenFunction Q D x y * u y ∂volume ∂ρ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hρD] with x hx
      rw [← (lintegral_lintegral_lt_domainExitTime_eq_greenPotential hQ hD hu hx).1]
      refine lintegral_congr fun ω ↦ ?_
      rw [← lintegral_indicator (measurableSet_lt WithTop.measurable_coe measurable_const)]
      rfl
    _ = ∫⁻ y, ∫⁻ x, greenFunction Q D x y * u y ∂ρ ∂volume := lintegral_lintegral_swap hg.aemeasurable
    _ = _ := by
      refine lintegral_congr fun y ↦ ?_
      have hy : Measurable fun x ↦ greenFunction Q D x y := (measurable_greenFunction hQ hD).comp measurable_prodMk_right
      rw [lintegral_mul_const _ hy]
      simp_rw [greenFunction_comm hQ hD _ y]
      rfl

/-- The time cuts agree: the path is in `D` until after `s` and the shifted path has its last exit
time in `(t, t + e]` iff the last exit time lies in `(s + t, s + t + e]`. -/
private lemma shift_window (D K : Set (EuclideanSpace ℝ (Fin d))) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (s t e : ℝ≥0) :
    ((s : WithTop ℝ≥0) < domainExitTime D ω ∧ (t : WithTop ℝ≥0) < lastExitTime D K (ω.shift s) ∧
        lastExitTime D K (ω.shift s) ≤ ↑(t + e)) ↔
      (↑(s + t) : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑(s + t + e) := by
  have h0 := LastVisits.add_lt_lastExitTime_iff D K ω s t
  have he := LastVisits.add_lt_lastExitTime_iff D K ω s (t + e)
  rw [h0, add_assoc, ← not_lt, ← not_lt, he]
  tauto

/-- For a measurable `f`, the integral of `f * rate Q D K e` for the measure with density
`greenPotential Q D ρ` is the normalized occupation of the terminal window of length `e`. -/
private lemma lintegral_rate_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hK : IsClosed K) (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ρ] (hρ : ρ Dᶜ = 0) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) (e : ℝ≥0) :
    ∫⁻ y, greenPotential Q D ρ y * (f y * rate Q D K e y) =
      (e : ℝ≥0∞)⁻¹ * ∫⁻ s, ∫⁻ ω in {ω | (↑(s + 0) : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑(s + 0 + e)},
        f (ω.1 s) ∂ρ.bind Q ∂lebesgueNNReal := by
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hW : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      0 < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑e} := by
    simpa using measurableSet_window (E := EuclideanSpace ℝ (Fin d)) hD hK 0 e
  let J : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    {ω | 0 < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑e}.indicator fun ω ↦ f (ω.1 0)
  have hJ : Measurable J := (hf.comp (Internal.LocalTime.measurable_continuousPath_eval 0)).indicator hW
  have hJQ : ∀ y, ∫⁻ w, J w ∂Q y = f y * Q y {ω | 0 < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑e} := fun y ↦ by
    rw [lintegral_indicator hW, ← setLIntegral_const]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hT.ae_eval_zero y] with ω hω
    rw [hω]
  have hleft : ∫⁻ y, greenPotential Q D ρ y * (f y * rate Q D K e y) =
      (e : ℝ≥0∞)⁻¹ * ∫⁻ y, greenPotential Q D ρ y * ∫⁻ w, J w ∂Q y := by
    have hm : Measurable fun y ↦ greenPotential Q D ρ y * ∫⁻ w, J w ∂Q y :=
      (measurable_greenPotential hQ hD ρ).mul hJ.lintegral_kernel
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr fun y ↦ ?_
    rw [hJQ, rate]
    ring
  rw [hleft, ← occupy hQ hD ρ hρ hJ]
  congr 1
  refine lintegral_congr fun s ↦ ?_
  have hlast : Measurable (lastExitTime D K) := RandomEvaluation.last hD hK
  have hB : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      (↑(s + 0) : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑(s + 0 + e)} :=
    (measurableSet_lt measurable_const hlast).inter (measurableSet_le hlast measurable_const)
  rw [← lintegral_indicator (measurableSet_lt measurable_const (measurable_domainExitTime hD)), ← lintegral_indicator hB]
  refine lintegral_congr fun ω ↦ ?_
  have hiff : ((s : WithTop ℝ≥0) < domainExitTime D ω ∧ 0 < lastExitTime D K (ω.shift s) ∧
      lastExitTime D K (ω.shift s) ≤ ↑e) ↔
      (↑(s + 0) : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑(s + 0 + e) := by
    simpa only [WithTop.coe_zero, zero_add] using shift_window D K ω s 0 e
  have h0 : (ω.shift s).1 0 = ω.1 s := congrArg ω.1 (zero_add s)
  simp only [J, Set.indicator_apply, Set.mem_ofPred_eq, h0]
  rw [← ite_and]
  exact if_congr hiff rfl rfl

/-- The integral of `f` for the quitting law under the initial measure `ρ`, on path space. -/
private lemma lintegral_bind_quittingKernel (hD : IsOpen D) (hK : IsClosed K) (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂ρ.bind (quittingKernel Q D K) =
      ∫⁻ ω in {ω | 0 < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤}, f (ω.1 ((lastExitTime D K ω).untopD 0)) ∂ρ.bind Q := by
  have hlast : Measurable (lastExitTime D K) := RandomEvaluation.last hD hK
  have hA : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | 0 < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤} :=
    (measurableSet_lt measurable_const hlast).inter (measurableSet_lt hlast measurable_const)
  have hev := RandomEvaluation.eval hlast
  have hfe : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ f (ω.1 ((lastExitTime D K ω).untopD 0)) :=
    hf.comp hev
  rw [← lintegral_indicator hA, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    Measure.lintegral_bind Q.aemeasurable (hfe.indicator hA).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [quittingKernel, dite_eq_left hA, Kernel.map_apply _ hev, Kernel.restrict_apply, lintegral_map hf hev,
    lintegral_indicator hA]

/-- Terminal windows under a finite initial measure `ρ` carried by an open set `D`, for a compact
set `K ⊆ D`: the integrals of a bounded function `f`, continuous at the points of the boundary of
`K`, for the measures with density `greenPotential Q D ρ * rate Q D K e` converge, as `e → 0`, to
its integral for the quitting law `ρ.bind (quittingKernel Q D K)`. The set `D` need not be Greenian,
since the quitting kernel leaves out the paths with an infinite last exit time. -/
theorem tendsto_lintegral_rate (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] (hρ : ρ Dᶜ = 0) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : Measurable f) {M : ℝ≥0} (hb : ∀ y, f y ≤ M) (hc : ∀ y ∈ frontier K, ContinuousAt f y) :
    Tendsto (fun e ↦ ∫⁻ y, greenPotential Q D ρ y * (f y * rate Q D K e y)) (𝓝[>] 0)
      (𝓝 (∫⁻ y, f y ∂ρ.bind (quittingKernel Q D K))) := by
  have hM : IsMarkovKernel Q := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have h := WindowLimit.limit hD hK.isClosed (ρ.bind Q) 0 (fun s ω ↦ f (ω.1 s))
    (hf.comp (measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
      (fun ω ↦ ω.2) Internal.LocalTime.measurable_continuousPath_eval))
    (fun s ω ↦ hb (ω.1 s)) (ae_of_all _ fun ω h0 htop ↦ by
      have hfr := (lastExitTime_lt_domainExitTime_and_mem_frontier hD hK.isClosed hKD h0 htop).2.1
      rw [tsub_zero]
      exact ContinuousAt.comp (f := ω.1) (hc _ hfr) ω.2.continuousAt)
  simp only [tsub_zero, WithTop.coe_zero] at h
  rw [lintegral_bind_quittingKernel hD hK.isClosed ρ hf]
  exact h.congr fun e ↦ (lintegral_rate_eq hQ hD hK.isClosed ρ hρ hf e).symm

end Kallenberg.Internal.PotentialTheory.WindowCharge
