/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.SegmentFlip
public import Kallenberg.Internal.PotentialTheory.WindowCharge
public import Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
-- `import all` for the private `measurableSet_lt_domainExitTime_pathRightCont`
import all Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
-- `import all` for the private `measurableSet_window`, `shift_window`
import all Kallenberg.Internal.PotentialTheory.WindowCharge
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! # Auxiliary results: Reversed prefix window integral

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.LastExitReversal`.

The main lemma `reversed` starts the path from the normalized terminal window `WindowCharge.rate`
and weights it by the Green potential of `ρ` at a fixed time `T`. As the length of the window tends
to `0`, the integral of a finite-dimensional test converges to the integral, under the initial
measure `ρ`, of the same test on the path reversed at its last exit time. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.PotentialTheory.ShiftWindow

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D K : Set (EuclideanSpace ℝ (Fin d))}

/-- The Markov property at the time `T`: a finite-dimensional test up to the time `T`, on the paths
that stay in `D`, weighted by `WindowCharge.rate` at the time `T`, is the normalized test on the
event that the last exit time lies in `(T, T + e]`. -/
private lemma lintegral_mul_rate (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hK : IsClosed K) {ι : Type} [Fintype ι] (v : ι → ℝ≥0)
    (T : ℝ≥0) (hv : ∀ i, v i ≤ T) (f : (ι → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ≥0) (e : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < domainExitTime D ω}, (f (fun i ↦ ω.1 (v i)) : ℝ≥0∞) * WindowCharge.rate Q D K e (ω.1 T) ∂Q x =
      ∫⁻ ω, (e : ℝ≥0∞)⁻¹ * {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑(T + e)}.indicator
        (fun ω ↦ (f (fun i ↦ ω.1 (v i)) : ℝ≥0∞)) ω ∂Q x := by
  have hS := measurableSet_lt_domainExitTime_pathRightCont hD T
  have hS' : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (T : WithTop ℝ≥0) < domainExitTime D ω} :=
    measurableSet_lt measurable_const (measurable_domainExitTime hD)
  have hfc : Measurable fun z : ι → EuclideanSpace ℝ (Fin d) ↦ (f z : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hP : Measurable[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous T]
      fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ (f (fun i ↦ ω.1 (v i)) : ℝ≥0∞) :=
    hfc.comp ((@measurable_pi_iff _ _ _ (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous T) _ _).2 fun i ↦
      (Internal.LocalTime.adapted_pathRightCont (v i)).mono ((Filtration.pathRightCont Continuous).mono (hv i)) le_rfl)
  let J : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun ω ↦
    (e : ℝ≥0∞)⁻¹ * {ω | 0 < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑e}.indicator 1 ω
  have hW : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | 0 < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑e} :=
    WindowCharge.measurableSet_window hD hK 0 e
  have hJ : Measurable J := (measurable_one.indicator hW).const_mul _
  have hJQ : ∀ y, ∫⁻ w, J w ∂Q y = WindowCharge.rate Q D K e y := fun y ↦ by
    rw [lintegral_const_mul _ (measurable_one.indicator hW), lintegral_indicator_one hW]
    rfl
  have h := SegmentFlip.mark hQ x T (hP.indicator hS) hJ
  simp_rw [hJQ] at h
  rw [← lintegral_indicator hS']
  refine Eq.trans (lintegral_congr fun ω ↦ ?_) (h.symm.trans (lintegral_congr fun ω ↦ ?_))
  · simp only [Set.indicator_apply]
    split_ifs <;> simp
  · have hiff := WindowCharge.shift_window D K ω T 0 e
    simp only [add_zero, zero_add, WithTop.coe_zero] at hiff
    change _ ↔ ω ∈ {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      (T : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑(T + e)} at hiff
    simp only [J]
    by_cases h1: ω ∈ {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (T : WithTop ℝ≥0) < domainExitTime D ω}
    · by_cases h2 : ω.shift T ∈ {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          0 < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑e}
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem (hiff.1 ⟨h1, h2⟩), Pi.one_apply, mul_one,
          mul_comm]
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem fun h ↦ h2 (hiff.2 h).2, mul_zero, mul_zero]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun h ↦ h1 (hiff.2 h).1, mul_zero, zero_mul]

/-- The reversed prefix integral for a window of length `e` is the normalized occupation of the
terminal window that precedes the last exit time by more than `T` and at most `T + e`. -/
private lemma prefix_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hK : IsClosed K) (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ρ] (hρ : ρ Dᶜ = 0) {ι : Type} [Fintype ι] (u : ι → ℝ≥0) (T : ℝ≥0) (hu : ∀ i, u i ≤ T)
    (f : (ι → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ≥0) (e : ℝ≥0) :
    ∫⁻ y in D, WindowCharge.rate Q D K e y * ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < domainExitTime D ω},
        (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) * greenPotential Q D ρ (ω.1 T) ∂Q y =
      (e : ℝ≥0∞)⁻¹ * ∫⁻ s, ∫⁻ ω in {ω | (↑(s + T) : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑(s + T + e)},
        (f (fun i ↦ ω.1 (s + (T - u i))) : ℝ≥0∞) ∂ρ.bind Q ∂lebesgueNNReal := by
  have hfc : Measurable fun z : ι → EuclideanSpace ℝ (Fin d) ↦ (f z : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hW := WindowCharge.measurableSet_window (D := D) (K := K) hD hK T (T + e)
  let I : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω ≤ ↑(T + e)}.indicator
      fun ω ↦ (f (fun i ↦ ω.1 (T - u i)) : ℝ≥0∞)
  have hI : Measurable I :=
    (hfc.comp (measurable_pi_iff.2 fun i ↦ Internal.LocalTime.measurable_continuousPath_eval (T - u i))).indicator hW
  have hG0 : ∀ x ∉ D, greenPotential Q D ρ x = 0 := fun x hx ↦
    (lintegral_congr fun y ↦ GreenSymmetry.greenFunction_eq_zero_of_notMem Q D x y (Or.inl hx)).trans lintegral_zero
  rw [← SegmentFlip.flip hQ hD u T hu f (measurable_greenPotential hQ hD ρ) (WindowCharge.meas Q hD hK e)]
  simp_rw [lintegral_mul_rate hQ hD hK (fun i ↦ T - u i) T (fun i ↦ tsub_le_self) f e]
  rw [← lintegral_indicator hD.measurableSet]
  have hdrop : ∀ x, D.indicator (fun x ↦ greenPotential Q D ρ x * ∫⁻ ω, (e : ℝ≥0∞)⁻¹ * I ω ∂Q x) x =
      greenPotential Q D ρ x * ∫⁻ ω, (e : ℝ≥0∞)⁻¹ * I ω ∂Q x := fun x ↦ by
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hG0 x hx, zero_mul]
  refine (lintegral_congr hdrop).trans ?_
  have hpull : ∀ x, greenPotential Q D ρ x * ∫⁻ ω, (e : ℝ≥0∞)⁻¹ * I ω ∂Q x =
      (e : ℝ≥0∞)⁻¹ * (greenPotential Q D ρ x * ∫⁻ ω, I ω ∂Q x) := fun x ↦ by
    rw [lintegral_const_mul _ hI, mul_left_comm]
  have hm : Measurable fun x ↦ greenPotential Q D ρ x * ∫⁻ ω, I ω ∂Q x :=
    (measurable_greenPotential hQ hD ρ).mul hI.lintegral_kernel
  rw [lintegral_congr hpull, lintegral_const_mul _ hm, ← WindowCharge.occupy hQ hD ρ hρ hI]
  congr 1
  refine lintegral_congr fun s ↦ ?_
  rw [← lintegral_indicator (measurableSet_lt measurable_const (measurable_domainExitTime hD)),
    ← lintegral_indicator (WindowCharge.measurableSet_window hD hK (s + T) (s + T + e))]
  refine lintegral_congr fun ω ↦ ?_
  have hval : ∀ i, (ω.shift s).1 (T - u i) = ω.1 (s + (T - u i)) := fun i ↦ congrArg ω.1 (add_comm _ _)
  simp only [I, Set.indicator_apply, Set.mem_ofPred_eq, hval]
  rw [← ite_and]
  exact if_congr (WindowCharge.shift_window D K ω s T e) rfl rfl

/-- Reversed prefix window integral from the normalized terminal window `WindowCharge.rate Q D K e`
and weight the paths that stay in `D` until the time `T` by the Green potential of `ρ` at the time
`T`. As `e → 0`, the integral of a finite-dimensional test at times `u i ≤ T` converges to the
integral, under the initial measure `ρ`, of the same test on the path reversed at its last exit time
`γ` from `K`, on the event `T < γ < ⊤`. Neither the regularity of `K` nor that `D` is Greenian is
needed. -/
theorem reversed (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hK : IsCompact K)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] (hρ : ρ Dᶜ = 0) {ι : Type} [Fintype ι] (u : ι → ℝ≥0) (T : ℝ≥0)
    (hu : ∀ i, u i ≤ T) (f : (ι → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ≥0) :
    Tendsto (fun e ↦ ∫⁻ y in D, WindowCharge.rate Q D K e y *
        ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < domainExitTime D ω}, (f (fun i ↦ ω.1 (u i)) : ℝ≥0∞) * greenPotential Q D ρ (ω.1 T) ∂Q y)
      (𝓝[>] 0)
      (𝓝 (∫⁻ ω in {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤},
        (f (fun i ↦ ω.1 ((lastExitTime D K ω).untopD 0 - u i)) : ℝ≥0∞) ∂ρ.bind Q)) := by
  have hM : IsMarkovKernel Q := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hlast : Measurable (lastExitTime D K) := RandomEvaluation.last hD hK.isClosed
  have hcont : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      Continuous fun s : ℝ≥0 ↦ (f (fun i ↦ ω.1 (s + (T - u i))) : ℝ≥0∞) := fun ω ↦
    ENNReal.continuous_coe.comp (f.continuous.comp (continuous_pi fun i ↦ ω.2.comp (continuous_id.add continuous_const)))
  have hmeas : ∀ s : ℝ≥0, Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      (f (fun i ↦ ω.1 (s + (T - u i))) : ℝ≥0∞) := fun s ↦
    f.continuous.measurable.coe_nnreal_ennreal.comp
      (measurable_pi_iff.2 fun i ↦ Internal.LocalTime.measurable_continuousPath_eval (s + (T - u i)))
  have h := WindowLimit.limit hD hK.isClosed (ρ.bind Q) T (fun s ω ↦ (f (fun i ↦ ω.1 (s + (T - u i))) : ℝ≥0∞))
    (measurable_uncurry_of_continuous_of_measurable hcont hmeas) (M := nndist f 0)
    (fun s ω ↦ ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _))
    (ae_of_all _ fun ω _ _ ↦ (hcont ω).continuousAt)
  have hlim : ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤},
        (f (fun i ↦ ω.1 ((lastExitTime D K ω).untopD 0 - T + (T - u i))) : ℝ≥0∞) ∂ρ.bind Q =
      ∫⁻ ω in {ω | (T : WithTop ℝ≥0) < lastExitTime D K ω ∧ lastExitTime D K ω < ⊤},
        (f (fun i ↦ ω.1 ((lastExitTime D K ω).untopD 0 - u i)) : ℝ≥0∞) ∂ρ.bind Q := by
    refine setLIntegral_congr_fun ((measurableSet_lt measurable_const hlast).inter (measurableSet_lt hlast measurable_const))
      fun ω hω ↦ ?_
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 hω.2.ne
    have hTg : T < g := WithTop.coe_lt_coe.1 (hg ▸ hω.1)
    simp only [← hg, WithTop.untopD_coe, tsub_add_tsub_cancel hTg.le (hu _)]
  rw [← hlim]
  exact h.congr fun e ↦ (prefix_eq hQ hD hK.isClosed ρ hρ u T hu f e).symm

end Kallenberg.Internal.PotentialTheory.ShiftWindow
