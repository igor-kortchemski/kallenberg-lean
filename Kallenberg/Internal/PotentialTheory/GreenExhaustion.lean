/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.ErgodicTheory.HarrisLebesgue
import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.KilledDensitySymmetry
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Auxiliary results: Pointwise convergence under open exhaustion

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`.

The killed density, the Green function and the Green potential are nondecreasing in the open set,
and they converge along every increasing sequence of open sets, at every pair of points. The
convergence of the densities is first obtained almost everywhere in one variable, from the
convergence of the exit times, and then at every pair by the Chapman-Kolmogorov equation. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}

/-! ### Comparison of two open sets -/

private lemma setLIntegral_killedDensity (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ D) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    ∫⁻ y in s, ENNReal.ofReal (killedDensity Q D t a y) =
      ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}, s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (ω.1 t) ∂Q a := by
  have h := killedTransitionENNReal_eq_lintegral hQ hD ht (f := s.indicator 1) (measurable_one.indicator hs) ha
  rw [killedTransitionENNReal] at h
  rw [h, ← lintegral_indicator hs]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ s <;> simp [hy]

/-- For `t > 0`, the killed density is nondecreasing in the open set, at every pair of points. -/
theorem GreenExhaustion.killedDensity_mono (hQ : IsBrownianFamily Q) {U W : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hW : IsOpen W)
    (hUW : U ⊆ W) {t : ℝ≥0} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) : killedDensity Q U t x y ≤ killedDensity Q W t x y := by
  by_cases hx : x ∈ U
  swap
  · rw [killedDensity_of_notMem_left hx]
    exact killedDensity_nonneg hQ hW ht x y
  by_cases hy : y ∈ U
  swap
  · rw [killedDensity_of_notMem_right x hy]
    exact killedDensity_nonneg hQ hW ht x y
  have hle : (fun z ↦ ENNReal.ofReal (killedDensity Q U t x z)) ≤ᵐ[volume] fun z ↦ ENNReal.ofReal (killedDensity Q W t x z) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_killedDensity_right hQ hU t x).ennreal_ofReal fun s hs _ ↦ ?_
    rw [setLIntegral_killedDensity hQ hU ht hx hs, setLIntegral_killedDensity hQ hW ht (hUW hx) hs]
    exact lintegral_mono_set fun ω hω ↦ lt_of_lt_of_le hω (domainExitTime_le_of_subset hUW ω)
  have h : (fun z ↦ min (killedDensity Q U t x z) (killedDensity Q W t x z)) =ᵐ[volume.restrict U] killedDensity Q U t x := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hle] with z hz
    exact min_eq_left ((ENNReal.ofReal_le_ofReal_iff (killedDensity_nonneg hQ hW ht x z)).1 hz)
  have hcU := continuousOn_killedDensity_right hQ hU ht x
  have hcW := (continuousOn_killedDensity_right hQ hW ht x).mono hUW
  exact min_eq_left_iff.1 (Measure.eqOn_open_of_ae_eq h hU (hcU.inf hcW) hcU hy)

/-- The Green function is nondecreasing in the open set, at every pair of points. -/
theorem GreenExhaustion.greenFunction_mono (hQ : IsBrownianFamily Q) {U W : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hW : IsOpen W)
    (hUW : U ⊆ W) (x y : EuclideanSpace ℝ (Fin d)) : greenFunction Q U x y ≤ greenFunction Q W x y := by
  refine lintegral_mono_ae ?_
  filter_upwards [Kallenberg.Internal.ErgodicTheory.ae_pos_lebesgueNNReal] with t ht
  exact ENNReal.ofReal_le_ofReal (GreenExhaustion.killedDensity_mono hQ hU hW hUW ht x y)

/-- The Green potential of a measure is nondecreasing in the open set, at every point. -/
theorem GreenExhaustion.greenPotential_mono (hQ : IsBrownianFamily Q) {U W : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hW : IsOpen W)
    (hUW : U ⊆ W) (ν : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : greenPotential Q U ν x ≤ greenPotential Q W ν x :=
  lintegral_mono fun y ↦ GreenExhaustion.greenFunction_mono hQ hU hW hUW x y

/-! ### Convergence along an increasing sequence of open sets -/

section Exhaustion

variable {D : Set (EuclideanSpace ℝ (Fin d))} {V : ℕ → Set (EuclideanSpace ℝ (Fin d))}

private lemma ae_tendsto_killedDensity (hQ : IsBrownianFamily Q) (hD : IsOpen D) (ho : ∀ n, IsOpen (V n)) (hm : Monotone V)
    (hu : (⋃ n, V n) = D) {t : ℝ≥0} (ht : 0 < t) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ D) :
    ∀ᵐ z, Tendsto (fun n ↦ ENNReal.ofReal (killedDensity Q (V n) t a z)) atTop (𝓝 (ENNReal.ofReal (killedDensity Q D t a z))) := by
  have hsub (n : ℕ) : V n ⊆ D := hu ▸ Set.subset_iUnion V n
  have hmono (z : EuclideanSpace ℝ (Fin d)) : Monotone fun n ↦ ENNReal.ofReal (killedDensity Q (V n) t a z) := fun m n hmn ↦
    ENNReal.ofReal_le_ofReal (GreenExhaustion.killedDensity_mono hQ (ho m) (ho n) (hm hmn) ht a z)
  obtain ⟨N, hN⟩ := Set.mem_iUnion.1 (hu ▸ ha : a ∈ ⋃ n, V n)
  have hle : (fun z ↦ ENNReal.ofReal (killedDensity Q D t a z)) ≤ᵐ[volume] fun z ↦ ⨆ n, ENNReal.ofReal (killedDensity Q (V n) t a z) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_killedDensity_right hQ hD t a).ennreal_ofReal fun s hs _ ↦ ?_
    have hdir : Directed (· ⊆ ·) fun n ↦ {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < domainExitTime (V n) ω} :=
      Monotone.directed_le fun m n hmn ω hω ↦ lt_of_lt_of_le hω (domainExitTime_le_of_subset (hm hmn) ω)
    have hset : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < domainExitTime D ω} =ᵐ[Q a]
        ⋃ n, {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < domainExitTime (V n) ω} := by
      filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero a] with ω hω
      have h := lt_domainExitTime_iff_exists_of_increasing hD ho (fun n ↦ hm n.le_succ) hu (ω := ω) (hω ▸ ha) t
      exact propext (h.trans (Set.mem_iUnion (x := ω)
        (s := fun n ↦ {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < domainExitTime (V n) ω})).symm)
    rw [setLIntegral_killedDensity hQ hD ht ha hs, setLIntegral_congr hset, setLIntegral_iUnion_of_directed _ hdir]
    refine iSup_le fun n ↦ ?_
    calc
      _ ≤ ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime (V (max n N)) ω}, s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (ω.1 t) ∂Q a :=
        lintegral_mono_set fun ω hω ↦ lt_of_lt_of_le hω (domainExitTime_le_of_subset (hm (le_max_left n N)) ω)
      _ = ∫⁻ z in s, ENNReal.ofReal (killedDensity Q (V (max n N)) t a z) :=
        (setLIntegral_killedDensity hQ (ho _) ht (hm (le_max_right n N) hN) hs).symm
      _ ≤ _ := lintegral_mono fun z ↦ le_iSup (fun n ↦ ENNReal.ofReal (killedDensity Q (V n) t a z)) (max n N)
  filter_upwards [hle] with z hz
  have h : ⨆ n, ENNReal.ofReal (killedDensity Q (V n) t a z) = ENNReal.ofReal (killedDensity Q D t a z) :=
    le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (GreenExhaustion.killedDensity_mono hQ (ho n) hD (hsub n) ht a z)) hz
  exact h ▸ tendsto_atTop_iSup (hmono z)

private lemma ofReal_killedDensity_eq_lintegral (hQ : IsBrownianFamily Q) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {t : ℝ≥0}
    (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (killedDensity Q U t x y) =
      ∫⁻ z, ENNReal.ofReal (killedDensity Q U (t / 2) x z) * ENNReal.ofReal (killedDensity Q U (t / 2) y z) := by
  have h2 : 0 < t / 2 := half_pos ht
  have h := killedDensity_add hQ hU h2 h2 x y
  rw [add_halves] at h
  rw [h, ofReal_integral_eq_lintegral_ofReal (integrable_killedDensity_mul hQ hU h2 h2 x y)
    (ae_of_all _ fun z ↦ mul_nonneg (killedDensity_nonneg hQ hU h2 x z) (killedDensity_nonneg hQ hU h2 z y))]
  refine lintegral_congr fun z ↦ ?_
  rw [ENNReal.ofReal_mul (killedDensity_nonneg hQ hU h2 x z), (killedDensity_comm_and_continuousOn hQ hU h2).1 z y]

/-- For `t > 0`, the killed densities of an increasing sequence of open sets converge to the killed
density of the union, at every pair of points. -/
theorem GreenExhaustion.tendsto_killedDensity (hQ : IsBrownianFamily Q) (hD : IsOpen D) (ho : ∀ n, IsOpen (V n)) (hm : Monotone V)
    (hu : (⋃ n, V n) = D) {t : ℝ≥0} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ ENNReal.ofReal (killedDensity Q (V n) t x y)) atTop (𝓝 (ENNReal.ofReal (killedDensity Q D t x y))) := by
  by_cases hy : y ∈ D
  swap
  · have h (n : ℕ) : y ∉ V n := fun h ↦ hy (hu ▸ Set.mem_iUnion.2 ⟨n, h⟩)
    simp only [killedDensity_of_notMem_right x hy, killedDensity_of_notMem_right x (h _)]
    exact tendsto_const_nhds
  have h2 : 0 < t / 2 := half_pos ht
  rw [ofReal_killedDensity_eq_lintegral hQ hD ht x y]
  simp only [ofReal_killedDensity_eq_lintegral hQ (ho _) ht x y]
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ ?_) (ae_of_all _ fun z m n hmn ↦ ?_) ?_
  · exact ((measurable_killedDensity_right hQ (ho n) _ x).ennreal_ofReal.mul
      (measurable_killedDensity_right hQ (ho n) _ y).ennreal_ofReal).aemeasurable
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (GreenExhaustion.killedDensity_mono hQ (ho m) (ho n) (hm hmn) h2 x z))
      (ENNReal.ofReal_le_ofReal (GreenExhaustion.killedDensity_mono hQ (ho m) (ho n) (hm hmn) h2 y z))
  · filter_upwards [ae_tendsto_killedDensity hQ hD ho hm hu h2 hx, ae_tendsto_killedDensity hQ hD ho hm hu h2 hy] with z hxz hyz
    exact ENNReal.Tendsto.mul hxz (Or.inr ENNReal.ofReal_ne_top) hyz (Or.inr ENNReal.ofReal_ne_top)

/-- The Green functions of an increasing sequence of open sets converge to the Green function of the
union, at every pair of points. -/
theorem GreenExhaustion.tendsto_greenFunction (hQ : IsBrownianFamily Q) (hD : IsOpen D) (ho : ∀ n, IsOpen (V n)) (hm : Monotone V)
    (hu : (⋃ n, V n) = D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ greenFunction Q (V n) x y) atTop (𝓝 (greenFunction Q D x y)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ ?_) ?_ ?_
  · have h : Measurable fun t : ℝ≥0 ↦ (t, x, y) := measurable_id.prodMk measurable_const
    have h' := ((measurable_killedDensity hQ (ho n)).comp h).ennreal_ofReal
    exact h'.aemeasurable
  · filter_upwards [Kallenberg.Internal.ErgodicTheory.ae_pos_lebesgueNNReal] with t ht m n hmn
    exact ENNReal.ofReal_le_ofReal (GreenExhaustion.killedDensity_mono hQ (ho m) (ho n) (hm hmn) ht x y)
  · filter_upwards [Kallenberg.Internal.ErgodicTheory.ae_pos_lebesgueNNReal] with t ht
    exact GreenExhaustion.tendsto_killedDensity hQ hD ho hm hu ht hx y

end Exhaustion

/-- The Green potentials of a measure `ν` for an increasing sequence of open sets converge to the
Green potential for the union, at every point of the union. The measure is arbitrary, and the values
may be infinite. -/
theorem GreenExhaustion.exhaust {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {V : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (ho : ∀ n, IsOpen (V n)) (hm : Monotone V) (hu : (⋃ n, V n) = D) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    {x : (EuclideanSpace ℝ (Fin d))} (hx : x ∈ D) :
    Tendsto (fun n ↦ greenPotential Q (V n) ν x) atTop (𝓝 (greenPotential Q D ν x)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ ?_) (ae_of_all _ fun y m n hmn ↦ ?_) (ae_of_all _ fun y ↦ ?_)
  · have h := (measurable_greenFunction hQ (ho n)).comp (measurable_prodMk_left (x := x))
    exact h.aemeasurable
  · exact GreenExhaustion.greenFunction_mono hQ (ho m) (ho n) (hm hmn) x y
  · exact GreenExhaustion.tendsto_greenFunction hQ hD ho hm hu hx y

end Kallenberg.Internal.PotentialTheory
