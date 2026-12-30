/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
public import Kallenberg.Internal.PotentialTheory.TraceHit
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.PotentialTheory.RegularUnions
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results: Semigroup split at an early hit

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Sweeping`. The killed density
of an open set `D` is propagated by the killed semigroup, and is split at the exit time of a smaller
open set, in particular at an early hit of a set closed in `D`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.DensitySplit

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D V B : Set (EuclideanSpace ℝ (Fin d))}

/-- The killed semigroup propagates the killed density: `T_s^D p_e^D(·, y) (x) = p_{s+e}^D(x, y)`
for `x ∈ D`, `e > 0` and all `s ≥ 0`, the time `s = 0` included. -/
theorem step (hQ : IsBrownianFamily Q) (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (y : EuclideanSpace ℝ (Fin d))
    (s : ℝ≥0) {e : ℝ≥0} (he : 0 < e) :
    killedTransitionENNReal Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (domainExitTime D) s
      (fun z ↦ ENNReal.ofReal (killedDensity Q D e z y)) x = ENNReal.ofReal (killedDensity Q D (s + e) x y) := by
  rcases eq_zero_or_pos s with rfl | hs
  · have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
    have := hT.isMarkovKernel
    have hS : ∀ᵐ ω ∂Q x, ω ∈ {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ((0 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω} := by
      filter_upwards [hT.ae_eval_zero x] with ω hω
      exact domainExitTime_pos_of_mem hD (hω ▸ hx)
    rw [killedTransitionENNReal, Measure.restrict_eq_self_of_ae_mem hS, zero_add]
    calc ∫⁻ ω, ENNReal.ofReal (killedDensity Q D e (ω.1 0) y) ∂Q x = ∫⁻ _, ENNReal.ofReal (killedDensity Q D e x y) ∂Q x := by
          refine lintegral_congr_ae ?_
          filter_upwards [hT.ae_eval_zero x] with ω hω
          rw [hω]
      _ = ENNReal.ofReal (killedDensity Q D e x y) := by simp
  · rw [killedTransitionENNReal_eq_lintegral hQ hD hs (measurable_killedDensity_left hQ hD e y).ennreal_ofReal hx,
      killedDensity_add hQ hD hs he, ofReal_integral_eq_lintegral_ofReal (integrable_killedDensity_mul hQ hD hs he x y)
        (ae_of_all _ fun z ↦ mul_nonneg (killedDensity_nonneg hQ hD hs x z) (killedDensity_nonneg hQ hD he z y))]
    exact lintegral_congr fun z ↦ (ENNReal.ofReal_mul (killedDensity_nonneg hQ hD hs x z)).symm

/-- The strong Markov splitting of the killed density of an open set `D` at the exit time `σ` of an
open set `V ⊆ D`, for the two time steps `r ≥ 0` and `e > 0`: either `σ ≤ r` and `σ` is strictly
before the exit from `D`, and the path starts afresh at `σ`, or the path is still in `V` at the time
`r`. Nothing is asked of the starting point `x ∈ D` and of the end point `y`. -/
theorem split_of_subset (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hV : IsOpen V) (hVD : V ⊆ D) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) (y : EuclideanSpace ℝ (Fin d)) (r : ℝ≥0) {e : ℝ≥0} (he : 0 < e) :
    ENNReal.ofReal (killedDensity Q D (r + e) x y) =
      (∫⁻ ω in {ω | domainExitTime V ω ≤ (r : WithTop ℝ≥0) ∧ domainExitTime V ω < domainExitTime D ω},
        ENNReal.ofReal (killedDensity Q D (r + e - (domainExitTime V ω).untopD 0) (ω.1 ((domainExitTime V ω).untopD 0)) y) ∂Q x) +
      killedTransitionENNReal Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (domainExitTime V) r
        (fun z ↦ ENNReal.ofReal (killedDensity Q D e z y)) x := by
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (killedDensity Q D e z y)
  have hf : Measurable f := (measurable_killedDensity_left hQ hD e y).ennreal_ofReal
  have hσ := isStoppingTime_domainExitTime hV
  let F : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | domainExitTime V ω ≤ (r : WithTop ℝ≥0) ∧ domainExitTime V ω < domainExitTime D ω}
  have hFσ : MeasurableSet[hσ.ambientSpace] F := by
    have h1 : MeasurableSet[hσ.ambientSpace] {ω | domainExitTime V ω ≤ (r : WithTop ℝ≥0)} :=
      Kallenberg.Internal.Martingale.measurable_ambientSpace hσ measurableSet_Iic
    have h2 := (Kallenberg.Internal.Martingale.measurableSet_ambientSpace_inter_le (isStoppingTime_domainExitTime hD) hσ).2.1
    have h3 : F = {ω | domainExitTime V ω ≤ (r : WithTop ℝ≥0)} ∩ {ω | domainExitTime D ω ≤ domainExitTime V ω}ᶜ := by
      ext ω
      simp [F]
    rw [h3]
    exact @MeasurableSet.inter _ hσ.ambientSpace _ _ h1 (@MeasurableSet.compl _ _ hσ.ambientSpace h2)
  have hF : MeasurableSet F := hFσ.1
  have hSD (t : ℝ≥0) : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < domainExitTime D ω} :=
    measurable_domainExitTime hD measurableSet_Ioi
  have hSV : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (r : WithTop ℝ≥0) < domainExitTime V ω} :=
    measurable_domainExitTime hV measurableSet_Ioi
  have hev : Measurable (Function.uncurry fun (s : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 s) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω ↦ ω.2) Internal.LocalTime.measurable_continuousPath_eval
  let S : Set (ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d))) := {p | ((r - p.1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D p.2}
  have hS : MeasurableSet S :=
    measurableSet_lt (WithTop.measurable_coe.comp (measurable_const.sub measurable_fst))
      ((measurable_domainExitTime hD).comp measurable_snd)
  let Ψ : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := S.indicator fun p ↦ f (p.2.1 (r - p.1))
  have hΨ : Measurable Ψ :=
    (hf.comp (hev.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))).indicator hS
  have hshift := setLIntegral_shift_time hT x hσ hFσ (fun ω h ↦ ne_top_of_lt h.2) hΨ
  -- the inner integral after the exit from `V`
  have hinner : ∫⁻ ω in F, (∫⁻ ω', Ψ ((domainExitTime V ω).untopD 0, ω') ∂Q (ω.1 ((domainExitTime V ω).untopD 0))) ∂Q x =
      ∫⁻ ω in F, ENNReal.ofReal (killedDensity Q D (r + e - (domainExitTime V ω).untopD 0)
        (ω.1 ((domainExitTime V ω).untopD 0)) y) ∂Q x := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hT.ae_eval_zero x), ae_restrict_mem hF] with ω hω hωF
    obtain ⟨h1, h2⟩ : domainExitTime V ω ≤ (r : WithTop ℝ≥0) ∧ domainExitTime V ω < domainExitTime D ω := hωF
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h2)
    rw [← ha] at h1 h2 ⊢
    rw [WithTop.untopD_coe]
    have har : a ≤ r := WithTop.coe_le_coe.1 h1
    have hz : ω.1 a ∈ D := (lt_domainExitTime_iff hD (hω ▸ hx) a).1 h2 a le_rfl
    rw [← tsub_add_eq_add_tsub har, ← step hQ hD hz y (r - a) he, killedTransitionENNReal, ← lintegral_indicator (hSD _)]
    rfl
  -- the pathwise splitting
  have hpath (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
      {ω | (r : WithTop ℝ≥0) < domainExitTime D ω}.indicator (fun ω ↦ f (ω.1 r)) ω =
        F.indicator (fun ω ↦ Ψ ((domainExitTime V ω).untopD 0, ω.shift ((domainExitTime V ω).untopD 0))) ω +
        {ω | (r : WithTop ℝ≥0) < domainExitTime V ω}.indicator (fun ω ↦ f (ω.1 r)) ω := by
    have hle := domainExitTime_le_of_subset hVD ω
    rcases lt_or_ge (r : WithTop ℝ≥0) (domainExitTime V ω) with h | h
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (r : WithTop ℝ≥0) < domainExitTime D ω} from h.trans_le hle),
        Set.indicator_of_mem (show ω ∈ {ω | (r : WithTop ℝ≥0) < domainExitTime V ω} from h),
        Set.indicator_of_notMem (show ω ∉ F from fun h' ↦ h'.1.not_gt h), zero_add]
    rw [Set.indicator_of_notMem (show ω ∉ {ω | (r : WithTop ℝ≥0) < domainExitTime V ω} from h.not_gt), add_zero]
    by_cases hlt : domainExitTime V ω < domainExitTime D ω
    swap
    · rw [Set.indicator_of_notMem (show ω ∉ F from fun h' ↦ hlt h'.2),
        Set.indicator_of_notMem (show ω ∉ {ω | (r : WithTop ℝ≥0) < domainExitTime D ω} from fun h' ↦ hlt (h.trans_lt h'))]
    rw [Set.indicator_of_mem (show ω ∈ F from ⟨h, hlt⟩)]
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    rw [← ha] at h hlt ⊢
    rw [WithTop.untopD_coe]
    have har : a ≤ r := WithTop.coe_le_coe.1 h
    have h3 := (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift a ω hlt
    have h4 : (r : WithTop ℝ≥0) < domainExitTime D ω ↔ ((r - a : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D (ω.shift a) := by
      have h7 : (r : WithTop ℝ≥0) = a + ((r - a : ℝ≥0) : WithTop ℝ≥0) := by
        rw [← WithTop.coe_add, add_tsub_cancel_of_le har]
      rw [h3, h7]
      exact WithTop.add_lt_add_iff_left WithTop.coe_ne_top
    have h5 : (ω.shift a).1 (r - a) = ω.1 r := congrArg ω.1 (tsub_add_cancel_of_le har)
    by_cases h6 : (r : WithTop ℝ≥0) < domainExitTime D ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (r : WithTop ℝ≥0) < domainExitTime D ω} from h6), ← h5]
      exact (Set.indicator_of_mem (show (a, ω.shift a) ∈ S from h4.1 h6) (fun p ↦ f (p.2.1 (r - p.1)))).symm
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | (r : WithTop ℝ≥0) < domainExitTime D ω} from h6)]
      exact (Set.indicator_of_notMem (show (a, ω.shift a) ∉ S from fun h' ↦ h6 (h4.2 h')) _).symm
  have hm : Measurable ({ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (r : WithTop ℝ≥0) < domainExitTime V ω}.indicator
      fun ω ↦ f (ω.1 r)) :=
    (hf.comp (Internal.LocalTime.measurable_continuousPath_eval r)).indicator hSV
  rw [← step hQ hD hx y r he, killedTransitionENNReal, killedTransitionENNReal]
  change ∫⁻ ω in {ω | (r : WithTop ℝ≥0) < domainExitTime D ω}, f (ω.1 r) ∂Q x = ∫⁻ ω in F, _ ∂Q x +
    ∫⁻ ω in {ω | (r : WithTop ℝ≥0) < domainExitTime V ω}, f (ω.1 r) ∂Q x
  rw [← hinner, ← hshift, ← lintegral_indicator (hSD r), ← lintegral_indicator hSV, ← lintegral_indicator hF,
    ← lintegral_add_right _ hm]
  exact lintegral_congr hpath

/-- The splitting of the killed density of an open set `D` at an early hit of a set `B` closed in
`D` with regular boundary. With `σ` the exit time from `D \ B`,
`p_{r+e}^D(x, y) = E_x (p_{r+e-σ}^D(X_σ, y) ; σ ≤ r, σ < ζ_D) + E_x (p_e^D(X_r, y) ; r < σ)`. -/
theorem split (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hB : IsRegularClosedIn Q D B) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    (y : EuclideanSpace ℝ (Fin d)) (r e : ℝ≥0) (he : 0 < e) :
    let σ := domainExitTime (D \ B)
    ENNReal.ofReal (killedDensity Q D (r + e) x y) =
      (∫⁻ ω in {ω | σ ω ≤ ↑r ∧ σ ω < domainExitTime D ω},
        ENNReal.ofReal (killedDensity Q D (r + e - (σ ω).untopD 0) (ω.1 ((σ ω).untopD 0)) y) ∂Q x) +
      killedTransitionENNReal Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) σ r
        (fun z ↦ ENNReal.ofReal (killedDensity Q D e z y)) x :=
  split_of_subset hQ hD (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB).2 Set.sdiff_subset hx y r he

end Kallenberg.Internal.PotentialTheory.DensitySplit
