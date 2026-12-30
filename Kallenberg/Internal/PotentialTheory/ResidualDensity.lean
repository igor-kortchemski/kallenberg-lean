/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.PotentialTheory.DensitySplit
import Kallenberg.Internal.Martingale.HittingTimes
import Kallenberg.Internal.PotentialTheory.KilledDensitySymmetry
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Auxiliary results: The surviving convolution at every endpoint

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Sweeping`. The killed density
of an open set `D` at a small time `e`, propagated by the semigroup killed at the exit from `D \ B`
during the time `t - e`, converges to the killed density of `D \ B` at the time `t`, at every end
point. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.ResidualDensity

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D U B : Set (EuclideanSpace ℝ (Fin d))}

/-- The value `f(X_s)` on the event that the path starts in `U` and stays there up to the time `s`.
-/
private noncomputable def survival (U : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (s : ℝ≥0) :
    ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
  {ω | ω.1 0 ∈ U ∧ (s : WithTop ℝ≥0) < domainExitTime U ω}.indicator fun ω ↦ f (ω.1 s)

private lemma measurable_survival (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) (s : ℝ≥0) :
    Measurable (survival U f s) :=
  (hf.comp (Internal.LocalTime.measurable_continuousPath_eval s)).indicator
    ((Internal.LocalTime.measurable_continuousPath_eval 0 hU.measurableSet).inter (measurable_domainExitTime hU measurableSet_Ioi))

/-- The expectation of `survival` for a killed density, at every starting point. -/
private lemma lintegral_survival (hQ : IsBrownianFamily Q) (hU : IsOpen U) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) {a : ℝ≥0}
    (ha : 0 < a) (z : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, survival U (fun w ↦ ENNReal.ofReal (killedDensity Q U a w x)) s ω ∂Q z = ENNReal.ofReal (killedDensity Q U (s + a) z x) := by
  have h0 := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero z
  by_cases hz : z ∈ U
  · have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (s : WithTop ℝ≥0) < domainExitTime U ω} :=
      measurable_domainExitTime hU measurableSet_Ioi
    rw [← DensitySplit.step hQ hU hz x s ha, killedTransitionENNReal, ← lintegral_indicator hS]
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with ω hω
    have hω' : ω.1 0 ∈ U := hω ▸ hz
    rw [survival]
    by_cases h : (s : WithTop ℝ≥0) < domainExitTime U ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ω.1 0 ∈ U ∧ (s : WithTop ℝ≥0) < domainExitTime U ω} from ⟨hω', h⟩),
        Set.indicator_of_mem (show ω ∈ {ω | (s : WithTop ℝ≥0) < domainExitTime U ω} from h)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ω.1 0 ∈ U ∧ (s : WithTop ℝ≥0) < domainExitTime U ω} from fun h' ↦ h h'.2),
        Set.indicator_of_notMem (show ω ∉ {ω | (s : WithTop ℝ≥0) < domainExitTime U ω} from h)]
  · rw [killedDensity_of_notMem_left hz, ENNReal.ofReal_zero]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h0] with ω hω
    exact Set.indicator_of_notMem (fun h ↦ hz (hω ▸ h.1)) _

/-- Along a path that starts in `U`, or is outside `U` at some time in `(0, a]`, survival in `U`
during `[e, a]` is, for small `e > 0`, the same as survival during `[0, a]`. -/
private lemma eventually_survival_shift (hU : IsOpen U) (hUD : U ⊆ D) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) {a : ℝ≥0} (ha : 0 < a)
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))} (hω : ω.1 0 ∈ U ∨ ∃ s, 0 < s ∧ s ≤ a ∧ ω.1 s ∉ U) :
    ∀ᶠ e : ℝ≥0 in 𝓝[>] 0, {ω | (e : WithTop ℝ≥0) < domainExitTime D ω}.indicator (fun ω ↦ survival U f (a - e) (ω.shift e)) ω =
      survival U f a ω := by
  by_cases hs : ∃ s, 0 < s ∧ s ≤ a ∧ ω.1 s ∉ U
  · obtain ⟨s, hs0, hsa, hsU⟩ := hs
    have hr : survival U f a ω = 0 :=
      Set.indicator_of_notMem (fun h ↦ hsU ((lt_domainExitTime_iff hU h.1 a).1 h.2 s hsa)) _
    filter_upwards [Ioo_mem_nhdsGT hs0] with e he
    have hl : survival U f (a - e) (ω.shift e) = 0 := by
      refine Set.indicator_of_notMem (fun h ↦ hsU ?_) _
      have h1 : ω.1 (s - e + e) ∈ U := (lt_domainExitTime_iff hU h.1 (a - e)).1 h.2 (s - e) (tsub_le_tsub_right hsa e)
      rwa [tsub_add_cancel_of_le he.2.le] at h1
    rw [hr, Set.indicator_apply, hl, ite_self]
  · have hω0 : ω.1 0 ∈ U := hω.resolve_right hs
    have hstay (s : ℝ≥0) (hsa : s ≤ a) : ω.1 s ∈ U := by
      rcases eq_zero_or_pos s with rfl | hs0
      · exact hω0
      · exact by_contra fun h ↦ hs ⟨s, hs0, hsa, h⟩
    filter_upwards [Ioo_mem_nhdsGT ha] with e he
    have h1 : (e : WithTop ℝ≥0) < domainExitTime D ω :=
      ((lt_domainExitTime_iff hU hω0 e).2 fun s hs ↦ hstay s (hs.trans he.2.le)).trans_le (domainExitTime_le_of_subset hUD ω)
    have h2 : (ω.shift e).1 0 ∈ U := by
      change ω.1 (0 + e) ∈ U
      rw [zero_add]
      exact hstay e he.2.le
    have h3 : ((a - e : ℝ≥0) : WithTop ℝ≥0) < domainExitTime U (ω.shift e) :=
      (lt_domainExitTime_iff hU h2 (a - e)).2 fun s hs ↦ hstay (s + e) ((le_tsub_iff_right he.2.le).1 hs)
    have h4 : (ω.shift e).1 (a - e) = ω.1 a := congrArg ω.1 (tsub_add_cancel_of_le he.2.le)
    rw [Set.indicator_of_mem (show ω ∈ {ω | (e : WithTop ℝ≥0) < domainExitTime D ω} from h1), survival, survival,
      Set.indicator_of_mem (show ω.shift e ∈ {ω | ω.1 0 ∈ U ∧ ((a - e : ℝ≥0) : WithTop ℝ≥0) < domainExitTime U ω} from ⟨h2, h3⟩),
      Set.indicator_of_mem (show ω ∈ {ω | ω.1 0 ∈ U ∧ (a : WithTop ℝ≥0) < domainExitTime U ω} from
        ⟨hω0, (lt_domainExitTime_iff hU hω0 a).2 hstay⟩), h4]

/-- The surviving convolution read from the end point `y`: by symmetry and the Markov property at
the time `e`, it is an expectation under `P_y`. -/
private lemma convolution_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hU : IsOpen U) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hy : y ∈ D) {a e : ℝ≥0} (he : 0 < e) (hea : e < a) :
    killedTransitionENNReal Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (domainExitTime U) (a + a - e)
        (fun z ↦ ENNReal.ofReal (killedDensity Q D e z y)) x =
      ∫⁻ ω, {ω | (e : WithTop ℝ≥0) < domainExitTime D ω}.indicator
        (fun ω ↦ survival U (fun w ↦ ENNReal.ofReal (killedDensity Q U a w x)) (a - e) (ω.shift e)) ω ∂Q y := by
  have ha : 0 < a := he.trans hea
  have hte : a + a - e = a - e + a := tsub_add_eq_add_tsub hea.le |>.symm
  have hte0 : 0 < a - e + a := add_pos_of_nonneg_of_pos zero_le ha
  have hS : MeasurableSet[Filtration.pathRightCont Continuous e]
      {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (e : WithTop ℝ≥0) < domainExitTime D ω} := by
    have h := (isStoppingTime_domainExitTime hD e).compl
    have h' : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (e : WithTop ℝ≥0) < domainExitTime D ω} =
        {ω | domainExitTime D ω ≤ (e : WithTop ℝ≥0)}ᶜ := by
      ext ω
      exact (not_le (a := domainExitTime D ω) (b := (e : WithTop ℝ≥0))).symm
    rw [h']
    exact h
  have hm : Measurable (survival U (fun w ↦ ENNReal.ofReal (killedDensity Q U a w x)) (a - e)) :=
    measurable_survival hU (measurable_killedDensity_left hQ hU a x).ennreal_ofReal _
  rw [lintegral_indicator ((Filtration.pathRightCont Continuous).le e _ hS),
    (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).setLIntegral_shift_const y e hS hm]
  simp only [lintegral_survival hQ hU x (a - e) ha]
  rw [hte, killedTransitionENNReal_eq_lintegral hQ hU hte0 (measurable_killedDensity_left hQ hD e y).ennreal_ofReal hx]
  refine Eq.trans ?_ (killedTransitionENNReal_eq_lintegral hQ hD he (measurable_killedDensity_left hQ hU (a - e + a) x).ennreal_ofReal
    hy).symm
  refine lintegral_congr fun z ↦ ?_
  rw [(killedDensity_comm_and_continuousOn hQ hU hte0).1 x z, (killedDensity_comm_and_continuousOn hQ hD he).1 z y, mul_comm]

/-- The surviving convolution at every end point: for `B` closed in the open set `D` with regular
boundary and `x ∈ D \ B`, `E_x (p_e^D(X_{t-e}, y) ; t - e < σ) → p_t^{D \ B}(x, y)` as `e → 0+`,
where `σ` is the exit time from `D \ B`. The end point `y` is arbitrary: for `y ∈ B` and for `y ∉ D`
the limit is `0`. -/
theorem limit (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hB : IsRegularClosedIn Q D B) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    (hxb : x ∉ B) (y : EuclideanSpace ℝ (Fin d)) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun e : ℝ≥0 ↦ killedTransitionENNReal Q (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t)
        (domainExitTime (D \ B)) (t - e) (fun z ↦ ENNReal.ofReal (killedDensity Q D e z y)) x) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (killedDensity Q (D \ B) t x y))) := by
  have hU : IsOpen (D \ B) := (RegularUnions.subset_and_isOpen_diff_of_isRegularClosedIn Q hD hB).2
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have := hT.isMarkovKernel
  by_cases hy : y ∈ D
  swap
  · simp only [killedDensity_of_notMem_right _ hy, killedDensity_of_notMem_right _ (fun h : y ∈ D \ B ↦ hy h.1), ENNReal.ofReal_zero,
      killedTransitionENNReal, lintegral_zero]
    exact tendsto_const_nhds
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ≥0, 0 < a ∧ a + a = t := ⟨t / 2, half_pos ht, add_halves t⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (killedDensity Q (D \ B) a w x)
  have hf : Measurable f := (measurable_killedDensity_left hQ hU a x).ennreal_ofReal
  rw [(killedDensity_comm_and_continuousOn hQ hU ht).1 x y, ← lintegral_survival hQ hU x a ha y]
  have hstart : ∀ᵐ ω ∂Q y, ω.1 0 ∈ D \ B ∨ ∃ s, 0 < s ∧ s ≤ a ∧ ω.1 s ∉ D \ B := by
    by_cases hyB : y ∈ B
    · filter_upwards [TraceHit.instant hQ hD hB hyB] with ω hω
      have h : hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) B ω < (a : WithTop ℝ≥0) := by
        rw [hω.1]
        exact WithTop.coe_pos.2 ha
      obtain ⟨s, hs0, hsB, hsa⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1 h
      exact Or.inr ⟨s, hs0, (WithTop.coe_lt_coe.1 hsa).le, fun h ↦ h.2 hsB⟩
    · filter_upwards [hT.ae_eval_zero y] with ω hω
      exact Or.inl (hω ▸ ⟨hy, hyB⟩)
  have hlim : Tendsto (fun e : ℝ≥0 ↦ ∫⁻ ω, {ω | (e : WithTop ℝ≥0) < domainExitTime D ω}.indicator
      (fun ω ↦ survival (D \ B) f (a - e) (ω.shift e)) ω ∂Q y) (𝓝[>] 0) (𝓝 (∫⁻ ω, survival (D \ B) f a ω ∂Q y)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ENNReal.ofReal ((2 * Real.pi * a) ^ (-(d : ℝ) / 2)))
      (Eventually.of_forall fun e ↦ ?_) (Eventually.of_forall fun e ↦ ae_of_all _ fun ω ↦ ?_) ?_ ?_
    · exact ((measurable_survival hU hf (a - e)).comp (Internal.LocalTime.measurable_continuousPath_shift measurable_const)).indicator
        (measurable_domainExitTime hD measurableSet_Ioi)
    · refine (Set.indicator_le_self _ _ ω).trans ((Set.indicator_le_self _ _ (ω.shift e)).trans ?_)
      exact ENNReal.ofReal_le_ofReal (killedDensity_le_rpow Q (D \ B) a _ x)
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_ne_top
    · filter_upwards [hstart] with ω hω
      exact tendsto_const_nhds.congr' ((eventually_survival_shift hU Set.sdiff_subset f ha hω).mono fun _ h ↦ h.symm)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with e he
  exact (convolution_eq hQ hD hU ⟨hx, hxb⟩ hy he.1 he.2).symm

end Kallenberg.Internal.PotentialTheory.ResidualDensity
