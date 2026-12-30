/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.Feller.DynkinFormula
public import Kallenberg.Internal.Feller.PathMeasurability
public import Kallenberg.Internal.LocalTime.DensityAdditiveFunctional

/-! # The integral of a potential along a path of a Feller process

For a function `v` on `S`, extended by `0` at the point at infinity, and a path of a Feller process:
bounds and regularity of `v(X_s)`, and positivity, continuity, measurability and additivity of
`V_t = ∫_0^t v(X_s) ds`. Used for the Feynman-Kac formula. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

variable {S : Type*}

/-- The extension by `0` at `∞` of a nonnegative function is nonnegative. -/
lemma onePointElim_nonneg {v : S → ℝ} (hv0 : ∀ x, 0 ≤ v x) (y : OnePoint S) : 0 ≤ y.elim 0 v := by
  induction y using OnePoint.rec with
  | infty => exact le_rfl
  | coe x => exact hv0 x

/-- If `v ≤ C` with `C ≥ 0`, then the extension of `v` by `0` at `∞` is at most `C`. -/
lemma onePointElim_le {v : S → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, v x ≤ C) (y : OnePoint S) : y.elim 0 v ≤ C := by
  induction y using OnePoint.rec with
  | infty => exact hC0
  | coe x => exact hC x

/-- If `0 ≤ v ≤ C`, then the extension of `v` by `0` at `∞` is at most `C` in absolute value. -/
lemma abs_onePointElim_le {v : S → ℝ} (hv0 : ∀ x, 0 ≤ v x) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, v x ≤ C) (y : OnePoint S) :
    |y.elim 0 v| ≤ C := by
  rw [abs_of_nonneg (onePointElim_nonneg hv0 y)]
  exact onePointElim_le hC0 hC y

/-- If `|g| ≤ C`, then the extension of `g` by `0` at `∞` is at most `C` in absolute value. -/
lemma abs_onePointElim_le_of_abs_le {g : S → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |g x| ≤ C)
    (y : OnePoint S) : |y.elim 0 g| ≤ C := by
  induction y using OnePoint.rec with
  | infty => simpa using hC0
  | coe x => exact hC x

variable [TopologicalSpace S]

/-- The extension of `f ∈ C₀(S)` by `0` at `∞`, written in two ways. -/
theorem elim_zero_eq_toOnePoint [R1Space S] (f : C₀(S, ℝ)) (y : OnePoint S) : y.elim 0 f = f.toOnePoint y := by
  induction y using OnePoint.rec <;> rfl

/-- The extension by `0` at `∞` of a continuous function is continuous at the points of `S`. -/
lemma continuousAt_onePointElim {v : S → ℝ} (hv : Continuous v) (x : S) :
    ContinuousAt (fun y : OnePoint S ↦ y.elim 0 v) x :=
  OnePoint.continuousAt_coe.2 (hv.continuousAt (x := x))

/-- The function `v`, extended by `0` at `∞`, need not be continuous at `∞`; along a path of a
Feller process it is right-continuous, since the path is constant once it is at `∞`. -/
theorem isRightContinuous_elim_path {v : S → ℝ} (hv : Continuous v) (ω : FellerPath S) :
    IsRightContinuous fun s ↦ (ω.1 s).elim 0 v := by
  intro s
  rcases eq_or_ne (ω.1 s) OnePoint.infty with h | h
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (by rw [h]; rfl)
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [ω.2.absorbing s (.inl h) u (le_of_lt hu)]
    rfl
  · obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 h
    have h1 : ContinuousAt (fun y : OnePoint S ↦ y.elim 0 v) (ω.1 s) := by
      rw [← hx]
      exact continuousAt_onePointElim hv x
    exact h1.comp_continuousWithinAt (ω.2.isCadlag.isRightContinuous s)

/-- Along a path of a Feller process, the extension by `0` at `∞` of a continuous function is
measurable in the time. -/
lemma measurable_elim_path {v : S → ℝ} (hv : Continuous v) (ω : FellerPath S) : Measurable fun s ↦ (ω.1 s).elim 0 v :=
  Kallenberg.Internal.Feller.measurable_of_isRightContinuous_nnreal (isRightContinuous_elim_path hv ω)

/-- `V_t = ∫_0^t v(X_s) ds` is nonnegative for `v ≥ 0`. -/
theorem setIntegral_elim_nonneg {v : S → ℝ} (hv0 : ∀ x, 0 ≤ v x) (t : ℝ≥0) (ω : FellerPath S) :
    0 ≤ ∫ s in Set.Iic t, (ω.1 s).elim 0 v ∂lebesgueNNReal :=
  integral_nonneg fun _ ↦ onePointElim_nonneg hv0 _

/-- `V_t = ∫_0^t v(X_u) du` is continuous in `t`. -/
theorem continuous_setIntegral_elim {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x) (hvb : ∃ C, ∀ x, v x ≤ C) (ω : FellerPath S) :
    Continuous fun t ↦ ∫ u in Set.Iic t, (ω.1 u).elim 0 v ∂lebesgueNNReal := by
  obtain ⟨C, hC⟩ := hvb
  exact Kallenberg.Internal.Feller.continuous_setIntegral_Iic (measurable_elim_path hv ω)
    (fun _ ↦ abs_onePointElim_le hv0 (le_max_right C 0) (fun x ↦ (hC x).trans (le_max_left _ _)) _)

variable [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- The extension by `0` at `∞` of a continuous function is measurable. -/
lemma measurable_onePointElim {v : S → ℝ} (hv : Continuous v) : Measurable fun y : OnePoint S ↦ y.elim 0 v := by
  refine measurable_of_continuousOn_compl_singleton OnePoint.infty fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hy
  exact (continuousAt_onePointElim hv x).continuousWithinAt

/-- `V_t = ∫_0^t v(X_s) ds` is measurable for the σ-field `𝓕_t` of the canonical filtration. Here
`v(∞) = 0`. -/
theorem adapted_setIntegral_elim {v : S → ℝ} (hv : Continuous v) :
    Adapted (fellerFiltration S) fun t (ω : FellerPath S) ↦ ∫ s in Set.Iic t, (ω.1 s).elim 0 v ∂lebesgueNNReal := by
  intro t
  exact Kallenberg.Internal.Feller.measurable_setIntegral_Iic (m := fellerFiltration S t) (Y := fun s (ω : FellerPath S) ↦ (ω.1 s).elim 0 v)
    (fun s hs ↦ (measurable_onePointElim hv).comp ((Kallenberg.Internal.Feller.adapted_eval s).mono ((fellerFiltration S).mono hs) le_rfl))
    (isRightContinuous_elim_path hv)

/-- `V_t = ∫_0^t v(X_s) ds` is measurable. Here `v(∞) = 0`. -/
theorem measurable_setIntegral_elim {v : S → ℝ} (hv : Continuous v) (t : ℝ≥0) :
    Measurable fun ω : FellerPath S ↦ ∫ s in Set.Iic t, (ω.1 s).elim 0 v ∂lebesgueNNReal :=
  (adapted_setIntegral_elim hv t).mono ((fellerFiltration S).le t) le_rfl

variable [LocallyCompactSpace S] [SecondCountableTopology S]

/-- `V_{s+r} = V_s + V_r ∘ θ_s`, for `V_t = ∫_0^t v(X_u) du`. -/
theorem setIntegral_elim_add {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x) (hvb : ∃ C, ∀ x, v x ≤ C) (s r : ℝ≥0)
    (ω : FellerPath S) :
    ∫ u in Set.Iic (s + r), (ω.1 u).elim 0 v ∂lebesgueNNReal =
      ∫ u in Set.Iic s, (ω.1 u).elim 0 v ∂lebesgueNNReal + ∫ u in Set.Iic r, ((ω.shift s).1 u).elim 0 v ∂lebesgueNNReal := by
  obtain ⟨C, hC⟩ := hvb
  have h := Kallenberg.Internal.LocalTime.setIntegral_shift_eq (f := fun y : OnePoint S ↦ (y.elim 0 v).toNNReal) (measurable_onePointElim hv).real_toNNReal
    ⟨(max C 0).toNNReal, fun y ↦ Real.toNNReal_le_toNNReal (onePointElim_le (le_max_right _ _) (fun x ↦ (hC x).trans (le_max_left _ _)) y)⟩ s r ω
  simpa only [Real.coe_toNNReal _ (onePointElim_nonneg hv0 _)] using h

end Kallenberg.Internal.PotentialTheory
