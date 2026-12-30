/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Partitions
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.DerivativeExitChecks
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationChainRule
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationPartitions
public import Kallenberg.Internal.StochasticCalculus.CovariationPartitionLimits
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralChainRule
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Kallenberg.Internal.StochasticCalculus.MartingaleTerminalValues
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.MeasureTheory.Function.Floor

/-! # Algebra and Taylor estimates for Itô's formula

Algebraic convergence lemmas and Taylor estimates on dyadic partitions used in the
proof of Itô's formula.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-- The second Fréchet derivative of a differentiable function, evaluated on two vectors, in
coordinates. -/
private lemma fderiv_fderiv_apply_eq_sum {d : ℕ} {f : (Fin d → ℝ) → ℝ} {z : Fin d → ℝ}
    (hz : DifferentiableAt ℝ (fderiv ℝ f) z) (v w : Fin d → ℝ) :
    fderiv ℝ (fderiv ℝ f) z v w =
      ∑ i, ∑ j, v i * w j * partialDeriv i (partialDeriv j f) z := by
  let B := fderiv ℝ (fderiv ℝ f) z
  have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := pi_eq_sum_univ' v
  have hw : w = ∑ j, w j • Pi.single j (1 : ℝ) := pi_eq_sum_univ' w
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [hw]
  rw [map_sum]
  simp only [map_smul, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialDeriv_partialDeriv i j hz]
  ring

/-- The second derivative of `u ↦ f (x + u • h)` at `c`, in coordinates. -/
private lemma iteratedDeriv_two_comp_line {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (x h : Fin d → ℝ) (c : ℝ) :
    iteratedDeriv 2 (fun u : ℝ => f (x + u • h)) c =
      ∑ i, ∑ j, h i * h j * partialDeriv i (partialDeriv j f) (x + c • h) := by
  let g : ℝ → ℝ := fun u => f (x + u • h)
  have hL : ∀ u : ℝ, HasDerivAt (fun v : ℝ => x + v • h) h u := by
    intro u
    have h1 : HasDerivAt (fun v : ℝ => v • h) ((1 : ℝ) • h) u :=
      (hasDerivAt_id (𝕜 := ℝ) u).smul_const h
    simpa using h1.const_add x
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (fderiv ℝ f (x + u • h) h) u := by
    intro u
    have hf_at : HasFDerivAt f (fderiv ℝ f (x + u • h)) (x + u • h) :=
      (hf.differentiable (by simp) (x + u • h)).hasFDerivAt
    simpa [g, Function.comp_def] using hf_at.comp_hasDerivAt u (hL u)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) (x + c • h) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
    exact (h1.differentiable (by simp)) (x + c • h)
  have hφ : HasFDerivAt (fun y => fderiv ℝ f y h)
      ((fderiv ℝ (fderiv ℝ f) (x + c • h)).flip h) (x + c • h) := by
    have h := hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) h (x + c • h))
    simpa using h
  have hcomp : HasDerivAt (fun u => fderiv ℝ f (x + u • h) h)
      (((fderiv ℝ (fderiv ℝ f) (x + c • h)).flip h) h) c := by
    simpa [Function.comp_def] using hφ.comp_hasDerivAt c (hL c)
  have hderiv_fun : (fun u => deriv g u) = fun u => fderiv ℝ f (x + u • h) h := by
    funext u
    exact (hg_deriv u).deriv
  have hiter : iteratedDeriv 2 g = deriv (iteratedDeriv 1 g) := by
    simpa using iteratedDeriv_succ (n := 1) (f := g)
  have h2 : iteratedDeriv 2 g c = fderiv ℝ (fderiv ℝ f) (x + c • h) h h := by
    rw [hiter, iteratedDeriv_one]
    change deriv (fun u => deriv g u) c = _
    rw [hderiv_fun]
    simpa [ContinuousLinearMap.flip_apply] using hcomp.deriv
  rw [h2, fderiv_fderiv_apply_eq_sum hfd_diff]

/-- Second-order Taylor expansion with a modulus of continuity for the second partial derivatives.
-/
theorem taylor_second_order_bound {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (x y : Fin d → ℝ) {w : ℝ}
    (hosc : ∀ c : ℝ, c ∈ Set.Icc (0 : ℝ) 1 → ∀ i j : Fin d,
      |partialDeriv i (partialDeriv j f) (x + c • (y - x)) -
        partialDeriv i (partialDeriv j f) x| ≤ w) :
    |f y - f x - ∑ i, partialDeriv i f x * (y i - x i) -
        (1 / 2) * ∑ i, ∑ j, partialDeriv i (partialDeriv j f) x * (y i - x i) * (y j - x j)|
      ≤ (1 / 2) * w * (∑ i, ∑ j, |(y i - x i) * (y j - x j)|) := by
  let g : ℝ → ℝ := fun u => f (x + u • (y - x))
  have hline : ContDiff ℝ 2 (fun u : ℝ => x + u • (y - x)) := by fun_prop
  have hg : ContDiff ℝ 2 g := hf.comp hline
  obtain ⟨c, hc, htaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := g) (x := (1 : ℝ)) (x₀ := (0 : ℝ)) (n := 1) (by norm_num) hg.contDiffOn
  have hc1 : (0 : ℝ) < c := by
    have h := hc.1
    rwa [min_eq_left (by norm_num : (0 : ℝ) ≤ 1)] at h
  have hc2 : c < (1 : ℝ) := by
    have h := hc.2
    rwa [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at h
  have hc01 : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc1.le, hc2.le⟩
  have hg0 : g 0 = f x := by simp [g]
  have hg1 : g 1 = f y := by simp [g]
  have hderiv0 : deriv g 0 = ∑ i, partialDeriv i f x * (y i - x i) := by
    have hd : HasDerivAt g (fderiv ℝ f x (y - x)) 0 := by
      have hL : HasDerivAt (fun u : ℝ => x + u • (y - x)) (y - x) 0 := by
        have h1 : HasDerivAt (fun u : ℝ => u • (y - x)) ((1 : ℝ) • (y - x)) 0 :=
          (hasDerivAt_id (𝕜 := ℝ) 0).smul_const (y - x)
        simpa using h1.const_add x
      have hf_at : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
        simpa using (hf.differentiable (by simp) x).hasFDerivAt
      simpa [g, Function.comp_def] using hf_at.comp_hasDerivAt 0 hL
    rw [hd.deriv, fderiv_eq_sum_partialDeriv]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]
    ring
  have hdu : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc (by norm_num)
  have hmem0 : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by simp
  have hderivWithin : iteratedDerivWithin 1 g (uIcc (0 : ℝ) 1) 0 = deriv g 0 := by
    have hd1 : ContDiffAt ℝ 1 g 0 := hg.contDiffAt.of_le (by norm_num)
    rw [iteratedDerivWithin_eq_iteratedDeriv (n := 1) hdu hd1 hmem0, iteratedDeriv_one]
  have htaylor_eval : taylorWithinEval g 1 (uIcc (0 : ℝ) 1) 0 1 = g 0 + deriv g 0 := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, one_mul, sub_zero, one_pow]
    rw [iteratedDerivWithin_zero, hderivWithin]
    simp
  have hsecond := iteratedDeriv_two_comp_line hf x (y - x) c
  have hdiff : f y - f x - ∑ i, partialDeriv i f x * (y i - x i) =
      (1 / 2) * iteratedDeriv 2 g c := by
    have h := htaylor
    rw [htaylor_eval] at h
    have h' : g 1 - (g 0 + deriv g 0) = (1 / 2) * iteratedDeriv 2 g c := by
      have h2 : 1 + 1 = (2 : ℕ) := rfl
      rw [h2] at h
      norm_num at h
      linarith
    rw [hg1, hg0, hderiv0] at h'
    linarith
  have hdiff2 : f y - f x - ∑ i, partialDeriv i f x * (y i - x i) -
      (1 / 2) * ∑ i, ∑ j, partialDeriv i (partialDeriv j f) x * (y i - x i) * (y j - x j) =
      (1 / 2) * ∑ i, ∑ j,
        (partialDeriv i (partialDeriv j f) (x + c • (y - x)) -
          partialDeriv i (partialDeriv j f) x) * (y i - x i) * (y j - x j) := by
    rw [hdiff, hsecond]
    have hsum : (∑ i, ∑ j,
        (partialDeriv i (partialDeriv j f) (x + c • (y - x)) -
          partialDeriv i (partialDeriv j f) x) * (y i - x i) * (y j - x j)) =
        (∑ i, ∑ j, (y - x) i * (y - x) j * partialDeriv i (partialDeriv j f) (x + c • (y - x))) -
        (∑ i, ∑ j, partialDeriv i (partialDeriv j f) x * (y i - x i) * (y j - x j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.sub_apply]
      ring
    rw [hsum]
    ring
  rw [hdiff2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hmain : |∑ i, ∑ j, (partialDeriv i (partialDeriv j f) (x + c • (y - x)) -
          partialDeriv i (partialDeriv j f) x) * (y i - x i) * (y j - x j)|
      ≤ w * (∑ i, ∑ j, |(y i - x i) * (y j - x j)|) := by
    calc |∑ i, ∑ j, (partialDeriv i (partialDeriv j f) (x + c • (y - x)) -
            partialDeriv i (partialDeriv j f) x) * (y i - x i) * (y j - x j)|
        ≤ ∑ i, ∑ j, |(partialDeriv i (partialDeriv j f) (x + c • (y - x)) -
            partialDeriv i (partialDeriv j f) x) * (y i - x i) * (y j - x j)| := by
          simpa using Finset.abs_sum_le_sum_abs (s := Finset.univ)
            (f := fun i => ∑ j, (partialDeriv i (partialDeriv j f) (x + c • (y - x)) -
              partialDeriv i (partialDeriv j f) x) * (y i - x i) * (y j - x j))
            |> fun h => h.trans (Finset.sum_le_sum fun i _ =>
              Finset.abs_sum_le_sum_abs (s := Finset.univ)
                (f := fun j => (partialDeriv i (partialDeriv j f) (x + c • (y - x)) -
                  partialDeriv i (partialDeriv j f) x) * (y i - x i) * (y j - x j)))
      _ ≤ ∑ i, ∑ j, w * |(y i - x i) * (y j - x j)| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have h1 := hosc c hc01 i j
          have h3 : 0 ≤ |y i - x i| * |y j - x j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
          calc |partialDeriv i (partialDeriv j f) (x + c • (y - x)) -
                partialDeriv i (partialDeriv j f) x| * |y i - x i| * |y j - x j|
              = |partialDeriv i (partialDeriv j f) (x + c • (y - x)) -
                partialDeriv i (partialDeriv j f) x| * (|y i - x i| * |y j - x j|) := by ring
            _ ≤ w * (|y i - x i| * |y j - x j|) := mul_le_mul_of_nonneg_right h1 h3
            _ = w * |(y i - x i) * (y j - x j)| := by rw [abs_mul]
      _ = w * (∑ i, ∑ j, |(y i - x i) * (y j - x j)|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  calc (1 / 2) * |∑ i, ∑ j, (partialDeriv i (partialDeriv j f) (x + c • (y - x)) -
          partialDeriv i (partialDeriv j f) x) * (y i - x i) * (y j - x j)|
      ≤ (1 / 2) * (w * (∑ i, ∑ j, |(y i - x i) * (y j - x j)|)) :=
        mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = (1 / 2) * w * (∑ i, ∑ j, |(y i - x i) * (y j - x j)|) := by ring

section ItoHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] in
/-- A constant-in-time path has locally finite variation. -/
private lemma hasLocallyFiniteVariation_const (c : Ω → ℝ) :
    HasLocallyFiniteVariation P (fun (_ : ℝ≥0) (ω : Ω) => c ω) := by
  filter_upwards with ω
  refine locallyBoundedVariationOn_of_abs_sub_le (x := fun _ : ℝ≥0 => c ω)
    (g := fun _ : ℝ≥0 => (0 : ℝ)) ?_
  intro s t _
  simp

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A continuous semi-martingale has almost surely continuous paths. -/
lemma IsContinuousSemimartingaleDecomposition.continuous_ae {X M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) :
    ∀ᵐ ω ∂P, Continuous fun t => X t ω := by
  filter_upwards [h.isContinuousLocalMartingale.continuous, h.continuous_variation,
    h.indistinguishable] with ω hM hA hX
  have hcont : Continuous fun t => M t ω + A t ω := hM.add hA
  have heq : (fun t => M t ω + A t ω) = fun t => X t ω := funext fun t => (hX t).symm
  rwa [heq] at hcont

omit [IsProbabilityMeasure P] in
/-- Convergence to zero of the running supremum in probability gives convergence to zero of the
value at the terminal time. -/
lemma TendstoInMeasure.zero_of_runningSup {Z : ℕ → ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (h : TendstoInMeasure P (fun n => runningSup (Z n) t) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => Z n t ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_enorm]
  intro ε hε hε_top
  have h' := (tendstoInMeasure_zero_iff (fun n => runningSup (Z n) t)).mp h ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => zero_le) (fun n => ?_)
  refine measure_mono fun ω hω => ?_
  simp only [sub_zero] at hω
  exact hω.trans (le_iSup₂ (f := fun s (_ : s ≤ t) => ‖Z n s ω‖ₑ) t le_rfl)

end ItoHelpers

section TendstoInMeasureAlgebra

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Convergence to zero in measure is preserved under finite sums. -/
lemma tendstoInMeasure_zero_finset_sum_real {ι : Type*} (s : Finset ι)
    {Z : ι → ℕ → Ω → ℝ}
    (hZ : ∀ i ∈ s, TendstoInMeasure P (Z i) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, Z i n ω) atTop (fun _ => 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hzero : ∀ n : ℕ,
          P {ω : Ω | ε ≤ ‖(∑ i ∈ (∅ : Finset ι), Z i n ω) - 0‖} = 0 := by
        intro n
        have hempty : {ω : Ω | ε ≤ ‖(∑ i ∈ (∅ : Finset ι), Z i n ω) - 0‖} = ∅ := by
          ext ω
          simp only [Finset.sum_empty, sub_zero, norm_zero, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          exact not_le_of_gt hε
        rw [hempty, measure_empty]
      have hfun : (fun n : ℕ =>
          P {ω : Ω | ε ≤ ‖(∑ i ∈ (∅ : Finset ι), Z i n ω) - 0‖}) = fun _ => 0 := funext hzero
      rw [hfun]
      exact tendsto_const_nhds
  | @insert a s ha ih =>
      have h1 : TendstoInMeasure P (Z a) atTop (fun _ => 0) := hZ a (Finset.mem_insert_self a s)
      have h2 : TendstoInMeasure P (fun n ω => ∑ i ∈ s, Z i n ω) atTop (fun _ => 0) :=
        ih fun i hi => hZ i (Finset.mem_insert_of_mem hi)
      have hsum := tendstoInMeasure_zero_add_real h1 h2
      refine hsum.congr_left fun n => EventuallyEq.of_eq (funext fun ω => ?_)
      rw [Finset.sum_insert ha]

end TendstoInMeasureAlgebra

section IntegralAlgebra

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The finite-variation integral against a constant path is zero. -/
private lemma finiteVariationIntegral_const_eq_zero (V : ℝ≥0 → Ω → ℝ) (c : ℝ) (t : ℝ≥0) (ω : Ω) :
    finiteVariationIntegral V (fun (_ : ℝ≥0) (_ : Ω) => c) t ω = 0 := by
  simp only [finiteVariationIntegral, pathIntegral]
  have hvar : pathVariation (fun (_ : ℝ≥0) => c) = fun _ => 0 := funext fun t ↦ pathVariation_const c t
  have h1 : (fun r : ℝ≥0 => (pathVariation (fun (_ : ℝ≥0) => c) r +
      ((fun (_ : ℝ≥0) => c) r - (fun _ : ℝ≥0 => c) 0)) / 2) = fun _ => 0 := by
    funext r
    simp [hvar]
  have h2 : (fun r : ℝ≥0 => (pathVariation (fun (_ : ℝ≥0) => c) r -
      ((fun (_ : ℝ≥0) => c) r - (fun _ : ℝ≥0 => c) 0)) / 2) = fun _ => 0 := by
    funext r
    simp [hvar]
  rw [h1, h2, pathMeasure_const 0]
  simp

omit [IsProbabilityMeasure P] in
/-- Almost surely continuous paths are almost surely locally bounded on each finite interval. -/
lemma eventually_locally_bounded_of_ae_continuous {H : ℝ≥0 → Ω → ℝ}
    (hHc : ∀ᵐ ω ∂P, Continuous fun t => H t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ C : ℝ, ∀ s ≤ t, |H s ω| ≤ C := by
  filter_upwards [hHc] with ω hω t
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hω.continuousOn
  refine ⟨C, fun s hs => ?_⟩
  have hs' : s ∈ Set.Icc (0 : ℝ≥0) t := ⟨bot_le, hs⟩
  simpa [Real.norm_eq_abs] using hC s hs'

/-- For an adapted process constant in time, the integral against it is zero, for any
integrable progressive integrand. -/
private lemma isSemimartingaleIntegral_const_integrator (h𝓕 : 𝓕.IsCompleteFor P)
    {c : Ω → ℝ} (hc : StronglyMeasurable[𝓕 0] c) {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyProgressive 𝓕 H) (hHc : ∀ᵐ ω ∂P, Continuous fun t => H t ω) :
    IsSemimartingaleIntegral 𝓕 P (fun (_ : ℝ≥0) (ω : Ω) => c ω) H (fun _ _ => 0) := by
  have hc_meas : Measurable[𝓕 0] c := hc.measurable
  let M : ℝ≥0 → Ω → ℝ := fun _ ω => c ω
  have hM : IsContinuousLocalMartingale 𝓕 P M :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := c) hc_meas).1
  have hbound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ C : ℝ, ∀ s ≤ t, |H s ω| ≤ C :=
    eventually_locally_bounded_of_ae_continuous hHc
  have hHM : IsMartingaleIntegrand 𝓕 P M H :=
    isMartingaleIntegrand_of_bounded h𝓕 hM hH hbound
  have hzero_lm : IsContinuousLocalMartingale 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ => (0 : ℝ)) measurable_const).1
  have hCov_constM_N : ∀ N : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P N →
      IsCovariation 𝓕 P M N (fun _ _ => (0 : ℝ)) := by
    intro N hN
    exact (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := c) hc_meas).2.2 N hN
  have hCov_zero_N : ∀ N : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P N →
      IsCovariation 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) N (fun _ _ => (0 : ℝ)) := by
    intro N hN
    exact (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ => (0 : ℝ)) measurable_const).2.2 N hN
  have hI0 : IsStochasticIntegral 𝓕 P M H (fun _ _ => (0 : ℝ)) :=
    { integrator := hM
      integrand := hHM
      isContinuousLocalMartingale := hzero_lm
      zero := .of_forall fun _ => rfl
      isCovariation := by
        intro N C hN hC
        have hC0 : Indistinguishable P C (fun _ _ => (0 : ℝ)) :=
          isCovariation_unique h𝓕 hM hN hC (hCov_constM_N N hN)
        have hFVind : Indistinguishable P (finiteVariationIntegral H C)
            (finiteVariationIntegral H (fun _ _ => (0 : ℝ))) :=
          (pathMeasure_congr_of_indistinguishable hC0).2.2 H
        have hFV0 : Indistinguishable P (finiteVariationIntegral H C) (fun _ _ => (0 : ℝ)) := by
          filter_upwards [hFVind] with ω hω t
          rw [hω t]
          exact finiteVariationIntegral_const_eq_zero H 0 t ω
        exact IsCovariation.congr h𝓕 (hCov_zero_N N hN)
          (Indistinguishable.refl P (fun _ _ => (0 : ℝ))) (Indistinguishable.refl P N) hFV0.symm }
  exact ((isSemimartingaleIntegral_special_cases h𝓕).1 M hM hHM).mpr hI0

/-- For continuous semi-martingales `X`, `Y` with covariation `C`, the integral of `H` against
`X Y` is the sum of the integrals of `H X` against `Y`, of `H Y` against `X`, and of `H` against
`C`. -/
private lemma integral_mul_eq_sum_of_covariation (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y C H J1 K L M : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C)
    (hXad : Adapted 𝓕 X) (hYad : Adapted 𝓕 Y)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t => X t ω)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω)
    (hH : Adapted 𝓕 H) (hHc : ∀ᵐ ω ∂P, Continuous fun t => H t ω)
    (hHprog : IsStronglyProgressive 𝓕 H)
    (hJ1 : IsSemimartingaleIntegral 𝓕 P (fun t ω => X t ω * Y t ω) H J1)
    (hK : IsSemimartingaleIntegral 𝓕 P Y (fun t ω => H t ω * X t ω) K)
    (hL : IsSemimartingaleIntegral 𝓕 P X (fun t ω => H t ω * Y t ω) L)
    (hM : IsSemimartingaleIntegral 𝓕 P C H M) :
    Indistinguishable P J1 (fun t ω => K t ω + L t ω + M t ω) := by
  have hC_saved := hC
  obtain ⟨Mx, Ax, Ny, By, hXdec, hYdec, hMN⟩ := hC
  have hX_sm : IsContinuousSemimartingale 𝓕 P X := ⟨Mx, Ax, hXdec⟩
  have hY_sm : IsContinuousSemimartingale 𝓕 P Y := ⟨Ny, By, hYdec⟩
  obtain ⟨I, hI⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hY_sm hXad).2 hXc
  obtain ⟨J, hJ⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hX_sm hYad).2 hYc
  have hparts : Indistinguishable P (fun t ω => X t ω * Y t ω)
      (fun t ω => X 0 ω * Y 0 ω + I t ω + J t ω + C t ω) :=
    (integration_by_parts h𝓕 hI hJ hC_saved).1
  have hJ1_rhs : IsSemimartingaleIntegral 𝓕 P
      (fun t ω => X 0 ω * Y 0 ω + I t ω + J t ω + C t ω) H J1 :=
    IsSemimartingaleIntegral.congr h𝓕 hJ1 hparts (Indistinguishable.refl P J1)
  have hConst : IsSemimartingaleIntegral 𝓕 P (fun t ω => X 0 ω * Y 0 ω) H (fun _ _ => 0) :=
    isSemimartingaleIntegral_const_integrator h𝓕
      ((hXdec.adapted 0).stronglyMeasurable.mul (hYdec.adapted 0).stronglyMeasurable) hHprog hHc
  have hI_HK : IsSemimartingaleIntegral 𝓕 P I H K :=
    ((IsSemimartingaleIntegral.chain h𝓕 hH hHc hI) K).mpr hK
  have hJ_HL : IsSemimartingaleIntegral 𝓕 P J H L :=
    ((IsSemimartingaleIntegral.chain h𝓕 hH hHc hJ) L).mpr hL
  have h1 := IsSemimartingaleIntegral.linear_integrator h𝓕 hH hHc hConst hI_HK 1 1
  have h1' : IsSemimartingaleIntegral 𝓕 P (fun t ω => X 0 ω * Y 0 ω + I t ω) H K := by
    simpa using h1
  have h2 := IsSemimartingaleIntegral.linear_integrator h𝓕 hH hHc h1' hJ_HL 1 1
  have h2' : IsSemimartingaleIntegral 𝓕 P
      (fun t ω => (X 0 ω * Y 0 ω + I t ω) + J t ω) H (fun t ω => K t ω + L t ω) := by
    simpa using h2
  have h3 := IsSemimartingaleIntegral.linear_integrator h𝓕 hH hHc h2' hM 1 1
  have h3' : IsSemimartingaleIntegral 𝓕 P
      (fun t ω => X 0 ω * Y 0 ω + I t ω + J t ω + C t ω) H
      (fun t ω => K t ω + L t ω + M t ω) := by
    simpa using h3
  exact isSemimartingaleIntegral_unique h𝓕 hJ1_rhs h3'

end IntegralAlgebra

section SumMulIncrements

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Auxiliary form of [kallenberg2021], Theorem 18.18, for weighted quadratic sums: For continuous
semi-martingales `X` and `Y` with covariation `C` and a continuous adapted integrand `H`, the
left-endpoint sums `∑ H (s_k) ΔX_k ΔY_k` along partitions of `[0, t]` with mesh tending to `0`
converge in probability to the Stieltjes integral `H · C`. -/
theorem tendstoInMeasure_sum_mul_increments (h𝓕 : 𝓕.IsCompleteFor P) {X Y C H : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) (hH : Adapted 𝓕 H)
    (hHc : ∀ᵐ ω ∂P, Continuous fun t => H t ω)
    {t : ℝ≥0} {κ : ℕ → ℕ} {s : ℕ → ℕ → ℝ≥0} (hs0 : ∀ n, s n 0 = 0) (hst : ∀ n, s n (κ n) = t)
    (hmono : ∀ n, ∀ k < κ n, s n k ≤ s n (k + 1))
    (hmesh : Tendsto (fun n => (Finset.range (κ n)).sup fun k => s n (k + 1) - s n k) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range (κ n),
      H (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω) *
        (Y (s n (k + 1)) ω - Y (s n k) ω))
      atTop (fun ω => finiteVariationIntegral H C t ω) := by
  classical
  have hC_saved := hC
  obtain ⟨Mx, Ax, Ny, By, hXdec, hYdec, hMN⟩ := hC
  have hX_sm : IsContinuousSemimartingale 𝓕 P X := ⟨Mx, Ax, hXdec⟩
  have hY_sm : IsContinuousSemimartingale 𝓕 P Y := ⟨Ny, By, hYdec⟩
  have hXad := hXdec.adapted
  have hYad := hYdec.adapted
  have hXc := IsContinuousSemimartingaleDecomposition.continuous_ae hXdec
  have hYc := IsContinuousSemimartingaleDecomposition.continuous_ae hYdec
  -- Continuous version of the integrand.
  obtain ⟨H', hH'strong, hH'c, hHH'⟩ :=
    exists_continuous_indistinguishable h𝓕 hH.stronglyAdapted hHc
  have hH'ad : Adapted 𝓕 H' := hH'strong.adapted
  have hH'prog : IsStronglyProgressive 𝓕 H' := hH'strong.isStronglyProgressive_of_continuous hH'c
  have hH'c_ae : ∀ᵐ ω ∂P, Continuous fun t => H' t ω := .of_forall hH'c
  -- Integration by parts for `X` and `Y`.
  obtain ⟨I, hI⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hY_sm hXad).2 hXc
  obtain ⟨J, hJ⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hX_sm hYad).2 hYc
  have hparts_all := integration_by_parts h𝓕 hI hJ hC_saved
  have hXY_sm := hparts_all.2
  have hXYad : Adapted 𝓕 (fun t ω => X t ω * Y t ω) := by
    obtain ⟨Mxy, Axy, hdec⟩ := hXY_sm
    exact hdec.adapted
  have hXYc : ∀ᵐ ω ∂P, Continuous fun t => X t ω * Y t ω := by
    filter_upwards [hXc, hYc] with ω hx hy
    exact hx.mul hy
  -- Existence of the integrals with integrand `H'`.
  obtain ⟨J1, hJ1⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hXY_sm hH'ad).2 hH'c_ae
  have hHX_ad : Adapted 𝓕 (fun t ω => H' t ω * X t ω) := hH'ad.mul hXad
  have hHXc : ∀ᵐ ω ∂P, Continuous fun t => H' t ω * X t ω := by
    filter_upwards [hXc] with ω hx
    exact (hH'c ω).mul hx
  obtain ⟨K, hK⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hY_sm hHX_ad).2 hHXc
  have hHY_ad : Adapted 𝓕 (fun t ω => H' t ω * Y t ω) := hH'ad.mul hYad
  have hHYc : ∀ᵐ ω ∂P, Continuous fun t => H' t ω * Y t ω := by
    filter_upwards [hYc] with ω hy
    exact (hH'c ω).mul hy
  obtain ⟨L, hL⟩ := (exists_isSemimartingaleIntegral_of_continuous h𝓕 hX_sm hHY_ad).2 hHYc
  -- The Stieltjes integral against `C`.
  have hCdec : IsContinuousSemimartingaleDecomposition 𝓕 P C (fun _ _ => 0) C :=
    isContinuousSemimartingaleDecomposition_of_covariation hC_saved
  have hMv : IsMartingaleIntegrand 𝓕 P Mx H' :=
    isMartingaleIntegrand_of_bounded h𝓕 hXdec.isContinuousLocalMartingale hH'prog
      (eventually_locally_bounded_of_ae_continuous hH'c_ae)
  have hHvarC : IsVariationIntegrand 𝓕 P C H' :=
    isVariationIntegrand_covariation h𝓕 hXdec.isContinuousLocalMartingale
      hYdec.isContinuousLocalMartingale hMv hMN
  have hM : IsSemimartingaleIntegral 𝓕 P C H' (finiteVariationIntegral H' C) :=
    ((isSemimartingaleIntegral_special_cases h𝓕).2 C hCdec hHvarC).mpr (Indistinguishable.refl P _)
  have hdecomp : Indistinguishable P J1
      (fun t ω => K t ω + L t ω + finiteVariationIntegral H' C t ω) :=
    integral_mul_eq_sum_of_covariation h𝓕 hC_saved hXad hYad hXc hYc hH'ad hH'c_ae hH'prog hJ1 hK hL hM
  -- Riemann sums converge in probability.
  have hRA := tendstoInMeasure_riemann_integral h𝓕 hXY_sm hH'ad hH'c_ae hJ1 hs0 hst hmono hmesh
  have hRB := tendstoInMeasure_riemann_integral h𝓕 hY_sm hHX_ad hHXc hK hs0 hst hmono hmesh
  have hRC := tendstoInMeasure_riemann_integral h𝓕 hX_sm hHY_ad hHYc hL hs0 hst hmono hmesh
  have hA_val : TendstoInMeasure P (fun n ω =>
      (∑ k ∈ Finset.range (κ n), H' (s n k) ω *
        (X (s n (k + 1)) ω * Y (s n (k + 1)) ω - X (s n k) ω * Y (s n k) ω)) -
        J1 t ω) atTop (fun _ => 0) := by
    have h := TendstoInMeasure.zero_of_runningSup (P := P) (t := t) hRA
    refine h.congr_left fun n => EventuallyEq.of_eq (funext fun ω => ?_)
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt := Finset.mem_range.mp hk
    have hle1 : s n (k + 1) ≤ t := partition_le_top (hst n) (hmono n) (Nat.succ_le_of_lt hklt)
    have hle0 : s n k ≤ t := partition_le_top (hst n) (hmono n) (Nat.le_of_lt hklt)
    rw [min_eq_right hle1, min_eq_right hle0]
  have hB_val : TendstoInMeasure P (fun n ω =>
      (∑ k ∈ Finset.range (κ n), H' (s n k) ω * X (s n k) ω *
        (Y (s n (k + 1)) ω - Y (s n k) ω)) - K t ω) atTop (fun _ => 0) := by
    have h := TendstoInMeasure.zero_of_runningSup (P := P) (t := t) hRB
    refine h.congr_left fun n => EventuallyEq.of_eq (funext fun ω => ?_)
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt := Finset.mem_range.mp hk
    have hle1 : s n (k + 1) ≤ t := partition_le_top (hst n) (hmono n) (Nat.succ_le_of_lt hklt)
    have hle0 : s n k ≤ t := partition_le_top (hst n) (hmono n) (Nat.le_of_lt hklt)
    rw [min_eq_right hle1, min_eq_right hle0]
  have hC_val : TendstoInMeasure P (fun n ω =>
      (∑ k ∈ Finset.range (κ n), H' (s n k) ω * Y (s n k) ω *
        (X (s n (k + 1)) ω - X (s n k) ω)) - L t ω) atTop (fun _ => 0) := by
    have h := TendstoInMeasure.zero_of_runningSup (P := P) (t := t) hRC
    refine h.congr_left fun n => EventuallyEq.of_eq (funext fun ω => ?_)
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt := Finset.mem_range.mp hk
    have hle1 : s n (k + 1) ≤ t := partition_le_top (hst n) (hmono n) (Nat.succ_le_of_lt hklt)
    have hle0 : s n k ≤ t := partition_le_top (hst n) (hmono n) (Nat.le_of_lt hklt)
    rw [min_eq_right hle1, min_eq_right hle0]
  -- Combine the three convergences.
  let S : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Finset.range (κ n),
    H' (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω) *
      (Y (s n (k + 1)) ω - Y (s n k) ω)
  have hcomb : TendstoInMeasure P (fun n ω =>
      ((∑ k ∈ Finset.range (κ n), H' (s n k) ω *
        (X (s n (k + 1)) ω * Y (s n (k + 1)) ω - X (s n k) ω * Y (s n k) ω)) - J1 t ω) -
      ((∑ k ∈ Finset.range (κ n), H' (s n k) ω * X (s n k) ω *
        (Y (s n (k + 1)) ω - Y (s n k) ω)) - K t ω) -
      ((∑ k ∈ Finset.range (κ n), H' (s n k) ω * Y (s n k) ω *
        (X (s n (k + 1)) ω - X (s n k) ω)) - L t ω))
      atTop (fun _ => 0) :=
    tendstoInMeasure_zero_sub_real (tendstoInMeasure_zero_sub_real hA_val hB_val) hC_val
  have hpoint : ∀ n ω,
      (((∑ k ∈ Finset.range (κ n), H' (s n k) ω *
        (X (s n (k + 1)) ω * Y (s n (k + 1)) ω - X (s n k) ω * Y (s n k) ω)) - J1 t ω) -
      ((∑ k ∈ Finset.range (κ n), H' (s n k) ω * X (s n k) ω *
        (Y (s n (k + 1)) ω - Y (s n k) ω)) - K t ω) -
      ((∑ k ∈ Finset.range (κ n), H' (s n k) ω * Y (s n k) ω *
        (X (s n (k + 1)) ω - X (s n k) ω)) - L t ω)) =
      S n ω - (J1 t ω - K t ω - L t ω) := by
    intro n ω
    have hident : S n ω =
        (∑ k ∈ Finset.range (κ n), H' (s n k) ω *
          (X (s n (k + 1)) ω * Y (s n (k + 1)) ω - X (s n k) ω * Y (s n k) ω)) -
        (∑ k ∈ Finset.range (κ n), H' (s n k) ω * X (s n k) ω *
          (Y (s n (k + 1)) ω - Y (s n k) ω)) -
        (∑ k ∈ Finset.range (κ n), H' (s n k) ω * Y (s n k) ω *
          (X (s n (k + 1)) ω - X (s n k) ω)) := by
      simp only [S]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hident]
    ring
  have hSdiff : TendstoInMeasure P (fun n ω => S n ω - (J1 t ω - K t ω - L t ω))
      atTop (fun _ => 0) :=
    hcomb.congr_left fun n => EventuallyEq.of_eq (funext fun ω => hpoint n ω)
  -- Identify the limit with `finiteVariationIntegral H' C t`.
  have hlimit_eq : (fun ω => J1 t ω - K t ω - L t ω) =ᵐ[P]
      (fun ω => finiteVariationIntegral H' C t ω) := by
    filter_upwards [hdecomp] with ω hω
    have h := hω t
    linarith
  have hleft : ∀ n, (fun ω => S n ω - (J1 t ω - K t ω - L t ω)) =ᵐ[P]
      (fun ω => S n ω - finiteVariationIntegral H' C t ω) := by
    intro n
    filter_upwards [hlimit_eq] with ω hω
    rw [hω]
  have hSdiff' : TendstoInMeasure P (fun n ω => S n ω - finiteVariationIntegral H' C t ω)
      atTop (fun _ => 0) :=
    TendstoInMeasure.congr hleft EventuallyEq.rfl hSdiff
  -- Replace `H'` by `H`.
  have hS_eq : ∀ n, (fun ω => S n ω) =ᵐ[P]
      (fun ω => ∑ k ∈ Finset.range (κ n),
        H (s n k) ω * (X (s n (k + 1)) ω - X (s n k) ω) *
          (Y (s n (k + 1)) ω - Y (s n k) ω)) := by
    intro n
    filter_upwards [hHH'] with ω hω
    simp only [S]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show H' (s n k) ω = H (s n k) ω from (hω (s n k)).symm]
  have hS_eq' : ∀ n, (fun ω => S n ω - finiteVariationIntegral H' C t ω) =ᵐ[P]
      (fun ω => (∑ k ∈ Finset.range (κ n), H (s n k) ω *
        (X (s n (k + 1)) ω - X (s n k) ω) *
          (Y (s n (k + 1)) ω - Y (s n k) ω)) - finiteVariationIntegral H' C t ω) := by
    intro n
    filter_upwards [hS_eq n] with ω hω
    rw [hω]
  have hS_target : TendstoInMeasure P (fun n ω =>
      (∑ k ∈ Finset.range (κ n), H (s n k) ω *
        (X (s n (k + 1)) ω - X (s n k) ω) *
          (Y (s n (k + 1)) ω - Y (s n k) ω)) - finiteVariationIntegral H' C t ω)
      atTop (fun _ => 0) :=
    TendstoInMeasure.congr hS_eq' EventuallyEq.rfl hSdiff'
  have hFV_HH' : (fun ω => finiteVariationIntegral H' C t ω) =ᵐ[P]
      (fun ω => finiteVariationIntegral H C t ω) := by
    filter_upwards [hHH'] with ω hω
    have hfun : (fun s => H' s ω) = fun s => H s ω :=
      funext fun s => (hω s).symm
    simp only [finiteVariationIntegral]
    rw [hfun]
  have hleft2 : ∀ n, (fun ω =>
      (∑ k ∈ Finset.range (κ n), H (s n k) ω *
        (X (s n (k + 1)) ω - X (s n k) ω) *
          (Y (s n (k + 1)) ω - Y (s n k) ω)) - finiteVariationIntegral H' C t ω) =ᵐ[P]
      (fun ω => (∑ k ∈ Finset.range (κ n), H (s n k) ω *
        (X (s n (k + 1)) ω - X (s n k) ω) *
          (Y (s n (k + 1)) ω - Y (s n k) ω)) - finiteVariationIntegral H C t ω) := by
    intro n
    filter_upwards [hFV_HH'] with ω hω
    rw [hω]
  have hfinal := hS_target.congr_left hleft2
  exact tendstoInMeasure_of_sub_zero hfinal

end SumMulIncrements

end Kallenberg.Internal.StochasticCalculus
