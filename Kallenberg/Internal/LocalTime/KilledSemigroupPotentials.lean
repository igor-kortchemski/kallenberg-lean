/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Feller.Paths
public import Kallenberg.Internal.Feller.CanonicalFellerProcess
public import Kallenberg.Internal.Feller.TransitionKernels
public import Kallenberg.Internal.Feller.ResolventEquation

/-! # Auxiliary results: Checks on the killed semigroup and excessive functions

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcessiveFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- The expectation `E_x g(X_t) = ∫ g(x_t) dP_x` of a function on the state space at a fixed time.
-/
private noncomputable def evalIntegral (Q : Kernel (OnePoint S) (FellerPath S)) (g : OnePoint S → ℝ)
    (t : ℝ≥0) (x : OnePoint S) : ℝ :=
  ∫ ω : FellerPath S, g (ω.1 t) ∂Q x

/-- The discounted potential `∫_0^∞ e^{-α t} E_x g(X_t) dt` of a function on the state space. -/
private noncomputable def weightedEvalIntegral (Q : Kernel (OnePoint S) (FellerPath S)) (α : ℝ≥0)
    (g : OnePoint S → ℝ) (x : OnePoint S) : ℝ :=
  ∫ t : ℝ≥0, Real.exp (-(α * t)) * evalIntegral Q g t x ∂lebesgueNNReal

omit [SecondCountableTopology S] [BorelSpace (OnePoint S)] in
/-- For a function `g` on `S ∪ {∞}` with `g(∞) = 0`, the killed transition of the process of the
coordinates equals the full expectation `E_x g(X_t)`: off the event `{t < ζ}` the process is at `∞`,
where `g` vanishes. -/
theorem killedTransition_eq_integral_eval {g : OnePoint S → ℝ} (h0 : g OnePoint.infty = 0) (t : ℝ≥0) (x : OnePoint S) :
    killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) t g x =
      ∫ ω, g (ω.1 t) ∂Q x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω ↦ ?_
  have hle : terminalTime ω.1 ≤ (t : WithTop ℝ≥0) := not_lt.mp hω
  have hinf : ω.1 t = OnePoint.infty :=
    (Kallenberg.eq_infty_iff_terminalTime_le ω t).1.2 hle
  change g (ω.1 t) = 0
  rw [hinf, h0]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace (OnePoint S)] in
/-- A nonnegative function has a nonnegative expectation. -/
private lemma evalIntegral_nonneg (Q : Kernel (OnePoint S) (FellerPath S)) {g : OnePoint S → ℝ}
    (hg : ∀ y, 0 ≤ g y) (t : ℝ≥0) (x : OnePoint S) :
    0 ≤ evalIntegral Q g t x :=
  integral_nonneg fun ω ↦ hg (ω.1 t)

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- A bound on the absolute value of a function bounds its expectation in absolute value. -/
private lemma abs_evalIntegral_le (hQ : IsFellerFamily T Q) {g : OnePoint S → ℝ} {C : ℝ}
    (hg : ∀ y, |g y| ≤ C) (t : ℝ≥0) (x : OnePoint S) :
    |evalIntegral Q g t x| ≤ C := by
  have hMK : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have : IsProbabilityMeasure (Q x) := hMK.isProbabilityMeasure x
  calc
    |evalIntegral Q g t x| = ‖evalIntegral Q g t x‖ := (Real.norm_eq_abs _).symm
    _ ≤ C * (Q x).real Set.univ := by
        refine norm_integral_le_of_norm_le_const ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs]
        exact hg (ω.1 t)
    _ = C := by simp

/-- The exponential weight `e^{-α t}` is integrable on `ℝ≥0` for `α > 0`. -/
private lemma integrable_exp_neg_mul {α : ℝ≥0} (hα : 0 < α) :
    Integrable (fun t : ℝ≥0 ↦ Real.exp (-(α * t))) lebesgueNNReal := by
  have hlam : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have h := Kallenberg.Internal.Feller.integrable_exp_weight (lam := (α : ℝ)) hlam
  refine h.congr ?_
  filter_upwards with t
  congr 1
  ring

/-- The integral of the exponential weight on `ℝ≥0` is `α⁻¹`. -/
private lemma integral_exp_neg_mul {α : ℝ≥0} (hα : 0 < α) :
    (∫ t : ℝ≥0, Real.exp (-(α * t)) ∂lebesgueNNReal) = (α : ℝ)⁻¹ := by
  have hlam : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have h := Kallenberg.Internal.Feller.integral_exp_weight (lam := (α : ℝ)) hlam
  rw [← h]
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  ring

omit [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- A nonnegative upper bound on `|g|` is nonnegative. -/
private lemma nonneg_of_abs_bound {g : OnePoint S → ℝ} {C : ℝ} (hC : ∀ y, |g y| ≤ C) : 0 ≤ C :=
  le_trans (abs_nonneg (g OnePoint.infty)) (hC OnePoint.infty)

/-- Joint measurability of `(x, t) ↦ E_x g(X_t)` for measurable `g`. -/
private lemma measurable_evalIntegral_pair (hQ : IsFellerFamily T Q) {g : OnePoint S → ℝ}
    (hg : Measurable g) :
    Measurable (fun p : OnePoint S × ℝ≥0 ↦ evalIntegral Q g p.2 p.1) := by
  let κ : Kernel (OnePoint S × ℝ≥0) (FellerPath S) := Q.comap Prod.fst measurable_fst
  have hEval : Measurable (fun q : (OnePoint S × ℝ≥0) × FellerPath S ↦ q.2.1 q.1.2) := by
    have h1 : Measurable (fun q : (OnePoint S × ℝ≥0) × FellerPath S ↦ ((q.1).2, q.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    exact Kallenberg.measurable_eval_and_fellerShift.1.comp h1
  have hF : StronglyMeasurable (fun q : (OnePoint S × ℝ≥0) × FellerPath S ↦ g (q.2.1 q.1.2)) :=
    (hg.comp hEval).stronglyMeasurable
  have hMK : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have hI : StronglyMeasurable (fun p : OnePoint S × ℝ≥0 ↦
      ∫ ω : FellerPath S, g (ω.1 p.2) ∂κ p) :=
    StronglyMeasurable.integral_kernel_prod_right (κ := κ) hF
  simpa [κ, evalIntegral] using hI.measurable

/-- Measurability of the discounted potential in the initial state. -/
private lemma measurable_weightedEvalIntegral (hQ : IsFellerFamily T Q) {α : ℝ≥0}
    {g : OnePoint S → ℝ} (hg : Measurable g) :
    Measurable (weightedEvalIntegral Q α g) := by
  have hV := measurable_evalIntegral_pair hQ hg
  have hH : Measurable (fun p : OnePoint S × ℝ≥0 ↦
      Real.exp (-(α * p.2)) * evalIntegral Q g p.2 p.1) := by
    have hexp : Measurable (fun p : OnePoint S × ℝ≥0 ↦ Real.exp (-(α * p.2))) := by
      fun_prop
    exact hexp.mul hV
  have hI : StronglyMeasurable (fun x : OnePoint S ↦ ∫ t : ℝ≥0,
      Real.exp (-(α * t)) * evalIntegral Q g t x ∂lebesgueNNReal) :=
    StronglyMeasurable.integral_prod_right' hH.stronglyMeasurable
  show Measurable fun x : OnePoint S ↦ ∫ t : ℝ≥0,
    Real.exp (-(α * t)) * evalIntegral Q g t x ∂lebesgueNNReal
  exact hI.measurable

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- The discounted potential of a bounded function is bounded. -/
private lemma abs_weightedEvalIntegral_le (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {g : OnePoint S → ℝ} {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    (x : OnePoint S) :
    |weightedEvalIntegral Q α g x| ≤ C * (α : ℝ)⁻¹ := by
  have hC0 : 0 ≤ C := nonneg_of_abs_bound hC
  have hExp := integrable_exp_neg_mul hα
  calc
    |weightedEvalIntegral Q α g x| = ‖weightedEvalIntegral Q α g x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t : ℝ≥0, C * Real.exp (-(α * t)) ∂lebesgueNNReal := by
        refine norm_integral_le_of_norm_le (hExp.const_mul C) ?_
        filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc
          Real.exp (-(α * t)) * |evalIntegral Q g t x|
              ≤ Real.exp (-(α * t)) * C :=
            mul_le_mul_of_nonneg_left (abs_evalIntegral_le hQ hC t x) (Real.exp_pos _).le
          _ = C * Real.exp (-(α * t)) := mul_comm _ _
    _ = C * ∫ t : ℝ≥0, Real.exp (-(α * t)) ∂lebesgueNNReal := by rw [integral_const_mul]
    _ = C * (α : ℝ)⁻¹ := by rw [integral_exp_neg_mul hα]

/-- The discounted potential vanishes at the cemetery point when `g(∞) = 0`. -/
private lemma weightedEvalIntegral_infty (hQ : IsFellerFamily T Q) {α : ℝ≥0}
    {g : OnePoint S → ℝ} (hg : Measurable g) (h0 : g OnePoint.infty = 0) :
    weightedEvalIntegral Q α g OnePoint.infty = 0 := by
  obtain ⟨μ, hμ, -⟩ := hQ.exists_kernels
  have hv : ∀ t : ℝ≥0, evalIntegral Q g t OnePoint.infty = 0 := by
    intro t
    dsimp only [evalIntegral]
    have hmap : (Q OnePoint.infty).map (fun y : FellerPath S ↦ y.1 t) =
        Measure.dirac OnePoint.infty := by
      rw [Kallenberg.Internal.Feller.map_eval_eq_kernel hQ hμ OnePoint.infty t, hμ.absorbing_infty t]
    rw [← integral_map (Kallenberg.Internal.Feller.measurable_fellerPath_eval t).aemeasurable
      hg.aestronglyMeasurable, hmap]
    simp [h0]
  simp [weightedEvalIntegral, hv]

/-- Integrability of `t ↦ e^{-α t} E_x g(X_t)` for bounded measurable `g`. -/
private lemma integrable_exp_mul_evalIntegral (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {g : OnePoint S → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    (x : OnePoint S) :
    Integrable (fun t : ℝ≥0 ↦ Real.exp (-(α * t)) * evalIntegral Q g t x) lebesgueNNReal := by
  have hC0 : 0 ≤ C := nonneg_of_abs_bound hC
  have hExp := integrable_exp_neg_mul hα
  have hmeas : Measurable (fun t : ℝ≥0 ↦
      Real.exp (-(α * t)) * evalIntegral Q g t x) := by
    have hV := measurable_evalIntegral_pair hQ hg
    have hcomp : Measurable (fun t : ℝ≥0 ↦ (x, t)) := measurable_const.prodMk measurable_id
    have hexp : Measurable (fun t : ℝ≥0 ↦ Real.exp (-(α * t))) := by fun_prop
    exact hexp.mul (hV.comp hcomp)
  refine (hExp.const_mul C).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-(α * t)) * |evalIntegral Q g t x|
        ≤ Real.exp (-(α * t)) * C :=
      mul_le_mul_of_nonneg_left (abs_evalIntegral_le hQ hC t x) (Real.exp_pos _).le
    _ = C * Real.exp (-(α * t)) := mul_comm _ _

/-- Joint integrability of `(ω, t) ↦ e^{-α t} E_{X_h ω} g(X_t)` for Fubini. -/
private lemma integrable_shifted_integrand_prod (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {g : OnePoint S → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    (h : ℝ≥0) (x : OnePoint S) :
    Integrable (fun p : FellerPath S × ℝ≥0 ↦
      Real.exp (-(α * p.2)) * evalIntegral Q g p.2 (p.1.1 h)) ((Q x).prod lebesgueNNReal) := by
  have hC0 : 0 ≤ C := nonneg_of_abs_bound hC
  have hMK : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have : IsProbabilityMeasure (Q x) := hMK.isProbabilityMeasure x
  have hExp : Integrable (fun p : FellerPath S × ℝ≥0 ↦ Real.exp (-(α * p.2)))
      ((Q x).prod lebesgueNNReal) := (integrable_exp_neg_mul hα).comp_snd (Q x)
  have hmeas : Measurable (fun p : FellerPath S × ℝ≥0 ↦
      Real.exp (-(α * p.2)) * evalIntegral Q g p.2 (p.1.1 h)) := by
    have hV := measurable_evalIntegral_pair hQ hg
    have hshift : Measurable (fun p : FellerPath S × ℝ≥0 ↦ (p.1.1 h, p.2)) :=
      ((Kallenberg.Internal.Feller.measurable_fellerPath_eval h).comp measurable_fst).prodMk measurable_snd
    have hexp : Measurable (fun p : FellerPath S × ℝ≥0 ↦ Real.exp (-(α * p.2))) := by fun_prop
    exact hexp.mul (hV.comp hshift)
  refine (hExp.const_mul C).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-(α * p.2)) * |evalIntegral Q g p.2 (p.1.1 h)|
        ≤ Real.exp (-(α * p.2)) * C :=
      mul_le_mul_of_nonneg_left (abs_evalIntegral_le hQ hC p.2 (p.1.1 h)) (Real.exp_pos _).le
    _ = C * Real.exp (-(α * p.2)) := mul_comm _ _

/-- The Markov property at time `h` for the expectation of `g(X_{h+t})`. -/
private lemma evalIntegral_add (hQ : IsFellerFamily T Q) {g : OnePoint S → ℝ}
    (hg : Measurable g) (hb : ∃ C, ∀ x, |g x| ≤ C)
    (h t : ℝ≥0) (x : OnePoint S) :
    evalIntegral Q g (h + t) x = ∫ ω : FellerPath S, evalIntegral Q g t (ω.1 h) ∂Q x := by
  rcases hb with ⟨C, hgC⟩
  obtain ⟨hP, -, hX⟩ := Kallenberg.Internal.Feller.isFellerProcess_canonical hQ (Measure.dirac x)
  rw [Measure.dirac_bind Q.measurable] at hP hX
  have : IsProbabilityMeasure (Q x) := hP
  obtain ⟨μ', hμ', hk⟩ := hX.exists_kernels
  have hst : h ≤ h + t := le_add_right le_rfl
  have hcond := Kallenberg.Internal.Feller.condExp_comp_ae_eq (P := Q x) hk hst hg ⟨C, hgC⟩
  have hsub : (h + t) - h = t := add_tsub_cancel_left h t
  rw [hsub] at hcond
  have hcond' : (Q x)[fun ω : FellerPath S ↦ g (ω.1 (h + t)) | fellerFiltration S h] =ᵐ[Q x]
      fun ω ↦ ∫ y, g y ∂μ' t (ω.1 h) := by
    simpa only [Function.comp_def] using hcond
  have hInt := integral_condExp (μ := Q x) (m := fellerFiltration S h)
    (f := fun ω : FellerPath S ↦ g (ω.1 (h + t))) ((fellerFiltration S).le h)
  calc
    evalIntegral Q g (h + t) x
        = ∫ ω : FellerPath S, g (ω.1 (h + t)) ∂Q x := rfl
    _ = ∫ ω, (Q x)[fun ω : FellerPath S ↦ g (ω.1 (h + t)) | fellerFiltration S h] ω ∂Q x := by
        rw [hInt]
    _ = ∫ ω, ∫ y, g y ∂μ' t (ω.1 h) ∂Q x := by
        refine integral_congr_ae ?_
        filter_upwards [hcond'] with ω hω
        exact hω
    _ = ∫ ω, evalIntegral Q g t (ω.1 h) ∂Q x := by
        apply integral_congr_ae
        filter_upwards with ω
        dsimp only [evalIntegral]
        rw [← Kallenberg.Internal.Feller.map_eval_eq_kernel hQ hμ' (ω.1 h) t]
        exact integral_map (Kallenberg.Internal.Feller.measurable_fellerPath_eval t).aemeasurable
          hg.aestronglyMeasurable

/-- Resolvent identity: for `α > 0` and bounded measurable `g` vanishing at `∞`, the discounted
killed semigroup at time `h` applied to the potential of `g` is the tail integral
`∫_h^∞ e^{-α s} E_x g(X_s) ds`. -/
theorem exp_mul_killedTransition_eq_integral_Ici (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {g : OnePoint S → ℝ} (hg : Measurable g) (hb : ∃ C, ∀ x, |g x| ≤ C)
    (h0 : g OnePoint.infty = 0) (h : ℝ≥0) (x : OnePoint S) :
    Real.exp (-(α * h)) *
        killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h
          (fun z ↦ ∫ t : ℝ≥0, Real.exp (-(α * t)) * ∫ ω, g (ω.1 t) ∂Q z ∂lebesgueNNReal) x =
      ∫ s in Set.Ici h, Real.exp (-(α * s)) * ∫ ω, g (ω.1 s) ∂Q x ∂lebesgueNNReal := by
  rw [← integral_indicator measurableSet_Ici]
  change Real.exp (-(α * h)) *
      killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h
        (weightedEvalIntegral Q α g) x =
    ∫ s : ℝ≥0, (Set.Ici h).indicator
      (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) * evalIntegral Q g s x) s ∂lebesgueNNReal
  rcases hb with ⟨C, hC⟩
  have hC0 : 0 ≤ C := nonneg_of_abs_bound hC
  have hMK : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have : IsProbabilityMeasure (Q x) := hMK.isProbabilityMeasure x
  have hαpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hw_zero : weightedEvalIntegral Q α g OnePoint.infty = 0 :=
    weightedEvalIntegral_infty hQ hg h0
  have hkill := killedTransition_eq_integral_eval (Q := Q) hw_zero h x
  have hFint := integrable_shifted_integrand_prod (Q := Q) hQ hα hg hC h x
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-(α * Real.toNNReal u)) *
    evalIntegral Q g (Real.toNNReal u) x
  calc
    Real.exp (-(α * h)) *
        killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h
          (weightedEvalIntegral Q α g) x
        = Real.exp (-(α * h)) *
            ∫ ω : FellerPath S, weightedEvalIntegral Q α g (ω.1 h) ∂Q x := by rw [hkill]
    _ = Real.exp (-(α * h)) *
          ∫ ω : FellerPath S, ∫ t : ℝ≥0,
            Real.exp (-(α * t)) * evalIntegral Q g t (ω.1 h) ∂lebesgueNNReal ∂Q x := by
        congr 1
    _ = Real.exp (-(α * h)) *
          ∫ t : ℝ≥0, ∫ ω : FellerPath S,
            Real.exp (-(α * t)) * evalIntegral Q g t (ω.1 h) ∂Q x ∂lebesgueNNReal := by
        rw [integral_integral_swap hFint]
    _ = Real.exp (-(α * h)) *
          ∫ t : ℝ≥0, Real.exp (-(α * t)) * evalIntegral Q g (h + t) x
            ∂lebesgueNNReal := by
        congr 1
        apply integral_congr_ae
        filter_upwards with t
        rw [integral_const_mul]
        congr 1
        rw [evalIntegral_add hQ hg ⟨C, hC⟩ h t x]
    _ = ∫ t : ℝ≥0, Real.exp (-(α * h)) *
          (Real.exp (-(α * t)) * evalIntegral Q g (h + t) x) ∂lebesgueNNReal := by
        rw [integral_const_mul]
    _ = ∫ t : ℝ≥0, Real.exp (-(α * (h + t))) * evalIntegral Q g (h + t) x
          ∂lebesgueNNReal := by
        apply integral_congr_ae
        filter_upwards with t
        rw [← mul_assoc, ← Real.exp_add]
        congr 1
        ring_nf
    _ = ∫ t : ℝ≥0, φ ((h : ℝ) + (t : ℝ)) ∂lebesgueNNReal := by
        apply integral_congr_ae
        filter_upwards with t
        dsimp only [φ]
        have ht : Real.toNNReal ((h : ℝ) + (t : ℝ)) = h + t := by
          rw [← NNReal.coe_add, Real.toNNReal_coe]
        rw [ht, NNReal.coe_add]
    _ = ∫ u in Set.Ici (h : ℝ), φ u := by
        rw [Kallenberg.Internal.Feller.integral_add_lebesgueNNReal φ h]
    _ = ∫ s : ℝ≥0, (Set.Ici h).indicator
          (fun s : ℝ≥0 ↦ Real.exp (-(α * s)) * evalIntegral Q g s x) s ∂lebesgueNNReal := by
        rw [Kallenberg.Internal.Feller.setIntegral_Ici_eq_indicator_lebesgueNNReal φ h]
        apply integral_congr_ae
        filter_upwards with s
        by_cases hs : s ∈ Set.Ici h
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
          dsimp only [φ]
          rw [Real.toNNReal_coe]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]

/-- The resolvent identity in terms of the private integral notation. -/
private lemma exp_mul_killedTransition_eq_integral_Ici_weighted (hQ : IsFellerFamily T Q)
    {α : ℝ≥0} (hα : 0 < α) {g : OnePoint S → ℝ} (hg : Measurable g)
    (hb : ∃ C, ∀ x, |g x| ≤ C) (h0 : g OnePoint.infty = 0) (h : ℝ≥0) (x : OnePoint S) :
    Real.exp (-(α * h)) *
        killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h
          (weightedEvalIntegral Q α g) x =
      ∫ s in Set.Ici h, Real.exp (-(α * s)) * evalIntegral Q g s x ∂lebesgueNNReal := by
  exact exp_mul_killedTransition_eq_integral_Ici hQ hα hg hb h0 h x

/-- The Lebesgue measure on `ℝ≥0` of `[0, h)` is `h`. -/
private lemma lebesgueNNReal_Iio (h : ℝ≥0) : lebesgueNNReal (Set.Iio h) = (h : ℝ≥0∞) := by
  have h1 : Set.Iio h = Set.Ico (0 : ℝ≥0) h := by
    ext s
    simp [Set.mem_Iio, Set.mem_Ico]
  rw [h1, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico 0 h]
  simp

/-- `e^{-α h} e^{α h} = 1` for `α, h : ℝ≥0`. -/
private lemma exp_neg_mul_exp_pos (α h : ℝ≥0) :
    Real.exp (-((α : ℝ) * (h : ℝ))) * Real.exp ((α : ℝ) * (h : ℝ)) = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace (OnePoint S)] in
/-- A nonnegative function has a nonnegative discounted potential. -/
private lemma weightedEvalIntegral_nonneg {α : ℝ≥0} {g : OnePoint S → ℝ}
    (hg : ∀ y, 0 ≤ g y) (x : OnePoint S) :
    0 ≤ weightedEvalIntegral Q α g x := by
  dsimp only [weightedEvalIntegral]
  exact integral_nonneg fun t ↦
    mul_nonneg (Real.exp_pos _).le (evalIntegral_nonneg Q hg t x)

/-- A uniform bound on the difference between the killed semigroup applied to a discounted potential
and the potential itself. -/
private lemma abs_killedTransition_sub_weightedEvalIntegral_le (hQ : IsFellerFamily T Q) {α : ℝ≥0}
    (hα : 0 < α) {g : OnePoint S → ℝ} (hg : Measurable g) (hg_nonneg : ∀ y, 0 ≤ g y)
    {C : ℝ} (hC : ∀ y, |g y| ≤ C) (h0 : g OnePoint.infty = 0) (h : ℝ≥0) (x : OnePoint S) :
    |killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) h
        (weightedEvalIntegral Q α g) x - weightedEvalIntegral Q α g x| ≤
      (Real.exp ((α : ℝ) * (h : ℝ)) - 1) * (C * (α : ℝ)⁻¹) + (h : ℝ) * C := by
  have hC0 : 0 ≤ C := nonneg_of_abs_bound hC
  set u : OnePoint S → ℝ := weightedEvalIntegral Q α g with hu_def
  set T : ℝ := killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t)
    (fun ω ↦ terminalTime ω.1) h u x with hT_def
  have hu_nonneg : ∀ y, 0 ≤ u y := fun y ↦ weightedEvalIntegral_nonneg hg_nonneg y
  have hu_bound : ∀ y, |u y| ≤ C * (α : ℝ)⁻¹ := fun y ↦ abs_weightedEvalIntegral_le hQ hα hC y
  have hf_int : Integrable (fun s : ℝ≥0 ↦
      Real.exp (-(α * s)) * evalIntegral Q g s x) lebesgueNNReal :=
    integrable_exp_mul_evalIntegral hQ hα hg hC x
  have hf_nonneg : ∀ s : ℝ≥0, 0 ≤ Real.exp (-(α * s)) * evalIntegral Q g s x := fun s ↦
    mul_nonneg (Real.exp_pos _).le (evalIntegral_nonneg Q hg_nonneg s x)
  have hres := exp_mul_killedTransition_eq_integral_Ici_weighted hQ hα hg ⟨C, hC⟩ h0 h x
  have htail_Ici : Real.exp (-(α * h)) * T = ∫ s in Set.Ici h,
      Real.exp (-(α * s)) * evalIntegral Q g s x ∂lebesgueNNReal := hres
  have hT_nonneg : 0 ≤ T :=
    setIntegral_nonneg_of_ae (ae_of_all _ fun ω ↦ hu_nonneg (ω.1 h))
  have htail_le : Real.exp (-(α * h)) * T ≤ u x := by
    rw [htail_Ici]
    exact setIntegral_le_integral hf_int (ae_of_all _ hf_nonneg)
  have hexp_pos : 0 < Real.exp ((α : ℝ) * (h : ℝ)) := Real.exp_pos _
  have hT_le : T ≤ Real.exp ((α : ℝ) * (h : ℝ)) * (C * (α : ℝ)⁻¹) := by
    have h1 : Real.exp (-(α * h)) * T ≤ C * (α : ℝ)⁻¹ :=
      htail_le.trans ((le_abs_self (u x)).trans (hu_bound x))
    have h2 := mul_le_mul_of_nonneg_left h1 hexp_pos.le
    have hpos : Real.exp ((α : ℝ) * (h : ℝ)) * Real.exp (-((α : ℝ) * (h : ℝ))) = 1 := by
      rw [mul_comm, exp_neg_mul_exp_pos]
    rwa [← mul_assoc, hpos, one_mul] at h2
  have hfirst : |T - Real.exp (-(α * h)) * T| ≤
      (Real.exp ((α : ℝ) * (h : ℝ)) - 1) * (C * (α : ℝ)⁻¹) := by
    have hexp_le_one : Real.exp (-(α * h)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (NNReal.coe_nonneg (α * h))
    have hfac : 0 ≤ 1 - Real.exp (-(α * h)) := by linarith
    have hdiff : T - Real.exp (-(α * h)) * T = (1 - Real.exp (-(α * h))) * T := by ring
    rw [hdiff, abs_of_nonneg (mul_nonneg hfac hT_nonneg)]
    calc
      (1 - Real.exp (-(α * h))) * T
          ≤ (1 - Real.exp (-(α * h))) *
              (Real.exp ((α : ℝ) * (h : ℝ)) * (C * (α : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hT_le hfac
      _ = (Real.exp ((α : ℝ) * (h : ℝ)) - 1) * (C * (α : ℝ)⁻¹) := by
            have he : (1 - Real.exp (-(α * h))) * Real.exp ((α : ℝ) * (h : ℝ)) =
                Real.exp ((α : ℝ) * (h : ℝ)) - 1 := by
              calc
                (1 - Real.exp (-(α * h))) * Real.exp ((α : ℝ) * (h : ℝ))
                    = Real.exp ((α : ℝ) * (h : ℝ)) -
                        Real.exp (-(α * h)) * Real.exp ((α : ℝ) * (h : ℝ)) := by ring
                _ = Real.exp ((α : ℝ) * (h : ℝ)) - 1 := by rw [exp_neg_mul_exp_pos]
            calc
              (1 - Real.exp (-(α * h))) *
                    (Real.exp ((α : ℝ) * (h : ℝ)) * (C * (α : ℝ)⁻¹))
                  = ((1 - Real.exp (-(α * h))) * Real.exp ((α : ℝ) * (h : ℝ))) *
                      (C * (α : ℝ)⁻¹) := by ring
              _ = (Real.exp ((α : ℝ) * (h : ℝ)) - 1) * (C * (α : ℝ)⁻¹) := by rw [he]
  have hsecond : |Real.exp (-(α * h)) * T - u x| ≤ (h : ℝ) * C := by
    have hu_eq : u x = ∫ s : ℝ≥0,
        Real.exp (-(α * s)) * evalIntegral Q g s x ∂lebesgueNNReal := rfl
    have hdiff : Real.exp (-(α * h)) * T - u x =
        -∫ s in Set.Iio h, Real.exp (-(α * s)) * evalIntegral Q g s x ∂lebesgueNNReal := by
      rw [htail_Ici, hu_eq]
      have hd := integral_add_compl (s := Set.Ici h) measurableSet_Ici hf_int
      have hcompl : (Set.Ici h)ᶜ = Set.Iio h := Set.compl_Ici
      rw [hcompl] at hd
      linarith
    rw [hdiff, abs_neg]
    have hIio : lebesgueNNReal (Set.Iio h) = (h : ℝ≥0∞) := lebesgueNNReal_Iio h
    have hreal : lebesgueNNReal.real (Set.Iio h) = (h : ℝ) := by
      rw [Measure.real_def, hIio]
      simp
    have hbound : |∫ s in Set.Iio h,
        Real.exp (-(α * s)) * evalIntegral Q g s x ∂lebesgueNNReal| ≤ C * (h : ℝ) := by
      have h := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal)
        (f := fun s : ℝ≥0 ↦ Real.exp (-(α * s)) * evalIntegral Q g s x)
        (s := Set.Iio h) (C := C) (by rw [hIio]; exact ENNReal.coe_lt_top) (fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp_le_one : Real.exp (-(α * s)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact neg_nonpos.mpr (NNReal.coe_nonneg (α * s))
          calc
            Real.exp (-(α * s)) * |evalIntegral Q g s x| ≤ 1 * C :=
              mul_le_mul hexp_le_one (abs_evalIntegral_le hQ hC s x) (abs_nonneg _) zero_le_one
            _ = C := one_mul C)
      rw [← Real.norm_eq_abs]
      simpa [hreal] using h
    simpa [mul_comm] using hbound
  have hsplit : T - u x = (T - Real.exp (-(α * h)) * T) +
      (Real.exp (-(α * h)) * T - u x) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)

/-- Check of `killedTransition`: on `C₀(S)`, with `f(∞) = 0`, it is the semigroup `T` of the Feller
process. -/
theorem killedTransition_toOnePoint_eq (hQ : IsFellerFamily T Q) (t : ℝ≥0) (f : C₀(S, ℝ)) (x : S) :
    killedTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) t (fun y ↦ f.toOnePoint y) x = T t f x := by
  obtain ⟨μ, hμ, -⟩ := hQ.exists_kernels
  have hmeas : Measurable (fun y : OnePoint S ↦ f.toOnePoint y) :=
    f.toOnePoint.continuous.measurable
  have h0 : f.toOnePoint OnePoint.infty = 0 := f.toOnePoint_infty
  rw [killedTransition_eq_integral_eval h0 t (x : OnePoint S)]
  calc
    ∫ ω, f.toOnePoint (ω.1 t) ∂Q (x : OnePoint S)
        = ∫ y, f.toOnePoint y ∂(Q (x : OnePoint S)).map
            (fun y : FellerPath S ↦ y.1 t) := by
          rw [integral_map (Kallenberg.Internal.Feller.measurable_fellerPath_eval t).aemeasurable
            hmeas.aestronglyMeasurable]
    _ = ∫ y, f.toOnePoint y ∂μ t (x : OnePoint S) := by
          rw [Kallenberg.Internal.Feller.map_eval_eq_kernel hQ hμ (x : OnePoint S) t]
    _ = (T t f).toOnePoint (x : OnePoint S) :=
          (Kallenberg.Internal.Feller.toOnePoint_apply_eq_integral hμ t f (x : OnePoint S)).symm
    _ = T t f x := rfl

/-- Check of `IsUniformlyExcessive`: for `α > 0` and a bounded, measurable `g ≥ 0` with `g(∞) = 0`,
the potential `U^α g(x) = ∫_0^∞ e^{-α t} E_x g(X_t) dt` is uniformly `α`-excessive. -/
theorem isUniformlyExcessive_integral (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α) {g : OnePoint S → ℝ≥0} (hg : Measurable g)
    (hb : ∃ C, ∀ x, g x ≤ C) (h0 : g OnePoint.infty = 0) :
    IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) α fun x ↦
      ∫ t : ℝ≥0, Real.exp (-(α * t)) * ∫ ω, (g (ω.1 t) : ℝ) ∂Q x ∂lebesgueNNReal := by
  rcases hb with ⟨C₀, hC₀⟩
  let gR : OnePoint S → ℝ := fun y ↦ (g y : ℝ)
  have hgR_meas : Measurable gR := hg.coe_nnreal_real
  have hgR_nonneg : ∀ y, 0 ≤ gR y := fun y ↦ NNReal.coe_nonneg (g y)
  have hbR : ∃ C : ℝ, ∀ x, |gR x| ≤ C := by
    refine ⟨(C₀ : ℝ), fun x ↦ ?_⟩
    rw [abs_of_nonneg (hgR_nonneg x)]
    exact_mod_cast hC₀ x
  have h0R : gR OnePoint.infty = 0 := by
    change (g OnePoint.infty : ℝ) = 0
    rw [h0]
    exact NNReal.coe_zero
  rcases hbR with ⟨C, hC⟩
  have hC0 : 0 ≤ C := nonneg_of_abs_bound hC
  change IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t)
    (fun ω ↦ terminalTime ω.1) α (weightedEvalIntegral Q α gR)
  refine
    { measurable := measurable_weightedEvalIntegral hQ hgR_meas
      exists_le := ⟨C * (α : ℝ)⁻¹, fun x ↦
        abs_weightedEvalIntegral_le hQ hα (g := gR) hC x⟩
      nonneg := fun t x ↦ ?_
      le := fun t x ↦ ?_
      tendstoUniformly := ?_ }
  · rw [exp_mul_killedTransition_eq_integral_Ici_weighted hQ hα hgR_meas ⟨C, hC⟩ h0R t x]
    exact setIntegral_nonneg_of_ae (ae_of_all _ fun s ↦
      mul_nonneg (Real.exp_pos _).le (evalIntegral_nonneg Q hgR_nonneg s x))
  · rw [exp_mul_killedTransition_eq_integral_Ici_weighted hQ hα hgR_meas ⟨C, hC⟩ h0R t x]
    have hf_int := integrable_exp_mul_evalIntegral hQ hα hgR_meas hC x
    change ∫ s in Set.Ici t, Real.exp (-(α * s)) * evalIntegral Q gR s x ∂lebesgueNNReal ≤
      ∫ s : ℝ≥0, Real.exp (-(α * s)) * evalIntegral Q gR s x ∂lebesgueNNReal
    exact setIntegral_le_integral hf_int (ae_of_all _ fun s ↦
      mul_nonneg (Real.exp_pos _).le (evalIntegral_nonneg Q hgR_nonneg s x))
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hbound_tend : Tendsto (fun h : ℝ≥0 ↦
        (Real.exp ((α : ℝ) * (h : ℝ)) - 1) * (C * (α : ℝ)⁻¹) + (h : ℝ) * C)
        (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
      have h1 : Tendsto (fun h : ℝ≥0 ↦
          (Real.exp ((α : ℝ) * (h : ℝ)) - 1) * (C * (α : ℝ)⁻¹))
          (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
        have hcont : Continuous (fun h : ℝ≥0 ↦
            (Real.exp ((α : ℝ) * (h : ℝ)) - 1) * (C * (α : ℝ)⁻¹)) := by fun_prop
        have hlim := hcont.tendsto (0 : ℝ≥0)
        simpa using hlim.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun h : ℝ≥0 ↦ (h : ℝ) * C) (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
        have hcont : Continuous (fun h : ℝ≥0 ↦ (h : ℝ) * C) := by fun_prop
        have hlim := hcont.tendsto (0 : ℝ≥0)
        simpa using hlim.mono_left nhdsWithin_le_nhds
      simpa using h1.add h2
    filter_upwards [hbound_tend.eventually (Iio_mem_nhds hε)] with h hh x
    have hbd := abs_killedTransition_sub_weightedEvalIntegral_le hQ hα hgR_meas hgR_nonneg hC h0R h x
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt hbd hh

end Kallenberg.Internal.LocalTime
