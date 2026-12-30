/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.BrownianDensities
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
public import Kallenberg.Internal.LocalTime.PotentialRevuzDuality
public import Kallenberg.Internal.LocalTime.RevuzMeasureSigmaFiniteness
public import Kallenberg.Internal.LocalTime.WeightedAdditiveFunctional
import Mathlib.MeasureTheory.Measure.OpenPos
import Kallenberg.Internal.ErgodicTheory.ResolventEquation

/-! # Auxiliary results

[kallenberg2021], 29.21: the potential of a functional is that of its Revuz measure.

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RevuzMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.LocalTime

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}

/-- The discounted exponential factor is measurable in time. -/
private lemma measurable_exp_discount (α : ℝ≥0) :
    Measurable fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-(α * t))) := by
  refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
  have h : Continuous fun t : ℝ≥0 => -((α : ℝ) * (t : ℝ)) := by fun_prop
  exact h.measurable

/-- Evaluation of a continuous path at time and path jointly is measurable. -/
private lemma measurable_eval_uncurry {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] :
    Measurable fun p : ℝ≥0 × ContinuousPath E => p.2.1 p.1 :=
  measurable_uncurry_of_continuous_of_measurable (fun ω : ContinuousPath E => ω.2)
    measurable_continuousPath_eval

/-- A uniform bound for the Brownian density at a fixed time. -/
private lemma brownianDensity_le_ofReal_factor {d : ℕ} (t : ℝ≥0)
    (z : EuclideanSpace ℝ (Fin d)) :
    brownianDensity d t z ≤ ENNReal.ofReal ((2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2)) := by
  unfold brownianDensity
  refine ENNReal.ofReal_le_ofReal ?_
  have hrpow : 0 ≤ (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) :=
    Real.rpow_nonneg (by positivity) _
  have hexp : Real.exp (-‖z‖ ^ 2 / (2 * (t : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    by_cases h0 : 2 * (t : ℝ) = 0
    · simp [h0]
    · exact div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [sq_nonneg ‖z‖]) (by positivity)
  exact mul_le_of_le_one_right hrpow hexp

/-- The Brownian density at a positive time is continuous in the space variable. -/
private lemma continuous_brownianDensity {d : ℕ} (t : ℝ≥0) :
    Continuous (brownianDensity d t) := by
  unfold brownianDensity
  refine ENNReal.continuous_ofReal.comp ?_
  have h1 : Continuous fun z : EuclideanSpace ℝ (Fin d) =>
      (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) := continuous_const
  have h2 : Continuous fun z : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-‖z‖ ^ 2 / (2 * (t : ℝ))) := by
    fun_prop
  exact h1.mul h2

/-- The mean of the Brownian density over the position at time `h` is continuous in the space
variable. -/
private lemma continuous_lintegral_brownianDensity_eval
    (hQ : IsBrownianFamily Q) (h t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun y : EuclideanSpace ℝ (Fin d) =>
      ∫⁻ ω, brownianDensity d t (ω.1 h - y) ∂Q x := by
  have hprob : IsProbabilityMeasure (Q x) :=
    (isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  rw [continuous_iff_continuousAt]
  intro y
  let M : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2))
  have hMtop : M ≠ ∞ := ENNReal.ofReal_ne_top
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => M)
    (.of_forall fun y' => ?_) (.of_forall fun y' => .of_forall fun ω => ?_) ?_ (.of_forall fun ω => ?_)
  · exact (measurable_brownianDensity_right d t).comp
      ((measurable_continuousPath_eval h).sub_const y')
  · exact brownianDensity_le_ofReal_factor t (ω.1 h - y')
  · simp [M, hMtop]
  · exact ((continuous_brownianDensity t).tendsto (ω.1 h - y)).comp
      (tendsto_const_nhds.sub tendsto_id)

/-- The transition density of Brownian motion satisfies the semigroup identity in integral form:
`∫ F(z) p_t(x - z) dz = E_x F(X_t)`. -/
private lemma lintegral_brownianDensity_sub_eq
    (hQ : IsBrownianFamily Q) (t : ℝ≥0) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d))
    {F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z * brownianDensity d t (x - z) ∂volume =
      ∫⁻ ω, F (ω.1 t) ∂Q x := by
  have hmap := map_eq_withDensity_brownianDensity_of_isBrownianVec (hQ x) ht
  have hBt : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) => ω.1 t - x :=
    (measurable_continuousPath_eval t).sub_const x
  have hFadd : Measurable fun u : EuclideanSpace ℝ (Fin d) => F (x + u) :=
    hF.comp (measurable_const_add x)
  calc
    ∫⁻ z, F z * brownianDensity d t (x - z) ∂volume
        = ∫⁻ z, brownianDensity d t (x - z) * F z ∂volume := by
            refine lintegral_congr fun z => mul_comm _ _
    _ = ∫⁻ u, brownianDensity d t u * F (x + u) ∂volume := by
            rw [← lintegral_add_left_eq_self
              (fun z : EuclideanSpace ℝ (Fin d) => brownianDensity d t (x - z) * F z) x]
            refine lintegral_congr fun u => ?_
            have hsub : x - (x + u) = -u := by abel
            rw [hsub, brownianDensity_neg]
    _ = ∫⁻ u, F (x + u) ∂(volume.withDensity (brownianDensity d t)) := by
            rw [lintegral_withDensity_eq_lintegral_mul volume
              (measurable_brownianDensity_right d t) hFadd]
            simp only [Pi.mul_apply]
    _ = ∫⁻ u, F (x + u) ∂((Q x).map fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) => ω.1 t - x) := by
            rw [← hmap]
    _ = ∫⁻ ω, F (x + (ω.1 t - x)) ∂Q x :=
            lintegral_map' (f := fun u => F (x + u))
              (g := fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) => ω.1 t - x)
              hFadd.aemeasurable hBt.aemeasurable
    _ = ∫⁻ ω, F (ω.1 t) ∂Q x := by
            refine lintegral_congr fun ω => ?_
            simp only [add_sub_cancel]

/-- For positive times, the Brownian heat kernel satisfies the pointwise Chapman-Kolmogorov identity
`E_x p_t(X_h - y) = p_{t+h}(x - y)`. -/
private lemma eval_brownianDensity_eq
    (hQ : IsBrownianFamily Q) (h t : ℝ≥0) (hh : 0 < h) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, brownianDensity d t (ω.1 h - y) ∂Q x =
      brownianDensity d (t + h) (x - y) := by
  let C : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z =>
    ∫⁻ ω, brownianDensity d t (ω.1 h - z) ∂Q x
  let D : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z =>
    brownianDensity d (t + h) (x - z)
  have hQtf := isTranslationFamily_of_isBrownianFamily hQ
  have hCcont : Continuous C := continuous_lintegral_brownianDensity_eval hQ h t x
  have hDcont : Continuous D :=
    (continuous_brownianDensity (t + h)).comp (continuous_const.sub continuous_id)
  have hwd : volume.withDensity C = volume.withDensity D := by
    refine Measure.ext fun B hB => ?_
    let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := B.indicator fun _ => 1
    have hF : Measurable F := measurable_const.indicator hB
    have hintC : ∫⁻ z, F z * C z ∂volume = ∫⁻ z in B, C z ∂volume := by
      rw [← lintegral_indicator hB]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ B <;> simp [F, hz]
    have hintD : ∫⁻ z, F z * D z ∂volume = ∫⁻ z in B, D z ∂volume := by
      rw [← lintegral_indicator hB]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ B <;> simp [F, hz]
    have hFint : ∫⁻ z, F z * C z ∂volume = ∫⁻ z, F z * D z ∂volume := by
      have hprob : IsProbabilityMeasure (Q x) :=
        hQtf.isMarkovKernel.isProbabilityMeasure x
      have hjoint : Measurable fun p :
          EuclideanSpace ℝ (Fin d) × ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
          F p.1 * brownianDensity d t (p.2.1 h - p.1) :=
        (hF.comp measurable_fst).mul
          ((measurable_brownianDensity_right d t).comp
            (((measurable_continuousPath_eval h).comp measurable_snd).sub measurable_fst))
      have hswap : ∫⁻ z, ∫⁻ ω, F z * brownianDensity d t (ω.1 h - z) ∂Q x ∂volume =
          ∫⁻ ω, ∫⁻ z, F z * brownianDensity d t (ω.1 h - z) ∂volume ∂Q x :=
        lintegral_lintegral_swap (μ := volume) (ν := Q x)
          (f := fun z ω => F z * brownianDensity d t (ω.1 h - z))
          hjoint.aemeasurable
      have hC' : ∫⁻ z, F z * C z ∂volume =
          ∫⁻ ω, ∫⁻ z, F z * brownianDensity d t (ω.1 h - z) ∂volume ∂Q x := by
        calc
          ∫⁻ z, F z * C z ∂volume
              = ∫⁻ z, ∫⁻ ω, F z * brownianDensity d t (ω.1 h - z) ∂Q x ∂volume := by
                  refine lintegral_congr fun z => ?_
                  simp only [C]
                  exact (lintegral_const_mul (F z)
                    ((measurable_brownianDensity_right d t).comp
                      ((measurable_continuousPath_eval h).sub_const z))).symm
          _ = _ := hswap
      have hC'' : ∫⁻ z, F z * C z ∂volume =
          ∫⁻ ω, ∫⁻ ω', F (ω'.1 t) ∂Q (ω.1 h) ∂Q x := by
        rw [hC']
        refine lintegral_congr fun ω => ?_
        exact lintegral_brownianDensity_sub_eq hQ t ht (ω.1 h) hF
      have hshift : Measurable fun ω' : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
          F (ω'.1 t) :=
        hF.comp (measurable_continuousPath_eval t)
      have hC3 : ∫⁻ ω, ∫⁻ ω', F (ω'.1 t) ∂Q (ω.1 h) ∂Q x =
          ∫⁻ ω, F (ω.1 (t + h)) ∂Q x := by
        rw [← hQtf.lintegral_shift x h hshift]
        rfl
      have hD' : ∫⁻ z, F z * D z ∂volume =
          ∫⁻ ω, F (ω.1 (t + h)) ∂Q x := by
        simp only [D]
        exact lintegral_brownianDensity_sub_eq hQ (t + h) (add_pos ht hh) x hF
      rw [hC'', hC3, hD']
    rw [withDensity_apply _ hB, withDensity_apply _ hB, ← hintC, ← hintD, hFint]
  have hCDae : C =ᵐ[volume] D :=
    (withDensity_eq_iff_of_sigmaFinite hCcont.measurable.aemeasurable
      hDcont.measurable.aemeasurable).mp hwd
  have hCD : C = D := (Continuous.ae_eq_iff_eq volume hCcont hDcont).mp hCDae
  exact congrFun hCD y

/-- The product of two discounted exponential factors. -/
private lemma exp_discount_mul (α h t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(α * h))) * ENNReal.ofReal (Real.exp (-(α * t))) =
      ENNReal.ofReal (Real.exp (-(α * (t + h)))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 1
  ring_nf

/-- A null set for Lebesgue measure on `ℝ≥0` consists of positive times. -/
private lemma eventually_pos_lebesgueNNReal : ∀ᵐ t ∂lebesgueNNReal, 0 < t := by
  rw [ae_iff]
  have hset : {t : ℝ≥0 | ¬ 0 < t} = {0} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, not_lt]
    constructor
    · intro h
      exact le_antisymm h zero_le
    · rintro rfl
      exact le_refl 0
  rw [hset, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]

/-- Integrated form of the Chapman-Kolmogorov identity for the Brownian potential density. -/
private lemma exp_mul_lintegral_brownianPotentialDensity_eq
    (hQ : IsBrownianFamily Q) (h : ℝ≥0) (hh : 0 < h) (α : ℝ≥0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (Real.exp (-(α * h))) *
      ∫⁻ ω, brownianPotentialDensity d α (ω.1 h - y) ∂Q x =
    ∫⁻ s in Set.Ioi h, ENNReal.ofReal (Real.exp (-(α * s))) *
      brownianDensity d s (x - y) ∂lebesgueNNReal := by
  have hprob : IsProbabilityMeasure (Q x) :=
    (isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hjoint : Measurable fun q : ContinuousPath (EuclideanSpace ℝ (Fin d)) × ℝ≥0 =>
      ENNReal.ofReal (Real.exp (-(α * q.2))) *
        brownianDensity d q.2 (q.1.1 h - y) :=
    ((measurable_exp_discount α).comp measurable_snd).mul
      ((measurable_brownianDensity d).comp
        (measurable_snd.prodMk
          (((measurable_continuousPath_eval h).comp measurable_fst).sub_const y)))
  have hFmeas : Measurable fun s : ℝ≥0 =>
      ENNReal.ofReal (Real.exp (-(α * s))) * brownianDensity d s (x - y) :=
    (measurable_exp_discount α).mul (measurable_brownianDensity_left d (x - y))
  calc
    ENNReal.ofReal (Real.exp (-(α * h))) *
        ∫⁻ ω, brownianPotentialDensity d α (ω.1 h - y) ∂Q x
        = ENNReal.ofReal (Real.exp (-(α * h))) *
            ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) *
              brownianDensity d t (ω.1 h - y) ∂lebesgueNNReal ∂Q x := by
            rfl
    _ = ENNReal.ofReal (Real.exp (-(α * h))) *
            ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(α * t))) *
              brownianDensity d t (ω.1 h - y) ∂Q x ∂lebesgueNNReal := by
            rw [lintegral_lintegral_swap (μ := Q x) (ν := lebesgueNNReal)
              (f := fun ω t => ENNReal.ofReal (Real.exp (-(α * t))) *
                brownianDensity d t (ω.1 h - y)) hjoint.aemeasurable]
    _ = ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * h))) *
            (∫⁻ ω, ENNReal.ofReal (Real.exp (-(α * t))) *
              brownianDensity d t (ω.1 h - y) ∂Q x) ∂lebesgueNNReal := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * (t + h)))) *
            brownianDensity d (t + h) (x - y) ∂lebesgueNNReal := by
            refine lintegral_congr_ae (eventually_pos_lebesgueNNReal.mono fun t ht => ?_)
            dsimp only
            have hmeasω : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
                brownianDensity d t (ω.1 h - y) :=
              (measurable_brownianDensity_right d t).comp
                ((measurable_continuousPath_eval h).sub_const y)
            rw [lintegral_const_mul (ENNReal.ofReal (Real.exp (-(α * t)))) hmeasω]
            rw [eval_brownianDensity_eq hQ h t hh ht x y]
            rw [← mul_assoc, ← exp_discount_mul α h t]
    _ = ∫⁻ t, (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (-(α * s))) *
            brownianDensity d s (x - y)) (t + h) ∂lebesgueNNReal := rfl
    _ = ∫⁻ s in Set.Ici h, ENNReal.ofReal (Real.exp (-(α * s))) *
            brownianDensity d s (x - y) ∂lebesgueNNReal :=
            Kallenberg.Internal.ErgodicTheory.lintegral_lebesgueNNReal_add_right hFmeas h
    _ = ∫⁻ s in Set.Ioi h, ENNReal.ofReal (Real.exp (-(α * s))) *
            brownianDensity d s (x - y) ∂lebesgueNNReal := by
            have : NullSingletonClass lebesgueNNReal :=
              ⟨Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton⟩
            rw [restrict_Ioi_eq_restrict_Ici]

/-- Monotone convergence for integrals over `(1 / (n + 1), ∞)`. -/
private lemma tendsto_setLIntegral_Ioi_one_div_add
    {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    Tendsto (fun n : ℕ => ∫⁻ s in Set.Ioi ((1 : ℝ≥0) / ((n : ℝ≥0) + 1)), F s ∂lebesgueNNReal)
      atTop (𝓝 (∫⁻ s, F s ∂lebesgueNNReal)) := by
  let a : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have ha_tend : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha_anti : Antitone a := Kallenberg.Internal.Discounted.antitone_one_div_natCast_add_one
  let g : ℕ → ℝ≥0 → ℝ≥0∞ := fun n s =>
    (Set.Ioi (a n)).indicator (fun _ => (1 : ℝ≥0∞)) s * F s
  have hg_meas : ∀ n, Measurable (g n) := fun n =>
    (measurable_const.indicator measurableSet_Ioi).mul hF
  have hg_mono : ∀ s, Monotone fun n => g n s := by
    intro s m n hmn
    have hsub : Set.Ioi (a m) ⊆ Set.Ioi (a n) := Set.Ioi_subset_Ioi (ha_anti hmn)
    dsimp only [g]
    refine mul_le_mul_left ?_ (F s)
    by_cases hsm : s ∈ Set.Ioi (a m)
    · have hsn : s ∈ Set.Ioi (a n) := hsub hsm
      simp [hsm, hsn]
    · by_cases hsn : s ∈ Set.Ioi (a n) <;> simp [hsm, hsn]
  have hg_lim : ∀ᵐ s ∂lebesgueNNReal, Tendsto (fun n => g n s) atTop (𝓝 (F s)) := by
    filter_upwards [eventually_pos_lebesgueNNReal] with s hs
    have hev : ∀ᶠ n in atTop, a n < s := ha_tend.eventually (Iio_mem_nhds hs)
    have hEq : (fun n => g n s) =ᶠ[atTop] fun _ : ℕ => F s := by
      filter_upwards [hev] with n hn
      simp [g, hn]
    exact (tendsto_congr' hEq).mpr tendsto_const_nhds
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hg_meas n).aemeasurable) (.of_forall hg_mono) hg_lim
  have hg_eq (n : ℕ) : ∫⁻ s, g n s ∂lebesgueNNReal =
      ∫⁻ s in Set.Ioi (a n), F s ∂lebesgueNNReal := by
    rw [← lintegral_indicator (measurableSet_Ioi (a := a n))]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Set.Ioi (a n) <;> simp [g, hs]
  have hEqfun : (fun n => ∫⁻ s, g n s ∂lebesgueNNReal) =
      fun n => ∫⁻ s in Set.Ioi (a n), F s ∂lebesgueNNReal := by
    funext n
    exact hg_eq n
  rwa [hEqfun] at hlim

/-- Integration over the Revuz measure of the Chapman-Kolmogorov identity for the Brownian
potential. -/
private lemma exp_mul_lintegral_brownianPotential_eq
    (hQ : IsBrownianFamily Q)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [SFinite ν]
    (h : ℝ≥0) (hh : 0 < h) (α : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (Real.exp (-(α * h))) *
      ∫⁻ ω, brownianPotential α ν (ω.1 h) ∂Q x =
    ∫⁻ y, ∫⁻ s in Set.Ioi h, ENNReal.ofReal (Real.exp (-(α * s))) *
      brownianDensity d s (x - y) ∂lebesgueNNReal ∂ν := by
  have hprob : IsProbabilityMeasure (Q x) :=
    (isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  have hjoint : Measurable fun q :
      ContinuousPath (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      brownianPotentialDensity d α (q.1.1 h - q.2) :=
    (measurable_brownianPotentialDensity d α).comp
      (((measurable_continuousPath_eval h).comp measurable_fst).sub measurable_snd)
  calc
    ENNReal.ofReal (Real.exp (-(α * h))) *
        ∫⁻ ω, brownianPotential α ν (ω.1 h) ∂Q x
        = ENNReal.ofReal (Real.exp (-(α * h))) *
            ∫⁻ ω, ∫⁻ y, brownianPotentialDensity d α (ω.1 h - y) ∂ν ∂Q x := rfl
    _ = ENNReal.ofReal (Real.exp (-(α * h))) *
            ∫⁻ y, ∫⁻ ω, brownianPotentialDensity d α (ω.1 h - y) ∂Q x ∂ν := by
            rw [lintegral_lintegral_swap (μ := Q x) (ν := ν)
              (f := fun ω y => brownianPotentialDensity d α (ω.1 h - y))
              hjoint.aemeasurable]
    _ = ∫⁻ y, ENNReal.ofReal (Real.exp (-(α * h))) *
            ∫⁻ ω, brownianPotentialDensity d α (ω.1 h - y) ∂Q x ∂ν := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ y, ∫⁻ s in Set.Ioi h, ENNReal.ofReal (Real.exp (-(α * s))) *
            brownianDensity d s (x - y) ∂lebesgueNNReal ∂ν := by
            refine lintegral_congr fun y => ?_
            exact exp_mul_lintegral_brownianPotentialDensity_eq hQ h hh α x y

/-- The discounted potential of the position at a vanishing time converges to the potential at the
starting point. -/
private lemma tendsto_exp_mul_lintegral_brownianPotential
    (hQ : IsBrownianFamily Q)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [SFinite ν]
    (α : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ =>
      ENNReal.ofReal (Real.exp (-(α * ((1 : ℝ≥0) / ((n : ℝ≥0) + 1))))) *
        ∫⁻ ω, brownianPotential α ν (ω.1 ((1 : ℝ≥0) / ((n : ℝ≥0) + 1))) ∂Q x)
      atTop (𝓝 (brownianPotential α ν x)) := by
  let h : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have hpos : ∀ n, 0 < h n := fun n => by
    dsimp only [h]
    positivity
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let G : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n y =>
    ∫⁻ s in Set.Ioi (h n), ENNReal.ofReal (Real.exp (-(α * s))) *
      brownianDensity d s (x - y) ∂lebesgueNNReal
  have hGmeas : ∀ n, Measurable (G n) := by
    intro n
    have : SigmaFinite (lebesgueNNReal.restrict (Set.Ioi (h n))) := inferInstance
    have hjoint : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (Real.exp (-(α * q.1))) * brownianDensity d q.1 (x - q.2) :=
      ((measurable_exp_discount α).comp measurable_fst).mul
        ((measurable_brownianDensity d).comp
          (measurable_fst.prodMk (measurable_const.sub measurable_snd)))
    exact hjoint.lintegral_prod_left' (μ := lebesgueNNReal.restrict (Set.Ioi (h n)))
  have hGmono : ∀ y, Monotone fun n => G n y := by
    intro y m n hmn
    dsimp only [G]
    have hanti : h n ≤ h m :=
      Kallenberg.Internal.Discounted.antitone_one_div_natCast_add_one hmn
    exact lintegral_mono_set (Set.Ioi_subset_Ioi hanti)
  have hGlim : ∀ y, Tendsto (fun n => G n y) atTop
      (𝓝 (brownianPotentialDensity d α (x - y))) := by
    intro y
    have hFmeas : Measurable fun s : ℝ≥0 =>
        ENNReal.ofReal (Real.exp (-(α * s))) * brownianDensity d s (x - y) :=
      (measurable_exp_discount α).mul (measurable_brownianDensity_left d (x - y))
    have hlim := tendsto_setLIntegral_Ioi_one_div_add hFmeas
    simpa [G, h, brownianPotentialDensity] using hlim
  have hGint : Tendsto (fun n => ∫⁻ y, G n y ∂ν) atTop
      (𝓝 (brownianPotential α ν x)) := by
    have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := ν)
      (f := G) (F := fun y => brownianPotentialDensity d α (x - y))
      (fun n => (hGmeas n).aemeasurable) (.of_forall hGmono) (.of_forall hGlim)
    simpa [brownianPotential] using hlim
  have hseq : (fun n : ℕ =>
      ENNReal.ofReal (Real.exp (-(α * h n))) *
        ∫⁻ ω, brownianPotential α ν (ω.1 (h n)) ∂Q x) =
      fun n => ∫⁻ y, G n y ∂ν := by
    funext n
    exact exp_mul_lintegral_brownianPotential_eq hQ (h n) (hpos n) α x
  have hGint' := hGint
  rw [← hseq] at hGint'
  exact hGint'

/-- The Brownian potential of a measure with bounded continuous density is the usual potential of
that density. -/
private lemma brownianPotential_withDensity_coe_eq
    (hQ : IsBrownianFamily Q) (α : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ≥0)
    (y : EuclideanSpace ℝ (Fin d)) :
    brownianPotential α (volume.withDensity fun z => (f z : ℝ≥0∞)) y =
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t))) *
        ∫⁻ ω, (f (ω.1 t) : ℝ≥0∞) ∂Q y ∂lebesgueNNReal := by
  have hfm : Measurable fun z : EuclideanSpace ℝ (Fin d) => (f z : ℝ≥0∞) :=
    f.continuous.measurable.coe_nnreal_ennreal
  have h := brownianPotential_withDensity_of_isBrownianVec (hQ y) α hfm y
  rw [h]
  refine lintegral_congr fun t => ?_
  congr 1
  refine lintegral_congr fun ω => ?_
  simp only [add_sub_cancel]

/-- The potential identity for a continuous additive functional with finite Revuz measure and
positive parameter. -/
private lemma additivePotential_eq_brownianPotential_of_finite
    (hQ : IsBrownianFamily Q)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A) (α : ℝ≥0) (hα : 0 < α)
    (hνfin : revuzMeasure volume Q (fun t ω ↦ ω.1 t) A Set.univ < ∞)
    (x : EuclideanSpace ℝ (Fin d)) :
    additivePotential Q A α x =
      brownianPotential α (revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) x := by
  set ν : Measure (EuclideanSpace ℝ (Fin d)) :=
    revuzMeasure volume Q (fun t ω ↦ ω.1 t) A with hνdef
  have hQtf : IsTranslationFamily Q := isTranslationFamily_of_isBrownianFamily hQ
  have : SigmaFinite ν := sigmaFinite_revuzMeasure_of_isTranslationFamily hQtf volume hA
  have hνfin' : ν Set.univ < ∞ := by
    rw [hνdef]
    exact hνfin
  have hsym : ∀ t, (Q 0).map (fun ω ↦ -(ω.1 t)) = (Q 0).map fun ω ↦ ω.1 t :=
    map_neg_eval_eq_of_isBrownianFamily hQ
  have hUAmeas : Measurable fun z : EuclideanSpace ℝ (Fin d) => additivePotential Q A α z :=
    measurable_additivePotential hA α
  have hVmeas : Measurable fun z : EuclideanSpace ℝ (Fin d) => brownianPotential α ν z :=
    measurable_brownianPotential α ν
  have heq (f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ≥0) :
      ∫⁻ z, (f z : ℝ≥0∞) * additivePotential Q A α z ∂volume =
        ∫⁻ z, (f z : ℝ≥0∞) * brownianPotential α ν z ∂volume := by
    have hfm : Measurable fun z : EuclideanSpace ℝ (Fin d) => (f z : ℝ≥0∞) :=
      f.continuous.measurable.coe_nnreal_ennreal
    calc
      ∫⁻ z, (f z : ℝ≥0∞) * additivePotential Q A α z ∂volume
          = ∫⁻ y, ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t))) *
              ∫⁻ ω, (f (ω.1 t) : ℝ≥0∞) ∂Q y ∂lebesgueNNReal ∂ν :=
            lintegral_mul_additivePotential_eq hQtf hsym hA hνfin' hα f
      _ = ∫⁻ y, brownianPotential α
              (volume.withDensity fun z => (f z : ℝ≥0∞)) y ∂ν := by
            refine lintegral_congr fun y => ?_
            rw [brownianPotential_withDensity_coe_eq hQ α f y]
      _ = ∫⁻ z, (f z : ℝ≥0∞) * brownianPotential α ν z ∂volume := by
            rw [← lintegral_mul_brownianPotential_eq_lintegral_brownianPotential_withDensity
              (d := d) (μ := ν) (f := fun z => (f z : ℝ≥0∞)) α hfm]
  have hUAint : ∫⁻ z, additivePotential Q A α z ∂volume = ν Set.univ / α :=
    lintegral_additivePotential_eq hQtf hsym hA hνfin' hα
  have hUAtop : ∫⁻ z, additivePotential Q A α z ∂volume ≠ ∞ := by
    rw [hUAint]
    exact ENNReal.div_ne_top hνfin'.ne (by exact_mod_cast hα.ne')
  have hFinUA :
      IsFiniteMeasure (volume.withDensity fun z => additivePotential Q A α z) :=
    isFiniteMeasure_withDensity hUAtop
  have hwdEq : volume.withDensity (fun z => additivePotential Q A α z) =
      volume.withDensity (fun z => brownianPotential α ν z) := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure ?_
    intro f
    have hfm : Measurable fun z : EuclideanSpace ℝ (Fin d) => (f z : ℝ≥0∞) :=
      f.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_withDensity_eq_lintegral_mul volume hUAmeas hfm,
        lintegral_withDensity_eq_lintegral_mul volume hVmeas hfm]
    calc
      ∫⁻ z, additivePotential Q A α z * (f z : ℝ≥0∞) ∂volume
          = ∫⁻ z, (f z : ℝ≥0∞) * additivePotential Q A α z ∂volume :=
            lintegral_congr fun z => mul_comm _ _
      _ = ∫⁻ z, (f z : ℝ≥0∞) * brownianPotential α ν z ∂volume := heq f
      _ = ∫⁻ z, brownianPotential α ν z * (f z : ℝ≥0∞) ∂volume :=
            lintegral_congr fun z => mul_comm _ _
  have hUAVae : ∀ᵐ z ∂volume, additivePotential Q A α z = brownianPotential α ν z :=
    (withDensity_eq_iff_of_sigmaFinite hUAmeas.aemeasurable hVmeas.aemeasurable).mp hwdEq
  exact additivePotential_eq_of_ae_eq hQtf
    (fun z h hh => map_eval_absolutelyContinuous_volume hQ z hh) hA α
    (.of_forall fun n => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun z => tendsto_exp_mul_lintegral_brownianPotential hQ α z) hUAVae x

/-- Monotone convergence of the potentials of weighted additive functionals. -/
private lemma tendsto_additivePotential_weighted
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A)
    {g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hgmeas : ∀ n, Measurable (g n))
    (hgmono : ∀ y, Monotone fun n => (g n y : ℝ≥0∞))
    (hgiSup : ∀ y, (⨆ n, (g n y : ℝ≥0∞)) = 1)
    {B : ℕ → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hBpath : ∀ n, ∀ z, ∀ᵐ ω ∂Q z,
      pathMeasure (fun t => B n t ω) =
        (pathMeasure fun t => A t ω).withDensity fun t => (g n (ω.1 t) : ℝ≥0∞))
    (α : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n => additivePotential Q (B n) α x) atTop
      (𝓝 (additivePotential Q A α x)) := by
  have hAmeas : ∀ t, Measurable (A t) := fun t =>
    (hA.adapted t).mono
      ((Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).le t) le_rfl
  obtain ⟨R, hRmeas, hRreg, hRA⟩ := exists_measurable_regular_version hAmeas
  have hRmono : ∀ ω, Monotone fun t => R t ω := fun ω => (hRreg ω).2.1
  have hAreg (y : EuclideanSpace ℝ (Fin d)) :
      ∀ᵐ ω ∂Q y, A 0 ω = 0 ∧ Monotone (fun t => A t ω) ∧ Continuous (fun t => A t ω) := by
    filter_upwards [hA.ae_zero y, hA.ae_monotone y, hA.ae_continuous y] with ω h0 hm hc
    exact ⟨h0, hm, hc⟩
  have hBpathR (n : ℕ) :
      ∀ᵐ ω ∂Q x, pathMeasure (fun t => B n t ω) =
        (pathMeasure fun t => R t ω).withDensity fun t => (g n (ω.1 t) : ℝ≥0∞) := by
    filter_upwards [hBpath n x, hAreg x] with ω hω hreg
    have hAR : (fun t => A t ω) = fun t => R t ω := by
      funext t
      exact (hRA ω hreg.1 hreg.2.1 hreg.2.2 t).symm
    rw [hω, hAR]
  let F : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun n ω =>
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t))) *
      (g n (ω.1 t) : ℝ≥0∞) ∂pathMeasure (fun t => R t ω)
  have hFmeas : ∀ n, Measurable (F n) := by
    intro n
    have hjoint : Measurable fun q : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
        ENNReal.ofReal (Real.exp (-(α * q.1))) * (g n (q.2.1 q.1) : ℝ≥0∞) :=
      ((measurable_exp_discount α).comp measurable_fst).mul
        ((hgmeas n).coe_nnreal_ennreal.comp measurable_eval_uncurry)
    exact measurable_lintegral_pathMeasure hRmono hRmeas hjoint
  have hpot_eq (n : ℕ) : additivePotential Q (B n) α x = ∫⁻ ω, F n ω ∂Q x := by
    unfold additivePotential
    refine lintegral_congr_ae ?_
    filter_upwards [hBpathR n] with ω hω
    rw [hω]
    have hgm : Measurable fun t : ℝ≥0 => (g n (ω.1 t) : ℝ≥0∞) :=
      (hgmeas n).coe_nnreal_ennreal.comp ω.2.measurable
    rw [lintegral_withDensity_eq_lintegral_mul (pathMeasure fun t => R t ω) hgm
      (measurable_exp_discount α)]
    refine lintegral_congr fun t => ?_
    simp only [Pi.mul_apply]
    exact mul_comm _ _
  have hFlim (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
      Tendsto (fun n => F n ω) atTop
        (𝓝 (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t)))
          ∂pathMeasure (fun t => R t ω))) := by
    dsimp only [F]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (μ := pathMeasure fun t => R t ω)
      (f := fun n t => ENNReal.ofReal (Real.exp (-(α * t))) * (g n (ω.1 t) : ℝ≥0∞))
      (F := fun t => ENNReal.ofReal (Real.exp (-(α * t))))
      (fun n => ((measurable_exp_discount α).mul
        ((hgmeas n).coe_nnreal_ennreal.comp ω.2.measurable)).aemeasurable)
      (.of_forall fun t m n hmn => mul_le_mul_right (hgmono (ω.1 t) hmn) _)
      (.of_forall fun t => ?_)
    have hglim : Tendsto (fun n => (g n (ω.1 t) : ℝ≥0∞)) atTop (𝓝 1) := by
      rw [← hgiSup (ω.1 t)]
      exact tendsto_atTop_iSup (hgmono (ω.1 t))
    have hprod := ENNReal.Tendsto.const_mul
      (a := ENNReal.ofReal (Real.exp (-(α * t)))) hglim (Or.inl one_ne_zero)
    simpa using hprod
  have houter := lintegral_tendsto_of_tendsto_of_monotone (μ := Q x)
    (f := F)
    (F := fun ω => ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t)))
      ∂pathMeasure (fun t => R t ω))
    (fun n => (hFmeas n).aemeasurable)
    (.of_forall fun ω m n hmn =>
      lintegral_mono fun t => mul_le_mul_right (hgmono (ω.1 t) hmn) _)
    (.of_forall hFlim)
  have hpotR : additivePotential Q R α x =
      ∫⁻ ω, ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(α * t)))
        ∂pathMeasure (fun t => R t ω) ∂Q x := rfl
  have houter' : Tendsto (fun n => ∫⁻ ω, F n ω ∂Q x) atTop
      (𝓝 (additivePotential Q R α x)) := by
    rwa [hpotR]
  have hARpot : additivePotential Q A α x = additivePotential Q R α x :=
    additivePotential_eq_of_regular_version hRA hAreg α x
  have hseq : (fun n : ℕ => additivePotential Q (B n) α x) =
      fun n => ∫⁻ ω, F n ω ∂Q x := by
    funext n
    exact hpot_eq n
  rw [hseq, hARpot]
  exact houter'

/-- The potential identity for a continuous additive functional with σ-finite Revuz measure and
positive parameter. -/
private lemma additivePotential_eq_brownianPotential_of_sigmaFinite
    (hQ : IsBrownianFamily Q)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A) {α : ℝ≥0} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin d)) :
    additivePotential Q A α x =
      brownianPotential α (revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) x := by
  set ν : Measure (EuclideanSpace ℝ (Fin d)) :=
    revuzMeasure volume Q (fun t ω ↦ ω.1 t) A with hνdef
  have : SigmaFinite ν := by
    rw [hνdef]
    exact sigmaFinite_revuzMeasure hQ hA
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun n =>
    (spanningSets ν n).indicator fun _ => 1
  have hgmeas : ∀ n, Measurable (g n) := fun n =>
    measurable_const.indicator (measurableSet_spanningSets ν n)
  have hgb : ∀ n, ∃ C, ∀ y, g n y ≤ C := fun n => ⟨1, fun y => by
    dsimp only [g]
    by_cases hy : y ∈ spanningSets ν n <;> simp [hy]⟩
  have hgmono : ∀ y, Monotone fun n => (g n y : ℝ≥0∞) := by
    intro y m n hmn
    have hsub : spanningSets ν m ⊆ spanningSets ν n := monotone_spanningSets ν hmn
    dsimp only [g]
    by_cases hy : y ∈ spanningSets ν m
    · have hy' : y ∈ spanningSets ν n := hsub hy
      simp [hy, hy']
    · by_cases hy' : y ∈ spanningSets ν n <;> simp [hy, hy']
  have hgiSup : ∀ y, (⨆ n, (g n y : ℝ≥0∞)) = 1 := by
    intro y
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp
      (by rw [iUnion_spanningSets ν]; exact Set.mem_univ y)
    refine le_antisymm ?_ ?_
    · refine iSup_le fun m => ?_
      dsimp only [g]
      by_cases hy : y ∈ spanningSets ν m <;> simp [hy]
    · have h1 : (g n y : ℝ≥0∞) = 1 := by
        dsimp only [g]
        simp [hn]
      calc (1 : ℝ≥0∞) = (g n y : ℝ≥0∞) := h1.symm
        _ ≤ ⨆ m, (g m y : ℝ≥0∞) := le_iSup (fun m => (g m y : ℝ≥0∞)) n
  have hweighted : ∀ n, ∃ B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ,
      IsContinuousPathAdditiveFunctional Q B ∧
      (∀ z, ∀ᵐ ω ∂Q z, pathMeasure (fun t => B t ω) =
        (pathMeasure fun t => A t ω).withDensity fun t => (g n (ω.1 t) : ℝ≥0∞)) ∧
      ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
        revuzMeasure μ Q (fun t ω ↦ ω.1 t) B =
          (revuzMeasure μ Q (fun t ω ↦ ω.1 t) A).withDensity
            fun y => (g n y : ℝ≥0∞) :=
    fun n => exists_weighted (isTranslationFamily_of_isBrownianFamily hQ) hA
      (hgmeas n) (hgb n)
  choose B hBcaf hBpath hBrevuz using hweighted
  have hBfin (n : ℕ) :
      revuzMeasure volume Q (fun t ω ↦ ω.1 t) (B n) Set.univ < ∞ := by
    rw [hBrevuz n volume, ← hνdef, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hg_eq : ∫⁻ y, (g n y : ℝ≥0∞) ∂ν = ν (spanningSets ν n) := by
      have hcast : (fun y : EuclideanSpace ℝ (Fin d) => (g n y : ℝ≥0∞)) =
          (spanningSets ν n).indicator fun _ => (1 : ℝ≥0∞) := by
        funext y
        dsimp only [g]
        by_cases hy : y ∈ spanningSets ν n <;> simp [hy]
      rw [hcast, lintegral_indicator (measurableSet_spanningSets ν n)]
      simp
    rw [hg_eq]
    exact measure_spanningSets_lt_top ν n
  have hBn_eq (n : ℕ) : additivePotential Q (B n) α x =
      brownianPotential α (ν.withDensity fun y => (g n y : ℝ≥0∞)) x := by
    rw [additivePotential_eq_brownianPotential_of_finite hQ (hBcaf n) α hα (hBfin n) x,
        hBrevuz n volume, ← hνdef]
  have hleft : Tendsto (fun n : ℕ => additivePotential Q (B n) α x) atTop
      (𝓝 (additivePotential Q A α x)) :=
    tendsto_additivePotential_weighted hA hgmeas hgmono hgiSup hBpath α x
  have hright : Tendsto (fun n : ℕ =>
      brownianPotential α (ν.withDensity fun y => (g n y : ℝ≥0∞)) x) atTop
      (𝓝 (brownianPotential α ν x)) := by
    have hgmono_fun : Monotone fun n => fun y => (g n y : ℝ≥0∞) :=
      fun m n hmn y => hgmono y hmn
    have hsup := brownianPotential_withDensity_iSup α ν
      (fun n => (hgmeas n).coe_nnreal_ennreal) hgmono_fun x
    have hdensity : ν.withDensity (fun y => ⨆ n, (g n y : ℝ≥0∞)) = ν := by
      have hfun : (fun y => ⨆ n, (g n y : ℝ≥0∞)) =
          (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
        funext y
        simpa using hgiSup y
      rw [hfun, withDensity_one]
    rw [hdensity] at hsup
    have hmono_bp : Monotone fun n =>
        brownianPotential α (ν.withDensity fun y => (g n y : ℝ≥0∞)) x := by
      intro m n hmn
      unfold brownianPotential
      dsimp only
      have hmeas_u : Measurable fun y : EuclideanSpace ℝ (Fin d) =>
          brownianPotentialDensity d α (x - y) :=
        (measurable_brownianPotentialDensity d α).comp (measurable_const.sub measurable_id)
      rw [lintegral_withDensity_eq_lintegral_mul ν (hgmeas m).coe_nnreal_ennreal hmeas_u,
          lintegral_withDensity_eq_lintegral_mul ν (hgmeas n).coe_nnreal_ennreal hmeas_u]
      refine lintegral_mono fun y => mul_le_mul_left (hgmono y hmn) _
    have ht := tendsto_atTop_iSup hmono_bp
    rwa [← hsup] at ht
  have hseq : (fun n : ℕ => additivePotential Q (B n) α x) =
      fun n => brownianPotential α (ν.withDensity fun y => (g n y : ℝ≥0∞)) x := by
    funext n
    exact hBn_eq n
  rw [hseq] at hleft
  exact tendsto_nhds_unique hleft hright

/-- As the positive parameter tends to `0`, the potential of a continuous additive functional
converges to its potential at `0`. -/
private lemma tendsto_additivePotential_one_div_add_zero
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ => additivePotential Q A ((1 : ℝ≥0) / ((n : ℝ≥0) + 1)) x)
      atTop (𝓝 (additivePotential Q A 0 x)) := by
  have hAmeas : ∀ t, Measurable (A t) := fun t =>
    (hA.adapted t).mono
      ((Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).le t) le_rfl
  obtain ⟨R, hRmeas, hRreg, hRA⟩ := exists_measurable_regular_version hAmeas
  have hRmono : ∀ ω, Monotone fun t => R t ω := fun ω => (hRreg ω).2.1
  have hAreg (y : EuclideanSpace ℝ (Fin d)) :
      ∀ᵐ ω ∂Q y, A 0 ω = 0 ∧ Monotone (fun t => A t ω) ∧ Continuous (fun t => A t ω) := by
    filter_upwards [hA.ae_zero y, hA.ae_monotone y, hA.ae_continuous y] with ω h0 hm hc
    exact ⟨h0, hm, hc⟩
  let a : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have ha_anti : Antitone a := Kallenberg.Internal.Discounted.antitone_one_div_natCast_add_one
  have hmono_t (t : ℝ≥0) : Monotone fun n : ℕ =>
      ENNReal.ofReal (Real.exp (-(a n * t))) := by
    intro m n hmn
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hle : a n ≤ a m := ha_anti hmn
    have hmul : a n * t ≤ a m * t := mul_le_mul_left hle t
    exact neg_le_neg (NNReal.coe_le_coe.mpr hmul)
  have hlim_t (t : ℝ≥0) : Tendsto (fun n : ℕ =>
      ENNReal.ofReal (Real.exp (-(a n * t)))) atTop (𝓝 1) := by
    have ha_tend : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h_at : Tendsto (fun n : ℕ => (a n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.mpr ha_tend
    have h_mul : Tendsto (fun n : ℕ => (a n : ℝ) * (t : ℝ)) atTop (𝓝 0) := by
      simpa using h_at.mul_const (t : ℝ)
    have h_neg : Tendsto (fun n : ℕ => -((a n : ℝ) * (t : ℝ))) atTop (𝓝 0) := by
      simpa using h_mul.neg
    have h_exp : Tendsto (fun n : ℕ => Real.exp (-((a n : ℝ) * (t : ℝ)))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h_neg
    have h_of : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (Real.exp (-((a n : ℝ) * (t : ℝ))))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp h_exp
    simpa using h_of
  let F : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun n ω =>
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(a n * t)))
      ∂pathMeasure (fun t => R t ω)
  have hFmeas : ∀ n, Measurable (F n) := by
    intro n
    exact measurable_lintegral_pathMeasure hRmono hRmeas
      ((measurable_exp_discount (a n)).comp measurable_fst)
  have hFlim (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
      Tendsto (fun n => F n ω) atTop
        (𝓝 (∫⁻ t : ℝ≥0, (1 : ℝ≥0∞) ∂pathMeasure (fun t => R t ω))) := by
    dsimp only [F]
    exact lintegral_tendsto_of_tendsto_of_monotone
      (μ := pathMeasure fun t => R t ω)
      (f := fun n t => ENNReal.ofReal (Real.exp (-(a n * t))))
      (F := fun _ => (1 : ℝ≥0∞))
      (fun n => (measurable_exp_discount (a n)).aemeasurable)
      (.of_forall hmono_t) (.of_forall hlim_t)
  have houter := lintegral_tendsto_of_tendsto_of_monotone (μ := Q x)
    (f := F)
    (F := fun ω => ∫⁻ t : ℝ≥0, (1 : ℝ≥0∞) ∂pathMeasure (fun t => R t ω))
    (fun n => (hFmeas n).aemeasurable)
    (.of_forall fun ω m n hmn =>
      lintegral_mono fun t => hmono_t t hmn)
    (.of_forall hFlim)
  have hzeroR : additivePotential Q R 0 x =
      ∫⁻ ω, ∫⁻ t : ℝ≥0, (1 : ℝ≥0∞) ∂pathMeasure (fun t => R t ω) ∂Q x := by
    unfold additivePotential
    refine lintegral_congr fun ω => ?_
    refine lintegral_congr fun t => ?_
    simp
  have houter' : Tendsto (fun n => ∫⁻ ω, F n ω ∂Q x) atTop
      (𝓝 (additivePotential Q R 0 x)) := by
    rw [hzeroR]
    exact houter
  have hAR0 : additivePotential Q A 0 x = additivePotential Q R 0 x :=
    additivePotential_eq_of_regular_version hRA hAreg 0 x
  have hseq : (fun n : ℕ => additivePotential Q A (a n) x) =
      fun n => ∫⁻ ω, F n ω ∂Q x := by
    funext n
    rw [additivePotential_eq_of_regular_version hRA hAreg (a n) x]
    rfl
  rw [hseq, hAR0]
  exact houter'

/-- [kallenberg2021], Theorem 29.21 (Hunt, Revuz): for a continuous additive functional `A` of
Brownian motion in `ℝ^d` with Revuz measure `ν_A`, `U_A^α = U^α ν_A` for every `α ≥ 0`, at every
point `x`. Both sides may be infinite. -/
theorem additivePotential_eq_brownianPotential_revuzMeasure (hQ : IsBrownianFamily Q)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A) (α : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    additivePotential Q A α x =
      brownianPotential α (revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) x := by
  rcases eq_or_ne α 0 with rfl | hα
  · let a : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
    have ha_pos : ∀ n, 0 < a n := fun n => by positivity
    have ha_tend : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ha_nhds : Tendsto a atTop (𝓝[>] (0 : ℝ≥0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha_tend, .of_forall ha_pos⟩
    have hleft : Tendsto (fun n : ℕ => additivePotential Q A (a n) x) atTop
        (𝓝 (additivePotential Q A 0 x)) := by
      simpa [a] using tendsto_additivePotential_one_div_add_zero hA x
    have hright : Tendsto (fun n : ℕ =>
        brownianPotential (a n) (revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) x)
        atTop (𝓝 (brownianPotential 0 (revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) x)) :=
      (tendsto_brownianPotential_nhdsGT_zero
        (revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) x).comp ha_nhds
    have hseq : (fun n : ℕ => additivePotential Q A (a n) x) =
        fun n => brownianPotential (a n) (revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) x := by
      funext n
      exact additivePotential_eq_brownianPotential_of_sigmaFinite hQ hA (ha_pos n) x
    rw [hseq] at hleft
    exact tendsto_nhds_unique hleft hright
  · exact additivePotential_eq_brownianPotential_of_sigmaFinite hQ hA (pos_iff_ne_zero.mpr hα) x

end Kallenberg.Internal.LocalTime
