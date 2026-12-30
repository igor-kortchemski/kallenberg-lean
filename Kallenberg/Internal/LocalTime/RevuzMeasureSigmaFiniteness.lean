/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.Measure.Definitions
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.ErgodicTheory.ResolventEquation
import Kallenberg.Internal.Feller.OptionalProjection
import Kallenberg.Internal.LocalTime.PathMeasureCalculus
import Kallenberg.Internal.LocalTime.PerfectAdditiveVersions
import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
import Kallenberg.Internal.LocalTime.RevuzMeasureIntegral
import Kallenberg.Internal.StochasticCalculus.Paths
import Kallenberg.Internal.StochasticCalculus.Zero

/-! # Auxiliary results ([kallenberg2021], 29.20: the Revuz measure is σ-finite)

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RevuzMeasures`.

The optional projection formula is proved for the translation invariant families of laws on
continuous paths, first for nondecreasing adapted processes, then for continuous additive
functionals. It gives a strictly positive function with a finite integral for the Revuz measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-! ### Optional projection -/

section Projection

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Q : Kernel E (ContinuousPath E)}

omit [SecondCountableTopology E] in
/-- The value of a continuous path is a measurable function of the time and the path. -/
private lemma measurable_eval_uncurry : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ p.2.1 p.1 :=
  measurable_uncurry_of_continuous_of_measurable (fun ω : ContinuousPath E ↦ ω.2) measurable_continuousPath_eval

omit [SecondCountableTopology E] in
/-- The shifted path is a measurable function of the time and the path. -/
private lemma measurable_shift_uncurry : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ p.2.shift p.1 :=
  measurable_continuousPath_of_eval fun t ↦
    measurable_eval_uncurry.comp ((measurable_fst.const_add t).prodMk measurable_snd)

/-- Integration along the measure of a nondecreasing process, then over the space, is integration at
the optional times `γ_s`, then over `s`. -/
private lemma lintegral_lintegral_pathMeasure {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [SFinite P] {Y : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ x, Monotone fun t ↦ Y t x) (hY : ∀ t, Measurable (Y t)) {h : ℝ≥0 × Ω → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, ∫⁻ t, h (t, x) ∂pathMeasure (fun t ↦ Y t x) ∂P =
      ∫⁻ s, ∫⁻ x in {x | Kallenberg.Internal.Feller.pathInverse (fun t ↦ Y t x) s ≠ ⊤},
        h ((Kallenberg.Internal.Feller.pathInverse (fun t ↦ Y t x) s).untopD 0, x) ∂P ∂lebesgueNNReal := by
  have hσ := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hγ := Kallenberg.Internal.Feller.measurable_pathInverse hmono hY
  have hE : MeasurableSet {p : ℝ≥0 × Ω | Kallenberg.Internal.Feller.pathInverse (fun t ↦ Y t p.2) p.1 ≠ ⊤} :=
    hγ (measurableSet_singleton ⊤).compl
  have hF : Measurable ({p : ℝ≥0 × Ω | Kallenberg.Internal.Feller.pathInverse (fun t ↦ Y t p.2) p.1 ≠ ⊤}.indicator
      fun p ↦ h ((Kallenberg.Internal.Feller.pathInverse (fun t ↦ Y t p.2) p.1).untopD 0, p.2)) :=
    (hh.comp ((hγ.untopD 0).prodMk measurable_snd)).indicator hE
  calc ∫⁻ x, ∫⁻ t, h (t, x) ∂pathMeasure (fun t ↦ Y t x) ∂P
      = ∫⁻ x, ∫⁻ s, ({p : ℝ≥0 × Ω | Kallenberg.Internal.Feller.pathInverse (fun t ↦ Y t p.2) p.1 ≠ ⊤}.indicator
          fun p ↦ h ((Kallenberg.Internal.Feller.pathInverse (fun t ↦ Y t p.2) p.1).untopD 0, p.2)) (s, x) ∂lebesgueNNReal ∂P :=
        lintegral_congr fun x ↦
          Kallenberg.Internal.Feller.lintegral_pathMeasure_eq (hmono x) (hh.comp (measurable_id.prodMk measurable_const))
    _ = ∫⁻ s, ∫⁻ x, ({p : ℝ≥0 × Ω | Kallenberg.Internal.Feller.pathInverse (fun t ↦ Y t p.2) p.1 ≠ ⊤}.indicator
          fun p ↦ h ((Kallenberg.Internal.Feller.pathInverse (fun t ↦ Y t p.2) p.1).untopD 0, p.2)) (s, x) ∂P ∂lebesgueNNReal :=
        lintegral_lintegral_swap (hF.comp measurable_swap).aemeasurable
    _ = _ := lintegral_congr fun s ↦ lintegral_indicator (measurable_prodMk_left hE) _

/-- The strong Markov property at an optional time `τ`, integrated against a function of `τ`:
`E_x (c(τ) E_{X_τ} ξ ; τ < ∞) = E_x (c(τ) ξ ∘ θ_τ ; τ < ∞)`. -/
theorem IsTranslationFamily.lintegral_mul_eval_eq_mul_shift (hQ : IsTranslationFamily Q) (x : E)
    {τ : ContinuousPath E → WithTop ℝ≥0} (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ)
    {ξ : ContinuousPath E → ℝ≥0∞} (hξ : Measurable ξ) {c : ℝ≥0 → ℝ≥0∞} (hc : Measurable c) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, c ((τ ω).untopD 0) * ∫⁻ ω', ξ ω' ∂Q (ω.1 ((τ ω).untopD 0)) ∂Q x =
      ∫⁻ ω in {ω | τ ω ≠ ⊤}, c ((τ ω).untopD 0) * ξ (ω.shift ((τ ω).untopD 0)) ∂Q x := by
  have := hQ.isMarkovKernel
  have hle : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace (ContinuousPath E)) := fun _ h ↦ h.1
  have hτa := Kallenberg.Internal.Martingale.measurable_ambientSpace hτ
  have hT : MeasurableSet[hτ.ambientSpace] {ω | τ ω ≠ ⊤} := hτa (measurableSet_singleton ⊤).compl
  have hσa : Measurable[hτ.ambientSpace] fun ω ↦ (τ ω).untopD 0 := hτa.untopD 0
  have hσ : Measurable fun ω ↦ (τ ω).untopD 0 := hτ.measurable'.untopD 0
  have hf : Measurable fun ω : ContinuousPath E ↦ ∫⁻ ω', ξ ω' ∂Q (ω.1 ((τ ω).untopD 0)) :=
    hξ.lintegral_kernel.comp (measurable_continuousPath_eval_time hσ)
  have hg : Measurable fun ω : ContinuousPath E ↦ ξ (ω.shift ((τ ω).untopD 0)) :=
    hξ.comp (measurable_continuousPath_shift hσ)
  have hmap : (((Q x).restrict {ω | τ ω ≠ ⊤}).withDensity fun ω ↦ ∫⁻ ω', ξ ω' ∂Q (ω.1 ((τ ω).untopD 0))).map
        (fun ω ↦ (τ ω).untopD 0) =
      (((Q x).restrict {ω | τ ω ≠ ⊤}).withDensity fun ω ↦ ξ (ω.shift ((τ ω).untopD 0))).map fun ω ↦ (τ ω).untopD 0 := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply hσ hB, Measure.map_apply hσ hB, withDensity_apply _ (hσ hB), withDensity_apply _ (hσ hB),
      Measure.restrict_restrict (hσ hB)]
    exact (hQ.setLIntegral_shift x hτ (MeasurableSet.inter (hσa hB) hT) (fun ω hω ↦ hω.2) hξ).symm
  have hcσ : Measurable fun ω ↦ c ((τ ω).untopD 0) := hc.comp hσ
  have h := congrArg (fun ν : Measure ℝ≥0 ↦ ∫⁻ t, c t ∂ν) hmap
  simp only [lintegral_map hc hσ] at h
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hcσ, lintegral_withDensity_eq_lintegral_mul _ hg hcσ] at h
  simpa only [Pi.mul_apply, mul_comm] using h

/-- [kallenberg2021], Corollary 17.19, for a translation invariant family of laws with independent
increments on continuous paths, such as that of Brownian motion: if `Y` is adapted and all its paths
are nondecreasing, and `ξ ≥ 0` is measurable, then
`E_x ∫ c(t) (E_{X_t} ξ) dY_t = E_x ∫ c(t) (ξ ∘ θ_t) dY_t`, in `[0, ∞]`, for every measurable weight
`c ≥ 0` on the times. -/
theorem IsTranslationFamily.lintegral_optionalProjection (hQ : IsTranslationFamily Q) (x : E) {Y : ℝ≥0 → ContinuousPath E → ℝ}
    (hY : Adapted (Filtration.pathRightCont Continuous) Y) (hmono : ∀ ω, Monotone fun t ↦ Y t ω)
    {ξ : ContinuousPath E → ℝ≥0∞} (hξ : Measurable ξ) {c : ℝ≥0 → ℝ≥0∞} (hc : Measurable c) :
    ∫⁻ ω, ∫⁻ t, c t * ∫⁻ ω', ξ ω' ∂Q (ω.1 t) ∂pathMeasure (fun t ↦ Y t ω) ∂Q x =
      ∫⁻ ω, ∫⁻ t, c t * ξ (ω.shift t) ∂pathMeasure (fun t ↦ Y t ω) ∂Q x := by
  have := hQ.isMarkovKernel
  have hYm (t : ℝ≥0) : Measurable (Y t) := (hY t).mono ((Filtration.pathRightCont Continuous).le t) le_rfl
  have hrc : (Filtration.pathRightCont (S := E) Continuous).IsRightContinuous := by
    unfold Filtration.pathRightCont
    infer_instance
  have h1 : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ c p.1 * ∫⁻ ω', ξ ω' ∂Q (p.2.1 p.1) :=
    (hc.comp measurable_fst).mul (hξ.lintegral_kernel.comp measurable_eval_uncurry)
  have h2 : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ c p.1 * ξ (p.2.shift p.1) :=
    (hc.comp measurable_fst).mul (hξ.comp measurable_shift_uncurry)
  refine (lintegral_lintegral_pathMeasure _ hmono hYm h1).trans
    (Eq.trans (lintegral_congr fun s ↦ ?_) (lintegral_lintegral_pathMeasure _ hmono hYm h2).symm)
  exact hQ.lintegral_mul_eval_eq_mul_shift x (Kallenberg.Internal.Feller.isStoppingTime_pathInverse hY hmono s) hξ hc

/-- For a nondecreasing continuous path from `0`, the integrals for the measures of the truncated
paths `t ↦ min (a t) n` are nondecreasing in `n`. -/
private lemma monotone_lintegral_pathMeasure_min {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a) (ha0 : a 0 = 0)
    (g : ℝ≥0 → ℝ≥0∞) : Monotone fun n : ℕ ↦ ∫⁻ s, g s ∂pathMeasure fun t ↦ min (a t) (n : ℝ) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : (fun t ↦ min (a t) ((0 : ℕ) : ℝ)) = fun _ ↦ (0 : ℝ) := by
      funext t
      rw [Nat.cast_zero]
      exact min_eq_right (ha0 ▸ ha zero_le)
    rw [h, Kallenberg.Internal.StochasticCalculus.pathMeasure_const, lintegral_zero_measure]
    exact zero_le
  · rw [pathMeasure_min ha hac ha0 (Nat.cast_pos.2 hn), pathMeasure_min ha hac ha0 (Nat.cast_pos.2 n.succ_pos)]
    refine lintegral_mono_set fun s (hs : a s ≤ n) ↦ ?_
    exact hs.trans (Nat.cast_le.2 n.le_succ)

/-- The optional projection formula for a continuous additive functional `A` of a translation
invariant family of laws with independent increments on continuous paths:
`E_x ∫ c(t) (E_{X_t} ξ) dA_t = E_x ∫ c(t) (ξ ∘ θ_t) dA_t`, in `[0, ∞]`, for all measurable `ξ ≥ 0`
and `c ≥ 0`. The paths of `A` need to be regular only almost surely. -/
theorem lintegral_optionalProjection_of_isContinuousPathAdditiveFunctional (hQ : IsTranslationFamily Q)
    {A : ℝ≥0 → ContinuousPath E → ℝ} (hA : IsContinuousPathAdditiveFunctional Q A) (x : E)
    {ξ : ContinuousPath E → ℝ≥0∞} (hξ : Measurable ξ) {c : ℝ≥0 → ℝ≥0∞} (hc : Measurable c) :
    ∫⁻ ω, ∫⁻ t, c t * ∫⁻ ω', ξ ω' ∂Q (ω.1 t) ∂pathMeasure (fun t ↦ A t ω) ∂Q x =
      ∫⁻ ω, ∫⁻ t, c t * ξ (ω.shift t) ∂pathMeasure (fun t ↦ A t ω) ∂Q x := by
  choose Y hYa hYm _ hYA using fun N : ℕ ↦ exists_adapted_monotone_version hA.adapted N
  have key {h : ℝ≥0 × ContinuousPath E → ℝ≥0∞} (hh : Measurable h) :
      ∫⁻ ω, ∫⁻ t, h (t, ω) ∂pathMeasure (fun t ↦ A t ω) ∂Q x =
        ⨆ N : ℕ, ∫⁻ ω, ∫⁻ t, h (t, ω) ∂pathMeasure (fun t ↦ Y N t ω) ∂Q x := by
    have hreg : ∀ᵐ ω ∂Q x, ∀ N : ℕ, (fun t ↦ Y N t ω) = fun t ↦ min (A t ω) (N : ℝ) := by
      filter_upwards [hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x] with ω h0 hm hcont N
      exact funext (hYA N ω h0 hm hcont)
    rw [← lintegral_iSup']
    · refine lintegral_congr_ae ?_
      filter_upwards [hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x, hreg] with ω h0 hm hcont h
      simp only [h]
      exact (iSup_lintegral_pathMeasure_min hm hcont h0 _).symm
    · exact fun N ↦ (measurable_lintegral_pathMeasure (hYm N)
        (fun t ↦ (hYa N t).mono ((Filtration.pathRightCont Continuous).le t) le_rfl) hh).aemeasurable
    · filter_upwards [hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x, hreg] with ω h0 hm hcont h
      simp only [h]
      exact monotone_lintegral_pathMeasure_min hm hcont h0 _
  have h1 : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ c p.1 * ∫⁻ ω', ξ ω' ∂Q (p.2.1 p.1) :=
    (hc.comp measurable_fst).mul (hξ.lintegral_kernel.comp measurable_eval_uncurry)
  have h2 : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ c p.1 * ξ (p.2.shift p.1) :=
    (hc.comp measurable_fst).mul (hξ.comp measurable_shift_uncurry)
  refine (key h1).trans (Eq.trans (iSup_congr fun N ↦ ?_) (key h2).symm)
  exact hQ.lintegral_optionalProjection x (hYa N) (hYm N) hξ hc

end Projection

/-! ### The computation along a path -/

/-- The measure of a nondecreasing continuous path does not charge the time `0`: integrals over
`[0, t]` and `(0, t]` agree. -/
private lemma setLIntegral_Iic_pathMeasure {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a) (g : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) :
    ∫⁻ s in Set.Iic t, g s ∂pathMeasure a = ∫⁻ s in Set.Ioc 0 t, g s ∂pathMeasure a := by
  refine (setLIntegral_congr ?_).symm
  have h0 : ∀ᵐ s ∂pathMeasure a, s ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero ha hac.isRightContinuous)
  filter_upwards [h0] with s hs
  exact propext ⟨fun h ↦ h.2, fun h ↦ ⟨pos_iff_ne_zero.2 hs, h⟩⟩

/-- For a nondecreasing continuous path `a` from `0` and `φ ≥ 0`, the integral over `t ∈ [0, 1]`,
for `da`, of `∫_t^∞ e^{-(u - t)} e^{-(a_u - a_t)} φ(u) du` is at most `e ∫_0^∞ e^{-u} φ(u) du`. -/
private lemma lintegral_discounted_le {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a) (ha0 : a 0 = 0)
    {φ : ℝ≥0 → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t in Set.Iic 1, ∫⁻ u in Set.Ici t, ENNReal.ofReal (Real.exp (-((u - t) + (a u - a t)))) * φ u ∂lebesgueNNReal ∂pathMeasure a ≤
      ENNReal.ofReal (Real.exp 1) * ∫⁻ u, ENNReal.ofReal (Real.exp (-u)) * φ u ∂lebesgueNNReal := by
  have hσ := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hlf := Kallenberg.Internal.StochasticCalculus.isLocallyFiniteMeasure_pathMeasure a
  have ham : Measurable a := hac.measurable
  have hm : Measurable fun p : ℝ≥0 × ℝ≥0 ↦ (Set.Ici p.1).indicator
      (fun u ↦ ENNReal.ofReal (Real.exp (-(((u : ℝ) - p.1) + (a u - a p.1)))) * φ u) p.2 := by
    have h1 : Measurable fun p : ℝ≥0 × ℝ≥0 ↦
        ENNReal.ofReal (Real.exp (-(((p.2 : ℝ) - p.1) + (a p.2 - a p.1)))) * φ p.2 := by
      fun_prop
    exact h1.indicator (s := {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}) (measurableSet_le measurable_fst measurable_snd)
  calc
    _ = ∫⁻ t in Set.Iic 1, ∫⁻ u, (Set.Ici t).indicator
          (fun u ↦ ENNReal.ofReal (Real.exp (-(((u : ℝ) - t) + (a u - a t)))) * φ u) u ∂lebesgueNNReal ∂pathMeasure a :=
        lintegral_congr fun t ↦ (lintegral_indicator measurableSet_Ici _).symm
    _ = ∫⁻ u, ∫⁻ t in Set.Iic 1, (Set.Ici t).indicator
          (fun u ↦ ENNReal.ofReal (Real.exp (-(((u : ℝ) - t) + (a u - a t)))) * φ u) u ∂pathMeasure a ∂lebesgueNNReal :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ u, ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal (Real.exp (-u)) * φ u) ∂lebesgueNNReal := by
        refine lintegral_mono fun u ↦ ?_
        have hK : ∫⁻ t in Set.Iic u, ENNReal.ofReal (Real.exp (a t)) ∂pathMeasure a ≤ ENNReal.ofReal (Real.exp (a u)) := by
          rw [setLIntegral_Iic_pathMeasure ha hac]
          exact lintegral_exp_le ha hac ha0 u
        calc
          _ ≤ ∫⁻ t in Set.Iic 1, (Set.Iic u).indicator (fun t ↦ ENNReal.ofReal (Real.exp (1 - u - a u)) * φ u *
                ENNReal.ofReal (Real.exp (a t))) t ∂pathMeasure a := by
              refine setLIntegral_mono' measurableSet_Iic fun t ht ↦ ?_
              by_cases htu : t ≤ u
              · rw [Set.indicator_of_mem (show u ∈ Set.Ici t from htu), Set.indicator_of_mem (show t ∈ Set.Iic u from htu),
                  mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
                have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
                gcongr
                linarith
              · rw [Set.indicator_of_notMem (show u ∉ Set.Ici t from htu)]
                exact zero_le
          _ ≤ ∫⁻ t, (Set.Iic u).indicator (fun t ↦ ENNReal.ofReal (Real.exp (1 - u - a u)) * φ u *
                ENNReal.ofReal (Real.exp (a t))) t ∂pathMeasure a := setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (Real.exp (1 - u - a u)) * φ u *
                ∫⁻ t in Set.Iic u, ENNReal.ofReal (Real.exp (a t)) ∂pathMeasure a := by
              rw [lintegral_indicator measurableSet_Iic, lintegral_const_mul _ ham.exp.ennreal_ofReal]
          _ ≤ ENNReal.ofReal (Real.exp (1 - u - a u)) * φ u * ENNReal.ofReal (Real.exp (a u)) := by gcongr
          _ = ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal (Real.exp (-u)) * φ u) := by
              rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_assoc,
                ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              congr 3
              ring
    _ = _ := lintegral_const_mul _ (by fun_prop)

/-- The integral of `e^{-u}` over the half-line is finite. -/
private lemma lintegral_exp_neg_lt_top : ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-u)) ∂lebesgueNNReal < ∞ := by
  rw [Kallenberg.Internal.BrownianCalculus.lintegral_lebesgueNNReal_eq_setIntegral fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-u))]
  have h : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa only [neg_mul, one_mul] using exp_neg_integrableOn_Ioi 0 one_pos
  exact h.lintegral_lt_top

/-! ### The Revuz measure -/

section Revuz

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Q : Kernel E (ContinuousPath E)}

/-- For an invariant measure `μ`, `∫ μ(dx) E_x ∫_0^∞ e^{-u} f(X_u) du` is finite if `∫ f dμ` is. -/
private lemma lintegral_lintegral_resolvent_lt_top (hQ : IsTranslationFamily Q) (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    {f : E → ℝ≥0∞} (hf : Measurable f) (hfin : ∫⁻ x, f x ∂μ < ∞) :
    ∫⁻ x, ∫⁻ ω, ∫⁻ u, ENNReal.ofReal (Real.exp (-u)) * f (ω.1 u) ∂lebesgueNNReal ∂Q x ∂μ < ∞ := by
  have := hQ.isMarkovKernel
  have hσ := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hsf : SFinite (μ.bind Q) := inferInstance
  have hfe : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ f (p.2.1 p.1) := hf.comp measurable_eval_uncurry
  have hj : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ ENNReal.ofReal (Real.exp (-p.1)) * f (p.2.1 p.1) :=
    (show Measurable fun p : ℝ≥0 × ContinuousPath E ↦ ENNReal.ofReal (Real.exp (-p.1)) by fun_prop).mul hfe
  have hu (u : ℝ≥0) : ∫⁻ ω, f (ω.1 u) ∂μ.bind Q = ∫⁻ x, f x ∂μ := by
    have hf0 : Measurable fun ω : ContinuousPath E ↦ f (ω.1 0) := hf.comp (measurable_continuousPath_eval 0)
    have hfu : Measurable fun ω : ContinuousPath E ↦ f (ω.1 u) := hf.comp (measurable_continuousPath_eval u)
    rw [Measure.lintegral_bind Q.aemeasurable hfu.aemeasurable]
    have h := hQ.lintegral_lintegral_shift μ u hf0
    have e (ω : ContinuousPath E) : (ω.shift u).1 0 = ω.1 u := congrArg ω.1 (zero_add u)
    simp only [e] at h
    rw [h]
    refine lintegral_congr fun x ↦ ?_
    rw [lintegral_congr_ae ((hQ.ae_eval_zero x).mono fun ω hω ↦ congrArg f hω), lintegral_const, measure_univ, mul_one]
  have hjs : Measurable (Function.uncurry fun (ω : ContinuousPath E) (u : ℝ≥0) ↦ ENNReal.ofReal (Real.exp (-u)) * f (ω.1 u)) :=
    hj.comp measurable_swap
  have hjl : Measurable fun ω : ContinuousPath E ↦ ∫⁻ u, ENNReal.ofReal (Real.exp (-u)) * f (ω.1 u) ∂lebesgueNNReal :=
    hj.lintegral_prod_left'
  rw [← Measure.lintegral_bind Q.aemeasurable hjl.aemeasurable, lintegral_lintegral_swap hjs.aemeasurable]
  have hi (u : ℝ≥0) : ∫⁻ ω : ContinuousPath E, ENNReal.ofReal (Real.exp (-u)) * f (ω.1 u) ∂μ.bind Q =
      ENNReal.ofReal (Real.exp (-u)) * ∫⁻ x, f x ∂μ := by
    have hfu : Measurable fun ω : ContinuousPath E ↦ f (ω.1 u) := hf.comp (measurable_continuousPath_eval u)
    rw [lintegral_const_mul _ hfu, hu]
  simp only [hi]
  rw [lintegral_mul_const _ (by fun_prop)]
  exact ENNReal.mul_lt_top lintegral_exp_neg_lt_top hfin

/-- [kallenberg2021], Lemma 29.20, in a general form: the Revuz measure of a continuous additive
functional of a translation invariant family of laws with independent increments on continuous paths
is σ-finite, for every σ-finite, translation invariant measure `μ`. -/
theorem sigmaFinite_revuzMeasure_of_isTranslationFamily (hQ : IsTranslationFamily Q) (μ : Measure E) [SigmaFinite μ]
    [μ.IsAddRightInvariant] {A : ℝ≥0 → ContinuousPath E → ℝ} (hA : IsContinuousPathAdditiveFunctional Q A) :
    SigmaFinite (revuzMeasure μ Q (fun t ω ↦ ω.1 t) A) := by
  have := hQ.isMarkovKernel
  have hσ := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  obtain ⟨B, hB, hAB⟩ := exists_isPerfectAdditiveFunctional_indistinguishable hQ hA
  rw [revuzMeasure_congr hAB]
  have hBc := hB.toIsContinuousAdditiveFunctional
  obtain ⟨R, hRm, hRreg, hRB⟩ := exists_measurable_regular_version
    fun t ↦ (hBc.adapted t).mono ((Filtration.pathRightCont Continuous).le t) le_rfl
  obtain ⟨f, hfpos, hfm, hfin⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hRu : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ R p.1 p.2 :=
    measurable_uncurry_of_continuous_of_measurable (fun ω ↦ (hRreg ω).2.2) hRm
  have hfe : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ (f (p.2.1 p.1) : ℝ≥0∞) :=
    (hfm.comp measurable_eval_uncurry).coe_nnreal_ennreal
  have hj : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ ENNReal.ofReal (Real.exp (-(p.1 + R p.1 p.2))) * (f (p.2.1 p.1) : ℝ≥0∞) := by
    fun_prop
  let ξ : ContinuousPath E → ℝ≥0∞ := fun ω ↦ ∫⁻ s, ENNReal.ofReal (Real.exp (-(s + R s ω))) * (f (ω.1 s) : ℝ≥0∞) ∂lebesgueNNReal
  have hξ : Measurable ξ := hj.lintegral_prod_left'
  have hξpos (ω : ContinuousPath E) : 0 < ξ ω := by
    refine (lintegral_pos_iff_support (hj.comp measurable_prodMk_right)).2 ?_
    have hs : (Function.support fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(s + R s ω))) * (f (ω.1 s) : ℝ≥0∞)) = Set.univ :=
      Set.eq_univ_of_forall fun s ↦
        mul_ne_zero (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (ENNReal.coe_pos.2 (hfpos _)).ne'
    change 0 < lebesgueNNReal (Function.support fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(s + R s ω))) * (f (ω.1 s) : ℝ≥0∞))
    rw [hs]
    refine lt_of_lt_of_le ?_ (measure_mono (Set.subset_univ (Set.Iic (1 : ℝ≥0))))
    rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
    exact ENNReal.coe_pos.2 one_pos
  refine sigmaFinite_of_exists_pos_lintegral_lt_top _ (fun x ↦ ∫⁻ ω, ξ ω ∂Q x) hξ.lintegral_kernel (fun x ↦ ?_) ?_
  · refine (lintegral_pos_iff_support hξ).2 ?_
    rw [show Function.support ξ = Set.univ from Set.eq_univ_of_forall fun ω ↦ (hξpos ω).ne', measure_univ]
    exact one_pos
  rw [lintegral_revuzMeasure_of_isTranslationFamily hQ hBc hξ.lintegral_kernel]
  have hind (F : ℝ≥0 → ℝ≥0∞) (ν : Measure ℝ≥0) :
      ∫⁻ t in Set.Iic 1, F t ∂ν = ∫⁻ t, (Set.Iic (1 : ℝ≥0)).indicator 1 t * F t ∂ν := by
    rw [← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Iic (1 : ℝ≥0) <;> simp [ht]
  have hx (x : E) : ∫⁻ ω, ∫⁻ t in Set.Iic 1, ∫⁻ ω', ξ ω' ∂Q (ω.1 t) ∂pathMeasure (fun t ↦ B t ω) ∂Q x ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp 1) * ∫⁻ u, ENNReal.ofReal (Real.exp (-u)) * (f (ω.1 u) : ℝ≥0∞) ∂lebesgueNNReal ∂Q x := by
    simp only [hind]
    rw [lintegral_optionalProjection_of_isContinuousPathAdditiveFunctional hQ hBc x hξ
      (measurable_one.indicator measurableSet_Iic)]
    simp only [← hind]
    refine lintegral_mono_ae ?_
    filter_upwards [hBc.ae_zero x, hBc.ae_monotone x, hBc.ae_continuous x, hB.ae_forall_add x] with ω h0 hm hcont hadd
    have hadd' (s t : ℝ≥0) : B t (ω.shift s) = B (s + t) ω - B s ω := by
      rw [hadd s t (WithTop.coe_lt_top s), add_sub_cancel_left]
    have hR (s t : ℝ≥0) : R t (ω.shift s) = B (s + t) ω - B s ω := by
      rw [hRB (ω.shift s) ?_ ?_ ?_ t, hadd']
      · rw [hadd', add_zero, sub_self]
      · simp only [hadd']
        exact fun t₁ t₂ h ↦ sub_le_sub_right (hm (add_le_add_right h s)) _
      · simp only [hadd']
        exact (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
    have hφ : Measurable fun u : ℝ≥0 ↦ (f (ω.1 u) : ℝ≥0∞) := (hfm.comp ω.2.measurable).coe_nnreal_ennreal
    refine le_trans (le_of_eq (lintegral_congr fun t ↦ ?_)) (lintegral_discounted_le hm hcont h0 hφ)
    have hBm : Measurable fun u ↦ B u ω := hcont.measurable
    have hG : Measurable fun u : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-((u - t) + (B u ω - B t ω)))) * (f (ω.1 u) : ℝ≥0∞) := by
      fun_prop
    rw [← Kallenberg.Internal.ErgodicTheory.lintegral_lebesgueNNReal_add_right hG t]
    refine lintegral_congr fun s ↦ ?_
    rw [hR t s, NNReal.coe_add, add_sub_cancel_right, add_comm t s]
    rfl
  refine (lintegral_mono hx).trans_lt ?_
  have hmr : Measurable fun ω : ContinuousPath E ↦
      ∫⁻ u, ENNReal.ofReal (Real.exp (-u)) * (f (ω.1 u) : ℝ≥0∞) ∂lebesgueNNReal := by
    have h : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ ENNReal.ofReal (Real.exp (-p.1)) * (f (p.2.1 p.1) : ℝ≥0∞) := by fun_prop
    exact h.lintegral_prod_left'
  simp only [lintegral_const_mul _ hmr]
  rw [lintegral_const_mul _ hmr.lintegral_kernel]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_lintegral_resolvent_lt_top hQ μ hfm.coe_nnreal_ennreal (hfin.trans ENNReal.one_lt_top))

end Revuz

/-- [kallenberg2021], Lemma 29.20: the Revuz measure of a continuous additive functional of Brownian
motion in `ℝ^d` is σ-finite. -/
theorem sigmaFinite_revuzMeasure {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A) : SigmaFinite (revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) :=
  sigmaFinite_revuzMeasure_of_isTranslationFamily (isTranslationFamily_of_isBrownianFamily hQ) volume hA

/-- [kallenberg2021], Lemma 29.20, for Brownian motion in the line: the Revuz measure of a
continuous additive functional is σ-finite. -/
theorem sigmaFinite_revuzMeasure_real {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q)
    {A : ℝ≥0 → ContinuousPath ℝ → ℝ} (hA : IsContinuousPathAdditiveFunctional Q A) :
    SigmaFinite (revuzMeasure volume Q (fun t ω ↦ ω.1 t) A) :=
  sigmaFinite_revuzMeasure_of_isTranslationFamily (isTranslationFamily_of_isRealBrownianFamily hQ) volume hA

end Kallenberg.Internal.LocalTime
