/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.SolutionClock
public import Kallenberg.Internal.OneDimensionalDiffusions.RateSubstitution
public import Kallenberg.Internal.OneDimensionalDiffusions.SingularDebut
public import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLift
public import Kallenberg.Internal.LocalTime.ContinuousOccupationDensity
public import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
import all Kallenberg.Internal.LocalTime.BrownianOccupationDensity -- private `restrict_Ioc_zero_eq_restrict_Iic`
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Auxiliary results: Recover the reciprocal clock

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.DriftlessEquations`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.LocalTime
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace BackwardClock

/-- At a nonzero real number, the reciprocal of the squared extended norm multiplied by the squared
extended norm is `1`; at `0` it is `0`. -/
private lemma enorm_sq_inv_mul_enorm_sq (x : ℝ) :
    (‖x‖ₑ ^ 2)⁻¹ * ‖x‖ₑ ^ 2 = if x = 0 then (0 : ℝ≥0∞) else 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ite_false]
    have h0 : ‖x‖ₑ ≠ 0 := enorm_ne_zero.2 hx
    have htop : ‖x‖ₑ ≠ ∞ := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_ne_top
    have h0' : ‖x‖ₑ ^ 2 ≠ 0 := by
      intro h
      exact h0 ((pow_eq_zero_iff (two_ne_zero)).1 h)
    have htop' : ‖x‖ₑ ^ 2 ≠ ∞ := ENNReal.pow_ne_top htop
    exact ENNReal.inv_mul_cancel h0' htop'

/-- The integral over `(0, r]` and the integral over `[0, r]` against Lebesgue measure on `ℝ≥0`
agree, since `{0}` is null. -/
private lemma setLIntegral_Iic_eq_Ioc {f : ℝ≥0 → ℝ≥0∞} (r : ℝ≥0) :
    ∫⁻ u in Set.Iic r, f u ∂lebesgueNNReal =
      ∫⁻ u in Set.Ioc 0 r, f u ∂lebesgueNNReal := by
  rw [← restrict_Ioc_zero_eq_restrict_Iic r]

/-- If `w` has a continuous occupation density up to time `r` and `γ s = w (c s)` for the
cumulative rate `c`, then the reciprocal clock `∫ occDensity y r w / σ(y)² dy` is the time spent by
`γ` before `t` outside the zeros of `σ`. -/
private lemma levelClock_occDensity_eq_indicator {σ : ℝ → ℝ} (hσ : Measurable σ)
    {γ : C(ℝ≥0, Fin 1 → ℝ)} {w : ContinuousPath ℝ} (hw : IsOccGood w)
    (hclk : ∀ s : ℝ≥0, γ s 0 =
      w.1 ((∫⁻ r in Set.Ioc 0 s, ‖σ (γ r 0)‖ₑ ^ 2 ∂lebesgueNNReal).toNNReal))
    (t : ℝ≥0)
    (ht : (∫⁻ r in Set.Ioc 0 t, ‖σ (γ r 0)‖ₑ ^ 2 ∂lebesgueNNReal) < ∞) :
    levelClock (reciprocalSquareMeasure σ) occDensity
        (∫⁻ r in Set.Ioc 0 t, ‖σ (γ r 0)‖ₑ ^ 2 ∂lebesgueNNReal).toNNReal w =
      ∫⁻ s in Set.Ioc 0 t, Set.indicator {u : ℝ≥0 | σ (γ u 0) ≠ 0} 1 s ∂lebesgueNNReal := by
  classical
  let v : ℝ≥0 → ℝ≥0∞ := fun r ↦ ‖σ (γ r 0)‖ₑ ^ 2
  let f : ℝ≥0 → ℝ≥0∞ := fun u ↦ (‖σ (w.1 u)‖ₑ ^ 2)⁻¹
  let r : ℝ≥0 := (∫⁻ s in Set.Ioc 0 t, v s ∂lebesgueNNReal).toNNReal
  let d : ℝ → ℝ≥0∞ := fun y ↦ (‖σ y‖ₑ ^ 2)⁻¹
  let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (occDensity y r w)
  have hγ : Continuous fun s : ℝ≥0 ↦ γ s 0 := (continuous_apply 0).comp γ.continuous
  have hwc : Continuous fun u : ℝ≥0 ↦ w.1 u := w.2
  have hv : Measurable v := (hσ.comp hγ.measurable).enorm.pow_const 2
  have hf : Measurable f := (((hσ.comp hwc.measurable).enorm.pow_const 2).inv)
  have hd : Measurable d := (hσ.enorm.pow_const 2).inv
  have hgood := (isOccGood_iff w).1 hw
  have hcont : Continuous fun p : ℝ × ℝ≥0 ↦ occDensity p.1 p.2 w := hgood.1
  have hocc : ∀ s : ℝ≥0, occ w s =
      volume.withDensity (fun y ↦ ENNReal.ofReal (occDensity y s w)) := hgood.2.2
  have hg : Measurable g := by
    exact ENNReal.measurable_ofReal.comp
      ((hcont.comp (continuous_id.prodMk continuous_const)).measurable)
  have hstep1 : levelClock (reciprocalSquareMeasure σ) occDensity r w =
      ∫⁻ y, d y * g y ∂volume := by
    change ∫⁻ y, g y ∂(volume.withDensity d) = _
    rw [lintegral_withDensity_eq_lintegral_mul volume hd hg]
    simp only [Pi.mul_apply]
  have hstep2 : ∫⁻ y, d y * g y ∂volume = ∫⁻ y, d y ∂(occ w r) := by
    rw [hocc r]
    have hmul : ∫⁻ y, d y * g y ∂volume = ∫⁻ y, (g * d) y ∂volume :=
      lintegral_congr fun y => mul_comm (d y) (g y)
    rw [hmul]
    exact (lintegral_withDensity_eq_lintegral_mul volume hg hd).symm
  have hstep3 : ∫⁻ y, d y ∂(occ w r) =
      ∫⁻ u in Set.Iic r, f u ∂lebesgueNNReal := by
    rw [occ, lintegral_map hd hwc.measurable]
  have hstep4 : ∫⁻ u in Set.Iic r, f u ∂lebesgueNNReal =
      ∫⁻ u in Set.Ioc 0 r, f u ∂lebesgueNNReal := setLIntegral_Iic_eq_Ioc r
  have hsub := RateSubstitution.sub v hv t ht f hf
  have hstep5 : ∫⁻ u in Set.Ioc 0 r, f u ∂lebesgueNNReal =
      ∫⁻ s in Set.Ioc 0 t,
        f ((fun s : ℝ≥0 ↦ (∫⁻ q in Set.Ioc 0 s, v q ∂lebesgueNNReal).toNNReal) s) * v s
          ∂lebesgueNNReal := by
    rw [← hsub]
  have hstep6 : ∫⁻ s in Set.Ioc 0 t,
        f ((fun s : ℝ≥0 ↦ (∫⁻ q in Set.Ioc 0 s, v q ∂lebesgueNNReal).toNNReal) s) * v s
          ∂lebesgueNNReal =
      ∫⁻ s in Set.Ioc 0 t, Set.indicator {u : ℝ≥0 | σ (γ u 0) ≠ 0} 1 s ∂lebesgueNNReal := by
    refine setLIntegral_congr_fun measurableSet_Ioc ?_
    intro s _
    have hw_eq : w.1 ((∫⁻ q in Set.Ioc 0 s, v q ∂lebesgueNNReal).toNNReal) = γ s 0 :=
      (hclk s).symm
    dsimp only [f, v]
    rw [hw_eq, enorm_sq_inv_mul_enorm_sq]
    by_cases hσ0 : σ (γ s 0) = 0
    · rw [Set.indicator_of_notMem (show s ∉ {u : ℝ≥0 | σ (γ u 0) ≠ 0} from by simpa using hσ0)]
      simp [hσ0]
    · rw [Set.indicator_of_mem (show s ∈ {u : ℝ≥0 | σ (γ u 0) ≠ 0} from by simpa using hσ0)]
      simp [hσ0]
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans (hstep5.trans hstep6))))

/-- The reciprocal clock of a weak solution of `dX = σ(X) dB`: if `σ` is the diffusion coefficient
of a weak solution law `Q` and `W` is a Brownian family, the pair of the canonical solution and a
Brownian motion can be realized with first marginal `Q` and second marginal the Brownian mixture at
the initial law, and almost surely the path is the time change of the Brownian motion by the clock
`∫ σ² ds`, while the reciprocal clock equals the time spent outside the zeros of `σ`. -/
theorem bound {σ : ℝ → ℝ} {W : Kernel ℝ (ContinuousPath ℝ)}
    {Q : Measure C(ℝ≥0, Fin 1 → ℝ)}
    (h : IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) Q)
    (hW : IsRealBrownianFamily W) :
    Measurable σ ∧ ∃ R : Measure (C(ℝ≥0, Fin 1 → ℝ) × ContinuousPath ℝ),
      R.map Prod.fst = Q ∧
      R.map Prod.snd = (Q.map (fun x ↦ x 0 0)).bind W ∧
      ∀ᵐ p ∂R, ∀ t : ℝ≥0,
        let c := ∫⁻ s in Set.Ioc 0 t, ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal
        c < ∞ ∧ p.1 t 0 = p.2.1 c.toNNReal ∧
          levelClock (reciprocalSquareMeasure σ) occDensity c.toNNReal p.2 =
            ∫⁻ s in Set.Ioc 0 t, Set.indicator {u | σ (p.1 u 0) ≠ 0} 1 s ∂lebesgueNNReal := by
  obtain ⟨hσ, R, hfst, hsnd, hmain⟩ := SolutionClock.realize h hW
  have hQ : IsProbabilityMeasure Q := by
    obtain ⟨Ω, m, P, 𝓕, B, X, hP, -, hmap⟩ := h
    rw [← hmap]
    infer_instance
  have hQx : IsProbabilityMeasure (Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0)) := inferInstance
  have hgood : ∀ᵐ p ∂R, IsOccGood p.2 := by
    have hgood' : ∀ᵐ w ∂(Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0)).bind W, IsOccGood w :=
      @BrownianLift.good W hW (Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0)) hQx
    exact ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ hgood')
  have hclock : ∀ᵐ p ∂R, ∀ t : ℝ≥0,
      levelClock (reciprocalSquareMeasure σ) occDensity
          (∫⁻ s in Set.Ioc 0 t, ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal).toNNReal p.2 =
        ∫⁻ s in Set.Ioc 0 t, Set.indicator {u | σ (p.1 u 0) ≠ 0} 1 s ∂lebesgueNNReal := by
    filter_upwards [hmain, hgood] with p hp hgp
    intro t
    exact levelClock_occDensity_eq_indicator hσ hgp (fun s ↦ (hp s).2) t (hp t).1
  refine ⟨hσ, R, hfst, hsnd, ?_⟩
  filter_upwards [hmain, hclock] with p hp hpc t
  exact ⟨(hp t).1, (hp t).2, hpc t⟩

/-- A weak solution of `dX = σ(X) dB` whose starting point lies in the singular set of `σ⁻²` must
satisfy `σ(x₀) = 0` at that starting point: once the clock becomes infinite, the time change forces
the solution to stay constant and its rate integral to vanish. -/
theorem necessary {σ : ℝ → ℝ} {Q : Measure C(ℝ≥0, Fin 1 → ℝ)}
    (h : IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) Q) :
    ∀ᵐ x ∂Q, x 0 0 ∈ (reciprocalSquareMeasure σ).singularitySet → σ (x 0 0) = 0 := by
  obtain ⟨W, hW⟩ := Internal.LocalTime.exists_isRealBrownianFamily
  obtain ⟨hσ, R, hfst, hsnd, hbound⟩ := bound h hW
  have hQ : IsProbabilityMeasure Q := by
    obtain ⟨Ω, m, P, 𝓕, B, X, hP, -, hmap⟩ := h
    rw [← hmap]
    infer_instance
  have hQx : IsProbabilityMeasure (Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0)) := inferInstance
  let ν := reciprocalSquareMeasure σ
  have hafter : ∀ᵐ p ∂R, ∀ s t : ℝ≥0, s < t → p.2.1 s ∈ ν.singularitySet →
      levelClock ν occDensity t p.2 = ∞ := by
    have hafter' : ∀ᵐ w ∂(Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0)).bind W,
        ∀ s t : ℝ≥0, s < t → w.1 s ∈ ν.singularitySet → levelClock ν occDensity t w = ∞ :=
      @SingularDebut.mixture W hW ν (Q.map (fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0)) hQx
    exact ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ hafter')
  have hR : ∀ᵐ p ∂R, p.1 0 0 ∈ ν.singularitySet → σ (p.1 0 0) = 0 := by
    filter_upwards [hbound, hafter] with p hp hap h0
    have hc0 : (∫⁻ s in Set.Ioc 0 (0 : ℝ≥0), ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal) = 0 := by
      simp
    have hp20 : p.2.1 0 ∈ ν.singularitySet := by
      have h_eq : p.1 0 0 = p.2.1 0 := by
        have h' := (hp 0).2.1
        rw [hc0] at h'
        simpa using h'
      rwa [h_eq] at h0
    have hct_zero : ∀ t : ℝ≥0,
        (∫⁻ s in Set.Ioc 0 t, ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal) = 0 := by
      intro t
      by_cases ht0 : t = 0
      · subst ht0
        simp
      · have htpos : (0 : ℝ≥0) < t := pos_iff_ne_zero.2 ht0
        have hfin : (∫⁻ s in Set.Ioc 0 t, ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal) < ∞ := (hp t).1
        have hlevel_eq := (hp t).2.2
        have hle : (∫⁻ s in Set.Ioc 0 t,
            Set.indicator {u : ℝ≥0 | σ (p.1 u 0) ≠ 0} 1 s ∂lebesgueNNReal) ≤ (t : ℝ≥0∞) := by
          calc
            (∫⁻ s in Set.Ioc 0 t,
                Set.indicator {u : ℝ≥0 | σ (p.1 u 0) ≠ 0} 1 s ∂lebesgueNNReal)
                ≤ ∫⁻ s in Set.Ioc 0 t, (1 : ℝ≥0∞) ∂lebesgueNNReal := by
                  refine setLIntegral_mono' measurableSet_Ioc ?_
                  intro s _
                  by_cases hs : σ (p.1 s 0) = 0
                  · rw [Set.indicator_of_notMem
                      (show s ∉ {u : ℝ≥0 | σ (p.1 u 0) ≠ 0} from by simpa using hs)]
                    exact zero_le
                  · rw [Set.indicator_of_mem
                      (show s ∈ {u : ℝ≥0 | σ (p.1 u 0) ≠ 0} from by simpa using hs)]
                    exact le_rfl
            _ = lebesgueNNReal (Set.Ioc 0 t) := by rw [setLIntegral_const, one_mul]
            _ = (t : ℝ≥0∞) := by
                  rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
                  simp
        have hlevel_lt : levelClock ν occDensity
            (∫⁻ s in Set.Ioc 0 t, ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal).toNNReal p.2 < ∞ := by
          rw [hlevel_eq]
          exact hle.trans_lt ENNReal.coe_lt_top
        by_contra hne
        have hne' : (∫⁻ s in Set.Ioc 0 t, ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal).toNNReal ≠ 0 := by
          intro hz
          apply hne
          rw [← ENNReal.coe_toNNReal (ne_of_lt hfin)]
          simp [hz]
        have htop := hap 0 _ (pos_iff_ne_zero.2 hne') (by simpa using hp20)
        exact (ne_of_lt hlevel_lt) htop
    have hconst : ∀ t : ℝ≥0, p.1 t 0 = p.1 0 0 := by
      intro t
      have h1 : p.1 t 0 = p.2.1 0 := by
        have h' := (hp t).2.1
        rw [hct_zero t] at h'
        simpa using h'
      have h0' : p.1 0 0 = p.2.1 0 := by
        have h' := (hp 0).2.1
        rw [hct_zero 0] at h'
        simpa using h'
      exact h1.trans h0'.symm
    have hnorm_sq_zero : ‖σ (p.1 0 0)‖ₑ ^ 2 = 0 := by
      have h := hct_zero 1
      have hint : (∫⁻ s in Set.Ioc 0 (1 : ℝ≥0), ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal) =
          ‖σ (p.1 0 0)‖ₑ ^ 2 := by
        calc
          (∫⁻ s in Set.Ioc 0 (1 : ℝ≥0), ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal)
              = ∫⁻ s in Set.Ioc 0 (1 : ℝ≥0), ‖σ (p.1 0 0)‖ₑ ^ 2 ∂lebesgueNNReal := by
                refine setLIntegral_congr_fun measurableSet_Ioc ?_
                intro s _
                dsimp only
                rw [hconst s]
          _ = ‖σ (p.1 0 0)‖ₑ ^ 2 * lebesgueNNReal (Set.Ioc 0 1) := setLIntegral_const _ _
          _ = ‖σ (p.1 0 0)‖ₑ ^ 2 := by
                rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
                simp
      rw [← hint, h]
    have hnorm : ‖σ (p.1 0 0)‖ₑ = 0 :=
      (pow_eq_zero_iff (two_ne_zero)).1 hnorm_sq_zero
    exact enorm_eq_zero.1 hnorm
  have hset : MeasurableSet {x : C(ℝ≥0, Fin 1 → ℝ) |
      x 0 0 ∈ ν.singularitySet → σ (x 0 0) = 0} := by
    have hSclosed : IsClosed ν.singularitySet := (mem_singularitySet_iff_and_isClosed ν).2
    have hx0 : Measurable fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0 :=
      (measurable_pi_apply 0).comp (ContinuousMap.measurable_eval 0)
    have hpre : MeasurableSet {x : C(ℝ≥0, Fin 1 → ℝ) | x 0 0 ∈ ν.singularitySet} :=
      hx0 hSclosed.measurableSet
    have hzero : MeasurableSet {x : C(ℝ≥0, Fin 1 → ℝ) | σ (x 0 0) = 0} :=
      hx0 (hσ (measurableSet_singleton 0))
    convert hpre.compl.union hzero using 1
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    tauto
  have hQae : ∀ᵐ x ∂Q, x 0 0 ∈ ν.singularitySet → σ (x 0 0) = 0 := by
    rw [← hfst]
    exact (ae_map_iff measurable_fst.aemeasurable hset).2 hR
  exact hQae

end BackwardClock

end Kallenberg.Internal.OneDimensionalDiffusions
