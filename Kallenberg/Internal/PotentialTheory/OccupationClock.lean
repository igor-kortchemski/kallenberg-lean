/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.StoppedClock
import Kallenberg.Internal.LocalTime.PathMeasureCalculus
import Kallenberg.LocalTime.RevuzMeasures
import Kallenberg.PotentialTheory.KilledDensity
import Kallenberg.Internal.JumpProcess.Points
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Auxiliary results: Killed occupation clock and Green formula

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.KilledFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace OccupationClock

/-- A bounded measurable nonnegative function on `ℝ≥0` is integrable against `lebesgueNNReal` on
every `[0, t]`. -/
private lemma integrableOn_Iic_of_bounded_nnreal {y : ℝ≥0 → ℝ≥0} (hy : Measurable y)
    {C : ℝ≥0} (hC : ∀ s, y s ≤ C) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ (y s : ℝ)) (Set.Iic t) lebesgueNNReal := by
  have hmeaslt : lebesgueNNReal (Set.Iic t) < ∞ := Kallenberg.Internal.Feller.lebesgueNNReal_Iic_lt_top t
  refine IntegrableOn.of_bound hmeaslt hy.coe_nnreal_real.aestronglyMeasurable (C : ℝ) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg (y s))]
  exact_mod_cast hC s

/-- A monotone sequence indexed by `ℝ≥0` has the same supremum as its restriction to the naturals.
-/
private lemma iSup_nnreal_eq_iSup_nat {f : ℝ≥0 → ℝ≥0∞} (hf : Monotone f) :
    (⨆ t : ℝ≥0, f t) = ⨆ n : ℕ, f (n : ℝ≥0) := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact (hf hn).trans (le_iSup (fun n : ℕ => f (n : ℝ≥0)) n)
  · refine iSup_le fun n => ?_
    exact le_iSup (fun t : ℝ≥0 => f t) (n : ℝ≥0)

/-- Stopping the full integral `t ↦ ∫_0^t f(X_s) ds` at the exit time `ζ_D` agrees everywhere with
the integral over the set of live times `s ≤ t` with `s < ζ_D`. -/
theorem stopped_integral {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) {f : (EuclideanSpace ℝ (Fin d)) → ℝ≥0} :
    stoppedProcess (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦
        ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) (domainExitTime D) =
      (fun t ω ↦ ∫ s in {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω},
        (f (ω.1 s) : ℝ) ∂lebesgueNNReal) := by
  funext t ω
  simp only [stoppedProcess]
  by_cases htop : domainExitTime D ω = ⊤
  · rw [htop, Kallenberg.Internal.StochasticCalculus.untopA_min_top]
    have hset : {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < (⊤ : WithTop ℝ≥0)} = Set.Iic t := by
      ext s
      constructor
      · intro h
        exact h.1
      · intro h
        exact ⟨h, WithTop.coe_lt_top s⟩
    rw [hset]
  · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 htop
    rw [← hc]
    rw [Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
    have hset : {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < (c : WithTop ℝ≥0)} =
        {s : ℝ≥0 | s ≤ t ∧ s < c} := by
      ext s
      exact and_congr_right' WithTop.coe_lt_coe
    rw [hset]
    refine (setIntegral_congr_set ?_).symm
    rw [ae_eq_set]
    constructor
    · have hsub : {s : ℝ≥0 | s ≤ t ∧ s < c} \ Set.Iic (min t c) = ∅ := by
        ext s
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        intro h
        exact h.2 (le_min h.1.1 (le_of_lt h.1.2))
      rw [hsub, measure_empty]
    · refine measure_mono_null ?_ (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton c)
      intro s hs
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_singleton_iff] at hs ⊢
      have hsc : s ≤ c := hs.1.trans (min_le_right _ _)
      have hst : s ≤ t := hs.1.trans (min_le_left _ _)
      have hnc : ¬ s < c := fun hlt => hs.2 ⟨hst, hlt⟩
      exact le_antisymm hsc (le_of_not_gt hnc)

end OccupationClock

section Killed

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- Check of `IsKilledAdditiveFunctional` and of the potential `U_A`: for a bounded, measurable
`f ≥ 0`, the process `A_t = ∫_0^{t ∧ ζ_D} f(X_s) ds` is a continuous additive functional of the
killed motion, and `U_A = G^D f` on `D`. -/
theorem isKilledAdditiveFunctional_integral_and_additivePotential_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f) (hb : ∃ C, ∀ x, f x ≤ C) :
    IsKilledAdditiveFunctional Q D
        (fun t ω ↦ ∫ s in {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω}, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) ∧
      ∀ x ∈ D, additivePotential Q
        (fun t ω ↦ ∫ s in {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω}, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) 0 x =
          greenPotential Q D (volume.withDensity fun y ↦ (f y : ℝ≥0∞)) x := by
  let F : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal
  let G : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun t ω ↦ ∫ s in {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω},
      (f (ω.1 s) : ℝ) ∂lebesgueNNReal
  have hb' := hb
  obtain ⟨C, hC⟩ := hb'
  have hF : IsContinuousPathAdditiveFunctional Q F :=
    (Kallenberg.revuzMeasure_integral_eq_withDensity hQ hf hb).1
  have hcont : ∀ ω : ContinuousPath (EuclideanSpace ℝ (Fin d)),
      Continuous fun t : ℝ≥0 ↦ F t ω := by
    intro ω
    exact Kallenberg.Internal.LocalTime.pathMeasure_setIntegral_continuous
      (hf.comp ω.2.measurable) ⟨C, fun s ↦ hC (ω.1 s)⟩
  have hleft : Kallenberg.Internal.LocalTime.leftVersion F = F := by
    funext t ω
    exact Kallenberg.Internal.LocalTime.leftVersion_eq_of_continuous (hcont ω) t
  have hcut := Kallenberg.Internal.PotentialTheory.StoppedClock.cutPath (V := D) hQ hD hF
  have hcutFull : IsKilledAdditiveFunctional Q D (stoppedProcess F (domainExitTime D)) := by
    simpa only [hleft] using hcut.1
  have hstopped : stoppedProcess F (domainExitTime D) = G :=
    OccupationClock.stopped_integral (f := f) D
  have hkilled : IsKilledAdditiveFunctional Q D G := by
    rw [← hstopped]
    exact hcutFull
  refine ⟨hkilled, fun x hx => ?_⟩
  rw [Kallenberg.Internal.PotentialTheory.StoppedClock.total hQ hD hkilled hx]
  let φ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0 → ℝ≥0∞ :=
    fun ω s ↦ (f (ω.1 s) : ℝ≥0∞)
  let B : ContinuousPath (EuclideanSpace ℝ (Fin d)) → Set ℝ≥0 :=
    fun ω ↦ {s : ℝ≥0 | (s : WithTop ℝ≥0) < domainExitTime D ω}
  have hterm_ae : (fun ω ↦ terminalValue G ω) =ᵐ[Q x]
      (fun ω ↦ ∫⁻ s in B ω, φ ω s ∂lebesgueNNReal) := by
    filter_upwards [hkilled.ae_monotone ⟨x, hx⟩] with ω hmono
    have hy : Measurable fun s : ℝ≥0 ↦ f (ω.1 s) := hf.comp ω.2.measurable
    have hφ : Measurable (φ ω) := measurable_coe_nnreal_ennreal.comp hy
    have hBmeas : MeasurableSet (B ω) :=
      measurableSet_lt WithTop.measurable_coe measurable_const
    have hGmono : Monotone fun t : ℝ≥0 ↦ ENNReal.ofReal (G t ω) :=
      fun s t hst ↦ ENNReal.ofReal_le_ofReal (hmono hst)
    have hiSup_t : (⨆ t : ℝ≥0, ENNReal.ofReal (G t ω)) =
        ⨆ n : ℕ, ENNReal.ofReal (G (n : ℝ≥0) ω) :=
      OccupationClock.iSup_nnreal_eq_iSup_nat hGmono
    let A : ℕ → Set ℝ≥0 := fun n => Set.Iic (n : ℝ≥0) ∩ B ω
    let Fn : ℕ → ℝ≥0 → ℝ≥0∞ := fun n => (A n).indicator (φ ω)
    have hAmeas : ∀ n : ℕ, MeasurableSet (A n) := fun n =>
      measurableSet_Iic.inter hBmeas
    have hFn : ∀ n : ℕ, Measurable (Fn n) := fun n =>
      hφ.indicator (hAmeas n)
    have hFnmono : Monotone Fn := by
      intro m n hmn s
      by_cases hs : s ∈ A m
      · have hs' : s ∈ A n := ⟨hs.1.trans (Nat.cast_le.2 hmn), hs.2⟩
        simp only [Fn, Set.indicator_of_mem hs, Set.indicator_of_mem hs']
        exact le_rfl
      · simp only [Fn, Set.indicator_of_notMem hs]
        exact zero_le
    have hGn : ∀ n : ℕ, ENNReal.ofReal (G (n : ℝ≥0) ω) = ∫⁻ s, Fn n s ∂lebesgueNNReal := by
      intro n
      have hC' : ∀ s : ℝ≥0, f (ω.1 s) ≤ C := fun s ↦ hC (ω.1 s)
      have hintIic : IntegrableOn (fun s : ℝ≥0 ↦ (f (ω.1 s) : ℝ)) (Set.Iic (n : ℝ≥0)) lebesgueNNReal :=
        OccupationClock.integrableOn_Iic_of_bounded_nnreal hy hC' (n : ℝ≥0)
      have hintA : IntegrableOn (fun s : ℝ≥0 ↦ (f (ω.1 s) : ℝ)) (A n) lebesgueNNReal :=
        hintIic.mono_set Set.inter_subset_left
      have h1 : ENNReal.ofReal (G (n : ℝ≥0) ω) =
          ∫⁻ s in A n, ENNReal.ofReal ((f (ω.1 s) : ℝ)) ∂lebesgueNNReal := by
        change ENNReal.ofReal (∫ s in A n, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) = _
        exact ofReal_integral_eq_lintegral_ofReal hintA (ae_of_all _ fun s ↦ NNReal.coe_nonneg _)
      have h2 : (∫⁻ s in A n, ENNReal.ofReal ((f (ω.1 s) : ℝ)) ∂lebesgueNNReal) =
          ∫⁻ s in A n, φ ω s ∂lebesgueNNReal := by
        refine setLIntegral_congr_fun (hAmeas n) fun s _ => ?_
        exact ENNReal.ofReal_coe_nnreal
      have h3 : (∫⁻ s in A n, φ ω s ∂lebesgueNNReal) =
          ∫⁻ s, Fn n s ∂lebesgueNNReal :=
        (lintegral_indicator (hAmeas n) (φ ω)).symm
      exact h1.trans (h2.trans h3)
    have hFiSup : ∀ s : ℝ≥0, (⨆ n : ℕ, Fn n s) = (B ω).indicator (φ ω) s := by
      intro s
      by_cases hs : s ∈ B ω
      · rw [Set.indicator_of_mem hs]
        apply le_antisymm
        · refine iSup_le fun n => ?_
          dsimp only [Fn]
          by_cases hsn : s ∈ A n
          · rw [Set.indicator_of_mem hsn]
          · rw [Set.indicator_of_notMem hsn]
            exact zero_le
        · obtain ⟨n, hn⟩ := exists_nat_ge s
          have hsn : s ∈ A n := ⟨hn, hs⟩
          have hFnval : Fn n s = φ ω s := by
            dsimp only [Fn]
            exact Set.indicator_of_mem hsn (φ ω)
          rw [← hFnval]
          exact le_iSup (fun m : ℕ => Fn m s) n
      · rw [Set.indicator_of_notMem hs]
        refine le_antisymm ?_ zero_le
        refine iSup_le fun n => ?_
        have hsn : s ∉ A n := fun h => hs h.2
        dsimp only [Fn]
        rw [Set.indicator_of_notMem hsn]
    rw [terminalValue, hiSup_t]
    calc (⨆ n : ℕ, ENNReal.ofReal (G (n : ℝ≥0) ω))
        = ⨆ n : ℕ, ∫⁻ s, Fn n s ∂lebesgueNNReal := iSup_congr hGn
      _ = ∫⁻ s, ⨆ n : ℕ, Fn n s ∂lebesgueNNReal := (lintegral_iSup hFn hFnmono).symm
      _ = ∫⁻ s, (B ω).indicator (φ ω) s ∂lebesgueNNReal := lintegral_congr hFiSup
      _ = ∫⁻ s in B ω, φ ω s ∂lebesgueNNReal := lintegral_indicator hBmeas (φ ω)
  have hterm_lin : ∫⁻ ω, terminalValue G ω ∂Q x =
      ∫⁻ ω, ∫⁻ s in B ω, φ ω s ∂lebesgueNNReal ∂Q x :=
    lintegral_congr_ae hterm_ae
  have hf' : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ (f y : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp hf
  have hgreen := Kallenberg.lintegral_lintegral_lt_domainExitTime_eq_greenPotential hQ hD hf' hx
  exact hterm_lin.trans (hgreen.2.trans hgreen.1.symm).symm

end Killed

end Kallenberg.Internal.PotentialTheory
