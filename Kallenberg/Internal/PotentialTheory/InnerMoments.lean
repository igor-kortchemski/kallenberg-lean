/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.CommonClock
public import Kallenberg.Internal.PotentialTheory.GreenExhaustion
public import Kallenberg.Internal.PotentialTheory.GreenFiniteness
public import Kallenberg.Internal.PotentialTheory.GreenRestart
public import Kallenberg.Internal.PotentialTheory.LiveSampling
public import Kallenberg.Internal.PotentialTheory.StoppedClock
import Kallenberg.Internal.BrownianCalculus.Base
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.PotentialTheory.UniformSphereExit
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results: All inner moments of a bounded domain clock

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`.

For a bounded open set `D`, the clock that compensates `G^D ν (X)` has at the exit from every open
set `V ⊆ D` the mean `G^V ν`. This is first proved for the open sets with closure in `D` and
`ν`-null frontier, by optional sampling strictly before the exit from `D`, and then for all `V` by
exhaustion. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.InnerMoments

/-- For a nondecreasing path stopped at a finite time, the terminal value is the value at that time.
-/
private lemma terminalValue_stoppedProcess_of_lt_top {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : Monotone fun t ↦ A t ω)
    (hτ : τ ω < ⊤) : terminalValue (stoppedProcess A τ) ω = ENNReal.ofReal (A ((τ ω).untopD 0) ω) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hτ.ne
  have hstop (t : ℝ≥0) : stoppedProcess A τ t ω = A (min t r) ω := by
    simp only [stoppedProcess, ← hr, Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
  rw [← hr, WithTop.untopD_coe]
  refine le_antisymm (iSup_le fun t ↦ ?_) ?_
  · rw [hstop]
    exact ENNReal.ofReal_le_ofReal (h (min_le_right t r))
  · have h1 := le_iSup (fun t ↦ ENNReal.ofReal (stoppedProcess A τ t ω)) r
    simp only [hstop, min_self] at h1
    simpa only [terminalValue, hstop] using h1

section

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
  {D : Set (EuclideanSpace ℝ (Fin d))} {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}

/-- The moment identity at the exit from an open set with closure in `D` and `ν`-null frontier. -/
private lemma lintegral_exit_of_closure_subset [NeZero d] (hQ : IsBrownianFamily Q) (hν : HasBoundedGreenPotentials Q ν) (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (hA : IsKilledAdditiveFunctional Q D A) {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W)
    (hWD : closure W ⊆ D) (hn : ν (frontier W) = 0) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ W)
    (hM : IsContinuousLocalMartingaleBefore (Filtration.pathRightCont Continuous) (Q x) (domainExitTime D)
      fun t ω ↦ valueInDomain D (greenPotential Q D ν) t ω + A t ω) :
    ∫⁻ ω, terminalValue (stoppedProcess A (domainExitTime W)) ω ∂Q x = greenPotential Q W ν x := by
  have hνloc : IsLocallyFiniteMeasure ν := GreenFiniteness.finite hQ hν
  have hνσ : SigmaFinite ν := MeasureTheory.sigmaFinite_of_locallyFinite
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hprob : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
  have hrc : (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).IsRightContinuous := by
    unfold Filtration.pathRightCont
    infer_instance
  have hxD : x ∈ D := hWD (subset_closure hx)
  obtain ⟨C, hC⟩ := hν D hD hb
  set u := greenPotential Q D ν with hu
  have hufin {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) : u y ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hC y hy)
  have hval0 (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : 0 ≤ valueInDomain D u t ω := ENNReal.toReal_nonneg
  have hvalC (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : valueInDomain D u t ω ≤ C := by
    refine ENNReal.toReal_le_of_le_ofReal C.2 ?_
    rw [ENNReal.ofReal_coe_nnreal]
    exact Set.indicator_le' (fun y hy ↦ hC y hy) (fun _ _ ↦ zero_le) _
  -- the exit from `W` is finite and strictly before the exit from `D`
  obtain ⟨r, hr, hWr⟩ := (hb.subset (subset_closure.trans hWD)).subset_ball_lt 0 x
  have hfin : ∀ᵐ ω ∂Q x, domainExitTime W ω < ⊤ := by
    filter_upwards [ae_domainExitTime_ball_lt_top hQ x hr] with ω hω
    exact (domainExitTime_le_of_subset hWr ω).trans_lt hω
  have hlt : ∀ᵐ ω ∂Q x, domainExitTime W ω < domainExitTime D ω := by
    filter_upwards [hfin, hT.ae_eval_zero x] with ω hω h0
    have h0W : ω.1 0 ∈ W := h0 ▸ hx
    have hfr := domainExitTime_mem_frontier_of_mem hW h0W hω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hω.ne
    rw [← hs, WithTop.untopD_coe] at hfr
    rw [← hs, lt_domainExitTime_iff hD (hWD (subset_closure h0W))]
    intro v hv
    rcases hv.eq_or_lt with rfl | hv
    · exact hWD (frontier_subset_closure hfr)
    · exact hWD (subset_closure ((lt_domainExitTime_iff hW h0W v).1 (hs ▸ WithTop.coe_lt_coe.2 hv) v le_rfl))
  -- the initial value
  have hM0 : ∀ᵐ ω ∂Q x, valueInDomain D u 0 ω + A 0 ω = (u x).toReal := by
    filter_upwards [hT.ae_eval_zero x, hA.ae_zero ⟨x, hxD⟩] with ω h0 hA0
    rw [hA0, add_zero, valueInDomain, h0, Set.indicator_of_mem hxD]
  -- the terminal value of `A` is integrable
  have hmono : ∀ᵐ ω ∂Q x, Monotone fun t ↦ A t ω := hA.ae_monotone ⟨x, hxD⟩
  have hzero : ∀ᵐ ω ∂Q x, A 0 ω = 0 := hA.ae_zero ⟨x, hxD⟩
  have htot : ∫⁻ ω, terminalValue A ω ∂Q x ≠ ∞ := by
    have h := LiveSampling.bound hQ hD hA hxD hM hM0 (ae_of_all _ fun ω t _ ↦ le_add_of_nonneg_left (hval0 t ω))
    rw [StoppedClock.total hQ hD hA hxD] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hAm (t : ℝ≥0) : Measurable (A t) := (hA.adapted t).mono (Filtration.le _ t) le_rfl
  have htm : AEMeasurable (terminalValue A) (Q x) := by
    refine (Measurable.iSup fun n : ℕ ↦ (hAm (n : ℝ≥0)).ennreal_ofReal).aemeasurable.congr ?_
    filter_upwards [hmono] with ω hω
    simpa only [terminalValue] using (Kallenberg.Internal.BrownianCalculus.terminalValue_eq_iSup_nat_of_monotone
      (A := fun t (_ : Unit) => A t ω) (fun _ => hω) ()).symm
  have hg : Integrable (fun ω ↦ (C : ℝ) + (terminalValue A ω).toReal) (Q x) :=
    (integrable_const _).add (integrable_toReal_of_lintegral_ne_top htm htot)
  -- optional sampling at the exit from `W`
  obtain ⟨hint, hsam⟩ := LiveSampling.sample hM hM0 (isStoppingTime_domainExitTime hW) hlt hg (by
    filter_upwards [hmono, hzero, ae_lt_top' htm htot] with ω h1 h2 h3 t _
    have h4 : 0 ≤ A t ω := h2 ▸ h1 (zero_le : 0 ≤ t)
    rw [abs_of_nonneg (add_nonneg (hval0 t ω) h4)]
    refine add_le_add (hvalC t ω) ?_
    rw [← ENNReal.toReal_ofReal h4]
    exact ENNReal.toReal_mono h3.ne (le_iSup (fun t ↦ ENNReal.ofReal (A t ω)) t))
  have hsum : u x = ∫⁻ ω, u (ω.1 ((domainExitTime W ω).untopD 0)) ∂Q x +
      ∫⁻ ω, terminalValue (stoppedProcess A (domainExitTime W)) ω ∂Q x := by
    have hum : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ u (ω.1 ((domainExitTime W ω).untopD 0)) :=
      (measurable_greenPotential hQ hD ν).comp (Internal.LocalTime.measurable_continuousPath_eval_time ((measurable_domainExitTime hW).untopD 0))
    rw [← lintegral_add_left hum, ← ENNReal.ofReal_toReal (hufin hxD), ← hsam, ofReal_integral_eq_lintegral_ofReal hint]
    · refine lintegral_congr_ae ?_
      filter_upwards [hfin, hmono, hzero, hT.ae_eval_zero x] with ω h1 h2 h3 h0
      have h4 : ω.1 ((domainExitTime W ω).untopD 0) ∈ D :=
        hWD (frontier_subset_closure (domainExitTime_mem_frontier_of_mem hW (h0 ▸ hx) h1))
      rw [terminalValue_stoppedProcess_of_lt_top h2 h1, ENNReal.ofReal_add (hval0 _ ω) (h3 ▸ h2 zero_le), valueInDomain,
        Set.indicator_of_mem h4, ENNReal.ofReal_toReal (hufin h4)]
    · filter_upwards [hmono, hzero] with ω h2 h3
      exact add_nonneg (hval0 _ ω) (h3 ▸ h2 zero_le)
  -- comparison with the restart identity
  have hres := GreenRestart.restart hQ hD hν hW hWD hn hx hfin
  rw [← hu] at hres
  have hne : ∫⁻ ω, u (ω.1 ((domainExitTime W ω).untopD 0)) ∂Q x ≠ ∞ :=
    ne_top_of_le_ne_top (hufin hxD) (hsum ▸ le_self_add)
  rw [hsum, add_comm] at hres
  exact (ENNReal.add_left_inj hne).1 hres

/-- The moment identity at the exit from an arbitrary open subset of `D`, by exhaustion. -/
private lemma lintegral_exit [NeZero d] (hQ : IsBrownianFamily Q) (hν : HasBoundedGreenPotentials Q ν) (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (hA : IsKilledAdditiveFunctional Q D A) {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V) (hVD : V ⊆ D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ V)
    (hM : IsContinuousLocalMartingaleBefore (Filtration.pathRightCont Continuous) (Q x) (domainExitTime D)
      fun t ω ↦ valueInDomain D (greenPotential Q D ν) t ω + A t ω) :
    ∫⁻ ω, terminalValue (stoppedProcess A (domainExitTime V)) ω ∂Q x = greenPotential Q V ν x := by
  obtain ⟨W, hWm, hWu, hW⟩ := GreenRestart.exists_monotone_exhaustion hQ hν hV
  obtain ⟨N, hN⟩ := Set.mem_iUnion.1 (hWu ▸ hx : x ∈ ⋃ n, W n)
  -- drop the first sets, which need not contain `x`
  have hm : Monotone fun n ↦ W (n + N) := fun m n hmn ↦ hWm (Nat.add_le_add_right hmn N)
  have hun : (⋃ n, W (n + N)) = V := (hWm.iUnion_nat_add N).trans hWu
  have hxn (n : ℕ) : x ∈ W (n + N) := hWm (Nat.le_add_left N n) hN
  have h1 := StoppedClock.limitStops (P := Q x) (A := A) (σ := fun n ↦ domainExitTime (W (n + N))) (ζ := domainExitTime V)
    (fun t ↦ (hA.adapted t).mono (Filtration.le _ t) le_rfl) (hA.ae_continuous ⟨x, hVD hx⟩)
    (fun n ↦ measurable_domainExitTime (hW (n + N)).1) (ae_of_all _ fun ω m n hmn ↦ domainExitTime_le_of_subset (hm hmn) ω) (by
      filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω h0
      rw [← domainExitTime_eq_iSup_of_increasing hV (fun n ↦ (hW (n + N)).1) (fun n ↦ hm n.le_succ) hun (h0 ▸ hx)]
      exact tendsto_atTop_iSup fun m n hmn ↦ domainExitTime_le_of_subset (hm hmn) ω)
  have h2 := GreenExhaustion.exhaust hQ hV (fun n ↦ (hW (n + N)).1) hm hun ν hx
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  exact (lintegral_exit_of_closure_subset hQ hν hD hb hA (hW (n + N)).1 ((hW (n + N)).2.1.trans hVD) (hW (n + N)).2.2 (hxn n) hM).symm

end

/-- Let `ν` have bounded Green potentials and let `D` be a bounded open set. There is a continuous
additive functional `A` of Brownian motion killed at the exit from `D` such that
`E_x A_{ζ_V} = G^V ν(x)` for every open set `V ⊆ D`, in particular for `V = D`, and every `x ∈ V`.
-/
theorem exists_isKilledAdditiveFunctional_lintegral_eq_greenPotential {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} (hQ : IsBrownianFamily Q)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : HasBoundedGreenPotentials Q ν) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) :
    ∃ A, IsKilledAdditiveFunctional Q D A ∧ ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → V ⊆ D → ∀ x ∈ V,
      (∫⁻ ω, terminalValue (stoppedProcess A (domainExitTime V)) ω ∂Q x) = greenPotential Q V ν x := by
  rcases eq_or_ne d 0 with hd | hd
  · have hν0 : ν = 0 := GreenFiniteness.zero hQ hν hd
    refine ⟨fun _ _ ↦ 0, ⟨fun _ ↦ measurable_const, fun _ ↦ ae_of_all _ fun _ ↦ rfl, fun _ ↦ ae_of_all _ fun _ ↦ monotone_const,
      fun _ ↦ ae_of_all _ fun _ ↦ continuous_const, fun _ ↦ ae_of_all _ fun _ _ _ _ _ ↦ rfl,
      fun _ _ ↦ ae_of_all _ fun _ _ _ ↦ (add_zero 0).symm⟩, fun V _ _ x _ ↦ ?_⟩
    simp [hν0, greenPotential, terminalValue, stoppedProcess]
  · have : NeZero d := ⟨hd⟩
    have hνloc : IsLocallyFiniteMeasure ν := GreenFiniteness.finite hQ hν
    have hνσ : SigmaFinite ν := MeasureTheory.sigmaFinite_of_locallyFinite
    obtain ⟨C, hC⟩ := hν D hD hb
    obtain ⟨A, hA, hM, -⟩ := exists_isKilledAdditiveFunctional_isContinuousLocalMartingaleBefore hQ hD
      (isExcessiveOn_greenPotential hQ hD ν) fun x hx ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hC x hx)
    exact ⟨A, hA, fun V hV hVD x hx ↦ lintegral_exit hQ hν hD hb hA hV hVD hx (hM x (hVD hx))⟩

end Kallenberg.Internal.PotentialTheory.InnerMoments
