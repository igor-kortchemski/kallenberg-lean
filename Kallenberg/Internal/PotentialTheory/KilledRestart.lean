/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.RestartDrift
public import Kallenberg.Internal.PotentialTheory.ContinuousDrift
public import Kallenberg.Internal.PotentialTheory.BoundedStops
public import Kallenberg.Internal.PotentialTheory.ShiftFields
public import Kallenberg.Internal.PotentialTheory.DomainValues
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws

/-! # Auxiliary results: Gating by survival at the shift

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExcessiveFunctionals`.

The shifted local martingale identity on the killed motion: after a shift `h > 0`, the process
`t ↦ f(X_{t + h}) + A_t ∘ θ_h` is a continuous local martingale on `[h, ζ_D)` under every initial
law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

section Killed

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} {D : Set (EuclideanSpace ℝ (Fin d))}

open MeasureTheory ProbabilityTheory Kallenberg.Internal.StochasticCalculus

/-- On the event `{h < ζ_D}`, subtracting `h` from the exit time `ζ_D` gives the exit time of the
shifted path. -/
private lemma killedRestart_sub_eq_shift_of_lt (hD : IsOpen D) {h : ℝ≥0}
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))} (hlt : (h : WithTop ℝ≥0) < domainExitTime D ω) :
    domainExitTime D ω - (h : WithTop ℝ≥0) = domainExitTime D (ContinuousPath.shift h ω) := by
  have hterm := (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift h ω hlt
  exact (WithTop.addLECancellable_coe (h : ℝ≥0)).tsub_eq_of_eq_add_rev hterm

/-- [kallenberg2021], after Lemma 34.30: under the same hypotheses, `M_t = f(X_t) + A_{t - h} ∘ θ_h`
is a continuous local martingale on `[h, ζ_D)` under `P_μ`. The time is counted from `h`: the
process is `t ↦ M_{t + h}`, the filtration `t ↦ 𝓕_{t + h}`, and the lifetime `ζ_D - h`, which is `0`
where `ζ_D ≤ h`. This is the statement for the killed motion. -/
theorem isContinuousLocalMartingaleBefore_shift (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : IsExcessiveOn Q f D) (hfin : ∀ x ∈ D, f x ≠ ∞) {m : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure m]
    (hm : m ≪ volume.restrict D) (hm' : volume.restrict D ≪ m) {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsCompensatorBefore (Filtration.pathRightCont Continuous) (m.bind Q) (domainExitTime D) (fun t ω ↦ -valueInDomain D f t ω) A)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {h : ℝ≥0} (hh : 0 < h) :
    IsContinuousLocalMartingaleBefore ((Filtration.pathRightCont Continuous).reindex (fun t ↦ t + h) (monotone_id.add_const h)) (μ.bind Q)
      (fun ω ↦ domainExitTime D ω - (h : WithTop ℝ≥0)) fun t ω ↦ valueInDomain D f (t + h) ω + A t (ContinuousPath.shift h ω) := by
  classical
  let 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous
  let 𝓕h := 𝓕.reindex (fun t ↦ t + h) (monotone_id.add_const h)
  let P : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) := μ.bind Q
  let ζshift : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    fun ω ↦ domainExitTime D (ContinuousPath.shift h ω)
  let ζh : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    fun ω ↦ domainExitTime D ω - (h : WithTop ℝ≥0)
  have hMarkov : IsMarkovKernel Q :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have killedRestartPprob : IsProbabilityMeasure P := by
    constructor
    rw [show P = μ.bind Q from rfl, Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    simp
  have killedRestartHrc : 𝓕h.IsRightContinuous := ShiftFields.isRightContinuous_shiftedPathFiltration h
  -- The compensator statement after the shift.
  have hComp : IsCompensatorBefore 𝓕h P ζshift
      (fun t ω ↦ -valueInDomain D f t (ContinuousPath.shift h ω))
      (fun t ω ↦ A t (ContinuousPath.shift h ω)) :=
    isCompensatorBefore_shift hQ hD hf hfin hm hm' hA μ hh
  have hY'_adapted : Adapted 𝓕h (fun t ω ↦ -valueInDomain D f t (ContinuousPath.shift h ω)) := by
    intro t
    exact (((adapted_valueInDomain_and_eq hD hf.measurable).1 t).comp (ShiftFields.measurable_shift_pathRightCont h t)).neg
  have hY'_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ -valueInDomain D f t (ContinuousPath.shift h ω))
      {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζshift ω} :=
    RestartDrift.shiftedContinuous hQ hD hf hfin μ hh
  have hIf := (isCompensatorBefore_iff_of_ae_continuousOn (𝓕 := 𝓕h) (P := P) (ζ := ζshift)
      (Y := fun t ω ↦ -valueInDomain D f t (ContinuousPath.shift h ω))
      (A := fun t ω ↦ A t (ContinuousPath.shift h ω)) hY'_adapted hY'_cont).1 hComp
  -- Negate the continuous local martingale on `[0, ζshift)`.
  have hMneg : IsContinuousLocalMartingaleBefore 𝓕h P ζshift
      (fun t ω ↦ valueInDomain D f (t + h) ω + A t (ContinuousPath.shift h ω)) := by
    obtain ⟨Nw, σ, hσ, hNloc, hMN⟩ := hIf.2
    refine ⟨fun t ω ↦ -Nw t ω, σ, hσ, ?_, ?_⟩
    · intro n
      refine ⟨?_, ?_⟩
      · exact IsLocalMartingale.neg (hNloc n).toIsLocalMartingale
      · filter_upwards [(hNloc n).continuous] with ω hω
        exact hω.neg
    · filter_upwards [hMN] with ω hω t ht
      have hval : valueInDomain D f (t + h) ω = valueInDomain D f t (ContinuousPath.shift h ω) := rfl
      have h := hω t ht
      rw [hval, ← h]
      ring
  -- Gate the witness and the announcers by the initial event `{h < ζ_D}`.
  obtain ⟨Nw, σ, hσ, hNloc, hMN⟩ := hMneg
  let G : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | (h : WithTop ℝ≥0) < domainExitTime D ω}
  let τ : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    fun n ω ↦ if ω ∈ G then σ n ω else 0
  let Nw' : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun t ω ↦ if ω ∈ G then Nw t ω else 0
  have hG_meas : MeasurableSet[𝓕 h] G := by
    have hst : IsStoppingTime 𝓕 (domainExitTime D) := isStoppingTime_domainExitTime hD
    have hle : MeasurableSet[𝓕 h] {ω | domainExitTime D ω ≤ (h : WithTop ℝ≥0)} := hst h
    have hgoal : G = {ω | domainExitTime D ω ≤ (h : WithTop ℝ≥0)}ᶜ := by
      ext ω
      simp only [G, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [hgoal]
    exact hle.compl
  have hG0 : MeasurableSet[𝓕h 0] G := by
    change MeasurableSet[𝓕 (0 + h)] G
    rw [zero_add]
    exact hG_meas
  have hτ_ann : IsAnnouncedBy 𝓕h P ζh τ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n s
      change MeasurableSet[𝓕 (s + h)] {ω | τ n ω ≤ (s : WithTop ℝ≥0)}
      have hset : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | τ n ω ≤ (s : WithTop ℝ≥0)} =
          Gᶜ ∪ (G ∩ {η | σ n η ≤ (s : WithTop ℝ≥0)}) := by
        ext ω
        by_cases hω : ω ∈ G
        · simp [τ, hω]
        · simp [τ, hω]
          exact WithTop.coe_nonneg.2 zero_le
      rw [hset]
      have hG_meas_s : MeasurableSet[𝓕 (s + h)] G := 𝓕.mono le_add_self _ hG_meas
      have hshift_meas :
          MeasurableSet[𝓕 (s + h)] {η : ContinuousPath (EuclideanSpace ℝ (Fin d)) | σ n η ≤ (s : WithTop ℝ≥0)} :=
        hσ.isStoppingTime n s
      exact hG_meas_s.compl.union (hG_meas_s.inter hshift_meas)
    · filter_upwards [hσ.mono] with ω hω m n hmn
      change τ m ω ≤ τ n ω
      by_cases hG : ω ∈ G
      · simp [τ, hG, hω hmn]
      · simp [τ, hG]
    · filter_upwards [hσ.tendsto] with ω hω
      by_cases hG : ω ∈ G
      · have hζ : ζh ω = ζshift ω := killedRestart_sub_eq_shift_of_lt hD hG
        have hτeq : (fun n ↦ τ n ω) = fun n ↦ σ n ω := by
          funext k; simp [τ, hG]
        rw [hτeq, hζ]
        exact hω
      · have hle : domainExitTime D ω ≤ (h : WithTop ℝ≥0) := le_of_not_gt hG
        have hζ : ζh ω = 0 := tsub_eq_zero_of_le hle
        have hτeq : (fun n ↦ τ n ω) = fun _ ↦ 0 := by
          funext k; simp [τ, hG]
        rw [hτeq, hζ]
        exact tendsto_const_nhds
    · filter_upwards [hσ.lt] with ω hω hpos n
      have hG : ω ∈ G := by
        by_contra hnotG
        have hle : domainExitTime D ω ≤ (h : WithTop ℝ≥0) := le_of_not_gt hnotG
        have hζ : ζh ω = 0 := tsub_eq_zero_of_le hle
        rw [hζ] at hpos
        exact lt_irrefl _ hpos
      have hζ : ζh ω = ζshift ω := killedRestart_sub_eq_shift_of_lt hD hG
      have hpos' : 0 < ζshift ω := by rwa [hζ] at hpos
      have hlt := hω hpos' n
      have hτ : τ n ω = σ n ω := by simp [τ, hG]
      rw [hτ, hζ]
      exact hlt
  have hstop_eq (n : ℕ) (t : ℝ≥0) :
      stoppedProcess Nw' (τ n) t = fun ω ↦
        (G.indicator fun ω ↦ stoppedProcess Nw (σ n) t ω) ω := by
    funext ω
    by_cases hω : ω ∈ G
    · have hτ : τ n ω = σ n ω := by simp [τ, hω]
      have hN : ∀ s : ℝ≥0, Nw' s ω = Nw s ω := fun s ↦ by simp [Nw', hω]
      simp only [stoppedProcess, hτ, hN, Set.indicator_of_mem hω]
    · have hτ : τ n ω = 0 := by simp [τ, hω]
      simp only [stoppedProcess, hτ, Set.indicator_of_notMem hω, Nw']
      simp [hω]
  have hNloc' (n : ℕ) : IsContinuousLocalMartingale 𝓕h P (stoppedProcess Nw' (τ n)) := by
    let M : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := stoppedProcess Nw (σ n)
    have hM : IsContinuousLocalMartingale 𝓕h P M := hNloc n
    have hfun : stoppedProcess Nw' (τ n) = fun t ω ↦ (G.indicator fun ω ↦ M t ω) ω := by
      funext t
      exact hstop_eq n t
    have hξ : Measurable[𝓕h 0] (G.indicator fun _ : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ (1 : ℝ)) :=
      Measurable.indicator measurable_const hG0
    have hLM0 := IsLocalMartingale.mul_initial hM.toIsLocalMartingale hξ
    have hLM : IsLocalMartingale 𝓕h P (stoppedProcess Nw' (τ n)) := by
      rw [hfun]
      convert hLM0 using 1
      funext t ω
      by_cases hω : ω ∈ G <;> simp [hω]
    have hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess Nw' (τ n) t ω := by
      filter_upwards [hM.continuous] with ω hω
      rw [hfun]
      by_cases hG : ω ∈ G
      · have heq : (fun t ↦ (G.indicator fun ω ↦ M t ω) ω) = fun t ↦ M t ω := by
          funext t; simp [hG]
        rw [heq]; exact hω
      · have heq : (fun t ↦ (G.indicator fun ω ↦ M t ω) ω) = fun _ ↦ (0 : ℝ) := by
          funext t; simp [hG]
        rw [heq]; exact continuous_const
    exact ⟨hLM, hcont⟩
  have hMN' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζh ω →
      (fun t ω ↦ valueInDomain D f (t + h) ω + A t (ContinuousPath.shift h ω)) t ω = Nw' t ω := by
    filter_upwards [hMN] with ω hω t ht
    have hG : ω ∈ G := by
      by_contra hnotG
      have hle : domainExitTime D ω ≤ (h : WithTop ℝ≥0) := le_of_not_gt hnotG
      have hζ : ζh ω = 0 := tsub_eq_zero_of_le hle
      rw [hζ] at ht
      exact (not_lt_of_ge (WithTop.coe_nonneg.2 zero_le)) ht
    have hζ : ζh ω = ζshift ω := killedRestart_sub_eq_shift_of_lt hD hG
    rw [hζ] at ht
    rw [hω t ht]
    simp [Nw', hG]
  exact ⟨Nw', τ, hτ_ann, hNloc', hMN'⟩

end Killed

end Kallenberg.Internal.PotentialTheory
