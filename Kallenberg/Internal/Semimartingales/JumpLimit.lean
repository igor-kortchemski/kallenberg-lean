/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsTangential
public import Kallenberg.Internal.Semimartingales.EnergyStops
public import Kallenberg.Internal.Semimartingales.ShellBracket
public import Kallenberg.Internal.Semimartingales.PastFields
public import Kallenberg.Internal.Semimartingales.ContinuousMartingalePart
-- `import all` for the private `aemeasurable_totalSup_sub`, `exists_isL2BoundedMartingale_tendsto`, `largeJumps`
import all Kallenberg.Internal.Semimartingales.ContinuousMartingalePart
-- `import all` for the private `bandFn`, `measurable_bandFn`, `isBounded_support_bandFn`, `abs_bandFn_le_one`, `siteMean_apply`
import all Kallenberg.Internal.Semimartingales.DriftJumps
-- `import all` for the private `marksOver_singleton_univ`, `abs_integral_le_of_measure_univ_le_one`
import all Kallenberg.Internal.Semimartingales.ShellBracket
import Kallenberg.Internal.Semimartingales.ShellSums
import Kallenberg.Internal.Semimartingales.AtomLevels
import Kallenberg.Internal.Semimartingales.GluedProcesses
import Kallenberg.Internal.LevyProcesses.JumpIntegrals
import Kallenberg.Internal.LevyProcesses.CadlagPaths
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Kallenberg.Internal.Discounted.PointCompensator

/-! # Auxiliary results: Pure jump martingale limit

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalCharacteristics`.

The compensated sums of the jumps larger than `r` of a marked point process converge in probability
as `r → 0`. The limit is the sum of the large jumps and of a purely discontinuous local
`L²`-martingale, which is glued from the limits along a localizing sequence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales.JumpLimit

open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.Semimartingales Kallenberg.Internal.LevyProcesses
open Kallenberg.Internal.Semimartingales.EnergyStops

variable {d : ℕ}

local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-! ### Coordinates of the small jumps -/

section Shell

/-- The coordinate `i` of the jumps `z` with `r < |z| ≤ 1`. -/
private noncomputable abbrev shell (r : ℝ) (i : Fin d) (z : JumpVector 𝐄) : ℝ := DriftJumps.bandFn d r i z

private lemma measurable_coord (i : Fin d) : Measurable fun z : JumpVector 𝐄 ↦ z.val i :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp JumpVector.measurable_val

private lemma measurable_shell (r : ℝ) (i : Fin d) : Measurable (shell r i) :=
  DriftJumps.measurable_bandFn d r i

private lemma shell_of_mem {r : ℝ} {i : Fin d} {z : JumpVector 𝐄} (h : r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1) : shell r i z = z.val i := by
  simp [shell, DriftJumps.bandFn, h]

private lemma shell_of_not_mem {r : ℝ} {i : Fin d} {z : JumpVector 𝐄} (h : ¬(r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1)) : shell r i z = 0 := by
  simp [shell, DriftJumps.bandFn, h]

private lemma abs_shell_le (r : ℝ) (i : Fin d) (z : JumpVector 𝐄) : |shell r i z| ≤ 1 :=
  DriftJumps.abs_bandFn_le_one d r i z

private lemma isBounded_support_shell {r : ℝ} (hr : 0 < r) (i : Fin d) : Bornology.IsBounded (Function.support (shell r i)) :=
  DriftJumps.isBounded_support_bandFn d hr i

private lemma enorm_sq_le_of_abs_le {x : ℝ} {z : JumpVector 𝐄} (h : |x| ≤ ‖z.val‖) : ‖x‖ₑ ^ 2 ≤ ‖z.val‖ₑ ^ 2 := by
  refine pow_le_pow_left' ?_ 2
  rw [Real.enorm_eq_ofReal_abs, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

private lemma enorm_shell_sq_le (r : ℝ) (i : Fin d) (z : JumpVector 𝐄) :
    ‖shell r i z‖ₑ ^ 2 ≤ if ‖z.val‖ ≤ 1 then ‖z.val‖ₑ ^ 2 else 0 := by
  by_cases h : r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1
  · rw [shell_of_mem h, ite_eq_left h.2]
    exact enorm_sq_le_of_abs_le (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z.val i)
  · rw [shell_of_not_mem h]
    simp

private lemma enorm_shell_sub_sq_le (r r' : ℝ) (i : Fin d) (z : JumpVector 𝐄) :
    ‖shell r i z - shell r' i z‖ₑ ^ 2 ≤ if ‖z.val‖ ≤ max r r' then ‖z.val‖ₑ ^ 2 else 0 := by
  by_cases h : r < ‖z.val‖ ∧ ‖z.val‖ ≤ 1 <;> by_cases h' : r' < ‖z.val‖ ∧ ‖z.val‖ ≤ 1
  · rw [shell_of_mem h, shell_of_mem h', sub_self]
    simp
  · have h1 : ‖z.val‖ ≤ max r r' := le_max_of_le_right (not_lt.1 fun h2 ↦ h' ⟨h2, h.2⟩)
    rw [shell_of_mem h, shell_of_not_mem h', sub_zero, ite_eq_left h1]
    exact enorm_sq_le_of_abs_le (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z.val i)
  · have h1 : ‖z.val‖ ≤ max r r' := le_max_of_le_left (not_lt.1 fun h2 ↦ h ⟨h2, h'.2⟩)
    rw [shell_of_not_mem h, shell_of_mem h', zero_sub, ite_eq_left h1]
    exact enorm_sq_le_of_abs_le ((abs_neg _).trans_le (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z.val i))
  · rw [shell_of_not_mem h, shell_of_not_mem h', sub_self]
    simp

private lemma tendsto_shell (i : Fin d) (z : JumpVector 𝐄) :
    Tendsto (fun n ↦ shell (approxRadius n) i z) atTop (𝓝 (shell 0 i z)) := by
  have h0 : 0 < ‖z.val‖ := norm_pos_iff.2 z.2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_approxRadius.eventually (gt_mem_nhds h0)] with n hn
  by_cases h : ‖z.val‖ ≤ 1
  · rw [shell_of_mem ⟨h0, h⟩, shell_of_mem ⟨hn, h⟩]
  · rw [shell_of_not_mem fun h1 ↦ h h1.2, shell_of_not_mem fun h1 ↦ h h1.2]

private lemma integrableOn_shell {μ : Measure 𝐉} (hμ : μ.IsBoundedlyFinite) {r : ℝ} (hr : 0 < r) (i : Fin d) (t : ℝ≥0) :
    IntegrableOn (fun p : 𝐉 ↦ shell r i p.2) (Set.Ioc 0 t ×ˢ Set.univ) μ := by
  have h1 : IntegrableOn (fun p : 𝐉 ↦ shell r i p.2) (Set.Ioc 0 t ×ˢ Function.support (shell r i)) μ :=
    Measure.integrableOn_of_bounded (M := 1)
      (hμ.measure_lt_top_of_isBounded ((Metric.isBounded_Ioc 0 t).prod (isBounded_support_shell hr i))).ne
      ((measurable_shell r i).comp measurable_snd).aestronglyMeasurable (.of_forall fun p ↦ abs_shell_le r i p.2)
  refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp ↦ ?_
  by_contra h0
  exact hp.2 ⟨hp.1.1, h0⟩

/-- Dominated convergence on a fibre of finite mass. -/
private lemma tendsto_integral_shell {κ : Measure (JumpVector 𝐄)} (hκ : κ Set.univ ≤ 1) (i : Fin d) :
    Tendsto (fun n ↦ ∫ z, shell (approxRadius n) i z ∂κ) atTop (𝓝 (∫ z, shell 0 i z ∂κ)) := by
  have : IsFiniteMeasure κ := ⟨hκ.trans_lt ENNReal.one_lt_top⟩
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ (measurable_shell _ i).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ .of_forall fun z ↦ abs_shell_le _ i z) (.of_forall fun z ↦ tendsto_shell i z)

/-- The coordinates of the mean of the small jumps on a fibre. -/
private lemma siteMean_apply {μ : Measure 𝐉} {t : ℝ≥0} (h : μ ({t} ×ˢ Set.univ) ≤ 1) (i : Fin d) :
    (μ.siteMean t) i = ∫ z, shell 0 i z ∂μ.marksOver {t} := by
  rw [DriftJumps.siteMean_apply (h.trans_lt ENNReal.one_lt_top) i]
  have hs : MeasurableSet {z : JumpVector 𝐄 | ‖z.val‖ ≤ 1} :=
    measurableSet_le JumpVector.measurable_val.norm measurable_const
  rw [← integral_indicator hs]
  congr 1
  funext z
  change (if z ∈ {z : JumpVector 𝐄 | ‖z.val‖ ≤ 1} then z.val i else 0) = shell 0 i z
  by_cases hz : ‖z.val‖ ≤ 1
  · have hpos : 0 < ‖z.val‖ := norm_pos_iff.2 z.2
    simp [shell, DriftJumps.bandFn, hz, hpos]
  · simp [shell, DriftJumps.bandFn, hz]

end Shell

/-! ### The compensated small jumps -/

section Process

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {ξ ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

/-- The coordinate `i` of the compensated sum of the jumps `z` with `r < |z| ≤ 1`. -/
private noncomputable def small (ξ ν : Ω → Measure 𝐉) (r : ℝ) (i : Fin d) (t : ℝ≥0) (ω : Ω) : ℝ :=
  markedIntegral (fun _ _ z ↦ shell r i z) ξ t ω - markedIntegral (fun _ _ z ↦ shell r i z) ν t ω

private lemma small_zero (r : ℝ) (i : Fin d) (ω : Ω) : small ξ ν r i 0 ω = 0 := by
  simp [small, markedIntegral]

/-- The coordinate of an integral of the small jumps. -/
private lemma integral_smallJumps_apply {μ : Measure 𝐉} (hμ : μ.IsBoundedlyFinite) {r : ℝ} (hr : 0 < r) (i : Fin d) (t : ℝ≥0) :
    (∫ p in jumpsAbove 𝐄 r ∩ smallJumps 𝐄 t, p.2.val ∂μ) i = ∫ p in Set.Ioc 0 t ×ˢ Set.univ, shell r i p.2 ∂μ := by
  rw [jumpsAbove_inter_smallJumps]
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (integrableOn_jumpShell_of_isBoundedlyFinite hμ hr t)
  refine h1.symm.trans ?_
  have hm : MeasurableSet {p : 𝐉 | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} :=
    measurable_snd (measurableSet_setOf_lt_norm_and_norm_le_one 𝐄 r)
  have h2 : jumpShell 𝐄 r t = Set.Ioc 0 t ×ˢ Set.univ ∩ {p : 𝐉 | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} := by
    ext p
    simp [jumpShell]
  rw [h2, ← setIntegral_indicator hm]
  congr 1
  funext p
  by_cases hp : r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1 <;>
    simp [shell, DriftJumps.bandFn, Set.indicator, hp]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The coordinates of the compensated sums of the jumps larger than `r`. -/
private lemma compensatedJumpSum_apply (hc : IsCompensatorMeasure 𝓕 P ξ ν) {r : ℝ} (hr : 0 < r) (i : Fin d) (t : ℝ≥0) (ω : Ω) :
    (compensatedJumpSum (ξ ω) (ν ω) (jumpsAbove 𝐄 r) t) i =
      small ξ ν r i t ω + (∫ p in MeasureTheory.largeJumps 𝐄 t, p.2.val ∂ξ ω) i := by
  rw [compensatedJumpSum, PiLp.add_apply, PiLp.sub_apply, integral_smallJumps_apply (hc.source.isBoundedlyFinite ω) hr,
    integral_smallJumps_apply (hc.isMarkedRandomMeasure.isBoundedlyFinite ω) hr]
  rfl

/-- The compensated sums of the small jumps larger than `r`: regularity and jumps. -/
private lemma small_spec (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν) {r : ℝ} (hr : 0 < r) (i : Fin d) :
    IsLocalMartingale 𝓕 P (small ξ ν r i) ∧ HasLocallyFiniteVariation P (small ξ ν r i) ∧
      ∀ᵐ ω ∂P, IsCadlag (fun t ↦ small ξ ν r i t ω) ∧
        ∀ t, pathJump (fun s ↦ small ξ ν r i s ω) t =
          ∫ z, shell r i z ∂(ξ ω).marksOver {t} - ∫ z, shell r i z ∂(ν ω).marksOver {t} := by
  obtain ⟨-, h2, h3, -, h5⟩ := ShellSums.band hf hc (measurable_shell r i) (isBounded_support_shell hr i) (abs_shell_le r i)
  refine ⟨h3.isLocalMartingale, hasLocallyFiniteVariation_sub h2.hasLocallyFiniteVariation
    h3.hasLocallyIntegrableVariation.hasLocallyFiniteVariation, ?_⟩
  filter_upwards [h3.isCadlag, h3.isCadlag_compensator] with ω h6 h7
  refine ⟨h6.fun_sub h7, fun t ↦ ?_⟩
  exact (Internal.LevyProcesses.pathJump_sub_of_isCadlag h6 h7 t).trans (congrArg₂ _ (h5 ξ (by simp) ω t) (h5 ν (by simp) ω t))

/-- The stopped compensated sums of the small jumps are bounded in `L²`. -/
private lemma isL2BoundedMartingale_stopped_small (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    (hp : IsMarkedPointProcess ξ P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hE : ∫⁻ ω, energy (ξ ω) 1 (τ ω) ∂P < ∞)
    {r : ℝ} (hr : 0 < r) (i : Fin d) : IsL2BoundedMartingale 𝓕 P (stoppedProcess (small ξ ν r i) τ) :=
  ((ShellBracket.bracket hf hc hp (measurable_shell r i) (isBounded_support_shell hr i) (abs_shell_le r i)).2.2 τ hτ 1
    (enorm_shell_sq_le r i) hE).1

/-- The mean of the squared maximum of the difference of two compensated sums, stopped at an
optional time. -/
private lemma lintegral_stopped_small_sub_le (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    (hp : IsMarkedPointProcess ξ P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hE : ∫⁻ ω, energy (ξ ω) 1 (τ ω) ∂P < ∞)
    {r r' : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hr' : 0 < r') (hr1' : r' ≤ 1) (i : Fin d) :
    ∫⁻ ω, totalSup (fun t ω ↦ stoppedProcess (small ξ ν r i) τ t ω - stoppedProcess (small ξ ν r' i) τ t ω) ω ^ 2 ∂P ≤
      4 * ∫⁻ ω, energy (ξ ω) r (τ ω) ∂P + 4 * ∫⁻ ω, energy (ξ ω) r' (τ ω) ∂P := by
  have hb : Bornology.IsBounded (Function.support fun z : JumpVector 𝐄 ↦ shell r i z - shell r' i z) :=
    ((isBounded_support_shell hr i).union (isBounded_support_shell hr' i)).subset (Function.support_sub _ _)
  have hb2 (z : JumpVector 𝐄) : |shell r i z - shell r' i z| ≤ 2 := by
    linarith [abs_sub (shell r i z) (shell r' i z), abs_shell_le r i z, abs_shell_le r' i z]
  have hmax : ∫⁻ ω, energy (ξ ω) (max r r') (τ ω) ∂P ≤ ∫⁻ ω, energy (ξ ω) r (τ ω) ∂P + ∫⁻ ω, energy (ξ ω) r' (τ ω) ∂P := by
    rcases le_total r r' with h | h
    · rw [max_eq_right h]
      exact le_add_self
    · rw [max_eq_left h]
      exact le_self_add
  have hfin : ∫⁻ ω, energy (ξ ω) (max r r') (τ ω) ∂P < ∞ :=
    (lintegral_mono fun ω ↦ energy_mono_radius (max_le hr1 hr1') _).trans_lt hE
  have h1 := ((ShellBracket.bracket hf hc hp ((measurable_shell r i).sub (measurable_shell r' i)) hb hb2).2.2 τ hτ (max r r')
    (enorm_shell_sub_sq_le r r' i) hfin).2
  have h2 (μ : Ω → Measure 𝐉) (hμ : ∀ ω, (μ ω).IsBoundedlyFinite) (t : ℝ≥0) (ω : Ω) :
      markedIntegral (fun _ _ z ↦ shell r i z - shell r' i z) μ t ω =
        markedIntegral (fun _ _ z ↦ shell r i z) μ t ω - markedIntegral (fun _ _ z ↦ shell r' i z) μ t ω :=
    integral_sub (integrableOn_shell (hμ ω) hr i t) (integrableOn_shell (hμ ω) hr' i t)
  rw [← mul_add]
  refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) (h1.trans (mul_le_mul_right hmax 4))
  congr 1
  refine iSup_congr fun t ↦ congrArg _ ?_
  simp only [stoppedProcess, small, Pi.sub_apply]
  rw [h2 ξ hc.source.isBoundedlyFinite, h2 ν hc.isMarkedRandomMeasure.isBoundedlyFinite]
  ring

/-- The triangle inequality for the squared maxima of differences. -/
private lemma totalSup_sub_sq_le (X Y Z : ℝ≥0 → Ω → ℝ) (ω : Ω) : totalSup (fun t ω ↦ X t ω - Z t ω) ω ^ 2 ≤
    2 * totalSup (fun t ω ↦ X t ω - Y t ω) ω ^ 2 + 2 * totalSup (fun t ω ↦ Y t ω - Z t ω) ω ^ 2 := by
  have hle : totalSup (fun t ω ↦ X t ω - Z t ω) ω ≤
      totalSup (fun t ω ↦ X t ω - Y t ω) ω + totalSup (fun t ω ↦ Y t ω - Z t ω) ω := by
    refine iSup_le fun t ↦ ?_
    have h : X t ω - Z t ω = (X t ω - Y t ω) + (Y t ω - Z t ω) := by ring
    change ‖X t ω - Z t ω‖ₑ ≤ _
    rw [h]
    exact (enorm_add_le _ _).trans (add_le_add (le_iSup (fun t ↦ ‖X t ω - Y t ω‖ₑ) t) (le_iSup (fun t ↦ ‖Y t ω - Z t ω‖ₑ) t))
  refine (pow_le_pow_left' hle 2).trans ?_
  have hadd := ENNReal.rpow_add_le_mul_rpow_add_rpow
    (totalSup (fun t ω ↦ X t ω - Y t ω) ω) (totalSup (fun t ω ↦ Y t ω - Z t ω) ω) (p := 2) (by norm_num)
  norm_num at hadd
  simpa only [mul_add] using hadd

/-- The compensated sums of the small jumps, stopped at an optional time where the energy has a
finite mean, converge as `r → 0`. -/
private lemma exists_block (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    (hp : IsMarkedPointProcess ξ P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hE : ∫⁻ ω, energy (ξ ω) 1 (τ ω) ∂P < ∞)
    (hlim : Tendsto (fun r : ℝ ↦ ∫⁻ ω, energy (ξ ω) r (τ ω) ∂P) (𝓝[>] 0) (𝓝 0)) (i : Fin d) :
    ∃ N : ℝ≥0 → Ω → ℝ, IsL2BoundedMartingale 𝓕 P N ∧
      Tendsto (fun r : ℝ ↦ ∫⁻ ω, totalSup (fun t ω ↦ stoppedProcess (small ξ ν r i) τ t ω - N t ω) ω ^ 2 ∂P) (𝓝[>] 0) (𝓝 0) := by
  have hL {r : ℝ} (hr : 0 < r) := isL2BoundedMartingale_stopped_small (i := i) hf hc hp hτ hE hr
  have hmeas {M N : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedMartingale 𝓕 P M) (hN : IsL2BoundedMartingale 𝓕 P N) :=
    aemeasurable_totalSup_sub hM.martingale.stronglyAdapted hN.martingale.stronglyAdapted hM.isCadlag hN.isCadlag
  have h4 : Tendsto (fun r : ℝ ↦ 4 * ∫⁻ ω, energy (ξ ω) r (τ ω) ∂P) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := 4) hlim (.inr (by finiteness))
  have h4n := h4.comp tendsto_approxRadius_nhdsGT
  obtain ⟨N, hN, hNlim⟩ := exists_isL2BoundedMartingale_tendsto hf (fun n ↦ hL (approxRadius_pos n)) h4n fun j k ↦
    lintegral_stopped_small_sub_le hf hc hp hτ hE (approxRadius_pos j) (approxRadius_le_one j) (approxRadius_pos k)
      (approxRadius_le_one k) i
  refine ⟨N, hN, ?_⟩
  have hbound : Tendsto (fun r : ℝ ↦ 2 * (4 * ∫⁻ ω, energy (ξ ω) r (τ ω) ∂P)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := 2) h4 (.inr (by finiteness))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
  have h5 : Tendsto (fun n ↦ 2 * (4 * ∫⁻ ω, energy (ξ ω) r (τ ω) ∂P + 4 * ∫⁻ ω, energy (ξ ω) (approxRadius n) (τ ω) ∂P) +
      2 * ∫⁻ ω, totalSup (fun t ω ↦ stoppedProcess (small ξ ν (approxRadius n) i) τ t ω - N t ω) ω ^ 2 ∂P) atTop
      (𝓝 (2 * (4 * ∫⁻ ω, energy (ξ ω) r (τ ω) ∂P + 0) + 2 * 0)) :=
    (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h4n) (.inr (by finiteness))).add
      (ENNReal.Tendsto.const_mul hNlim (.inr (by finiteness)))
  rw [add_zero, mul_zero, add_zero] at h5
  refine ge_of_tendsto' h5 fun n ↦ ?_
  refine (lintegral_mono fun ω ↦ totalSup_sub_sq_le _ (stoppedProcess (small ξ ν (approxRadius n) i) τ) _ ω).trans ?_
  rw [lintegral_add_left' (((hmeas (hL hr.1) (hL (approxRadius_pos n))).pow_const 2).const_mul _),
    lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness)]
  gcongr
  exact lintegral_stopped_small_sub_le hf hc hp hτ hE hr.1 hr.2 (approxRadius_pos n) (approxRadius_le_one n) i

/-- If the means of the squares tend to `0`, so do the means. -/
private lemma tendsto_lintegral_of_sq {ι : Type*} {l : Filter ι} {T : ι → Ω → ℝ≥0∞} (hT : ∀ᶠ r in l, AEMeasurable (T r) P)
    (h : Tendsto (fun r ↦ ∫⁻ ω, T r ω ^ 2 ∂P) l (𝓝 0)) : Tendsto (fun r ↦ ∫⁻ ω, T r ω ∂P) l (𝓝 0) := by
  have h1 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hT] with r hr
  have h2 : ∫⁻ ω, T r ω ∂P ≤ eLpNorm (T r) 2 P := by
    calc ∫⁻ ω, T r ω ∂P = eLpNorm (T r) 1 P := (eLpNorm_one_eq_lintegral_enorm hr.aestronglyMeasurable).symm
      _ ≤ eLpNorm (T r) 2 P := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  refine h2.trans_eq ?_
  change _ = (∫⁻ ω, T r ω ^ 2 ∂P) ^ (1 / 2 : ℝ)
  rw [← eLpNorm_two_sq_of_ennreal hr, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- A localizing sequence which starts at `0`, along which the energies have finite means. -/
private lemma exists_times (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν) (hp : IsMarkedPointProcess ξ P)
    (he : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, energy (ν ω) 1 t < ∞) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 ρ P ∧ (∀ ω, ρ 0 ω = 0) ∧ ∀ k, (∫⁻ ω, energy (ξ ω) 1 (ρ (k + 1) ω) ∂P) < ∞ ∧
      Tendsto (fun r : ℝ ↦ ∫⁻ ω, energy (ξ ω) r (ρ (k + 1) ω) ∂P) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨τ, hτ, h⟩ := EnergyStops.stops hf hc hp he
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun k ↦ Nat.casesOn k (fun _ ↦ 0) τ
  refine ⟨ρ, ?_, fun ω ↦ rfl, h⟩
  exact
    { isStoppingTime := fun k ↦ by
        cases k with
        | zero => exact isStoppingTime_const 𝓕 0
        | succ k => exact hτ.isStoppingTime k
      tendsto_top := hτ.tendsto_top.mono fun ω h ↦ (tendsto_add_atTop_iff_nat 1).1 h
      mono := hτ.mono.mono fun ω h ↦ monotone_nat_of_le_succ fun k ↦ by
        cases k with
        | zero => exact zero_le
        | succ k => exact h k.le_succ }

/-- The limit of the compensated sums of the small jumps, for one coordinate. It is glued from the
limits along the localizing sequence, and the distance to the limit up to the time `ρ j` is
controlled by variables `S j r` whose means tend to `0`. -/
private lemma exists_glued (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν) (hp : IsMarkedPointProcess ξ P)
    {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : IsLocalizingSequence 𝓕 ρ P) (hρ0 : ∀ ω, ρ 0 ω = 0)
    (hE : ∀ k, (∫⁻ ω, energy (ξ ω) 1 (ρ (k + 1) ω) ∂P) < ∞ ∧
      Tendsto (fun r : ℝ ↦ ∫⁻ ω, energy (ξ ω) r (ρ (k + 1) ω) ∂P) (𝓝[>] 0) (𝓝 0)) (i : Fin d) :
    ∃ (D : ℝ≥0 → Ω → ℝ) (S : ℕ → ℝ → Ω → ℝ≥0∞), IsLocalMartingale 𝓕 P D ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω) ∧ (∀ ω, D 0 ω = 0) ∧
      IsPurelyDiscontinuousSemimartingale 𝓕 P D ∧ (∀ j r, 0 < r → AEMeasurable (S j r) P) ∧
      (∀ j, Tendsto (fun r ↦ ∫⁻ ω, S j r ω ∂P) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ᵐ ω ∂P, ∀ (j : ℕ) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ ρ j ω → ∀ r, ‖small ξ ν r i t ω - D t ω‖ₑ ≤ S j r ω := by
  choose N hN hlim using fun k ↦ exists_block hf hc hp (hρ.isStoppingTime (k + 1)) (hE k).1 (hE k).2 i
  have hL (k : ℕ) {r : ℝ} (hr : 0 < r) : IsL2BoundedMartingale 𝓕 P (stoppedProcess (small ξ ν r i) (ρ (k + 1))) :=
    isL2BoundedMartingale_stopped_small hf hc hp (hρ.isStoppingTime (k + 1)) (hE k).1 hr i
  have hm (k : ℕ) {r : ℝ} (hr : 0 < r) :
      AEMeasurable (fun ω ↦ totalSup (fun t ω ↦ stoppedProcess (small ξ ν r i) (ρ (k + 1)) t ω - N k t ω) ω) P :=
    aemeasurable_totalSup_sub (hL k hr).martingale.stronglyAdapted (hN k).martingale.stronglyAdapted (hL k hr).isCadlag (hN k).isCadlag
  have hl {Z : ℝ≥0 → Ω → ℝ} (hZ : IsL2BoundedMartingale 𝓕 P Z) : IsLocalMartingale 𝓕 P Z := isLocalMartingale_of_martingale hZ.martingale
  have hD : IsLocalMartingale 𝓕 P (gluedProcess ρ N) := isLocalMartingale_gluedProcess hf hρ (fun k ↦ hl (hN k)) fun k ↦ (hN k).isCadlag
  have hDc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ gluedProcess ρ N t ω := ae_isCadlag_gluedProcess hρ fun k ↦ (hN k).isCadlag
  refine ⟨gluedProcess ρ N, fun j r ω ↦ ∑ k ∈ Finset.range j,
    2 * totalSup (fun t ω ↦ stoppedProcess (small ξ ν r i) (ρ (k + 1)) t ω - N k t ω) ω, hD, hDc,
    fun ω ↦ by simp [gluedProcess, stoppedProcess_zero_time], ?_, fun j r hr ↦ ?_, fun j ↦ ?_, ?_⟩
  · -- the approximants of locally finite variation, chosen separately on each block
    have hex (n k : ℕ) : ∃ r : ℝ, 0 < r ∧
        ∫⁻ ω, totalSup (fun t ω ↦ N k t ω - stoppedProcess (small ξ ν r i) (ρ (k + 1)) t ω) ω ^ 2 ∂P ≤
          (4 ^ (k + 2))⁻¹ * (2⁻¹ ^ (k + 1) * ((n : ℝ≥0∞) + 1)⁻¹) := by
      have h1 : (0 : ℝ≥0∞) < (4 ^ (k + 2))⁻¹ * (2⁻¹ ^ (k + 1) * ((n : ℝ≥0∞) + 1)⁻¹) := by
        refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (by finiteness)) (ENNReal.mul_pos ?_ (ENNReal.inv_ne_zero.2 (by finiteness))).ne'
        exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 (by finiteness))
      obtain ⟨r, hr, hr0⟩ := (((hlim k).eventually (gt_mem_nhds h1)).and self_mem_nhdsWithin).exists
      refine ⟨r, hr0, le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) hr.le⟩
      congr 1
      exact iSup_congr fun t ↦ enorm_sub_rev _ _
    choose r hr0 hr using hex
    have hdec : IsSemimartingaleDecomposition 𝓕 P (gluedProcess ρ N) (gluedProcess ρ N) fun _ _ ↦ 0 :=
      { adapted := fun t ↦ (hD.stronglyAdapted t).measurable
        isLocalMartingale := hD
        isCadlag_martingale := hDc
        adapted_variation := fun t ↦ measurable_const
        isCadlag_variation := .of_forall fun ω ↦ IsCadlag.const
        zero_variation := .of_forall fun ω ↦ rfl
        hasLocallyFiniteVariation := .of_forall fun ω ↦ locallyBoundedVariationOn_of_monotone monotone_const
        indistinguishable := .of_forall fun ω t ↦ (add_zero _).symm }
    refine ⟨_, _, hdec, fun n ↦ gluedProcess ρ fun k ↦ stoppedProcess (small ξ ν (r n k) i) (ρ (k + 1)), fun n ↦ ⟨?_, ?_, ?_⟩, fun t _ ↦ ?_⟩
    · exact isLocalMartingale_gluedProcess hf hρ (fun k ↦ hl (hL k (hr0 n k))) fun k ↦ (hL k (hr0 n k)).isCadlag
    · exact ae_isCadlag_gluedProcess hρ fun k ↦ (hL k (hr0 n k)).isCadlag
    · exact hasLocallyFiniteVariation_gluedProcess hρ fun k ↦ hasLocallyFiniteVariation_stoppedProcess (small_spec hf hc (hr0 n k) i).2.1
    · have h1 := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
      simp only [Nat.cast_add, Nat.cast_one] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun n ↦
        (lintegral_mono fun ω ↦ pow_le_pow_left' ?_ 2).trans (lintegral_totalSup_gluedProcess_sub_le hρ (fun k ↦
          aemeasurable_totalSup_sub (hN k).martingale.stronglyAdapted (hL k (hr0 n k)).martingale.stronglyAdapted (hN k).isCadlag
            (hL k (hr0 n k)).isCadlag) (hr n))
      exact iSup₂_le fun s _ ↦ le_iSup (fun s ↦ ‖gluedProcess ρ N s ω -
        gluedProcess ρ (fun k ↦ stoppedProcess (small ξ ν (r n k) i) (ρ (k + 1))) s ω‖ₑ) s
  · exact Finset.aemeasurable_fun_sum _ fun k _ ↦ (hm k hr).const_mul _
  · have h1 (k : ℕ) := tendsto_lintegral_of_sq (P := P) (l := 𝓝[>] (0 : ℝ))
      (by filter_upwards [self_mem_nhdsWithin] with r hr using hm k hr) (hlim k)
    have h2 : Tendsto (fun r : ℝ ↦ ∑ k ∈ Finset.range j,
        2 * ∫⁻ ω, totalSup (fun t ω ↦ stoppedProcess (small ξ ν r i) (ρ (k + 1)) t ω - N k t ω) ω ∂P) (𝓝[>] 0) (𝓝 0) := by
      have h3 := tendsto_finsetSum (Finset.range j) fun k _ ↦ ENNReal.Tendsto.const_mul (a := 2) (h1 k) (.inr (by finiteness))
      simpa only [mul_zero, Finset.sum_const_zero] using h3
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [lintegral_finsetSum' _ fun k _ ↦ (hm k hr).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ (lintegral_const_mul' _ _ (by finiteness)).symm
  · filter_upwards [hρ.mono, hρ.tendsto_top] with ω h1 h2 j t ht r
    have h3 := gluedProcess_stoppedProcess h1 h2 (hρ0 ω) (small ξ ν r i) t
    rw [small_zero, sub_zero] at h3
    rw [← h3, gluedProcess_sub h1 h2, gluedProcess_eq_sum h1 ht]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [two_mul]
    exact enorm_sub_le.trans (add_le_add
      (le_iSup (fun t ↦ ‖stoppedProcess (small ξ ν r i) (ρ (k + 1)) t ω - N k t ω‖ₑ) _)
      (le_iSup (fun t ↦ ‖stoppedProcess (small ξ ν r i) (ρ (k + 1)) t ω - N k t ω‖ₑ) _))

omit [IsProbabilityMeasure P] in
/-- Variables with values in `[0, ∞]` whose means tend to `0` tend to `0` almost surely along a
subsequence. -/
private lemma exists_subseq_of_lintegral {Z : ℕ → Ω → ℝ≥0∞} (hZ : ∀ n, AEMeasurable (Z n) P)
    (h : Tendsto (fun n ↦ ∫⁻ ω, Z n ω ∂P) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z (φ n) ω) atTop (𝓝 0) := by
  have h1 (n : ℕ) : ∀ᶠ k in atTop, ∫⁻ ω, Z k ω ∂P < 2⁻¹ ^ n :=
    h.eventually (gt_mem_nhds (pos_iff_ne_zero.2 (pow_ne_zero n (ENNReal.inv_ne_zero.2 (by finiteness)))))
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_eventually h1
  refine ⟨φ, hφ, ?_⟩
  have h3 : ∫⁻ ω, ∑' n, Z (φ n) ω ∂P ≠ ∞ := by
    rw [lintegral_tsum fun n ↦ hZ (φ n)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n ↦ (h2 n).le)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    finiteness
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n ↦ hZ (φ n)) h3] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

/-- The jumps of the limit are the differences of the means of the small jumps on the fibres. -/
private lemma ae_pathJump_glued (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : IsLocalizingSequence 𝓕 ρ P) {i : Fin d} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → ℝ → Ω → ℝ≥0∞}
    (hξ1 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ξ ω ({t} ×ˢ Set.univ) ≤ 1) (hν1 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ν ω ({t} ×ˢ Set.univ) ≤ 1)
    (hDc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω) (hSm : ∀ j r, 0 < r → AEMeasurable (S j r) P)
    (hS : ∀ j, Tendsto (fun r ↦ ∫⁻ ω, S j r ω ∂P) (𝓝[>] 0) (𝓝 0))
    (hle : ∀ᵐ ω ∂P, ∀ (j : ℕ) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ ρ j ω → ∀ r, ‖small ξ ν r i t ω - D t ω‖ₑ ≤ S j r ω) :
    ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ D s ω) t =
      ∫ z, shell 0 i z ∂(ξ ω).marksOver {t} - ∫ z, shell 0 i z ∂(ν ω).marksOver {t} := by
  have h1 (j : ℕ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, Tendsto (fun n ↦ S j (approxRadius (φ n)) ω) atTop (𝓝 0) :=
    exists_subseq_of_lintegral (Z := fun n ↦ S j (approxRadius n)) (fun n ↦ hSm j _ (approxRadius_pos n))
      ((hS j).comp tendsto_approxRadius_nhdsGT)
  choose φ hφ hφlim using h1
  filter_upwards [hξ1, hν1, hDc, hle, ae_all_iff.2 hφlim, hρ.tendsto_top,
    ae_all_iff.2 fun n ↦ (small_spec hf hc (approxRadius_pos n) i).2.2] with ω h2 h3 h4 h5 h6 h7 h8 t
  obtain ⟨j, hj⟩ := exists_coe_lt_of_tendsto_top (ρ := ρ) h7 t
  have h9 : Tendsto (fun n ↦ pathJump (fun s ↦ small ξ ν (approxRadius (φ j n)) i s ω) t) atTop (𝓝 (pathJump (fun s ↦ D s ω) t)) := by
    rw [tendsto_iff_edist_tendsto_0]
    have h10 := (h6 j).add (h6 j)
    rw [add_zero] at h10
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h10 (fun _ ↦ zero_le) fun n ↦ ?_
    change edist _ _ ≤ _
    rw [edist_eq_enorm_sub]
    exact Internal.LevyProcesses.enorm_pathJump_sub_le (h8 _).1 h4 fun u hu ↦ h5 j u ((WithTop.coe_le_coe.2 hu).trans hj.le) _
  have h11 : Tendsto (fun n ↦ pathJump (fun s ↦ small ξ ν (approxRadius (φ j n)) i s ω) t) atTop
      (𝓝 (∫ z, shell 0 i z ∂(ξ ω).marksOver {t} - ∫ z, shell 0 i z ∂(ν ω).marksOver {t})) := by
    simp only [fun n ↦ (h8 n).2 t]
    exact ((tendsto_integral_shell ((ShellBracket.marksOver_singleton_univ (μ := _) t).trans_le (h2 t)) i).comp (hφ j).tendsto_atTop).sub
      ((tendsto_integral_shell ((ShellBracket.marksOver_singleton_univ (μ := _) t).trans_le (h3 t)) i).comp (hφ j).tendsto_atTop)
  exact tendsto_nhds_unique h9 h11

/-! ### The large jumps -/

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The sums of the large jumps are adapted, of locally finite variation, with regular paths, and
their jumps are the integrals over the large marks on the fibres. -/
private lemma large_spec (hc : IsCompensatorMeasure 𝓕 P ξ ν) (hp : IsMarkedPointProcess ξ P) :
    Adapted 𝓕 (fun t ω ↦ ∫ p in MeasureTheory.largeJumps 𝐄 t, p.2.val ∂ξ ω) ∧
      (∀ i, HasLocallyFiniteVariation P fun t ω ↦ (∫ p in MeasureTheory.largeJumps 𝐄 t, p.2.val ∂ξ ω) i) ∧
      ∀ᵐ ω ∂P, IsCadlag (fun t ↦ ∫ p in MeasureTheory.largeJumps 𝐄 t, p.2.val ∂ξ ω) ∧
        ∀ t, pathJump (fun s ↦ ∫ p in MeasureTheory.largeJumps 𝐄 s, p.2.val ∂ξ ω) t =
          ∫ z in {z : JumpVector 𝐄 | 1 < ‖z.val‖}, z.val ∂(ξ ω).marksOver {t} := by
  have hset (t : ℝ≥0) : MeasureTheory.largeJumps 𝐄 t = jumpsAbove 𝐄 1 ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t} := Set.ext fun _ ↦ and_comm
  have hm (t : ℝ≥0) : MeasurableSet (jumpsAbove 𝐄 1 ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t}) :=
    (measurableSet_jumpsAbove _ 1).inter (measurable_fst measurableSet_Ioc)
  have hmark : MeasurableSet {z : JumpVector 𝐄 | 1 < ‖z.val‖} := measurableSet_lt measurable_const JumpVector.measurable_val.norm
  refine ⟨fun t ↦ ?_, fun i ↦ ?_, ?_⟩
  · have h1 : Measurable[timePast ξ t] fun ω ↦
        ∫ p in MeasureTheory.largeJumps 𝐄 t, p.2.val ∂(ξ ω).restrict (Set.Iic t ×ˢ Set.univ) :=
      (Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure (measurable_jump_val (E := 𝐄)) (measurableSet_largeJumps 𝐄 t)).comp
        (comap_measurable fun ω ↦ (ξ ω).restrict (Set.Iic t ×ˢ Set.univ))
    have h2 := h1.mono (PastFields.le_of_adapted hc.source (Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hc) t) le_rfl
    have h3 : MeasureTheory.largeJumps 𝐄 t ∩ Set.Iic t ×ˢ Set.univ = MeasureTheory.largeJumps 𝐄 t :=
      Set.inter_eq_left.2 fun p hp ↦ ⟨hp.1.2, trivial⟩
    simp only [setIntegral_restrict_measure (measurableSet_largeJumps 𝐄 t), h3] at h2
    exact h2
  · filter_upwards [hp.ae_isPointMeasure] with ω hω
    have hint := integrableOn_jumpsAbove_inter_Ioc hω (zero_lt_one' ℝ)
    simp only [hset]
    refine locallyBoundedVariationOn_of_abs_sub_le
      (g := fun t ↦ ∫ p in jumpsAbove 𝐄 1 ∩ {p | p.1 ∈ Set.Ioc 0 t}, ‖p.2.val‖ ∂ξ ω) fun s t hst ↦ ?_
    have hsub : jumpsAbove 𝐄 1 ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 s} ⊆ jumpsAbove 𝐄 1 ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t} :=
      fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans hst⟩
    rw [← PiLp.sub_apply, ← setIntegral_sdiff (hm s) (hint t) hsub, ← setIntegral_sdiff (hm s) (hint t).norm hsub, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans (norm_integral_le_integral_norm _)
  · filter_upwards [hp.ae_isPointMeasure] with ω hω
    have hint := integrableOn_jumpsAbove_inter_Ioc hω (zero_lt_one' ℝ)
    simp only [hset]
    refine ⟨isCadlag_setIntegral (measurableSet_jumpsAbove _ 1) hint, fun t ↦ ?_⟩
    rcases eq_or_ne t 0 with rfl | ht
    · have h0 : (ξ ω).marksOver {0} = 0 := by
        rw [← Measure.measure_univ_eq_zero, ShellBracket.marksOver_singleton_univ, hc.source.measure_zero]
      rw [Internal.LevyProcesses.pathJump_zero_eq, h0, Measure.restrict_zero, integral_zero_measure]
    · rw [pathJump_setIntegral_Ioc (measurableSet_jumpsAbove _ 1) hint (pos_iff_ne_zero.2 ht), Measure.marksOver, Measure.snd,
        setIntegral_map hmark JumpVector.measurable_val.aestronglyMeasurable measurable_snd.aemeasurable,
        Measure.restrict_restrict (measurable_snd hmark)]
      congr 2
      ext p
      simp [jumpsAbove]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma enorm_le_sum (v : 𝐄) : ‖v‖ₑ ≤ ∑ i, ‖v i‖ₑ := by
  have h : v = ∑ i, EuclideanSpace.single i (v i) := by
    ext j
    simp [Finset.sum_apply]
  conv_lhs => rw [h]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_)
  rw [← ofReal_norm, ← ofReal_norm]
  exact congrArg _ (PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) i (v i))

end Process

/-- The compensated sums of the jumps larger than `r` of a marked point process converge in
probability as `r → 0`, at every time, if the compensator has a finite square energy. The limit is
`D + L`, where `L` is the sum of the large jumps, an adapted process of locally finite variation,
and `D` is a purely discontinuous local `L²`-martingale, `0` at time `0`. The jump of `D + L` at the
time `t` is the jump of the point process, centered by the mean of the small jumps for the
compensator. -/
theorem limit {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] {d : ℕ} {ξ ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν) (hp : IsMarkedPointProcess ξ P)
    (he : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Kallenberg.Internal.Semimartingales.EnergyStops.energy (ν ω) 1 t < ∞) :
    let L := fun t ω ↦ ∫ p in MeasureTheory.largeJumps (EuclideanSpace ℝ (Fin d)) t, p.2.val ∂ξ ω
    Adapted 𝓕 L ∧ (∀ i, HasLocallyFiniteVariation P fun t ω ↦ L t ω i) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω) ∧
      ∃ D : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
        (∀ᵐ ω ∂P, D 0 ω = 0 ∧ IsCadlag (fun t ↦ D t ω) ∧ ∀ t, pathJump (fun s ↦ D s ω + L s ω) t =
          (ξ ω).siteMean t + (∫ z in {z : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖z.val‖}, z.val ∂(ξ ω).marksOver {t}) -
            (ν ω).siteMean t) ∧
        (∀ i, IsLocalL2Martingale 𝓕 P (fun t ω ↦ D t ω i) ∧ IsPurelyDiscontinuousSemimartingale 𝓕 P fun t ω ↦ D t ω i) ∧
        ∀ t, TendstoInMeasure P (fun (r : ℝ) ω ↦ compensatedJumpSum (ξ ω) (ν ω) (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t) (𝓝[>] 0)
          fun ω ↦ D t ω + L t ω := by
  intro L
  obtain ⟨hL1, hL2, hL3⟩ := large_spec hc hp
  obtain ⟨ρ, hρ, hρ0, hE⟩ := exists_times hf hc hp he
  choose D S hD hDc hD0 hDp hSm hS hle using exists_glued hf hc hp hρ hρ0 hE
  have hν1 := (AtomLevels.times hf hc hp).2
  have hjump (i : Fin d) := ae_pathJump_glued hf hc hρ hp.ae_le_one hν1 (hDc i) (hSm i) (hS i) (hle i)
  refine ⟨hL1, hL2, hL3.mono fun ω h ↦ h.1, fun t ω ↦ WithLp.toLp 2 fun i ↦ D i t ω, ?_, fun i ↦ ⟨?_, hDp i⟩, fun t ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 hDc, ae_all_iff.2 hjump, hL3, hp.ae_le_one, hν1] with ω h1 h2 h3 h4 h5
    have hcad : IsCadlag fun t ↦ (WithLp.toLp 2 fun i ↦ D i t ω : EuclideanSpace ℝ (Fin d)) :=
      (isCadlag_pi h1).continuous_comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
    refine ⟨?_, hcad, fun t ↦ ?_⟩
    · ext i
      exact hD0 i ω
    · have h6 : pathJump (fun t ↦ (WithLp.toLp 2 fun i ↦ D i t ω : EuclideanSpace ℝ (Fin d))) t = (ξ ω).siteMean t - (ν ω).siteMean t := by
        ext i
        rw [pathJump_apply_coord hcad, PiLp.sub_apply, siteMean_apply (h4 t), siteMean_apply (h5 t)]
        exact h2 i t
      rw [Internal.LevyProcesses.pathJump_add_of_isCadlag hcad h3.1, h6, h3.2 t]
      abel
  · have h1 : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ D i s ω) t| ≤ 2 := by
      filter_upwards [hjump i, hp.ae_le_one, hν1] with ω h1 h2 h3 t
      rw [h1 t]
      linarith [abs_sub (∫ z, shell 0 i z ∂(ξ ω).marksOver {t}) (∫ z, shell 0 i z ∂(ν ω).marksOver {t}),
        ShellBracket.abs_integral_le_of_measure_univ_le_one (by norm_num) (fun z => abs_shell_le 0 i z) ((ShellBracket.marksOver_singleton_univ (μ := ξ ω) t).trans_le (h2 t)),
        ShellBracket.abs_integral_le_of_measure_univ_le_one (by norm_num) (fun z => abs_shell_le 0 i z) ((ShellBracket.marksOver_singleton_univ (μ := ν ω) t).trans_le (h3 t))]
    have h2 := Kallenberg.Internal.Semimartingales.isLocalL2Martingale_sub_initial_of_abs_pathJump_le hf (hD i) (hDc i) h1
    simpa only [hD0, sub_zero] using h2
  · refine tendstoInMeasure_of_ne_top fun ε hε hεt ↦ ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
    have h1 : Tendsto (fun j ↦ P {ω | ρ j ω < t}) atTop (𝓝 0) := by
      have h2 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (A := ∅) (As := fun j ↦ {ω | ρ j ω < t}) atTop
        MeasurableSet.empty (fun j ↦ (hρ.isStoppingTime j).measurable' measurableSet_Iio) ?_
      · simpa only [measure_empty] using h2
      · filter_upwards [hρ.tendsto_top] with ω hω
        filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with j hj
        exact ⟨fun h ↦ absurd h (not_lt.2 hj.le), fun h ↦ absurd h (Set.notMem_empty ω)⟩
    obtain ⟨j, hj⟩ := (h1.eventually (gt_mem_nhds (ENNReal.half_pos hδ.ne'))).exists
    have h3 : Tendsto (fun r : ℝ ↦ (∑ i, ∫⁻ ω, S i j r ω ∂P) / ε) (𝓝[>] 0) (𝓝 0) := by
      have h4 := tendsto_finsetSum Finset.univ fun i _ ↦ hS i j
      rw [Finset.sum_const_zero] at h4
      simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const h4 (.inr hε.ne')
    filter_upwards [h3.eventually (gt_mem_nhds (ENNReal.half_pos hδ.ne')), self_mem_nhdsWithin] with r hr hr0
    have hr0 : 0 < r := hr0
    have h5 : P {ω | ε ≤ edist (compensatedJumpSum (ξ ω) (ν ω) (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t)
        ((WithLp.toLp 2 fun i ↦ D i t ω) + L t ω)} ≤ P ({ω | ρ j ω < t} ∪ {ω | ε ≤ ∑ i, S i j r ω}) := by
      refine measure_mono_ae ?_
      filter_upwards [ae_all_iff.2 hle] with ω hω hω1
      by_cases h6 : ρ j ω < t
      · exact Or.inl h6
      · refine Or.inr (le_trans hω1 ?_)
        rw [edist_eq_enorm_sub]
        refine (enorm_le_sum _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine le_of_eq_of_le (congrArg _ ?_) (hω i j t (not_lt.1 h6) r)
        rw [PiLp.sub_apply, PiLp.add_apply, compensatedJumpSum_apply hc hr0]
        exact add_sub_add_right_eq_sub _ _ _
    have h7 : P {ω | ε ≤ ∑ i, S i j r ω} ≤ (∑ i, ∫⁻ ω, S i j r ω ∂P) / ε := by
      rw [← lintegral_finsetSum' _ fun i _ ↦ hSm i j r hr0]
      exact meas_ge_le_lintegral_div (Finset.aemeasurable_fun_sum _ fun i _ ↦ hSm i j r hr0) hε.ne' hεt
    calc _ ≤ _ := h5
      _ ≤ δ / 2 + δ / 2 := (measure_union_le _ _).trans (add_le_add hj.le (h7.trans hr.le))
      _ = δ := ENNReal.add_halves δ

end Kallenberg.Internal.Semimartingales.JumpLimit
