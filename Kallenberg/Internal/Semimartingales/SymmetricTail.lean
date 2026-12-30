/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.JumpTail
public import Kallenberg.Internal.Semimartingales.CutoffPair
public import Kallenberg.Internal.Semimartingales.TraceMax
-- `import all` for the private `lt_totalSup_iff`
import all Kallenberg.Internal.Semimartingales.TraceMax
import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.Semimartingales.JumpWindows
-- `import all` for the private `ae_pathJump_cut`, `cut_zero`
import all Kallenberg.Internal.Semimartingales.CutoffPair
-- `import all` for the private `exists_pos_jumpThreshold_lt`, `jumpThreshold`
import all Kallenberg.Internal.Semimartingales.JumpTail

/-! # Auxiliary results: Stopped Euclidean comparison

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialMaxima`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.LevyProcesses

namespace SymmetricTail

section Paths

/-- The supremum of the norms of a single path, in `[0, ∞]`. -/
private noncomputable def pathSup {E : Type*} [NormedAddCommGroup E] (y : ℝ≥0 → E) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ‖y t‖ₑ

/-- The supremum of a path is at most `a` iff all its values have norm at most `a`. -/
private lemma pathSup_le_iff {E : Type*} [NormedAddCommGroup E] {y : ℝ≥0 → E} {a : ℝ≥0} :
    pathSup y ≤ (a : ℝ≥0∞) ↔ ∀ t : ℝ≥0, ‖y t‖₊ ≤ a := by
  unfold pathSup
  rw [iSup_le_iff]
  constructor
  · intro h t
    have ht := h t
    rw [enorm_eq_nnnorm] at ht
    exact ENNReal.coe_le_coe.mp ht
  · intro h t
    rw [enorm_eq_nnnorm]
    exact ENNReal.coe_le_coe.mpr (h t)

/-- The norm of the left limit of a càdlàg path at a positive time is at most its path supremum. -/
private lemma leftLim_enorm_le_pathSup {d : ℕ} {y : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hy : IsCadlag y) {t : ℝ≥0} (ht : 0 < t) :
    ‖Function.leftLim y t‖ₑ ≤ pathSup y := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hlim : Tendsto (fun s : ℝ≥0 => ‖y s‖ₑ) (𝓝[<] t) (𝓝 ‖Function.leftLim y t‖ₑ) :=
    (hy.tendsto_nhdsLT_leftLim t).enorm
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  exact le_iSup (fun u : ℝ≥0 => ‖y u‖ₑ) s

/-- A càdlàg path whose jump supremum exceeds `2 a` has path supremum exceeding `a`. -/
private lemma lt_pathSup_of_lt_pathSup_pathJump {d : ℕ} {y : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hy : IsCadlag y) {a : ℝ≥0} (h : (2 * a : ℝ≥0∞) < pathSup (fun t => pathJump y t)) :
    (a : ℝ≥0∞) < pathSup y := by
  have h' : ((2 * a : ℝ≥0) : ℝ≥0∞) < pathSup (fun t => pathJump y t) := by
    exact_mod_cast h
  obtain ⟨t, ht⟩ := (TraceMax.lt_totalSup_iff (F := EuclideanSpace ℝ (Fin d)) (fun t (_ : Unit) => pathJump y t) () (2 * a)).1 (by
    simpa [pathSup, totalSup] using h')
  have htpos : 0 < t := by
    by_contra hle
    have ht0 : t = 0 := le_antisymm (le_of_not_gt hle) zero_le
    subst ht0
    rw [Kallenberg.Internal.LevyProcesses.pathJump_zero_eq] at ht
    simp at ht
  have h2a : (2 * a : ℝ) < ‖pathJump y t‖ := by
    exact_mod_cast ht
  have hle_sum : ‖pathJump y t‖ ≤ ‖y t‖ + ‖Function.leftLim y t‖ := by
    rw [pathJump]
    exact norm_sub_le _ _
  have hleft_enorm : ‖Function.leftLim y t‖ₑ ≤ pathSup y :=
    leftLim_enorm_le_pathSup hy htpos
  by_cases hyt : (a : ℝ) < ‖y t‖
  · have hye : (a : ℝ≥0∞) < ‖y t‖ₑ := by
      rw [enorm_eq_nnnorm]
      exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hyt)
    exact lt_of_lt_of_le hye (le_iSup (fun u : ℝ≥0 => ‖y u‖ₑ) t)
  · have hleft : (a : ℝ) < ‖Function.leftLim y t‖ := by
      push Not at hyt
      linarith
    have hl : (a : ℝ≥0∞) < ‖Function.leftLim y t‖ₑ := by
      rw [enorm_eq_nnnorm]
      exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hleft)
    exact lt_of_lt_of_le hl hleft_enorm

/-- Before the first time a càdlàg path exits the ball of radius `a`, its jumps have norm at most
`2 a`. -/
private lemma pathJump_norm_le_of_lt_exit {d : ℕ} {y : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hy : IsCadlag y) {a : ℝ≥0} {τ : WithTop ℝ≥0}
    (hbound : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ → ‖y t‖₊ ≤ a)
    {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) < τ) :
    ‖pathJump y s‖ ≤ 2 * (a : ℝ) := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [Kallenberg.Internal.LevyProcesses.pathJump_zero_eq]
    simp
  · have hspos : 0 < s := pos_iff_ne_zero.mpr hs0
    have hys : ‖y s‖ ≤ (a : ℝ) := by
      exact_mod_cast hbound s hs
    have hleft : ‖Function.leftLim y s‖ ≤ (a : ℝ) := by
      have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hspos⟩
      have hlim : Tendsto (fun u : ℝ≥0 => ‖y u‖) (𝓝[<] s) (𝓝 ‖Function.leftLim y s‖) :=
        (hy.tendsto_nhdsLT_leftLim s).norm
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have huτ : (u : WithTop ℝ≥0) < τ := by
        have hu' : (u : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := by exact_mod_cast hu
        exact hu'.trans hs
      have hle := hbound u huτ
      exact_mod_cast hle
    rw [pathJump]
    calc ‖y s - Function.leftLim y s‖ ≤ ‖y s‖ + ‖Function.leftLim y s‖ := norm_sub_le _ _
      _ ≤ (a : ℝ) + a := add_le_add hys hleft
      _ = 2 * (a : ℝ) := by ring

end Paths

section Processes

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m}

/-- The cutoff process is adapted. -/
private lemma adapted_cut {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXad : Adapted 𝓕 X) {r : ℝ} (hbigad : Adapted 𝓕 (JumpWindows.jumpSum X r)) :
    Adapted 𝓕 (CutoffPair.cut X r) := by
  intro t
  have h0 : Measurable[𝓕 t] (fun ω => X 0 ω) := (hXad 0).mono (𝓕.mono zero_le) le_rfl
  exact ((hXad t).sub h0).sub (hbigad t)

/-- The sum of jumps above a threshold is zero before a time before which all jumps are below the
threshold. -/
private lemma big_eq_zero_of_pathJump_norm_le {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {r : ℝ} {t : ℝ≥0} {ω : Ω} (hcad : IsCadlag (fun s => X s ω))
    (h : ∀ u ∈ Set.Ioc 0 t, ‖pathJump (fun s => X s ω) u‖ ≤ r) :
    JumpWindows.jumpSum X r t ω = 0 := by
  have hsub : jumpMeasure X ω (jumpsAbove (EuclideanSpace ℝ (Fin d)) r ∩ {p | p.1 ∈ Set.Ioc 0 t}) = 0 := by
    by_contra hne
    have hmeas : MeasurableSet (jumpsAbove (EuclideanSpace ℝ (Fin d)) r ∩ {p | p.1 ∈ Set.Ioc 0 t}) :=
      (measurableSet_jumpsAbove _ r).inter (measurable_fst measurableSet_Ioc)
    obtain ⟨s, v, hs, hsv, hmem⟩ :=
      (jumpPointMeasure_ne_zero_iff hcad hmeas).1 hne
    exact not_lt_of_ge (h s hmem.2) (by rw [hsv]; exact hmem.1)
  unfold JumpWindows.jumpSum jumpMeasure
  exact setIntegral_measure_zero _ hsub

/-- The cutoff process agrees with the original process before the exit time. -/
private lemma cut_eq_of_lt_exit {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {r : ℝ} {a : ℝ≥0} {τ : WithTop ℝ≥0} {ω : Ω}
    (hX0 : X 0 ω = 0) (hcad : IsCadlag (fun t => X t ω))
    (hbound : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ → ‖X t ω‖₊ ≤ a)
    (hr : r = 2 * (a : ℝ)) {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) < τ) :
    CutoffPair.cut X r s ω = X s ω := by
  have hbig : JumpWindows.jumpSum X r s ω = 0 := by
    refine big_eq_zero_of_pathJump_norm_le hcad fun u hu => ?_
    have huτ : (u : WithTop ℝ≥0) < τ := by
      have hu' : (u : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) := by exact_mod_cast hu.2
      exact lt_of_le_of_lt hu' hs
    have hle := pathJump_norm_le_of_lt_exit hcad hbound huτ
    rw [hr]
    exact hle
  simp [CutoffPair.cut, hX0, hbig]

/-- If two paths agree strictly before a positive time and one has a left limit, their left limits
agree. -/
private lemma leftLim_eq_of_eq_lt {E : Type*} [TopologicalSpace E] [T2Space E] {f g : ℝ≥0 → E}
    {t : ℝ≥0} (ht : 0 < t) (h : ∀ s : ℝ≥0, s < t → f s = g s)
    (hg : ∃ l : E, Tendsto g (𝓝[<] t) (𝓝 l)) : Function.leftLim f t = Function.leftLim g t := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hg_tend : Tendsto g (𝓝[<] t) (𝓝 (Function.leftLim g t)) :=
    tendsto_leftLim_of_tendsto hg
  have heq : f =ᶠ[𝓝[<] t] g := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact h s hs
  have hf_tend : Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim g t)) :=
    hg_tend.congr' heq.symm
  exact leftLim_eq_of_tendsto hf_tend

/-- Before the exit time of `Y`, the stopped cutoff process `V` stays in the ball of radius `a + r`.
-/
private lemma norm_stoppedProcess_cut_le {d : ℕ} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {r : ℝ} {a b : ℝ≥0} {τ : WithTop ℝ≥0} {ω : Ω}
    (hY0 : Y 0 ω = 0) (hcad : IsCadlag (fun t => Y t ω))
    (hcutjump : ∀ t, pathJump (fun s => CutoffPair.cut Y r s ω) t =
      if ‖pathJump (fun s => Y s ω) t‖ ≤ r then pathJump (fun s => Y s ω) t else 0)
    (hbound : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ → ‖Y t ω‖₊ ≤ a)
    (hleftτ : ∀ t : ℝ≥0, τ = (t : WithTop ℝ≥0) → 0 < t →
      ‖Function.leftLim (fun s => Y s ω) t‖₊ ≤ a)
    (hr_eq : r = 2 * (a : ℝ)) (hb : b = 2 * a) :
    ∀ t : ℝ≥0, ‖stoppedProcess (CutoffPair.cut Y r) (fun _ => τ) t ω‖₊ ≤ a + b := by
  have hr : 0 ≤ r := by rw [hr_eq]; positivity
  have hbR : (b : ℝ) = 2 * (a : ℝ) := by rw [hb]; push_cast; rfl
  have hun : ∀ x : ℝ≥0, ((x : WithTop ℝ≥0)).untopA = x := fun x => by
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  intro t
  let u : ℝ≥0 := (min (t : WithTop ℝ≥0) τ).untopA
  have hu_eq : stoppedProcess (CutoffPair.cut Y r) (fun _ => τ) t ω =
      CutoffPair.cut Y r u ω := rfl
  rw [hu_eq]
  have hu_le : (u : WithTop ℝ≥0) ≤ τ := by
    cases τ with
    | top => exact le_top
    | coe s =>
      have hmin : u = min t s := by
        simp only [u, ← WithTop.coe_min, hun]
      rw [hmin, WithTop.coe_le_coe]
      exact min_le_right _ _
  by_cases hu0 : u = 0
  · rw [hu0, CutoffPair.cut_zero]
    simp
  · have hupos : 0 < u := pos_iff_ne_zero.mpr hu0
    rcases lt_or_eq_of_le hu_le with hult | huleq
    · have hcut : CutoffPair.cut Y r u ω = Y u ω :=
        cut_eq_of_lt_exit hY0 hcad hbound hr_eq hult
      rw [hcut]
      have hYu : ‖Y u ω‖₊ ≤ a := hbound u hult
      exact hYu.trans (le_add_right le_rfl)
    · have hτeq : τ = (u : WithTop ℝ≥0) := huleq.symm
      have hleft_cut : Function.leftLim (fun s => CutoffPair.cut Y r s ω) u =
          Function.leftLim (fun s => Y s ω) u :=
        leftLim_eq_of_eq_lt hupos (fun s hs => by
          have hsτ : (s : WithTop ℝ≥0) < τ := by
            rw [hτeq, WithTop.coe_lt_coe]
            exact hs
          exact cut_eq_of_lt_exit hY0 hcad hbound hr_eq hsτ) (hcad.tendsto_nhdsLT u)
      have hpath : ‖pathJump (fun s => CutoffPair.cut Y r s ω) u‖ ≤ r := by
        rw [hcutjump u]
        split_ifs with hle
        · exact hle
        · rw [norm_zero]
          exact hr
      have hdef : pathJump (fun s => CutoffPair.cut Y r s ω) u =
          CutoffPair.cut Y r u ω - Function.leftLim (fun s => CutoffPair.cut Y r s ω) u := rfl
      have hrecon : CutoffPair.cut Y r u ω =
          Function.leftLim (fun s => Y s ω) u +
            pathJump (fun s => CutoffPair.cut Y r s ω) u := by
        rw [hdef, hleft_cut]
        abel
      rw [hrecon, ← NNReal.coe_le_coe]
      push_cast
      rw [hbR]
      have hb1 : ‖Function.leftLim (fun s => Y s ω) u‖ ≤ (a : ℝ) := by
        have h := hleftτ u hτeq hupos
        exact_mod_cast h
      have hb2 : ‖pathJump (fun s => CutoffPair.cut Y r s ω) u‖ ≤ r := hpath
      have hsum := (norm_add_le _ _).trans (add_le_add hb1 hb2)
      have hsum' : (a : ℝ) + r = (a : ℝ) + 2 * (a : ℝ) := by rw [hr_eq]
      exact hsum.trans_eq hsum'

/-- The path supremum of the jumps exceeds `2 a` only if the path supremum exceeds `a`. -/
private lemma pathSup_pathJump_subset {d : ℕ} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {a : ℝ≥0} {ω : Ω} (hcad : IsCadlag (fun t => Y t ω))
    (h : (2 * a : ℝ≥0∞) < totalSup (fun t ω => pathJump (fun s => Y s ω) t) ω) :
    (a : ℝ≥0∞) < totalSup Y ω := by
  have h' : (2 * a : ℝ≥0∞) < pathSup (fun t => pathJump (fun s => Y s ω) t) := by
    rw [pathSup]
    simpa [totalSup] using h
  have ha := lt_pathSup_of_lt_pathSup_pathJump hcad h'
  rw [pathSup] at ha
  simpa [totalSup] using ha

/-- Outside the events `{Y* > a}` and `{(ΔX)* > r}` with `r = 2 a`, stopping at the exit time of `Y`
does not change the cutoff of `X` and this cutoff equals `X`. -/
private lemma event_inclusion {d : ℕ} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} {c x a r : ℝ≥0} (ha : a = c * x)
    (hX0 : X 0 ω = 0) (hXcad : IsCadlag (fun t => X t ω))
    (hexit_fin : τ ω < ⊤ ↔ a < totalSup Y ω)
    (hA : x < totalSup X ω)
    (hnotB : ¬ ((c * x : ℝ≥0) < totalSup Y ω))
    (hnotDX : ¬ ((r : ℝ≥0) < totalSup (fun t ω => pathJump (fun s => X s ω) t) ω)) :
    x < totalSup (stoppedProcess (CutoffPair.cut X (r : ℝ)) τ) ω := by
  have hτnotlt : ¬ τ ω < ⊤ := fun hlt => hnotB (ha ▸ hexit_fin.mp hlt)
  have hτtop : τ ω = ⊤ := le_antisymm le_top (le_of_not_gt hτnotlt)
  have hDX_le : pathSup (fun t => pathJump (fun s => X s ω) t) ≤ (r : ℝ≥0∞) := by
    rw [pathSup]
    simpa [totalSup] using le_of_not_gt hnotDX
  have hnorm : ∀ u : ℝ≥0, ‖pathJump (fun s => X s ω) u‖ ≤ (r : ℝ) := by
    intro u
    have hu : ‖pathJump (fun s => X s ω) u‖₊ ≤ r :=
      (pathSup_le_iff (y := fun t => pathJump (fun s => X s ω) t) (a := r)).1 hDX_le u
    exact_mod_cast hu
  have hUeq : ∀ t : ℝ≥0, stoppedProcess (CutoffPair.cut X (r : ℝ)) τ t ω = X t ω := by
    intro t
    have hbig : JumpWindows.jumpSum X (r : ℝ) t ω = 0 :=
      big_eq_zero_of_pathJump_norm_le hXcad (fun u _ => hnorm u)
    have hstop : stoppedProcess (CutoffPair.cut X (r : ℝ)) τ t ω =
        CutoffPair.cut X (r : ℝ) t ω :=
      stoppedProcess_eq_of_le (by rw [hτtop]; exact le_top)
    rw [hstop, CutoffPair.cut, hX0, hbig]
    simp
  have htot : totalSup (stoppedProcess (CutoffPair.cut X (r : ℝ)) τ) ω = totalSup X ω := by
    unfold totalSup
    exact iSup_congr fun t => by rw [hUeq t]
  rw [htot]
  exact hA

end Processes

section Main

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- For `c < 1/4`, the squared bound `(3 c)^2` is at most `4 c`. -/
private lemma three_mul_sq_le_four_mul {c : ℝ≥0} (hc : c < 1/4) : (3 * c) ^ 2 ≤ 4 * c := by
  rw [← NNReal.coe_le_coe]
  push_cast
  have hc' : (c : ℝ) < 1/4 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  nlinarith

/-- The main tail comparison in the case `0 < c` and `c < 1/4`: the cutoff at `2 c x` and the
weak `L²` maximal bound give `P {X* > x} ≤ 3 P {Y* > c x} + 4 c`. -/
private lemma compare_pos (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXY : IsTangential 𝓕 P X Y) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (hX : IsLocallySymmetric 𝓕 P X)
    {c x : ℝ≥0} (hc0 : 0 < c) (hc4 : c < 1/4) (hx0 : 0 < x) :
    P {ω | x < totalSup X ω} ≤ 3 * P {ω | (c * x : ℝ≥0) < totalSup Y ω} + 4 * c := by
  have h_tan : IsTangential 𝓕 P X Y := hXY
  obtain ⟨ν, C, A, hXlc, hYlc⟩ := hXY
  obtain ⟨MX, hMX, -⟩ := hXlc.exists_isContinuousMartingalePart
  obtain ⟨MY, hMY, -⟩ := hYlc.exists_isContinuousMartingalePart
  have hXvec : IsVectorSemimartingale 𝓕 P (fun t ω i => X t ω i) := fun i => (hMX i).isSemimartingale
  have hYvec : IsVectorSemimartingale 𝓕 P (fun t ω i => Y t ω i) := fun i => (hMY i).isSemimartingale
  obtain ⟨hXad, hXcad, -, hXwin⟩ := JumpWindows.windows h𝓕 hXvec
  obtain ⟨hYad, hYcad, -, hYwin⟩ := JumpWindows.windows h𝓕 hYvec
  let a : ℝ≥0 := c * x
  let r : ℝ≥0 := 2 * a
  have ha0 : 0 < a := mul_pos hc0 hx0
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hr_eq : (r : ℝ) = 2 * (a : ℝ) := by simp [r]
  have hbigXad : Adapted 𝓕 (JumpWindows.jumpSum X (r : ℝ)) := (hXwin (r : ℝ) hrR).1
  have hbigYad : Adapted 𝓕 (JumpWindows.jumpSum Y (r : ℝ)) := (hYwin (r : ℝ) hrR).1
  have hUad : Adapted 𝓕 (CutoffPair.cut X (r : ℝ)) := adapted_cut hXad hbigXad
  have hVad : Adapted 𝓕 (CutoffPair.cut Y (r : ℝ)) := adapted_cut hYad hbigYad
  have hXcut := CutoffPair.ae_pathJump_cut h𝓕 hXlc hrR
  have hYcut := CutoffPair.ae_pathJump_cut h𝓕 hYlc hrR
  obtain ⟨τ, hτ, hτ_exit⟩ := TraceMax.exit h𝓕 hYad hYcad a
  have hm : IsLocalMartingale 𝓕 P
      (fun t ω => ‖CutoffPair.cut X (r : ℝ) t ω‖ ^ 2 - ‖CutoffPair.cut Y (r : ℝ) t ω‖ ^ 2) :=
    (CutoffPair.pair h𝓕 h_tan hrR).2 hX
  have hUV0 : ∀ᵐ ω ∂P, CutoffPair.cut X (r : ℝ) 0 ω = 0 ∧ CutoffPair.cut Y (r : ℝ) 0 ω = 0 ∧
      IsCadlag (fun t => CutoffPair.cut X (r : ℝ) t ω) ∧
      IsCadlag (fun t => CutoffPair.cut Y (r : ℝ) t ω) := by
    filter_upwards [hXcut, hYcut] with ω hXc hYc
    exact ⟨CutoffPair.cut_zero X (r : ℝ) ω, CutoffPair.cut_zero Y (r : ℝ) ω, hXc.1, hYc.1⟩
  have hb : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ‖stoppedProcess (CutoffPair.cut Y (r : ℝ)) τ t ω‖₊ ≤ 3 * a := by
    filter_upwards [hY0, hYcad, hYcut, hτ_exit] with ω hY0ω hYcadω hYcutω hτ_exitω
    obtain ⟨hexit_fin, hexit_bound, hexit_at⟩ := hτ_exitω
    have hleftτ : ∀ t : ℝ≥0, τ ω = (t : WithTop ℝ≥0) → 0 < t →
        ‖Function.leftLim (fun s => Y s ω) t‖₊ ≤ a := fun t hτt ht =>
      (hexit_at t hτt).2 ht
    have hstop := norm_stoppedProcess_cut_le (Y := Y) (r := (r : ℝ)) (a := a) (b := 2 * a)
      (τ := τ ω) (ω := ω) hY0ω hYcadω hYcutω.2 hexit_bound hleftτ hr_eq rfl
    intro t
    refine (hstop t).trans ?_
    have hb_eq : a + 2 * a = 3 * a := by ring
    exact hb_eq.le
  have hmax := TraceMax.maximal h𝓕 hUad hVad hUV0 (p := 2) (by norm_num) hm hτ hx0 (b := 3 * a) hb
  let U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := CutoffPair.cut X (r : ℝ)
  let V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := CutoffPair.cut Y (r : ℝ)
  let B : Set Ω := {ω | (c * x : ℝ≥0) < totalSup Y ω}
  let DX : Set Ω := {ω | (r : ℝ≥0) < totalSup (fun t ω => pathJump (fun s => X s ω) t) ω}
  let DY : Set Ω := {ω | (r : ℝ≥0) < totalSup (fun t ω => pathJump (fun s => Y s ω) t) ω}
  let Cset : Set Ω := {ω | x < totalSup (stoppedProcess U τ) ω}
  have hA_le_union : P {ω | x < totalSup X ω} ≤ P (B ∪ DX ∪ Cset) := by
    refine measure_mono_ae ?_
    filter_upwards [hX0, hXcad, hτ_exit] with ω hX0ω hXcadω hτ_exitω
    intro hA
    by_cases hB : ω ∈ B
    · exact Or.inl (Or.inl hB)
    · by_cases hDX : ω ∈ DX
      · exact Or.inl (Or.inr hDX)
      · have hC : ω ∈ Cset :=
          event_inclusion (X := X) (Y := Y) (τ := τ) (ω := ω) (c := c) (x := x)
            (a := a) (r := r) (by rfl) hX0ω hXcadω hτ_exitω.1 hA hB hDX
        exact Or.inr hC
  have hA_le : P {ω | x < totalSup X ω} ≤ P B + P DX + P Cset := by
    calc P {ω | x < totalSup X ω} ≤ P (B ∪ DX ∪ Cset) := hA_le_union
      _ ≤ P (B ∪ DX) + P Cset := measure_union_le _ _
      _ ≤ (P B + P DX) + P Cset := add_le_add_left (measure_union_le _ _) _
      _ = P B + P DX + P Cset := rfl
  have hDX_le : P DX ≤ 2 * P DY := JumpTail.compare h𝓕 h_tan r
  have hDY_le : P DY ≤ P B := by
    refine measure_mono_ae ?_
    filter_upwards [hYcad] with ω hYcadω
    intro hDY
    have hDY' : (r : ℝ≥0) < totalSup (fun t ω => pathJump (fun s => Y s ω) t) ω := hDY
    have h2a : (2 * a : ℝ≥0∞) < totalSup (fun t ω => pathJump (fun s => Y s ω) t) ω := by
      simpa [r] using hDY'
    have hB := pathSup_pathJump_subset (Y := Y) (a := a) (ω := ω) hYcadω h2a
    simpa [B, a] using hB
  have hDX_le_B : P DX ≤ 2 * P B := hDX_le.trans (mul_le_mul_right hDY_le 2)
  have hPC_le : P Cset ≤ 4 * c := by
    have hx2_ne0 : (x : ℝ≥0∞) ^ 2 ≠ 0 := by
      have hxne : (x : ℝ≥0∞) ≠ 0 := by exact_mod_cast (ne_of_gt hx0)
      exact pow_ne_zero 2 hxne
    have hx2_netop : (x : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    have hmax' : (x : ℝ≥0∞) ^ 2 * P Cset ≤
        ((3 * c : ℝ≥0) : ℝ≥0∞) ^ 2 * (x : ℝ≥0∞) ^ 2 := by
      have hRHS : ((3 * a : ℝ≥0) : ℝ≥0∞) ^ 2 =
          ((3 * c : ℝ≥0) : ℝ≥0∞) ^ 2 * (x : ℝ≥0∞) ^ 2 := by
        have h1 : (3 * a : ℝ≥0) = (3 * c) * x := by dsimp [a]; ring
        rw [h1]
        push_cast
        ring
      rw [← hRHS]
      simpa [U, V, Cset] using hmax
    have hcancel : P Cset ≤ ((3 * c : ℝ≥0) : ℝ≥0∞) ^ 2 :=
      (ENNReal.mul_le_mul_iff_right hx2_ne0 hx2_netop).mp (by simpa [mul_comm] using hmax')
    have hcoec : ((3 * c : ℝ≥0) : ℝ≥0∞) ^ 2 ≤ ((4 * c : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_pow]
      exact_mod_cast three_mul_sq_le_four_mul hc4
    exact hcancel.trans hcoec
  calc P {ω | x < totalSup X ω} ≤ P B + P DX + P Cset := hA_le
    _ ≤ P B + 2 * P B + 4 * c := add_le_add (add_le_add le_rfl hDX_le_B) hPC_le
    _ = 3 * P B + 4 * c := by
        congr 1
        rw [show (3 : ℝ≥0∞) * P B = P B + P B + P B by ring]
        rw [two_mul]
        abel

/-- The tail comparison in the case `c > 0`, `c < 1/4`, at level `x = 0`, by exhausting with
positive levels tending to `0`. -/
private lemma compare_zero_x (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXY : IsTangential 𝓕 P X Y) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (hX : IsLocallySymmetric 𝓕 P X)
    {c : ℝ≥0} (hc0 : 0 < c) (hc4 : c < 1/4) :
    P {ω | (0 : ℝ≥0) < totalSup X ω} ≤ 3 * P {ω | (0 : ℝ≥0) < totalSup Y ω} + 4 * c := by
  let A : ℕ → Set Ω := fun n => {ω | (JumpTail.jumpThreshold n : ℝ≥0) < totalSup X ω}
  have hx_pos : ∀ n, (0 : ℝ≥0) < JumpTail.jumpThreshold n := by
    intro n
    unfold JumpTail.jumpThreshold
    positivity
  have hanti : Antitone JumpTail.jumpThreshold := by
    intro a b hab
    unfold JumpTail.jumpThreshold
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr hab) le_rfl)
  have hmonoA : Monotone A := by
    intro a b hab ω hω
    have hle : (JumpTail.jumpThreshold b : ℝ≥0∞) ≤ (JumpTail.jumpThreshold a : ℝ≥0∞) := by
      exact_mod_cast hanti hab
    exact lt_of_le_of_lt hle hω
  have hAunion : (⋃ n, A n) = {ω | (0 : ℝ≥0) < totalSup X ω} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]
    constructor
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt (zero_le : (0 : ℝ≥0∞) ≤ (JumpTail.jumpThreshold n : ℝ≥0)) hn
    · intro h0
      obtain ⟨n, hn⟩ := JumpTail.exists_pos_jumpThreshold_lt h0
      exact ⟨n, hn⟩
  have hbound : ∀ n, P (A n) ≤ 3 * P {ω | (0 : ℝ≥0) < totalSup Y ω} + 4 * c := by
    intro n
    have hpos := compare_pos h𝓕 hXY hX0 hY0 hX hc0 hc4 (hx_pos n)
    have hsub : {ω | (c * JumpTail.jumpThreshold n : ℝ≥0) < totalSup Y ω} ⊆
        {ω | (0 : ℝ≥0) < totalSup Y ω} := by
      intro ω hω
      have h0 : (0 : ℝ≥0) < c * JumpTail.jumpThreshold n := mul_pos hc0 (hx_pos n)
      have h0' : (0 : ℝ≥0∞) ≤ ((c * JumpTail.jumpThreshold n : ℝ≥0) : ℝ≥0∞) := by
        exact_mod_cast le_of_lt h0
      exact lt_of_le_of_lt h0' hω
    have hmul : 3 * P {ω | (c * JumpTail.jumpThreshold n : ℝ≥0) < totalSup Y ω} ≤
        3 * P {ω | (0 : ℝ≥0) < totalSup Y ω} := mul_le_mul_right (measure_mono hsub) 3
    exact hpos.trans (add_le_add hmul le_rfl)
  calc P {ω | (0 : ℝ≥0) < totalSup X ω} = P (⋃ n, A n) := by rw [← hAunion]
    _ = ⨆ n, P (A n) := hmonoA.measure_iUnion
    _ ≤ 3 * P {ω | (0 : ℝ≥0) < totalSup Y ω} + 4 * c := iSup_le hbound

/-- The tail comparison in the case `0 < c < 1/4` for all `x`. -/
private lemma compare_small_c (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXY : IsTangential 𝓕 P X Y) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (hX : IsLocallySymmetric 𝓕 P X)
    {c : ℝ≥0} (hc0 : 0 < c) (hc4 : c < 1/4) (x : ℝ≥0) :
    P {ω | x < totalSup X ω} ≤ 3 * P {ω | (c * x : ℝ≥0) < totalSup Y ω} + 4 * c := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x) with hx0 | hxpos
  · subst hx0
    have h := compare_zero_x h𝓕 hXY hX0 hY0 hX hc0 hc4
    simpa [mul_zero] using h
  · exact compare_pos h𝓕 hXY hX0 hY0 hX hc0 hc4 hxpos

/-- The tail comparison in the case `c = 0`, by applying the positive-`c` case to a sequence
tending to `0`. -/
private lemma compare_c_zero (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXY : IsTangential 𝓕 P X Y) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (hX : IsLocallySymmetric 𝓕 P X)
    (x : ℝ≥0) :
    P {ω | x < totalSup X ω} ≤ 3 * P {ω | (0 : ℝ≥0) < totalSup Y ω} := by
  let cseq : ℕ → ℝ≥0 := fun n => (1/8 : ℝ≥0) * JumpTail.jumpThreshold n
  have hcpos : ∀ n, 0 < cseq n := by
    intro n
    unfold cseq JumpTail.jumpThreshold
    positivity
  have hcle1 : ∀ n, JumpTail.jumpThreshold n ≤ 1 := by
    intro n
    unfold JumpTail.jumpThreshold
    rw [div_le_one (by positivity)]
    exact le_add_left le_rfl
  have hc4 : ∀ n, cseq n < 1/4 := by
    intro n
    calc cseq n = (1/8 : ℝ≥0) * JumpTail.jumpThreshold n := rfl
      _ ≤ (1/8 : ℝ≥0) * 1 := mul_le_mul_right (hcle1 n) _
      _ = 1/8 := by norm_num
      _ < 1/4 := by norm_num
  have hbound : ∀ n, P {ω | x < totalSup X ω} ≤
      3 * P {ω | (0 : ℝ≥0) < totalSup Y ω} + 4 * (cseq n : ℝ≥0∞) := by
    intro n
    have h := compare_small_c h𝓕 hXY hX0 hY0 hX (hcpos n) (hc4 n) x
    have hsub : {ω | (cseq n * x : ℝ≥0) < totalSup Y ω} ⊆
        {ω | (0 : ℝ≥0) < totalSup Y ω} := by
      intro ω hω
      have h0 : (0 : ℝ≥0) ≤ cseq n * x := mul_nonneg (le_of_lt (hcpos n)) (zero_le : (0 : ℝ≥0) ≤ x)
      have h0' : (0 : ℝ≥0∞) ≤ ((cseq n * x : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h0
      exact lt_of_le_of_lt h0' hω
    have hmul : 3 * P {ω | (cseq n * x : ℝ≥0) < totalSup Y ω} ≤
        3 * P {ω | (0 : ℝ≥0) < totalSup Y ω} := mul_le_mul_right (measure_mono hsub) 3
    exact h.trans (add_le_add hmul le_rfl)
  have hcseq_tend : Tendsto (fun n : ℕ => cseq n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ≥0) + 1)) atTop atTop :=
      tendsto_atTop_mono (fun n => le_self_add) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (((n : ℝ≥0) + 1)⁻¹)) atTop (𝓝 0) := h1.inv_tendsto_atTop
    have h4 : Tendsto (fun n : ℕ => (1/8 : ℝ≥0) * ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using h2.const_mul (1/8 : ℝ≥0)
    simpa [cseq, JumpTail.jumpThreshold, div_eq_mul_inv] using h4
  have htend4 : Tendsto (fun n : ℕ => 4 * ((cseq n : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
    have h4nn : Tendsto (fun n : ℕ => (4 : ℝ≥0) * cseq n) atTop (𝓝 0) := by
      simpa using hcseq_tend.const_mul (4 : ℝ≥0)
    have h4enn : Tendsto (fun n : ℕ => (((4 : ℝ≥0) * cseq n : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_coe.mpr h4nn
    simpa [ENNReal.coe_mul] using h4enn
  have htend : Tendsto (fun n : ℕ =>
      3 * P {ω | (0 : ℝ≥0) < totalSup Y ω} + 4 * ((cseq n : ℝ≥0) : ℝ≥0∞)) atTop
      (𝓝 (3 * P {ω | (0 : ℝ≥0) < totalSup Y ω})) := by
    have hadd := (tendsto_const_nhds (x := (3 * P {ω | (0 : ℝ≥0) < totalSup Y ω} : ℝ≥0∞))).add htend4
    simpa using hadd
  refine ge_of_tendsto htend ?_
  exact Filter.Eventually.of_forall hbound

/-- In the locally symmetric case of [kallenberg2021], Lemma 16.23 (ii), let `X` and `Y` be
tangential processes in `ℝᵈ` with `X_0 = Y_0 = 0` almost surely. If `X` is locally symmetric, then
`P {X* > x} ≤ 3 P {Y* > c x} + 4 c` for `c, x ≥ 0`. Local symmetry is a property of the local
characteristics, so it is enough to assume it for `X`. For a counterexample without the
initial-value condition, see `isTangential_const_one_zero`. -/
theorem compare (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXY : IsTangential 𝓕 P X Y) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hX : IsLocallySymmetric 𝓕 P X) (c x : ℝ≥0) :
    P {ω | x < totalSup X ω} ≤ 3 * P {ω | (c * x : ℝ≥0) < totalSup Y ω} + 4 * c := by
  by_cases hc_large : (1/4 : ℝ≥0) ≤ c
  · have hprob : P {ω | x < totalSup X ω} ≤ 1 := by
      calc P {ω | x < totalSup X ω} ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have h4c : (1 : ℝ≥0∞) ≤ 4 * (c : ℝ≥0∞) := by
      have hc_enn : ((1/4 : ℝ≥0) : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by exact_mod_cast hc_large
      have hcoec : ((4 : ℝ≥0) : ℝ≥0∞) * ((1/4 : ℝ≥0) : ℝ≥0∞) = 1 := by
        rw [← ENNReal.coe_mul]
        norm_num
      rw [← hcoec]
      exact mul_le_mul_right hc_enn (4 : ℝ≥0∞)
    exact hprob.trans (h4c.trans (le_add_left le_rfl))
  · have hc_lt : c < 1/4 := lt_of_not_ge hc_large
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c) with hc0_eq | hc0_pos
    · subst hc0_eq
      have h := compare_c_zero h𝓕 hXY hX0 hY0 hX x
      simpa [zero_mul, mul_zero] using h
    · exact compare_small_c h𝓕 hXY hX0 hY0 hX hc0_pos hc_lt x

end Main

end SymmetricTail

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- In the locally symmetric case of [kallenberg2021], Lemma 16.23 (ii), let `X` and `Y` be
tangential processes with `X_0 = Y_0 = 0` almost surely. If `X` is locally symmetric, then
`P {X* > x} ≤ 3 P {Y* > c x} + 4 c` for `c, x ≥ 0`. Local symmetry is a property of the local
characteristics, so it is enough to assume it for `X`. For a counterexample without the
initial-value condition, see `isTangential_const_one_zero`. -/
theorem measure_lt_totalSup_le_of_isTangential_of_isLocallySymmetric (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXY : IsTangential 𝓕 P X Y) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hX : IsLocallySymmetric 𝓕 P X) (c x : ℝ≥0) :
    P {ω | x < totalSup X ω} ≤ 3 * P {ω | (c * x : ℝ≥0) < totalSup Y ω} + 4 * c :=
  SymmetricTail.compare h𝓕 hXY hX0 hY0 hX c x

end Kallenberg.Internal.Semimartingales
