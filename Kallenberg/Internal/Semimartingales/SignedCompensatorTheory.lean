/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Martingale.ContinuousTime
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Compensator.JumpDecomposition
public import Kallenberg.Internal.Feller.GoodPath
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.PointProcesses.GoodVersionAndMassProcess
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.CadlagPaths
public import Kallenberg.Internal.StochasticCalculus.MartingaleExitEstimates

/-! # Signed compensators: existence, uniqueness, left limits of local martingales; predictable processes are locally bounded

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Regular paths -/

section Paths

/-- The total variation of a centered path is that of the path. -/
private lemma eVariationOn_sub_const (x : ℝ≥0 → ℝ) (c : ℝ) (s : Set ℝ≥0) :
    eVariationOn (fun t ↦ x t - c) s = eVariationOn x s := by
  simp only [eVariationOn, edist_sub_right]

end Paths

section StoppedPaths

variable {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}

/-- The total variation of a stopped path is nondecreasing in the stopping time. -/
theorem eVariationOn_stoppedProcess_mono {σ τ : Ω → WithTop ℝ≥0} (h : σ ω ≤ τ ω) :
    eVariationOn (fun t ↦ stoppedProcess A σ t ω) Set.univ ≤ eVariationOn (fun t ↦ stoppedProcess A τ t ω) Set.univ := by
  let g : ℝ≥0 → ℝ≥0 := fun t ↦ (min (t : WithTop ℝ≥0) (σ ω)).untopA
  have hg : Monotone g := fun a b hab ↦ by
    rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
    exact min_le_min_right _ (WithTop.coe_le_coe.2 hab)
  have hcomp : (fun t ↦ stoppedProcess A σ t ω) = (fun t ↦ stoppedProcess A τ t ω) ∘ g := by
    funext t
    have h1 : ((g t : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := by
      rw [coe_untopA_min]
      exact (min_le_right _ _).trans h
    rw [Function.comp_apply, stoppedProcess_eq_of_le h1]
    rfl
  rw [hcomp]
  exact eVariationOn.comp_le_of_monotoneOn _ g (hg.monotoneOn _) fun _ _ ↦ Set.mem_univ _

/-- For a nondecreasing process started at `0`, the total variation of the stopped path is its
terminal value. -/
theorem eVariationOn_stoppedProcess_eq_terminalValue (hA : Monotone fun t ↦ A t ω) (h0 : A 0 ω = 0)
    (τ : Ω → WithTop ℝ≥0) :
    eVariationOn (fun t ↦ stoppedProcess A τ t ω) Set.univ = terminalValue (stoppedProcess A τ) ω :=
  eVariationOn_univ_eq_iSup_of_monotone (monotone_stoppedProcess hA) (by rw [stoppedProcess_zero_time, h0])

/-- The variation of a path, stopped at `τ`, is at most the total variation of the stopped path. -/
theorem ofReal_stoppedProcess_pathVariation_le (hA : LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    ENNReal.ofReal (stoppedProcess (fun t ω ↦ pathVariation (fun s ↦ A s ω) t) τ t ω) ≤
      eVariationOn (fun t ↦ stoppedProcess A τ t ω) Set.univ := by
  let s : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA
  have hs : (s : WithTop ℝ≥0) ≤ τ ω := by
    rw [coe_untopA_min]
    exact min_le_right _ _
  change ENNReal.ofReal (pathVariation (fun s ↦ A s ω) s) ≤ _
  rw [ofReal_pathVariation hA]
  have h1 : eVariationOn (fun s ↦ A s ω) (Set.Icc 0 s) = eVariationOn (fun t ↦ stoppedProcess A τ t ω) (Set.Icc 0 s) :=
    eVariationOn.congr fun r hr ↦ (stoppedProcess_eq_of_le ((WithTop.coe_le_coe.2 hr.2).trans hs)).symm
  rw [h1]
  exact eVariationOn.mono _ (Set.subset_univ _)

end StoppedPaths

section LeftLimits

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Two processes with almost surely right-continuous paths, almost surely equal at each time, are
indistinguishable. -/
theorem indistinguishable_of_forall_ae_eq_of_isRightContinuous {M N : ℝ≥0 → Ω → ℝ}
    (hM : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) (hN : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω)
    (h : ∀ t, M t =ᵐ[P] N t) : Indistinguishable P M N := by
  have hq : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, M (q : ℝ≥0) ω = N (q : ℝ≥0) ω := ae_all_iff.2 fun q ↦ h (q : ℝ≥0)
  filter_upwards [hM, hN, hq] with ω h1 h2 h3 t
  exact Kallenberg.Internal.Feller.eq_of_forall_rat_lt h1 h2 (n := t + 1) (fun q _ ↦ h3 q) (lt_add_one t)

/-- If the paths of the processes stopped along a localizing sequence are almost surely càdlàg, so
are the paths of the process. -/
theorem ae_isCadlag_of_forall_stoppedProcess {X : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence 𝓕 τ P) (h : ∀ n, ∀ᵐ ω ∂P, IsCadlag fun t ↦ stoppedProcess X (τ n) t ω) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := by
  filter_upwards [hτ.tendsto_top, ae_all_iff.2 h] with ω h1 h2
  refine isCadlag_of_forall_exists_eventuallyEq fun t ↦ ?_
  obtain ⟨n, hn⟩ := (h1.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (t + 1)))).exists
  refine ⟨_, h2 n, ?_⟩
  filter_upwards [Iio_mem_nhds (lt_add_one t)] with s hs
  have h3 : (s : WithTop ℝ≥0) ≤ ((t + 1 : ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_le_coe.2 (le_of_lt hs)
  exact (stoppedProcess_eq_of_le (h3.trans (le_of_lt hn))).symm

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- A martingale with almost surely right-continuous paths has almost surely left limits too. -/
theorem ae_isCadlag_of_martingale {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := by
  obtain ⟨Z, -, hZ, hMZ, -⟩ := martingale_exists_isCadlag_version hM
  filter_upwards [indistinguishable_of_forall_ae_eq_of_isRightContinuous hrc
    (.of_forall fun ω ↦ (hZ ω).isRightContinuous) hMZ] with ω hω
  rw [show (fun t ↦ M t ω) = fun t ↦ Z t ω from funext hω]
  exact hZ ω

/-- The paths of the chapter: a local martingale with almost surely right-continuous paths has
almost surely left limits too. -/
theorem ae_isCadlag_of_isLocalMartingale {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω := by
  obtain ⟨τ, hτ, hmart⟩ := hM.exists_localizing
  refine ae_isCadlag_of_forall_stoppedProcess hτ fun n ↦ ?_
  have h := ae_isCadlag_of_martingale (hmart n) (hrc.mono fun ω hω ↦
    (isRightContinuous_stoppedProcess hω (τ n)).fun_sub IsRightContinuous.const)
  filter_upwards [h] with ω hω
  simpa using hω.fun_add (IsCadlag.const (c := M 0 ω))

end LeftLimits

/-! ### Signed compensators -/

section Compensators

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The variation of a stopped increasing process is integrable iff its terminal value is. -/
private lemma lintegral_eVariationOn_stoppedProcess {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) (τ : Ω → WithTop ℝ≥0) :
    ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A τ t ω) Set.univ ∂P = ∫⁻ ω, terminalValue (stoppedProcess A τ) ω ∂P :=
  lintegral_congr fun ω ↦ eVariationOn_stoppedProcess_eq_terminalValue (hA.mono ω) (hA.zero ω) τ

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- An increasing process which is locally integrable has a compensator. -/
theorem exists_isCompensator_of_isIncreasingProcess (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hint : HasLocallyIntegrableLimit 𝓕 P A) : ∃ B, IsCompensator 𝓕 P A B := by
  obtain ⟨hξ, hm⟩ := (isTimeRandomMeasure_pathMeasure_and_massProcess (𝓕 := 𝓕)).1 A hA
  obtain ⟨η, ⟨-, hη⟩, -⟩ := exists_isCompensator_massProcess h𝓕 hξ (by rw [hm]; exact hA.adapted)
    (by rw [hm]; exact hint)
  rw [hm] at hη
  exact ⟨_, hη⟩

omit [𝓕.IsRightContinuous] in
/-- The difference of two locally integrable increasing processes has locally integrable variation.
-/
theorem hasLocallyIntegrableVariation_sub (h𝓕 : 𝓕.IsCompleteFor P) {A B : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (hAint : HasLocallyIntegrableLimit 𝓕 P A) (hB : IsIncreasingProcess 𝓕 B) (hBint : HasLocallyIntegrableLimit 𝓕 P B) :
    HasLocallyIntegrableVariation 𝓕 P fun t ω ↦ A t ω - B t ω := by
  have hneg (x : ℝ≥0 → ℝ) (s : Set ℝ≥0) : eVariationOn (fun t ↦ -x t) s = eVariationOn x s := by
    simp only [eVariationOn, edist_neg_neg]
  constructor
  · refine .of_forall fun ω ↦ ?_
    have h1 := locallyBoundedVariationOn_add (locallyBoundedVariationOn_of_monotone (hA.mono ω))
      (locallyBoundedVariationOn_const_mul (locallyBoundedVariationOn_of_monotone (hB.mono ω)) (-1))
    convert h1 using 2 with t
    ring
  · obtain ⟨σ, hσ, h1⟩ := hAint
    obtain ⟨τ, hτ, h2⟩ := hBint
    refine ⟨_, hσ.min hτ, fun n ↦ ?_⟩
    have h3 : ∫⁻ ω, (terminalValue (stoppedProcess A (σ n)) ω + terminalValue (stoppedProcess B (τ n)) ω) ∂P < ∞ := by
      have hP : P.IsComplete := h𝓕.isComplete
      have hAσ := stronglyAdapted_stoppedProcess_of_rc h𝓕 (fun t ↦ (hA.adapted t).stronglyMeasurable)
        (.of_forall hA.isRightContinuous) (hσ.isStoppingTime n)
      rw [lintegral_add_left' (aemeasurable_terminalValue_of_ae_mono (fun t ↦ ((hAσ t).mono (𝓕.le t)).aemeasurable)
        (.of_forall fun ω ↦ monotone_stoppedProcess (hA.mono ω)))]
      exact ENNReal.add_lt_top.2 ⟨h1 n, h2 n⟩
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) h3
    rw [← eVariationOn_stoppedProcess_eq_terminalValue (hA.mono ω) (hA.zero ω),
      ← eVariationOn_stoppedProcess_eq_terminalValue (hB.mono ω) (hB.zero ω)]
    have h4 := eVariationOn_add_le (fun t ↦ stoppedProcess A ((min σ τ) n) t ω)
      (fun t ↦ -stoppedProcess B ((min σ τ) n) t ω) Set.univ
    rw [hneg] at h4
    simp only [← sub_eq_add_neg] at h4
    exact h4.trans (add_le_add (eVariationOn_stoppedProcess_mono (min_le_left _ _))
      (eVariationOn_stoppedProcess_mono (min_le_right _ _)))

/-- The compensator of a process is almost surely unique. -/
theorem indistinguishable_of_isSignedCompensator (h𝓕 : 𝓕.IsCompleteFor P) {X B B' : ℝ≥0 → Ω → ℝ}
    (h : IsSignedCompensator 𝓕 P X B) (h' : IsSignedCompensator 𝓕 P X B') : Indistinguishable P B B' := by
  obtain ⟨V, hV, hBV⟩ := h.isPredictableProcess
  obtain ⟨V', hV', hBV'⟩ := h'.isPredictableProcess
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω - B t ω := by
    filter_upwards [h.isCadlag, h.isCadlag_compensator] with ω h1 h2
    exact h1.isRightContinuous.fun_sub h2.isRightContinuous
  have hrc' : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω - B' t ω := by
    filter_upwards [h'.isCadlag, h'.isCadlag_compensator] with ω h1 h2
    exact h1.isRightContinuous.fun_sub h2.isRightContinuous
  have hD := IsLocalMartingale.sub h𝓕 h'.isLocalMartingale h.isLocalMartingale hrc' hrc
  have hDV : Indistinguishable P (fun t ω ↦ X t ω - B' t ω - (X t ω - B t ω)) fun t ω ↦ V t ω - V' t ω := by
    filter_upwards [hBV, hBV'] with ω h1 h2 t
    rw [h1 t, h2 t]
    ring
  have hV0 := IsLocalMartingale.congr_indistinguishable h𝓕 hD hDV
  have hVrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ V t ω - V' t ω := by
    filter_upwards [hBV, hBV', h.isCadlag_compensator, h'.isCadlag_compensator] with ω h1 h2 h3 h4
    simp only [← h1, ← h2]
    exact h3.isRightContinuous.fun_sub h4.isRightContinuous
  have hc := ae_continuous_of_isStronglyPredictable h𝓕 hV0 hVrc (Kallenberg.Internal.Compensator.isStronglyPredictable_sub hV hV')
  have h0 : ∀ᵐ ω ∂P, V 0 ω - V' 0 ω = 0 := by
    filter_upwards [hBV, hBV', h.zero, h'.zero] with ω h1 h2 h3 h4
    rw [← h1, ← h2, h3, h4, sub_zero]
  have hv : HasLocallyFiniteVariation P fun t ω ↦ V t ω - V' t ω := by
    filter_upwards [hBV, hBV', h.hasLocallyIntegrableVariation.hasLocallyFiniteVariation,
      h'.hasLocallyIntegrableVariation.hasLocallyFiniteVariation] with ω h1 h2 h3 h4
    have h5 := locallyBoundedVariationOn_add h3 (locallyBoundedVariationOn_const_mul h4 (-1))
    convert h5 using 2 with t
    rw [h1, h2]
    ring
  filter_upwards [ae_eq_zero_of_isLocalMartingale_of_finiteVariation h𝓕 hV0 hc h0 hv, hBV, hBV'] with ω h1 h2 h3 t
  rw [h2, h3]
  exact sub_eq_zero.1 (h1 t)

/-- An adapted regular process of locally integrable variation has a compensator. -/
theorem exists_isSignedCompensator (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) (hint : HasLocallyIntegrableVariation 𝓕 P A) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P A B := by
  have hA' : StronglyAdapted 𝓕 fun t ω ↦ A t ω - A 0 ω := fun t ↦
    (hA t).stronglyMeasurable.sub ((hA 0).mono (𝓕.mono zero_le) le_rfl).stronglyMeasurable
  obtain ⟨Y, hY, hYp, hAY⟩ := exists_indistinguishable_of_ae h𝓕 hA'
    (p := fun x ↦ IsRightContinuous x ∧ LocallyBoundedVariationOn x Set.univ ∧ x 0 = 0)
    ⟨IsRightContinuous.const, locallyBoundedVariationOn_zero, rfl⟩ (by
      filter_upwards [hcad, hint.hasLocallyFiniteVariation] with ω h1 h2
      refine ⟨h1.isRightContinuous.fun_sub IsRightContinuous.const, fun a b ha hb ↦ ?_, sub_self _⟩
      have h3 := h2 a b ha hb
      rwa [BoundedVariationOn, eVariationOn_sub_const])
  have hYa : Adapted 𝓕 Y := fun t ↦ (hY t).measurable
  let v : ℝ≥0 → Ω → ℝ := fun t ω ↦ pathVariation (fun s ↦ Y s ω) t
  have hva : Adapted 𝓕 v := adapted_pathVariation hYa fun ω ↦ (hYp ω).1
  have hinc (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) : |Y t ω - Y s ω| ≤ v t ω - v s ω := abs_sub_le_pathVariation_sub (hYp ω).2.1 hst
  have hv0 (ω : Ω) : v 0 ω = 0 := pathVariation_zero _
  have hY0 (ω : Ω) : Y 0 ω = 0 := (hYp ω).2.2
  have hvrc (ω : Ω) : IsRightContinuous fun t ↦ v t ω := isRightContinuous_pathVariation (hYp ω).2.1 (hYp ω).1
  -- the two increasing parts
  have key (ε : ℝ) (hε : |ε| = 1) : IsIncreasingProcess 𝓕 (fun t ω ↦ (v t ω + ε * Y t ω) / 2) ∧
      HasLocallyIntegrableLimit 𝓕 P (fun t ω ↦ (v t ω + ε * Y t ω) / 2) := by
    refine ⟨⟨fun t ↦ ((hva t).add ((hYa t).const_mul ε)).div_const 2, fun ω ↦ ?_, fun ω s t hst ↦ ?_, fun ω ↦ ?_⟩, ?_⟩
    · rw [hv0, hY0]
      simp
    · have h1 := hinc ω hst
      have h2 : |ε * (Y t ω - Y s ω)| = |Y t ω - Y s ω| := by rw [abs_mul, hε, one_mul]
      have h3 := neg_abs_le (ε * (Y t ω - Y s ω))
      dsimp only
      nlinarith
    · exact ((hvrc ω).continuous_comp₂ (hYp ω).1 (φ := fun a b ↦ (a + ε * b) / 2) (by fun_prop))
    · obtain ⟨τ, hτ, h1⟩ := hint.exists_localizing
      refine ⟨τ, hτ, fun n ↦ lt_of_le_of_lt (lintegral_mono_ae ?_) (h1 n)⟩
      filter_upwards [hAY] with ω hω
      refine iSup_le fun t ↦ ?_
      have h2 := ofReal_stoppedProcess_pathVariation_le (hYp ω).2.1 (τ n) t
      have h3 : eVariationOn (fun t ↦ stoppedProcess Y (τ n) t ω) Set.univ =
          eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ := by
        rw [← eVariationOn_sub_const (fun t ↦ stoppedProcess A (τ n) t ω) (A 0 ω)]
        congr 1
        funext t
        exact (hω _).symm
      rw [h3] at h2
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) h2
      simp only [stoppedProcess]
      have h4 := hinc ω (zero_le (a := (min (t : WithTop ℝ≥0) (τ n ω)).untopA))
      rw [hY0, hv0, sub_zero, sub_zero] at h4
      have h5 : |ε * Y (min (t : WithTop ℝ≥0) (τ n ω)).untopA ω| = |Y (min (t : WithTop ℝ≥0) (τ n ω)).untopA ω| := by
        rw [abs_mul, hε, one_mul]
      have h6 := le_abs_self (ε * Y (min (t : WithTop ℝ≥0) (τ n ω)).untopA ω)
      change (v _ ω + ε * Y _ ω) / 2 ≤ v _ ω
      linarith
  obtain ⟨hp, hpint⟩ := key 1 (by simp)
  obtain ⟨hq, hqint⟩ := key (-1) (by simp)
  obtain ⟨B₁, hB₁⟩ := exists_isCompensator_of_isIncreasingProcess h𝓕 hp hpint
  obtain ⟨B₂, hB₂⟩ := exists_isCompensator_of_isIncreasingProcess h𝓕 hq hqint
  have hc₁ (ω : Ω) := Kallenberg.Internal.PointProcesses.isCadlag_of_monotone_isRightContinuous (hB₁.isIncreasingProcess.mono ω) (hB₁.isIncreasingProcess.isRightContinuous ω)
  have hc₂ (ω : Ω) := Kallenberg.Internal.PointProcesses.isCadlag_of_monotone_isRightContinuous (hB₂.isIncreasingProcess.mono ω) (hB₂.isIncreasingProcess.isRightContinuous ω)
  refine ⟨fun t ω ↦ B₁ t ω - B₂ t ω, hcad, ⟨_, Kallenberg.Internal.Compensator.isStronglyPredictable_sub hB₁.isPredictable
    hB₂.isPredictable, .of_forall fun _ _ ↦ rfl⟩, .of_forall fun ω ↦ (hc₁ ω).fun_sub (hc₂ ω), .of_forall fun ω ↦ ?_,
    hasLocallyIntegrableVariation_sub h𝓕 hB₁.isIncreasingProcess hB₁.hasLocallyIntegrableLimit hB₂.isIncreasingProcess
      hB₂.hasLocallyIntegrableLimit, ?_⟩
  · rw [hB₁.isIncreasingProcess.zero, hB₂.isIncreasingProcess.zero, sub_zero]
  · have hr₁ : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (v t ω + 1 * Y t ω) / 2 - B₁ t ω :=
      .of_forall fun ω ↦ (hp.isRightContinuous ω).fun_sub (hc₁ ω).isRightContinuous
    have hr₂ : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (v t ω + -1 * Y t ω) / 2 - B₂ t ω :=
      .of_forall fun ω ↦ (hq.isRightContinuous ω).fun_sub (hc₂ ω).isRightContinuous
    have h1 := IsLocalMartingale.sub h𝓕 hB₁.isLocalMartingale hB₂.isLocalMartingale hr₁ hr₂
    have h2 := (isLocalMartingale_examples (P := P) (𝓕 := 𝓕)).2 (A 0) (hA 0)
    have h3 := IsLocalMartingale.add h𝓕 h1 h2
      (by filter_upwards [hr₁, hr₂] with ω h1 h2 using h1.fun_sub h2) (.of_forall fun _ ↦ IsRightContinuous.const)
    refine IsLocalMartingale.congr_indistinguishable h𝓕 h3 ?_
    filter_upwards [hAY] with ω hω t
    rw [← hω t]
    ring

/-- [kallenberg2021], before Theorem 20.4: an adapted regular process `A` of locally integrable
variation has a compensator. The compensator of any process is almost surely unique. -/
theorem exists_isSignedCompensator_and_unique (h𝓕 : 𝓕.IsCompleteFor P) :
    (∀ A : ℝ≥0 → Ω → ℝ, Adapted 𝓕 A → (∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) → HasLocallyIntegrableVariation 𝓕 P A →
      ∃ B : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P A B) ∧
      ∀ X B B' : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P X B → IsSignedCompensator 𝓕 P X B' → Indistinguishable P B B' :=
  ⟨fun _ hA hcad hint ↦ exists_isSignedCompensator h𝓕 hA hcad hint,
    fun _ _ _ h h' ↦ indistinguishable_of_isSignedCompensator h𝓕 h h'⟩

/-- Check of `IsSignedCompensator`: for an increasing process `A` it is the notion of Chapter 10. -/
theorem isSignedCompensator_iff_isCompensator (h𝓕 : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) :
    IsSignedCompensator 𝓕 P X A ↔ IsCompensator 𝓕 P X A := by
  have hAc (ω : Ω) := Kallenberg.Internal.PointProcesses.isCadlag_of_monotone_isRightContinuous (hA.mono ω) (hA.isRightContinuous ω)
  constructor
  · intro h
    obtain ⟨V, hV, hAV⟩ := h.isPredictableProcess
    obtain ⟨τ, hτ, hint⟩ := h.hasLocallyIntegrableVariation.exists_localizing
    refine ⟨hA, ⟨τ, hτ, fun n ↦ ?_⟩, isStronglyPredictable_of_indistinguishable h𝓕 hV hAV hA.isRightContinuous,
      h.isLocalMartingale, h.isCadlag.mono fun ω hω ↦ hω.isRightContinuous⟩
    rw [HasIntegrableLimit, ← lintegral_eVariationOn_stoppedProcess hA]
    exact hint n
  · intro h
    obtain ⟨τ, hτ, hint⟩ := h.hasLocallyIntegrableLimit
    have h1 := ae_isCadlag_of_isLocalMartingale h.isLocalMartingale (by
      filter_upwards [h.isRightContinuous] with ω hω using hω.fun_sub (hA.isRightContinuous ω))
    refine ⟨?_, ⟨A, h.isPredictable, .of_forall fun _ _ ↦ rfl⟩, .of_forall hAc, .of_forall hA.zero,
      ⟨.of_forall fun ω ↦ locallyBoundedVariationOn_of_monotone (hA.mono ω), τ, hτ, fun n ↦ ?_⟩, h.isLocalMartingale⟩
    · filter_upwards [h1] with ω hω
      simpa using hω.fun_add (hAc ω)
    · rw [lintegral_eVariationOn_stoppedProcess hA]
      exact hint n

/-- If the processes stopped along a localizing sequence have the stopped processes of `A` as
compensators, then `A` is a compensator of the process. The regularity of `X` and `A`, and the
predictability of `A`, follow. -/
theorem isSignedCompensator_of_localizing (h𝓕 : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence 𝓕 τ P)
    (h : ∀ n, IsSignedCompensator 𝓕 P (stoppedProcess X (τ n)) (stoppedProcess A (τ n))) : IsSignedCompensator 𝓕 P X A := by
  have hX := ae_isCadlag_of_forall_stoppedProcess hτ fun n ↦ (h n).isCadlag
  have hA := ae_isCadlag_of_forall_stoppedProcess hτ fun n ↦ (h n).isCadlag_compensator
  refine ⟨hX, ?_, hA, ?_, ⟨?_, ?_⟩, ?_⟩
  · choose V hV hAV using fun n ↦ (h n).isPredictableProcess
    have hVm : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ limsup (fun n ↦ V n p.1 p.2) atTop :=
      Measurable.limsup fun n ↦ (hV n).measurable
    refine ⟨fun t ω ↦ limsup (fun n ↦ V n t ω) atTop, hVm.stronglyMeasurable, ?_⟩
    filter_upwards [hτ.tendsto_top, ae_all_iff.2 hAV] with ω h1 h2 t
    have h3 : Tendsto (fun n ↦ V n t ω) atTop (𝓝 (A t ω)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))] with n hn
      rw [← h2 n t, stoppedProcess_eq_of_le (le_of_lt hn)]
    exact h3.limsup_eq.symm
  · filter_upwards [(h 0).zero] with ω hω
    rwa [stoppedProcess_zero_time] at hω
  · filter_upwards [hτ.tendsto_top, ae_all_iff.2 fun n ↦ (h n).hasLocallyIntegrableVariation.hasLocallyFiniteVariation]
      with ω h1 h2 a b ha hb
    obtain ⟨n, hn⟩ := (h1.eventually (Ioi_mem_nhds (WithTop.coe_lt_top b))).exists
    have h3 := h2 n a b ha hb
    rw [BoundedVariationOn] at h3 ⊢
    rwa [← eVariationOn.congr fun r hr ↦ stoppedProcess_eq_of_le (u := A) (τ := τ n)
      ((WithTop.coe_le_coe.2 hr.2.2).trans (le_of_lt hn))]
  · choose σ hσ hint using fun n ↦ (h n).hasLocallyIntegrableVariation.exists_localizing
    obtain ⟨nk, -, hnk⟩ := hτ.isPrelocalizingSequence_inf_extraction hσ
    refine ⟨_, hnk.isLocalizingSequence_biInf, fun n ↦ lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (hint n (nk n))⟩
    rw [stoppedProcess_stoppedProcess]
    refine eVariationOn_stoppedProcess_mono ((iInf₂_le n le_rfl).trans ?_)
    exact (inf_comm _ _).le
  · refine (isLocalMartingale_iff_forall_stoppedProcess h𝓕 ?_ hτ).2 fun n ↦ (h n).isLocalMartingale
    filter_upwards [hX, hA] with ω h1 h2 using h1.isRightContinuous.fun_sub h2.isRightContinuous

end Compensators

/-! ### Level times of predictable processes, and local boundedness -/

section Levels

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For a nondecreasing right-continuous path, the infimum of the times where `S ≥ c` is attained.
-/
theorem debut_level_le_iff {S : ℝ≥0 → Ω → ℝ} {ω : Ω} (hmono : Monotone fun t ↦ S t ω)
    (hrc : IsRightContinuous fun t ↦ S t ω) (c : ℝ) (t : ℝ≥0) :
    debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω ≤ t ↔ c ≤ S t ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le ⟨t, h, rfl⟩⟩
  by_contra hlt
  have hev : ∀ᶠ s in 𝓝[>] t, S s ω < c := (hrc t).eventually (gt_mem_nhds (not_le.1 hlt))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨w, hw1, hw2⟩ := exists_between (show t < u from hu)
  obtain ⟨_, ⟨r, hr, rfl⟩, hrw⟩ := sInf_lt_iff.1 (lt_of_le_of_lt h (WithTop.coe_lt_coe.2 hw1))
  have h1 : S w ω < c := hsub ⟨hw1, hw2⟩
  exact absurd (le_trans (show c ≤ S r ω from hr) (hmono (WithTop.coe_lt_coe.1 hrw).le)) (not_le.2 h1)

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- For a nondecreasing, right-continuous, predictable process `S`, the time `inf {t : S_t ≥ c}` is
predictable, and it is announced by times up to which `S < c`. -/
theorem isPredictableTime_level (h𝓕 : 𝓕.IsCompleteFor P) {S : ℝ≥0 → Ω → ℝ} (hS : IsStronglyPredictable 𝓕 S)
    (hmono : ∀ ω, Monotone fun t ↦ S t ω) (hrc : ∀ ω, IsRightContinuous fun t ↦ S t ω) (c : ℝ) :
    IsPredictableTime 𝓕 P (debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2}) ∧
      ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P (debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2}) σ ∧
        ∀ᵐ ω ∂P, 0 < debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω → ∀ (n : ℕ) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ σ n ω → S t ω < c := by
  have hiff (ω : Ω) (t : ℝ≥0) := debut_level_le_iff (hmono ω) (hrc ω) c t
  have hst : IsStoppingTime 𝓕 (debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2}) := fun t ↦ by
    simp only [hiff]
    exact (hS.stronglyAdapted t).measurable measurableSet_Ici
  have hpred : IsStronglyPredictable 𝓕 (timeProcess (debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2})) := by
    have h1 : Function.uncurry (timeProcess (debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2})) =
        {p : ℝ≥0 × Ω | c ≤ S p.1 p.2}.indicator fun _ ↦ (1 : ℝ) := by
      funext ⟨t, ω⟩
      simp only [Function.uncurry_apply_pair, timeProcess, Set.indicator_apply, Set.mem_ofPred_eq, hiff]
    have h2 : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} := hS.measurable measurableSet_Ici
    change StronglyMeasurable[𝓕.predictable] _
    rw [h1]
    exact stronglyMeasurable_const.indicator h2
  have hT := ((isPredictableTime_tfae h𝓕 hst).out 1 2).2 hpred
  refine ⟨hT, ?_⟩
  obtain ⟨σ, hσ⟩ := hT
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hσ.lt] with ω hω hpos n t ht
  exact not_le.1 fun h ↦ absurd ((hiff ω t).2 h) (not_le.2 (ht.trans_lt (hω hpos n)))

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The process equal to a variable of `𝓕 q` after time `q`, and to `0` up to time `q`, is
predictable. -/
private lemma measurable_indicator_Ioi {f : Ω → ℝ≥0∞} {q : ℝ≥0} (hf : Measurable[𝓕 q] f) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ ⨆ _ : q < p.1, f p.2 := by
  refine measurable_of_Ioi fun a ↦ ?_
  have h1 : (fun p : ℝ≥0 × Ω ↦ ⨆ _ : q < p.1, f p.2) ⁻¹' Set.Ioi a = Set.Ioi q ×ˢ (f ⁻¹' Set.Ioi a) := by
    ext ⟨t, ω⟩
    simp [lt_iSup_iff]
  rw [h1]
  exact measurableSet_predictable_Ioi_prod (hf measurableSet_Ioi)

/-- The running supremum of a path with left and right limits is finite. -/
theorem runningSup_lt_top_of_isCadlag {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} (hY : IsCadlag fun t ↦ Y t ω) (t : ℝ≥0) :
    runningSup Y t ω < ∞ := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hY (isCompact_Icc (a := 0) (b := t))).exists_norm_le
  refine lt_of_le_of_lt (iSup₂_le fun s hs ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC _ ⟨s, ⟨zero_le, hs⟩, rfl⟩)

omit [𝓕.IsRightContinuous] in
/-- For a predictable process with càdlàg paths, the running supremum of `|Y|` is a predictable
process, nondecreasing and right-continuous, and it bounds `|Y|`. -/
theorem isStronglyPredictable_runningSup {Y : ℝ≥0 → Ω → ℝ} (hY : IsStronglyPredictable 𝓕 Y) (hcad : ∀ ω, IsCadlag fun t ↦ Y t ω) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ (runningSup Y t ω).toReal) ∧
      (∀ ω, Monotone fun t ↦ (runningSup Y t ω).toReal) ∧
        (∀ ω, IsRightContinuous fun t ↦ (runningSup Y t ω).toReal) ∧ ∀ ω t, |Y t ω| ≤ (runningSup Y t ω).toReal := by
  have hfin (ω : Ω) (t : ℝ≥0) := (runningSup_lt_top_of_isCadlag (hcad ω) t).ne
  have hmono (ω : Ω) : Monotone fun t ↦ (runningSup Y t ω).toReal := fun s t hst ↦
    ENNReal.toReal_mono (hfin ω t) ((monotone_runningSup_and_iSup_eq Y ω).1 hst)
  have hle (ω : Ω) (t : ℝ≥0) : |Y t ω| ≤ (runningSup Y t ω).toReal := by
    have h1 : ‖Y t ω‖ₑ ≤ runningSup Y t ω := le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖Y s ω‖ₑ) t le_rfl
    have h2 := ENNReal.toReal_mono (hfin ω t) h1
    rwa [toReal_enorm, Real.norm_eq_abs] at h2
  refine ⟨?_, hmono, fun ω t ↦ ?_, hle⟩
  · have h1 : (fun p : ℝ≥0 × Ω ↦ runningSup Y p.1 p.2) =
        fun p ↦ max ‖Y p.1 p.2‖ₑ (⨆ q : ℚ≥0, ⨆ _ : (q : ℝ≥0) < p.1, ‖Y (q : ℝ≥0) p.2‖ₑ) := by
      funext ⟨t, ω⟩
      dsimp only
      rw [runningSup_eq_iSup_rat Y ω (hcad ω).isRightContinuous t]
      refine le_antisymm (max_le (le_max_left _ _) (iSup₂_le fun q hq ↦ ?_))
        (max_le_max le_rfl (iSup_mono fun q ↦ iSup_mono' fun hq ↦ ⟨hq.le, le_rfl⟩))
      rcases hq.lt_or_eq with hq | hq
      · exact (le_iSup₂ (f := fun (q : ℚ≥0) (_ : (q : ℝ≥0) < t) ↦ ‖Y (q : ℝ≥0) ω‖ₑ) q hq).trans (le_max_right _ _)
      · rw [hq]
        exact le_max_left _ _
    have h2 : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ runningSup Y p.1 p.2 := by
      rw [h1]
      exact Measurable.max (measurable_enorm.comp hY.measurable)
        (Measurable.iSup fun q ↦ measurable_indicator_Ioi (measurable_enorm.comp (hY.stronglyAdapted (q : ℝ≥0)).measurable))
    exact h2.ennreal_toReal.stronglyMeasurable
  · refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs using lt_of_lt_of_le ha (hmono ω (le_of_lt hs))
    · dsimp only at hb
      obtain ⟨c, hc1, hc2⟩ := exists_between hb
      have hev : ∀ᶠ s in 𝓝[>] t, |Y s ω| < c :=
        (((hcad ω).isRightContinuous t).abs).eventually (gt_mem_nhds (lt_of_le_of_lt (hle ω t) hc1))
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
      filter_upwards [Ioo_mem_nhdsGT (show t < u from hu)] with s hs
      refine lt_of_le_of_lt ?_ hc2
      have hc0 : 0 ≤ c := ENNReal.toReal_nonneg.trans hc1.le
      refine ENNReal.toReal_le_of_le_ofReal hc0 (iSup₂_le fun r hr ↦ ?_)
      rw [← ofReal_norm, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt r t with hrt | hrt
      · exact ((hle ω r).trans (hmono ω hrt)).trans hc1.le
      · exact le_of_lt (hsub ⟨hrt, hr.trans_lt hs.2⟩)

/-- A predictable process with almost surely càdlàg paths is locally bounded. -/
theorem isLocallyBoundedPredictable_of_isPredictableProcess (h𝓕 : 𝓕.IsCompleteFor P) {V : ℝ≥0 → Ω → ℝ}
    (hV : IsPredictableProcess 𝓕 P V) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ V t ω) : IsLocallyBoundedPredictable 𝓕 P V := by
  refine ⟨hV, ?_⟩
  obtain ⟨W, hW, hVW⟩ := hV
  obtain ⟨Y, -, hYc, hVY⟩ := exists_indistinguishable_of_ae h𝓕
    (stronglyAdapted_of_indistinguishable h𝓕 hW.stronglyAdapted hVW.symm) (p := fun x ↦ IsCadlag x) IsCadlag.const hcad
  have hY : IsStronglyPredictable 𝓕 Y :=
    isStronglyPredictable_of_indistinguishable h𝓕 hW (hVY.symm.trans hVW) fun ω ↦ (hYc ω).isRightContinuous
  obtain ⟨S, hS, hSm, hSrc, hYS⟩ : ∃ S : ℝ≥0 → Ω → ℝ, IsStronglyPredictable 𝓕 S ∧ (∀ ω, Monotone fun t ↦ S t ω) ∧
      (∀ ω, IsRightContinuous fun t ↦ S t ω) ∧ ∀ ω t, |Y t ω| ≤ S t ω := ⟨_, isStronglyPredictable_runningSup hY hYc⟩
  choose σ hσ hσS using fun j : ℕ ↦ (isPredictableTime_level h𝓕 hS hSm hSrc (j : ℝ)).2
  refine ⟨fun n ω ↦ (Finset.range (n + 1)).sup fun j ↦ σ j n ω, ⟨⟨fun n t ↦ ?_, ?_⟩, ?_⟩, fun n ↦ ⟨n, ?_⟩⟩
  · have h1 : {ω | (Finset.range (n + 1)).sup (fun j ↦ σ j n ω) ≤ t} = ⋂ j ∈ Finset.range (n + 1), {ω | σ j n ω ≤ t} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.sup_le_iff, Set.mem_iInter]
    rw [h1]
    exact Finset.measurableSet_biInter _ fun j _ ↦ (hσ j).isStoppingTime n t
  · filter_upwards [ae_all_iff.2 fun j ↦ (hσ j).tendsto] with ω h1
    refine WithTop.tendsto_nhds_top_iff _ |>.2 fun i ↦ ?_
    obtain ⟨j, hj⟩ := exists_nat_gt (S i ω)
    have h2 : (i : WithTop ℝ≥0) < debut {p : ℝ≥0 × Ω | (j : ℝ) ≤ S p.1 p.2} ω :=
      not_le.1 fun h ↦ absurd ((debut_level_le_iff (hSm ω) (hSrc ω) j i).1 h) (not_le.2 hj)
    filter_upwards [(h1 j).eventually (lt_mem_nhds h2), eventually_ge_atTop j] with n hn hjn
    exact hn.trans_le (Finset.le_sup (f := fun j ↦ σ j n ω) (Finset.mem_range.2 (Nat.lt_succ_of_le hjn)))
  · filter_upwards [ae_all_iff.2 fun j ↦ (hσ j).mono] with ω h1 n k hnk
    refine Finset.sup_le fun j hj ↦ (h1 j hnk).trans (Finset.le_sup (f := fun j ↦ σ j k ω) ?_)
    exact Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le (Nat.succ_le_succ hnk))
  · filter_upwards [hVY, ae_all_iff.2 fun j ↦ (hσ j).mono, ae_all_iff.2 fun j ↦ (hσ j).tendsto, ae_all_iff.2 hσS]
      with ω h1 h2 h3 h4 t ht0 ht
    have ht0' : (0 : WithTop ℝ≥0) < t := WithTop.coe_lt_coe.2 ht0
    obtain ⟨j, hj, htj⟩ := (Finset.le_sup_iff (show (⊥ : WithTop ℝ≥0) < t from ht0')).1 ht
    have h5 := h4 j ((ht0'.trans_le htj).trans_le ((h2 j).ge_of_tendsto (h3 j) n)) n t htj
    rw [h1 t]
    refine ((hYS ω t).trans h5.le).trans (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))

end Levels

end Kallenberg.Internal.Semimartingales
