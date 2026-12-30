/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.TimeChangedFiltration
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness

/-! # Auxiliary results

[kallenberg2021], 18.24 (i): time change of the canonical decomposition and of the covariation.

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Approximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {τ : ℝ≥0 → Ω → ℝ≥0}

attribute [local simp] WithTop.untopA_coe_nnreal

/-! ### The inverse time change and the local martingale time change -/

/-- The inverse time change `ρ ↦ inf {s ; ρ ≤ τ s}` of a finite time change. -/
private noncomputable def inverseTimeChange (τ : ℝ≥0 → Ω → ℝ≥0) (ρ : Ω → WithTop ℝ≥0) :
    Ω → WithTop ℝ≥0 :=
  debut {p : ℝ≥0 × Ω | ρ p.2 ≤ (τ p.1 p.2 : WithTop ℝ≥0)}

/-- A real time `s` is after the inverse time change of `ρ` iff `ρ ≤ τ s`. -/
private lemma inverseTimeChange_le_iff (hτ : IsFiniteTimeChange 𝓕 τ) (ρ : Ω → WithTop ℝ≥0)
    (s : ℝ≥0) (ω : Ω) :
    inverseTimeChange τ ρ ω ≤ (s : WithTop ℝ≥0) ↔ ρ ω ≤ (τ s ω : WithTop ℝ≥0) := by
  let S : Set (ℝ≥0 × Ω) := {p | ρ p.2 ≤ (τ p.1 p.2 : WithTop ℝ≥0)}
  let T : WithTop ℝ≥0 := inverseTimeChange τ ρ ω
  constructor
  · intro hle
    have hTne : T ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
    let t0 : ℝ≥0 := T.untopA
    have hTcoe : (t0 : WithTop ℝ≥0) = T := coe_untopA_withTop hTne
    have hT_sInf : T = sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | (t, ω) ∈ S}) := rfl
    have ht0_le_s : t0 ≤ s := WithTop.coe_le_coe.1 (by rwa [hTcoe])
    have hrho_t0 : ρ ω ≤ (τ t0 ω : WithTop ℝ≥0) := by
      by_contra hnot
      have hlt : (τ t0 ω : WithTop ℝ≥0) < ρ ω := lt_of_not_ge hnot
      have hEx (n : ℕ) : ∃ r : ℝ≥0, t0 ≤ r ∧ r < t0 + 1 / ((n : ℝ≥0) + 1) ∧ (r, ω) ∈ S := by
        have hb : (t0 : WithTop ℝ≥0) < ((t0 + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0) := by
          rw [WithTop.coe_lt_coe]
          exact lt_add_of_pos_right _ (by positivity)
        have hlt' : sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | (t, ω) ∈ S}) <
            ((t0 + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0) := by
          rwa [← hT_sInf, ← hTcoe]
        obtain ⟨y, hy, hy_lt⟩ := sInf_lt_iff.1 hlt'
        obtain ⟨r, hrS, rfl⟩ := hy
        have ht0_le_r : t0 ≤ r := by
          have hle' : (t0 : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) := by
            rw [hTcoe, hT_sInf]
            exact sInf_le ⟨r, hrS, rfl⟩
          exact WithTop.coe_le_coe.1 hle'
        have hr_lt : r < t0 + 1 / ((n : ℝ≥0) + 1) := WithTop.coe_lt_coe.1 hy_lt
        exact ⟨r, ht0_le_r, hr_lt, hrS⟩
      choose r hr_ge hr_lt hrS using hEx
      have hr_gt : ∀ n, t0 < r n := fun n ↦
        lt_of_le_of_ne (hr_ge n) (fun h ↦ hnot (by rw [h]; exact hrS n))
      have hr_lim : Tendsto r atTop (𝓝 t0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hr_ge (fun n ↦ (hr_lt n).le)
        simpa using (tendsto_const_nhds (x := t0)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      have hτlim : Tendsto (fun n : ℕ ↦ (τ (r n) ω : WithTop ℝ≥0)) atTop
          (𝓝 (τ t0 ω : WithTop ℝ≥0)) := by
        have hcont : ContinuousWithinAt (fun t : ℝ≥0 ↦ τ t ω) (Set.Ioi t0) t0 :=
          hτ.isRightContinuous ω t0
        have hcont' : Tendsto (fun t : ℝ≥0 ↦ (τ t ω : WithTop ℝ≥0)) (𝓝[>] t0)
            (𝓝 (τ t0 ω : WithTop ℝ≥0)) :=
          (WithTop.continuous_coe.tendsto (τ t0 ω)).comp hcont
        have hr_lim' : Tendsto r atTop (𝓝[>] t0) :=
          tendsto_nhdsWithin_iff.2 ⟨hr_lim, .of_forall hr_gt⟩
        exact hcont'.comp hr_lim'
      have hev : ∀ᶠ n in atTop, (τ (r n) ω : WithTop ℝ≥0) < ρ ω :=
        hτlim.eventually (isOpen_Iio.mem_nhds hlt)
      obtain ⟨n, hn⟩ := hev.exists
      exact not_lt_of_ge (hrS n) hn
    exact hrho_t0.trans (WithTop.coe_le_coe.2 (hτ.mono ω ht0_le_s))
  · intro h
    exact sInf_le ⟨s, h, rfl⟩

/-- The inverse time change of an optional time is optional for the time-changed filtration. -/
private lemma isStoppingTime_inverseTimeChange (hτ : IsFiniteTimeChange 𝓕 τ) {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) :
    IsStoppingTime hτ.filtration (inverseTimeChange τ ρ) := by
  intro s
  have hset : {ω | inverseTimeChange τ ρ ω ≤ (s : WithTop ℝ≥0)} =
      {ω | ρ ω ≤ ((τ s ω) : WithTop ℝ≥0)} := by
    ext ω
    exact inverseTimeChange_le_iff hτ ρ s ω
  rw [hset]
  have hmeas := (Kallenberg.measurableSet_ambientSpace_inter_le hρ (hτ.isStoppingTime s)).2.1
  exact hmeas

/-- Stopping a time-changed process at the inverse time change equals composing the stopped original
process with the time change, on a path where the original process is flat on the intervals of the
time change. -/
private lemma stoppedProcess_comp_timeChange_eq {M : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hτ : IsFiniteTimeChange 𝓕 τ)
    (hMflat : ∀ s u, (∀ r < s, τ r ω ≤ u) → u ≤ τ s ω → M u ω = M (τ s ω) ω)
    (ρ : Ω → WithTop ℝ≥0) (s : ℝ≥0) :
    stoppedProcess (fun s ω ↦ M (τ s ω) ω) (inverseTimeChange τ ρ) s ω =
      stoppedProcess M ρ (τ s ω) ω := by
  let κ : WithTop ℝ≥0 := inverseTimeChange τ ρ ω
  have hiff : ∀ u : ℝ≥0, κ ≤ (u : WithTop ℝ≥0) ↔ ρ ω ≤ (τ u ω : WithTop ℝ≥0) :=
    fun u ↦ inverseTimeChange_le_iff hτ ρ u ω
  show M (τ (min (s : WithTop ℝ≥0) κ).untopA ω) ω =
    M (min (τ s ω : WithTop ℝ≥0) (ρ ω)).untopA ω
  by_cases hlt : (s : WithTop ℝ≥0) < κ
  · have hnot : ¬ κ ≤ (s : WithTop ℝ≥0) := not_le_of_gt hlt
    have hnot_rho : ¬ ρ ω ≤ (τ s ω : WithTop ℝ≥0) := by rwa [← hiff s]
    have hτs_lt : (τ s ω : WithTop ℝ≥0) < ρ ω := lt_of_not_ge hnot_rho
    have hmin1 : min (s : WithTop ℝ≥0) κ = (s : WithTop ℝ≥0) := min_eq_left (le_of_lt hlt)
    have hmin2 : min (τ s ω : WithTop ℝ≥0) (ρ ω) = (τ s ω : WithTop ℝ≥0) :=
      min_eq_left (le_of_lt hτs_lt)
    rw [hmin1, hmin2, WithTop.untopA_coe_nnreal, WithTop.untopA_coe_nnreal]
  · have hκs : κ ≤ (s : WithTop ℝ≥0) := le_of_not_gt hlt
    have hrho_le : ρ ω ≤ (τ s ω : WithTop ℝ≥0) := (hiff s).1 hκs
    have hκne : κ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hκs
    have hrhone : ρ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hrho_le
    let κu : ℝ≥0 := κ.untopA
    have hκcoe : (κu : WithTop ℝ≥0) = κ := coe_untopA_withTop hκne
    let ru : ℝ≥0 := (ρ ω).untopA
    have hρcoe : (ru : WithTop ℝ≥0) = ρ ω := coe_untopA_withTop hrhone
    have hmin1 : min (s : WithTop ℝ≥0) κ = κ := min_eq_right hκs
    have hmin2 : min (τ s ω : WithTop ℝ≥0) (ρ ω) = ρ ω := min_eq_right hrho_le
    rw [hmin1, hmin2]
    have hρ_le_τκ : ρ ω ≤ (τ κu ω : WithTop ℝ≥0) := (hiff κu).1 (le_of_eq hκcoe.symm)
    have hru_le : ru ≤ τ κu ω := WithTop.coe_le_coe.1 (by rwa [hρcoe])
    have hleft_le : ∀ r < κu, τ r ω ≤ ru := by
      intro r hr
      have hr_lt_κ : (r : WithTop ℝ≥0) < κ := by
        rw [← hκcoe]
        exact WithTop.coe_lt_coe.2 hr
      have hnot : ¬ κ ≤ (r : WithTop ℝ≥0) := not_le_of_gt hr_lt_κ
      have hnot_rho : ¬ ρ ω ≤ (τ r ω : WithTop ℝ≥0) := by rwa [← hiff r]
      have hτr_lt : (τ r ω : WithTop ℝ≥0) < ρ ω := lt_of_not_ge hnot_rho
      have hle' : (τ r ω : WithTop ℝ≥0) ≤ (ru : WithTop ℝ≥0) := by
        rw [hρcoe]
        exact le_of_lt hτr_lt
      exact WithTop.coe_le_coe.1 hle'
    exact (hMflat κu ru hleft_le hru_le).symm

/-- [kallenberg2021], Theorem 18.24 (i): A continuous local martingale that is flat on the intervals
of a finite time change composes with the time change to a continuous local martingale for the
time-changed filtration. -/
theorem isLocalMartingale_comp_timeChange [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsFiniteTimeChange 𝓕 τ) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hMflat : IsTimeChangeFlat P τ M) :
    IsContinuousLocalMartingale hτ.filtration P (fun s ω ↦ M (τ s ω) ω) := by
  have h𝓖 : hτ.filtration.IsCompleteFor P :=
    (isRightContinuous_and_isCompleteFor_timeChange hτ).2 h𝓕
  obtain ⟨M', hM'ad, hM'cont, hM'ind⟩ :=
    exists_continuous_indistinguishable h𝓕 hM.stronglyAdapted hM.continuous
  have hM'local : IsContinuousLocalMartingale 𝓕 P M' :=
    IsContinuousLocalMartingale.congr h𝓕 hM hM'ind
  have hM'flat : IsTimeChangeFlat P τ M' := by
    filter_upwards [hMflat, hM'ind] with ω hω hMω s u hleft hu
    exact (hMω u).symm.trans ((hω s u hleft hu).trans (hMω (τ s ω)))
  obtain ⟨ρ, hρ, hrec⟩ := exists_isLocalizingSequence_bounded h𝓕 hM'local
  have hmart : ∀ n, Martingale (fun t ω ↦ stoppedProcess M' (ρ n) t ω - M' 0 ω) 𝓕 P :=
    fun n ↦ (hrec n).1
  have hbdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t, |stoppedProcess M' (ρ n) t ω - M' 0 ω| ≤ C :=
    fun n ↦ (hrec n).2
  let κ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ inverseTimeChange τ (ρ n)
  have hκstop : ∀ n, IsStoppingTime hτ.filtration (κ n) := fun n ↦
    isStoppingTime_inverseTimeChange hτ (hρ.isStoppingTime n)
  have hκmono : ∀ᵐ ω ∂P, Monotone fun n ↦ κ n ω := by
    filter_upwards [hρ.mono] with ω hmono n m hnm
    by_cases htop : κ m ω = ⊤
    · simp [htop]
    · let s : ℝ≥0 := (κ m ω).untopA
      have hκm : (s : WithTop ℝ≥0) = κ m ω := coe_untopA_withTop htop
      have hρm : ρ m ω ≤ (τ s ω : WithTop ℝ≥0) :=
        (inverseTimeChange_le_iff hτ (ρ m) s ω).1 (le_of_eq hκm.symm)
      have hρn : ρ n ω ≤ (τ s ω : WithTop ℝ≥0) := (hmono hnm).trans hρm
      have hκn : κ n ω ≤ (s : WithTop ℝ≥0) :=
        (inverseTimeChange_le_iff hτ (ρ n) s ω).2 hρn
      exact hκn.trans (le_of_eq hκm)
  have hκtop : ∀ᵐ ω ∂P, Tendsto (fun n ↦ κ n ω) atTop (𝓝 ⊤) := by
    filter_upwards [hρ.tendsto_top] with ω hω
    rw [WithTop.tendsto_nhds_top_iff]
    intro T
    have hev : ∀ᶠ n in atTop, (τ T ω : WithTop ℝ≥0) < ρ n ω :=
      hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (τ T ω)))
    filter_upwards [hev] with n hn
    refine lt_of_not_ge fun hle ↦ ?_
    exact not_le_of_gt hn ((inverseTimeChange_le_iff hτ (ρ n) T ω).1 hle)
  have hκ : IsLocalizingSequence hτ.filtration κ P :=
    { isStoppingTime := hκstop
      tendsto_top := hκtop
      mono := hκmono }
  have hM_n : ∀ n, Martingale (fun s ω ↦ stoppedProcess (fun s ω ↦ M' (τ s ω) ω) (κ n) s ω -
      (fun s ω ↦ M' (τ s ω) ω) 0 ω) hτ.filtration P := by
    intro n
    obtain ⟨C, hC⟩ := hbdd n
    have hLcont : ∀ ω, Continuous fun t ↦ stoppedProcess M' (ρ n) t ω - M' 0 ω := fun ω ↦
      (continuous_stoppedProcess (hM'cont ω) (ρ n)).sub continuous_const
    have hLn : Martingale (fun s ω ↦ stoppedProcess M' (ρ n) (τ s ω) ω - M' 0 ω)
        hτ.filtration P :=
      martingale_comp_timeChange_of_bounded_continuous hτ (hmart n) hLcont hC
    have hcongr : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        stoppedProcess (fun s ω ↦ M' (τ s ω) ω) (κ n) s ω - M' (τ 0 ω) ω =
          stoppedProcess M' (ρ n) (τ s ω) ω - M' 0 ω := by
      filter_upwards [hM'flat] with ω hω s
      have hstop := stoppedProcess_comp_timeChange_eq hτ hω (ρ n) s
      have h0 : M' (τ 0 ω) ω = M' 0 ω :=
        (hω 0 0 (by intro r hr; exact absurd hr (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ r))) zero_le).symm
      rw [hstop, h0]
    refine Martingale.congr_ae h𝓖 hLn (fun s ↦ ?_)
    filter_upwards [hcongr] with ω hω
    exact (hω s).symm
  have hM'localτ : IsLocalMartingale hτ.filtration P (fun s ω ↦ M' (τ s ω) ω) :=
    ⟨stronglyAdapted_comp_timeChange hτ hM'local.stronglyAdapted hM'cont, κ, hκ, hM_n⟩
  have hM'contτ : IsContinuousLocalMartingale hτ.filtration P (fun s ω ↦ M' (τ s ω) ω) :=
    ⟨hM'localτ, continuous_comp_timeChange_of_flat hτ (.of_forall hM'cont) hM'flat⟩
  refine IsContinuousLocalMartingale.congr h𝓖 hM'contτ ?_
  filter_upwards [hM'ind] with ω hω s
  exact (hω (τ s ω)).symm

/-- Composing an almost surely continuous strongly adapted process with a finite time change yields
a strongly adapted process for the time-changed filtration. -/
theorem stronglyAdapted_comp_timeChange_of_ae_continuous [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsFiniteTimeChange 𝓕 τ) {Y : ℝ≥0 → Ω → ℝ}
    (hY : StronglyAdapted 𝓕 Y) (hYcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) :
    StronglyAdapted hτ.filtration (fun s ω ↦ Y (τ s ω) ω) := by
  obtain ⟨Y', hY'ad, hY'cont, hY'ind⟩ := exists_continuous_indistinguishable h𝓕 hY hYcont
  have h1 : StronglyAdapted hτ.filtration (fun s ω ↦ Y' (τ s ω) ω) :=
    stronglyAdapted_comp_timeChange hτ hY'ad hY'cont
  have h𝓖 : hτ.filtration.IsCompleteFor P :=
    (isRightContinuous_and_isCompleteFor_timeChange hτ).2 h𝓕
  have hcomp_ind : Indistinguishable P (fun s ω ↦ Y' (τ s ω) ω) (fun s ω ↦ Y (τ s ω) ω) := by
    filter_upwards [hY'ind] with ω hω s
    exact (hω (τ s ω)).symm
  exact stronglyAdapted_of_indistinguishable h𝓖 h1 hcomp_ind

/-- [kallenberg2021], Theorem 18.24 (i) (Kazamaki), the decomposition: if `X = M + A` is a
`τ`-continuous semi-martingale for `𝓕`, then `X ∘ τ` is a continuous semi-martingale for `𝓖`, with
canonical decomposition `M ∘ τ + A ∘ τ`. -/
theorem isContinuousSemimartingaleDecomposition_timeChange [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsFiniteTimeChange 𝓕 τ) {X M A : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hXτ : IsTimeChangeContinuous P τ X) :
    IsContinuousSemimartingaleDecomposition hτ.filtration P (fun s ω ↦ X (τ s ω) ω) (fun s ω ↦ M (τ s ω) ω)
      fun s ω ↦ A (τ s ω) ω := by
  obtain ⟨hMflat, hAflat⟩ := ae_flat_of_isTimeChangeContinuous h𝓕 hτ hX hXτ
  refine
    { adapted := (stronglyAdapted_comp_timeChange_of_ae_continuous h𝓕 hτ hX.adapted.stronglyAdapted
        (IsContinuousSemimartingaleDecomposition.continuous hX)).adapted
      isContinuousLocalMartingale :=
        isLocalMartingale_comp_timeChange h𝓕 hτ hX.isContinuousLocalMartingale hMflat
      adapted_variation := (stronglyAdapted_comp_timeChange_of_ae_continuous h𝓕 hτ
        hX.adapted_variation.stronglyAdapted hX.continuous_variation).adapted
      continuous_variation := continuous_comp_timeChange_of_flat hτ hX.continuous_variation hAflat
      zero_variation := by
        filter_upwards [hAflat, hX.zero_variation] with ω hω h0
        exact (hω 0 0 (by intro r hr; exact absurd hr (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ r)))
          zero_le).symm.trans h0
      hasLocallyFiniteVariation :=
        hasLocallyFiniteVariation_comp_timeChange hτ hX.hasLocallyFiniteVariation
      indistinguishable := by
        filter_upwards [hX.indistinguishable] with ω hω s
        exact hω (τ s ω) }

/-! ### Flatness of a covariation on intervals where both semi-martingales are flat -/

/-- The exit indicator of a pair of continuous strongly adapted processes is progressive. -/
private lemma isProgressive_debut_indicator_or {X Y : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hXcont : ∀ ω, Continuous fun t ↦ X t ω)
    (hY : StronglyAdapted 𝓕 Y) (hYcont : ∀ ω, Continuous fun t ↦ Y t ω) (c : ℝ≥0) :
    IsProgressive 𝓕 fun t ω ↦
      ({p : ℝ≥0 × Ω | c ≤ p.1 ∧ (X p.1 p.2 ≠ X c p.2 ∨ Y p.1 p.2 ≠ Y c p.2)}.indicator
        (fun _ ↦ (1 : ℝ)) (t, ω)) := by
  intro t0
  have hSX := measurableSet_timeChangeExit_Iic hX hXcont c t0
  have hSY := measurableSet_timeChangeExit_Iic hY hYcont c t0
  have hS : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t0)]
      {p : Set.Iic t0 × Ω | c ≤ (p.1 : ℝ≥0) ∧ (X p.1 p.2 ≠ X c p.2 ∨ Y p.1 p.2 ≠ Y c p.2)} := by
    have hset : {p : Set.Iic t0 × Ω | c ≤ (p.1 : ℝ≥0) ∧ (X p.1 p.2 ≠ X c p.2 ∨ Y p.1 p.2 ≠ Y c p.2)} =
        {p : Set.Iic t0 × Ω | c ≤ (p.1 : ℝ≥0) ∧ X p.1 p.2 ≠ X c p.2} ∪
        {p : Set.Iic t0 × Ω | c ≤ (p.1 : ℝ≥0) ∧ Y p.1 p.2 ≠ Y c p.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      tauto
    rw [hset]
    exact hSX.union hSY
  have hmeas : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t0)]
      (fun p : Set.Iic t0 × Ω ↦
        if c ≤ (p.1 : ℝ≥0) ∧ (X p.1 p.2 ≠ X c p.2 ∨ Y p.1 p.2 ≠ Y c p.2) then (1 : ℝ) else 0) :=
    Measurable.ite hS measurable_const measurable_const
  convert hmeas using 1
  ext p
  by_cases hp : c ≤ (p.1 : ℝ≥0) ∧ (X p.1 p.2 ≠ X c p.2 ∨ Y p.1 p.2 ≠ Y c p.2) <;>
    simp [Set.indicator, hp]

/-- For continuous canonical decompositions of two semi-martingales and a continuous version of
their covariation, the covariation is almost surely constant on `[c, T_c]`, where `T_c` is the first
time at or after `c` when either semi-martingale differs from its value at `c`. -/
private theorem ae_flat_of_covariation_debut [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X M A Y N B C : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hY : IsContinuousSemimartingaleDecomposition 𝓕 P Y N B) (hC : IsCovariation 𝓕 P M N C)
    (hXcont : ∀ ω, Continuous fun t ↦ X t ω) (hYcont : ∀ ω, Continuous fun t ↦ Y t ω)
    (hMcont : ∀ ω, Continuous fun t ↦ M t ω) (hAcont : ∀ ω, Continuous fun t ↦ A t ω)
    (hNcont : ∀ ω, Continuous fun t ↦ N t ω) (hBcont : ∀ ω, Continuous fun t ↦ B t ω)
    (hCcont : ∀ ω, Continuous fun t ↦ C t ω)
    (hXrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ t : ℝ≥0, Real.toNNReal q ≤ t →
      (t : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | Real.toNNReal q ≤ p.1 ∧ X p.1 p.2 ≠ X (Real.toNNReal q) p.2} ω →
        M t ω = M (Real.toNNReal q) ω ∧ A t ω = A (Real.toNNReal q) ω)
    (hYrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ t : ℝ≥0, Real.toNNReal q ≤ t →
      (t : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | Real.toNNReal q ≤ p.1 ∧ Y p.1 p.2 ≠ Y (Real.toNNReal q) p.2} ω →
        N t ω = N (Real.toNNReal q) ω ∧ B t ω = B (Real.toNNReal q) ω)
    (c : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, c ≤ t →
      (t : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | c ≤ p.1 ∧
        (X p.1 p.2 ≠ X c p.2 ∨ Y p.1 p.2 ≠ Y c p.2)} ω →
        C t ω = C c ω := by
  let S : Set (ℝ≥0 × Ω) := {p | c ≤ p.1 ∧ (X p.1 p.2 ≠ X c p.2 ∨ Y p.1 p.2 ≠ Y c p.2)}
  let T : Ω → WithTop ℝ≥0 := debut S
  let cTime : Ω → WithTop ℝ≥0 := fun _ ↦ (c : WithTop ℝ≥0)
  have hprog : IsProgressive 𝓕 fun t ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (t, ω) :=
    isProgressive_debut_indicator_or hX.adapted.stronglyAdapted hXcont hY.adapted.stronglyAdapted hYcont c
  have hT : IsStoppingTime 𝓕 T := isStoppingTime_debut h𝓕 hprog
  have hcStop : IsStoppingTime 𝓕 cTime := isStoppingTime_const 𝓕 c
  have hc_le_T : ∀ ω, (c : WithTop ℝ≥0) ≤ T ω := fun ω ↦
    le_sInf (by rintro _ ⟨t, ht, rfl⟩; exact WithTop.coe_le_coe.2 ht.1)
  have hT_nmem : ∀ ω, T ω ≠ ⊤ → (T ω).untopA ∉ {t : ℝ≥0 | (t, ω) ∈ S} := by
    intro ω hTne hmem
    let a : ℝ≥0 := (T ω).untopA
    have hTcoe : (a : WithTop ℝ≥0) = T ω := coe_untopA_withTop hTne
    have hca : c ≤ a := hmem.1
    have hne : X a ω ≠ X c ω ∨ Y a ω ≠ Y c ω := hmem.2
    have hca' : c < a := by
      refine lt_of_le_of_ne hca fun h ↦ ?_
      rcases hne with hne | hne
      · exact hne (by rw [h])
      · exact hne (by rw [h])
    have hU : Set.Ioi c ∩ ({t : ℝ≥0 | X t ω ≠ X c ω} ∪ {t : ℝ≥0 | Y t ω ≠ Y c ω}) ∈ 𝓝 a :=
      Filter.inter_mem (Ioi_mem_nhds hca')
        (((isOpen_ne.preimage (hXcont ω)).union (isOpen_ne.preimage (hYcont ω))).mem_nhds hne)
    have hU_lt : Set.Ioi c ∩ ({t : ℝ≥0 | X t ω ≠ X c ω} ∪ {t : ℝ≥0 | Y t ω ≠ Y c ω}) ∈ 𝓝[<] a :=
      mem_inf_of_left hU
    have hneBot : (𝓝[<] a).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, lt_of_le_of_lt zero_le hca'⟩
    obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU_lt
    have hV_lt : V ∩ Set.Iio a ∈ 𝓝[<] a :=
      Filter.inter_mem (mem_inf_of_left hV) self_mem_nhdsWithin
    have hVne : (V ∩ Set.Iio a).Nonempty :=
      @Filter.nonempty_of_mem _ (𝓝[<] a) hneBot _ hV_lt
    obtain ⟨t, htV, hta⟩ := hVne
    have htU : t ∈ Set.Ioi c ∩ ({t : ℝ≥0 | X t ω ≠ X c ω} ∪ {t : ℝ≥0 | Y t ω ≠ Y c ω}) :=
      hVsub ⟨htV, hta⟩
    have htS : (t, ω) ∈ S := ⟨le_of_lt htU.1, htU.2⟩
    have hle : T ω ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t, htS, rfl⟩
    have hlt : (t : WithTop ℝ≥0) < T ω := by
      rw [← hTcoe]
      exact WithTop.coe_lt_coe.2 hta
    exact not_lt_of_ge hle hlt
  have hXYconst : ∀ ω, ∀ t : ℝ≥0, c ≤ t → (t : WithTop ℝ≥0) ≤ T ω →
      X t ω = X c ω ∧ Y t ω = Y c ω := by
    intro ω t hct htT
    have hnotmem : (t, ω) ∉ S := by
      by_cases hlt : (t : WithTop ℝ≥0) < T ω
      · intro hmem
        have hle : T ω ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t, hmem, rfl⟩
        exact not_lt_of_ge hle hlt
      · have htTeq : (t : WithTop ℝ≥0) = T ω := le_antisymm htT (le_of_not_gt hlt)
        have hTne : T ω ≠ ⊤ := by
          rw [← htTeq]
          exact WithTop.coe_ne_top
        have ha_eq : (T ω).untopA = t := by
          apply WithTop.coe_injective
          rw [coe_untopA_withTop hTne, htTeq]
        intro hmem
        exact hT_nmem ω hTne (by rwa [ha_eq])
    constructor
    · by_contra hne
      exact hnotmem ⟨hct, Or.inl hne⟩
    · by_contra hne
      exact hnotmem ⟨hct, Or.inr hne⟩
  -- Local martingale `D = M N - C` and its stopped difference at `T` and `c`.
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω * N t ω - C t ω
  have hDcont : ∀ ω, Continuous fun t ↦ D t ω := fun ω ↦
    ((hMcont ω).mul (hNcont ω)).sub (hCcont ω)
  have hDrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ D t ω :=
    .of_forall fun ω ↦ (hDcont ω).isRightContinuous
  have hDloc : IsLocalMartingale 𝓕 P D := hC.isLocalMartingale
  have hDT : IsLocalMartingale 𝓕 P (stoppedProcess D T) :=
    isLocalMartingale_stoppedProcess h𝓕 hDloc hDrc hT
  have hDc : IsLocalMartingale 𝓕 P (stoppedProcess D cTime) :=
    isLocalMartingale_stoppedProcess h𝓕 hDloc hDrc hcStop
  have hDT_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess D T t ω :=
    .of_forall fun ω ↦ (continuous_stoppedProcess (hDcont ω) T).isRightContinuous
  have hDc_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess D cTime t ω :=
    .of_forall fun ω ↦ (continuous_stoppedProcess (hDcont ω) cTime).isRightContinuous
  have hDstop_loc : IsLocalMartingale 𝓕 P
      (fun t ω ↦ stoppedProcess D T t ω - stoppedProcess D cTime t ω) :=
    IsLocalMartingale.sub h𝓕 hDT hDc hDT_rc hDc_rc
  have hDstop_cont : ∀ᵐ ω ∂P, Continuous fun t ↦
      stoppedProcess D T t ω - stoppedProcess D cTime t ω :=
    .of_forall fun ω ↦ (continuous_stoppedProcess (hDcont ω) T).sub
      (continuous_stoppedProcess (hDcont ω) cTime)
  have hDstop_zero : ∀ᵐ ω ∂P, stoppedProcess D T 0 ω - stoppedProcess D cTime 0 ω = 0 :=
    .of_forall fun ω ↦ by simp
  -- The stopped difference of `D` is the negative of that of `C` on paths where `M` and `N` are flat.
  have hMconst : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, c ≤ t → (t : WithTop ℝ≥0) ≤ T ω →
      M t ω = M c ω ∧ N t ω = N c ω := by
    filter_upwards [hXrat, hYrat] with ω hXω hYω t hct htT
    constructor
    · have hc : ∀ u ∈ Set.Icc c t, X u ω = X t ω := by
        intro u hu
        have hXu := (hXYconst ω u hu.1 (le_trans (WithTop.coe_le_coe.2 hu.2) htT)).1
        have hXt := (hXYconst ω t hct htT).1
        exact hXu.trans hXt.symm
      exact (const_of_debut_flat (hMcont ω) (hAcont ω) hXω (lo := c) (hi := t) hc c ⟨le_rfl, hct⟩).1.symm
    · have hc : ∀ u ∈ Set.Icc c t, Y u ω = Y t ω := by
        intro u hu
        have hYu := (hXYconst ω u hu.1 (le_trans (WithTop.coe_le_coe.2 hu.2) htT)).2
        have hYt := (hXYconst ω t hct htT).2
        exact hYu.trans hYt.symm
      exact (const_of_debut_flat (hNcont ω) (hBcont ω) hYω (lo := c) (hi := t) hc c ⟨le_rfl, hct⟩).1.symm
  have hD_eq_C : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      stoppedProcess D T t ω - stoppedProcess D cTime t ω =
        -1 * (stoppedProcess C T t ω - stoppedProcess C cTime t ω) := by
    filter_upwards [hMconst] with ω hMω t
    have hCstop : ∀ {u : ℝ≥0}, c ≤ u → stoppedProcess C cTime u ω = C c ω := by
      intro u hcu
      show C (min (u : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA ω = C c ω
      rw [min_eq_right (WithTop.coe_le_coe.2 hcu), WithTop.untopA_coe_nnreal]
    have hDstopc : ∀ {u : ℝ≥0}, c ≤ u → stoppedProcess D cTime u ω = D c ω := by
      intro u hcu
      show D (min (u : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA ω = D c ω
      rw [min_eq_right (WithTop.coe_le_coe.2 hcu), WithTop.untopA_coe_nnreal]
    by_cases htc : (t : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)
    · rw [stoppedProcess_eq_of_le (ω := ω) (τ := T) (htc.trans (hc_le_T ω)),
        stoppedProcess_eq_of_le (ω := ω) (τ := cTime) htc,
        stoppedProcess_eq_of_le (ω := ω) (τ := T) (htc.trans (hc_le_T ω)),
        stoppedProcess_eq_of_le (ω := ω) (τ := cTime) htc]
      ring
    · have hct : (c : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := le_of_lt (not_le.1 htc)
      have hct' : c ≤ t := WithTop.coe_le_coe.1 hct
      by_cases htT : (t : WithTop ℝ≥0) ≤ T ω
      · rw [stoppedProcess_eq_of_le (ω := ω) (τ := T) htT, hDstopc hct',
          stoppedProcess_eq_of_le (ω := ω) (τ := T) htT, hCstop hct']
        have hMt := hMω t hct' htT
        change M t ω * N t ω - C t ω - D c ω = -1 * (C t ω - C c ω)
        rw [show D c ω = M c ω * N c ω - C c ω from rfl, hMt.1, hMt.2]
        ring
      · have hTt : T ω < (t : WithTop ℝ≥0) := lt_of_not_ge htT
        have hTne : T ω ≠ ⊤ := ne_top_of_lt hTt
        have hTcoe : ((T ω).untopA : WithTop ℝ≥0) = T ω := coe_untopA_withTop hTne
        have hc_le_Tu : c ≤ (T ω).untopA := WithTop.coe_le_coe.1 (by rw [hTcoe]; exact hc_le_T ω)
        have hTu_le : (T ω).untopA ≤ t := WithTop.coe_le_coe.1 (by rw [hTcoe]; exact le_of_lt hTt)
        have hMt := hMω (T ω).untopA hc_le_Tu (by rw [hTcoe])
        rw [stoppedProcess_eq_of_ge (ω := ω) (τ := T) (le_of_lt hTt), hDstopc hct',
          stoppedProcess_eq_of_ge (ω := ω) (τ := T) (le_of_lt hTt), hCstop hct']
        change D (T ω).untopA ω - D c ω = -1 * (C (T ω).untopA ω - C c ω)
        rw [show D (T ω).untopA ω = M (T ω).untopA ω * N (T ω).untopA ω - C (T ω).untopA ω from rfl,
          show D c ω = M c ω * N c ω - C c ω from rfl, hMt.1, hMt.2]
        ring
  have hCstop_var : HasLocallyFiniteVariation P
      (fun t ω ↦ stoppedProcess C T t ω - stoppedProcess C cTime t ω) :=
    hasLocallyFiniteVariation_sub (HasLocallyFiniteVariation.stoppedProcess hC.hasLocallyFiniteVariation T)
      (HasLocallyFiniteVariation.stoppedProcess hC.hasLocallyFiniteVariation cTime)
  have hDstop_var : HasLocallyFiniteVariation P
      (fun t ω ↦ stoppedProcess D T t ω - stoppedProcess D cTime t ω) :=
    hasLocallyFiniteVariation_congr (hasLocallyFiniteVariation_const_mul hCstop_var (-1))
      (hD_eq_C.mono fun ω hω t ↦ (hω t).symm)
  have hzero := ae_eq_zero_of_isLocalMartingale_of_finiteVariation h𝓕 hDstop_loc hDstop_cont
    hDstop_zero hDstop_var
  filter_upwards [hzero, hMconst] with ω hω hMω t hct htT
  have h1 := hω t
  have hdt : stoppedProcess D T t ω = D t ω := stoppedProcess_eq_of_le (ω := ω) (τ := T) htT
  have hdc : stoppedProcess D cTime t ω = D c ω := by
    show D (min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA ω = D c ω
    rw [min_eq_right (WithTop.coe_le_coe.2 hct), WithTop.untopA_coe_nnreal]
  rw [hdt, hdc] at h1
  have hMt := hMω t hct htT
  change M t ω * N t ω - C t ω - (M c ω * N c ω - C c ω) = 0 at h1
  rw [hMt.1, hMt.2] at h1
  linarith

/-- The rational flatness statement for all rationals at once. -/
private lemma ae_flat_of_debut_all [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X M A : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hXcont : ∀ ω, Continuous fun t ↦ X t ω) :
    ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ t : ℝ≥0, Real.toNNReal q ≤ t →
      (t : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | Real.toNNReal q ≤ p.1 ∧ X p.1 p.2 ≠ X (Real.toNNReal q) p.2} ω →
        M t ω = M (Real.toNNReal q) ω ∧ A t ω = A (Real.toNNReal q) ω := by
  rw [ae_all_iff]
  intro q
  exact ae_flat_of_debut h𝓕 hX hXcont (Real.toNNReal q)

/-- A continuous function that is constant on `[c, T_c]` for every rational `c`, where `T_c` is the
first exit time of a pair `(X, Y)`, is constant on every interval where both `X` and `Y` are
constant. -/
private lemma const_of_debut_flat_single {X Y C : ℝ≥0 → ℝ} {ω : Ω}
    (hCcont : Continuous C)
    (hflat : ∀ q : ℚ, ∀ t : ℝ≥0, Real.toNNReal q ≤ t →
      (t : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | Real.toNNReal q ≤ p.1 ∧
        (X p.1 ≠ X (Real.toNNReal q) ∨ Y p.1 ≠ Y (Real.toNNReal q))} ω →
        C t = C (Real.toNNReal q))
    {lo hi : ℝ≥0} (hc : ∀ u ∈ Set.Icc lo hi, X u = X hi ∧ Y u = Y hi) :
    ∀ u ∈ Set.Icc lo hi, C u = C hi := by
  have hmid : ∀ v : ℝ≥0, lo < v → v ≤ hi → C v = C hi := by
    intro v hlv hvhi
    obtain ⟨q, -, hqv_lo, hqv_v⟩ := (NNReal.lt_iff_exists_rat_btwn lo v).1 hlv
    let c : ℝ≥0 := Real.toNNReal q
    have hc_lo : lo < c := hqv_lo
    have hc_v : c < v := hqv_v
    have hc_hi : c < hi := lt_of_lt_of_le hc_v hvhi
    have hT : (hi : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | c ≤ p.1 ∧
        (X p.1 ≠ X c ∨ Y p.1 ≠ Y c)} ω := by
      refine le_sInf ?_
      rintro _ ⟨t, ht, rfl⟩
      by_contra hlt
      have ht_lt_hi : t < hi := WithTop.coe_lt_coe.1 (not_le.1 hlt)
      have h_t : t ∈ Set.Icc lo hi := ⟨le_trans (le_of_lt hc_lo) ht.1, le_of_lt ht_lt_hi⟩
      have h_c : c ∈ Set.Icc lo hi := ⟨le_of_lt hc_lo, le_of_lt hc_hi⟩
      have hXt := (hc t h_t).1.trans (hc c h_c).1.symm
      have hYt := (hc t h_t).2.trans (hc c h_c).2.symm
      rcases ht.2 with hne | hne
      · exact hne hXt
      · exact hne hYt
    have hCv := hflat q v (le_of_lt hc_v) (le_trans (WithTop.coe_le_coe.2 hvhi) hT)
    have hChi := hflat q hi (le_of_lt hc_hi) hT
    exact hCv.trans hChi.symm
  intro u hu
  by_cases huh : u = hi
  · subst huh
    exact rfl
  · have hlt : u < hi := lt_of_le_of_ne hu.2 huh
    by_cases hlu : lo < u
    · exact hmid u hlu hu.2
    · have hulo : u = lo := le_antisymm (le_of_not_gt hlu) hu.1
      rw [hulo]
      have hlo_lt_hi : lo < hi := by
        rw [← hulo]
        exact hlt
      have h_event : ∀ᶠ v in 𝓝[>] lo, v ∈ Set.Ioc lo hi := by
        have hIoo : Set.Ioo lo hi ∈ 𝓝[>] lo := by
          have h1 : Set.Iio hi ∈ 𝓝 lo := Iio_mem_nhds hlo_lt_hi
          have h2 : Set.Ioi lo ∈ 𝓝[>] lo := self_mem_nhdsWithin
          have h3 : Set.Iio hi ∈ 𝓝[>] lo := mem_inf_of_left h1
          exact Filter.inter_mem h2 h3
        refine Filter.mem_of_superset hIoo ?_
        rintro v ⟨hv1, hv2⟩
        exact ⟨hv1, le_of_lt hv2⟩
      have hC1 : Tendsto C (𝓝[>] lo) (𝓝 (C lo)) :=
        (hCcont.tendsto lo).mono_left nhdsWithin_le_nhds
      have hC2 : Tendsto C (𝓝[>] lo) (𝓝 (C hi)) :=
        Filter.Tendsto.congr' (h_event.mono fun v hv => (hmid v hv.1 hv.2).symm) tendsto_const_nhds
      exact tendsto_nhds_unique hC1 hC2

/-- The covariation of two `τ`-continuous continuous semi-martingales is flat on the intervals of
`τ`. -/
private theorem ae_flat_covariation_timeChange [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsFiniteTimeChange 𝓕 τ)
    {X M A Y N B C : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hY : IsContinuousSemimartingaleDecomposition 𝓕 P Y N B) (hMN : IsCovariation 𝓕 P M N C)
    (hXτ : IsTimeChangeContinuous P τ X) (hYτ : IsTimeChangeContinuous P τ Y) :
    IsTimeChangeFlat P τ C := by
  obtain ⟨M', hM'ad, hM'cont, hM'ind⟩ :=
    exists_continuous_indistinguishable h𝓕 hX.isContinuousLocalMartingale.stronglyAdapted
      hX.isContinuousLocalMartingale.continuous
  obtain ⟨A', hA'ad, hA'cont, hA'ind⟩ :=
    exists_continuous_indistinguishable h𝓕 hX.adapted_variation.stronglyAdapted
      hX.continuous_variation
  obtain ⟨N', hN'ad, hN'cont, hN'ind⟩ :=
    exists_continuous_indistinguishable h𝓕 hY.isContinuousLocalMartingale.stronglyAdapted
      hY.isContinuousLocalMartingale.continuous
  obtain ⟨B', hB'ad, hB'cont, hB'ind⟩ :=
    exists_continuous_indistinguishable h𝓕 hY.adapted_variation.stronglyAdapted
      hY.continuous_variation
  have hCad : StronglyAdapted 𝓕 C :=
    stronglyAdapted_of_isCovariation hX.isContinuousLocalMartingale.stronglyAdapted
      hY.isContinuousLocalMartingale.stronglyAdapted hMN
  obtain ⟨C', hC'ad, hC'cont, hC'ind⟩ :=
    exists_continuous_indistinguishable h𝓕 hCad hMN.continuous
  let X' : ℝ≥0 → Ω → ℝ := fun t ω ↦ M' t ω + A' t ω
  let Y' : ℝ≥0 → Ω → ℝ := fun t ω ↦ N' t ω + B' t ω
  have hX'cont : ∀ ω, Continuous fun t ↦ X' t ω := fun ω ↦ (hM'cont ω).add (hA'cont ω)
  have hY'cont : ∀ ω, Continuous fun t ↦ Y' t ω := fun ω ↦ (hN'cont ω).add (hB'cont ω)
  have hX'dec : IsContinuousSemimartingaleDecomposition 𝓕 P X' M' A' := by
    refine IsContinuousSemimartingaleDecomposition.congr h𝓕 hX ?_ hM'ind hA'ind
    filter_upwards [hX.indistinguishable, hM'ind, hA'ind] with ω hXω hMω hAω t
    rw [hXω t, hMω t, hAω t]
  have hY'dec : IsContinuousSemimartingaleDecomposition 𝓕 P Y' N' B' := by
    refine IsContinuousSemimartingaleDecomposition.congr h𝓕 hY ?_ hN'ind hB'ind
    filter_upwards [hY.indistinguishable, hN'ind, hB'ind] with ω hYω hNω hBω t
    rw [hYω t, hNω t, hBω t]
  have hMN' : IsCovariation 𝓕 P M' N' C' :=
    IsCovariation.congr h𝓕 hMN hM'ind hN'ind hC'ind
  have hX'τ : IsTimeChangeContinuous P τ X' := by
    filter_upwards [hXτ, hX.indistinguishable, hM'ind, hA'ind] with ω hω hXω hMω hAω
    have hpt : ∀ t, X' t ω = X t ω := fun t ↦ by
      rw [hXω t, hMω t, hAω t]
    refine ⟨?_, ?_⟩
    · rw [show (fun t ↦ X' t ω) = fun t ↦ X t ω from funext hpt]
      exact hω.1
    · intro s u hleft hu
      rw [hpt u, hpt (τ s ω)]
      exact hω.2 s u hleft hu
  have hY'τ : IsTimeChangeContinuous P τ Y' := by
    filter_upwards [hYτ, hY.indistinguishable, hN'ind, hB'ind] with ω hω hYω hNω hBω
    have hpt : ∀ t, Y' t ω = Y t ω := fun t ↦ by
      rw [hYω t, hNω t, hBω t]
    refine ⟨?_, ?_⟩
    · rw [show (fun t ↦ Y' t ω) = fun t ↦ Y t ω from funext hpt]
      exact hω.1
    · intro s u hleft hu
      rw [hpt u, hpt (τ s ω)]
      exact hω.2 s u hleft hu
  have hX'rat := ae_flat_of_debut_all h𝓕 hX'dec hX'cont
  have hY'rat := ae_flat_of_debut_all h𝓕 hY'dec hY'cont
  have hCrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ t : ℝ≥0, Real.toNNReal q ≤ t →
      (t : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | Real.toNNReal q ≤ p.1 ∧
        (X' p.1 p.2 ≠ X' (Real.toNNReal q) p.2 ∨ Y' p.1 p.2 ≠ Y' (Real.toNNReal q) p.2)} ω →
        C' t ω = C' (Real.toNNReal q) ω := by
    rw [ae_all_iff]
    intro q
    exact ae_flat_of_covariation_debut h𝓕 hX'dec hY'dec hMN' hX'cont hY'cont hM'cont hA'cont
      hN'cont hB'cont hC'cont hX'rat hY'rat (Real.toNNReal q)
  have hflatC' : IsTimeChangeFlat P τ C' := by
    filter_upwards [hX'τ, hY'τ, hCrat] with ω hXω hYω hCω
    have hconst : ∀ s u, (∀ r < s, τ r ω ≤ u) → u ≤ τ s ω → C' u ω = C' (τ s ω) ω := by
      intro s u hleft hu
      by_cases hs : s = 0
      · subst s
        have hc : ∀ v ∈ Set.Icc (0 : ℝ≥0) (τ 0 ω),
            X' v ω = X' (τ 0 ω) ω ∧ Y' v ω = Y' (τ 0 ω) ω := by
          intro v hv
          exact ⟨hXω.2 0 v (by intro r hr; exact False.elim ((not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ r)) hr)) hv.2,
            hYω.2 0 v (by intro r hr; exact False.elim ((not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ r)) hr)) hv.2⟩
        have huI : u ∈ Set.Icc (0 : ℝ≥0) (τ 0 ω) := ⟨zero_le, hu⟩
        exact const_of_debut_flat_single (hC'cont ω) hCω hc u huI
      · have hpos : 0 < s := pos_iff_ne_zero.mpr hs
        let lo : ℝ≥0 := sSup ((fun r ↦ τ r ω) '' Set.Iio s)
        have hbdd : BddAbove ((fun r ↦ τ r ω) '' Set.Iio s) :=
          ⟨τ s ω, by rintro _ ⟨r, hr, rfl⟩; exact hτ.mono ω hr.le⟩
        have hleft_lo : ∀ r < s, τ r ω ≤ lo := by
          intro r hr
          exact le_csSup hbdd ⟨r, hr, rfl⟩
        have hc : ∀ v ∈ Set.Icc lo (τ s ω),
            X' v ω = X' (τ s ω) ω ∧ Y' v ω = Y' (τ s ω) ω := by
          intro v hv
          exact ⟨hXω.2 s v (fun r hr ↦ (hleft_lo r hr).trans hv.1) hv.2,
            hYω.2 s v (fun r hr ↦ (hleft_lo r hr).trans hv.1) hv.2⟩
        have hu_ge_lo : lo ≤ u := csSup_le ⟨τ 0 ω, ⟨0, hpos, rfl⟩⟩ (by
          rintro _ ⟨r, hr, rfl⟩
          exact hleft r hr)
        have huI : u ∈ Set.Icc lo (τ s ω) := ⟨hu_ge_lo, hu⟩
        exact const_of_debut_flat_single (hC'cont ω) hCω hc u huI
    intro s u hleft hu
    exact hconst s u hleft hu
  filter_upwards [hflatC', hC'ind] with ω hω hCω s u hleft hu
  exact (hCω u).trans ((hω s u hleft hu).trans (hCω (τ s ω)).symm)

/-- [kallenberg2021], Theorem 18.24 (i), the covariation: `[X ∘ τ, Y ∘ τ] = [X, Y] ∘ τ` for
`τ`-continuous semi-martingales. For `Y = X` this is `[X ∘ τ] = [X] ∘ τ`. -/
theorem isSemimartingaleCovariation_timeChange [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsFiniteTimeChange 𝓕 τ) {X Y C : ℝ≥0 → Ω → ℝ}
    (hXτ : IsTimeChangeContinuous P τ X) (hYτ : IsTimeChangeContinuous P τ Y)
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) :
    IsSemimartingaleCovariation hτ.filtration P (fun s ω ↦ X (τ s ω) ω) (fun s ω ↦ Y (τ s ω) ω)
      fun s ω ↦ C (τ s ω) ω := by
  obtain ⟨M, A, N, B, hXdec, hYdec, hMN⟩ := hC
  have hXdecτ := isContinuousSemimartingaleDecomposition_timeChange h𝓕 hτ hXdec hXτ
  have hYdecτ := isContinuousSemimartingaleDecomposition_timeChange h𝓕 hτ hYdec hYτ
  obtain ⟨hMflat, hAflat⟩ := ae_flat_of_isTimeChangeContinuous h𝓕 hτ hXdec hXτ
  obtain ⟨hNflat, hBflat⟩ := ae_flat_of_isTimeChangeContinuous h𝓕 hτ hYdec hYτ
  have hCflat : IsTimeChangeFlat P τ C :=
    ae_flat_covariation_timeChange h𝓕 hτ hXdec hYdec hMN hXτ hYτ
  have hDcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω * N t ω - C t ω := by
    filter_upwards [hXdec.isContinuousLocalMartingale.continuous,
      hYdec.isContinuousLocalMartingale.continuous, hMN.continuous] with ω hMω hNω hCω
    exact (hMω.mul hNω).sub hCω
  have hD : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ M t ω * N t ω - C t ω) :=
    ⟨hMN.isLocalMartingale, hDcont⟩
  have hDflat : IsTimeChangeFlat P τ (fun t ω ↦ M t ω * N t ω - C t ω) := by
    filter_upwards [hMflat, hNflat, hCflat] with ω hMω hNω hCω s u hleft hu
    rw [hMω s u hleft hu, hNω s u hleft hu, hCω s u hleft hu]
  have hMNτ : IsCovariation hτ.filtration P (fun s ω ↦ M (τ s ω) ω) (fun s ω ↦ N (τ s ω) ω)
      (fun s ω ↦ C (τ s ω) ω) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact continuous_comp_timeChange_of_flat hτ hMN.continuous hCflat
    · filter_upwards [hMN.zero, hCflat] with ω h0 hflat
      have hflat0 : C (τ 0 ω) ω = C 0 ω :=
        (hflat 0 0 (by intro r hr; exact False.elim ((not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ r)) hr))
          zero_le).symm
      rw [hflat0]
      exact h0
    · exact hasLocallyFiniteVariation_comp_timeChange hτ hMN.hasLocallyFiniteVariation
    · have hDτ := isLocalMartingale_comp_timeChange h𝓕 hτ hD hDflat
      simpa only [Pi.mul_apply, Pi.sub_apply] using hDτ.toIsLocalMartingale
  exact ⟨fun s ω ↦ M (τ s ω) ω, fun s ω ↦ A (τ s ω) ω, fun s ω ↦ N (τ s ω) ω,
    fun s ω ↦ B (τ s ω) ω, hXdecτ, hYdecτ, hMNτ⟩

end Kallenberg.Internal.StochasticCalculus
