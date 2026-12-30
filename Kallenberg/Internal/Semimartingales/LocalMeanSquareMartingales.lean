/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PredictableLeftLimits
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Kallenberg.Internal.Semimartingales.LocallyIntegrableVariation
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.StoppedPaths

/-! # Local L²-martingales: constants, linear space; localization with an integrable supremum

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma eVariationOn_stopped_eq_ofReal_pathVariation {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) {c : ℝ≥0} :
    eVariationOn (fun t : ℝ≥0 ↦ x (min t c) - x 0) Set.univ =
      ENNReal.ofReal (pathVariation x c) := by
  have hsub : eVariationOn (fun t : ℝ≥0 ↦ x (min t c) - x 0) Set.univ =
      eVariationOn (fun t : ℝ≥0 ↦ x (min t c)) Set.univ := by
    simp only [eVariationOn, edist_sub_right]
  rw [hsub, eVariationOn_univ_eq_iSup_Icc]
  have hterm (t : ℝ≥0) : eVariationOn (fun s : ℝ≥0 ↦ x (min s c)) (Set.Icc 0 t) =
      ENNReal.ofReal (pathVariation x (min t c)) := by
    have himg : (fun s : ℝ≥0 ↦ min s c) '' Set.Icc 0 t = Set.Icc 0 (min t c) := by
      ext s
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨zero_le, min_le_min_right c hr.2⟩
      · intro hs
        exact ⟨s, ⟨zero_le, hs.2.trans (min_le_left _ _)⟩, min_eq_left (hs.2.trans (min_le_right _ _))⟩
    rw [show (fun s : ℝ≥0 ↦ x (min s c)) = x ∘ (fun s : ℝ≥0 ↦ min s c) from rfl,
      eVariationOn.comp_eq_of_monotoneOn x (fun s : ℝ≥0 ↦ min s c)
        (fun a _ b _ hab => min_le_min_right c hab), himg]
    exact (ofReal_pathVariation hx (min t c)).symm
  rw [iSup_congr hterm]
  apply le_antisymm
  · refine iSup_le fun t => ?_
    exact ENNReal.ofReal_le_ofReal (monotone_pathVariation hx (min_le_right _ _))
  · have := le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (pathVariation x (min t c))) c
    simpa using this

private lemma leftLim_enorm_le_iSup (f : ℝ≥0 → ℝ) (hcad : IsCadlag f) {c : ℝ≥0} (hc : 0 < c) :
    ‖Function.leftLim f c‖ₑ ≤ ⨆ t, ‖f t‖ₑ := by
  have hne : (𝓝[<] c).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hc⟩
  have htend : Tendsto (fun t => ‖f t‖ₑ) (𝓝[<] c) (𝓝 ‖Function.leftLim f c‖ₑ) := by
    exact (continuous_enorm.tendsto _).comp (hcad.tendsto_nhdsLT_leftLim c)
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  exact le_iSup (fun s : ℝ≥0 => ‖f s‖ₑ) t

private lemma pathVariation_le_add_abs_pathJump {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hcad : IsCadlag x)
    {t : ℝ≥0} {n : ℝ} (hn : 0 ≤ n) (h : ∀ s < t, pathVariation x s ≤ n) :
    pathVariation x t ≤ n + |pathJump x t| := by
  by_cases ht : t = 0
  · subst t
    simp [pathVariation_zero, pathJump_zero, hn]
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hne : (𝓝[Set.Iio t] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have htend : Tendsto x (𝓝[Set.Iio t] t) (𝓝 (Function.leftLim x t)) :=
      hcad.tendsto_nhdsLT_leftLim t
    have hsplit := eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist (s := Set.univ) (f := x)
      (a := t) (l := Function.leftLim x t) (by simpa using hne) (Set.mem_univ t) (by simpa using htend)
    simp only [Set.univ_inter] at hsplit
    have hIcc : Set.Icc (0 : ℝ≥0) t = Set.Iic t := by
      ext s
      simp
    have hbound_io : eVariationOn x (Set.Iio t) ≤ ENNReal.ofReal n := by
      refine iSup_le ?_
      rintro ⟨m, ⟨u, hu, hu_mem⟩⟩
      rcases m with _ | k
      · simp
      · have huk : u (k + 1) < t := hu_mem (k + 1)
        have hmono : MonotoneOn u (Set.Iic (k + 1)) := hu.monotoneOn _
        have hmem : ∀ i ≤ k + 1, u i ∈ Set.Iic (u (k + 1)) := fun i hi => hu hi
        have hsum := eVariationOn.sum_le_of_monotoneOn_Iic (f := x) (n := k + 1) hmono hmem
        refine hsum.trans ?_
        have hIcc' : Set.Icc (0 : ℝ≥0) (u (k + 1)) = Set.Iic (u (k + 1)) := by
          ext s
          simp
        rw [← hIcc', ← ofReal_pathVariation hx (u (k + 1))]
        exact ENNReal.ofReal_le_ofReal (h (u (k + 1)) huk)
    have hed : edist (x t) (Function.leftLim x t) = ENNReal.ofReal |pathJump x t| := by
      rw [edist_dist, Real.dist_eq, pathJump]
    have hmain : ENNReal.ofReal (pathVariation x t) ≤ ENNReal.ofReal (n + |pathJump x t|) := by
      rw [ofReal_pathVariation hx t, hIcc, hsplit, hed]
      calc eVariationOn x (Set.Iio t) + ENNReal.ofReal |pathJump x t|
          ≤ ENNReal.ofReal n + ENNReal.ofReal |pathJump x t| := add_le_add hbound_io le_rfl
        _ = ENNReal.ofReal (n + |pathJump x t|) := by
            rw [← ENNReal.ofReal_add hn (abs_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain

/-- A process in `𝓜²` stopped at an optional time is in `𝓜²`. -/
theorem isL2BoundedMartingale_stoppedProcess [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedMartingale 𝓕 P M)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    IsL2BoundedMartingale 𝓕 P (stoppedProcess M σ) := by
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω :=
    hM.isCadlag.mono fun ω hω => hω.isRightContinuous
  refine ⟨martingale_stoppedProcess_of_rc h𝓕 hM.martingale hrc hσ, ?_, ?_⟩
  · filter_upwards [hM.isCadlag] with ω hω
    exact isCadlag_stoppedPath hω
  · refine lt_of_le_of_lt (iSup_le fun t => ?_) hM.bounded
    have hcond := (integrable_and_stoppedProcess_ae_eq_condExp hM.martingale hrc hσ t).2
    calc eLpNorm (stoppedProcess M σ t) 2 P
        = eLpNorm (P[M t | hσ.ambientSpace]) 2 P := eLpNorm_congr_ae hcond
      _ ≤ eLpNorm (M t) 2 P := eLpNorm_condExp_le_eLpNorm (m := hσ.ambientSpace) (M t) (by norm_num)
      _ ≤ ⨆ s : ℝ≥0, eLpNorm (M s) 2 P := le_iSup (fun s : ℝ≥0 => eLpNorm (M s) 2 P) t

private lemma isL2BoundedMartingale_add {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedMartingale 𝓕 P M) (hN : IsL2BoundedMartingale 𝓕 P N) :
    IsL2BoundedMartingale 𝓕 P (fun t ω ↦ M t ω + N t ω) := by
  refine ⟨hM.martingale.add hN.martingale, ?_, ?_⟩
  · filter_upwards [hM.isCadlag, hN.isCadlag] with ω h1 h2
    exact h1.fun_add h2
  · refine lt_of_le_of_lt (iSup_le fun t => ?_) (ENNReal.add_lt_top.2 ⟨hM.bounded, hN.bounded⟩)
    calc eLpNorm (fun ω ↦ M t ω + N t ω) 2 P
        ≤ eLpNorm (M t) 2 P + eLpNorm (N t) 2 P := eLpNorm_add_le (by norm_num)
      _ ≤ (⨆ s : ℝ≥0, eLpNorm (M s) 2 P) + (⨆ s : ℝ≥0, eLpNorm (N s) 2 P) :=
          add_le_add (le_iSup (fun s : ℝ≥0 ↦ eLpNorm (M s) 2 P) t)
            (le_iSup (fun s : ℝ≥0 ↦ eLpNorm (N s) 2 P) t)

private lemma isL2BoundedMartingale_smul {M : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedMartingale 𝓕 P M) (c : ℝ) :
    IsL2BoundedMartingale 𝓕 P (fun t ω ↦ c * M t ω) := by
  refine ⟨hM.martingale.smul c, ?_, ?_⟩
  · filter_upwards [hM.isCadlag] with ω h
    exact h.continuous_comp (continuous_const.mul continuous_id)
  · refine lt_of_le_of_lt (iSup_le fun t => ?_) (ENNReal.mul_lt_top (enorm_lt_top (x := c)) hM.bounded)
    calc eLpNorm (fun ω ↦ c * M t ω) 2 P
        = eLpNorm (c • M t) 2 P := rfl
      _ ≤ ‖c‖ₑ * eLpNorm (M t) 2 P := eLpNorm_const_smul_le
      _ ≤ ‖c‖ₑ * ⨆ s : ℝ≥0, eLpNorm (M s) 2 P :=
          mul_le_mul_right (le_iSup (fun s : ℝ≥0 ↦ eLpNorm (M s) 2 P) t) _

/-- A process whose stopped processes along a localizing sequence are local `L²`-martingales is a
local `L²`-martingale. -/
theorem isLocalL2Martingale_of_localizing [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : IsLocalizingSequence 𝓕 ρ P)
    (hM : StronglyAdapted 𝓕 M)
    (h : ∀ n, IsLocalL2Martingale 𝓕 P (stoppedProcess M (ρ n))) :
    IsLocalL2Martingale 𝓕 P M := by
  choose σ hσ hσL2 using fun n ↦ (h n).exists_localizing
  obtain ⟨nk, -, hpre⟩ := hρ.isPrelocalizingSequence_inf_extraction hσ
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun i ω ↦ min (ρ i ω) (σ i (nk i) ω)
  let κ : ℕ → Ω → WithTop ℝ≥0 := fun i ω ↦ ⨅ j, ⨅ (_ : j ≥ i), τ j ω
  have hκ : IsLocalizingSequence 𝓕 κ P := hpre.isLocalizingSequence_biInf
  refine ⟨hM, κ, hκ, fun n => ?_⟩
  have hκleτ : ∀ i ω, κ i ω ≤ τ i ω := by
    intro i ω
    exact (iInf_le (fun j => ⨅ (_ : j ≥ i), τ j ω) i).trans
      (iInf_le (fun (_ : i ≥ i) => τ i ω) le_rfl)
  have hκle_ρ : ∀ i ω, κ i ω ≤ ρ i ω := fun i ω => (hκleτ i ω).trans (min_le_left _ _)
  have hκle_σ : ∀ i ω, κ i ω ≤ σ i (nk i) ω := fun i ω => (hκleτ i ω).trans (min_le_right _ _)
  have hinner : IsL2BoundedMartingale 𝓕 P
      (stoppedProcess (stoppedProcess M (ρ n)) (σ n (nk n))) := hσL2 n (nk n)
  have hstoppedL2 := isL2BoundedMartingale_stoppedProcess h𝓕 hinner (hκ.isStoppingTime n)
  have heq : stoppedProcess (stoppedProcess (stoppedProcess M (ρ n)) (σ n (nk n))) (κ n) =
      stoppedProcess M (κ n) := by
    rw [stoppedProcess_stoppedProcess, stoppedProcess_stoppedProcess]
    congr 1
    funext ω
    simp only [Pi.inf_apply]
    rw [inf_eq_left.mpr (hκle_σ n ω), inf_eq_left.mpr (hκle_ρ n ω)]
  rw [heq] at hstoppedL2
  exact hstoppedL2

/-- A local martingale whose centered values are dominated by an integrable function is a
martingale. -/
theorem martingale_of_isLocalMartingale_of_abs_le_integrable [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    {G : Ω → ℝ} (hG : Integrable G P) (hM0 : Integrable (M 0) P)
    (hbound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |M t ω - M 0 ω| ≤ G ω) :
    Martingale M 𝓕 P := by
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω - M 0 ω
  have hL : IsLocalMartingale 𝓕 P L := Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.sub_initial hM
  have hboundL : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖L t ω‖ ≤ G ω := by
    filter_upwards [hbound] with ω hω t
    simpa [L, Real.norm_eq_abs] using hω t
  have hLm : Martingale L 𝓕 P := by
    obtain ⟨τ, hτ, hmart⟩ := hL.exists_localizing
    have hstop_mart : ∀ n : ℕ, Martingale (stoppedProcess L (τ n)) 𝓕 P := by
      intro n
      simpa [L] using hmart n
    refine ⟨hL.stronglyAdapted, fun i j hij => ?_⟩
    have hli_int : Integrable (L i) P :=
      hG.mono' ((hL.stronglyAdapted i).mono (𝓕.le i)).aestronglyMeasurable (by
        filter_upwards [hboundL] with ω hω
        exact hω i)
    have hbound_fs : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖stoppedProcess L (τ n) j ω‖ ≤ G ω := by
      intro n
      filter_upwards [hboundL] with ω hω
      exact hω _
    have hbound_gs : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖stoppedProcess L (τ n) i ω‖ ≤ G ω := by
      intro n
      filter_upwards [hboundL] with ω hω
      exact hω _
    have hfs_int : ∀ n : ℕ, Integrable (stoppedProcess L (τ n) j) P :=
      fun n => (hstop_mart n).integrable j
    have hgs_int : ∀ n : ℕ, Integrable (stoppedProcess L (τ n) i) P :=
      fun n => (hstop_mart n).integrable i
    have hfs_tend : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => stoppedProcess L (τ n) j ω) atTop (𝓝 (L j ω)) := by
      filter_upwards [hτ.tendsto_top] with ω hω
      refine tendsto_const_nhds.congr' ?_
      have hlt := hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (j : ℝ≥0)))
      filter_upwards [hlt] with n hn
      exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
    have hgs_tend : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => stoppedProcess L (τ n) i ω) atTop (𝓝 (L i ω)) := by
      filter_upwards [hτ.tendsto_top] with ω hω
      refine tendsto_const_nhds.congr' ?_
      have hlt := hω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (i : ℝ≥0)))
      filter_upwards [hlt] with n hn
      exact (stoppedProcess_eq_of_le (le_of_lt hn)).symm
    have hfg : ∀ n : ℕ, P[stoppedProcess L (τ n) j | 𝓕 i] =ᵐ[P] P[stoppedProcess L (τ n) i | 𝓕 i] := by
      intro n
      exact ((hstop_mart n).condExp_ae_eq hij).trans
        (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝓕.le i)
          ((hstop_mart n).stronglyMeasurable i) ((hstop_mart n).integrable i))).symm
    have hcond := tendsto_condExp_unique (μ := P) (m := 𝓕 i)
      (fun n : ℕ => stoppedProcess L (τ n) j) (fun n : ℕ => stoppedProcess L (τ n) i)
      (L j) (L i) hfs_int hgs_int hfs_tend hgs_tend G hG G hG hbound_fs hbound_gs hfg
    exact hcond.trans (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝓕.le i)
      (hL.stronglyAdapted i) hli_int))
  have hconst : Martingale (fun (_ : ℝ≥0) (ω : Ω) ↦ M 0 ω) 𝓕 P :=
    martingale_const_fun 𝓕 P (hM.stronglyAdapted 0) hM0
  have hsum : Martingale (fun t ω ↦ L t ω + M 0 ω) 𝓕 P := hLm.add hconst
  refine hsum.congr hM.stronglyAdapted fun t => ?_
  filter_upwards with ω
  simp [L]

/-- For a càdlàg local martingale, there is a localizing sequence `ρ n ≤ n` for which
`M^{ρ n} - M_0` is a martingale and its total supremum is integrable. -/
theorem exists_isLocalizingSequence_integrable_iSup [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 ρ P ∧
      (∀ n ω, ρ n ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)) ∧
      (∀ n, Martingale (fun t ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω) 𝓕 P) ∧
      ∀ n, ∫⁻ ω, totalSup (fun t ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω) ω ∂P < ∞ := by
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω - M 0 ω
  have hLcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω := by
    filter_upwards [hcad] with ω hω
    exact hω.fun_sub (IsCadlag.const (c := M 0 ω))
  have hLad : Adapted 𝓕 L := fun t => (hM.stronglyAdapted t).measurable.sub (((hM.stronglyAdapted 0).mono (𝓕.mono zero_le)).measurable)
  let ε : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ debut {p : ℝ≥0 × Ω | (n : ℝ) < ‖L p.1 p.2‖} ω
  obtain ⟨hε, hεbound⟩ := isLocalizingSequence_firstExit h𝓕 hLad hLcad
  obtain ⟨σ, hσ, hσmart⟩ := hM.exists_localizing
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n => (σ n ⊓ (fun _ => ((n : ℝ≥0) : WithTop ℝ≥0))) ⊓ ε n
  have hnat : IsLocalizingSequence 𝓕 (fun n : ℕ => (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0))) P :=
    isLocalizingSequence_natCast 𝓕 P
  have hρ : IsLocalizingSequence 𝓕 ρ P := (hσ.min hnat).min hε
  refine ⟨ρ, hρ, ?_, ?_, ?_⟩
  · intro n ω
    exact (inf_le_left.trans inf_le_right : ρ n ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0))
  · intro n
    have hρleσ : ρ n ≤ σ n := inf_le_left.trans inf_le_left
    have hρleε : ρ n ≤ ε n := inf_le_right
    have hρlen : ρ n ≤ (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) := inf_le_left.trans inf_le_right
    have hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess M (σ n) t ω - M 0 ω := by
      filter_upwards [hcad] with ω hω
      exact (isRightContinuous_stoppedProcess (M := M) (ω := ω) hω.isRightContinuous (σ n)).continuous_comp₂
        (φ := fun x y ↦ x - y) (IsRightContinuous.const (c := M 0 ω)) continuous_sub
    have hmart := martingale_stoppedProcess_of_rc h𝓕 (hσmart n) hNrc (hρ.isStoppingTime n)
    have heq : stoppedProcess (fun t ω ↦ stoppedProcess M (σ n) t ω - M 0 ω) (ρ n) =
        fun t ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω := by
      funext t ω
      rw [show stoppedProcess (fun t ω ↦ stoppedProcess M (σ n) t ω - M 0 ω) (ρ n) t ω =
          stoppedProcess (stoppedProcess M (σ n)) (ρ n) t ω - M 0 ω from rfl]
      rw [stoppedProcess_stoppedProcess]
      have hinf : (ρ n ⊓ σ n) ω = ρ n ω := by
        exact inf_eq_left.mpr (hρleσ ω)
      rw [stoppedProcess_congr_time hinf t]
    simpa [heq] using hmart
  · intro n
    have hρleσ : ρ n ≤ σ n := inf_le_left.trans inf_le_left
    have hρleε : ρ n ≤ ε n := inf_le_right
    have hρlen : ρ n ≤ (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) := inf_le_left.trans inf_le_right
    have hlim : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ‖stoppedProcess L (ρ n) t ω‖ₑ ≤ ENNReal.ofReal (n : ℝ) + ‖L ((ρ n ω).untopA) ω‖ₑ := by
      filter_upwards [hεbound n] with ω hωε t
      have hfin : ρ n ω ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hρlen ω)
      by_cases ht : (t : WithTop ℝ≥0) < ρ n ω
      · have hltε : (t : WithTop ℝ≥0) < ε n ω := lt_of_lt_of_le ht (hρleε ω)
        have hnorm : ‖L t ω‖ ≤ (n : ℝ) := hωε t hltε
        have hstop : stoppedProcess L (ρ n) t ω = L t ω := stoppedProcess_eq_of_le (le_of_lt ht)
        rw [hstop]
        have h1 : ‖L t ω‖ₑ ≤ ENNReal.ofReal (n : ℝ) := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hnorm
        exact h1.trans le_self_add
      · have hge : ρ n ω ≤ (t : WithTop ℝ≥0) := le_of_not_gt ht
        have hstop : stoppedProcess L (ρ n) t ω = L ((ρ n ω).untopA) ω := stoppedProcess_eq_of_ge hge
        rw [hstop]
        exact le_add_left le_rfl
    have hSub : (fun t ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω) = stoppedProcess L (ρ n) := by
      funext t ω
      rfl
    have hbound : ∀ᵐ ω ∂P, totalSup (fun t ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω) ω ≤
        ENNReal.ofReal (n : ℝ) + ‖L ((ρ n ω).untopA) ω‖ₑ := by
      filter_upwards [hlim] with ω hω
      rw [show (fun t ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω) = stoppedProcess L (ρ n) from hSub]
      exact iSup_le fun t => hω t
    have hNrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess M (σ n) t ω - M 0 ω := by
      filter_upwards [hcad] with ω hω
      exact (isRightContinuous_stoppedProcess (M := M) (ω := ω) hω.isRightContinuous (σ n)).continuous_comp₂
        (φ := fun x y ↦ x - y) (IsRightContinuous.const (c := M 0 ω)) continuous_sub
    have hInt : Integrable (fun ω ↦ L ((ρ n ω).untopA) ω) P := by
      have hint := (integrable_and_stoppedProcess_ae_eq_condExp (hσmart n) hNrc (hρ.isStoppingTime n) (n : ℝ≥0)).1
      refine hint.congr ?_
      filter_upwards with ω
      have hfin : ρ n ω ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hρlen ω)
      have hmineq : min ((n : ℝ≥0) : WithTop ℝ≥0) (ρ n ω) = ρ n ω :=
        min_eq_right (hρlen ω)
      simp only [stoppedProcess, hmineq]
      have hcoe : (((ρ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) = ρ n ω := by
        rw [WithTop.untopA_eq_untop hfin]
        exact WithTop.coe_untop _ hfin
      have hmin2 : min (((ρ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) (σ n ω) = ((ρ n ω).untopA : WithTop ℝ≥0) := by
        rw [hcoe]
        exact min_eq_left (hρleσ ω)
      simp only [hmin2, L]
      rw [WithTop.untopA_coe_nnreal]
    have hIntNorm : ∫⁻ ω, ‖L ((ρ n ω).untopA) ω‖ₑ ∂P < ∞ := by
      simpa [HasFiniteIntegral] using hInt.hasFiniteIntegral
    calc ∫⁻ ω, totalSup (fun t ω ↦ stoppedProcess M (ρ n) t ω - M 0 ω) ω ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (n : ℝ) + ‖L ((ρ n ω).untopA) ω‖ₑ) ∂P := lintegral_mono_ae hbound
      _ = (∫⁻ ω, ENNReal.ofReal (n : ℝ) ∂P) + ∫⁻ ω, ‖L ((ρ n ω).untopA) ω‖ₑ ∂P :=
          lintegral_add_left' measurable_const.aemeasurable _
      _ < ∞ := by
          rw [lintegral_const]
          have hlt : ENNReal.ofReal (n : ℝ) * P Set.univ < ∞ := by
            rw [measure_univ, mul_one]
            exact ENNReal.ofReal_lt_top
          exact ENNReal.add_lt_top.2 ⟨hlt, hIntNorm⟩

/-- An adapted, a.s. càdlàg process of locally finite variation whose jumps on `(0, ρ n]` grow at
most linearly in the jumps of a càdlàg local martingale has locally integrable variation. -/
theorem hasLocallyIntegrableVariation_of_abs_pathJump_le [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {A L : ℝ≥0 → Ω → ℝ}
    (hA : Adapted 𝓕 A) (hAc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω)
    (hAvar : HasLocallyFiniteVariation P A)
    (hL : IsLocalMartingale 𝓕 P L) (hLc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω)
    {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : IsLocalizingSequence 𝓕 ρ P) {C : ℕ → ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω →
      |pathJump (fun s ↦ A s ω) t| ≤ C n * (1 + |pathJump (fun s ↦ L s ω) t|)) :
    HasLocallyIntegrableVariation 𝓕 P A := by
  classical
  let N : Set Ω := {ω | ¬ IsCadlag fun t ↦ A t ω} ∪
    {ω | ¬ LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ}
  have hNac : P {ω | ¬ IsCadlag fun t ↦ A t ω} = 0 := by
    rw [ae_iff] at hAc
    simpa using hAc
  have hAvar_ae : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ := hAvar
  have hNvar : P {ω | ¬ LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ} = 0 := by
    rw [ae_iff] at hAvar_ae
    simpa using hAvar_ae
  have hN : P N = 0 := measure_union_null hNac hNvar
  have hNmeas : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else A t ω
  have hYad : Adapted 𝓕 Y := by
    intro t
    have hNt : MeasurableSet[𝓕 t] N := 𝓕.mono zero_le N hNmeas
    exact Measurable.ite hNt measurable_const (hA t)
  have hYcad : ∀ ω, IsCadlag fun t ↦ Y t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · have hfun : (fun t ↦ Y t ω) = fun _ ↦ (0 : ℝ) := funext fun t => by simp [Y, hω]
      rw [hfun]
      exact IsCadlag.const
    · have hcadA : IsCadlag fun t ↦ A t ω := by
        by_contra h
        exact hω (Or.inl h)
      simpa [Y, hω] using hcadA
  have hYvar : ∀ ω, LocallyBoundedVariationOn (fun t ↦ Y t ω) Set.univ := by
    intro ω
    by_cases hω : ω ∈ N
    · have hfun : (fun t ↦ Y t ω) = fun _ ↦ (0 : ℝ) := funext fun t => by simp [Y, hω]
      rw [hfun]
      intro a b _ _
      rw [BoundedVariationOn]
      have hzero : eVariationOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) (Set.univ ∩ Set.Icc a b) = 0 := by
        rw [eVariationOn]
        apply le_antisymm
        · refine iSup_le ?_
          rintro ⟨n, u, hu, hus⟩
          simp
        · exact zero_le
      rw [hzero]
      simp
    · have hvarA : LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ := by
        by_contra h
        exact hω (Or.inr h)
      simpa [Y, hω] using hvarA
  have hAY : Indistinguishable P A Y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω
    intro t
    simp [Y, hω]
  have hCY : ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ ρ n ω →
      |pathJump (fun s ↦ Y s ω) t| ≤ C n * (1 + |pathJump (fun s ↦ L s ω) t|) := by
    filter_upwards [hC, hAY] with ω hωC hωAY n t ht htle
    have hfun : (fun s ↦ Y s ω) = fun s ↦ A s ω := funext fun s => (hωAY s).symm
    rw [hfun]
    exact hωC n t ht htle
  have hYliv : HasLocallyIntegrableVariation 𝓕 P Y := by
    let v : ℝ≥0 → Ω → ℝ := fun t ω => pathVariation (fun s ↦ Y s ω) t
    have hvad : Adapted 𝓕 v := adapted_pathVariation hYad (fun ω => (hYcad ω).isRightContinuous)
    have hvcad : ∀ ω, IsCadlag fun t ↦ v t ω := by
      intro ω
      have hvar := hYvar ω
      refine ⟨isRightContinuous_pathVariation hvar (hYcad ω).isRightContinuous, fun t => ?_⟩
      exact ⟨Function.leftLim (fun s => v s ω) t, (monotone_pathVariation hvar).tendsto_leftLim t⟩
    let β : ℕ → Ω → WithTop ℝ≥0 := fun n ω => debut {p : ℝ≥0 × Ω | (n : ℝ) < ‖v p.1 p.2‖} ω
    obtain ⟨hβ, hβbound⟩ := isLocalizingSequence_firstExit h𝓕 hvad (ae_of_all P hvcad)
    obtain ⟨σ, hσloc, hσle, hσmart, hσint⟩ :=
      exists_isLocalizingSequence_integrable_iSup h𝓕 hL hLc
    let τ : ℕ → Ω → WithTop ℝ≥0 := fun n => (β n ⊓ ρ n) ⊓ σ n
    have hτloc : IsLocalizingSequence 𝓕 τ P := (hβ.min hρ).min hσloc
    refine ⟨?_, τ, hτloc, fun n => ?_⟩
    · filter_upwards [hAvar, hAY] with ω hω hωAY
      have hfun : (fun t => Y t ω) = fun t => A t ω := funext fun t => (hωAY t).symm
      rwa [hfun]
    · let M : ℝ := max (C n) 0
      let Tfun : Ω → ℝ≥0∞ := fun ω =>
        totalSup (fun t ω => stoppedProcess L (σ n) t ω - L 0 ω) ω
      have hτβ : τ n ≤ β n := inf_le_left.trans inf_le_left
      have hτρ : τ n ≤ ρ n := inf_le_left.trans inf_le_right
      have hτσ : τ n ≤ σ n := inf_le_right
      have hτn : ∀ ω, τ n ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := fun ω => (hτσ ω).trans (hσle n ω)
      have hτfin : ∀ ω, τ n ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top (by simp) (hτn ω)
      have hbound_ae : ∀ᵐ ω ∂P, eVariationOn (fun t ↦ stoppedProcess Y (τ n) t ω) Set.univ ≤
          ENNReal.ofReal (n : ℝ) + ENNReal.ofReal M * (1 + 2 * Tfun ω) := by
        filter_upwards [hβbound n, hCY, hLc] with ω hβω hCω hLcadω
        have hβv : ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < β n ω → v s ω ≤ (n : ℝ) := by
          intro s hs
          have h := hβω s hs
          rwa [Real.norm_eq_abs, abs_of_nonneg (pathVariation_nonneg _ _)] at h
        let c : ℝ≥0 := (τ n ω).untopA
        have hcCOe : (c : WithTop ℝ≥0) = τ n ω := by
          dsimp only [c]
          rw [WithTop.untopA_eq_untop (hτfin ω)]
          exact WithTop.coe_untop _ (hτfin ω)
        have hc_le_sigma_top : (c : WithTop ℝ≥0) ≤ σ n ω := by
          rw [hcCOe]
          exact hτσ ω
        have hc_le_rho : (c : WithTop ℝ≥0) ≤ ρ n ω := by
          rw [hcCOe]
          exact hτρ ω
        have hc_le_beta : (c : WithTop ℝ≥0) ≤ β n ω := by
          rw [hcCOe]
          exact hτβ ω
        have hstopped_eq : (fun t : ℝ≥0 => stoppedProcess Y (τ n) t ω) =
            fun t : ℝ≥0 => Y (min t c) ω := by
          funext t
          simp only [stoppedProcess]
          have hm : min (t : WithTop ℝ≥0) (τ n ω) = ((min t c : ℝ≥0) : WithTop ℝ≥0) := by
            rw [← hcCOe, WithTop.coe_min]
          rw [hm, WithTop.untopA_coe_nnreal]
        have hcent : eVariationOn (fun t : ℝ≥0 => stoppedProcess Y (τ n) t ω) Set.univ =
            eVariationOn (fun t : ℝ≥0 => Y (min t c) ω - Y 0 ω) Set.univ := by
          rw [hstopped_eq]
          simp only [eVariationOn, edist_sub_right]
        have hvarstopped : eVariationOn (fun t => stoppedProcess Y (τ n) t ω) Set.univ =
            ENNReal.ofReal (pathVariation (fun s => Y s ω) c) := by
          rw [hcent]
          exact eVariationOn_stopped_eq_ofReal_pathVariation (hYvar ω) (c := c)
        have hvc_bound : v c ω ≤ (n : ℝ) + |pathJump (fun s => Y s ω) c| := by
          by_cases hc_beta : (c : WithTop ℝ≥0) < β n ω
          · have hvc_le_n : v c ω ≤ (n : ℝ) := hβv c hc_beta
            have habs : 0 ≤ |pathJump (fun s => Y s ω) c| := abs_nonneg _
            linarith
          · have hceq : (c : WithTop ℝ≥0) = β n ω := le_antisymm hc_le_beta (le_of_not_gt hc_beta)
            exact pathVariation_le_add_abs_pathJump (hYvar ω) (hYcad ω) (Nat.cast_nonneg n)
              (fun s hs => hβv s (by rw [← hceq]; exact WithTop.coe_lt_coe.mpr hs))
        have hYjump_le : |pathJump (fun s => Y s ω) c| ≤
            M * (1 + |pathJump (fun s => L s ω) c|) := by
          by_cases hc0 : c = 0
          · rw [hc0, pathJump_zero]
            have hpos : 0 ≤ M * (1 + |pathJump (fun s => L s ω) 0|) :=
              mul_nonneg (le_max_right _ _) (by positivity)
            simpa using hpos
          · have hcpos : 0 < c := lt_of_le_of_ne zero_le (Ne.symm hc0)
            have hb := hCω n c hcpos hc_le_rho
            have hCle : C n ≤ M := le_max_left _ _
            have hnonneg : 0 ≤ 1 + |pathJump (fun s => L s ω) c| := by positivity
            exact hb.trans (mul_le_mul_of_nonneg_right hCle hnonneg)
        have hLjump_enorm : ENNReal.ofReal |pathJump (fun s => L s ω) c| ≤ 2 * Tfun ω := by
          by_cases hc0 : c = 0
          · rw [hc0, pathJump_zero]
            simp
          · have hcpos : 0 < c := lt_of_le_of_ne zero_le (Ne.symm hc0)
            let Nproc : ℝ≥0 → ℝ := fun t => stoppedProcess L (σ n) t ω - L 0 ω
            have hNcad : IsCadlag Nproc := by
              have hstopcad : IsCadlag fun t => stoppedProcess L (σ n) t ω :=
                isCadlag_stoppedPath hLcadω
              simpa [Nproc] using hstopcad.fun_sub (IsCadlag.const (c := L 0 ω))
            have hNc_eq : Nproc c = L c ω - L 0 ω := by
              simp only [Nproc, stoppedProcess_eq_of_le hc_le_sigma_top]
            have hleft_N : Function.leftLim Nproc c =
                Function.leftLim (fun t => L t ω) c - L 0 ω := by
              have : (𝓝[<] c).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hcpos⟩
              have hLleft : Tendsto (fun t => L t ω) (𝓝[<] c)
                  (𝓝 (Function.leftLim (fun t => L t ω) c)) :=
                hLcadω.tendsto_nhdsLT_leftLim c
              have h1 : Tendsto Nproc (𝓝[<] c)
                  (𝓝 (Function.leftLim (fun t => L t ω) c - L 0 ω)) := by
                refine (hLleft.sub tendsto_const_nhds).congr' ?_
                filter_upwards [self_mem_nhdsWithin] with s hs
                have hsσ : (s : WithTop ℝ≥0) ≤ σ n ω :=
                  le_of_lt (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs) hc_le_sigma_top)
                simp only [Nproc, stoppedProcess_eq_of_le hsσ]
              exact tendsto_nhds_unique (hNcad.tendsto_nhdsLT_leftLim c) h1
            have hpathjump_eq : pathJump (fun s => L s ω) c =
                Nproc c - Function.leftLim Nproc c := by
              rw [pathJump, hleft_N, hNc_eq]
              ring
            have hTc_le : ‖Nproc c‖ₑ ≤ Tfun ω :=
              le_iSup (fun t : ℝ≥0 => ‖Nproc t‖ₑ) c
            have hTleft_le : ‖Function.leftLim Nproc c‖ₑ ≤ Tfun ω :=
              leftLim_enorm_le_iSup Nproc hNcad hcpos
            calc ENNReal.ofReal |pathJump (fun s => L s ω) c|
                = ‖pathJump (fun s => L s ω) c‖ₑ := by
                    rw [← ofReal_norm, Real.norm_eq_abs]
              _ = ‖Nproc c - Function.leftLim Nproc c‖ₑ := by rw [hpathjump_eq]
              _ ≤ ‖Nproc c‖ₑ + ‖Function.leftLim Nproc c‖ₑ := enorm_sub_le
              _ ≤ Tfun ω + Tfun ω := add_le_add hTc_le hTleft_le
              _ = 2 * Tfun ω := by rw [two_mul]
        have hYjump_enorm : ENNReal.ofReal |pathJump (fun s => Y s ω) c| ≤
            ENNReal.ofReal M * (1 + 2 * Tfun ω) := by
          have h1 : ENNReal.ofReal |pathJump (fun s => Y s ω) c| ≤
              ENNReal.ofReal (M * (1 + |pathJump (fun s => L s ω) c|)) :=
            ENNReal.ofReal_le_ofReal hYjump_le
          have hM0 : 0 ≤ M := le_max_right _ _
          have hLabs0 : 0 ≤ |pathJump (fun s => L s ω) c| := abs_nonneg _
          have h2 : ENNReal.ofReal (M * (1 + |pathJump (fun s => L s ω) c|)) =
              ENNReal.ofReal M * ENNReal.ofReal (1 + |pathJump (fun s => L s ω) c|) := by
            rw [ENNReal.ofReal_mul hM0]
          have h3 : ENNReal.ofReal (1 + |pathJump (fun s => L s ω) c|) =
              1 + ENNReal.ofReal |pathJump (fun s => L s ω) c| := by
            rw [ENNReal.ofReal_add zero_le_one hLabs0, ENNReal.ofReal_one]
          calc ENNReal.ofReal |pathJump (fun s => Y s ω) c|
              ≤ ENNReal.ofReal M * ENNReal.ofReal (1 + |pathJump (fun s => L s ω) c|) := by
                  rw [← h2]
                  exact h1
            _ = ENNReal.ofReal M * (1 + ENNReal.ofReal |pathJump (fun s => L s ω) c|) := by
                  rw [h3]
            _ ≤ ENNReal.ofReal M * (1 + 2 * Tfun ω) := by
                  gcongr
        have hv_enorm : ENNReal.ofReal (v c ω) ≤
            ENNReal.ofReal (n : ℝ) + ENNReal.ofReal M * (1 + 2 * Tfun ω) := by
          have h := ENNReal.ofReal_le_ofReal hvc_bound
          rw [ENNReal.ofReal_add (Nat.cast_nonneg n) (abs_nonneg _)] at h
          exact h.trans (add_le_add le_rfl hYjump_enorm)
        rw [hvarstopped]
        exact hv_enorm
      have h1 : ∫⁻ ω, (ENNReal.ofReal (n : ℝ) + ENNReal.ofReal M * (1 + 2 * Tfun ω)) ∂P
          = (∫⁻ ω, ENNReal.ofReal (n : ℝ) ∂P) +
            ∫⁻ ω, ENNReal.ofReal M * (1 + 2 * Tfun ω) ∂P :=
        lintegral_add_left' measurable_const.aemeasurable _
      have h2 : ∫⁻ ω, ENNReal.ofReal M * (1 + 2 * Tfun ω) ∂P
          = ENNReal.ofReal M * ∫⁻ ω, (1 + 2 * Tfun ω) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne
      have h3 : ∫⁻ ω, (1 + 2 * Tfun ω) ∂P
          = (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P) + ∫⁻ ω, (2 : ℝ≥0∞) * Tfun ω ∂P :=
        lintegral_add_left' measurable_const.aemeasurable _
      have h4 : ∫⁻ ω, (2 : ℝ≥0∞) * Tfun ω ∂P = 2 * ∫⁻ ω, Tfun ω ∂P :=
        lintegral_const_mul' 2 Tfun (by norm_num)
      have hInt2 : ∫⁻ ω, (2 : ℝ≥0∞) * Tfun ω ∂P < ∞ := by
        rw [h4]
        exact ENNReal.mul_lt_top (by norm_num) (hσint n)
      have hInt3 : ∫⁻ ω, (1 + 2 * Tfun ω) ∂P < ∞ := by
        rw [h3]
        refine ENNReal.add_lt_top.2 ⟨?_, hInt2⟩
        simp
      have hInt4 : ∫⁻ ω, ENNReal.ofReal M * (1 + 2 * Tfun ω) ∂P < ∞ := by
        rw [h2]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hInt3
      have hInt0 : ∫⁻ ω, ENNReal.ofReal (n : ℝ) ∂P < ∞ := by
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_lt_top
      calc ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess Y (τ n) t ω) Set.univ ∂P
          ≤ ∫⁻ ω, (ENNReal.ofReal (n : ℝ) + ENNReal.ofReal M * (1 + 2 * Tfun ω)) ∂P :=
            lintegral_mono_ae hbound_ae
        _ = (∫⁻ ω, ENNReal.ofReal (n : ℝ) ∂P) +
              ∫⁻ ω, ENNReal.ofReal M * (1 + 2 * Tfun ω) ∂P := h1
        _ < ∞ := ENNReal.add_lt_top.2 ⟨hInt0, hInt4⟩
  exact hasLocallyIntegrableVariation_congr hYliv hAY.symm

/-- Check of `IsLocalL2Martingale`: a variable `ξ` of `𝓕 0` kept constant in time is a local
`L²`-martingale iff it is in `L²`. It is always a local martingale. -/
theorem isLocalL2Martingale_const_iff [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : Measurable[𝓕 0] ξ) :
    IsLocalL2Martingale 𝓕 P (fun _ ↦ ξ) ↔ MemLp ξ 2 P := by
  constructor
  · intro hM
    obtain ⟨τ, -, hbound⟩ := hM.exists_localizing
    have h := (hbound 0).bounded
    have hle : eLpNorm ξ 2 P ≤ ⨆ t : ℝ≥0, eLpNorm (stoppedProcess (fun (_ : ℝ≥0) (ω : Ω) ↦ ξ ω) (τ 0) t) 2 P := by
      simp
    exact memLp_iff.mpr (lt_of_le_of_lt hle h)
  · intro hξLp
    have hξint : Integrable ξ P := hξLp.integrable one_le_two
    have hξstrong : StronglyMeasurable[𝓕 0] ξ := hξ.stronglyMeasurable
    have hconst : IsL2BoundedMartingale 𝓕 P (fun (_ : ℝ≥0) (ω : Ω) ↦ ξ ω) := by
      refine ⟨martingale_const_fun 𝓕 P hξstrong hξint, ?_, ?_⟩
      · exact ae_of_all P fun _ ↦ IsCadlag.const
      · simpa using hξLp.eLpNorm_lt_top
    refine ⟨fun t ↦ (hξ.mono (𝓕.mono zero_le) le_rfl).stronglyMeasurable, fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
    simpa using hconst

/-- [kallenberg2021], start of Chapter 20: a local `L²`-martingale is a local martingale with
regular paths and `M_0` in `L²`, and the local `L²`-martingales form a linear space. -/
theorem isLocalMartingale_and_linear_of_isLocalL2Martingale [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    (hN : IsLocalL2Martingale 𝓕 P N) :
    (IsLocalMartingale 𝓕 P M ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) ∧ MemLp (M 0) 2 P) ∧
      ∀ a b : ℝ, IsLocalL2Martingale 𝓕 P fun t ω ↦ a * M t ω + b * N t ω := by
  obtain ⟨σ, hσ, hσL2⟩ := hM.exists_localizing
  obtain ⟨τ, hτ, hτL2⟩ := hN.exists_localizing
  have h0eq : stoppedProcess M (σ 0) 0 = M 0 :=
    funext fun ω => stoppedProcess_zero_time M (σ 0) ω
  have hM0int : Integrable (M 0) P := by
    simpa [h0eq] using (hσL2 0).martingale.integrable 0
  have hLM : IsLocalMartingale 𝓕 P M := by
    refine ⟨hM.stronglyAdapted, σ, hσ, fun n => ?_⟩
    have hconst : Martingale (fun (_ : ℝ≥0) (ω : Ω) ↦ M 0 ω) 𝓕 P :=
      martingale_const_fun 𝓕 P (hM.stronglyAdapted 0) hM0int
    exact (hσL2 n).martingale.sub hconst
  have hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω :=
    ae_isCadlag_of_forall_stoppedProcess hσ fun n => (hσL2 n).isCadlag
  have hM0lp : MemLp (M 0) 2 P := by
    have h := (hσL2 0).bounded
    have hle : eLpNorm (M 0) 2 P ≤ ⨆ t : ℝ≥0, eLpNorm (stoppedProcess M (σ 0) t) 2 P := by
      simpa [h0eq] using
        le_iSup (fun t : ℝ≥0 ↦ eLpNorm (stoppedProcess M (σ 0) t) 2 P) 0
    exact memLp_iff.mpr (lt_of_le_of_lt hle h)
  refine ⟨⟨hLM, hcad, hM0lp⟩, fun a b => ?_⟩
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n => σ n ⊓ τ n
  have hρ : IsLocalizingSequence 𝓕 ρ P := hσ.min hτ
  refine ⟨fun t => (hM.stronglyAdapted t).const_mul a |>.add ((hN.stronglyAdapted t).const_mul b),
    ρ, hρ, fun n => ?_⟩
  have hMρ : IsL2BoundedMartingale 𝓕 P (stoppedProcess M (ρ n)) := by
    have h := isL2BoundedMartingale_stoppedProcess h𝓕 (hσL2 n) (hτ.isStoppingTime n)
    have heq : stoppedProcess (stoppedProcess M (σ n)) (τ n) = stoppedProcess M (ρ n) := by
      rw [stoppedProcess_stoppedProcess]
      simp [ρ, inf_comm]
    simpa [heq] using h
  have hNρ : IsL2BoundedMartingale 𝓕 P (stoppedProcess N (ρ n)) := by
    have h := isL2BoundedMartingale_stoppedProcess h𝓕 (hτL2 n) (hσ.isStoppingTime n)
    have heq : stoppedProcess (stoppedProcess N (τ n)) (σ n) = stoppedProcess N (ρ n) := by
      rw [stoppedProcess_stoppedProcess]
    simpa [heq] using h
  have hsum := isL2BoundedMartingale_add (isL2BoundedMartingale_smul hMρ a)
    (isL2BoundedMartingale_smul hNρ b)
  have hlin : (fun t ω ↦ a * stoppedProcess M (ρ n) t ω + b * stoppedProcess N (ρ n) t ω) =
      stoppedProcess (fun t ω ↦ a * M t ω + b * N t ω) (ρ n) := by
    funext t ω
    simp only [stoppedProcess]
  simpa [hlin] using hsum

end Kallenberg.Internal.Semimartingales
