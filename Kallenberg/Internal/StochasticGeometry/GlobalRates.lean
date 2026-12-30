/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.StopPatching
public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity
-- opened for the private lemma `isAnnouncedBy_top_const_nat`
import all Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeInfinity
import Kallenberg.Internal.StochasticGeometry.BeforeCriterion
import Kallenberg.Internal.StochasticGeometry.CompactStops
import Kallenberg.StochasticGeometry.ManifoldIntegrals
import Kallenberg.Internal.StochasticGeometry.LifetimeTests
import Kallenberg.Internal.StochasticGeometry.FiniteBracket
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals

/-! # Auxiliary results: Infinite lifetime rate equivalences

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Scalar

/-- Restriction of a time integral to a stopped horizon: integrating up to `min t τ` is integrating
the process masked by `s ≤ τ` on `(0, t]`. -/
private lemma integral_stoppedProcess_eq_integral_indicator
    (g : ℝ≥0 → ℝ) (τ : WithTop ℝ≥0) (t : ℝ≥0) :
    (∫ s in Set.Ioc 0 ((min (t : WithTop ℝ≥0) τ).untopA), g s ∂lebesgueNNReal)
      = ∫ s in Set.Ioc 0 t,
          (if (s : WithTop ℝ≥0) < ⊤ ∧ (s : WithTop ℝ≥0) ≤ τ then g s else 0) ∂lebesgueNNReal := by
  cases τ with
  | top =>
      rw [untopA_min_top]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [ite_eq_left ⟨WithTop.coe_lt_top s, le_top⟩]
  | coe c =>
      rw [untopA_min_coe]
      have hfun : (fun s : ℝ≥0 ↦
          (if (s : WithTop ℝ≥0) < ⊤ ∧ (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0) then g s else 0))
          = (Set.Iic c).indicator g := by
        funext s
        by_cases hs : s ≤ c
        · have hle : (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hs
          rw [ite_eq_left ⟨WithTop.coe_lt_top s, hle⟩]
          exact (Set.indicator_of_mem (s := Set.Iic c) (show s ∈ Set.Iic c from hs) g).symm
        · have hnot : ¬ (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0) := fun h ↦ hs (WithTop.coe_le_coe.mp h)
          rw [ite_eq_right (by
            rintro ⟨-, hle⟩
            exact hnot hle)]
          exact (Set.indicator_of_notMem (s := Set.Iic c) (show s ∉ Set.Iic c from hs) g).symm
      have hset : Set.Ioc (0 : ℝ≥0) (min t c) = Set.Ioc 0 t ∩ Set.Iic c := by
        ext s
        simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic]
        constructor
        · rintro ⟨hs0, hsm⟩
          exact ⟨⟨hs0, hsm.trans (min_le_left _ _)⟩, hsm.trans (min_le_right _ _)⟩
        · rintro ⟨⟨hs0, hst⟩, hsc⟩
          exact ⟨hs0, le_min hst hsc⟩
      rw [hfun, setIntegral_indicator measurableSet_Iic, hset]

/-- On `(0, t]`, if `t ≤ τ`, the mask by `s ≤ τ` is identically `1`. -/
private lemma setLintegral_masked_eq_of_le {g : ℝ≥0 → ℝ} {τ : WithTop ℝ≥0} {t : ℝ≥0}
    (h : (t : WithTop ℝ≥0) ≤ τ) :
    (∫⁻ s in Set.Ioc 0 t,
        ‖if (s : WithTop ℝ≥0) < ⊤ ∧ (s : WithTop ℝ≥0) ≤ τ then g s else 0‖ₑ ∂lebesgueNNReal)
      = ∫⁻ s in Set.Ioc 0 t, ‖g s‖ₑ ∂lebesgueNNReal := by
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hst : (s : WithTop ℝ≥0) ≤ τ :=
    (WithTop.coe_le_coe.mpr hs.2).trans h
  have hslt : (s : WithTop ℝ≥0) < ⊤ := WithTop.coe_lt_top s
  rw [ite_eq_left ⟨hslt, hst⟩]

/-- The lower integral of a masked norm is dominated by the lower integral of the norm. -/
private lemma lintegral_masked_le (g : ℝ≥0 → ℝ) (τ : WithTop ℝ≥0) (t : ℝ≥0) :
    (∫⁻ s in Set.Ioc 0 t,
        ‖if (s : WithTop ℝ≥0) < ⊤ ∧ (s : WithTop ℝ≥0) ≤ τ then g s else 0‖ₑ ∂lebesgueNNReal)
      ≤ ∫⁻ s in Set.Ioc 0 t, ‖g s‖ₑ ∂lebesgueNNReal := by
  refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
  split_ifs with h
  · exact le_rfl
  · simp

end Scalar

section Process

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Global integrability on bounded intervals from integrability of all masked stopped versions. -/
private lemma lintegral_lt_top_of_masked {g : ℝ≥0 → Ω → ℝ} {σ : ℕ → Ω → WithTop ℝ≥0}
    (hσ : IsAnnouncedBy 𝓕 P (fun _ ↦ ⊤) σ)
    (hmask : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t,
        ‖if (s : WithTop ℝ≥0) < ⊤ ∧ (s : WithTop ℝ≥0) ≤ σ n ω then g s ω else 0‖ₑ ∂lebesgueNNReal < ⊤) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖g s ω‖ₑ ∂lebesgueNNReal < ⊤ := by
  filter_upwards [ae_all_iff.2 hmask, hσ.tendsto] with ω hω htop t
  obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have hle : (t : WithTop ℝ≥0) ≤ σ n ω := le_of_lt hn
  rw [← setLintegral_masked_eq_of_le (g := fun s ↦ g s ω) hle]
  exact hω n t

/-- Integrability of a masked process on bounded intervals, by domination. -/
private lemma masked_lintegral_lt_top {g : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0}
    (hfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖g s ω‖ₑ ∂lebesgueNNReal < ⊤) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t,
        ‖if (s : WithTop ℝ≥0) < ⊤ ∧ (s : WithTop ℝ≥0) ≤ σ ω then g s ω else 0‖ₑ ∂lebesgueNNReal < ⊤ := by
  filter_upwards [hfin] with ω hω t
  exact lt_of_le_of_lt (lintegral_masked_le (fun s ↦ g s ω) (σ ω) t) (hω t)

/-- A real function with measurable time sections and finite lower integrals of its norm on every
bounded interval has a continuous primitive. -/
private lemma continuous_integral_of_lintegral_lt_top {g : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ ω, Measurable fun s ↦ g s ω)
    (hfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖g s ω‖ₑ ∂lebesgueNNReal < ⊤) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ ∫ s in Set.Ioc 0 t, g s ω ∂lebesgueNNReal := by
  filter_upwards [hfin] with ω hω
  refine Kallenberg.Internal.StochasticEquations.continuous_integral_Ioc fun t ↦ ?_
  refine ⟨?_, ?_⟩
  · exact (hmeas ω).stronglyMeasurable.aestronglyMeasurable
  · simpa only [HasFiniteIntegral] using hω t

end Process

section ManifoldHelpers

variable {Ω : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [IsManifold I ∞ S] in
/-- Stopping a compensated process at `τ` gives the stopped covariance and the masked integral. -/
private lemma stoppedProcess_compensated_apply {f : C^∞⟮I, S; ℝ⟯} {X : ℝ≥0 → Ω → S} {V : ℝ≥0 → Ω → ℝ}
    {g : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} (t : ℝ≥0) (ω : Ω) :
    stoppedProcess (fun t ω ↦ f (X t ω) - V t ω / 2 -
      ∫ s in Set.Ioc 0 t, g s ω ∂lebesgueNNReal) τ t ω
      = f (stoppedProcess X τ t ω) - stoppedProcess V τ t ω / 2 -
        ∫ s in Set.Ioc 0 t,
          (if (s : WithTop ℝ≥0) < ⊤ ∧ (s : WithTop ℝ≥0) ≤ τ ω then g s ω else 0) ∂lebesgueNNReal := by
  simp only [stoppedProcess]
  rw [integral_stoppedProcess_eq_integral_indicator (fun s ↦ g s ω) (τ ω) t]

end ManifoldHelpers

section General

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- Check of `IsLocalDriftBefore`: for `ζ = ∞` it is `IsLocalDrift`, for progressive rates. -/
theorem isLocalDriftBefore_top_iff (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S)
    {X : ℝ≥0 → Ω → S} {A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)}
    (hA : ∀ f : C^∞⟮I, S; ℝ⟯, IsStronglyProgressive 𝓕 fun t ω ↦ mvfderiv I f (X t ω) (A t ω)) :
    IsLocalDriftBefore D 𝓕 P (fun _ ↦ ⊤) X A ↔ IsLocalDrift D 𝓕 P X A := by
  constructor
  · unfold IsLocalDriftBefore
    rintro ⟨σ, hσ, hstop⟩
    have hX : IsManifoldSemimartingale I 𝓕 P X :=
      (isManifoldSemimartingaleBefore_top_iff h𝓕).1 ⟨σ, hσ, fun n ↦ (hstop n).1⟩
    have hlin : ∀ f : C^∞⟮I, S; ℝ⟯, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ∫⁻ s in Set.Ioc 0 t, ‖mvfderiv I f (X s ω) (A s ω)‖ₑ ∂lebesgueNNReal < ⊤ := fun f ↦
      lintegral_lt_top_of_masked hσ fun n ↦ ((hstop n).2 f).2.1
    refine ⟨hX, hA, hlin, fun f ↦ ?_⟩
    obtain ⟨V, hV⟩ := (exists_isManifoldCovariation_and_unique h𝓕 hX (D.hessian f)).1
    let g : ℝ≥0 → Ω → ℝ := fun s ω ↦ mvfderiv I f (X s ω) (A s ω)
    let M : ℝ≥0 → Ω → ℝ := fun t ω ↦
      f (X t ω) - V t ω / 2 - ∫ s in Set.Ioc 0 t, g s ω ∂lebesgueNNReal
    have hMcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω := by
      filter_upwards [FiniteBracket.continuous_comp hX f, hV.continuous,
        continuous_integral_of_lintegral_lt_top
          (fun ω ↦ measurable_section_of_isStronglyProgressive (hA f) ω) (hlin f)]
        with ω h1 h2 h3
      exact (h1.sub (h2.div_const 2)).sub h3
    have hτ : IsLocalizingSequence 𝓕 σ P :=
      { isStoppingTime := hσ.isStoppingTime, mono := hσ.mono, tendsto_top := hσ.tendsto }
    have hMstop : ∀ n, IsLocalMartingale 𝓕 P (stoppedProcess M (σ n)) := by
      intro n
      obtain ⟨Vn, hVn, hMn⟩ := ((hstop n).2 f).2.2
      have hVstop : IsManifoldCovariation I 𝓕 P (stoppedProcess X (σ n)) (fun x ↦ D.hessian f x)
          (stoppedProcess V (σ n)) :=
        BeforeCriterion.stopBracket h𝓕 hV (hσ.isStoppingTime n)
      have hIndV : Indistinguishable P (stoppedProcess V (σ n)) Vn :=
        (((exists_isManifoldCovariation_and_unique h𝓕 hVn.isManifoldSemimartingale
            (D.hessian f)).2 Vn (stoppedProcess V (σ n)) hVn).1 hVstop).2
      have hIndM : Indistinguishable P
          (fun t ω ↦ f (stoppedProcess X (σ n) t ω) - Vn t ω / 2 -
            ∫ s in Set.Ioc 0 t,
              (if (s : WithTop ℝ≥0) < ⊤ ∧ (s : WithTop ℝ≥0) ≤ σ n ω then g s ω else 0)
                ∂lebesgueNNReal)
          (stoppedProcess M (σ n)) := by
        filter_upwards [hIndV] with ω hω t
        rw [stoppedProcess_compensated_apply (f := f) (X := X) (V := V) (g := g) (τ := σ n) t ω]
        rw [← hω t]
      exact (IsContinuousLocalMartingale.congr h𝓕 hMn hIndM).toIsLocalMartingale
    have hMlm : IsLocalMartingale 𝓕 P M :=
      (isLocalMartingale_iff_forall_stoppedProcess h𝓕
        (hMcont.mono fun ω h ↦ h.isRightContinuous) hτ).2 hMstop
    exact ⟨V, hV, ⟨hMlm, hMcont⟩⟩
  · intro h
    unfold IsLocalDriftBefore
    let σ : ℕ → Ω → WithTop ℝ≥0 := fun (n : ℕ) (_ : Ω) ↦ ((n : ℝ≥0) : WithTop ℝ≥0)
    have hσ : IsAnnouncedBy 𝓕 P (fun _ ↦ ⊤) σ := isAnnouncedBy_top_const_nat
    refine ⟨σ, hσ, fun n ↦ ?_⟩
    refine ⟨LifetimeTests.stop h𝓕 h.isManifoldSemimartingale (hσ.isStoppingTime n), fun f ↦ ?_⟩
    refine ⟨StopPatching.mask h𝓕 hσ n (h.isStronglyProgressive f),
      masked_lintegral_lt_top (h.lintegral_lt_top f), ?_⟩
    obtain ⟨V, hV, hM⟩ := h.exists_covariation f
    refine ⟨stoppedProcess V (σ n),
      BeforeCriterion.stopBracket h𝓕 hV (hσ.isStoppingTime n), ?_⟩
    let g : ℝ≥0 → Ω → ℝ := fun s ω ↦ mvfderiv I f (X s ω) (A s ω)
    have hMstop : IsContinuousLocalMartingale 𝓕 P (stoppedProcess
        (fun t ω ↦ f (X t ω) - V t ω / 2 -
          ∫ s in Set.Ioc 0 t, g s ω ∂lebesgueNNReal) (σ n)) :=
      isContinuousLocalMartingale_stoppedProcess h𝓕 hM (hσ.isStoppingTime n)
    have hfun : (fun t ω ↦ f (stoppedProcess X (σ n) t ω) -
        stoppedProcess V (σ n) t ω / 2 -
        ∫ s in Set.Ioc 0 t,
          (if (s : WithTop ℝ≥0) < ⊤ ∧ (s : WithTop ℝ≥0) ≤ σ n ω then g s ω else 0)
            ∂lebesgueNNReal)
        = stoppedProcess (fun t ω ↦ f (X t ω) - V t ω / 2 -
            ∫ s in Set.Ioc 0 t, g s ω ∂lebesgueNNReal) (σ n) := by
      funext t ω
      exact (stoppedProcess_compensated_apply (f := f) (X := X) (V := V) (g := g) (τ := σ n) t ω).symm
    rw [hfun]
    exact hMstop

/-- Check of `IsLocalDiffusionRateBefore`: for `ζ = ∞` it is `IsLocalDiffusionRate`, for progressive
rates. -/
theorem isLocalDiffusionRateBefore_top_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : ∀ b : SmoothBilinearForm I S, IsStronglyProgressive 𝓕 fun t ω ↦ C t ω (b (X t ω))) :
    IsLocalDiffusionRateBefore I 𝓕 P (fun _ ↦ ⊤) X C ↔ IsLocalDiffusionRate I 𝓕 P X C := by
  constructor
  · unfold IsLocalDiffusionRateBefore
    rintro ⟨hsymm, σ, hσ, hstop⟩
    have hXσ : ∀ n, IsManifoldSemimartingale I 𝓕 P (stoppedProcess X (σ n)) := fun n ↦
      ((hstop n (0 : SmoothBilinearForm I S)).2.2).isManifoldSemimartingale
    have hX : IsManifoldSemimartingale I 𝓕 P X :=
      (isManifoldSemimartingaleBefore_top_iff h𝓕).1 ⟨σ, hσ, hXσ⟩
    have hlin : ∀ b : SmoothBilinearForm I S, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ∫⁻ s in Set.Ioc 0 t, ‖C s ω (b (X s ω))‖ₑ ∂lebesgueNNReal < ⊤ := fun b ↦
      lintegral_lt_top_of_masked hσ fun n ↦ (hstop n b).2.1
    have hτ : IsLocalizingSequence 𝓕 σ P :=
      { isStoppingTime := hσ.isStoppingTime, mono := hσ.mono, tendsto_top := hσ.tendsto }
    refine ⟨hX, fun t ω b b' hbb' ↦ hsymm t ω (WithTop.coe_lt_top t) b b' hbb', hC, hlin, fun b ↦ ?_⟩
    let V : ℝ≥0 → Ω → ℝ := fun t ω ↦
      ∫ s in Set.Ioc 0 t, C s ω (b (X s ω)) ∂lebesgueNNReal
    have hVadapted : Adapted 𝓕 V := fun t ↦
      (Kallenberg.Internal.StochasticEquations.stronglyMeasurable_integral_Ioc_of_isStronglyProgressive
        (hC b) t).measurable
    obtain ⟨W, hW⟩ := (exists_isManifoldCovariation_and_unique h𝓕 hX b).1
    have hInd : Indistinguishable P W V := by
      refine CompactStops.glue hτ fun n ↦ ?_
      let Vn : ℝ≥0 → Ω → ℝ := fun t ω ↦
        ∫ s in Set.Ioc 0 t,
          (if (s : WithTop ℝ≥0) < ⊤ ∧ (s : WithTop ℝ≥0) ≤ σ n ω then
            C s ω (b (X s ω)) else 0) ∂lebesgueNNReal
      have hVn : IsManifoldCovariation I 𝓕 P (stoppedProcess X (σ n)) (fun x ↦ b x) Vn :=
        (hstop n b).2.2
      have hWstop : IsManifoldCovariation I 𝓕 P (stoppedProcess X (σ n)) (fun x ↦ b x)
          (stoppedProcess W (σ n)) :=
        BeforeCriterion.stopBracket h𝓕 hW (hσ.isStoppingTime n)
      have hIndWn : Indistinguishable P (stoppedProcess W (σ n)) Vn :=
        (((exists_isManifoldCovariation_and_unique h𝓕 hVn.isManifoldSemimartingale
            b).2 Vn (stoppedProcess W (σ n)) hVn).1 hWstop).2
      have hEqVn : ∀ t ω, Vn t ω = stoppedProcess V (σ n) t ω := by
        intro t ω
        exact (integral_stoppedProcess_eq_integral_indicator
          (fun s ↦ C s ω (b (X s ω))) (σ n ω) t).symm
      filter_upwards [hIndWn] with ω hω t
      rw [hω t, hEqVn t ω]
    have hVcov : IsManifoldCovariation I 𝓕 P X (fun x ↦ b x) V :=
      ((exists_isManifoldCovariation_and_unique h𝓕 hX b).2 W V hW).2 ⟨hVadapted, hInd.symm⟩
    exact hVcov
  · intro h
    unfold IsLocalDiffusionRateBefore
    let σ : ℕ → Ω → WithTop ℝ≥0 := fun (n : ℕ) (_ : Ω) ↦ ((n : ℝ≥0) : WithTop ℝ≥0)
    have hσ : IsAnnouncedBy 𝓕 P (fun _ ↦ ⊤) σ := isAnnouncedBy_top_const_nat
    refine ⟨fun t ω _ b b' hbb' ↦ h.symm t ω b b' hbb', σ, hσ, fun n b ↦ ?_⟩
    refine ⟨StopPatching.mask h𝓕 hσ n (h.isStronglyProgressive b),
      masked_lintegral_lt_top (h.lintegral_lt_top b), ?_⟩
    have hVstopped : IsManifoldCovariation I 𝓕 P (stoppedProcess X (σ n)) (fun x ↦ b x)
        (stoppedProcess (fun t ω ↦ ∫ s in Set.Ioc 0 t,
          C s ω (b (X s ω)) ∂lebesgueNNReal) (σ n)) :=
      BeforeCriterion.stopBracket h𝓕 (h.isManifoldCovariation b) (hσ.isStoppingTime n)
    have hEq : stoppedProcess (fun t ω ↦ ∫ s in Set.Ioc 0 t,
          C s ω (b (X s ω)) ∂lebesgueNNReal) (σ n)
        = fun t ω ↦ ∫ s in Set.Ioc 0 t,
            (if (s : WithTop ℝ≥0) < ⊤ ∧ (s : WithTop ℝ≥0) ≤ σ n ω then
              C s ω (b (X s ω)) else 0) ∂lebesgueNNReal := by
      funext t ω
      exact integral_stoppedProcess_eq_integral_indicator
        (fun s ↦ C s ω (b (X s ω))) (σ n ω) t
    rw [hEq] at hVstopped
    exact hVstopped

end General

end Kallenberg.Internal.StochasticGeometry
