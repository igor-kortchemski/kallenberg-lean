/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.EMetricSpace.Weak
public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.Compensator.Definitions

/-! # Paths and covariations of continuous local martingales

[kallenberg2021], Chapter 18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions -/

namespace MeasureTheory

section Paths

/-- The total variation of a path on `[0, t]`, as a real number. It is meant for a path of locally
finite variation; it is `0` if the variation is infinite. -/
noncomputable def pathVariation (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (eVariationOn x (Set.Icc 0 t)).toReal

/-- The measure `|dx|` on `ℝ≥0` of a right-continuous path of locally finite variation: the mass of
`(s, t]` is the variation of the path on `[s, t]`, and `{0}` has no mass. -/
noncomputable def pathVariationMeasure (x : ℝ≥0 → ℝ) : Measure ℝ≥0 :=
  pathMeasure (pathVariation x)

/-- The integral `∫_{(0, t]} v dx` with respect to a right-continuous path of locally finite
variation. It is the difference of the integrals for the two nondecreasing paths
`(|x|_t ± (x t - x 0)) / 2`, where `|x|_t` is the variation on `[0, t]`. It is meant for `v`
integrable on `(0, t]` for `|dx|`. -/
noncomputable def pathIntegral (v x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (∫ s in Set.Ioc 0 t, v s ∂pathMeasure fun r ↦ (pathVariation x r + (x r - x 0)) / 2) -
    ∫ s in Set.Ioc 0 t, v s ∂pathMeasure fun r ↦ (pathVariation x r - (x r - x 0)) / 2

end Paths

section Processes

variable {Ω E : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], start of Chapter 18: the running supremum `M*_t = sup_{s ≤ t} |M_s|`, in
`[0, ∞]`. -/
noncomputable def runningSup [NormedAddCommGroup E] (M : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ s ≤ t, ‖M s ω‖ₑ

/-- [kallenberg2021], start of Chapter 18: the supremum `M* = sup_t |M_t|` over all times, in
`[0, ∞]`. -/
noncomputable def totalSup [NormedAddCommGroup E] (M : ℝ≥0 → Ω → E) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t, ‖M t ω‖ₑ

/-- [kallenberg2021], Proposition 18.2: a process has locally finite variation if almost surely its
paths have finite variation on every interval `[0, t]`. -/
def HasLocallyFiniteVariation (P : Measure Ω) (A : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ

/-- [kallenberg2021], start of Chapter 18: a continuous local martingale. The paths are continuous
almost surely. -/
structure IsContinuousLocalMartingale [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M : ℝ≥0 → Ω → E) : Prop extends IsLocalMartingale 𝓕 P M where
  continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω

/-- The process `(V · A)_t = ∫_{(0, t]} V dA` for a process `A` of locally finite variation,
computed for each `ω`. It is meant for `V` integrable on `(0, t]` for `|dA|`. -/
noncomputable def finiteVariationIntegral (V A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  pathIntegral (fun s ↦ V s ω) (fun s ↦ A s ω) t

/-- The process `(V · A)_t = ∫_{(0, t]} V dA`, with values in `[0, ∞]`, for `V ≥ 0` and a
nondecreasing process `A`. -/
noncomputable def increasingIntegral (V : ℝ≥0 → Ω → ℝ≥0∞) (A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc 0 t, V s ω ∂pathMeasure fun s ↦ A s ω

/-- [kallenberg2021], Theorem 18.5: `V` is a covariation process `[M, N]` of `M` and `N`. Almost
surely it is continuous, starts at `0` and has locally finite variation, and `M N - V` is a local
martingale. If `M` and `N` are adapted, so is `V`. -/
structure IsCovariation (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M N V : ℝ≥0 → Ω → ℝ) : Prop where
  continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω
  zero : ∀ᵐ ω ∂P, V 0 ω = 0
  hasLocallyFiniteVariation : HasLocallyFiniteVariation P V
  isLocalMartingale : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω * N t ω - V t ω

open Classical in
/-- [kallenberg2021], Theorem 18.5: a chosen version of the covariation process `[M, N]`; the
quadratic variation `[M]` is `covariation 𝓕 P M M`. The version chosen is continuous, starts at `0`
and has locally finite variation for every `ω`. It is the process `0` if there is no covariation. -/
noncomputable def covariation (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M N : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  if h : ∃ V : ℝ≥0 → Ω → ℝ, IsCovariation 𝓕 P M N V ∧ ∀ ω, (Continuous fun t ↦ V t ω) ∧ V 0 ω = 0 ∧
    LocallyBoundedVariationOn (fun t ↦ V t ω) Set.univ then h.choose else 0

/-- [kallenberg2021], after Lemma 18.10: the class `L(M)` of integrands of a continuous local
martingale `M`: the progressive processes `V` such that almost surely `(V² · [M])_t < ∞` for every
`t`. -/
structure IsMartingaleIntegrand (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M V : ℝ≥0 → Ω → ℝ) : Prop where
  isStronglyProgressive : IsStronglyProgressive 𝓕 V
  lt_top : ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (covariation 𝓕 P M M) t ω < ∞

/-- [kallenberg2021], before Corollary 18.13: `X = M + A` is the canonical decomposition of a
continuous semi-martingale `X`: `M` is a continuous local martingale, and `A` is adapted and, almost
surely, continuous, of locally finite variation and `0` at time `0`. The equality holds almost
surely, at all times together. -/
structure IsContinuousSemimartingaleDecomposition (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X M A : ℝ≥0 → Ω → ℝ) :
    Prop where
  adapted : Adapted 𝓕 X
  isContinuousLocalMartingale : IsContinuousLocalMartingale 𝓕 P M
  adapted_variation : Adapted 𝓕 A
  continuous_variation : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω
  zero_variation : ∀ᵐ ω ∂P, A 0 ω = 0
  hasLocallyFiniteVariation : HasLocallyFiniteVariation P A
  indistinguishable : Indistinguishable P X fun t ω ↦ M t ω + A t ω

/-- [kallenberg2021], before Corollary 18.13: a continuous semi-martingale is a process with a
canonical decomposition. -/
def IsContinuousSemimartingale (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ M A : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P X M A

end Processes

section StepProcesses

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], formula (1) of Chapter 18: a predictable step process
`∑_k η_k 1_{(τ_k, τ_{k+1}]}` with finitely many steps. The optional times `τ_0 ≤ ⋯ ≤ τ_n` may be
infinite, and `η_k` is measurable for the σ-field at `τ_k`. The coefficients are not assumed
bounded. -/
structure StepProcess (𝓕 : Filtration ℝ≥0 m) where
  /-- The number `n` of steps. -/
  length : ℕ
  /-- The times `τ_0 ≤ ⋯ ≤ τ_n`. -/
  time : Fin (length + 1) → Ω → WithTop ℝ≥0
  /-- The coefficients `η_0, …, η_{n-1}`. -/
  coeff : Fin length → Ω → ℝ
  isStoppingTime : ∀ k, IsStoppingTime 𝓕 (time k)
  mono : ∀ ω, Monotone fun k ↦ time k ω
  measurable_coeff : ∀ k, Measurable[(isStoppingTime k.castSucc).ambientSpace] (coeff k)

namespace StepProcess

variable {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], formula (1) of Chapter 18: the values `V_t = ∑_k η_k 1 {τ_k < t ≤ τ_{k+1}}` of
a step process. -/
noncomputable def toProcess (V : StepProcess 𝓕) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k, {ω | V.time k.castSucc ω < t ∧ t ≤ V.time k.succ ω}.indicator (V.coeff k) ω

/-- [kallenberg2021], formula (2) of Chapter 18: the elementary integral
`(V · X)_t = ∑_k η_k (X_{t ∧ τ_{k+1}} - X_{t ∧ τ_k})`. The times `t ∧ τ_k` are finite. -/
noncomputable def integral (V : StepProcess 𝓕) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k, V.coeff k ω * (stoppedProcess X (V.time k.succ) t ω - stoppedProcess X (V.time k.castSucc) t ω)

/-- [kallenberg2021], before Lemma 18.10: the class `𝓔` of the bounded, predictable step processes
`∑_k η_k 1_{(t_k, t_{k+1}]}` whose times `t_k` are deterministic. These times may be infinite. -/
structure IsElementary (V : StepProcess 𝓕) : Prop where
  exists_time_eq : ∀ k, ∃ c : WithTop ℝ≥0, ∀ ω, V.time k ω = c
  bounded : ∃ C : ℝ, ∀ t ω, |V.toProcess t ω| ≤ C

end StepProcess

end StepProcesses

section HilbertSpace

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Lemma 18.4: the class `𝓜²` of `L²`-bounded martingales with almost surely
continuous paths and `M 0 = 0` almost surely. -/
structure IsL2BoundedContinuousMartingale (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) : Prop where
  martingale : Martingale M 𝓕 P
  continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω
  zero : ∀ᵐ ω ∂P, M 0 ω = 0
  bounded : ⨆ t, eLpNorm (M t) 2 P < ∞

/-- [kallenberg2021], Lemma 18.4: the space `𝓜²` as a space of terminal variables. Its elements are
the classes in `L²` of the limits `M_∞ = lim_t M_t`, for `M` in `𝓜²`; the norm is `‖M_∞‖₂`, that of
`L²`. -/
def continuousMartingaleL2 (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {ξ | ∃ M : ℝ≥0 → Ω → ℝ, IsL2BoundedContinuousMartingale 𝓕 P M ∧
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω))}
  zero_mem' := by
    refine ⟨fun _ _ ↦ 0, ⟨martingale_zero _ _ _, ae_of_all _ fun _ ↦ continuous_const, ae_of_all _ fun _ ↦ rfl, ?_⟩, ?_⟩
    · refine lt_of_le_of_lt (iSup_le fun t ↦ ?_) ENNReal.zero_lt_top
      show eLpNorm (0 : Ω → ℝ) 2 P ≤ 0
      simp
    · filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
      rw [hω]
      exact tendsto_const_nhds
  add_mem' := by
    rintro ξ η ⟨M, hM, hξ⟩ ⟨N, hN, hη⟩
    refine ⟨M + N, ⟨hM.martingale.add hN.martingale, ?_, ?_, ?_⟩, ?_⟩
    · filter_upwards [hM.continuous, hN.continuous] with ω h1 h2 using h1.add h2
    · filter_upwards [hM.zero, hN.zero] with ω h1 h2
      simp [h1, h2]
    · refine lt_of_le_of_lt (iSup_le fun t ↦ ?_) (ENNReal.add_lt_top.2 ⟨hM.bounded, hN.bounded⟩)
      exact (eLpNorm_add_le (by norm_num)).trans
        (add_le_add (le_iSup (fun t ↦ eLpNorm (M t) 2 P) t) (le_iSup (fun t ↦ eLpNorm (N t) 2 P) t))
    · filter_upwards [hξ, hη, Lp.coeFn_add ξ η] with ω h1 h2 h3
      rw [h3]
      exact h1.add h2
  smul_mem' := by
    rintro c ξ ⟨M, hM, hξ⟩
    refine ⟨c • M, ⟨hM.martingale.smul c, ?_, ?_, ?_⟩, ?_⟩
    · filter_upwards [hM.continuous] with ω h1 using h1.const_smul c
    · filter_upwards [hM.zero] with ω h1
      simp [h1]
    · refine lt_of_le_of_lt (iSup_le fun t ↦ ?_) (ENNReal.mul_lt_top (enorm_lt_top (x := c)) hM.bounded)
      show eLpNorm (c • M t) 2 P ≤ _
      exact eLpNorm_const_smul_le.trans (mul_le_mul_right (le_iSup (fun t ↦ eLpNorm (M t) 2 P) t) _)
    · filter_upwards [hξ, Lp.coeFn_smul c ξ] with ω h1 h2
      rw [h2]
      exact h1.const_smul c

end HilbertSpace

end MeasureTheory
