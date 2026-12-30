/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.WienerChaos.ProcessVersions
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Auxiliary results: Sequential closure and the core criterion

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

namespace SmoothCore

/-- A raw limit of a sequence of `MemGaussianLp` random elements with vanishing `L^p` error belongs
to `MemGaussianLp`; no measurability of the limit is assumed in advance. -/
theorem memLimit {Ω : Type u} {ι : Type*} {m : MeasurableSpace Ω} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ζ : ι → Ω → ℝ} {P : Measure Ω}
    (hζm : ∀ i, Measurable (ζ i)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : ℕ → Ω → F} {f₀ : Ω → F}
    (hf : ∀ n, MemGaussianLp ζ (f n) p P)
    (hlim : Tendsto (fun n ↦ eLpNorm (fun ω ↦ f n ω - f₀ ω) p P) atTop (𝓝 0)) :
    MemGaussianLp ζ f₀ p P := by
  have _hp_top : p ≠ ∞ := hp_top
  have hfin : ∃ N : ℕ, eLpNorm (fun ω ↦ f N ω - f₀ ω) p P < ∞ := by
    have hlt : ∀ᶠ n in atTop, eLpNorm (fun ω ↦ f n ω - f₀ ω) p P < ∞ :=
      hlim.eventually (eventually_lt_nhds ENNReal.zero_lt_top)
    rw [Filter.eventually_atTop] at hlt
    obtain ⟨N, hN⟩ := hlt
    exact ⟨N, hN N le_rfl⟩
  obtain ⟨N, hN⟩ := hfin
  have hdiffN : MemLp (fun ω ↦ f N ω - f₀ ω) p P := (memLp_iff).2 hN
  have hfN : MemLp (f N) p P := (hf N).1
  have hf₀ : MemLp f₀ p P := by
    have hsub : MemLp (fun ω ↦ f N ω - (f N ω - f₀ ω)) p P := hfN.sub hdiffN
    convert hsub using 1
    funext ω
    simp
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hle : processMeasurableSpace ζ ≤ m := processMeasurableSpace_le hζm
  have hconv : Tendsto (fun n ↦ (hf n).1.toLp (f n)) atTop (𝓝 (hf₀.toLp f₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ f n) (fun n ↦ (hf n).1) f₀ hf₀).2 hlim
  have hclosed : IsClosed
      {x : Lp F p P | AEStronglyMeasurable[processMeasurableSpace ζ] x P} :=
    isClosed_aestronglyMeasurable hle
  have hmem : ∀ᶠ n in atTop,
      (hf n).1.toLp (f n) ∈
        {x : Lp F p P | AEStronglyMeasurable[processMeasurableSpace ζ] x P} := by
    refine Eventually.of_forall fun n ↦ ?_
    have hG := (Kallenberg.Internal.WienerChaos.memGaussianLp_iff_toLp_mem (hf n).1).1 (hf n)
    simpa [ProbabilityTheory.GaussianLp, mem_lpMeas_iff_aestronglyMeasurable] using hG
  have hlimmem : hf₀.toLp f₀ ∈
      {x : Lp F p P | AEStronglyMeasurable[processMeasurableSpace ζ] x P} :=
    hclosed.mem_of_tendsto hconv hmem
  rw [Kallenberg.Internal.WienerChaos.memGaussianLp_iff_toLp_mem hf₀]
  simpa [ProbabilityTheory.GaussianLp, mem_lpMeas_iff_aestronglyMeasurable] using hlimmem

section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Sequential closedness of the `L^p` Malliavin derivative graph, without separability of `H` or a
Gaussian-law hypothesis. -/
theorem closed {ζ : H → Ω → ℝ} {P : Measure Ω} [CompleteSpace H]
    (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (ξs : ℕ → Ω → ℝ) (Us : ℕ → Ω → H) (ξ : Ω → ℝ) (U : Ω → H)
    (hseq : ∀ n, HasMalliavinDerivative ζ P p (ξs n) (Us n))
    (hξlim : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξs n ω - ξ ω) p P) atTop (𝓝 0))
    (hUlim : Tendsto (fun n ↦ eLpNorm (fun ω ↦ Us n ω - U ω) p P) atTop (𝓝 0)) :
    HasMalliavinDerivative ζ P p ξ U := by
  let εs : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hεpos : ∀ n, 0 < εs n := fun n ↦ by
    apply ENNReal.ofReal_pos.mpr
    positivity
  have hεtend : Tendsto εs atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [εs] using ENNReal.tendsto_ofReal h1
  have happrox : ∀ n : ℕ, ∃ (ξ' : ℕ → Ω → ℝ) (U' : ℕ → Ω → H),
      (∀ k, IsSmoothCylinderDerivative ζ (ξ' k) (U' k)) ∧
      Tendsto (fun k ↦ eLpNorm (fun ω ↦ ξ' k ω - ξs n ω) p P) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fun ω ↦ U' k ω - Us n ω) p P) atTop (𝓝 0) :=
    fun n ↦ (hseq n).2.2
  choose ξ' U' hξU' hξlim' hUlim' using happrox
  have hinner : ∀ n : ℕ, ∃ k : ℕ,
      eLpNorm (fun ω ↦ ξ' n k ω - ξs n ω) p P < εs n ∧
      eLpNorm (fun ω ↦ U' n k ω - Us n ω) p P < εs n := by
    intro n
    have h1 : ∀ᶠ k in atTop, eLpNorm (fun ω ↦ ξ' n k ω - ξs n ω) p P < εs n :=
      (hξlim' n).eventually (eventually_lt_nhds (hεpos n))
    have h2 : ∀ᶠ k in atTop, eLpNorm (fun ω ↦ U' n k ω - Us n ω) p P < εs n :=
      (hUlim' n).eventually (eventually_lt_nhds (hεpos n))
    rw [Filter.eventually_atTop] at h1 h2
    obtain ⟨k1, hk1⟩ := h1
    obtain ⟨k2, hk2⟩ := h2
    refine ⟨max k1 k2, ?_⟩
    exact ⟨hk1 _ (le_max_left _ _), hk2 _ (le_max_right _ _)⟩
  choose k hkξ hkU using hinner
  let ξs' : ℕ → Ω → ℝ := fun n ↦ ξ' n (k n)
  let Us' : ℕ → Ω → H := fun n ↦ U' n (k n)
  have hξsmooth : ∀ n, IsSmoothCylinderDerivative ζ (ξs' n) (Us' n) :=
    fun n ↦ hξU' n (k n)
  have hξbound : ∀ n, eLpNorm (fun ω ↦ ξs' n ω - ξ ω) p P ≤
      εs n + eLpNorm (fun ω ↦ ξs n ω - ξ ω) p P := by
    intro n
    have hfun : (fun ω ↦ ξs' n ω - ξ ω) =
        (fun ω ↦ ξs' n ω - ξs n ω) + (fun ω ↦ ξs n ω - ξ ω) := by
      funext ω
      simp [ξs']
    rw [hfun]
    exact (eLpNorm_add_le hp).trans (add_le_add (hkξ n).le le_rfl)
  have hUbound : ∀ n, eLpNorm (fun ω ↦ Us' n ω - U ω) p P ≤
      εs n + eLpNorm (fun ω ↦ Us n ω - U ω) p P := by
    intro n
    have hfun : (fun ω ↦ Us' n ω - U ω) =
        (fun ω ↦ Us' n ω - Us n ω) + (fun ω ↦ Us n ω - U ω) := by
      funext ω
      simp [Us']
    rw [hfun]
    exact (eLpNorm_add_le hp).trans (add_le_add (hkU n).le le_rfl)
  have hξtend : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξs' n ω - ξ ω) p P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hεtend.add hξlim) (fun _ ↦ zero_le) hξbound
  have hUtend : Tendsto (fun n ↦ eLpNorm (fun ω ↦ Us' n ω - U ω) p P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hεtend.add hUlim) (fun _ ↦ zero_le) hUbound
  refine ⟨?_, ?_, ξs', Us', hξsmooth, hξtend, hUtend⟩
  · exact memLimit hζm hp hp_top (fun n ↦ (hseq n).1) hξlim
  · exact memLimit hζm hp hp_top (fun n ↦ (hseq n).2.1) hUlim

end

end SmoothCore

section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], Theorem 21.1, uniqueness: a closed linear relation which contains the smooth
cylinders with their derivatives, and in which they are dense for the graph norm, is the closure of
the smooth graph. -/
theorem eq_hasMalliavinDerivative_of_smooth_dense {ζ : H → Ω → ℝ} {P : Measure Ω} {p : ℝ≥0∞}
    (R : (Ω → ℝ) → (Ω → H) → Prop) (hR : IsClosedLinearMalliavinRelation ζ P p R)
    (hsmooth : ∀ ξ U, IsSmoothCylinderDerivative ζ ξ U → R ξ U)
    (hcore : ∀ ξ U, R ξ U → ∀ ε : ℝ≥0∞, 0 < ε → ∃ η V, IsSmoothCylinderDerivative ζ η V ∧
      eLpNorm (fun ω ↦ η ω - ξ ω) p P < ε ∧ eLpNorm (fun ω ↦ V ω - U ω) p P < ε) :
    R = HasMalliavinDerivative ζ P p := by
  funext ξ U
  apply propext
  constructor
  · intro hRξU
    obtain ⟨hξmem, hUmem⟩ := hR.1 ξ U hRξU
    let εs : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))
    have hεpos : ∀ n, 0 < εs n := fun n ↦ by
      apply ENNReal.ofReal_pos.mpr
      positivity
    have hεtend : Tendsto εs atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [εs] using ENNReal.tendsto_ofReal h1
    have hex : ∀ n, ∃ η V, IsSmoothCylinderDerivative ζ η V ∧
        eLpNorm (fun ω ↦ η ω - ξ ω) p P < εs n ∧
        eLpNorm (fun ω ↦ V ω - U ω) p P < εs n :=
      fun n ↦ hcore ξ U hRξU (εs n) (hεpos n)
    choose η V hηV hηe hVe using hex
    refine ⟨hξmem, hUmem, η, V, hηV, ?_, ?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεtend
        (fun _ ↦ zero_le) (fun n ↦ (hηe n).le)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεtend
        (fun _ ↦ zero_le) (fun n ↦ (hVe n).le)
  · intro hHD
    obtain ⟨ξs, Us, hsm, hξlim, hUlim⟩ := hHD.2.2
    exact hR.2.2.2 ξs Us ξ U (fun n ↦ hsmooth _ _ (hsm n)) hξlim hUlim

end

end

end Kallenberg.Internal.MalliavinCalculus
