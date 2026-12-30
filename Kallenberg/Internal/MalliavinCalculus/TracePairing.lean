/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.DivergenceClosure
public import Kallenberg.Internal.MalliavinCalculus.AdjointTests
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
import all Kallenberg.Internal.MalliavinCalculus.RankExtension -- for the private helper `inner_toLp`
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict

/-! # Auxiliary results: Transposed trace by closure

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.DivergenceDomain`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}

/-- The inner product of two joint process versions is the expected inner product of their
`L²(μ)`-valued random elements. -/
private lemma inner_process_eq [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : T → Ω → ℝ} {Y Y' : Ω → Lp ℝ 2 μ}
    (hX : IsLpProcessVersion ζ P X Y) (hZ : IsLpProcessVersion ζ P Z Y') :
    inner ℝ (hX.1.toLp (Function.uncurry X)) (hZ.1.toLp (Function.uncurry Z)) =
      ∫ ω, inner ℝ (Y ω) (Y' ω) ∂P := by
  rw [L2.inner_def]
  have hInt : Integrable (fun p : T × Ω ↦ Function.uncurry X p * Function.uncurry Z p)
      (μ.prod P) :=
    hX.1.integrable_mul hZ.1
  have hcongr : (fun p : T × Ω ↦ inner ℝ (hX.1.toLp (Function.uncurry X) p)
      (hZ.1.toLp (Function.uncurry Z) p)) =ᵐ[μ.prod P]
      (fun p : T × Ω ↦ X p.1 p.2 * Z p.1 p.2) := by
    filter_upwards [hX.1.coeFn_toLp, hZ.1.coeFn_toLp] with p hpX hpZ
    rw [hpX, hpZ, Real.inner_apply]
    rfl
  rw [integral_congr_ae hcongr,
    integral_prod_symm (fun p : T × Ω ↦ X p.1 p.2 * Z p.1 p.2) hInt]
  refine integral_congr_ae ?_
  filter_upwards [ProcessRealization.section hX, ProcessRealization.section hZ] with ω hXω hZω
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hXω, hZω] with t htX htZ
  rw [← htX, ← htZ, Real.inner_apply]

/-- The inner product of a joint two-time derivative with the time-swapped joint two-time derivative
is the expected trace pairing. -/
private lemma inner_trace_eq [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {P : Measure Ω} [IsProbabilityMeasure P] {W W' : T → T → Ω → ℝ}
    (hW : MemLp (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2) 2 ((μ.prod μ).prod P))
    (hW' : MemLp (fun p : (T × T) × Ω ↦ W' p.1.1 p.1.2 p.2) 2 ((μ.prod μ).prod P)) :
    inner ℝ (hW.toLp (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2))
      (Lp.compMeasurePreservingₗᵢ ℝ (fun p : (T × T) × Ω ↦ (p.1.swap, p.2))
        (RankExtension.measurePreserving_swapTimes μ P)
        (hW'.toLp (fun p : (T × T) × Ω ↦ W' p.1.1 p.1.2 p.2))) =
      ∫ ω, ∫ p : T × T, W p.1 p.2 ω * W' p.2 p.1 ω ∂(μ.prod μ) ∂P := by
  let σ : Lp ℝ 2 ((μ.prod μ).prod P) →ₗᵢ[ℝ] Lp ℝ 2 ((μ.prod μ).prod P) :=
    Lp.compMeasurePreservingₗᵢ ℝ (fun p : (T × T) × Ω ↦ (p.1.swap, p.2))
      (RankExtension.measurePreserving_swapTimes μ P)
  let F : (T × T) × Ω → ℝ := fun q ↦ W q.1.1 q.1.2 q.2 * W' q.1.2 q.1.1 q.2
  let Wfun' : (T × T) × Ω → ℝ := fun p ↦ W' p.1.1 p.1.2 p.2
  rw [L2.inner_def]
  have hσ_ae : (σ (hW'.toLp Wfun') : (T × T) × Ω → ℝ) =ᵐ[((μ.prod μ).prod P)]
      (fun q : (T × T) × Ω ↦ W' q.1.2 q.1.1 q.2) := by
    have h1 := Lp.coeFn_compMeasurePreserving (hW'.toLp Wfun')
      (RankExtension.measurePreserving_swapTimes μ P)
    have h2 := (RankExtension.measurePreserving_swapTimes μ P).quasiMeasurePreserving.ae_eq_comp hW'.coeFn_toLp
    have h3 : (σ (hW'.toLp Wfun') : (T × T) × Ω → ℝ) =ᵐ[((μ.prod μ).prod P)]
        ⇑(Lp.compMeasurePreserving (fun p : (T × T) × Ω ↦ (p.1.swap, p.2))
          (RankExtension.measurePreserving_swapTimes μ P) (hW'.toLp Wfun')) := by
      rfl
    refine h3.trans (h1.trans (h2.trans ?_))
    exact Filter.Eventually.of_forall fun q => by simp [Function.comp_apply, Prod.swap]
  have hinner_ae : (fun q : (T × T) × Ω ↦
      inner ℝ (hW.toLp (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2) q)
        (σ (hW'.toLp Wfun') q)) =ᵐ[((μ.prod μ).prod P)] F := by
    filter_upwards [hW.coeFn_toLp, hσ_ae] with q hqW hqσ
    rw [hqW, hqσ, Real.inner_apply]
  have hInt : Integrable F ((μ.prod μ).prod P) :=
    (L2.integrable_inner (hW.toLp (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2))
      (σ (hW'.toLp Wfun'))).congr hinner_ae
  rw [integral_congr_ae hinner_ae,
    integral_prod_symm F hInt]

/-- [kallenberg2021], Corollary 21.21: covariance of two divergences on the jointly
square-integrable Sobolev domain. The last term is the integral of `D_s X_t · D_t Y_s` over
`(s, t, ω)`. -/
theorem integral_divergence_mul_divergence [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {X Z : T → Ω → ℝ} {Y Y' : Ω → Lp ℝ 2 μ} {W W' : T → T → Ω → ℝ} {γ γ' : Ω → ℝ}
    (hX : MemMalliavinSobolevProcess ζ P X Y W) (hZ : MemMalliavinSobolevProcess ζ P Z Y' W')
    (hδX : HasDivergence ζ P Y γ) (hδZ : HasDivergence ζ P Y' γ') :
    ∫ ω, γ ω * γ' ω ∂P = (∫ ω, inner ℝ (Y ω) (Y' ω) ∂P) +
      ∫ ω, ∫ p : T × T, W p.1 p.2 ω * W' p.2 p.1 ω ∂(μ.prod μ) ∂P := by
  have hX0 : ∀ᵐ p ∂(μ.prod (P.restrict (∅ : Set Ω))), X p.1 p.2 = 0 := by
    simp [Measure.prod_zero]
  have hZ0 : ∀ᵐ p ∂(μ.prod (P.restrict (∅ : Set Ω))), Z p.1 p.2 = 0 := by
    simp [Measure.prod_zero]
  obtain ⟨γ₁, hγ₁, hz₁⟩ := DivergenceClosure.lift hζ hζm hX MeasurableSet.empty hX0
  obtain ⟨γ₂, hγ₂, hz₂⟩ := DivergenceClosure.lift hζ hζm hZ MeasurableSet.empty hZ0
  have hγ₁eq : γ₁ =ᵐ[P] γ := AdjointTests.unique hζ hζm hγ₁ hδX
  have hγ₂eq : γ₂ =ᵐ[P] γ' := AdjointTests.unique hζ hζm hγ₂ hδZ
  have hgram := DivergenceClosure.gram hζ hζm hz₁ hz₂
  have hL : inner ℝ (hγ₁.2.1.1.toLp γ₁) (hγ₂.2.1.1.toLp γ₂) = ∫ ω, γ ω * γ' ω ∂P := by
    rw [RankExtension.inner_toLp hγ₁.2.1.1 hγ₂.2.1.1]
    refine integral_congr_ae ?_
    filter_upwards [hγ₁eq, hγ₂eq] with ω e1 e2
    rw [e1, e2]
  have hA : inner ℝ (hX.1.1.toLp (Function.uncurry X)) (hZ.1.1.toLp (Function.uncurry Z)) =
      ∫ ω, inner ℝ (Y ω) (Y' ω) ∂P :=
    inner_process_eq hX.1 hZ.1
  have hB : inner ℝ (hX.2.1.toLp (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2))
      (Lp.compMeasurePreservingₗᵢ ℝ (fun p : (T × T) × Ω ↦ (p.1.swap, p.2))
        (RankExtension.measurePreserving_swapTimes μ P)
        (hZ.2.1.toLp (fun p : (T × T) × Ω ↦ W' p.1.1 p.1.2 p.2))) =
      ∫ ω, ∫ p : T × T, W p.1 p.2 ω * W' p.2 p.1 ω ∂(μ.prod μ) ∂P :=
    inner_trace_eq hX.2.1 hZ.2.1
  rw [← hL, hgram, hA, hB]

end

end Kallenberg.Internal.MalliavinCalculus
