/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.GraphSampling
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.RankExtension
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! # Auxiliary results: Extension from finite cell sums

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.DivergenceDomain`.

The divergence is extended from finite sums of scalar variables times indicators of time cells. The
closed span `K` of the triples (process, two-time derivative, divergence) of these generators
satisfies a Gram identity, which bounds the divergence by the first two components. The projection
of `K` on these two components is therefore closed, and it contains every process of the Sobolev
domain. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

namespace DivergenceClosure

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- The triples of `L²` classes attached to a time cell `C` of finite mass and to a scalar variable
`f` which has the Malliavin derivative `U`, with process version `u`, and which vanishes on `A`: the
process `1_C(s) f(ω)`, its two-time derivative `1_C(s) u(t, ω)` at `((t, s), ω)`, and its divergence
`f ζ(1_C) - ⟪U, 1_C⟫`. -/
def generators (ζ : Lp ℝ 2 μ → Ω → ℝ) (P : Measure Ω) (A : Set Ω) : Set (GraphSampling.E μ P × Lp ℝ 2 P) :=
  {z | ∃ (C : Set T) (hC : MeasurableSet C) (hCμ : μ C ≠ ∞) (f : Ω → ℝ) (u : T → Ω → ℝ) (U : Ω → Lp ℝ 2 μ),
    HasMalliavinDerivative ζ P 2 f U ∧ IsLpProcessVersion ζ P u U ∧ f =ᵐ[P.restrict A] 0 ∧
      ⇑z.1.1 =ᵐ[μ.prod P] (fun p ↦ C.indicator (1 : T → ℝ) p.1 * f p.2) ∧
      ⇑z.1.2 =ᵐ[(μ.prod μ).prod P] (fun p ↦ C.indicator (1 : T → ℝ) p.1.2 * u p.1.1 p.2) ∧
      ⇑z.2 =ᵐ[P] (fun ω ↦ f ω * ζ (indicatorConstLp 2 hC hCμ (1 : ℝ)) ω -
        inner ℝ (U ω) (indicatorConstLp 2 hC hCμ (1 : ℝ)))}

/-- The closed span of the triples (process, two-time derivative, divergence) of the finite-cell
generators whose scalar variable vanishes on `A`. -/
def K (ζ : Lp ℝ 2 μ → Ω → ℝ) (P : Measure Ω) (A : Set Ω) : Submodule ℝ (GraphSampling.E μ P × Lp ℝ 2 P) :=
  (Submodule.span ℝ (generators ζ P A)).topologicalClosure

/-- The finite-cell generators belong to their closed span. -/
theorem generators_subset_K (ζ : Lp ℝ 2 μ → Ω → ℝ) (P : Measure Ω) (A : Set Ω) :
    generators ζ P A ⊆ K ζ P A :=
  Submodule.subset_span.trans (Submodule.le_topologicalClosure _)

/-- The closed span `K` is closed. -/
theorem isClosed_K (ζ : Lp ℝ 2 μ → Ω → ℝ) (P : Measure Ω) (A : Set Ω) :
    IsClosed (K ζ P A : Set (GraphSampling.E μ P × Lp ℝ 2 P)) :=
  Submodule.isClosed_topologicalClosure _

/-- Induction principle for `K`: a closed subspace which contains the generators contains `K`. -/
theorem K_le {A : Set Ω} {S : Submodule ℝ (GraphSampling.E μ P × Lp ℝ 2 P)}
    (hS : IsClosed (S : Set (GraphSampling.E μ P × Lp ℝ 2 P))) (h : generators ζ P A ⊆ S) : K ζ P A ≤ S :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 h) hS

/-- Two continuous linear functionals which agree on the generators agree on `K`. -/
private lemma eqOn_K {A : Set Ω} {L M : (GraphSampling.E μ P × Lp ℝ 2 P) →L[ℝ] ℝ}
    (h : ∀ z ∈ generators ζ P A, L z = M z) {z : GraphSampling.E μ P × Lp ℝ 2 P} (hz : z ∈ K ζ P A) :
    L z = M z := by
  have hle : K ζ P A ≤ (L - M).ker := by
    refine K_le (L - M).isClosed_ker fun y hy ↦ ?_
    change (L - M) y = 0
    rw [_root_.sub_apply, h y hy, sub_self]
  have h0 : (L - M) z = 0 := hle hz
  rwa [_root_.sub_apply, sub_eq_zero] at h0

/-- The Gram identity on `K`: the inner product of two divergences is the one of the processes plus
the one of the first two-time derivative with the time swap of the second. -/
theorem gram [SigmaFinite μ] [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {A : Set Ω} {z z' : GraphSampling.E μ P × Lp ℝ 2 P} (hz : z ∈ K ζ P A) (hz' : z' ∈ K ζ P A) :
    inner ℝ z.2 z'.2 = inner ℝ z.1.1 z'.1.1 +
      inner ℝ z.1.2 (Lp.compMeasurePreservingₗᵢ ℝ (fun p : (T × T) × Ω ↦ (p.1.swap, p.2))
        (RankExtension.measurePreserving_swapTimes μ P) z'.1.2) := by
  set σ := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (fun p : (T × T) × Ω ↦ (p.1.swap, p.2))
    (RankExtension.measurePreserving_swapTimes μ P) with hσ
  let p₁ : (GraphSampling.E μ P × Lp ℝ 2 P) →L[ℝ] Lp ℝ 2 (μ.prod P) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let p₂ : (GraphSampling.E μ P × Lp ℝ 2 P) →L[ℝ] Lp ℝ 2 ((μ.prod μ).prod P) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let p₃ : (GraphSampling.E μ P × Lp ℝ 2 P) →L[ℝ] Lp ℝ 2 P := ContinuousLinearMap.snd ℝ _ _
  -- the identity for a generator on the left
  have hgen : ∀ y ∈ generators ζ P A, inner ℝ y.2 z'.2 = inner ℝ y.1.1 z'.1.1 + inner ℝ y.1.2 (σ z'.1.2) := by
    intro y hy
    refine eqOn_K (L := (innerSL ℝ y.2).comp p₃)
      (M := (innerSL ℝ y.1.1).comp p₁ + (innerSL ℝ y.1.2).comp (σ.toContinuousLinearMap.comp p₂))
      (fun y' hy' ↦ ?_) hz'
    change inner ℝ y.2 y'.2 = inner ℝ y.1.1 y'.1.1 + inner ℝ y.1.2 (σ y'.1.2)
    obtain ⟨C, hC, hCμ, f, u, U, hf, hu, -, h1, h2, h3⟩ := hy
    obtain ⟨D, hD, hDμ, g, v, V, hg, hv, -, h1', h2', h3'⟩ := hy'
    rw [hσ, ← RankExtension.cell_covariance hζ hζm hf hu hg hv hC hCμ hD hDμ h1 h1' h2 h2', L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h3, h3'] with ω e e'
    rw [e, e', Real.inner_apply]
  have := eqOn_K (L := (innerSL ℝ z'.2).comp p₃)
    (M := (innerSL ℝ z'.1.1).comp p₁ + (innerSL ℝ (σ z'.1.2)).comp p₂) (fun y hy ↦ ?_) hz
  · change inner ℝ z'.2 z.2 = inner ℝ z'.1.1 z.1.1 + inner ℝ (σ z'.1.2) z.1.2 at this
    rwa [real_inner_comm, real_inner_comm z.1.1, real_inner_comm z.1.2] at this
  · change inner ℝ z'.2 y.2 = inner ℝ z'.1.1 y.1.1 + inner ℝ (σ z'.1.2) y.1.2
    rw [real_inner_comm, real_inner_comm y.1.1, real_inner_comm y.1.2]
    exact hgen y hy

/-- On `K`, the divergence is bounded by the process and its two-time derivative. -/
theorem norm_sq_le [SigmaFinite μ] [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {A : Set Ω} {z : GraphSampling.E μ P × Lp ℝ 2 P} (hz : z ∈ K ζ P A) :
    ‖z.2‖ ^ 2 ≤ ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2 := by
  have h := gram hζ hζm hz hz
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [h, sq ‖z.1.2‖]
  gcongr
  refine (real_inner_le_norm _ _).trans_eq ?_
  rw [LinearIsometry.norm_map]

/-- The projection of `K` on its first two components contains the closed span of the finite-cell
atoms. -/
theorem exists_mem_K [SigmaFinite μ] [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {A : Set Ω} {x : GraphSampling.E μ P}
    (hx : x ∈ (Submodule.span ℝ (GraphSampling.atoms ζ P A)).topologicalClosure) :
    ∃ γ : Lp ℝ 2 P, (x, γ) ∈ K ζ P A := by
  let π : K ζ P A →L[ℝ] GraphSampling.E μ P := (ContinuousLinearMap.fst ℝ _ _).comp (K ζ P A).subtypeL
  have hcomplete : CompleteSpace (K ζ P A) := (isClosed_K ζ P A).completeSpace_coe
  have hbound (z : K ζ P A) : ‖z‖ ≤ (2 : ℝ≥0) * ‖π z‖ := by
    change ‖(z : GraphSampling.E μ P × Lp ℝ 2 P)‖ ≤ 2 * ‖(z : GraphSampling.E μ P × Lp ℝ 2 P).1‖
    have h := norm_sq_le hζ hζm z.2
    have h1 := norm_fst_le (z : GraphSampling.E μ P × Lp ℝ 2 P).1
    have h2 := norm_snd_le (z : GraphSampling.E μ P × Lp ℝ 2 P).1
    have h0 := norm_nonneg (z : GraphSampling.E μ P × Lp ℝ 2 P).1
    rw [Prod.norm_def (z : GraphSampling.E μ P × Lp ℝ 2 P)]
    refine max_le (by linarith) (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
  have hclosed : IsClosed (Set.range π) :=
    (π.antilipschitz_of_bound hbound).isClosed_range π.uniformContinuous
  have hle : (Submodule.span ℝ (GraphSampling.atoms ζ P A)).topologicalClosure ≤ π.range := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hclosed
    rintro y ⟨C, hC, hCμ, f, u, ⟨U, hf, hu⟩, hfA, h1, h2⟩
    have hδ := (RankExtension.single hζ hζm hf (indicatorConstLp 2 hC hCμ (1 : ℝ))).2.1.1
    exact ⟨⟨(y, hδ.toLp _), generators_subset_K ζ P A
      ⟨C, hC, hCμ, f, u, U, hf, hu, hfA, h1, h2, hδ.coeFn_toLp⟩⟩, rfl⟩
  obtain ⟨⟨⟨y, γ⟩, hy⟩, rfl⟩ := hle hx
  exact ⟨γ, hy⟩

/-- The joint pairing of two square-integrable processes is the expected pairing of their sample
paths. -/
private lemma integral_prod_eq_inner [SigmaFinite μ] [IsProbabilityMeasure P] {x v : T × Ω → ℝ}
    (hx : MemLp x 2 (μ.prod P)) (hv : MemLp v 2 (μ.prod P)) {Y V : Ω → Lp ℝ 2 μ}
    (hxY : ∀ᵐ ω ∂P, (fun t ↦ x (t, ω)) =ᵐ[μ] Y ω) (hvV : ∀ᵐ ω ∂P, (fun t ↦ v (t, ω)) =ᵐ[μ] V ω) :
    ∫ p, x p * v p ∂(μ.prod P) = ∫ ω, inner ℝ (V ω) (Y ω) ∂P := by
  refine (integral_prod_symm _ (hx.integrable_mul hv)).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [hxY, hvV] with ω h1 h2
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with t e1 e2
  rw [← e1, ← e2, Real.inner_apply, Pi.mul_apply, mul_comm]

/-- The duality on `K`: for a scalar variable `ξ` with derivative `U` and process version `v` of
`U`, the joint pairing of `v` with the process equals the pairing of `ξ` with the divergence. -/
theorem duality [SigmaFinite μ] [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {A : Set Ω} {z : GraphSampling.E μ P × Lp ℝ 2 P} (hz : z ∈ K ζ P A) {ξ : Ω → ℝ} {U : Ω → Lp ℝ 2 μ}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) {v : T → Ω → ℝ} (hv : IsLpProcessVersion ζ P v U) :
    ∫ p, z.1.1 p * v p.1 p.2 ∂(μ.prod P) = ∫ ω, ξ ω * z.2 ω ∂P := by
  have hleft (y : Lp ℝ 2 (μ.prod P)) :
      inner ℝ (hv.1.toLp (Function.uncurry v)) y = ∫ p, y p * v p.1 p.2 ∂(μ.prod P) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv.1.coeFn_toLp] with p e
    rw [e, Real.inner_apply, mul_comm]
    rfl
  have hright (y : Lp ℝ 2 P) : inner ℝ (hξ.1.1.toLp ξ) y = ∫ ω, ξ ω * y ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hξ.1.1.coeFn_toLp] with ω e
    rw [e, Real.inner_apply]
  rw [← hleft, ← hright]
  refine eqOn_K (L := (innerSL ℝ (hv.1.toLp (Function.uncurry v))).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))
    (M := (innerSL ℝ (hξ.1.1.toLp ξ)).comp (ContinuousLinearMap.snd ℝ _ _)) (fun y hy ↦ ?_) hz
  change inner ℝ (hv.1.toLp (Function.uncurry v)) y.1.1 = inner ℝ (hξ.1.1.toLp ξ) y.2
  obtain ⟨C, hC, hCμ, f, u, V, hf, -, -, h1, -, h3⟩ := hy
  rw [hleft, hright]
  have hsec (ω : Ω) : (fun t ↦ C.indicator (1 : T → ℝ) t * f ω) =ᵐ[μ]
      (f ω • indicatorConstLp 2 hC hCμ (1 : ℝ) : Lp ℝ 2 μ) := by
    filter_upwards [Lp.coeFn_smul (f ω) (indicatorConstLp 2 hC hCμ (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (hs := hC) (hμs := hCμ) (c := (1 : ℝ))] with t e1 e2
    rw [e1, Pi.smul_apply, e2, smul_eq_mul, mul_comm]
    rfl
  calc ∫ p, y.1.1 p * v p.1 p.2 ∂(μ.prod P)
      = ∫ p, (C.indicator (1 : T → ℝ) p.1 * f p.2) * v p.1 p.2 ∂(μ.prod P) := by
        refine integral_congr_ae ?_
        filter_upwards [h1] with p e
        rw [e]
    _ = ∫ ω, inner ℝ (U ω) (f ω • indicatorConstLp 2 hC hCμ (1 : ℝ)) ∂P :=
        integral_prod_eq_inner ((Lp.memLp y.1.1).ae_eq h1) hv.1 (.of_forall hsec) (ProcessRealization.section hv)
    _ = _ := (RankExtension.single hζ hζm hf _).2.2 ξ U hξ
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [h3] with ω e
        rw [e]

/-- On `K`, the divergence is measurable for the σ-field generated by the Gaussian coordinates. -/
theorem memGaussianLp_snd [SigmaFinite μ] [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {A : Set Ω} {z : GraphSampling.E μ P × Lp ℝ 2 P} (hz : z ∈ K ζ P A) :
    MemGaussianLp ζ z.2 2 P := by
  have hle : K ζ P A ≤ (lpMeas ℝ ℝ (processMeasurableSpace ζ) 2 P).comap (LinearMap.snd ℝ _ _) := by
    refine K_le ((isClosed_aestronglyMeasurable (processMeasurableSpace_le hζm)).preimage continuous_snd) ?_
    rintro y ⟨C, hC, hCμ, f, u, U, hf, -, -, -, -, h3⟩
    exact (RankExtension.single hζ hζm hf _).2.1.2.congr h3.symm
  exact ⟨Lp.memLp z.2, hle hz⟩

/-- A process of the Sobolev domain which vanishes on `A` has a divergence, and the triple of the
process, its two-time derivative and this divergence belongs to `K`. -/
theorem lift [SigmaFinite μ] [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} {W : T → T → Ω → ℝ} (hX : MemMalliavinSobolevProcess ζ P X Y W)
    {A : Set Ω} (_hA : MeasurableSet A) -- kept in the interface; only `hX0` is used
    (hX0 : ∀ᵐ p ∂(μ.prod (P.restrict A)), X p.1 p.2 = 0) :
    ∃ (γ : Ω → ℝ) (hγ : HasDivergence ζ P Y γ),
      ((hX.1.1.toLp (Function.uncurry X), hX.2.1.toLp (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2)),
        hγ.2.1.1.toLp γ) ∈ K ζ P A := by
  obtain ⟨γ, hγ⟩ := exists_mem_K hζ hζm (GraphSampling.sample hX hX0)
  refine ⟨γ, ⟨hX.1.2.2.1, memGaussianLp_snd hζ hζm hγ, fun ξ U hξ ↦ ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := ProcessRealization.realize hζm hξ.2.1
    rw [← duality hζ hζm hγ hξ hv, ← integral_prod_eq_inner hX.1.1 hv.1 (ProcessRealization.section hX.1)
      (ProcessRealization.section hv)]
    refine integral_congr_ae ?_
    filter_upwards [hX.1.1.coeFn_toLp] with p e
    rw [e]
    rfl
  · rwa [Lp.toLp_coeFn]

end DivergenceClosure

/-- [kallenberg2021], Corollary 21.16, inclusion: joint `L²` integrability of the two-time
derivative puts a process in the divergence domain. -/
theorem hasDivergence_of_memMalliavinSobolevProcess {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    {W : T → T → Ω → ℝ} (hX : MemMalliavinSobolevProcess ζ P X Y W) :
    ∃ γ : Ω → ℝ, HasDivergence ζ P Y γ := by
  obtain ⟨γ, hγ, -⟩ := DivergenceClosure.lift hζ hζm hX MeasurableSet.empty (by simp)
  exact ⟨γ, hγ⟩

end

end Kallenberg.Internal.MalliavinCalculus
