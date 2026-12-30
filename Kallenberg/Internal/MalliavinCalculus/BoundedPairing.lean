/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.AdjointTests
public import Kallenberg.Internal.MalliavinCalculus.ClosedChain
import all Kallenberg.Internal.MalliavinCalculus.RankExtension -- for the private helper `inner_toLp`
import Kallenberg.Internal.MalliavinCalculus.GraphLimits
import Kallenberg.Internal.WienerChaos.ProcessVersions
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Auxiliary results: Riesz representation of the adjoint

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def graphSubmodule {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) :
    Submodule ℝ (ProbabilityTheory.IsonormalL2 ζ P × Lp H 2 P) where
  carrier := {p | HasMalliavinDerivative ζ P 2 ((p.1 : Lp ℝ 2 P) : Ω → ℝ) ((p.2 : Lp H 2 P) : Ω → H)}
  zero_mem' := by
    have h0 := (ClosedChain.linear hζ hζm (by norm_num : 1 ≤ (2 : ℝ≥0∞)) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).1
    refine hasMalliavinDerivative_congr h0 ?_ ?_
    · simpa using (Lp.coeFn_zero ℝ 2 P).symm
    · simpa using (Lp.coeFn_zero H 2 P).symm
  add_mem' := by
    intro p q hp hq
    have hlin := (ClosedChain.linear hζ hζm (by norm_num : 1 ≤ (2 : ℝ≥0∞)) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).2
      (1 : ℝ) (1 : ℝ) _ _ _ _ hp hq
    refine hasMalliavinDerivative_congr hlin ?_ ?_
    · have h1 := (Lp.coeFn_add (m := m) (p := 2) (μ := P) (p.1 : Lp ℝ 2 P) (q.1 : Lp ℝ 2 P)).symm
      have hgoal : (fun w => (1 : ℝ) * ((p.1 : Lp ℝ 2 P) : Ω → ℝ) w + (1 : ℝ) * ((q.1 : Lp ℝ 2 P) : Ω → ℝ) w)
          = fun w => ((p.1 : Lp ℝ 2 P) : Ω → ℝ) w + ((q.1 : Lp ℝ 2 P) : Ω → ℝ) w := by
        funext w; ring
      rw [hgoal]
      refine h1.trans ?_
      have hpq : ((p + q).1 : Lp ℝ 2 P) = (p.1 : Lp ℝ 2 P) + (q.1 : Lp ℝ 2 P) := rfl
      rw [hpq]
    · have h1 := (Lp.coeFn_add (m := m) (p := 2) (μ := P) (p.2 : Lp H 2 P) (q.2 : Lp H 2 P)).symm
      have hgoal : (fun w => (1 : ℝ) • ((p.2 : Lp H 2 P) : Ω → H) w + (1 : ℝ) • ((q.2 : Lp H 2 P) : Ω → H) w)
          = fun w => ((p.2 : Lp H 2 P) : Ω → H) w + ((q.2 : Lp H 2 P) : Ω → H) w := by
        funext w; simp
      rw [hgoal]
      refine h1.trans ?_
      have hpq : ((p + q).2 : Lp H 2 P) = (p.2 : Lp H 2 P) + (q.2 : Lp H 2 P) := rfl
      rw [hpq]
  smul_mem' := by
    intro a p hp
    have hlin := (ClosedChain.linear hζ hζm (by norm_num : 1 ≤ (2 : ℝ≥0∞)) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).2
      a (0 : ℝ) _ _ _ _ hp
      (ClosedChain.linear hζ hζm (by norm_num : 1 ≤ (2 : ℝ≥0∞)) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).1
    refine hasMalliavinDerivative_congr hlin ?_ ?_
    · have h1 := (Lp.coeFn_smul (m := m) (p := 2) (μ := P) a (p.1 : Lp ℝ 2 P)).symm
      have hgoal : (fun w => a * ((p.1 : Lp ℝ 2 P) : Ω → ℝ) w + (0 : ℝ) * (0 : Ω → ℝ) w)
          = fun w => a • ((p.1 : Lp ℝ 2 P) : Ω → ℝ) w := by
        funext w; simp
      rw [hgoal]
      refine h1.trans ?_
      have hpq : ((a • p).1 : Lp ℝ 2 P) = a • (p.1 : Lp ℝ 2 P) := rfl
      rw [hpq]
    · have h1 := (Lp.coeFn_smul (m := m) (p := 2) (μ := P) a (p.2 : Lp H 2 P)).symm
      have hgoal : (fun w => a • ((p.2 : Lp H 2 P) : Ω → H) w + (0 : ℝ) • (0 : Ω → H) w)
          = fun w => a • ((p.2 : Lp H 2 P) : Ω → H) w := by
        funext w; simp
      rw [hgoal]
      refine h1.trans ?_
      have hpq : ((a • p).2 : Lp H 2 P) = a • (p.2 : Lp H 2 P) := rfl
      rw [hpq]

private def graphProjection {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) :
    graphSubmodule hζ hζm →ₗ[ℝ] ProbabilityTheory.IsonormalL2 ζ P where
  toFun z := z.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma graphProjection_dense {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) :
    DenseRange (graphProjection hζ hζm) := by
  intro x
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hxmem : MemGaussianLp ζ ((x : Lp ℝ 2 P) : Ω → ℝ) 2 P :=
    ⟨Lp.memLp (x : Lp ℝ 2 P), mem_lpMeas_iff_aestronglyMeasurable.mp x.property⟩
  obtain ⟨T, W, hS, hlim⟩ := AdjointTests.approx hζ hζm hxmem
  have hderiv (n : ℕ) : HasMalliavinDerivative ζ P 2 (T n) (W n) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hS n)
  let z : ℕ → graphSubmodule hζ hζm := fun n =>
    ⟨(⟨(hderiv n).1.1.toLp (T n),
        (Kallenberg.Internal.WienerChaos.memGaussianLp_iff_toLp_mem (hderiv n).1.1).mp (hderiv n).1⟩,
      (hderiv n).2.1.1.toLp (W n)), by
      show HasMalliavinDerivative ζ P 2
        (((hderiv n).1.1.toLp (T n) : Lp ℝ 2 P) : Ω → ℝ)
        (((hderiv n).2.1.1.toLp (W n) : Lp H 2 P) : Ω → H)
      exact hasMalliavinDerivative_congr (hderiv n)
        (MemLp.coeFn_toLp (hderiv n).1.1).symm
        (MemLp.coeFn_toLp (hderiv n).2.1.1).symm⟩
  have hlim' : Tendsto (fun n => ((graphProjection hζ hζm (z n) : ProbabilityTheory.IsonormalL2 ζ P) : Lp ℝ 2 P)) atTop (𝓝 (x : Lp ℝ 2 P)) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' T (fun n => (hderiv n).1.1)
      ((x : Lp ℝ 2 P) : Ω → ℝ) (Lp.memLp (x : Lp ℝ 2 P))).2 hlim
    have hxeq : (Lp.memLp (x : Lp ℝ 2 P)).toLp ((x : Lp ℝ 2 P) : Ω → ℝ) = (x : Lp ℝ 2 P) :=
      Lp.toLp_coeFn (x : Lp ℝ 2 P) (Lp.memLp (x : Lp ℝ 2 P))
    rw [hxeq] at h
    simpa only [graphProjection, z, LinearMap.coe_mk, AddHom.coe_mk] using h
  have hlim_sub : Tendsto (fun n => graphProjection hζ hζm (z n)) atTop (𝓝 x) := by
    rw [tendsto_subtype_rng]
    exact hlim'
  exact mem_closure_of_tendsto hlim_sub (Eventually.of_forall fun n => Set.mem_range_self (z n))

private def graphPairing {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {Y : Ω → H}
    (hY : MemGaussianLp ζ Y 2 P) :
    graphSubmodule hζ hζm →ₗ[ℝ] ℝ :=
  (innerSL ℝ (hY.1.toLp Y)).toLinearMap.comp
    ((LinearMap.snd ℝ (ProbabilityTheory.IsonormalL2 ζ P) (Lp H 2 P)).comp
      (graphSubmodule hζ hζm).subtype)

private lemma graphPairing_raw {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {Y : Ω → H}
    (hY : MemGaussianLp ζ Y 2 P) (z : graphSubmodule hζ hζm) :
    graphPairing hζ hζm hY z =
      ∫ ω, inner ℝ (((z.1.2 : Lp H 2 P) : Ω → H) ω) (Y ω) ∂P := by
  change inner ℝ (hY.1.toLp Y) (z.1.2 : Lp H 2 P) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hY.1] with ω hω
  rw [hω]
  exact real_inner_comm (((z.1.2 : Lp H 2 P) : Ω → H) ω) (Y ω)

private lemma integral_sq_abs_eq_norm_sq {P : Measure Ω} {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 P) :
    ∫ ω, |ξ ω| ^ 2 ∂P = ‖hξ.toLp ξ‖ ^ 2 := by
  calc
    ∫ ω, |ξ ω| ^ 2 ∂P = ∫ ω, ξ ω * ξ ω ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [sq_abs, pow_two]
    _ = inner ℝ (hξ.toLp ξ) (hξ.toLp ξ) := (RankExtension.inner_toLp hξ hξ).symm
    _ = ‖hξ.toLp ξ‖ ^ 2 := real_inner_self_eq_norm_sq _

private lemma graphPairing_bound {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {Y : Ω → H}
    (hY : MemGaussianLp ζ Y 2 P)
    {c : ℝ} (hc : 0 < c)
    (hpair : ∀ ξ U, HasMalliavinDerivative ζ P 2 ξ U →
      |∫ ω, inner ℝ (U ω) (Y ω) ∂P| ^ 2 ≤ c * ∫ ω, |ξ ω| ^ 2 ∂P) :
    ∃ C : ℝ, ∀ z : graphSubmodule hζ hζm,
      ‖graphPairing hζ hζm hY z‖ ≤ C * ‖graphProjection hζ hζm z‖ := by
  refine ⟨Real.sqrt c, fun z => ?_⟩
  have hz : HasMalliavinDerivative ζ P 2
      (((z.1.1 : Lp ℝ 2 P) : Ω → ℝ))
      (((z.1.2 : Lp H 2 P) : Ω → H)) := z.property
  have hb := hpair (((z.1.1 : Lp ℝ 2 P) : Ω → ℝ)) (((z.1.2 : Lp H 2 P) : Ω → H)) hz
  have hξsq : ∫ ω, |(((z.1.1 : Lp ℝ 2 P) : Ω → ℝ) ω)| ^ 2 ∂P =
      ‖graphProjection hζ hζm z‖ ^ 2 := by
    have hmem : MemLp (((z.1.1 : Lp ℝ 2 P) : Ω → ℝ)) 2 P := hz.1.1
    have htoLp : hmem.toLp (((z.1.1 : Lp ℝ 2 P) : Ω → ℝ)) = (z.1.1 : Lp ℝ 2 P) :=
      Lp.toLp_coeFn (z.1.1 : Lp ℝ 2 P) (Lp.memLp (z.1.1 : Lp ℝ 2 P))
    calc
      ∫ ω, |(((z.1.1 : Lp ℝ 2 P) : Ω → ℝ) ω)| ^ 2 ∂P
          = ‖hmem.toLp (((z.1.1 : Lp ℝ 2 P) : Ω → ℝ))‖ ^ 2 := integral_sq_abs_eq_norm_sq hmem
      _ = ‖(z.1.1 : Lp ℝ 2 P)‖ ^ 2 := by rw [htoLp]
      _ = ‖graphProjection hζ hζm z‖ ^ 2 := rfl
  have hsq : ‖graphPairing hζ hζm hY z‖ ^ 2 ≤
      (Real.sqrt c * ‖graphProjection hζ hζm z‖) ^ 2 := by
    rw [Real.norm_eq_abs]
    calc
      |graphPairing hζ hζm hY z| ^ 2
          = |∫ ω, inner ℝ (((z.1.2 : Lp H 2 P) : Ω → H) ω) (Y ω) ∂P| ^ 2 := by
            rw [graphPairing_raw hζ hζm hY z]
      _ ≤ c * ∫ ω, |(((z.1.1 : Lp ℝ 2 P) : Ω → ℝ) ω)| ^ 2 ∂P := hb
      _ = c * ‖graphProjection hζ hζm z‖ ^ 2 := by rw [hξsq]
      _ = (Real.sqrt c * ‖graphProjection hζ hζm z‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hc.le]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg _))

private lemma bounded_pairing_of_hasDivergence {ζ : H → Ω → ℝ} {P : Measure Ω} {Y : Ω → H}
    (h : ∃ γ, HasDivergence ζ P Y γ ∧ ∀ γ', HasDivergence ζ P Y γ' → γ' =ᵐ[P] γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ U, HasMalliavinDerivative ζ P 2 ξ U →
      |∫ ω, inner ℝ (U ω) (Y ω) ∂P| ^ 2 ≤ c * ∫ ω, |ξ ω| ^ 2 ∂P := by
  obtain ⟨γ, hγ, -⟩ := h
  have hγmem : MemLp γ 2 P := hγ.2.1.1
  refine ⟨1 + ‖hγmem.toLp γ‖ ^ 2, ?_, ?_⟩
  · have : 0 ≤ ‖hγmem.toLp γ‖ ^ 2 := sq_nonneg _
    linarith
  · intro ξ U hξU
    have hξmem : MemLp ξ 2 P := hξU.1.1
    have hinner_eq : ∫ ω, inner ℝ (U ω) (Y ω) ∂P =
        inner ℝ (hξmem.toLp ξ) (hγmem.toLp γ) := by
      rw [hγ.2.2 ξ U hξU]
      exact (RankExtension.inner_toLp hξmem hγmem).symm
    have hsq_norm : ∫ ω, |ξ ω| ^ 2 ∂P = ‖hξmem.toLp ξ‖ ^ 2 :=
      integral_sq_abs_eq_norm_sq hξmem
    calc
      |∫ ω, inner ℝ (U ω) (Y ω) ∂P| ^ 2
          = |inner ℝ (hξmem.toLp ξ) (hγmem.toLp γ)| ^ 2 := by rw [hinner_eq]
      _ ≤ (‖hξmem.toLp ξ‖ * ‖hγmem.toLp γ‖) ^ 2 := by
            apply pow_le_pow_left₀ (abs_nonneg _)
            exact abs_real_inner_le_norm _ _
      _ = ‖hξmem.toLp ξ‖ ^ 2 * ‖hγmem.toLp γ‖ ^ 2 := by ring
      _ ≤ (1 + ‖hγmem.toLp γ‖ ^ 2) * ‖hξmem.toLp ξ‖ ^ 2 := by
            nlinarith [sq_nonneg ‖hξmem.toLp ξ‖, sq_nonneg ‖hγmem.toLp γ‖]
      _ = (1 + ‖hγmem.toLp γ‖ ^ 2) * ∫ ω, |ξ ω| ^ 2 ∂P := by rw [hsq_norm]

private lemma hasDivergence_of_bounded_pairing {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {Y : Ω → H}
    (hY : MemGaussianLp ζ Y 2 P)
    (hcond : ∃ c : ℝ, 0 < c ∧ ∀ ξ U, HasMalliavinDerivative ζ P 2 ξ U →
      |∫ ω, inner ℝ (U ω) (Y ω) ∂P| ^ 2 ≤ c * ∫ ω, |ξ ω| ^ 2 ∂P) :
    ∃ γ, HasDivergence ζ P Y γ ∧ ∀ γ', HasDivergence ζ P Y γ' → γ' =ᵐ[P] γ := by
  classical
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨c, hc, hpair⟩ := hcond
  have hdense := graphProjection_dense hζ hζm
  have hnorm := graphPairing_bound hζ hζm hY hc hpair
  have : CompleteSpace (ProbabilityTheory.IsonormalL2 ζ P) :=
    Kallenberg.Internal.WienerChaos.completeSpace_isonormalL2 ζ P
  let ℓ : StrongDual ℝ (ProbabilityTheory.IsonormalL2 ζ P) :=
    @LinearMap.extendOfNorm ℝ ℝ (graphSubmodule hζ hζm) (ProbabilityTheory.IsonormalL2 ζ P) ℝ
      _ _ (RingHom.id ℝ)
      (inferInstance : AddCommGroup (graphSubmodule hζ hζm))
      (inferInstance : SeminormedAddCommGroup (ProbabilityTheory.IsonormalL2 ζ P))
      (inferInstance : NormedAddCommGroup ℝ)
      (inferInstance : Module ℝ (graphSubmodule hζ hζm))
      (inferInstance : Module ℝ ℝ)
      (inferInstance : IsBoundedSMul ℝ ℝ)
      (inferInstance : Module ℝ (ProbabilityTheory.IsonormalL2 ζ P))
      (inferInstance : IsBoundedSMul ℝ (ProbabilityTheory.IsonormalL2 ζ P))
      (inferInstance : CompleteSpace ℝ)
      (graphPairing hζ hζm hY) (graphProjection hζ hζm)
  let γclass : ProbabilityTheory.IsonormalL2 ζ P :=
    (InnerProductSpace.toDual ℝ (ProbabilityTheory.IsonormalL2 ζ P)).symm ℓ
  let γ : Ω → ℝ := ((γclass : Lp ℝ 2 P) : Ω → ℝ)
  have hγ_mem : MemGaussianLp ζ γ 2 P := by
    refine ⟨?_, ?_⟩
    · simpa only [γ] using Lp.memLp (γclass : Lp ℝ 2 P)
    · simpa only [γ] using mem_lpMeas_iff_aestronglyMeasurable.mp γclass.property
  have hdiv : HasDivergence ζ P Y γ := by
    refine ⟨hY, hγ_mem, ?_⟩
    intro ξ U hξU
    let ξlp : ProbabilityTheory.IsonormalL2 ζ P :=
      ⟨hξU.1.1.toLp ξ, (Kallenberg.Internal.WienerChaos.memGaussianLp_iff_toLp_mem hξU.1.1).mp hξU.1⟩
    let Ulp : Lp H 2 P := hξU.2.1.1.toLp U
    let z : graphSubmodule hζ hζm := ⟨(ξlp, Ulp), by
      show HasMalliavinDerivative ζ P 2 ((ξlp : Lp ℝ 2 P) : Ω → ℝ) ((Ulp : Lp H 2 P) : Ω → H)
      exact hasMalliavinDerivative_congr hξU
        (MemLp.coeFn_toLp hξU.1.1).symm (MemLp.coeFn_toLp hξU.2.1.1).symm⟩
    have hLz : graphPairing hζ hζm hY z = ∫ ω, inner ℝ (U ω) (Y ω) ∂P := by
      rw [graphPairing_raw hζ hζm hY z]
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hξU.2.1.1] with ω hω
      rw [hω]
    have hℓz : ℓ (graphProjection hζ hζm z) = graphPairing hζ hζm hY z :=
      @LinearMap.extendOfNorm_eq ℝ ℝ (graphSubmodule hζ hζm) (ProbabilityTheory.IsonormalL2 ζ P) ℝ
        _ _ (RingHom.id ℝ)
        (inferInstance : AddCommGroup (graphSubmodule hζ hζm))
        (inferInstance : SeminormedAddCommGroup (ProbabilityTheory.IsonormalL2 ζ P))
        (inferInstance : NormedAddCommGroup ℝ)
        (inferInstance : Module ℝ (graphSubmodule hζ hζm))
        (inferInstance : Module ℝ ℝ)
        (inferInstance : IsBoundedSMul ℝ ℝ)
        (inferInstance : Module ℝ (ProbabilityTheory.IsonormalL2 ζ P))
        (inferInstance : IsBoundedSMul ℝ (ProbabilityTheory.IsonormalL2 ζ P))
        (inferInstance : CompleteSpace ℝ)
        (graphPairing hζ hζm hY) (graphProjection hζ hζm) hdense hnorm z
    have hRiesz : inner ℝ γclass (graphProjection hζ hζm z) = ℓ (graphProjection hζ hζm z) :=
      InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ProbabilityTheory.IsonormalL2 ζ P)
    calc
      ∫ ω, inner ℝ (U ω) (Y ω) ∂P = graphPairing hζ hζm hY z := hLz.symm
      _ = ℓ (graphProjection hζ hζm z) := hℓz.symm
      _ = inner ℝ γclass (graphProjection hζ hζm z) := hRiesz.symm
      _ = inner ℝ (graphProjection hζ hζm z) γclass := real_inner_comm _ _
      _ = inner ℝ (ξlp : Lp ℝ 2 P) (γclass : Lp ℝ 2 P) := by
            rw [Submodule.coe_inner]
            rfl
      _ = ∫ ω, ξ ω * γ ω ∂P := by
            rw [L2.inner_def]
            apply integral_congr_ae
            filter_upwards [MemLp.coeFn_toLp hξU.1.1] with ω hω
            rw [hω, Real.inner_apply]
  refine ⟨γ, hdiv, fun γ' hγ' => ?_⟩
  exact (AdjointTests.unique hζ hζm hdiv hγ').symm

/-- [kallenberg2021], Lemma 21.14: the divergence domain is characterized by boundedness of the
derivative pairing. The first condition includes both existence and almost-everywhere uniqueness in
`L²(ζ)`. -/
theorem hasDivergence_iff_bounded_pairing {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {Y : Ω → H}
    (hY : MemGaussianLp ζ Y 2 P) :
    (∃ γ, HasDivergence ζ P Y γ ∧ ∀ γ', HasDivergence ζ P Y γ' → γ' =ᵐ[P] γ) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ ξ U, HasMalliavinDerivative ζ P 2 ξ U →
        |∫ ω, inner ℝ (U ω) (Y ω) ∂P| ^ 2 ≤ c * ∫ ω, |ξ ω| ^ 2 ∂P := by
  exact ⟨bounded_pairing_of_hasDivergence, hasDivergence_of_bounded_pairing hζ hζm hY⟩

end
end Kallenberg.Internal.MalliavinCalculus
