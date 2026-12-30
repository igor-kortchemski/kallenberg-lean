/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
public import Kallenberg.Internal.MalliavinCalculus.CylinderDensity
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Auxiliary results: The complementary field and tests for divergence

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

/-- Check of `complementaryGaussianMeasurableSpace`: complementary coordinates are coordinates of
the full process. -/
theorem complementaryGaussianMeasurableSpace_le {Ω : Type u}
    {T : Type w} [MeasurableSpace T] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {A : Set T} :
    MeasureTheory.complementaryGaussianMeasurableSpace μ ζ A ≤ processMeasurableSpace ζ := by
  refine iSup_le fun h ↦ iSup_le fun _ ↦ ?_
  exact le_iSup (fun k : Lp ℝ 2 μ ↦ MeasurableSpace.comap (ζ k) inferInstance) h

/-- Convergence in `L²` implies convergence of the integrals of inner products against a fixed
square-integrable random element. -/
theorem AdjointTests.pairLimit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : ℕ → Ω → E} {x Y : Ω → E}
    (hn : ∀ n, MemLp (X n) 2 P) (hx : MemLp x 2 P) (hY : MemLp Y 2 P)
    (hl : Tendsto (fun n ↦ eLpNorm (X n - x) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ w, inner ℝ (X n w) (Y w) ∂P) atTop
      (𝓝 (∫ w, inner ℝ (x w) (Y w) ∂P)) := by
  have hlim : Tendsto (fun n ↦ (hn n).toLp (X n)) atTop (𝓝 (hx.toLp x)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X hn x hx).2 hl
  have heq (n : ℕ) : ∫ w, inner ℝ (X n w) (Y w) ∂P =
      inner ℝ ((hn n).toLp (X n)) (hY.toLp Y) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hn n).coeFn_toLp, hY.coeFn_toLp] with w hXw hYw
    rw [hXw, hYw]
  have heqx : ∫ w, inner ℝ (x w) (Y w) ∂P = inner ℝ (hx.toLp x) (hY.toLp Y) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp, hY.coeFn_toLp] with w hxw hYw
    rw [hxw, hYw]
  rw [funext heq, heqx]
  exact hlim.inner tendsto_const_nhds

/-- Every square-integrable variable measurable for the coordinate process is an `L²` limit of
compactly supported smooth cylinders, with their explicit cylinder derivatives. -/
theorem AdjointTests.approx {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {X : Ω → ℝ} (hX : MemGaussianLp ζ X 2 P) :
    ∃ (T : ℕ → Ω → ℝ) (W : ℕ → Ω → H),
      (∀ n, IsSmoothCylinderDerivative ζ (T n) (W n)) ∧
        Tendsto (fun n ↦ eLpNorm (T n - X) 2 P) atTop (𝓝 0) := by
  have _ : IsIsonormal ζ P := hζ
  classical
  let Z : Ω → (H → ℝ) := fun w h ↦ ζ h w
  have hZm : Measurable Z := Measurable.of_eval hζm
  obtain ⟨F, hFs, hFm, hXF⟩ := GraphLimits.factor hζm hX
  have hdense (n : ℕ) : ∃ (k : ℕ) (a : Fin k → H) (g : (Fin k → ℝ) → ℝ),
      HasCompactSupport g ∧ ContDiff ℝ 1 g ∧
        eLpNorm (fun z ↦ g (fun j ↦ z (a j)) - F z) 2 (P.map Z) <
          (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    exact CylinderDensity.dense (by norm_num) (by norm_num) hFm (ENNReal.inv_pos.2 (by simp))
  choose k a g hgc hgd hg using hdense
  let T : ℕ → Ω → ℝ := fun n w ↦ g n (fun j ↦ ζ (a n j) w)
  let W : ℕ → Ω → H := fun n w ↦
    ∑ j, partialDeriv j (g n) (fun i ↦ ζ (a n i) w) • a n j
  have hTX (n : ℕ) : eLpNorm (T n - X) 2 P =
      eLpNorm (fun z ↦ g n (fun j ↦ z (a n j)) - F z) 2 (P.map Z) := by
    have hmeas : AEStronglyMeasurable
        (fun z ↦ g n (fun j ↦ z (a n j)) - F z) (P.map Z) := by
      exact (((hgd n).continuous.measurable.comp
        (Measurable.of_eval fun j ↦ measurable_pi_apply (a n j))).aestronglyMeasurable).sub
          hFs.aestronglyMeasurable
    rw [eLpNorm_map_measure hmeas hZm.aemeasurable]
    apply eLpNorm_congr_ae
    filter_upwards [hXF] with w hw
    simp only [Pi.sub_apply, Function.comp_apply, T, Z]
    rw [hw]
  have hbound (n : ℕ) : eLpNorm (T n - X) 2 P < (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    rw [hTX]
    exact hg n
  refine ⟨T, W, fun n ↦ ⟨k n, a n, g n, hgd n,
    CylinderComposition.compactBound (hgc n) (hgd n), rfl, rfl⟩, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
  · exact Eventually.of_forall fun n ↦ zero_le
  · exact Eventually.of_forall fun n ↦ (hbound n).le

/-- Duality on smooth-cylinder derivatives suffices for divergence, by `L²` approximation of the
closed derivative graph. -/
theorem AdjointTests.ofSmooth {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {Y : Ω → H} {γ : Ω → ℝ} (hY : MemGaussianLp ζ Y 2 P) (hγ : MemGaussianLp ζ γ 2 P)
    (hdual : ∀ ξ U, IsSmoothCylinderDerivative ζ ξ U →
      ∫ w, inner ℝ (U w) (Y w) ∂P = ∫ w, ξ w * γ w ∂P) : HasDivergence ζ P Y γ := by
  have _ : ∀ h, Measurable (ζ h) := hζm
  refine ⟨hY, hγ, ?_⟩
  intro ξ U hξU
  obtain ⟨ξs, Us, hS, hξs, hUs⟩ := hξU.2.2
  have hmem (n : ℕ) : HasMalliavinDerivative ζ P 2 (ξs n) (Us n) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (by norm_num) (hS n)
  have hleft : Tendsto (fun n ↦ ∫ w, inner ℝ (Us n w) (Y w) ∂P) atTop
      (𝓝 (∫ w, inner ℝ (U w) (Y w) ∂P)) :=
    AdjointTests.pairLimit (fun n ↦ (hmem n).2.1.1) hξU.2.1.1 hY.1 hUs
  have hright : Tendsto (fun n ↦ ∫ w, ξs n w * γ w ∂P) atTop
      (𝓝 (∫ w, ξ w * γ w ∂P)) := by
    simpa only [Real.inner_apply] using
      (AdjointTests.pairLimit (E := ℝ) (fun n ↦ (hmem n).1.1) hξU.1.1 hγ.1 hξs)
  have hseq : (fun n ↦ ∫ w, inner ℝ (Us n w) (Y w) ∂P) =
      (fun n ↦ ∫ w, ξs n w * γ w ∂P) := funext fun n ↦ hdual (ξs n) (Us n) (hS n)
  rw [hseq] at hleft
  exact tendsto_nhds_unique hleft hright

/-- Two divergences of the same square-integrable random element agree almost surely. -/
theorem AdjointTests.unique {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {Y : Ω → H} {γ γ' : Ω → ℝ} (hγ : HasDivergence ζ P Y γ)
    (hγ' : HasDivergence ζ P Y γ') : γ =ᵐ[P] γ' := by
  let X : Ω → ℝ := γ - γ'
  have hX : MemGaussianLp ζ X 2 P := ⟨hγ.2.1.1.sub hγ'.2.1.1, hγ.2.1.2.sub hγ'.2.1.2⟩
  obtain ⟨T, W, hS, hlim⟩ := AdjointTests.approx hζ hζm hX
  have hmem (n : ℕ) : HasMalliavinDerivative ζ P 2 (T n) (W n) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ (by norm_num) (hS n)
  have hzero (n : ℕ) : ∫ w, T n w * X w ∂P = 0 := by
    have hd := hγ.2.2 (T n) (W n) (hmem n)
    have hd' := hγ'.2.2 (T n) (W n) (hmem n)
    have hi : Integrable (fun w ↦ T n w * γ w) P := (hmem n).1.1.integrable_mul hγ.2.1.1
    have hi' : Integrable (fun w ↦ T n w * γ' w) P := (hmem n).1.1.integrable_mul hγ'.2.1.1
    calc
      ∫ w, T n w * X w ∂P = ∫ w, (T n w * γ w - T n w * γ' w) ∂P := by
        apply integral_congr_ae
        exact Eventually.of_forall fun w ↦ by simp only [X, Pi.sub_apply]; ring
      _ = (∫ w, T n w * γ w ∂P) - ∫ w, T n w * γ' w ∂P := integral_sub hi hi'
      _ = 0 := by rw [← hd, ← hd', sub_self]
  have hpair : Tendsto (fun n ↦ ∫ w, T n w * X w ∂P) atTop
      (𝓝 (∫ w, X w * X w ∂P)) := by
    simpa only [Real.inner_apply] using
      (AdjointTests.pairLimit (E := ℝ) (fun n ↦ (hmem n).1.1) hX.1 hX.1 hlim)
  have hseq : (fun n ↦ ∫ w, T n w * X w ∂P) = fun _ ↦ (0 : ℝ) := funext hzero
  rw [hseq] at hpair
  have hsq : ∫ w, X w ^ 2 ∂P = 0 := by
    have hz : ∫ w, X w * X w ∂P = 0 := tendsto_nhds_unique hpair tendsto_const_nhds
    simpa only [pow_two] using hz
  have hsq0 : (fun w ↦ X w ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun w ↦ sq_nonneg (X w))
      hX.1.integrable_sq).1 hsq
  have hX0 : X =ᵐ[P] 0 := by
    filter_upwards [hsq0] with w hw
    simpa only [Pi.zero_apply] using (pow_eq_zero_iff (n := 2) two_ne_zero).1 hw
  filter_upwards [hX0] with w hw
  exact sub_eq_zero.1 hw

end
end Kallenberg.Internal.MalliavinCalculus
