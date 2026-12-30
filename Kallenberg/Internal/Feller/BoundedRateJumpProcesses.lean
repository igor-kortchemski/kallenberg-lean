/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.BoundedMeasurable
public import Kallenberg.JumpProcess.ContinuousTimeChains
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Auxiliary results ([kallenberg2021], 17.2: the exponential formula for bounded rates)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Semigroup`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Feller

section BoundedMeasurable

variable {S : Type*} [MeasurableSpace S]

/-- A closure property used for the completeness of `boundedMeasurable S`. -/
private lemma isClosed_boundedMeasurable :
    IsClosed (boundedMeasurable S : Set (lp (fun _ : S ↦ ℝ) ∞)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u l hu hl
  have hmeas : ∀ n, Measurable (u n : S → ℝ) := fun n => hu n
  have hlim : Tendsto (fun n => (u n : S → ℝ)) atTop (𝓝 (l : S → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro x
    have hnorm : Tendsto (fun n => ‖u n - l‖) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => l) atTop (𝓝 l) := tendsto_const_nhds
      have hsub : Tendsto (fun n => u n - l) atTop (𝓝 (0 : lp (fun _ : S ↦ ℝ) ∞)) := by
        simpa using hl.sub hconst
      simpa using hsub.norm
    have hbound : ∀ n, |(u n : S → ℝ) x - (l : S → ℝ) x| ≤ ‖u n - l‖ := by
      intro n
      have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (u n - l) x
      simpa [Real.norm_eq_abs] using h
    have habs : Tendsto (fun n => |(u n : S → ℝ) x - (l : S → ℝ) x|) atTop (𝓝 0) :=
      squeeze_zero (fun n => abs_nonneg _) hbound hnorm
    have hdist : Tendsto (fun n => dist ((u n : S → ℝ) x) ((l : S → ℝ) x)) atTop (𝓝 0) := by
      simpa [Real.dist_eq] using habs
    exact tendsto_iff_dist_tendsto_zero.mpr hdist
  exact measurable_of_tendsto_metrizable hmeas hlim

/-- The space of bounded measurable functions is complete. -/
theorem completeSpace_boundedMeasurable : CompleteSpace (boundedMeasurable S) :=
  isClosed_boundedMeasurable.isComplete.completeSpace_coe

end BoundedMeasurable

section Integrals

variable {S : Type*} [MeasurableSpace S]

private lemma isFiniteKernel_of_bound {α : Kernel S S} {c : ℝ≥0}
    (hc : ∀ x, α x Set.univ ≤ c) : IsFiniteKernel α :=
  ⟨⟨(c : ℝ≥0∞), ENNReal.coe_lt_top, hc⟩⟩

private lemma measurable_jumpGenerator (α : Kernel S S) [IsFiniteKernel α]
    {g : S → ℝ} (hg : Measurable g) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    Measurable fun x => α.jumpGenerator g x := by
  obtain ⟨C, hC⟩ := hgb
  have hint : ∀ x, Integrable g (α x) := fun x =>
    Integrable.of_bound (hg.stronglyMeasurable.aestronglyMeasurable) C (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact hC y)
  have hconst : ∀ x, Integrable (fun _ : S => g x) (α x) := fun x => integrable_const (g x)
  have heq : (fun x => α.jumpGenerator g x) =
      fun x => (∫ y, g y ∂α x) - g x * (α x Set.univ).toReal := by
    funext x
    change (∫ y, (g y - g x) ∂α x) = (∫ y, g y ∂α x) - g x * (α x Set.univ).toReal
    rw [integral_sub (hint x) (hconst x), integral_const, smul_eq_mul, measureReal_def]
    ring
  rw [heq]
  have h1 : Measurable fun x => ∫ y, g y ∂α x :=
    (hg.stronglyMeasurable.integral_kernel).measurable
  have h2 : Measurable fun x => g x * (α x Set.univ).toReal :=
    hg.mul ((α.measurable_coe MeasurableSet.univ).ennreal_toReal)
  exact h1.sub h2

private lemma abs_jumpGenerator_le (α : Kernel S S) [IsFiniteKernel α]
    {c : ℝ≥0} (hc : ∀ x, α x Set.univ ≤ c)
    {g : S → ℝ} {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ y, |g y| ≤ C) (x : S) :
    |α.jumpGenerator g x| ≤ 2 * (c : ℝ) * C := by
  have hbound : ∀ y, ‖g y - g x‖ ≤ 2 * C := by
    intro y
    rw [Real.norm_eq_abs]
    calc
      |g y - g x| ≤ |g y| + |g x| := abs_sub _ _
      _ ≤ C + C := add_le_add (hgC y) (hgC x)
      _ = 2 * C := by ring
  have h := norm_integral_le_of_norm_le_const (μ := α x) (f := fun y => g y - g x)
    (C := 2 * C) (ae_of_all _ hbound)
  have hle : (α x).real Set.univ ≤ (c : ℝ) := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (hc x)
  change |∫ y, (g y - g x) ∂α x| ≤ 2 * (c : ℝ) * C
  calc
    |∫ y, (g y - g x) ∂α x| = ‖∫ y, (g y - g x) ∂α x‖ := (Real.norm_eq_abs _).symm
    _ ≤ 2 * C * (α x).real Set.univ := h
    _ ≤ 2 * C * c := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * (c : ℝ) * C := by ring

end Integrals

end Kallenberg.Internal.Feller

namespace Kallenberg.Internal.Feller

section Operator

variable {S : Type*} [MeasurableSpace S]

private lemma jumpGenerator_apply_eq (α : Kernel S S) [IsFiniteKernel α]
    {g : S → ℝ} (hg : Measurable g) (hgb : ∃ C, ∀ x, |g x| ≤ C) (x : S) :
    α.jumpGenerator g x = (∫ y, g y ∂α x) - g x * (α x Set.univ).toReal := by
  obtain ⟨C, hC⟩ := hgb
  have hint : Integrable g (α x) :=
    Integrable.of_bound (hg.stronglyMeasurable.aestronglyMeasurable) C (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact hC y)
  have hconst : Integrable (fun _ : S => g x) (α x) := integrable_const (g x)
  change (∫ y, (g y - g x) ∂α x) = (∫ y, g y ∂α x) - g x * (α x Set.univ).toReal
  rw [integral_sub hint hconst, integral_const, smul_eq_mul, measureReal_def]
  ring

private lemma jumpGenerator_add (α : Kernel S S) [IsFiniteKernel α]
    {g h : S → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hgb : ∃ C, ∀ x, |g x| ≤ C) (hhb : ∃ C, ∀ x, |h x| ≤ C) (x : S) :
    α.jumpGenerator (fun y => g y + h y) x = α.jumpGenerator g x + α.jumpGenerator h x := by
  obtain ⟨Cg, hCg⟩ := hgb
  obtain ⟨Ch, hCh⟩ := hhb
  have hintg : Integrable g (α x) :=
    Integrable.of_bound (hg.stronglyMeasurable.aestronglyMeasurable) Cg (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hCg y)
  have hinth : Integrable h (α x) :=
    Integrable.of_bound (hh.stronglyMeasurable.aestronglyMeasurable) Ch (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hCh y)
  have hintgx : Integrable (fun y => g y - g x) (α x) := hintg.sub (integrable_const (g x))
  have hinthx : Integrable (fun y => h y - h x) (α x) := hinth.sub (integrable_const (h x))
  change (∫ y, ((fun y => g y + h y) y - (fun y => g y + h y) x) ∂α x) =
    (∫ y, (g y - g x) ∂α x) + (∫ y, (h y - h x) ∂α x)
  have hpoint : (fun y => (fun y => g y + h y) y - (fun y => g y + h y) x) =
      fun y => (g y - g x) + (h y - h x) := by
    funext y
    simp only
    ring
  rw [hpoint, integral_add hintgx hinthx]

private lemma jumpGenerator_smul (α : Kernel S S) [IsFiniteKernel α] (a : ℝ)
    {g : S → ℝ} (hg : Measurable g) (hgb : ∃ C, ∀ x, |g x| ≤ C) (x : S) :
    α.jumpGenerator (fun y => a * g y) x = a * α.jumpGenerator g x := by
  obtain ⟨C, hC⟩ := hgb
  have hintg : Integrable g (α x) :=
    Integrable.of_bound (hg.stronglyMeasurable.aestronglyMeasurable) C (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hC y)
  change (∫ y, (a * g y) - (a * g x) ∂α x) = a * ∫ y, (g y - g x) ∂α x
  have hpoint : (fun y => (a * g y) - (a * g x)) = fun y => a * (g y - g x) := by
    funext y
    ring
  rw [hpoint, integral_const_mul]

private lemma measurable_transitionOpBounded (μ : ℝ≥0 → Kernel S S)
    (f : boundedMeasurable S) (t : ℝ≥0) :
    Measurable fun x => (μ t).transitionOp (fun y => f.1 y) x :=
  (f.2.stronglyMeasurable.integral_kernel).measurable

private lemma abs_transitionOpBounded_le (μ : ℝ≥0 → Kernel S S)
    (f : boundedMeasurable S) (t : ℝ≥0) (hμt : IsMarkovKernel (μ t)) (x : S) :
    |(μ t).transitionOp (fun y => f.1 y) x| ≤ ‖f‖ := by
  have _ : IsProbabilityMeasure (μ t x) := hμt.isProbabilityMeasure x
  change |∫ y, f.1 y ∂μ t x| ≤ ‖f‖
  have h := norm_integral_le_of_norm_le_const (μ := μ t x) (f := fun y => f.1 y)
    (C := ‖f‖) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact abs_apply_le_norm f y)
  rw [probReal_univ, mul_one] at h
  simpa [Real.norm_eq_abs] using h

private noncomputable def transitionOpBounded (μ : ℝ≥0 → Kernel S S)
    (f : boundedMeasurable S) (t : ℝ≥0) (hμt : IsMarkovKernel (μ t)) : boundedMeasurable S :=
  mkBoundedMeasurable (fun x => (μ t).transitionOp (fun y => f.1 y) x)
    (measurable_transitionOpBounded μ f t)
    ⟨‖f‖, fun x => abs_transitionOpBounded_le μ f t hμt x⟩

private lemma transitionOpBounded_apply (μ : ℝ≥0 → Kernel S S)
    (f : boundedMeasurable S) (t : ℝ≥0) (hμt : IsMarkovKernel (μ t)) (x : S) :
    (transitionOpBounded μ f t hμt).1 x = (μ t).transitionOp (fun y => f.1 y) x := rfl

private noncomputable def jumpOpLinearMap (α : Kernel S S) [IsFiniteKernel α]
    (c : ℝ≥0) (hc : ∀ x, α x Set.univ ≤ c) :
    boundedMeasurable S →ₗ[ℝ] boundedMeasurable S where
  toFun F :=
    mkBoundedMeasurable (fun x => α.jumpGenerator (fun y => F.1 y) x)
      (measurable_jumpGenerator α F.2 ⟨‖F‖, fun y => abs_apply_le_norm F y⟩)
      ⟨2 * (c : ℝ) * ‖F‖, fun x =>
        abs_jumpGenerator_le α hc (norm_nonneg F) (fun y => abs_apply_le_norm F y) x⟩
  map_add' F G := by
    apply Subtype.ext
    apply lp.ext
    funext x
    simp only [mkBoundedMeasurable_apply, Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
    exact jumpGenerator_add α F.2 G.2 ⟨‖F‖, fun y => abs_apply_le_norm F y⟩
      ⟨‖G‖, fun y => abs_apply_le_norm G y⟩ x
  map_smul' a F := by
    apply Subtype.ext
    apply lp.ext
    funext x
    simp only [mkBoundedMeasurable_apply, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
    simpa using jumpGenerator_smul α a F.2 ⟨‖F‖, fun y => abs_apply_le_norm F y⟩ x

private noncomputable def jumpOp (α : Kernel S S) [IsFiniteKernel α] (c : ℝ≥0)
    (hc : ∀ x, α x Set.univ ≤ c) :
    boundedMeasurable S →L[ℝ] boundedMeasurable S :=
  (jumpOpLinearMap α c hc).mkContinuous (2 * (c : ℝ)) fun F => by
    have hC : 0 ≤ 2 * (c : ℝ) * ‖F‖ := by positivity
    have hnorm : ‖(jumpOpLinearMap α c hc F).1‖ ≤ 2 * (c : ℝ) * ‖F‖ := by
      apply lp.norm_le_of_forall_le hC
      intro x
      rw [Real.norm_eq_abs]
      exact abs_jumpGenerator_le α hc (norm_nonneg F) (fun y => abs_apply_le_norm F y) x
    simpa using hnorm

private lemma jumpOp_apply (α : Kernel S S) [IsFiniteKernel α] (c : ℝ≥0)
    (hc : ∀ x, α x Set.univ ≤ c) (F : boundedMeasurable S) (x : S) :
    (jumpOp α c hc F).1 x = α.jumpGenerator (fun y => F.1 y) x := rfl

end Operator

end Kallenberg.Internal.Feller

namespace Kallenberg.Internal.Feller

section ExpReg

variable {S : Type*} [MeasurableSpace S]

private lemma norm_exp_le_exp_norm_clm
    (A : boundedMeasurable S →L[ℝ] boundedMeasurable S) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have : CompleteSpace (boundedMeasurable S) := completeSpace_boundedMeasurable
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hreal : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * ‖A‖ ^ n) (Real.exp ‖A‖) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (‖A‖ : ℝ)
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using h
  apply HasSum.norm_le_of_bounded hsum hreal
  intro n
  calc
    ‖((n.factorial : ℝ)⁻¹) • A ^ n‖ ≤ ‖((n.factorial : ℝ)⁻¹)‖ * ‖A ^ n‖ := norm_smul_le _ _
    _ = (n.factorial : ℝ)⁻¹ * ‖A ^ n‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    _ ≤ (n.factorial : ℝ)⁻¹ * ‖A‖ ^ n := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      rcases n with _ | n
      · rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]
        exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := boundedMeasurable S)
      · exact norm_pow_le' A (Nat.succ_pos n)

private lemma hasDerivAt_exp_smul_const_apply
    (A : boundedMeasurable S →L[ℝ] boundedMeasurable S)
    (f : boundedMeasurable S) (x : S) (r : ℝ) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • A) f).1 x)
      ((A (NormedSpace.exp (r • A) f)).1 x) r := by
  have : CompleteSpace (boundedMeasurable S) := completeSpace_boundedMeasurable
  let eval : (boundedMeasurable S →L[ℝ] boundedMeasurable S) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun B => (B f).1 x
        map_add' := fun B C => by
          simp [Submodule.coe_add]
        map_smul' := fun a B => by
          simp [lp.coeFn_smul] }
      ‖f‖ (fun B => by
        rw [Real.norm_eq_abs]
        calc
          |(B f).1 x| ≤ ‖B f‖ := abs_apply_le_norm (B f) x
          _ ≤ ‖B‖ * ‖f‖ := B.le_opNorm f
          _ = ‖f‖ * ‖B‖ := by ring)
  have hExp : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A))
      (A * NormedSpace.exp (r • A)) r :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) A r
  have hcomp := (eval.hasFDerivAt).comp_hasDerivAt r hExp
  convert hcomp using 1
  · rfl
  · simp [eval, mul_apply_eq_comp]

end ExpReg

end Kallenberg.Internal.Feller

namespace Kallenberg.Internal.Feller

section Main

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]

private lemma transitionOp_eq_exp_aux {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) {c : ℝ≥0} (hc : ∀ x, α x Set.univ ≤ c)
    (A : boundedMeasurable S →L[ℝ] boundedMeasurable S)
    (hA : ∀ g x, (A g).1 x = α.jumpGenerator (fun y => g.1 y) x)
    (hμ : ∀ t, IsMarkovKernel (μ t))
    (f : boundedMeasurable S) (a : ℝ≥0) :
    ∀ s ∈ Set.Icc (0 : ℝ) (a : ℝ), ∀ x : S,
      (transitionOpBounded μ f s.toNNReal (hμ s.toNNReal) - NormedSpace.exp (s • A) f).1 x = 0 := by
  have : IsFiniteKernel α := isFiniteKernel_of_bound hc
  have hts : Kernel.IsTransitionSemigroup μ := hα.choose_spec.1.isTransitionSemigroup
  have hμ0 : μ 0 = Kernel.id := hts.zero
  have : CompleteSpace (boundedMeasurable S) := completeSpace_boundedMeasurable
  let T : ℝ → boundedMeasurable S := fun s => transitionOpBounded μ f s.toNNReal (hμ s.toNNReal)
  let v : ℝ → boundedMeasurable S := fun s => NormedSpace.exp (s • A) f
  let u : ℝ → boundedMeasurable S := fun s => T s - v s
  have hu_apply (s : ℝ) (x : S) : (u s).1 x = (T s).1 x - (v s).1 x := by
    dsimp [u]
  have hT_deriv (r : ℝ) (hr : 0 ≤ r) (x : S) :
      HasDerivWithinAt (fun s : ℝ => (T s).1 x) ((A (T r)).1 x) (Set.Ici 0) r := by
    have h := (hasDerivWithinAt_semigroup hα (f := fun y => f.1 y) f.2
      ⟨‖f‖, fun y => abs_apply_le_norm f y⟩ x).1 r.toNNReal
    rw [Real.coe_toNNReal r hr] at h
    convert h using 1
    · ext s
      dsimp [T]
      rw [transitionOpBounded_apply]
      rfl
    · rw [hA]
      dsimp [T, Kernel.jumpGenerator]
      simp only [transitionOpBounded_apply]
      rfl
  have hv_deriv (r : ℝ) (hr : 0 ≤ r) (x : S) :
      HasDerivAt (fun s : ℝ => (v s).1 x) ((A (v r)).1 x) r := by
    dsimp [v]
    exact hasDerivAt_exp_smul_const_apply A f x r
  have hu_deriv (r : ℝ) (hr : 0 ≤ r) (x : S) :
      HasDerivWithinAt (fun s : ℝ => (u s).1 x) ((A (u r)).1 x) (Set.Ici 0) r := by
    have hsub := (hT_deriv r hr x).sub (hv_deriv r hr x).hasDerivWithinAt
    have hlin : (A (u r)).1 x = (A (T r)).1 x - (A (v r)).1 x := by
      have hmap : A (u r) = A (T r) - A (v r) := by
        simp [u, v, T, map_sub]
      rw [hmap]
      simp
    rw [hlin]
    exact hsub
  have hu_zero (x : S) : (u 0).1 x = 0 := by
    have hT0 : (T 0).1 x = f.1 x := by
      dsimp [T]
      rw [Real.toNNReal_zero, transitionOpBounded_apply, hμ0]
      change (∫ y, f.1 y ∂Measure.dirac x) = f.1 x
      rw [integral_dirac' f.1 x f.2.stronglyMeasurable]
    have hv0 : (v 0).1 x = f.1 x := by
      dsimp [v]
      rw [zero_smul, NormedSpace.exp_zero]
      simp
    rw [hu_apply, hT0, hv0, sub_self]
  let Cexp : ℝ := Real.exp ((a : ℝ) * ‖A‖)
  let M : ℝ := (1 + Cexp) * ‖f‖
  have hM_nonneg : 0 ≤ M := by
    dsimp [M, Cexp]
    exact mul_nonneg (by linarith [Real.exp_pos ((a : ℝ) * ‖A‖)]) (norm_nonneg f)
  have hT_bound (s : ℝ) (x : S) : |(T s).1 x| ≤ ‖f‖ := by
    dsimp [T]
    rw [transitionOpBounded_apply]
    exact abs_transitionOpBounded_le μ f s.toNNReal (hμ s.toNNReal) x
  have hv_bound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (a : ℝ)) (x : S) :
      |(v s).1 x| ≤ Cexp * ‖f‖ := by
    have hs0 : 0 ≤ s := hs.1
    have hsa : s ≤ (a : ℝ) := hs.2
    calc
      |(v s).1 x| ≤ ‖v s‖ := abs_apply_le_norm (v s) x
      _ = ‖NormedSpace.exp (s • A) f‖ := rfl
      _ ≤ ‖NormedSpace.exp (s • A)‖ * ‖f‖ := (NormedSpace.exp (s • A)).le_opNorm f
      _ ≤ Real.exp ‖s • A‖ * ‖f‖ := by
        gcongr
        exact norm_exp_le_exp_norm_clm (s • A)
      _ ≤ Cexp * ‖f‖ := by
        gcongr
        · dsimp [Cexp]
          apply Real.exp_le_exp.mpr
          calc
            ‖s • A‖ ≤ ‖s‖ * ‖A‖ := norm_smul_le s A
            _ = s * ‖A‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hs0]
            _ ≤ (a : ℝ) * ‖A‖ := mul_le_mul_of_nonneg_right hsa (norm_nonneg A)
  have h0_bound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (a : ℝ)) (x : S) :
      |(u s).1 x| ≤ M := by
    rw [hu_apply]
    calc
      |(T s).1 x - (v s).1 x| ≤ |(T s).1 x| + |(v s).1 x| := abs_sub _ _
      _ ≤ ‖f‖ + Cexp * ‖f‖ := add_le_add (hT_bound s x) (hv_bound s hs x)
      _ = (1 + Cexp) * ‖f‖ := by ring
      _ = M := by dsimp [M]
  have hbound : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) (a : ℝ), ∀ x : S,
      |(u s).1 x| ≤ M * (2 * (c : ℝ) * s) ^ n / n.factorial := by
    intro n
    induction n with
    | zero =>
        intro s hs x
        simpa using h0_bound s hs x
    | succ n ih =>
        intro s hs x
        let B : ℝ → ℝ := fun r => M * (2 * (c : ℝ) * r) ^ (n + 1) / (n + 1).factorial
        let B' : ℝ → ℝ := fun r => 2 * (c : ℝ) * (M * (2 * (c : ℝ) * r) ^ n / n.factorial)
        have hu_cont : ContinuousOn (fun r : ℝ => (u r).1 x) (Set.Icc 0 (a : ℝ)) := by
          have hci : ContinuousOn (fun r : ℝ => (u r).1 x) (Set.Ici 0) := by
            apply HasDerivWithinAt.continuousOn
            intro r hr
            exact hu_deriv r hr x
          exact hci.mono (Set.Icc_subset_Ici_self)
        have hBoundary : ‖(u 0).1 x‖ ≤ B 0 := by
          rw [hu_zero x, norm_zero]
          dsimp [B]
          have hpow : (2 * (c : ℝ) * 0) ^ (n + 1) = 0 := by
            rw [mul_zero, zero_pow (Nat.succ_ne_zero n)]
          rw [hpow, mul_zero, zero_div]
        have hB : ∀ r : ℝ, HasDerivAt B (B' r) r := by
          intro r
          have hlin : HasDerivAt (fun r : ℝ => 2 * (c : ℝ) * r) (2 * (c : ℝ)) r := by
            simpa using ((hasDerivAt_id r).const_mul (2 * (c : ℝ)))
          have hpow : HasDerivAt (fun r : ℝ => (2 * (c : ℝ) * r) ^ (n + 1))
              ((n + 1 : ℕ) * (2 * (c : ℝ) * r) ^ n * (2 * (c : ℝ))) r := by
            convert hlin.pow (n + 1) using 1
            rfl
          have h := hpow.const_mul (M / (n + 1).factorial)
          have hEq : (fun r : ℝ => (M / (n + 1).factorial) * (2 * (c : ℝ) * r) ^ (n + 1)) = B := by
            funext r
            dsimp [B]
            ring
          rw [hEq] at h
          convert h using 1
          dsimp [B']
          rw [Nat.factorial_succ]
          push_cast
          field_simp
        have hFW := image_norm_le_of_norm_deriv_right_le_deriv_boundary
          (f := fun r : ℝ => (u r).1 x)
          (f' := fun r : ℝ => (A (u r)).1 x)
          (B := B) (B' := B')
          hu_cont
          (fun r hr => (hu_deriv r hr.1 x).mono (Set.Ici_subset_Ici.mpr hr.1))
          hBoundary
          hB
          (fun r hr => by
            have hr0 : 0 ≤ r := hr.1
            have hC : 0 ≤ M * (2 * (c : ℝ) * r) ^ n / n.factorial := by
              apply div_nonneg
              · apply mul_nonneg hM_nonneg
                apply pow_nonneg
                have hc0 : (0 : ℝ) ≤ c := c.coe_nonneg
                positivity
              · exact Nat.cast_nonneg _
            have hgC : ∀ y, |(u r).1 y| ≤ M * (2 * (c : ℝ) * r) ^ n / n.factorial :=
              ih r (Set.Ico_subset_Icc_self hr)
            have h := abs_jumpGenerator_le α hc hC hgC x
            rw [Real.norm_eq_abs, hA (u r) x]
            exact h)
        have hres := hFW hs
        rw [Real.norm_eq_abs] at hres
        simpa [B] using hres
  intro s hs x
  have hlim : Tendsto (fun n : ℕ => M * (2 * (c : ℝ) * s) ^ n / n.factorial) atTop (𝓝 0) := by
    have h := FloorSemiring.tendsto_pow_div_factorial_atTop (2 * (c : ℝ) * s)
    have hconst : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
    have hm := hconst.mul h
    simpa [mul_div_assoc, mul_zero] using hm
  have hle : |(u s).1 x| ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards with n
    exact hbound n s hs x
  have habs : |(u s).1 x| = 0 := le_antisymm hle (abs_nonneg _)
  have hu_eq : (u s).1 x = 0 := abs_eq_zero.mp habs
  simpa [u] using hu_eq

/-- [kallenberg2021], Proposition 17.2: let `μ` be the transition semigroup of the pure jump-type
Markov processes with rate kernel `α`, bounded by `c`. On the Banach space of bounded, measurable
functions, the formula `A f (x) = ∫ (f(y) - f(x)) α(x, dy)` defines a bounded operator `A`, and
`T_t = e^{t A}` for all `t ≥ 0`, where `T_t` is the transition operator of `μ_t` and the exponential
series converges in the operator norm. The bound `c = 0` is allowed: then `A = 0`. -/
theorem transitionOp_eq_exp_of_hasRateKernel {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) {c : ℝ≥0} (hc : ∀ x, α x Set.univ ≤ c) :
    ∃ A : boundedMeasurable S →L[ℝ] boundedMeasurable S,
      (∀ f x, (A f).1 x = α.jumpGenerator (fun y => f.1 y) x) ∧
      ∀ (t : ℝ≥0) (f : boundedMeasurable S) (x : S),
        (expSemigroup A t f).1 x = (μ t).transitionOp (fun y => f.1 y) x := by
  have : IsFiniteKernel α := isFiniteKernel_of_bound hc
  have hts : Kernel.IsTransitionSemigroup μ := hα.choose_spec.1.isTransitionSemigroup
  let hμ : ∀ t, IsMarkovKernel (μ t) := hts.isMarkovKernel
  let A : boundedMeasurable S →L[ℝ] boundedMeasurable S := jumpOp α c hc
  refine ⟨A, fun f x => jumpOp_apply α c hc f x, ?_⟩
  intro t f x
  have h := transitionOp_eq_exp_aux (μ := μ) (α := α) hα hc A
    (fun g x => jumpOp_apply α c hc g x) hμ f t (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩ x
  rw [Real.toNNReal_coe] at h
  have hEq : (transitionOpBounded μ f t (hμ t)).1 x = (NormedSpace.exp ((t : ℝ) • A) f).1 x := by
    simpa [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply, sub_eq_zero] using h
  rw [transitionOpBounded_apply] at hEq
  exact hEq.symm

set_option maxHeartbeats 400000 in -- uniform convergence of the exponential series is expensive to elaborate
/-- [kallenberg2021], Proposition 17.2, with an explicit series: for a bounded, measurable function
`f`, `T_t f = ∑_n (t^n / n!) A^n f`, uniformly on `S`, where `A f (x) = ∫ (f(y) - f(x)) α(x, dy)`.
-/
theorem tendstoUniformly_sum_jumpGenerator {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) {c : ℝ≥0} (hc : ∀ x, α x Set.univ ≤ c) {f : S → ℝ}
    (hf : Measurable f) (hfb : ∃ C, ∀ x, |f x| ≤ C) (t : ℝ≥0) :
    TendstoUniformly (fun (N : ℕ) x => ∑ n ∈ Finset.range N, (t : ℝ) ^ n / n.factorial * (α.jumpGenerator^[n] f) x)
      ((μ t).transitionOp f) atTop := by
  obtain ⟨A, hA, hAeq⟩ := transitionOp_eq_exp_of_hasRateKernel hα hc
  have : CompleteSpace (boundedMeasurable S) := completeSpace_boundedMeasurable
  let F : boundedMeasurable S := mkBoundedMeasurable f hf hfb
  have hF_apply : ∀ x, F.1 x = f x := fun x => mkBoundedMeasurable_apply f hf hfb x
  let partialSum : ℕ → boundedMeasurable S := fun N =>
    ∑ n ∈ Finset.range N, ((t : ℝ) ^ n / n.factorial) • (A ^ n) F
  have hA_pow_apply : ∀ (n : ℕ) (x : S), ((A ^ n) F).1 x = (α.jumpGenerator^[n] f) x := by
    intro n
    induction n with
    | zero =>
        intro x
        simp [hF_apply]
    | succ n ih =>
        intro x
        have hfun : (fun y => ((A ^ n) F).1 y) = α.jumpGenerator^[n] f := funext ih
        calc
          ((A ^ (n + 1)) F).1 x = (A ((A ^ n) F)).1 x := by
            rw [pow_succ', mul_apply_eq_comp]
          _ = α.jumpGenerator (fun y => ((A ^ n) F).1 y) x := hA _ x
          _ = α.jumpGenerator (α.jumpGenerator^[n] f) x := by rw [hfun]
          _ = (α.jumpGenerator^[n + 1] f) x := by rw [Function.iterate_succ_apply']
  have hpartial_apply (N : ℕ) (x : S) :
      (partialSum N).1 x =
        ∑ n ∈ Finset.range N, (t : ℝ) ^ n / n.factorial * (α.jumpGenerator^[n] f) x := by
    let ev : boundedMeasurable S →ₗ[ℝ] ℝ :=
      { toFun := fun G => G.1 x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change ev (partialSum N) = _
    dsimp [partialSum]
    rw [map_sum ev]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_smul ev, smul_eq_mul]
    change (t : ℝ) ^ n / n.factorial * ((A ^ n) F).1 x = _
    rw [hA_pow_apply n x]
  have hsumOp : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((t : ℝ) • A) ^ n)
      (expSemigroup A t) := by
    dsimp [expSemigroup]
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((t : ℝ) • A)
  let evalF : (boundedMeasurable S →L[ℝ] boundedMeasurable S) →L[ℝ] boundedMeasurable S :=
    ContinuousLinearMap.apply ℝ (boundedMeasurable S) F
  have hsumPartial : HasSum (fun n : ℕ => ((t : ℝ) ^ n / n.factorial) • ((A ^ n) F))
      (expSemigroup A t F) := by
    have hsmul_pow : ∀ n : ℕ, ((t : ℝ) • A) ^ n = (t : ℝ) ^ n • A ^ n := fun n =>
      smul_pow (t : ℝ) A n
    have h := hsumOp.mapL evalF
    have hEqFun : (fun n : ℕ => evalF (((n.factorial : ℝ)⁻¹) • ((t : ℝ) • A) ^ n)) =
        fun n : ℕ => ((t : ℝ) ^ n / n.factorial) • ((A ^ n) F) := by
      funext n
      dsimp [evalF]
      rw [hsmul_pow n, smul_smul]
      change (((n.factorial : ℝ)⁻¹ * (t : ℝ) ^ n) • A ^ n) F =
        ((t : ℝ) ^ n / n.factorial) • ((A ^ n) F)
      change (((n.factorial : ℝ)⁻¹ * (t : ℝ) ^ n) • ((A ^ n) F)) =
        ((t : ℝ) ^ n / n.factorial) • ((A ^ n) F)
      congr 1
      rw [div_eq_mul_inv, mul_comm]
    have hEqVal : evalF (expSemigroup A t) = expSemigroup A t F := by
      dsimp [evalF]
    rw [hEqFun, hEqVal] at h
    exact h
  have hsumTendsto : Tendsto partialSum atTop (𝓝 (expSemigroup A t F)) := by
    simpa [partialSum] using hsumPartial.tendsto_sum_nat
  have hunif : TendstoUniformly (fun N x => (partialSum N).1 x)
      (fun x => (expSemigroup A t F).1 x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hev : ∀ᶠ N in atTop, dist (expSemigroup A t F) (partialSum N) < ε := by
      have h := (Metric.tendsto_nhds.mp hsumTendsto) ε hε
      filter_upwards [h] with N hN
      rwa [dist_comm]
    filter_upwards [hev] with N hN
    intro x
    calc
      dist ((expSemigroup A t F).1 x) ((partialSum N).1 x)
          = |(expSemigroup A t F).1 x - (partialSum N).1 x| := by rw [Real.dist_eq]
      _ = |((expSemigroup A t F - partialSum N).1 x)| := by
            congr 1
      _ ≤ ‖expSemigroup A t F - partialSum N‖ := abs_apply_le_norm _ x
      _ = dist (expSemigroup A t F) (partialSum N) := by rw [dist_eq_norm]
      _ < ε := hN
  have hfun : (fun (N : ℕ) x => (partialSum N).1 x) =
      fun (N : ℕ) x => ∑ n ∈ Finset.range N, (t : ℝ) ^ n / n.factorial *
        (α.jumpGenerator^[n] f) x := by
    funext N x
    exact hpartial_apply N x
  have hright : (fun x => (expSemigroup A t F).1 x) = (μ t).transitionOp f := by
    funext x
    exact hAeq t F x
  rw [hfun, hright] at hunif
  exact hunif

end Main

end Kallenberg.Internal.Feller
