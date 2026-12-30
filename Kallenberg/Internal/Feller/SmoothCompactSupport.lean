/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.LocalOperatorChecks

/-! # Feller processes: smooth functions with compact support

Constructions in the space `Ĉ^∞` of smooth functions with compact support (`smoothCompactSupport`):
product with a smooth function, and cutoff functions with values in `[0, 1]`. Used for
[kallenberg2021], Theorem 17.24. -/

@[expose] public section

open Filter
open scoped Topology ZeroAtInfty ContDiff

namespace Kallenberg.Internal.Feller

section MulSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Build a member of `smoothCompactSupport E` from a smooth function with compact support. -/
noncomputable def smoothCompactSupportOfContDiff
    (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) :
    smoothCompactSupport E :=
  ⟨{ toContinuousMap := ⟨g, hg.continuous⟩
     zero_at_infty' := hcs.is_zero_at_infty }, hg, hcs⟩

/-- Multiply a member of `smoothCompactSupport E` by any smooth function, pointwise. -/
noncomputable def mulSmooth
    (f : smoothCompactSupport E) (g : E → ℝ) (hg : ContDiff ℝ ∞ g) :
    smoothCompactSupport E :=
  smoothCompactSupportOfContDiff (fun y => f.1 y * g y) (f.2.1.mul hg)
    (f.2.2.mul_right (f' := g))

/-- The values of the product with a smooth function. -/
theorem mulSmooth_apply (χ : smoothCompactSupport E) (p : E → ℝ) (hp : ContDiff ℝ ∞ p) (y : E) :
    (mulSmooth χ p hp).1 y = χ.1 y * p y := rfl

/-- The product with the constant function `1`. -/
theorem mulSmooth_one (χ : smoothCompactSupport E) :
    mulSmooth χ (fun _ : E => (1 : ℝ)) contDiff_const = χ := by
  apply Subtype.ext
  ext y
  simp [mulSmooth, smoothCompactSupportOfContDiff]

/-- Products with equal smooth functions are equal. -/
theorem mulSmooth_congr (χ : smoothCompactSupport E) {p q : E → ℝ} (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (h : p = q) :
    mulSmooth χ p hp = mulSmooth χ q hq := by
  subst h
  rfl

/-- The product with a smooth function is linear in this function. -/
theorem mulSmooth_sub_smul (χ : smoothCompactSupport E) (p q : E → ℝ) (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (c : ℝ) :
    mulSmooth χ p hp - c • mulSmooth χ q hq =
      mulSmooth χ (fun y => p y - c * q y) (hp.sub (contDiff_const.mul hq)) := by
  apply Subtype.ext
  ext y
  simp [mulSmooth, smoothCompactSupportOfContDiff]
  ring

end MulSmooth

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth bump function with values in `[0, 1]`, compact support inside an open set `V`, and
equal to `1` near any prescribed point of `V`. -/
theorem exists_smooth_bump_subset {V : Set E} (hV : IsOpen V) {x : E} (hx : x ∈ V) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ y, 0 ≤ χ y) ∧
      (∀ y, χ y ≤ 1) ∧ tsupport χ ⊆ V ∧ χ =ᶠ[𝓝 x] 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x hx
  let b : ContDiffBump x :=
    { rIn := ε / 4, rOut := ε / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun y => b.nonneg, fun y => b.le_one, ?_,
    b.eventuallyEq_one⟩
  rw [b.tsupport_eq]
  intro y hy
  apply hball
  rw [Metric.mem_ball]
  have hle : dist y x ≤ ε / 2 := by simpa [Metric.mem_closedBall] using hy
  linarith

/-- For every point `x`, there is a function in `Ĉ^∞` with values in `[0, 1]` which is equal to `1`
near `x`. -/
theorem exists_smoothCompactSupport_bump (x : E) :
    ∃ χ : smoothCompactSupport E,
      (∀ y, 0 ≤ χ.1 y) ∧ (∀ y, χ.1 y ≤ 1) ∧ χ.1 =ᶠ[𝓝 x] 1 := by
  obtain ⟨χ, hχ_smooth, hχ_cs, hχ_nonneg, hχ_le, _, hχ_one⟩ :=
    exists_smooth_bump_subset isOpen_univ (Set.mem_univ x)
  exact ⟨smoothCompactSupportOfContDiff χ hχ_smooth hχ_cs, hχ_nonneg, hχ_le, hχ_one⟩

/-- For every `n`, there is a function in `Ĉ^∞` with values in `[0, 1]` which is equal to `1` near
every point of the open ball of centre `0` and radius `n`. -/
theorem exists_smoothCompactSupport_ball_cutoff (n : ℕ) :
    ∃ χ : smoothCompactSupport E, (∀ y, 0 ≤ χ.1 y) ∧ (∀ y, χ.1 y ≤ 1) ∧
      ∀ x : E, ‖x‖ < (n : ℝ) → χ.1 =ᶠ[𝓝 x] 1 := by
  obtain ⟨χ, hχ_smooth, hχ_cs, hχ_nonneg, hχ_le, U, hU, hCU, hχ_one⟩ :=
    exists_smooth_cutoff (isCompact_closedBall (0 : E) (n : ℝ))
  refine ⟨smoothCompactSupportOfContDiff χ hχ_smooth hχ_cs, hχ_nonneg, hχ_le, fun x hx ↦ ?_⟩
  filter_upwards [hU.mem_nhds (hCU (mem_closedBall_zero_iff.mpr hx.le))] with y hy
  exact hχ_one y hy

end Cutoff

end Kallenberg.Internal.Feller
