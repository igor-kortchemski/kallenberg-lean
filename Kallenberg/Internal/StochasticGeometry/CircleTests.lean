/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.EuclideanTests
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Auxiliary results: Complex and circle processes

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The dimension fact needed by the sphere manifold API. -/
local instance circleFinrankFact : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩

namespace Kallenberg.Internal.StochasticGeometry

namespace CircleTests

/-- The real-linear identification of `ℝ²`, indexed by `Fin 2`, with `ℂ`. -/
private noncomputable def complexOfFinTwo : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearMap

@[simp] private theorem complexOfFinTwo_apply (v : Fin 2 → ℝ) :
    complexOfFinTwo v = v 0 + v 1 * Complex.I := by
  simp [complexOfFinTwo, Complex.equivRealProdCLM_symm_apply]

@[simp] private theorem complexOfFinTwo_re_im (z : ℂ) :
    complexOfFinTwo ![z.re, z.im] = z := by
  simp [Complex.re_add_im]

/-- The unit vector in the direction of a nonzero complex number belongs to the unit circle. -/
private theorem normalized_mem {w : ℂ} (hw : w ≠ 0) :
    ‖w‖⁻¹ • w ∈ Metric.sphere (0 : ℂ) 1 := by
  simp only [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

/-- A smooth test on the circle, pulled back by normalization on the punctured plane and by zero
at the origin. -/
private noncomputable def normalizedTest (f : C^∞⟮𝓡 1, Circle; ℝ⟯) (w : ℂ) : ℝ :=
  if hw : w = 0 then 0 else f ⟨‖w‖⁻¹ • w, normalized_mem hw⟩

/-- The normalized pullback of a smooth circle test is smooth on the punctured plane. -/
private theorem contDiffOn_normalizedTest (f : C^∞⟮𝓡 1, Circle; ℝ⟯) :
    ContDiffOn ℝ ∞ (normalizedTest f) {0}ᶜ := by
  let U : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hnorm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun w : U ↦ ‖(w : ℂ)‖⁻¹ • (w : ℂ)) := by
    intro w
    apply (contMDiffAt_subtype_iff (f := fun z : ℂ ↦ ‖z‖⁻¹ • z)).mpr
    exact (((contDiffAt_norm ℝ w.property).inv
      (norm_ne_zero_iff.mpr w.property)).smul contDiffAt_id).contMDiffAt
  have hnormalizedSphere := ContMDiff.codRestrict_sphere (E := ℂ) (n := 1) hnorm
    (fun w ↦ normalized_mem w.property)
  let n : U → Circle := fun w ↦ ⟨‖(w : ℂ)‖⁻¹ • (w : ℂ), normalized_mem w.property⟩
  have hnormalized : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ n := by
    exact hnormalizedSphere
  have hsub : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun w : U ↦ normalizedTest f (w : ℂ)) := by
    have heq : (fun w : U ↦ normalizedTest f (w : ℂ)) =
        (fun w : U ↦ f (n w)) := by
      funext w
      have hw : (w : ℂ) ≠ 0 := w.property
      unfold normalizedTest
      split_ifs with h
      · exact (hw h).elim
      · rfl
    rw [heq]
    exact f.contMDiff.comp hnormalized
  have hOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (normalizedTest f) {0}ᶜ := by
    intro w hw
    exact (contMDiffAt_subtype_iff.mp (hsub.contMDiffAt (x := ⟨w, hw⟩))).contMDiffWithinAt
  exact hOn.contDiffOn

/-- Every smooth test on the circle has a smooth planar extension which agrees with the test after
real and imaginary coordinates are taken. -/
private theorem exists_contDiff_extension (f : C^∞⟮𝓡 1, Circle; ℝ⟯) :
    ∃ g : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ g ∧
      ∀ z : Circle, g ![(z : ℂ).re, (z : ℂ).im] = f z := by
  have hKU : Metric.sphere (0 : ℂ) 1 ⊆ {0}ᶜ := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by
      intro h
      subst w
      simp at hw
    exact hw0
  obtain ⟨g, hg⟩ := SmoothCutoff.extend 𝓘(ℝ, ℂ) (isCompact_sphere 0 1)
    isOpen_compl_singleton hKU (contDiffOn_normalizedTest f).contMDiffOn
  refine ⟨fun v ↦ g (complexOfFinTwo v), g.contMDiff.contDiff.comp complexOfFinTwo.contDiff,
    fun z ↦ ?_⟩
  change g (complexOfFinTwo ![(z : ℂ).re, (z : ℂ).im]) = f z
  rw [complexOfFinTwo_re_im]
  have hgz : g (z : ℂ) = normalizedTest f (z : ℂ) :=
    (eventually_nhdsSet_iff_forall.mp hg (z : ℂ)
      (show (z : ℂ) ∈ Metric.sphere 0 1 from z.property)).self_of_nhds
  rw [hgz]
  unfold normalizedTest
  split_ifs with h
  · exact (Circle.coe_ne_zero z h).elim
  · simp only [Circle.norm_coe, inv_one, one_smul]
    exact congrArg f (Circle.ext rfl)

end CircleTests

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- Check of `IsManifoldSemimartingale` on the circle: a process in the unit circle is a
semimartingale there iff it is one in `ℂ`. -/
theorem isManifoldSemimartingale_circle_iff [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → Circle} :
    IsManifoldSemimartingale (𝓡 1) 𝓕 P X ↔
      IsComplexContinuousSemimartingale 𝓕 P fun t ω ↦ (X t ω : ℂ) := by
  constructor
  · intro hX
    have hcoeSphere : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞
        ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) :=
      contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) := by
      exact hcoeSphere
    constructor
    · let f : C^∞⟮𝓡 1, Circle; ℝ⟯ :=
        ⟨fun z : Circle ↦ (z : ℂ).re, Complex.reCLM.contDiff.contMDiff.comp hcoe⟩
      change IsContinuousSemimartingale 𝓕 P (fun t ω ↦ f (X t ω))
      exact hX.isContinuousSemimartingale f
    · let f : C^∞⟮𝓡 1, Circle; ℝ⟯ :=
        ⟨fun z : Circle ↦ (z : ℂ).im, Complex.imCLM.contDiff.contMDiff.comp hcoe⟩
      change IsContinuousSemimartingale 𝓕 P (fun t ω ↦ f (X t ω))
      exact hX.isContinuousSemimartingale f
  · intro hX
    let Y : ℝ≥0 → Ω → Fin 2 → ℝ := fun t ω ↦ ![(X t ω : ℂ).re, (X t ω : ℂ).im]
    have hYvec : IsVectorContinuousSemimartingale 𝓕 P Y := by
      intro i
      fin_cases i
      · simpa [Y] using hX.1
      · simpa [Y] using hX.2
    have hY : IsManifoldSemimartingale 𝓘(ℝ, Fin 2 → ℝ) 𝓕 P Y :=
      (isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕).mpr hYvec
    refine ⟨?_, ?_⟩
    · filter_upwards [hY.continuous] with ω hω
      apply continuous_induced_rng.2
      change Continuous (fun t ↦ (X t ω : ℂ))
      have hc := CircleTests.complexOfFinTwo.continuous.comp hω
      have heq : (fun t ↦ CircleTests.complexOfFinTwo (Y t ω)) =
          (fun t ↦ (X t ω : ℂ)) := by
        funext t
        exact CircleTests.complexOfFinTwo_re_im _
      rw [← heq]
      exact hc
    · intro f
      obtain ⟨g, hg, hgX⟩ := CircleTests.exists_contDiff_extension f
      have hsm := isContinuousSemimartingale_comp h𝓕 hYvec (hg.of_le (by norm_num : 2 ≤ ∞))
      simpa only [Y, hgX] using hsm

end Kallenberg.Internal.StochasticGeometry
