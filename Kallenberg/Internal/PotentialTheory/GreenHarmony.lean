/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.BallGreen
public import Kallenberg.Internal.PotentialTheory.GreenianDomains
-- `import all` for the private `not_exists_ae_domainExitTime_lt_top_fin_zero`
import all Kallenberg.Internal.PotentialTheory.GreenianDomains
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.Internal.PotentialTheory.HarmonicMeanValue
import Kallenberg.Internal.PotentialTheory.SphericalGreen
import Kallenberg.Internal.PotentialTheory.GreenSymmetry
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results: Harmonicity away from the pole

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.GreenFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- In [kallenberg2021], Theorem 34.8 (ii), let `D` be a Greenian open set. For every `y`, the
function `g^D(·, y)` is finite off `y`, and it is harmonic on `D \ {y}` as a real function. For
`y ∉ D` the function is `0`. -/
theorem greenFunction_lt_top_and_harmonicOnNhd {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    (y : EuclideanSpace ℝ (Fin d)) :
    (∀ x, x ≠ y → greenFunction Q D x y < ⊤) ∧
      InnerProductSpace.HarmonicOnNhd (fun x ↦ (greenFunction Q D x y).toReal) (D \ {y}) := by
  by_cases hyD : y ∈ D
  · -- Interior pole: finiteness and harmonicity away from `y`.
    have hfin : ∀ x, x ≠ y → greenFunction Q D x y < ⊤ := by
      intro x hxy
      let r : ℝ := dist x y / 2
      have hrpos : 0 < r := half_pos (dist_pos.mpr hxy)
      have hxB : x ∉ Metric.ball y r := by
        intro hmem
        have hdist : dist x y < r := Metric.mem_ball.mp hmem
        have hrdef : 2 * r = dist x y := by
          dsimp [r]
          ring
        linarith [dist_pos.mpr hxy]
      have hyK : ({y} : Set (EuclideanSpace ℝ (Fin d))) ⊆ D := by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact hyD
      have hyB : ({y} : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball y r := by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact Metric.mem_ball_self hrpos
      obtain ⟨C, hC⟩ := BallGreen.separated hQ hD hG
        (K := {y}) (B := Metric.ball y r) isCompact_singleton hyK Metric.isOpen_ball hyB
      exact lt_of_le_of_lt (hC x hxB y (Set.mem_singleton y)) ENNReal.coe_lt_top
    have hd0 : d ≠ 0 := by
      intro hd
      subst d
      rcases hG with h3 | hfinD
      · omega
      · exact (not_exists_ae_domainExitTime_lt_top_fin_zero hQ) ⟨y, hyD, hfinD y hyD⟩
    have greenHarmonyNeZero : NeZero d := ⟨hd0⟩
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (greenFunction Q D x y).toReal
    have hgmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ greenFunction Q D x y :=
      (measurable_greenFunction hQ hD).comp (measurable_id.prodMk measurable_const)
    have umeas : Measurable u := hgmeas.ennreal_toReal
    have hbound : ∀ x ∈ D \ {y}, ∃ C : ℝ, ∀ᶠ z in 𝓝 x, |u z| ≤ C := by
      intro x hx
      have hxyn : x ≠ y := by
        simpa [Set.mem_singleton_iff] using hx.2
      let r : ℝ := dist x y / 2
      have hrpos : 0 < r := half_pos (dist_pos.mpr hxyn)
      have hyK : ({y} : Set (EuclideanSpace ℝ (Fin d))) ⊆ D := by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact hyD
      have hyB : ({y} : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball y r := by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact Metric.mem_ball_self hrpos
      obtain ⟨C, hC⟩ := BallGreen.separated hQ hD hG
        (K := {y}) (B := Metric.ball y r) isCompact_singleton hyK Metric.isOpen_ball hyB
      refine ⟨(C : ℝ), ?_⟩
      filter_upwards [Metric.ball_mem_nhds x hrpos] with z hz
      have hz_notB : z ∉ Metric.ball y r := by
        intro hzB
        have hzx : dist z x < r := Metric.mem_ball.mp hz
        have hzy : dist z y < r := Metric.mem_ball.mp hzB
        have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
        rw [dist_comm x z] at htri
        have hrdef : 2 * r = dist x y := by
          dsimp [r]
          ring
        linarith
      have hle : greenFunction Q D z y ≤ (C : ℝ≥0∞) :=
        hC z hz_notB y (Set.mem_singleton y)
      have hu_le : u z ≤ (C : ℝ) := by
        calc
          u z = (greenFunction Q D z y).toReal := rfl
          _ ≤ ((C : ℝ≥0∞)).toReal := ENNReal.toReal_mono ENNReal.coe_ne_top hle
          _ = (C : ℝ) := by simp
      have huz_nonneg : 0 ≤ u z := ENNReal.toReal_nonneg
      rw [abs_of_nonneg huz_nonneg]
      exact hu_le
    have hint_eq : ∀ x r, 0 < r → Metric.closedBall x r ⊆ D \ {y} →
        ∫ z, u z ∂sphereUniform x r = u x := by
      intro x r hr hc
      have hxmem : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
      have hxne : x ≠ y := by
        have hxnot : x ∉ ({y} : Set (EuclideanSpace ℝ (Fin d))) := (hc hxmem).2
        simpa [Set.mem_singleton_iff] using hxnot
      have hcD : Metric.closedBall x r ⊆ D := hc.trans Set.sdiff_subset
      have hy_notball : y ∉ Metric.ball x r := by
        intro hyb
        have hyc : y ∈ Metric.closedBall x r := Metric.ball_subset_closedBall hyb
        exact (hc hyc).2 (Set.mem_singleton y)
      have hsphere := SphericalGreen.lintegral_greenFunction_sphereUniform hQ hD x y hr hcD hy_notball
      have hlint_ne : (∫⁻ z, greenFunction Q D z y ∂sphereUniform x r) ≠ ⊤ := by
        rw [hsphere]
        exact ne_of_lt (hfin x hxne)
      have hae : ∀ᵐ z ∂sphereUniform x r, greenFunction Q D z y < ⊤ :=
        ae_lt_top hgmeas hlint_ne
      calc
        ∫ z, u z ∂sphereUniform x r
            = ∫ z, (greenFunction Q D z y).toReal ∂sphereUniform x r := rfl
        _ = (∫⁻ z, greenFunction Q D z y ∂sphereUniform x r).toReal :=
              MeasureTheory.integral_toReal hgmeas.aemeasurable hae
        _ = (greenFunction Q D x y).toReal := by rw [hsphere]
        _ = u x := rfl
    have hMVP : HasMeanValueProperty u (D \ {y}) :=
      ⟨Set.measurable_restrict_apply (D \ {y}) umeas, hbound, hint_eq⟩
    have hDE : IsOpen (D \ {y}) := hD.sdiff isClosed_singleton
    have hHarm : InnerProductSpace.HarmonicOnNhd u (D \ {y}) :=
      (harmonicOnNhd_iff_hasMeanValueProperty_and_contDiffOn hDE u).1.2 hMVP
    exact ⟨hfin, hHarm⟩
  · -- The pole is outside `D`: the Green function vanishes.
    have hzero : ∀ x, greenFunction Q D x y = 0 := fun x ↦
      GreenSymmetry.greenFunction_eq_zero_of_notMem Q D x y (Or.inr hyD)
    have hu : (fun x ↦ (greenFunction Q D x y).toReal) = fun _ ↦ (0 : ℝ) := by
      funext x
      rw [hzero x]
      simp
    refine ⟨?_, ?_⟩
    · intro x _
      rw [hzero x]
      exact ENNReal.zero_lt_top
    · rw [hu]
      exact InnerProductSpace.harmonicOnNhd_const 0

end Kallenberg.Internal.PotentialTheory
