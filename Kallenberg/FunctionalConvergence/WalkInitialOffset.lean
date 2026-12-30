/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.FunctionalConvergence.PathTightness
public import Kallenberg.FunctionalConvergence.MarkovChainLimits
import all Kallenberg.Internal.Feller.LevyProcessExamples -- private `isLevyProcess_uniform_motion`
import Kallenberg.Internal.Renewal.InitialLaws
import Kallenberg.Internal.FunctionalConvergence.Independence

/-! # Random walks that do not start at `0`: convergence at one time and convergence of the paths

[kallenberg2021], 23.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-- Evaluation at a point is continuous for the locally uniform topology. -/
private lemma continuous_eval_locallyUniformTopology {T E : Type*} [TopologicalSpace T] [Preorder T] [UniformSpace E] (t : T) :
    Continuous[CadlagMap.locallyUniformTopology T E, inferInstance] fun x : CadlagMap T E ↦ x t := by
  let 𝔖 : Set (Set T) := {K : Set T | IsCompact K}
  have hg : Continuous (Function.eval t ∘ ⇑(UniformOnFun.toFun (β := E) 𝔖)) :=
    (UniformOnFun.uniformContinuous_eval_of_mem E 𝔖 (s := {t}) (x := t) (by simp) (by simp [𝔖])).continuous
  exact @Continuous.comp _ _ _ (CadlagMap.locallyUniformTopology T E) _ _ (fun x ↦ UniformOnFun.ofFun 𝔖 x) _ hg continuous_induced_dom

/-- [kallenberg2021], Theorem 23.14, for random walks with an arbitrary start, which the definition
in Chapter 12 allows: neither equivalence holds. In dimension `1`, for `n ≥ 1`, let `Y n` start at
`1` and have the constant steps `-1 / n`, and let `X n t = Y n ⌊n t⌋`. Then `X n 1 = 0`, and `Z = 0`
is a continuous Lévy process, but `X n 0 = 1`, so that `X n` does not converge to `Z` in
distribution, neither for the Skorohod topology nor for the locally uniform one. For walks started
at `0`, the two assertions of the theorem are `tendstoInDistribution_eval_one_iff_of_isRandomWalk`
and `tendstoInDistribution_eval_one_iff_tendstoLocallyUniformlyInDistribution_of_isRandomWalk`. -/
theorem exists_isRandomWalkFrom_tendstoInDistribution_eval_one_not_tendstoInDistribution :
    ∃ (Y : ℕ → ℕ → Unit → EuclideanSpace ℝ (Fin 1)) (X : ℕ → Unit → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin 1)))
      (Z : Unit → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin 1))),
      (∀ n, ∃ μ ν, IsRandomWalkFrom (Y n) μ ν (Measure.dirac ())) ∧ (∀ n ω t, X n ω t = Y n ⌊(n : ℝ≥0) * t⌋₊ ω) ∧
        IsLevyProcess (fun t ω ↦ Z ω t) (Measure.dirac ()) ∧ (∀ ω, Continuous (Z ω)) ∧
          TendstoInDistribution (fun n ω ↦ X n ω 1) atTop (fun ω ↦ Z ω 1) (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) ∧
            ¬ TendstoInDistribution X atTop Z (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) ∧
              ¬ TendstoLocallyUniformlyInDistribution X atTop Z (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let a : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦ -(n : ℝ)⁻¹ • e
  let Y : ℕ → ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun n k _ ↦ e + k • a n
  let X : ℕ → Unit → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin 1)) := fun n _ ↦
    ⟨fun t ↦ e + ⌊(n : ℝ≥0) * t⌋₊ • a n, by
      simpa [div_eq_mul_inv, mul_comm] using isCadlag_comp_floor_div (fun k ↦ e + k • a n) (n : ℝ≥0)⁻¹⟩
  let Z : Unit → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ⟨fun _ ↦ 0, continuous_const.isCadlag⟩
  have hZc : ∀ ω, Continuous (Z ω) := fun _ ↦ continuous_const
  have hnot : ¬ TendstoLocallyUniformlyInDistribution X atTop Z (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
    intro h
    have hm : Measurable fun x : CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin 1)) ↦ x 0 :=
      (measurable_pi_apply (0 : ℝ≥0)).comp (comap_measurable _)
    have hlim := h.tendsto (fun x ↦ min ‖x 0‖ 1) (hm.norm.min measurable_const)
      (@Continuous.comp _ _ _ (CadlagMap.locallyUniformTopology _ _) _ _ _ (fun y : EuclideanSpace ℝ (Fin 1) ↦ min ‖y‖ 1)
        (continuous_norm.min continuous_const) (continuous_eval_locallyUniformTopology 0))
      ⟨1, fun x ↦ by rw [abs_of_nonneg (by positivity)]; exact min_le_right _ _⟩
    simp [X, Z, e] at hlim
  refine ⟨Y, X, Z, fun n ↦ ⟨Measure.dirac (a n), Measure.dirac e, ?_⟩, fun _ _ _ ↦ rfl, ?_, hZc, ?_, ?_, hnot⟩
  · rw [Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum]
    have h0 : Y n 0 = fun _ ↦ e := by
      funext _
      simp [Y]
    refine ⟨⟨by rw [h0]; exact aemeasurable_const, by rw [h0]; simp⟩,
      fun _ _ ↦ a n, Kallenberg.Internal.FunctionalConvergence.iIndepFun_of_const _, fun _ ↦ ⟨aemeasurable_const, by simp⟩, ?_, ?_⟩
    · rw [h0]
      exact indepFun_const_left _ _
    · exact ae_of_all _ fun ω k ↦ by simp [Y]
  · simpa [Z] using Kallenberg.Internal.Feller.isLevyProcess_uniform_motion (P := Measure.dirac ()) (0 : EuclideanSpace ℝ (Fin 1))
  · refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have h1 : (fun ω ↦ X n ω 1) = fun ω ↦ Z ω 1 := by
      funext _
      simp [X, Z, a, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hnR]
    exact Subtype.ext (by simp only [h1])
  · rwa [tendstoInDistribution_cadlagMap_iff_tendstoLocallyUniformlyInDistribution (ae_of_all _ hZc)]

end Kallenberg
