/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.CompositionOperatorIterates
public import Kallenberg.Internal.ErgodicTheory.MarkovPathExpectations
public import Kallenberg.Internal.ErgodicTheory.RatioErgodicBounds

/-! # Auxiliary results ([kallenberg2021], 26.8 (i): ratio limits along the paths)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.RatioLimit`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
  {f g : (ℕ → S) → ℝ}

/-- [kallenberg2021], Corollary 26.8 (i): for an invariant measure and integrable `f`, `g` with
`g ≥ 0`, the ratio of the partial sums of `f` and `g` along the shifted paths converges almost
everywhere on the set where the sum of `g` is positive. -/
theorem ae_exists_tendsto_sum_shiftPath_div (hν : κ.Invariant ν) (hf : Integrable f (ν.bind κ.pathKernel))
    (hg : Integrable g (ν.bind κ.pathKernel)) (hg0 : 0 ≤ᵐ[ν.bind κ.pathKernel] g) :
    ∀ᵐ y ∂ν.bind κ.pathKernel, 0 < ∑' k : ℕ, ENNReal.ofReal (g (shiftPath k y)) →
      ∃ c : ℝ, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, f (shiftPath k y)) / ∑ k ∈ Finset.range n, g (shiftPath k y))
        atTop (𝓝 c) := by
  let P : Measure (ℕ → S) := ν.bind κ.pathKernel
  let θ : (ℕ → S) → (ℕ → S) := shiftPath 1
  have hθ : MeasurePreserving θ P P := measurePreserving_shiftPath_one_bind_pathKernel hν
  let T : Lp ℝ 1 P →L[ℝ] Lp ℝ 1 P :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ θ hθ).toContinuousLinearMap
  have hT : IsPositiveLpContraction T := by
    simpa [T] using isPositiveLpContraction_compMeasurePreserving_one hθ
  let F : Lp ℝ 1 P := hf.toL1 f
  let G : Lp ℝ 1 P := hg.toL1 g
  have hG0 : 0 ≤ G := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hg.coeFn_toL1, hg0] with y hy hy0
    rw [show (G : (ℕ → S) → ℝ) y = g y from hy]
    exact hy0
  have hratio := Kallenberg.Internal.ErgodicTheory.ae_exists_tendsto_birkhoffSum_div hT F hG0
  have hFsum : ∀ᵐ y ∂P, ∀ n : ℕ,
      (birkhoffSum T id n F : Lp ℝ 1 P) y = ∑ k ∈ Finset.range n, f (shiftPath k y) := by
    filter_upwards [ae_birkhoffSum_compMeasurePreserving_eq hθ hf] with y hy n
    rw [show (birkhoffSum T id n F : Lp ℝ 1 P) y = birkhoffSum θ f n y from hy n]
    simp [birkhoffSum, θ, shiftPath_iterate]
  have hGsum : ∀ᵐ y ∂P, ∀ n : ℕ,
      (birkhoffSum T id n G : Lp ℝ 1 P) y = ∑ k ∈ Finset.range n, g (shiftPath k y) := by
    filter_upwards [ae_birkhoffSum_compMeasurePreserving_eq hθ hg] with y hy n
    rw [show (birkhoffSum T id n G : Lp ℝ 1 P) y = birkhoffSum θ g n y from hy n]
    simp [birkhoffSum, θ, shiftPath_iterate]
  have horbit : ∀ᵐ y ∂P, orbitSum T G y = ∑' k : ℕ, ENNReal.ofReal (g (shiftPath k y)) := by
    filter_upwards [ae_iterate_compMeasurePreserving_eq hθ hg] with y hy
    unfold orbitSum
    refine tsum_congr fun k => ?_
    rw [show (T^[k] G : Lp ℝ 1 P) y = g (θ^[k] y) from hy k]
    simp [θ, shiftPath_iterate]
  filter_upwards [hratio, hFsum, hGsum, horbit] with y hr hfsum hgsum horb hs
  have hs' : 0 < orbitSum T G y := by
    rwa [horb]
  obtain ⟨c, hc⟩ := hr hs'
  refine ⟨c, ?_⟩
  have hfun : (fun n : ℕ => (birkhoffSum T id n F : Lp ℝ 1 P) y /
      (birkhoffSum T id n G : Lp ℝ 1 P) y) =
      (fun n : ℕ => (∑ k ∈ Finset.range n, f (shiftPath k y)) /
        ∑ k ∈ Finset.range n, g (shiftPath k y)) := by
    funext n
    rw [hfsum n, hgsum n]
  rwa [hfun] at hc

end Kallenberg.Internal.ErgodicTheory
