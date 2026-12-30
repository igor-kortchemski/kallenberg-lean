/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.InvariantKernelLpContractions
public import Kallenberg.Internal.ErgodicTheory.MarkovPathExpectations
public import Kallenberg.Internal.ErgodicTheory.RatioErgodicBounds

/-! # Auxiliary results ([kallenberg2021], 26.8 (ii): ratio limits of the expectations)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.RatioLimit`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section RatioExpectation

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}
  {f g : (ℕ → S) → ℝ}

/-- [kallenberg2021], Corollary 26.8 (ii): under the assumptions of (i), the ratio
`E_x S_n f / E_x S_n g` converges to a finite limit for `ν`-almost every `x` with `E_x S_∞ g > 0`.
The expectation `E_x S_∞ g` is taken in `[0, ∞]`, since it can be infinite. -/
theorem ae_exists_tendsto_integral_sum_shiftPath_div (hν : κ.Invariant ν)
    (hf : Integrable f (ν.bind κ.pathKernel)) (hg : Integrable g (ν.bind κ.pathKernel))
    (hg0 : 0 ≤ᵐ[ν.bind κ.pathKernel] g) :
    ∀ᵐ x ∂ν, 0 < ∫⁻ y, ∑' k : ℕ, ENNReal.ofReal (g (shiftPath k y)) ∂κ.pathKernel x →
      ∃ c : ℝ, Tendsto (fun n : ℕ ↦ (∫ y, ∑ k ∈ Finset.range n, f (shiftPath k y) ∂κ.pathKernel x) /
        ∫ y, ∑ k ∈ Finset.range n, g (shiftPath k y) ∂κ.pathKernel x) atTop (𝓝 c) := by
  obtain ⟨T, hT_pos, hT_eq⟩ := exists_isPositiveLpContraction_transitionOp_one hν
  let F : S → ℝ := fun x ↦ ∫ y, f y ∂κ.pathKernel x
  let G : S → ℝ := fun x ↦ ∫ y, g y ∂κ.pathKernel x
  have hFint : Integrable F ν := integrable_integral_pathKernel hf
  have hGint : Integrable G ν := integrable_integral_pathKernel hg
  let fbar : Lp ℝ 1 ν := (memLp_one_iff_integrable.2 hFint).toLp F
  let gbar : Lp ℝ 1 ν := (memLp_one_iff_integrable.2 hGint).toLp G
  have hfbar : (fbar : S → ℝ) =ᵐ[ν] F := MemLp.coeFn_toLp _
  have hgbar : (gbar : S → ℝ) =ᵐ[ν] G := MemLp.coeFn_toLp _
  have hG_nonneg : 0 ≤ᵐ[ν] G := by
    filter_upwards [Measure.ae_ae_of_ae_bind (Kernel.aemeasurable κ.pathKernel) hg0] with x hx
    exact integral_nonneg_of_ae hx
  have hgbar_ae_nonneg : 0 ≤ᵐ[ν] (gbar : S → ℝ) := by
    filter_upwards [hgbar, hG_nonneg] with x hx hxG
    rwa [hx]
  have hgbar_nonneg : 0 ≤ gbar := (Lp.coeFn_nonneg gbar).mp hgbar_ae_nonneg
  have hsingle_f : ∀ᵐ x ∂ν, ∀ k : ℕ,
      Integrable (fun y ↦ f (shiftPath k y)) (κ.pathKernel x) := by
    filter_upwards [ae_integrable_sum_shiftPath hν hf] with x hx k
    have hsub : Integrable ((fun y ↦ ∑ i ∈ Finset.range (k + 1), f (shiftPath i y)) -
        (fun y ↦ ∑ i ∈ Finset.range k, f (shiftPath i y))) (κ.pathKernel x) :=
      (hx (k + 1)).sub (hx k)
    refine hsub.congr ?_
    filter_upwards with y
    simp [Finset.sum_range_succ]
  have hsingle_g : ∀ᵐ x ∂ν, ∀ k : ℕ,
      Integrable (fun y ↦ g (shiftPath k y)) (κ.pathKernel x) := by
    filter_upwards [ae_integrable_sum_shiftPath hν hg] with x hx k
    have hsub : Integrable ((fun y ↦ ∑ i ∈ Finset.range (k + 1), g (shiftPath i y)) -
        (fun y ↦ ∑ i ∈ Finset.range k, g (shiftPath i y))) (κ.pathKernel x) :=
      (hx (k + 1)).sub (hx k)
    refine hsub.congr ?_
    filter_upwards with y
    simp [Finset.sum_range_succ]
  have hiter_f := ae_iterate_eq_integral_shiftPath hν hf T hT_eq fbar hfbar
  have hiter_g := ae_iterate_eq_integral_shiftPath hν hg T hT_eq gbar hgbar
  have hsum_f : ∀ᵐ x ∂ν, ∀ n : ℕ,
      (∫ y, ∑ k ∈ Finset.range n, f (shiftPath k y) ∂κ.pathKernel x) =
        (birkhoffSum T id n fbar : Lp ℝ 1 ν) x := by
    filter_upwards [ae_birkhoffSum_eq_sum (T := T) fbar, hiter_f, hsingle_f] with x hb hiter hsingle
    intro n
    rw [hb n, integral_finsetSum (Finset.range n) (fun k _ ↦ hsingle k)]
    exact Finset.sum_congr rfl fun k _ ↦ (hiter k).symm
  have hsum_g : ∀ᵐ x ∂ν, ∀ n : ℕ,
      (∫ y, ∑ k ∈ Finset.range n, g (shiftPath k y) ∂κ.pathKernel x) =
        (birkhoffSum T id n gbar : Lp ℝ 1 ν) x := by
    filter_upwards [ae_birkhoffSum_eq_sum (T := T) gbar, hiter_g, hsingle_g] with x hb hiter hsingle
    intro n
    rw [hb n, integral_finsetSum (Finset.range n) (fun k _ ↦ hsingle k)]
    exact Finset.sum_congr rfl fun k _ ↦ (hiter k).symm
  have hg_shift_nonneg : ∀ᵐ x ∂ν, ∀ k : ℕ, ∀ᵐ y ∂κ.pathKernel x, 0 ≤ g (shiftPath k y) := by
    rw [ae_all_iff]
    intro k
    have hk_bind : ∀ᵐ y ∂ν.bind κ.pathKernel, 0 ≤ g (shiftPath k y) :=
      (measurePreserving_shiftPath_bind_pathKernel hν k).quasiMeasurePreserving.ae hg0
    exact Measure.ae_ae_of_ae_bind (Kernel.aemeasurable κ.pathKernel) hk_bind
  have hlin : ∀ᵐ x ∂ν,
      (∫⁻ y, ∑' k : ℕ, ENNReal.ofReal (g (shiftPath k y)) ∂κ.pathKernel x) =
        orbitSum T gbar x := by
    filter_upwards [hg_shift_nonneg, hsingle_g, hiter_g] with x hnn hint hiter
    calc
      (∫⁻ y, ∑' k : ℕ, ENNReal.ofReal (g (shiftPath k y)) ∂κ.pathKernel x)
          = ∑' k : ℕ, ∫⁻ y, ENNReal.ofReal (g (shiftPath k y)) ∂κ.pathKernel x := by
            rw [lintegral_tsum]
            intro k
            exact (hint k).aemeasurable.ennreal_ofReal
      _ = ∑' k : ℕ, ENNReal.ofReal (∫ y, g (shiftPath k y) ∂κ.pathKernel x) := by
            refine tsum_congr fun k ↦ ?_
            exact (ofReal_integral_eq_lintegral_ofReal (hint k) (hnn k)).symm
      _ = ∑' k : ℕ, ENNReal.ofReal ((T^[k] gbar : S → ℝ) x) := by
            refine tsum_congr fun k ↦ ?_
            rw [hiter k]
      _ = orbitSum T gbar x := rfl
  have hratio := ae_exists_tendsto_birkhoffSum_div hT_pos fbar hgbar_nonneg
  filter_upwards [hsum_f, hsum_g, hlin, hratio] with x hsf hsg hlx hrx hpos
  rw [hlx] at hpos
  obtain ⟨c, hc⟩ := hrx hpos
  refine ⟨c, hc.congr fun n ↦ ?_⟩
  rw [← hsf n, ← hsg n]

end RatioExpectation

end Kallenberg.Internal.ErgodicTheory
