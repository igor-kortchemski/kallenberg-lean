/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness

/-! # Auxiliary results: Disjoint indicator products and sums

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped ENNReal

universe u w

namespace Kallenberg.Internal.WienerChaos

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Theorem 14.21, formula (10): on an elementary sum of disjoint indicator
tensors, the canonical integral is the corresponding sum of products of coordinate integrals. -/
theorem multipleWienerItoIntegral_elementarySum {S : Type u} [MeasurableSpace S]
    {μ : Measure S} {ζ : Lp ℝ 2 μ → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {m n : ℕ} (c : Fin m → ℝ) (A : Fin m → Fin n → Set S)
    (hA : ∀ j i, MeasurableSet (A j i))
    (hdisj : ∀ j i k, i ≠ k → Disjoint (A j i) (A j k))
    (hfin : ∀ j i, μ (A j i) ≠ ∞) :
    hζ.multipleWienerItoIntegral n
        (∑ j, c j • pureTensor (fun i ↦ indicatorConstLp 2 (hA j i) (hfin j i) 1)) =ᵐ[P]
      fun ω ↦ ∑ j, c j * ∏ i, ζ (indicatorConstLp 2 (hA j i) (hfin j i) 1) ω := by
  classical
  let h : Fin m → Fin n → Lp ℝ 2 μ :=
    fun j i ↦ indicatorConstLp 2 (hA j i) (hfin j i) (1 : ℝ)
  have horth : ∀ j, Pairwise (fun i k ↦ inner ℝ (h j i) (h j k) = 0) := by
    intro j i k hik
    dsimp only [h]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      (hA j i) (hA j k) (hfin j i) (hfin j k)]
    rw [Set.disjoint_iff_inter_eq_empty.mp (hdisj j i k hik)]
    simp
  have hmap :
      hζ.multipleWienerItoIntegral n (∑ j, c j • pureTensor (h j)) =
        ∑ j, c j • hζ.multipleWienerItoIntegral n (pureTensor (h j)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact map_smul _ _ _
  change hζ.multipleWienerItoIntegral n (∑ j, c j • pureTensor (h j)) =ᵐ[P]
    fun ω ↦ ∑ j, c j * ∏ i, ζ (h j i) ω
  rw [hmap]
  have hsep : ∀ j : Fin m, ∀ᵐ ω ∂P,
      (c j • hζ.multipleWienerItoIntegral n (pureTensor (h j))) ω =
        c j * ∏ i, ζ (h j i) ω := by
    intro j
    filter_upwards [Lp.coeFn_smul (c j) (hζ.multipleWienerItoIntegral n (pureTensor (h j))),
      hζ.multipleWienerItoIntegral_pureTensor n (h j) (horth j)] with ω hsmul hprod
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hprod]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin m ↦ c j • hζ.multipleWienerItoIntegral n (pureTensor (h j))),
    Filter.eventually_all.mpr hsep] with ω hsum hω
  rw [hsum]
  exact Finset.sum_congr rfl fun j _ ↦ hω j

/-- Check of `elementaryKernelSubmodule`: every indicator of a measurable subset of `[0, 1]` is an
elementary kernel of order one. -/
theorem indicatorConstLp_mem_elementaryKernelSubmodule {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc 0 1) (hfin : unitIntervalMeasure A ≠ ∞) :
    constantTensor (indicatorConstLp 2 hA hfin (1 : ℝ)) 1 ∈ elementaryKernelSubmodule 1 := by
  refine Submodule.subset_span ?_
  refine ⟨fun _ : Fin 1 ↦ A, fun _ ↦ hA, fun _ ↦ hsub, ?_, fun _ ↦ hfin, ?_⟩
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · rfl

end Kallenberg.Internal.WienerChaos
