/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosKernels
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.WienerChaos.ClosedChaos
import all Kallenberg.Internal.WienerChaos.ClosedChaos -- private `isClosed_range_integral`

/-! # Auxiliary results: Projection on a single integral order

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.KernelIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

section ChaosProjections

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

/-- The ambient homogeneous chaos of order `n` is the range of the canonical multiple integral of
order `n`. -/
theorem AmbientProjection.range_iff (hζ : IsIsonormal ζ P) (n : ℕ) (x : Lp ℝ 2 P) :
    x ∈ (homogeneousChaos hζ n).toSubmodule ↔
      ∃ f : HilbertTensorPower H n, x = hζ.multipleWienerItoIntegral n f := by
  have hclosed : IsClosed ((LinearMap.range (hζ.multipleWienerItoIntegral n :
      HilbertTensorPower H n →L[ℝ] Lp ℝ 2 P).toLinearMap : Submodule ℝ (Lp ℝ 2 P)) :
        Set (Lp ℝ 2 P)) :=
    Kallenberg.Internal.WienerChaos.isClosed_range_integral hζ n
  change x ∈ (LinearMap.range (hζ.multipleWienerItoIntegral n :
    HilbertTensorPower H n →L[ℝ] Lp ℝ 2 P).toLinearMap).topologicalClosure ↔ _
  rw [hclosed.submodule_topologicalClosure_eq]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, hf.symm⟩, fun ⟨f, hf⟩ ↦ ⟨f, hf.symm⟩⟩

/-- `chaosProjection hζ n` fixes the canonical multiple integrals of order `n` and sends those of
the other orders to zero. -/
theorem AmbientProjection.action (hζ : IsIsonormal ζ P) (n k : ℕ) (f : HilbertTensorPower H k) :
    chaosProjection hζ n (hζ.multipleWienerItoIntegral k f) =
      if k = n then hζ.multipleWienerItoIntegral k f else 0 := by
  by_cases hkn : k = n
  · cases hkn
    rw [ite_eq_left rfl]
    change (homogeneousChaos hζ n).toSubmodule.starProjection
        (hζ.multipleWienerItoIntegral n f) = hζ.multipleWienerItoIntegral n f
    exact (Submodule.starProjection_eq_self_iff (K := (homogeneousChaos hζ n).toSubmodule)).mpr
      ((AmbientProjection.range_iff hζ n _).mpr ⟨f, rfl⟩)
  · rw [ite_eq_right hkn]
    change (homogeneousChaos hζ n).toSubmodule.starProjection
        (hζ.multipleWienerItoIntegral k f) = 0
    rw [Submodule.starProjection_apply_eq_zero_iff]
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hzero : ∀ u ∈ LinearMap.range (hζ.multipleWienerItoIntegral n :
        HilbertTensorPower H n →L[ℝ] Lp ℝ 2 P).toLinearMap,
        inner ℝ u (hζ.multipleWienerItoIntegral k f) = 0 := by
      rintro u ⟨g, rfl⟩
      exact multipleWienerItoIntegral_orthogonal hζ g f (fun h ↦ hkn h.symm)
    exact closure_minimal hzero
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hu

/-- The chaos projections of an element of `L²(ζ)` add up to it in `L²(P)`. -/
theorem AmbientProjection.series (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    HasSum (fun n ↦ chaosProjection hζ n (ξ : Lp ℝ 2 P)) (ξ : Lp ℝ 2 P) := by
  obtain ⟨f, ⟨_hfsym, hfsum⟩, _hfuniq⟩ :=
    Kallenberg.existsUnique_symmetric_kernels_hasSum_multipleWienerItoIntegral hζ ξ
  have hproj : ∀ n : ℕ,
      HasSum (fun k ↦ chaosProjection hζ n (hζ.multipleWienerItoIntegral k (f k)))
        (chaosProjection hζ n (ξ : Lp ℝ 2 P)) :=
    fun n ↦ hfsum.mapL (chaosProjection hζ n)
  have hsingle : ∀ n : ℕ,
      HasSum (fun k ↦ chaosProjection hζ n (hζ.multipleWienerItoIntegral k (f k)))
        (hζ.multipleWienerItoIntegral n (f n)) := by
    intro n
    have h : HasSum (fun k ↦ if k = n then hζ.multipleWienerItoIntegral k (f k) else 0)
        (hζ.multipleWienerItoIntegral n (f n)) := by
      simpa using (hasSum_single n
        (f := fun k ↦ if k = n then hζ.multipleWienerItoIntegral k (f k) else 0)
        (fun k hk ↦ ite_eq_right hk))
    simpa only [AmbientProjection.action hζ n _ (f _)] using h
  have hterm : ∀ n : ℕ,
      chaosProjection hζ n (ξ : Lp ℝ 2 P) = hζ.multipleWienerItoIntegral n (f n) :=
    fun n ↦ (hproj n).unique (hsingle n)
  have hfun : (fun n ↦ hζ.multipleWienerItoIntegral n (f n)) =
      (fun n ↦ chaosProjection hζ n (ξ : Lp ℝ 2 P)) :=
    funext fun n ↦ (hterm n).symm
  rwa [hfun] at hfsum

/-- Check of `chaosProjection`: the projections of a variable of `L²(ζ)` add up to it, in `L²(P)`.
-/
theorem hasSum_chaosProjection (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    HasSum (fun n ↦ chaosProjection hζ n (ξ : Lp ℝ 2 P)) (ξ : Lp ℝ 2 P) :=
  AmbientProjection.series hζ ξ

/-- Check of `chaosProjection`: it keeps the multiple integrals of order `n` and sends those of the
other orders to zero. -/
theorem chaosProjection_multipleWienerItoIntegral (hζ : IsIsonormal ζ P) (n k : ℕ) (f : HilbertTensorPower H k) :
    chaosProjection hζ n (hζ.multipleWienerItoIntegral k f) =
      if k = n then hζ.multipleWienerItoIntegral k f else 0 :=
  AmbientProjection.action hζ n k f

end ChaosProjections

end Kallenberg.Internal.MalliavinCalculus
