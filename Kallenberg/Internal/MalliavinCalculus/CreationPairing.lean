/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.KernelIntegrals
public import Kallenberg.MalliavinCalculus.MalliavinOperators
public import Kallenberg.MalliavinCalculus.GaussianConditioning
public import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
public import Kallenberg.Internal.MalliavinCalculus.CylinderCutoff
public import Kallenberg.Internal.MalliavinCalculus.RankExtension
public import Kallenberg.Internal.MalliavinCalculus.SmoothDivergence
public import Kallenberg.Internal.MalliavinCalculus.WickGradient
public import Kallenberg.Internal.WienerChaos.PureSpan
public import Kallenberg.Internal.WienerChaos.WickOrthogonal
public import Kallenberg.Internal.WienerChaos.WickSplit
public import Kallenberg.Internal.WienerChaos.WienerIsometry
public import Kallenberg.WienerChaos.ChaosExpansion
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Auxiliary results: Integration by parts and homogeneous energy

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IntegralGradients`. The
divergence of a multiple integral times a fixed vector is the multiple integral with one more
factor. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

namespace CreationPairing

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

/-- The divergence of a differentiable scalar variable times a fixed vector, without measurability
of the coordinates. -/
private theorem single [CompleteSpace H] (hζ : IsIsonormal ζ P) {f : Ω → ℝ} {U : Ω → H}
    (hf : HasMalliavinDerivative ζ P 2 f U) (h : H) :
    HasDivergence ζ P (fun ω ↦ f ω • h) (fun ω ↦ f ω * ζ h ω - inner ℝ (U ω) h) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, hZ, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  have hd := (CoordinateVersions.divergence e).2
    (RankExtension.single hZ hZm ((CoordinateVersions.derivative e).1 hf) h)
  refine hd.congr (ae_eq_refl _) ?_
  filter_upwards [e h] with ω hω
  rw [hω]

/-- The divergence of a Wick product times a fixed vector is the Wick product with this vector added
in front. -/
private theorem wick [CompleteSpace H] (hζ : IsIsonormal ζ P) {n : ℕ} (a : Fin n → H) (h : H) :
    HasDivergence ζ P (fun ω ↦ wickProduct ζ a ω • h)
      (wickProduct ζ (Fin.cons (α := fun _ ↦ H) h a)) := by
  cases n with
  | zero =>
    have hd := (hasMalliavinDerivative_multipleWienerItoIntegral_zero hζ (pureTensor a)).congr
      (hζ.multipleWienerItoIntegral_pureTensor_wickProduct 0 a) (ae_eq_refl _)
    convert single hζ hd h using 1
    funext ω
    rw [Subsingleton.elim a Fin.elim0]
    simp
  | succ n =>
    convert single hζ (WickGradient.gradient hζ a) h using 1
    funext ω
    rw [Kallenberg.Internal.WienerChaos.WickSplit.cons, mul_comm (ζ h ω), sum_inner]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [real_inner_smul_left, real_inner_comm h (a i), mul_comm]

/-- Adding a last factor to a pure tensor or a first entry to the tuple gives the same integral. -/
private theorem integral_tensorRight_pure (hζ : IsIsonormal ζ P) {n : ℕ} (a : Fin n → H) (h : H) :
    hζ.multipleWienerItoIntegral (n + 1) (tensorRight n h (pureTensor a)) =
      hζ.multipleWienerItoIntegral (n + 1) (pureTensor (Fin.cons (α := fun _ ↦ H) h a)) := by
  rw [← InnerProductSpace.pureTensor_snoc, Fin.snoc_eq_cons_rotate]
  exact Kallenberg.Internal.WienerChaos.WienerIsometry.perm hζ (Fin.cons (α := fun _ ↦ H) h a) (finRotate (n + 1))

private theorem integral_mul_eq_inner {f : Ω → ℝ} (hf : MemLp f 2 P) (g : Lp ℝ 2 P) :
    ∫ ω, f ω * g ω ∂P = inner ℝ (hf.toLp f) g := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with ω hω
  rw [hω, Real.inner_apply]

/-- The divergence of a multiple integral times a fixed vector is the multiple integral, of the next
order, of the tensor with this vector as last factor. -/
theorem create [CompleteSpace H] (hζ : IsIsonormal ζ P) {n : ℕ} (g : HilbertTensorPower H n) (h : H) :
    HasDivergence ζ P (fun ω ↦ hζ.multipleWienerItoIntegral n g ω • h)
      (hζ.multipleWienerItoIntegral (n + 1) (tensorRight n h g)) := by
  have hmem (k : ℕ) (f : HilbertTensorPower H k) :
      MemGaussianLp ζ (hζ.multipleWienerItoIntegral k f) 2 P :=
    ⟨Lp.memLp _, mem_lpMeas_iff_aestronglyMeasurable.1 (hζ.multipleWienerItoIntegral_mem_lpMeas k f)⟩
  refine ⟨⟨(ContinuousLinearMap.toSpanSingleton ℝ h).comp_memLp' (hmem n g).1, (hmem n g).2.smul_const h⟩,
    hmem _ _, fun ξ V hV ↦ ?_⟩
  have hVh : MemLp (fun ω ↦ inner ℝ (V ω) h) 2 P := hV.2.1.1.inner_const h
  have hiff (f : HilbertTensorPower H n) :
      (∫ ω, inner ℝ (V ω) (hζ.multipleWienerItoIntegral n f ω • h) ∂P =
        ∫ ω, ξ ω * hζ.multipleWienerItoIntegral (n + 1) (tensorRight n h f) ω ∂P) ↔
      inner ℝ (hVh.toLp _) (hζ.multipleWienerItoIntegral n f) =
        inner ℝ (hV.1.1.toLp ξ) (hζ.multipleWienerItoIntegral (n + 1) (tensorRight n h f)) := by
    rw [← integral_mul_eq_inner, ← integral_mul_eq_inner]
    simp only [real_inner_smul_right, mul_comm]
  rw [hiff]
  refine Kallenberg.Internal.WienerChaos.PureSpan.induction (C := fun f ↦
    inner ℝ (hVh.toLp _) (hζ.multipleWienerItoIntegral n f) =
      inner ℝ (hV.1.1.toLp ξ) (hζ.multipleWienerItoIntegral (n + 1) (tensorRight n h f))) ?_ ?_ ?_ ?_ ?_ g
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro a
    rw [← hiff, integral_tensorRight_pure]
    refine ((wick hζ a h).congr ?_
      (hζ.multipleWienerItoIntegral_pureTensor_wickProduct (n + 1) _).symm).2.2 ξ V hV
    filter_upwards [hζ.multipleWienerItoIntegral_pureTensor_wickProduct n a] with ω hω
    rw [hω]
  · simp only [map_zero, inner_zero_right]
  · intro x y hx hy
    simp only [map_add, inner_add_right, hx, hy]
  · intro c x hx
    simp only [map_smul, real_inner_smul_right, hx]

/-- Moving the entry of slot `i` to the front does not change a Wick product, almost surely. -/
private theorem wick_reinsert (hζ : IsIsonormal ζ P) {n : ℕ} (a : Fin (n + 1) → H) (i : Fin (n + 1)) :
    wickProduct ζ (Fin.cons (α := fun _ ↦ H) (a i) (a ∘ i.succAbove)) =ᵐ[P] wickProduct ζ a := by
  obtain ⟨D, hD⟩ := Kallenberg.Internal.WienerChaos.WickOrthogonal.split n
  have hc : Fin.cons (α := fun _ ↦ H) (a i) (a ∘ i.succAbove) = a ∘ D.symm (i, 1) := by
    funext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [Fin.cons_zero, Function.comp_apply, (hD i 1).1]
    · rw [Fin.cons_succ, Function.comp_apply, Function.comp_apply, (hD i 1).2 k, Equiv.Perm.one_apply]
  have h1 := hζ.multipleWienerItoIntegral_pureTensor_wickProduct (n + 1) (a ∘ D.symm (i, 1))
  rw [Kallenberg.Internal.WienerChaos.WienerIsometry.perm] at h1
  rw [hc]
  exact h1.symm.trans (hζ.multipleWienerItoIntegral_pureTensor_wickProduct (n + 1) a)

/-- The divergence of the derivative of a Wick product of order `n + 1` is `n + 1` times this Wick
product. -/
theorem energy [CompleteSpace H] (hζ : IsIsonormal ζ P) {n : ℕ} (a : Fin (n + 1) → H) :
    HasDivergence ζ P (fun ω ↦ ∑ i, wickProduct ζ (a ∘ i.succAbove) ω • a i)
      (fun ω ↦ ((n : ℝ) + 1) * wickProduct ζ a ω) := by
  have hi (i : Fin (n + 1)) :
      HasDivergence ζ P (fun ω ↦ wickProduct ζ (a ∘ i.succAbove) ω • a i) (wickProduct ζ a) :=
    HasDivergence.congr (wick hζ (a ∘ i.succAbove) (a i)) (ae_eq_refl _) (wick_reinsert hζ a i)
  have hs := SmoothDivergence.finsetSum Finset.univ fun i _ ↦ hi i
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] using hs

end CreationPairing

end Kallenberg.Internal.MalliavinCalculus
