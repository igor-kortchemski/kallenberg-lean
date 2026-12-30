/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Kallenberg.Internal.WienerChaos.ClosedChaos
public import Kallenberg.Internal.WienerChaos.FiniteChaos
public import Kallenberg.Internal.WienerChaos.FourierTotal
public import Kallenberg.Internal.WienerChaos.GaussianTilt
public import Kallenberg.Internal.WienerChaos.HermiteMember
public import Kallenberg.Internal.WienerChaos.RawIntegrals
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Auxiliary results: Totality of all orders

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u w

namespace Kallenberg.Internal.WienerChaos

open InnerProductSpace

variable {Ω : Type w} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)

include hζ

/-- An isonormal process is almost surely linear on each finite linear combination. -/
theorem HilbertChaos.ae_eval_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (k : ι → H) :
    ζ (∑ i ∈ s, c i • k i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, c i * ζ (k i) ω := by
  classical
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [(Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hζ 0 0 0 0).1]
      with ω hω
    simpa using hω
  | insert a s ha ih =>
    filter_upwards [ih, (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hζ (c a) 1 (k a)
      (∑ i ∈ s, c i • k i)).1] with ω h1 h2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← h1]
    simpa using h2

/-- The product of a square-integrable variable with the exponential of the absolute value of an
isonormal coordinate is integrable. -/
private lemma integrable_abs_mul_exp_abs {y : Ω → ℝ} (hy : MemLp y 2 P) (h : H) :
    Integrable (fun ω ↦ |y ω| * Real.exp |ζ h ω|) P := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hm : AEMeasurable (ζ h) P := hζ.isGaussianProcess.aemeasurable h
  have h1 : Integrable (fun ω ↦ |y ω| * Real.exp (ζ h ω)) P :=
    hy.norm.integrable_mul (GaussianTilt.exp_two hζ h)
  have h2 : Integrable (fun ω ↦ |y ω| * Real.exp (-ζ h ω)) P := by
    refine (hy.norm.integrable_mul (GaussianTilt.exp_two hζ (-h))).congr ?_
    filter_upwards [(Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hζ (-1) 0 h 0).1]
      with ω hω
    have hω' : ζ (-h) ω = -ζ h ω := by simpa using hω
    simp only [Pi.mul_apply, Real.norm_eq_abs, hω']
  refine (h1.add h2).mono' (hy.norm.aestronglyMeasurable.mul
    (measurable_norm.comp_aemeasurable hm).exp.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_abs_le _) (abs_nonneg _)

/-- A square-integrable variable orthogonal to all powers of an isonormal coordinate is orthogonal
to its complex exponential. -/
theorem HilbertChaos.integral_mul_cexp_eq_zero {y : Ω → ℝ} (hy : MemLp y 2 P) (h : H)
    (h0 : ∀ r : ℕ, ∫ ω, y ω * ζ h ω ^ r ∂P = 0) :
    ∫ ω, (y ω : ℂ) * Complex.exp (Complex.I * (ζ h ω : ℂ)) ∂P = 0 := by
  have hm : AEMeasurable (ζ h) P := hζ.isGaussianProcess.aemeasurable h
  have hb (ω : Ω) : HasSum (fun r : ℕ ↦ |y ω| * (|ζ h ω| ^ r / r.factorial))
      (|y ω| * Real.exp |ζ h ω|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp |ζ h ω|).mul_left _
  have key : HasSum (fun r : ℕ ↦ ∫ ω, (y ω : ℂ) *
      ((Complex.I * (ζ h ω : ℂ)) ^ r / r.factorial) ∂P)
      (∫ ω, (y ω : ℂ) * Complex.exp (Complex.I * (ζ h ω : ℂ)) ∂P) := by
    refine hasSum_integral_of_dominated_convergence
      (fun r ω ↦ |y ω| * (|ζ h ω| ^ r / r.factorial)) (fun r ↦ ?_)
      (fun r ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ (hb ω).summable) ?_
      (.of_forall fun ω ↦ ?_)
    · have hym := hy.aestronglyMeasurable.aemeasurable
      exact AEMeasurable.aestronglyMeasurable (by fun_prop)
    · simp
    · simpa only [(hb _).tsum_eq] using integrable_abs_mul_exp_abs hζ hy h
    · rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (Complex.I * (ζ h ω : ℂ))).mul_left _
  have hz (r : ℕ) : ∫ ω, (y ω : ℂ) * ((Complex.I * (ζ h ω : ℂ)) ^ r / r.factorial) ∂P = 0 := by
    have he (ω : Ω) : (y ω : ℂ) * ((Complex.I * (ζ h ω : ℂ)) ^ r / r.factorial) =
        Complex.I ^ r / r.factorial * ((y ω * ζ h ω ^ r : ℝ) : ℂ) := by
      push_cast
      ring
    simp_rw [he]
    rw [integral_const_mul, integral_complex_ofReal, h0 r]
    simp
  simp_rw [hz] at key
  exact key.unique hasSum_zero

/-- An element of `L²(σ(ζ), P)` orthogonal to every polynomial chaos vanishes. -/
theorem HilbertChaos.eq_zero_of_forall_inner_polynomialChaos (Y : IsonormalL2 ζ P)
    (hY : ∀ n, ∀ X ∈ isonormalPolynomialChaos ζ P n, inner ℝ X Y = 0) : Y = 0 := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hyL : MemLp (Y : Lp ℝ 2 P) 2 P := Lp.memLp _
  have hpow (h : H) (r : ℕ) : ∫ ω, (Y : Lp ℝ 2 P) ω * ζ h ω ^ r ∂P = 0 := by
    obtain ⟨X, hX, hXe⟩ := HermiteMember.power hζ h r
    have h1 := hY r X hX
    rw [Submodule.coe_inner, L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hXe] with ω hω
    simp [hω]
  have hm (h : H) : AEMeasurable (ζ h) P := hζ.isGaussianProcess.aemeasurable h
  let X : H → Ω → ℝ := fun h ↦ (hm h).mk (ζ h)
  have hX (h : H) : ζ h =ᵐ[P] X h := (hm h).ae_eq_mk
  let Y' : IsonormalL2 X P := ⟨Y, RawIntegrals.transfer hX Y⟩
  have hY' : (Y' : Lp ℝ 2 P) = 0 := by
    refine FourierTotal.zero (fun h ↦ (hm h).measurable_mk) Y' fun I c ↦ ?_
    rw [← HilbertChaos.integral_mul_cexp_eq_zero hζ hyL (∑ i : I, c i • i.val) (hpow _)]
    refine integral_congr_ae ?_
    have hall : ∀ᵐ ω ∂P, ∀ i : I, ζ i.val ω = X i.val ω := ae_all_iff.2 fun i ↦ hX i.val
    filter_upwards [HilbertChaos.ae_eval_sum hζ Finset.univ c (fun i : I ↦ i.val), hall]
      with ω h1 h2
    rw [h1]
    simp only [h2]
    rfl
  exact Subtype.ext hY'

/-- The algebraic sum of the homogeneous chaoses is dense in `L²(σ(ζ), P)`. -/
theorem HilbertChaos.topologicalClosure_iSup_eq_top :
    (⨆ n, (isonormalHomogeneousChaos hζ n).toSubmodule).topologicalClosure = ⊤ := by
  have := completeSpace_isonormalL2 ζ P
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro Y hY
  refine HilbertChaos.eq_zero_of_forall_inner_polynomialChaos hζ Y fun n X hX ↦ ?_
  rw [FiniteChaos.isonormalPolynomialChaos_eq_iSup hζ n] at hX
  have hYn : Y ∈ (⨆ k : Fin (n + 1), isonormalHomogeneousChaos hζ (k : ℕ))ᗮ := by
    rw [← ClosedSubmodule.iInf_orthogonal, ClosedSubmodule.mem_iInf]
    intro k Z hZ
    exact hY Z (le_iSup (fun n ↦ (isonormalHomogeneousChaos hζ n).toSubmodule) (k : ℕ) hZ)
  exact (ClosedSubmodule.mem_orthogonal _ _).1 hYn X hX

/-- [kallenberg2021], Theorem 14.26 (i): the homogeneous chaoses form an orthogonal Hilbert sum of
`L²(σ(ζ), P)`. The generated sigma-field is not completed. -/
theorem isonormalHomogeneousChaos_isHilbertSum :
    haveI := completeSpace_isonormalL2 ζ P
    IsHilbertSum ℝ (fun n ↦ isonormalHomogeneousChaos hζ n)
      (fun n ↦ (isonormalHomogeneousChaos hζ n).subtypeₗᵢ) := by
  have := completeSpace_isonormalL2 ζ P
  have hc (n : ℕ) : CompleteSpace (isonormalHomogeneousChaos hζ n).toSubmodule :=
    (isonormalHomogeneousChaos hζ n).isClosed.completeSpace_coe
  exact IsHilbertSum.mkInternal (F := fun n ↦ (isonormalHomogeneousChaos hζ n).toSubmodule)
    (fun _ _ hij X Y ↦ ClosedChaos.orthogonal hζ hij X.2 Y.2)
    (HilbertChaos.topologicalClosure_iSup_eq_top hζ).ge

end Kallenberg.Internal.WienerChaos
