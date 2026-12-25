/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.CramerWold
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Kallenberg.Internal.LimitTheorems.ImportsCharacteristicFunctions

/-! # Characteristic functions, Laplace transforms and the central limit theorem

[kallenberg2021], 6.1 to 6.5, 6.9, 6.10, 6.14, 6.15, 6.22, 6.23.

For Lemma 6.4 (i), a literal reading with nonnegative frequencies is written as a proposition with a
counterexample; the theorem uses frequencies of both signs. The central limit theorem itself is
Mathlib's. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal Nat

namespace MeasureTheory

/-- [kallenberg2021], Lemma 6.2(ii): the closed nonnegative orthant. -/
def nonnegOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, 0 ≤ x i}

/-- [kallenberg2021], Theorem 6.3(ii): the real Laplace integral, used only at nonnegative
arguments for probability measures concentrated on the nonnegative orthant. -/
noncomputable def laplaceTransform {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, Real.exp (- inner ℝ u x) ∂μ

end MeasureTheory

/-- [kallenberg2021], Lemma 6.1(i): the non-strict tail is bounded by the real part of the
symmetric characteristic-function integral (whose imaginary part vanishes). -/
theorem Kallenberg.tail_le_charFun_integral (μ : ProbabilityMeasure ℝ) {r : ℝ} (hr : 0 < r) :
    (μ : Measure ℝ).real {x | r ≤ |x|} ≤
      r / 2 * ∫ t in -(2 / r)..(2 / r), (1 - charFun (μ : Measure ℝ) t).re := by
  exact MeasureTheory.measureReal_abs_ge_le_integral_charFun μ hr

/-- [kallenberg2021], Lemma 6.1(ii): interval mass is bounded by a characteristic-function
modulus integral. -/
theorem Kallenberg.interval_mass_le_charFun_integral (μ : ProbabilityMeasure ℝ)
    {r : ℝ} (hr : 0 < r) :
    (μ : Measure ℝ).real (Set.Icc (-r) r) ≤
      2 * r * ∫ t in -(1 / r)..(1 / r), ‖charFun (μ : Measure ℝ) t‖ := by
  exact MeasureTheory.measureReal_Icc_le_integral_norm_charFun μ hr

/-- [kallenberg2021], Lemma 6.1(iii): the nonnegative tail is bounded by a scalar Laplace
integral, with support expressed almost everywhere. -/
theorem Kallenberg.tail_le_laplace_integral (μ : ProbabilityMeasure ℝ)
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) {r : ℝ} (hr : 0 < r) :
    (μ : Measure ℝ).real (Set.Ici r) ≤
      2 * (1 - ∫ x, Real.exp (-(r⁻¹ * x)) ∂(μ : Measure ℝ)) := by
  exact MeasureTheory.measureReal_Ici_le_laplace μ hμ hr

/-- [kallenberg2021], Lemma 6.2(i): tightness of an arbitrary family is equivalent to
characteristic-function equicontinuity at zero. -/
theorem Kallenberg.tight_iff_equicontinuousAt_charFun {d : ℕ} {A : Type*}
    (μ : A → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    IsTightMeasureSet (Set.range fun a ↦ (μ a : Measure (EuclideanSpace ℝ (Fin d)))) ↔
      EquicontinuousAt (fun a ↦ charFun (μ a : Measure (EuclideanSpace ℝ (Fin d)))) 0 := by
  exact ⟨fun h ↦ (MeasureTheory.uniformEquicontinuous_charFun_of_isTightMeasureSet μ h).equicontinuous 0,
    MeasureTheory.isTightMeasureSet_of_equicontinuousAt_charFun μ⟩

/-- [kallenberg2021], Lemma 6.2(i), supplement: tightness gives uniform equicontinuity
of the characteristic functions on the whole Euclidean space. -/
theorem Kallenberg.uniformEquicontinuous_charFun_of_tight {d : ℕ} {A : Type*}
    (μ : A → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : IsTightMeasureSet (Set.range fun a ↦ (μ a : Measure (EuclideanSpace ℝ (Fin d))))) :
    UniformEquicontinuous (fun a ↦ charFun (μ a : Measure (EuclideanSpace ℝ (Fin d)))) := by
  exact MeasureTheory.uniformEquicontinuous_charFun_of_isTightMeasureSet μ hμ

/-- [kallenberg2021], Lemma 6.2(ii): Laplace equicontinuity at zero is relative to the
closed orthant and is equivalent to tightness of the supported laws. -/
theorem Kallenberg.tight_iff_equicontinuousWithinAt_laplace {d : ℕ} {A : Type*}
    (μ : A → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : ∀ a, ∀ᵐ x ∂(μ a : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d) :
    IsTightMeasureSet (Set.range fun a ↦ (μ a : Measure (EuclideanSpace ℝ (Fin d)))) ↔
      EquicontinuousWithinAt (fun a ↦ laplaceTransform (μ a : Measure (EuclideanSpace ℝ (Fin d))))
        (nonnegOrthant d) 0 := by
  exact ⟨fun h ↦ (MeasureTheory.uniformEquicontinuousOn_laplaceIntegral_of_tight μ hμ h).equicontinuousOn
    0 (by simp), MeasureTheory.isTightMeasureSet_of_equicontinuousWithinAt_laplaceIntegral μ hμ⟩

/-- [kallenberg2021], Lemma 6.2(ii), supplement: tightness gives uniform equicontinuity
of Laplace transforms on the closed orthant. -/
theorem Kallenberg.uniformEquicontinuousOn_laplace_of_tight {d : ℕ} {A : Type*}
    (μ : A → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hsupp : ∀ a, ∀ᵐ x ∂(μ a : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d)
    (hμ : IsTightMeasureSet (Set.range fun a ↦ (μ a : Measure (EuclideanSpace ℝ (Fin d))))) :
    UniformEquicontinuousOn (fun a ↦ laplaceTransform (μ a : Measure (EuclideanSpace ℝ (Fin d))))
      (nonnegOrthant d) := by
  exact MeasureTheory.uniformEquicontinuousOn_laplaceIntegral_of_tight μ hsupp hμ

/-- [kallenberg2021], Theorem 6.3(i): weak convergence of Euclidean probability laws is
 equivalent to pointwise convergence of their characteristic functions. -/
theorem Kallenberg.weak_convergence_iff_charFun {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    Tendsto μ atTop (𝓝 ν) ↔
      ∀ t, Tendsto (fun n ↦ charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) t) atTop
        (𝓝 (charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) t)) :=
  ProbabilityMeasure.tendsto_iff_tendsto_charFun

/-- [kallenberg2021], Theorem 6.3(i), supplement: characteristic functions converge
uniformly on every bounded set when the laws converge weakly. -/
theorem Kallenberg.uniformOn_charFun_of_weak_convergence {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (hμ : Tendsto μ atTop (𝓝 ν))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn (fun n ↦ charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))))
      (charFun (ν : Measure (EuclideanSpace ℝ (Fin d)))) atTop s := by
  have hpoint := (Kallenberg.weak_convergence_iff_charFun μ ν).mp hμ
  have htight : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d)))) :=
    isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt hpoint
  apply Kallenberg.Internal.LimitTheorems.tendstoUniformlyOn_of_equicontinuousOn_of_isBounded
    hs isClosed_univ (Set.subset_univ s)
  · exact (Kallenberg.uniformEquicontinuous_charFun_of_tight μ htight).equicontinuous.equicontinuousOn _
  · intro x _
    exact hpoint x

/-- [kallenberg2021], Theorem 6.3(ii): weak convergence of orthant-supported laws is
 equivalent to pointwise convergence of their Laplace transforms on that orthant. -/
theorem Kallenberg.weak_convergence_iff_laplace {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : ∀ n, ∀ᵐ x ∂(μ n : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d)
    (hν : ∀ᵐ x ∂(ν : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d) :
    Tendsto μ atTop (𝓝 ν) ↔
      ∀ u ∈ nonnegOrthant d, Tendsto (fun n ↦ laplaceTransform (μ n : Measure (EuclideanSpace ℝ (Fin d))) u)
        atTop (𝓝 (laplaceTransform (ν : Measure (EuclideanSpace ℝ (Fin d))) u)) := by
  constructor
  · intro hlim u hu
    exact Kallenberg.Internal.LimitTheorems.tendsto_laplaceIntegral_of_tendsto μ ν hμ hν hlim hu
  · intro h
    have ht : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d)))) :=
      Kallenberg.Internal.LimitTheorems.isTightMeasureSet_of_tendsto_laplaceIntegral μ hμ
        (Kallenberg.Internal.LimitTheorems.continuousWithinAt_laplaceIntegral
          (ν : Measure (EuclideanSpace ℝ (Fin d))) hν) h
    have ht' : IsTightMeasureSet (Set.range fun n ↦
        (((μ n).map Kallenberg.Internal.LimitTheorems.positiveCoords) : Measure (Fin d → ℝ≥0))) := by
      simpa [Set.range, Set.image] using
        ht.map Kallenberg.Internal.LimitTheorems.continuous_positiveCoords
    have hlap (ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
        (hρ : ∀ᵐ x ∂(ρ : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d)
        (u : Fin d → ℝ≥0) :
        ∫ x, Kallenberg.Internal.LimitTheorems.nnLaplace u x
          ∂((ρ.map Kallenberg.Internal.LimitTheorems.positiveCoords : ProbabilityMeasure (Fin d → ℝ≥0)) :
            Measure (Fin d → ℝ≥0)) =
          laplaceTransform (ρ : Measure (EuclideanSpace ℝ (Fin d)))
            (Kallenberg.Internal.LimitTheorems.ofNonnegCoords u) := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map Kallenberg.Internal.LimitTheorems.continuous_positiveCoords.aemeasurable
          (Kallenberg.Internal.LimitTheorems.nnLaplace u).continuous.aestronglyMeasurable]
      unfold laplaceTransform
      apply integral_congr_ae
      filter_upwards [hρ] with x hx
      rw [Kallenberg.Internal.LimitTheorems.nnLaplace_positiveCoords u x hx, real_inner_comm]
    have hh : Tendsto (fun n ↦ (μ n).map Kallenberg.Internal.LimitTheorems.positiveCoords) atTop
        (𝓝 (ν.map Kallenberg.Internal.LimitTheorems.positiveCoords)) := by
      apply Kallenberg.Internal.LimitTheorems.tendsto_of_nnLaplace ht'
      intro u
      simp only [hlap _ (hμ _), hlap _ hν]
      exact h _ (fun i ↦ (u i).coe_nonneg)
    have hr (ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
        (hρ : ∀ᵐ x ∂(ρ : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d) :
        (ρ.map Kallenberg.Internal.LimitTheorems.positiveCoords).map
          Kallenberg.Internal.LimitTheorems.ofNonnegCoords = ρ := by
      apply Subtype.ext
      change ((ρ : Measure (EuclideanSpace ℝ (Fin d))).map
        Kallenberg.Internal.LimitTheorems.positiveCoords).map
          Kallenberg.Internal.LimitTheorems.ofNonnegCoords = (ρ : Measure (EuclideanSpace ℝ (Fin d)))
      rw [Measure.map_map Kallenberg.Internal.LimitTheorems.continuous_ofNonnegCoords.measurable
        Kallenberg.Internal.LimitTheorems.continuous_positiveCoords.measurable]
      calc
        _ = (ρ : Measure (EuclideanSpace ℝ (Fin d))).map id := Measure.map_congr
          (hρ.mono fun x hx ↦ Kallenberg.Internal.LimitTheorems.ofNonnegCoords_positiveCoords x hx)
        _ = _ := Measure.map_id
    simpa only [hr _ (hμ _), hr _ hν] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh
        Kallenberg.Internal.LimitTheorems.continuous_ofNonnegCoords

/-- [kallenberg2021], Theorem 6.3(ii), supplement: Laplace transforms converge uniformly
on every bounded subset of the orthant when the supported laws converge weakly. -/
theorem Kallenberg.uniformOn_laplace_of_weak_convergence {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hsupp : ∀ n, ∀ᵐ x ∂(μ n : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d)
    (hν : ∀ᵐ x ∂(ν : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d) (hμ : Tendsto μ atTop (𝓝 ν))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Bornology.IsBounded s)
    (hs' : s ⊆ nonnegOrthant d) :
    TendstoUniformlyOn (fun n ↦ laplaceTransform (μ n : Measure (EuclideanSpace ℝ (Fin d))))
      (laplaceTransform (ν : Measure (EuclideanSpace ℝ (Fin d)))) atTop s := by
  have hpoint := (Kallenberg.weak_convergence_iff_charFun μ ν).mp hμ
  have htight : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d)))) :=
    isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt hpoint
  have hclosed : IsClosed (nonnegOrthant d) := by
    unfold nonnegOrthant
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i : Fin d ↦ isClosed_le continuous_const (by fun_prop)
  apply Kallenberg.Internal.LimitTheorems.tendstoUniformlyOn_of_equicontinuousOn_of_isBounded
    hs hclosed hs'
  · exact (Kallenberg.uniformEquicontinuousOn_laplace_of_tight μ hsupp htight).equicontinuousOn
  · intro u hu
    exact (Kallenberg.weak_convergence_iff_laplace μ ν hsupp hν).mp hμ u hu

/-- [kallenberg2021], Lemma 6.4(i), literal reading, as a proposition: uniform approximation of
continuous coordinatewise `2π`-periodic functions by trigonometric polynomials with only nonnegative
integer frequencies. It fails in dimension `2`
(`Kallenberg.not_uniformApproximationNonnegFrequencies`). -/
def Kallenberg.UniformApproximationNonnegFrequencies : Prop :=
  ∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ), Continuous f →
    (∀ x i, f (x + EuclideanSpace.single i (2 * Real.pi)) = f x) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (s : Finset (Fin d → ℕ)) (a b : (Fin d → ℕ) → ℝ), ∀ x,
      |f x - ∑ k ∈ s, (a k * Real.cos (∑ i, (k i : ℝ) * x i) +
        b k * Real.sin (∑ i, (k i : ℝ) * x i))| < ε

/-- [kallenberg2021], Lemma 6.4(i), counterexample to the literal reading in dimension `2`: the
continuous periodic function `cos (x₁ - x₂)` has no uniform approximation with nonnegative
frequencies. -/
theorem Kallenberg.cos_sub_not_approximable_nonneg_frequencies :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.cos (x 0 - x 1)
    Continuous f ∧
      (∀ x i, f (x + EuclideanSpace.single i (2 * Real.pi)) = f x) ∧
      ¬ (∀ ε : ℝ, 0 < ε →
        ∃ (s : Finset (Fin 2 → ℕ)) (a b : (Fin 2 → ℕ) → ℝ), ∀ x,
          |f x - ∑ k ∈ s, (a k * Real.cos (∑ i, (k i : ℝ) * x i) +
            b k * Real.sin (∑ i, (k i : ℝ) * x i))| < ε) := by
  classical
  dsimp only
  refine ⟨by fun_prop, ?_, ?_⟩
  · intro x i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · have he : (x + EuclideanSpace.single (0 : Fin 2) (2 * Real.pi)) 0 -
          (x + EuclideanSpace.single (0 : Fin 2) (2 * Real.pi)) 1 =
          (x 0 - x 1) + 2 * Real.pi := by
        simp [EuclideanSpace.single]
        ring
      simpa only [id_eq] using (congrArg Real.cos he).trans (Real.cos_add_two_pi (x 0 - x 1))
    · have he : (x + EuclideanSpace.single (1 : Fin 2) (2 * Real.pi)) 0 -
          (x + EuclideanSpace.single (1 : Fin 2) (2 * Real.pi)) 1 =
          (x 0 - x 1) - 2 * Real.pi := by
        simp [EuclideanSpace.single]
        ring
      simpa only [id_eq] using (congrArg Real.cos he).trans (Real.cos_sub_two_pi (x 0 - x 1))
  · intro hbad
    obtain ⟨s, a, b, herr⟩ := hbad (1 / 4) (by norm_num)
    let q : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun y i ↦ (y i : UnitAddCircle)
    let κ : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else -1
    let C : (Fin 2 → ℤ) → C(UnitAddTorus (Fin 2), ℂ) := fun k ↦
      (2 : ℂ)⁻¹ • (UnitAddTorus.mFourier k + UnitAddTorus.mFourier (-k))
    let S : (Fin 2 → ℤ) → C(UnitAddTorus (Fin 2), ℂ) := fun k ↦
      (2 * Complex.I : ℂ)⁻¹ •
        (UnitAddTorus.mFourier k + (-1 : ℂ) • UnitAddTorus.mFourier (-k))
    let F : C(UnitAddTorus (Fin 2), ℂ) := C κ
    let P : C(UnitAddTorus (Fin 2), ℂ) :=
      ∑ k ∈ s, ((a k : ℂ) • C (fun i ↦ (k i : ℤ)) + (b k : ℂ) • S (fun i ↦ (k i : ℤ)))
    have hqsurj : Function.Surjective q := by
      intro z
      choose y hy using fun i ↦ QuotientAddGroup.mk_surjective (z i)
      exact ⟨y, funext hy⟩
    have mEval (y : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
        UnitAddTorus.mFourier k (q y) =
          Complex.exp (((∑ i, (k i : ℝ) * (2 * Real.pi * y i) : ℝ) : ℂ) * Complex.I) := by
      simp only [UnitAddTorus.mFourier, q, fourier_coe_apply, ContinuousMap.coe_mk]
      rw [← Complex.exp_sum]
      congr 1
      simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    have mEvalNeg (y : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
        UnitAddTorus.mFourier (-k) (q y) =
          Complex.exp (-((∑ i, (k i : ℝ) * (2 * Real.pi * y i) : ℝ) : ℂ) * Complex.I) := by
      rw [mEval]
      congr 1
      simp only [Pi.neg_apply, Int.cast_neg]
      push_cast
      simp only [neg_mul, Finset.sum_neg_distrib]
    have hCos (y : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
        C k (q y) = (Real.cos (∑ i, (k i : ℝ) * (2 * Real.pi * y i)) : ℂ) := by
      change (2 : ℂ)⁻¹ * (UnitAddTorus.mFourier k (q y) + UnitAddTorus.mFourier (-k) (q y)) = _
      rw [mEval, mEvalNeg, Complex.ofReal_cos, ← Complex.two_cos]
      ring
    have hSin (y : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
        S k (q y) = (Real.sin (∑ i, (k i : ℝ) * (2 * Real.pi * y i)) : ℂ) := by
      let A : ℝ := ∑ i, (k i : ℝ) * (2 * Real.pi * y i)
      have heuler : (2 * Complex.I) * Complex.sin (A : ℂ) =
          Complex.exp ((A : ℂ) * Complex.I) - Complex.exp (-(A : ℂ) * Complex.I) := by
        calc
          (2 * Complex.I) * Complex.sin (A : ℂ) = Complex.I * (2 * Complex.sin (A : ℂ)) := by ring
          _ = Complex.I * ((Complex.exp (-(A : ℂ) * Complex.I) -
              Complex.exp ((A : ℂ) * Complex.I)) * Complex.I) := by rw [← Complex.two_sin]
          _ = (Complex.exp (-(A : ℂ) * Complex.I) - Complex.exp ((A : ℂ) * Complex.I)) *
              (Complex.I * Complex.I) := by ring
          _ = (Complex.exp (-(A : ℂ) * Complex.I) - Complex.exp ((A : ℂ) * Complex.I)) * (-1) := by
            rw [Complex.I_mul_I]
          _ = Complex.exp ((A : ℂ) * Complex.I) - Complex.exp (-(A : ℂ) * Complex.I) := by ring
      change (2 * Complex.I : ℂ)⁻¹ *
        (UnitAddTorus.mFourier k (q y) + (-1 : ℂ) * UnitAddTorus.mFourier (-k) (q y)) = _
      rw [mEval, mEvalNeg, Complex.ofReal_sin]
      change (2 * Complex.I : ℂ)⁻¹ *
        (Complex.exp ((A : ℂ) * Complex.I) + (-1 : ℂ) * Complex.exp (-(A : ℂ) * Complex.I)) = _
      simp only [neg_one_mul, ← sub_eq_add_neg]
      rw [← heuler]
      field_simp [Complex.I_ne_zero]
      congr 1
      dsimp [A]
      norm_cast
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    have hk (k : Fin 2 → ℕ) : κ ≠ (fun i ↦ (k i : ℤ)) ∧ κ ≠ (fun i ↦ -(k i : ℤ)) := by
      constructor
      · intro h
        have hi := congrFun h 1
        simp [κ] at hi
      · intro h
        have hi := congrFun h 0
        simp [κ] at hi
        have hnonneg : (0 : ℤ) ≤ (k 0 : ℤ) := Int.natCast_nonneg _
        omega
    have hCk (k : Fin 2 → ℕ) :
        UnitAddTorus.mFourierCoeff (C (fun i ↦ (k i : ℤ))) κ = 0 := by
      change UnitAddTorus.mFourierCoeff ((2 : ℂ)⁻¹ •
        (UnitAddTorus.mFourier (fun i ↦ (k i : ℤ)) +
          UnitAddTorus.mFourier (-fun i ↦ (k i : ℤ)))) κ = 0
      rw [Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_smul,
        Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_add_continuousMap,
        Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_mFourier,
        Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_mFourier]
      have hk' := hk k
      have hkneg : κ ≠ -(fun i ↦ (k i : ℤ)) := by
        intro h
        apply hk'.2
        funext i
        exact congrFun h i
      simp [hk'.1, hkneg]
    have hSk (k : Fin 2 → ℕ) :
        UnitAddTorus.mFourierCoeff (S (fun i ↦ (k i : ℤ))) κ = 0 := by
      change UnitAddTorus.mFourierCoeff ((2 * Complex.I : ℂ)⁻¹ •
        (UnitAddTorus.mFourier (fun i ↦ (k i : ℤ)) + (-1 : ℂ) •
          UnitAddTorus.mFourier (-fun i ↦ (k i : ℤ)))) κ = 0
      rw [Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_smul,
        Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_add_continuousMap,
        Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_smul,
        Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_mFourier,
        Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_mFourier]
      have hk' := hk k
      have hkneg : κ ≠ -(fun i ↦ (k i : ℤ)) := by
        intro h
        apply hk'.2
        funext i
        exact congrFun h i
      simp [hk'.1, hkneg]
    have hFcoef : UnitAddTorus.mFourierCoeff F κ = 1 / 2 := by
      change UnitAddTorus.mFourierCoeff ((2 : ℂ)⁻¹ •
        (UnitAddTorus.mFourier κ + UnitAddTorus.mFourier (-κ))) κ = 1 / 2
      rw [Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_smul,
        Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_add_continuousMap,
        Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_mFourier,
        Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_mFourier]
      have hne : κ ≠ -κ := by
        intro h
        have hi := congrFun h 0
        simp [κ] at hi
      simp [hne]
    have hPcoef : UnitAddTorus.mFourierCoeff P κ = 0 := by
      dsimp [P]
      rw [Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_sum_continuousMap]
      apply Finset.sum_eq_zero
      intro k _
      rw [Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_add_continuousMap]
      rw [Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_real_smul,
        Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_real_smul, hCk, hSk]
      simp
    have hF_eval (y : Fin 2 → ℝ) :
        F (q y) = (Real.cos (2 * Real.pi * y 0 - 2 * Real.pi * y 1) : ℂ) := by
      change C κ (q y) = _
      rw [hCos]
      apply congrArg Complex.ofReal
      apply congrArg Real.cos
      simp [κ]
      ring
    have hP_eval (y : Fin 2 → ℝ) :
        P (q y) = (∑ k ∈ s, (a k * Real.cos (∑ i, (k i : ℝ) * (2 * Real.pi * y i)) +
          b k * Real.sin (∑ i, (k i : ℝ) * (2 * Real.pi * y i))) : ℝ) := by
      calc
        P (q y) = ∑ k ∈ s, ((a k : ℂ) * C (fun i ↦ (k i : ℤ)) (q y) +
          (b k : ℂ) * S (fun i ↦ (k i : ℤ)) (q y)) := by simp [P]
        _ = _ := by
          simp_rw [hCos, hSin]
          norm_cast
    have hnorm : ‖F - P‖ ≤ 1 / 4 := by
      apply (ContinuousMap.norm_le _ (by norm_num)).mpr
      intro z
      obtain ⟨y, rfl⟩ := hqsurj z
      rw [ContinuousMap.sub_apply, hF_eval, hP_eval]
      have he := herr ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ 2 * Real.pi * y i))
      change |Real.cos (2 * Real.pi * y 0 - 2 * Real.pi * y 1) -
        ∑ k ∈ s, (a k * Real.cos (∑ i, (k i : ℝ) * (2 * Real.pi * y i)) +
          b k * Real.sin (∑ i, (k i : ℝ) * (2 * Real.pi * y i)))| < 1 / 4 at he
      simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using he.le
    have hd : ‖UnitAddTorus.mFourierCoeff F κ - UnitAddTorus.mFourierCoeff P κ‖ ≤ 1 / 4 := by
      calc
        ‖UnitAddTorus.mFourierCoeff F κ - UnitAddTorus.mFourierCoeff P κ‖ =
            ‖UnitAddTorus.mFourierCoeff (F - P) κ‖ := by
          rw [Kallenberg.Internal.LimitTheorems.UnitAddTorus_mFourierCoeff_sub_continuousMap]
        _ ≤ ‖F - P‖ := Kallenberg.Internal.LimitTheorems.norm_UnitAddTorus_mFourierCoeff_le _ _
        _ ≤ 1 / 4 := hnorm
    rw [hFcoef, hPcoef] at hd
    norm_num at hd

/-- [kallenberg2021], Lemma 6.4(i): the literal reading does not hold in every dimension, by the
counterexample `cos (x₁ - x₂)` in dimension `2`. -/
theorem Kallenberg.not_uniformApproximationNonnegFrequencies :
    ¬ Kallenberg.UniformApproximationNonnegFrequencies := by
  intro h
  obtain ⟨hc, hp, hn⟩ := Kallenberg.cos_sub_not_approximable_nonneg_frequencies
  exact hn fun ε hε ↦ h 2 _ hc hp ε hε

/-- [kallenberg2021], Lemma 6.4(i), modified statement: signed integer frequencies uniformly
approximate every continuous coordinatewise `2π`-periodic real function. -/
theorem Kallenberg.uniform_approximation_integer_frequencies {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f)
    (hper : ∀ x i, f (x + EuclideanSpace.single i (2 * Real.pi)) = f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (Fin d → ℤ)) (a b : (Fin d → ℤ) → ℝ), ∀ x,
      |f x - ∑ k ∈ s, (a k * Real.cos (∑ i, (k i : ℝ) * x i) +
        b k * Real.sin (∑ i, (k i : ℝ) * x i))| < ε := by
  classical
  let phi : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm
  let q : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun y i ↦ (y i : UnitAddCircle)
  let B : (Fin d → ℝ) → ℂ := fun y ↦ (f (phi (fun i ↦ 2 * Real.pi * y i)) : ℂ)
  have hqcont : Continuous q := by
    exact continuous_pi fun _ ↦ continuous_quotient_mk'.comp (continuous_apply _)
  have hqopen : IsOpenMap q := by
    apply IsOpenMap.piMap
    · exact fun _ ↦ QuotientAddGroup.isOpenMap_coe
    · exact Filter.Eventually.of_forall fun _ ↦ QuotientAddGroup.mk_surjective
  have hqsurj : Function.Surjective q := by
    intro z
    choose y hy using fun i ↦ QuotientAddGroup.mk_surjective (z i)
    exact ⟨y, funext hy⟩
  have hq : Topology.IsQuotientMap q := hqopen.isQuotientMap hqcont hqsurj
  have hbase : ∀ y z, q y = q z → B y = B z := by
    intro y z h
    have hnmem (i : Fin d) : ∃ n : ℤ, (n : ℝ) = y i - z i := by
      have hi : (y i : UnitAddCircle) = (z i : UnitAddCircle) := congrFun h i
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp
        (QuotientAddGroup.eq_iff_sub_mem.mp hi)
      exact ⟨n, by simpa using hn⟩
    choose n hn using hnmem
    dsimp [B]
    congr 1
    have hdecomp : phi (fun i ↦ 2 * Real.pi * y i) = phi (fun i ↦ 2 * Real.pi * z i) +
        ∑ i, EuclideanSpace.single i ((n i : ℝ) * (2 * Real.pi)) := by
      apply (EuclideanSpace.equiv (Fin d) ℝ).injective
      ext i
      simp [phi, EuclideanSpace.single, Pi.single_apply, hn i]
      ring
    rw [hdecomp]
    exact Kallenberg.Internal.LimitTheorems.apply_add_sum_single_int_mul_two_pi f hper _ n
  have hB : Continuous B := by
    apply Complex.continuous_ofReal.comp
    apply hf.comp
    exact phi.continuous.comp (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i))
  let F₀ : UnitAddTorus (Fin d) → ℂ := fun z ↦ B (Function.invFun q z)
  have hF₀q : F₀ ∘ q = B := by
    funext y
    exact hbase _ _ (Function.invFun_eq ⟨y, rfl⟩)
  let F : C(UnitAddTorus (Fin d), ℂ) := ⟨F₀, hq.continuous_iff.mpr (by rwa [hF₀q])⟩
  have hFq (y : Fin d → ℝ) : F (q y) = B y := congrFun hF₀q y
  obtain ⟨s, c, hc⟩ :=
    Kallenberg.Internal.LimitTheorems.exists_finset_sum_dist_lt_of_span_dense
      UnitAddTorus.mFourier UnitAddTorus.span_mFourier_closure_eq_top F hε
  have hEval (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
      UnitAddTorus.mFourier k (q (fun i ↦ x i / (2 * Real.pi))) =
        Complex.exp (((∑ i, (k i : ℝ) * x i : ℝ) : ℂ) * Complex.I) := by
    simp only [UnitAddTorus.mFourier, q, fourier_coe_apply, ContinuousMap.coe_mk]
    rw [← Complex.exp_sum]
    congr 1
    simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
  refine ⟨s, fun k ↦ (c k).re, fun k ↦ -(c k).im, fun x ↦ ?_⟩
  have hB_eval : B (fun i ↦ x i / (2 * Real.pi)) = (f x : ℂ) := by
    dsimp [B]
    congr 1
    congr 1
    apply (EuclideanSpace.equiv (Fin d) ℝ).injective
    ext i
    dsimp [phi]
    field_simp [Real.pi_ne_zero]
    simp
  have hx := hc (q (fun i ↦ x i / (2 * Real.pi)))
  rw [hFq, hB_eval] at hx
  simp_rw [hEval] at hx
  have hExp (A : ℝ) : Complex.exp ((A : ℂ) * Complex.I) =
      (Real.cos A : ℂ) + (Real.sin A : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  calc
    |f x - ∑ k ∈ s, ((c k).re * Real.cos (∑ i, (k i : ℝ) * x i) +
          -(c k).im * Real.sin (∑ i, (k i : ℝ) * x i))| =
        |((f x : ℂ) - ∑ k ∈ s, c k *
          Complex.exp (((∑ i, (k i : ℝ) * x i : ℝ) : ℂ) * Complex.I)).re| := by
      simp only [hExp, Complex.sub_re, Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, neg_mul, ← sub_eq_add_neg, add_zero, zero_add, sub_zero,
        Finset.sum_sub_distrib]
    _ ≤ ‖(f x : ℂ) - ∑ k ∈ s, c k *
          Complex.exp (((∑ i, (k i : ℝ) * x i : ℝ) : ℂ) * Complex.I)‖ :=
      Complex.abs_re_le_norm _
    _ = dist (f x : ℂ) (∑ k ∈ s, c k *
          Complex.exp (((∑ i, (k i : ℝ) * x i : ℝ) : ℂ) * Complex.I)) := by
      rw [dist_eq_norm]
    _ < ε := hx

namespace ENNReal

/-- [kallenberg2021], Lemma 6.4(ii): the continuous extension of the negative exponential
 to the compactified half-line has value zero at infinity. -/
noncomputable def expNeg (x : ℝ≥0∞) : ℝ :=
  if x = ∞ then 0 else Real.exp (-x.toReal)

/-- [kallenberg2021], Lemma 6.4(ii), endpoint convention: the exponential vanishes at infinity. -/
theorem expNeg_top : expNeg ∞ = 0 := by simp [expNeg]

/-- [kallenberg2021], Lemma 6.4(ii), finite convention: the extension agrees with `exp (-x)`. -/
theorem expNeg_coe (x : ℝ≥0) : expNeg (x : ℝ≥0∞) = Real.exp (-(x : ℝ)) := by
  simp [expNeg]

end ENNReal

namespace MeasureTheory

/-- [kallenberg2021], Lemma 6.4(ii): a compactified Laplace monomial is a product of
coordinate exponentials, with zero powers equal to one even at infinity. -/
noncomputable def compactLaplaceMonomial {d : ℕ} (k : Fin d → ℕ)
    (x : Fin d → ℝ≥0∞) : ℝ :=
  ∏ i, ENNReal.expNeg (x i) ^ k i

end MeasureTheory

/-- [kallenberg2021], Lemma 6.4(ii): real linear combinations of compactified Laplace
monomials uniformly approximate every continuous nonnegative function. -/
theorem Kallenberg.uniform_approximation_compact_laplace {d : ℕ}
    (g : (Fin d → ℝ≥0∞) → ℝ≥0) (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → ℝ), ∀ x,
      |(g x : ℝ) - ∑ k ∈ s, a k * compactLaplaceMonomial k x| < ε := by
  have he : Continuous ENNReal.expNeg := by
    have h := Kallenberg.Internal.LimitTheorems.continuous_extendedExpNeg
    unfold Kallenberg.Internal.LimitTheorems.extendedExpNeg at h
    exact h
  let v : (Fin d → ℕ) → C((Fin d → ℝ≥0∞), ℝ) := fun k ↦
    ⟨compactLaplaceMonomial k, by
      apply continuous_finsetProd
      intro i _
      exact (he.comp (continuous_apply i)).pow (k i)⟩
  have hspan : (Algebra.adjoin ℝ (Set.range v)).toSubmodule =
      Submodule.span ℝ (Set.range v) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine .trans (fun x ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨0, ?_⟩ ?_) Submodule.subset_span
    · ext z
      change compactLaplaceMonomial 0 z = 1
      simp [compactLaplaceMonomial]
    · rintro _ _ _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
      refine ⟨m + n, ?_⟩
      ext z
      change compactLaplaceMonomial (m + n) z =
        compactLaplaceMonomial m z * compactLaplaceMonomial n z
      simp [compactLaplaceMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  have hsep : (Algebra.adjoin ℝ (Set.range v)).SeparatesPoints := by
    intro x y hxy
    rw [Ne, funext_iff, not_forall] at hxy
    obtain ⟨i, hi⟩ := hxy
    let k : Fin d → ℕ := Pi.single i 1
    have hmono (z : Fin d → ℝ≥0∞) : compactLaplaceMonomial k z = ENNReal.expNeg (z i) := by
      unfold compactLaplaceMonomial
      rw [Finset.prod_eq_single i]
      · simp [k]
      · intro j _ hji
        simp [k, Pi.single_eq_of_ne hji]
      · intro hi'
        simp at hi'
    refine ⟨_, ⟨v k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩, ?_⟩
    change compactLaplaceMonomial k x ≠ compactLaplaceMonomial k y
    rw [hmono, hmono]
    exact fun h ↦ hi (Kallenberg.Internal.LimitTheorems.extendedExpNeg_injective h)
  have hdense : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤ := by
    rw [← hspan]
    exact congr_arg Subalgebra.toSubmodule
      (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep)
  let G : C((Fin d → ℝ≥0∞), ℝ) := ⟨fun x ↦ (g x : ℝ), NNReal.continuous_coe.comp hg⟩
  obtain ⟨s, a, ha⟩ :=
    Kallenberg.Internal.LimitTheorems.exists_finset_sum_dist_lt_of_span_dense v hdense G hε
  refine ⟨s, a, fun x ↦ ?_⟩
  change |(g x : ℝ) - ∑ k ∈ s, a k * v k x| < ε
  simpa [G, Real.dist_eq] using ha x

section Projections

variable {d : ℕ} {Ω : ℕ → Type*} {Ω' : Type*}
  [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
  {P : (n : ℕ) → Measure (Ω n)} {P' : Measure Ω'}
  [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P']
  {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)}
  {Y : Ω' → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Corollary 6.5(i): convergence in distribution on possibly different
probability spaces is equivalent to convergence of every real linear projection. -/
theorem Kallenberg.cramer_wold_projections (hX : ∀ n, Measurable (X n)) (hY : Measurable Y) :
    TendstoInDistribution X atTop Y P P' ↔
      ∀ t, TendstoInDistribution (fun n ω ↦ inner ℝ (X n ω) t) atTop
        (fun ω ↦ inner ℝ (Y ω) t) P P' := by
  constructor
  · intro h t
    exact h.continuous_comp (g := fun x ↦ inner ℝ x t)
      (continuous_id.inner continuous_const)
  · intro h
    refine .of_tendsto_charFun (fun n ↦ (hX n).aemeasurable) hY.aemeasurable fun t ↦ ?_
    rw [charFun_map_eq_charFun_map_inner_one hY.aemeasurable]
    refine ((h t).tendsto_charFun 1).congr fun n ↦ ?_
    rw [charFun_map_eq_charFun_map_inner_one (hX n).aemeasurable]

/-- [kallenberg2021], Corollary 6.5(ii): for nonnegative random vectors on possibly different
spaces, projections with nonnegative coefficients suffice for convergence in distribution. -/
theorem Kallenberg.cramer_wold_nonneg_projections (hX : ∀ n, Measurable (X n))
    (hY : Measurable Y) (hsuppX : ∀ n, ∀ᵐ ω ∂P n, X n ω ∈ nonnegOrthant d)
    (hsuppY : ∀ᵐ ω ∂P', Y ω ∈ nonnegOrthant d) :
    TendstoInDistribution X atTop Y P P' ↔
      ∀ u ∈ nonnegOrthant d,
        TendstoInDistribution (fun n ω ↦ inner ℝ (X n ω) u) atTop
          (fun ω ↦ inner ℝ (Y ω) u) P P' := by
  constructor
  · intro h u hu
    have _ := hu
    exact h.continuous_comp (g := fun x ↦ inner ℝ x u) (by fun_prop)
  · intro h
    refine ⟨fun n ↦ (hX n).aemeasurable, hY.aemeasurable, ?_⟩
    apply Internal.LimitTheorems.tendsto_of_nonneg_projection_maps
    · intro n
      exact (ae_map_iff (hX n).aemeasurable (by measurability)).mpr (hsuppX n)
    · exact (ae_map_iff hY.aemeasurable (by measurability)).mpr hsuppY
    · intro u hu
      have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x u) := by fun_prop
      simpa only [ProbabilityMeasure.map, ProbabilityMeasure.coe_mk, Measure.map_map hm (hX _),
        Measure.map_map hm hY, Function.comp_def] using (h u hu).tendsto

end Projections

section ProjectionUniqueness

variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω' → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Corollary 6.5(i), uniqueness: equality of all real projection laws
implies equality of the vector laws, including vectors defined on different spaces. -/
theorem Kallenberg.law_eq_of_projection_laws (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ t, P.map (fun ω ↦ inner ℝ (X ω) t) = P'.map (fun ω ↦ inner ℝ (Y ω) t)) :
    P.map X = P'.map Y := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_eq_charFun_map_inner_one hX.aemeasurable,
    charFun_map_eq_charFun_map_inner_one hY.aemeasurable, h t]

/-- [kallenberg2021], Corollary 6.5(ii), uniqueness: equality of the nonnegative projection
laws determines an orthant-supported vector law. -/
theorem Kallenberg.law_eq_of_nonneg_projection_laws (hX : Measurable X) (hY : Measurable Y)
    (hsuppX : ∀ᵐ ω ∂P, X ω ∈ nonnegOrthant d) (hsuppY : ∀ᵐ ω ∂P', Y ω ∈ nonnegOrthant d)
    (h : ∀ u ∈ nonnegOrthant d,
      P.map (fun ω ↦ inner ℝ (X ω) u) = P'.map (fun ω ↦ inner ℝ (Y ω) u)) :
    P.map X = P'.map Y := by
  apply Internal.LimitTheorems.measure_eq_of_nonneg_projection_maps (P.map X) (P'.map Y)
  · exact (ae_map_iff hX.aemeasurable (by measurability)).mpr hsuppX
  · exact (ae_map_iff hY.aemeasurable (by measurability)).mpr hsuppY
  · intro u hu
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ x u) := by fun_prop
    simpa only [Measure.map_map hm hX, Measure.map_map hm hY, Function.comp_def] using h u hu

end ProjectionUniqueness

/-- [kallenberg2021], Lemma 6.9, law-level auxiliary: a finite moment gives the
characteristic-function Taylor expansion for any finite real measure. -/
theorem MeasureTheory.charFun_taylor_isLittleO {μ : Measure ℝ} [IsFiniteMeasure μ]
    {n : ℕ} (hint : MemLp id n μ) :
    (fun t : ℝ ↦ charFun μ t -
      ∑ k ∈ Finset.range (n + 1), ((k ! : ℂ)⁻¹ * (t * Complex.I) ^ k * ∫ x, x ^ k ∂μ))
      =o[𝓝 0] (fun t : ℝ ↦ t ^ n) := by
  simp_rw [← taylorWithinEval_charFun_zero hint]
  simpa only [sub_zero, Complex.ofReal_pow] using
    (taylor_isLittleO_univ (x₀ := (0 : ℝ)) (contDiff_charFun hint))

/-- [kallenberg2021], Lemma 6.9: the characteristic function of a measurable random
variable with finite absolute moment has the Taylor expansion with its real moments. -/
theorem Kallenberg.charFun_taylor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {n : ℕ} (hint : MemLp X n P) :
    (fun t : ℝ ↦ charFun (P.map X) t -
      ∑ k ∈ Finset.range (n + 1),
        ((k ! : ℂ)⁻¹ * (t * Complex.I) ^ k * ((∫ ω, X ω ^ k ∂P) : ℂ)))
      =o[𝓝 0] (fun t : ℝ ↦ t ^ n) := by
  have hm : MemLp id n (P.map X) :=
    (memLp_map_measure_iff (by fun_prop) hX.aemeasurable).2 hint
  convert MeasureTheory.charFun_taylor_isLittleO hm using 1
  funext t
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [integral_map hX.aemeasurable (by fun_prop)]
  simp only [← Complex.ofReal_pow, integral_complex_ofReal]

/-- [kallenberg2021], Theorem 6.10: normalized sums of measurable i.i.d. variables with
mean zero and variance one converge in distribution to a standard Gaussian. -/
theorem Kallenberg.central_limit_unit_variance
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} (_hX : ∀ n, Measurable (X n)) (_hY : Measurable Y)
    (hYlaw : HasLaw Y (gaussianReal 0 1) P')
    (h0 : P[X 0] = 0) (hvar : Var[X 0; P] = 1) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ *
      ∑ k ∈ Finset.range n, X k ω) atTop Y (fun _ ↦ P) P' := by
  -- `hvar = 1` excludes the zero junk value for infinite variance; no extra L² premise.
  -- Explicit measurability retains the book's convention; the API needs only a.e. measurability.
  apply tendstoInDistribution_inv_sqrt_mul_sum hYlaw h0 ?_ hindep hident
  rw [variance_eq_integral (hident 0).aemeasurable_fst, h0] at hvar
  simpa using hvar

/-- [kallenberg2021], Lemma 6.14: differences of products of complex numbers in the unit
 disk are bounded by the sum of the factor differences. -/
theorem Kallenberg.norm_prod_sub_prod_le_sum_norm_sub
    {ι : Type*} (s : Finset ι) (z z' : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hz' : ∀ i ∈ s, ‖z' i‖ ≤ 1) :
    ‖∏ i ∈ s, z i - ∏ i ∈ s, z' i‖ ≤ ∑ i ∈ s, ‖z i - z' i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hz_s : ∀ i ∈ s, ‖z i‖ ≤ 1 := fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
    have hz'_s : ∀ i ∈ s, ‖z' i‖ ≤ 1 := fun i hi ↦ hz' i (Finset.mem_insert_of_mem hi)
    have hp : ‖∏ i ∈ s, z i‖ ≤ 1 :=
      (Finset.norm_prod_le s z).trans (Finset.prod_le_one₀
        (fun _ _ ↦ norm_nonneg _) hz_s)
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      ‖z a * ∏ i ∈ s, z i - z' a * ∏ i ∈ s, z' i‖ =
          ‖(z a - z' a) * ∏ i ∈ s, z i + z' a * (∏ i ∈ s, z i - ∏ i ∈ s, z' i)‖ := by
            congr 1; ring
      _ ≤ ‖z a - z' a‖ * ‖∏ i ∈ s, z i‖ + ‖z' a‖ * ‖∏ i ∈ s, z i - ∏ i ∈ s, z' i‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ ‖z a - z' a‖ + ∑ i ∈ s, ‖z i - z' i‖ := by
        apply add_le_add
        · simpa using mul_le_of_le_one_right (norm_nonneg _) hp
        · have hrem : ‖∏ i ∈ s, z i - ∏ i ∈ s, z' i‖ ≤ ∑ i ∈ s, ‖z i - z' i‖ :=
            ih hz_s hz'_s
          calc
            ‖z' a‖ * ‖∏ i ∈ s, z i - ∏ i ∈ s, z' i‖ ≤ ‖z' a‖ * ∑ i ∈ s, ‖z i - z' i‖ :=
              mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
            _ ≤ ∑ i ∈ s, ‖z i - z' i‖ := by
              simpa using mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                (hz' a (Finset.mem_insert_self a s))

/-- [kallenberg2021], Lemma 6.15: the imaginary exponential Taylor remainder obeys both
sharp bounds, including degree zero and arbitrary real arguments. -/
theorem Kallenberg.exp_mul_I_taylor_bound (t : ℝ) (n : ℕ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) -
      ∑ k ∈ Finset.range (n + 1), ((t : ℂ) * Complex.I) ^ k / (k ! : ℂ)‖ ≤
      min (2 * |t| ^ n / (n ! : ℝ)) (|t| ^ (n + 1) / ((n + 1)! : ℝ)) := by
  simpa using Complex.norm_exp_sub_sum_le_min_of_re_eq_zero
    ((t : ℂ) * Complex.I) (by simp) n

/-- [kallenberg2021], Corollary 6.22(i) ⇒ (ii): every subsequence of a tight sequence
of Euclidean probability laws has a weakly convergent further subsequence. -/
theorem Kallenberg.subsequence_weak_limit_of_tight {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d))))) :
    ∀ subseq : ℕ → ℕ, StrictMono subseq → ∃ (further : ℕ → ℕ)
      (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))),
      StrictMono further ∧ Tendsto (μ ∘ subseq ∘ further) atTop (𝓝 ν) := by
  have hc : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using hμ)
  intro subseq _hsubseq
  obtain ⟨ν, _, further, hfurther, hlim⟩ :=
    hc.isSeqCompact (fun n ↦ subset_closure (Set.mem_range_self (subseq n)))
  exact ⟨further, ν, hfurther, hlim⟩

/-- [kallenberg2021], Corollary 6.22(ii) ⇒ (i): sequential relative weak compactness
of a sequence of Euclidean probability laws implies tightness. -/
theorem Kallenberg.tight_of_subsequence_weak_limit {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : ∀ subseq : ℕ → ℕ, StrictMono subseq → ∃ (further : ℕ → ℕ)
      (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))),
      StrictMono further ∧ Tendsto (μ ∘ subseq ∘ further) atTop (𝓝 ν)) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have hc := Internal.LimitTheorems.isCompact_closure_range_of_subsequences μ hμ
  simpa [Set.range] using isTightMeasureSet_of_isCompact_closure hc

/-- [kallenberg2021], Theorem 6.23, characteristic-function part: pointwise convergence
to a function continuous at zero is equivalent to weak convergence to a law with that transform. -/
theorem Kallenberg.extended_continuity_charFun {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    (ContinuousAt f 0 ∧ ∀ t, Tendsto (fun n ↦ charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) t) atTop (𝓝 (f t))) ↔
      ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
        Tendsto μ atTop (𝓝 ν) ∧ charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) = f := by
  constructor
  · rintro ⟨hf, hlim⟩
    have ht := isTightMeasureSet_of_tendsto_charFun hf hlim
    have hc : IsCompact (closure (Set.range μ)) :=
      isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using ht)
    obtain ⟨ν, _, subseq, hsubseq, hν⟩ := hc.isSeqCompact (fun n ↦ subset_closure (Set.mem_range_self n))
    have heq : charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) = f := by
      funext t
      exact tendsto_nhds_unique
        (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν t)
        ((hlim t).comp hsubseq.tendsto_atTop)
    exact ⟨ν, ProbabilityMeasure.tendsto_of_tendsto_charFun (by simpa [heq] using hlim), heq⟩
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨continuous_charFun.continuousAt, ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν⟩

/-- [kallenberg2021], Theorem 6.23, Laplace part: pointwise convergence on the orthant
to a relatively continuous limit at zero is equivalent to weak convergence to a supported law
having that Laplace transform on the orthant. -/
theorem Kallenberg.extended_continuity_laplace {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : ∀ n, ∀ᵐ x ∂(μ n : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (ContinuousWithinAt f (nonnegOrthant d) 0 ∧
      ∀ u ∈ nonnegOrthant d,
        Tendsto (fun n ↦ laplaceTransform (μ n : Measure (EuclideanSpace ℝ (Fin d))) u) atTop (𝓝 (f u))) ↔
      ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
        (∀ᵐ x ∂(ν : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d) ∧ Tendsto μ atTop (𝓝 ν) ∧
          ∀ u ∈ nonnegOrthant d, laplaceTransform (ν : Measure (EuclideanSpace ℝ (Fin d))) u = f u := by
  constructor
  · rintro ⟨hf, hlim⟩
    have ht : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d)))) :=
      Kallenberg.Internal.LimitTheorems.isTightMeasureSet_of_tendsto_laplaceIntegral μ hμ hf hlim
    have hc : IsCompact (closure (Set.range μ)) :=
      isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using ht)
    obtain ⟨ν, _, subseq, hsubseq, hν⟩ :=
      hc.isSeqCompact (fun n ↦ subset_closure (Set.mem_range_self n))
    have hνsupp : ∀ᵐ x ∂(ν : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d :=
      ProbabilityMeasure.ae_mem_of_tendsto_of_isClosed hν
        Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant (fun n ↦ hμ (subseq n))
    have heq : ∀ u ∈ nonnegOrthant d,
        laplaceTransform (ν : Measure (EuclideanSpace ℝ (Fin d))) u = f u := fun u hu ↦
      tendsto_nhds_unique
        (Kallenberg.Internal.LimitTheorems.tendsto_laplaceIntegral_of_tendsto (μ ∘ subseq) ν
          (fun n ↦ hμ (subseq n)) hνsupp hν hu)
        ((hlim u hu).comp hsubseq.tendsto_atTop)
    refine ⟨ν, hνsupp, (Kallenberg.weak_convergence_iff_laplace μ ν hμ hνsupp).mpr
      fun u hu ↦ ?_, heq⟩
    rw [heq u hu]
    exact hlim u hu
  · rintro ⟨ν, hνsupp, hν, heq⟩
    refine ⟨?_, fun u hu ↦ ?_⟩
    · have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegOrthant d := by
        intro i
        simp
      exact (Kallenberg.Internal.LimitTheorems.continuousWithinAt_laplaceIntegral
        (ν : Measure (EuclideanSpace ℝ (Fin d))) hνsupp).congr (fun u hu ↦ (heq u hu).symm)
        (heq 0 h0).symm
    · rw [← heq u hu]
      exact (Kallenberg.weak_convergence_iff_laplace μ ν hμ hνsupp).mp hν u hu
