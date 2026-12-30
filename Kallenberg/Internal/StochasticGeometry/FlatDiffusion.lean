/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
import Kallenberg.Internal.StochasticGeometry.FlatNormal
-- opened for the private `coord`, `mvfderiv_coord`
import all Kallenberg.Internal.StochasticGeometry.FlatNormal
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals

/-! # Auxiliary results: Cartesian diffusion tensors

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`: the
products `dx^i ⊗ dx^j` of the coordinates of `ℝ^d`, the components of a smooth bilinear form on
`ℝ^d`, and the comparison of a tensor of diffusion rates with its matrix. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Forms

variable {d : ℕ}

/-- The product `dx^i ⊗ dx^j` of the differentials of two coordinates of `ℝ^d` is a smooth bilinear
form, with the value `u i * v j` at `(u, v)`. -/
theorem FlatDiffusion.exists_coordinateForm (i j : Fin d) :
    ∃ b : SmoothBilinearForm 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ), (∀ x u v, b x u v = (show Fin d → ℝ from u) i * (show Fin d → ℝ from v) j) ∧
      ∀ {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ {X : ℝ≥0 → Ω → Fin d → ℝ}, IsManifoldSemimartingale 𝓘(ℝ, Fin d → ℝ) 𝓕 P X → ∀ V : ℝ≥0 → Ω → ℝ,
          (IsManifoldCovariation 𝓘(ℝ, Fin d → ℝ) 𝓕 P X (fun x ↦ b x) V ↔
            IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) V) := by
  obtain ⟨α, hα⟩ := Kallenberg.exists_smoothOneForm_eq_mvfderiv (EuclideanCoordinates.coord i)
  obtain ⟨β, hβ⟩ := Kallenberg.exists_smoothOneForm_eq_mvfderiv (EuclideanCoordinates.coord j)
  obtain ⟨b, hb⟩ := Kallenberg.exists_smoothBilinearForm_eq_tensorForm α β
  refine ⟨b, fun x u v ↦ ?_, ?_⟩
  · rw [(hb x).2 u v, hα, hβ, EuclideanCoordinates.mvfderiv_coord, EuclideanCoordinates.mvfderiv_coord]
  · intro Ω m P _ 𝓕 _ h𝓕 X hX V
    have hbt : (fun x ↦ b x) = tensorForm 𝓘(ℝ, Fin d → ℝ) (fun x ↦ mvfderiv 𝓘(ℝ, Fin d → ℝ) (EuclideanCoordinates.coord i) x)
        fun x ↦ mvfderiv 𝓘(ℝ, Fin d → ℝ) (EuclideanCoordinates.coord j) x := by
      funext x
      rw [(hb x).1, tensorForm, tensorForm, hα, hβ]
    rw [hbt]
    exact Kallenberg.isManifoldCovariation_tensorForm_iff h𝓕 hX (EuclideanCoordinates.coord i) (EuclideanCoordinates.coord j) V

/-- The components `x ↦ b_x(e_i, e_j)` of a smooth bilinear form on `ℝ^d` are smooth. -/
theorem FlatDiffusion.contMDiff_component (b : SmoothBilinearForm 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ)) (i j : Fin d) :
    ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x : Fin d → ℝ ↦ b x (Pi.single i (1 : ℝ) : Fin d → ℝ) (Pi.single j (1 : ℝ) : Fin d → ℝ)) := by
  have h1 : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x : Fin d → ℝ ↦ b x ((LocalCoordinates.cartesian d).coordVector i x) ((LocalCoordinates.cartesian d).coordVector j x)) Set.univ := by
    simpa only [LocalCoordinates.source_cartesian] using FrameComponents.two_component (LocalCoordinates.cartesian d) b i j
  rw [contMDiffOn_univ] at h1
  have h2 : (fun x : Fin d → ℝ ↦ b x ((LocalCoordinates.cartesian d).coordVector i x) ((LocalCoordinates.cartesian d).coordVector j x)) =
      (fun x : Fin d → ℝ ↦ b x (Pi.single i (1 : ℝ) : Fin d → ℝ) (Pi.single j (1 : ℝ) : Fin d → ℝ)) := by
    funext x
    rw [(cartesian_coordVector_and_coordDeriv i x).2.1, (cartesian_coordVector_and_coordDeriv j x).2.1]
  rwa [h2] at h1

end Forms

section Pathwise

/-- The Lebesgue integral of a finite double sum of products is the sum of the Stieltjes integrals
along the primitives. -/
private lemma integral_sum_eq_sum_pathIntegral {d : ℕ} {u a : Fin d → Fin d → ℝ≥0 → ℝ} (hu : ∀ i j, Continuous (u i j))
    (ha : ∀ i j t, IntegrableOn (a i j) (Set.Ioc 0 t) lebesgueNNReal) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, ∑ i, ∑ j, a i j s * u i j s ∂lebesgueNNReal =
      ∑ i, ∑ j, pathIntegral (u i j) (fun r ↦ ∫ s in Set.Ioc 0 r, a i j s ∂lebesgueNNReal) t := by
  have hi : ∀ i j, IntegrableOn (fun s ↦ a i j s * u i j s) (Set.Ioc 0 t) lebesgueNNReal := fun i j ↦ by
    simpa only [mul_comm] using (ha i j t).continuousOn_mul_of_subset (K := Set.Icc 0 t)
      (hu i j).continuousOn isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hi i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Kallenberg.Internal.BrownianCalculus.pathIntegral_density (ha i j)
    ((ha i j t).continuousOn_mul_of_subset (K := Set.Icc 0 t) (hu i j).continuousOn
      isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self)]
  simp only [mul_comm]

end Pathwise

section Rates

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsLocalDiffusionRate` in the flat case: in `ℝ^d`, the tensor with the coordinates
`c^{ij}` is the diffusion rate of `X` iff the `c^{ij}` are symmetric, progressive, almost surely
integrable on bounded time intervals, and `[X^i, X^j] = ∫ c^{ij}_s ds`. The paths of `X` are
supposed continuous for every `ω`, so that `X` is progressive. -/
theorem isLocalDiffusionRate_iff_coordinates (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ} (hX : IsVectorContinuousSemimartingale 𝓕 P X)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace 𝓘(ℝ, Fin d → ℝ) (X t ω) →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℝ) (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : ∀ t ω b, C t ω b = ∑ i, ∑ j, c t ω i j * b (Pi.single i (1 : ℝ) : Fin d → ℝ) (Pi.single j (1 : ℝ) : Fin d → ℝ)) :
    IsLocalDiffusionRate 𝓘(ℝ, Fin d → ℝ) 𝓕 P X C ↔ (∀ t ω, (c t ω).IsSymm) ∧ ∀ i j, IsStronglyProgressive 𝓕 (fun t ω ↦ c t ω i j) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖c s ω i j‖ₑ ∂lebesgueNNReal < ⊤) ∧
        IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) fun t ω ↦ ∫ s in Set.Ioc 0 t, c s ω i j ∂lebesgueNNReal := by
  have hXm : IsManifoldSemimartingale 𝓘(ℝ, Fin d → ℝ) 𝓕 P X :=
    (isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕).mpr hX
  constructor
  · intro h
    choose b hb hbcov using fun i j : Fin d ↦ FlatDiffusion.exists_coordinateForm i j
    -- the value of the tensor at `dx^i ⊗ dx^j` is `c^{ij}`
    have hval : ∀ i j t ω, C t ω (b i j (X t ω)) = c t ω i j := by
      intro i j t ω
      refine (hC t ω _).trans ((Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        congrArg (c t ω k l * ·) (hb i j (X t ω) _ _)).trans ?_)
      change ∑ k, ∑ l, c t ω k l * ((Pi.single k (1 : ℝ) : Fin d → ℝ) i * (Pi.single l (1 : ℝ) : Fin d → ℝ) j) = c t ω i j
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [hl.symm]
      · simp
      · intro k _ hk
        simp [Pi.single_apply, hk.symm]
      · simp
    refine ⟨fun t ω ↦ Matrix.IsSymm.ext fun i j ↦ ?_, fun i j ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [← hval, ← hval]
      exact h.symm t ω _ _ fun u v ↦ by rw [hb, hb, mul_comm]
    · simpa only [hval] using h.isStronglyProgressive (b i j)
    · simpa only [hval] using h.lintegral_lt_top (b i j)
    · have h1 := (hbcov i j h𝓕 hXm _).1 (h.isManifoldCovariation (b i j))
      simpa only [hval] using h1
  · rintro ⟨hsymm, hcoord⟩
    -- the entries are integrable on bounded intervals, for almost every `ω`
    have hint : ∀ᵐ ω ∂P, ∀ i j t, IntegrableOn (fun s ↦ c s ω i j) (Set.Ioc 0 t) lebesgueNNReal := by
      filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (hcoord i j).2.1] with ω hω i j t
      exact ⟨(Kallenberg.Internal.StochasticCalculus.measurable_section_of_isStronglyProgressive (hcoord i j).1 ω).aestronglyMeasurable, hω i j t⟩
    -- the coefficients of a form along the path are continuous and progressive
    have hcont : ∀ (b : SmoothBilinearForm 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ)) (i j : Fin d) (ω : Ω),
        Continuous fun t ↦ b (X t ω) (Pi.single i (1 : ℝ) : Fin d → ℝ) (Pi.single j (1 : ℝ) : Fin d → ℝ) := fun b i j ω ↦
      (FlatDiffusion.contMDiff_component b i j).continuous.comp (hc ω)
    have hprog : ∀ (b : SmoothBilinearForm 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ)) (i j : Fin d),
        IsStronglyProgressive 𝓕 fun t ω ↦ b (X t ω) (Pi.single i (1 : ℝ) : Fin d → ℝ) (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
      intro b i j
      have had := Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingale.adapted
        (hXm.isContinuousSemimartingale ⟨_, FlatDiffusion.contMDiff_component b i j⟩)
      exact Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous
        (fun t ↦ (had t).stronglyMeasurable) fun ω ↦ (hcont b i j ω).isRightContinuous
    have hCprog : ∀ b : SmoothBilinearForm 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ), IsStronglyProgressive 𝓕 fun t ω ↦ C t ω (b (X t ω)) := by
      intro b
      simp only [hC]
      exact IsStronglyProgressive.finsetSum fun i _ ↦ IsStronglyProgressive.finsetSum fun j _ ↦ (hcoord i j).1.mul (hprog b i j)
    refine ⟨hXm, ?_, hCprog, ?_, ?_⟩
    · intro t ω b b' hbb'
      rw [hC, hC, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact congrArg₂ (· * ·) ((hsymm t ω).apply i j) (hbb' _ _)
    · intro b
      filter_upwards [hint] with ω hω t
      have hi : IntegrableOn (fun s ↦ C s ω (b (X s ω))) (Set.Ioc 0 t) lebesgueNNReal := by
        simp only [hC]
        refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
        exact ((hω i j t).continuousOn_mul_of_subset (K := Set.Icc 0 t) (hcont b i j ω).continuousOn
          isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self).congr (.of_forall fun s ↦ mul_comm _ _)
      exact hi.hasFiniteIntegral
    · intro b
      refine (Kallenberg.isManifoldCovariation_iff_indistinguishable h𝓕 hX (fun i j ↦ (hcoord i j).2.2) b _).2 ⟨fun t ↦ ?_, ?_⟩
      · exact (Kallenberg.Internal.StochasticEquations.stronglyMeasurable_integral_Ioc_of_isStronglyProgressive (hCprog b) t).measurable
      · filter_upwards [hint] with ω hω t
        simp only [hC]
        exact integral_sum_eq_sum_pathIntegral (hcont b · · ω) hω t

end Rates

end Kallenberg.Internal.StochasticGeometry
