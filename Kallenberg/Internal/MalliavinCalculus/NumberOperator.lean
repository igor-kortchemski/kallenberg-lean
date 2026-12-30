/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IntegralGradients
public import Kallenberg.MalliavinCalculus.GaussianTransitions
public import Kallenberg.Internal.MalliavinCalculus.ChaosTests
import all Kallenberg.Internal.MalliavinCalculus.ChaosTests -- private pairings with the derivatives of integrals
public import Kallenberg.Internal.MalliavinCalculus.GeneratorDomain
public import Kallenberg.Internal.MalliavinCalculus.GradientSeries
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.LinearPMap

/-! # Auxiliary results: Generator as negative divergence of gradient

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GeneratorDuality`. The
graph of the Ornstein--Uhlenbeck generator and the relation given by the derivative followed by the
divergence are both characterized by pairings with the multiple integrals. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A multiple integral has the same inner product with a variable and with its chaos projection of
the same order. -/
theorem NumberOperator.inner_chaosProjection {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {n : ℕ}
    (f : HilbertTensorPower H n) (x : Lp ℝ 2 P) :
    inner ℝ (hζ.multipleWienerItoIntegral n f) (chaosProjection hζ n x) =
      inner ℝ (hζ.multipleWienerItoIntegral n f) x := by
  have h : chaosProjection hζ n (hζ.multipleWienerItoIntegral n f) = hζ.multipleWienerItoIntegral n f := by
    rw [AmbientProjection.action, ite_eq_left rfl]
  conv_rhs => rw [← h]
  exact (Submodule.inner_starProjection_left_eq_right _ _ _).symm

/-- A pair is in the graph of the Ornstein--Uhlenbeck generator if and only if, for every `n`, the
pairing of the image with each multiple integral of order `n` is `-n` times the pairing of the
variable with this integral. -/
theorem NumberOperator.graph_iff_inner {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (x y : IsonormalL2 ζ P) :
    (x, y) ∈ (ornsteinUhlenbeckGenerator hζ).graph ↔
      ∀ (n : ℕ) (f : HilbertTensorPower H n), inner ℝ (hζ.multipleWienerItoIntegral n f) (y : Lp ℝ 2 P) =
        -(n : ℝ) * inner ℝ (hζ.multipleWienerItoIntegral n f) (x : Lp ℝ 2 P) := by
  rw [GeneratorDomain.graph hζ x y]
  refine forall_congr' fun n ↦ ?_
  have hc : isonormalChaosProjection hζ n y = -(n : ℝ) • isonormalChaosProjection hζ n x ↔
      chaosProjection hζ n (y : Lp ℝ 2 P) = -(n : ℝ) • chaosProjection hζ n (x : Lp ℝ 2 P) := by
    rw [← Subtype.coe_inj, Submodule.coe_smul, coe_isonormalChaosProjection hζ, coe_isonormalChaosProjection hζ]
  rw [hc]
  refine ⟨fun h f ↦ ?_, fun h ↦ ?_⟩
  · rw [← inner_chaosProjection hζ f (y : Lp ℝ 2 P), h, real_inner_smul_right, inner_chaosProjection]
  · obtain ⟨f, hf⟩ := (AmbientProjection.range_iff hζ n
        (chaosProjection hζ n (y : Lp ℝ 2 P) - -(n : ℝ) • chaosProjection hζ n (x : Lp ℝ 2 P))).1
      (Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
        (Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)))
    have h0 : inner ℝ (hζ.multipleWienerItoIntegral n f)
        (chaosProjection hζ n (y : Lp ℝ 2 P) - -(n : ℝ) • chaosProjection hζ n (x : Lp ℝ 2 P)) = 0 := by
      rw [inner_sub_right, real_inner_smul_right, inner_chaosProjection, inner_chaosProjection, h f, sub_self]
    rw [← hf] at h0
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- Let `U` be a derivative of `x`. Then `U` has the divergence `-y` if and only if, for every `n`,
the pairing of `y` with each multiple integral of order `n` is `-n` times the pairing of `x` with
this integral. -/
theorem NumberOperator.divergence_iff_inner [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (x y : IsonormalL2 ζ P) {U : Ω → H} (hU : HasMalliavinDerivative ζ P 2 (x : Lp ℝ 2 P) U) :
    HasDivergence ζ P U (fun ω ↦ -(y : Lp ℝ 2 P) ω) ↔
      ∀ (n : ℕ) (f : HilbertTensorPower H n), inner ℝ (hζ.multipleWienerItoIntegral n f) (y : Lp ℝ 2 P) =
        -(n : ℝ) * inner ℝ (hζ.multipleWienerItoIntegral n f) (x : Lp ℝ 2 P) := by
  have hy : MemGaussianLp ζ (fun ω ↦ -(y : Lp ℝ 2 P) ω) 2 P :=
    ⟨(Lp.memLp (y : Lp ℝ 2 P)).neg, (mem_lpMeas_iff_aestronglyMeasurable.1 y.2).neg⟩
  have hU' : HasMalliavinDerivative ζ P 2 (x : Lp ℝ 2 P) (hU.2.1.1.toLp U) :=
    hU.congr (ae_eq_refl _) hU.2.1.1.coeFn_toLp.symm
  have hr {n : ℕ} (f : HilbertTensorPower H n) :
      ∫ ω, hζ.multipleWienerItoIntegral n f ω * -(y : Lp ℝ 2 P) ω ∂P =
        -inner ℝ (hζ.multipleWienerItoIntegral n f) (y : Lp ℝ 2 P) := by
    simp only [mul_neg, integral_neg, L2.inner_def, Real.inner_apply]
  have hl {n : ℕ} (f : HilbertTensorPower H n) {V : Ω → H}
      (hV : HasMalliavinDerivative ζ P 2 (hζ.multipleWienerItoIntegral n f) V) :
      ∫ ω, inner ℝ (V ω) (U ω) ∂P = (n : ℝ) * inner ℝ (hζ.multipleWienerItoIntegral n f) (x : Lp ℝ 2 P) := by
    have hV' := hV.congr (ae_eq_refl _) hV.2.1.1.coeFn_toLp.symm
    rw [real_inner_comm, ← (ChaosTests.tests_of_derivative hζ hU').gradient f hV', L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hU.2.1.1.coeFn_toLp, hV.2.1.1.coeFn_toLp] with ω h1 h2
    rw [h1, h2, real_inner_comm]
  rw [ChaosTests.divergence hζ hU.2.1 hy]
  refine forall_congr' fun n ↦ forall_congr' fun f ↦ ⟨fun h ↦ ?_, fun h V hV ↦ ?_⟩
  · obtain ⟨V, hV⟩ := ChaosTests.exists_derivative hζ n (hζ.multipleWienerItoIntegral n f)
    rw [AmbientProjection.action, ite_eq_left rfl] at hV
    have h1 := h V hV
    rw [hl f hV, hr f] at h1
    linarith
  · rw [hl f hV, hr f, h]
    ring

/-- A variable of the domain of the Ornstein--Uhlenbeck generator has a derivative in `L²`. -/
theorem NumberOperator.exists_derivative [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {x : IsonormalL2 ζ P}
    (hx : x ∈ (ornsteinUhlenbeckGenerator hζ).domain) :
    ∃ U : Ω → H, HasMalliavinDerivative ζ P 2 (x : Lp ℝ 2 P) U := by
  refine (GradientSeries.criterion hζ x).1.2 (((GeneratorDomain.domain hζ x).1 hx).of_nonneg_of_le
    (fun n ↦ by positivity) fun n ↦ ?_)
  rw [← coe_isonormalChaosProjection hζ]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast Nat.le_self_pow two_ne_zero n

/-- On classes, the graph of the Ornstein--Uhlenbeck generator consists of the pairs `(x, y)` such
that `x` has a derivative in `L²` with divergence `-y`. -/
theorem NumberOperator.graph [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (x y : IsonormalL2 ζ P) :
    (x, y) ∈ (ornsteinUhlenbeckGenerator hζ).graph ↔
      ∃ U : Ω → H, HasMalliavinDerivative ζ P 2 (x : Lp ℝ 2 P) U ∧
        HasDivergence ζ P U (fun ω ↦ -(y : Lp ℝ 2 P) ω) := by
  refine ⟨fun h ↦ ?_, fun ⟨U, hU, hd⟩ ↦ ?_⟩
  · obtain ⟨U, hU⟩ := exists_derivative hζ (LinearPMap.mem_domain_of_mem_graph h)
    exact ⟨U, hU, (divergence_iff_inner hζ x y hU).2 ((graph_iff_inner hζ x y).1 h)⟩
  · exact (graph_iff_inner hζ x y).2 ((divergence_iff_inner hζ x y hU).1 hd)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- A variable of `L²(ζ)` is almost surely equal to an element of the space of classes
`IsonormalL2 ζ P`. -/
private theorem NumberOperator.exists_class {ζ : H → Ω → ℝ} {ξ : Ω → ℝ} (hξ : MemGaussianLp ζ ξ 2 P) :
    ∃ x : IsonormalL2 ζ P, (x : Lp ℝ 2 P) =ᵐ[P] ξ :=
  ⟨⟨hξ.1.toLp ξ, (Kallenberg.Internal.WienerChaos.memGaussianLp_iff_toLp_mem hξ.1).1 hξ⟩, hξ.1.coeFn_toLp⟩

/-- [kallenberg2021], Theorem 21.25: `L = -D* D`, as operators with their domains. The pair `(ξ, η)`
is in the graph of `L` exactly when `ξ` has an `L²` Malliavin derivative `U` which has the
divergence `-η`. -/
theorem hasOrnsteinUhlenbeckGenerator_iff_hasDivergence_neg [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {ξ η : Ω → ℝ} :
    HasOrnsteinUhlenbeckGenerator hζ ξ η ↔
      ∃ U : Ω → H, HasMalliavinDerivative ζ P 2 ξ U ∧ HasDivergence ζ P U (fun ω ↦ -η ω) := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    obtain ⟨U, hU, hd⟩ := (NumberOperator.graph hζ x y).1 h
    exact ⟨U, hU.congr hx (ae_eq_refl _), hd.congr (ae_eq_refl _) hy.neg⟩
  · rintro ⟨U, hU, hd⟩
    obtain ⟨x, hx⟩ := NumberOperator.exists_class hU.1
    have hη : MemGaussianLp ζ η 2 P := by
      have h : MemGaussianLp ζ (-fun ω ↦ -η ω) 2 P := ⟨hd.2.1.1.neg, hd.2.1.2.neg⟩
      rwa [show (-fun ω ↦ -η ω) = η from funext fun ω ↦ neg_neg (η ω)] at h
    obtain ⟨y, hy⟩ := NumberOperator.exists_class hη
    exact ⟨x, y, hx, hy, (NumberOperator.graph hζ x y).2
      ⟨U, hU.congr hx.symm (ae_eq_refl _), hd.congr (ae_eq_refl _) hy.symm.neg⟩⟩

/-- [kallenberg2021], Theorem 21.25, in the form of the book: (i) `ξ` is in the domain of `L`
exactly when it has an `L²` Malliavin derivative which is in the domain of the divergence, and (ii)
then `L ξ = -D* (D ξ)`, for all versions `U` of `D ξ` and `γ` of `D* U`. -/
theorem mem_domain_ornsteinUhlenbeckGenerator_iff_hasDivergence [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) :
    (∀ ξ : IsonormalL2 ζ P, ξ ∈ (ornsteinUhlenbeckGenerator hζ).domain ↔
      ∃ (U : Ω → H) (γ : Ω → ℝ), HasMalliavinDerivative ζ P 2 (ξ : Lp ℝ 2 P) U ∧ HasDivergence ζ P U γ) ∧
      ∀ (ξ : (ornsteinUhlenbeckGenerator hζ).domain) (U : Ω → H) (γ : Ω → ℝ),
        HasMalliavinDerivative ζ P 2 ((ξ : IsonormalL2 ζ P) : Lp ℝ 2 P) U → HasDivergence ζ P U γ →
          (ornsteinUhlenbeckGenerator hζ ξ : Lp ℝ 2 P) =ᵐ[P] fun ω ↦ -γ ω := by
  have key (x : IsonormalL2 ζ P) (U : Ω → H) (γ : Ω → ℝ) (hU : HasMalliavinDerivative ζ P 2 (x : Lp ℝ 2 P) U)
      (hd : HasDivergence ζ P U γ) : ∃ y : IsonormalL2 ζ P, (y : Lp ℝ 2 P) =ᵐ[P] (fun ω ↦ -γ ω) ∧
        (x, y) ∈ (ornsteinUhlenbeckGenerator hζ).graph := by
    obtain ⟨y, hy⟩ := NumberOperator.exists_class (ζ := ζ) (P := P) (ξ := fun ω ↦ -γ ω) ⟨hd.2.1.1.neg, hd.2.1.2.neg⟩
    refine ⟨y, hy, (NumberOperator.graph hζ x y).2 ⟨U, hU, hd.congr (ae_eq_refl _) ?_⟩⟩
    filter_upwards [hy] with ω hω
    rw [hω, neg_neg]
  refine ⟨fun ξ ↦ ⟨fun hξ ↦ ?_, fun ⟨U, γ, hU, hd⟩ ↦ ?_⟩, fun ξ U γ hU hd ↦ ?_⟩
  · obtain ⟨U, hU, hd⟩ := (NumberOperator.graph hζ ξ _).1 (LinearPMap.mem_graph (ornsteinUhlenbeckGenerator hζ) ⟨ξ, hξ⟩)
    exact ⟨U, _, hU, hd⟩
  · obtain ⟨y, -, h⟩ := key ξ U γ hU hd
    exact LinearPMap.mem_domain_of_mem_graph h
  · obtain ⟨y, hy, h⟩ := key ξ U γ hU hd
    rw [LinearPMap.mem_graph_snd_inj _ (LinearPMap.mem_graph (ornsteinUhlenbeckGenerator hζ) ξ) h rfl]
    exact hy

end Kallenberg.Internal.MalliavinCalculus
