/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianDynamics
public import Kallenberg.Internal.MalliavinCalculus.TransitionPairing

/-! # Auxiliary results: Uniqueness of operators and generator

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianTransitions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], Theorem 21.23, for the operators: for every Ornstein--Uhlenbeck field `X` with
`X_0 h = ζ h` almost surely for each `h`, if each `ζ h` is measurable, the semigroup
`∑ e^{-n t} J_n` is the one and only family of transition operators of `X` on `L²(ζ)`. -/
theorem isOrnsteinUhlenbeckTransition_iff_eq_ornsteinUhlenbeckSemigroup {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P)
    (hX0 : ∀ h, X 0 h =ᵐ[P] ζ h) (T : ℝ≥0 → IsonormalL2 ζ P →L[ℝ] IsonormalL2 ζ P) :
    IsOrnsteinUhlenbeckTransition ζ X P T ↔ T = ornsteinUhlenbeckSemigroup hζ := by
  constructor
  · intro hT
    have hpoint : ∀ (t : ℝ≥0) (ξ : IsonormalL2 ζ P),
        T t ξ = ornsteinUhlenbeckSemigroup hζ t ξ := by
      intro t ξ
      obtain ⟨f, hf, hξ⟩ := (TransitionPairing.series hζ hζm hX hX0 t ξ).1
      obtain ⟨-, hTcond⟩ := hT.2.2 t f hf ξ hξ
      obtain ⟨-, η, hηcond, hηsum⟩ := (TransitionPairing.series hζ hζm hX hX0 t ξ).2 f hf hξ
      have hSsum : HasSum (fun n : ℕ ↦ Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n ξ)
          (ornsteinUhlenbeckSemigroup hζ t ξ) :=
        hasSum_ornsteinUhlenbeckSemigroup hζ t ξ
      have hη : η = ornsteinUhlenbeckSemigroup hζ t ξ := hηsum.unique hSsum
      have hηeq : (η : Lp ℝ 2 P) =ᵐ[P] (ornsteinUhlenbeckSemigroup hζ t ξ : Lp ℝ 2 P) := by
        rw [hη]
      have haeeq : (T t ξ : Lp ℝ 2 P) =ᵐ[P] (ornsteinUhlenbeckSemigroup hζ t ξ : Lp ℝ 2 P) :=
        hTcond.trans (hηcond.symm.trans hηeq)
      exact Subtype.ext (Lp.ext haeeq)
    funext t
    exact ContinuousLinearMap.ext fun ξ ↦ hpoint t ξ
  · intro hT
    rw [hT]
    exact ⟨hζ.isGaussianProcess.isProbabilityMeasure, processMeasurableSpace_le hζm,
      fun t f hf ξ hξ ↦ TransitionPairing.semigroup_ae_eq_condExp hζ hζm hX hX0 t ξ hf hξ⟩

/-- [kallenberg2021], Theorem 21.24, first sentence: for every Ornstein--Uhlenbeck field `X` with
`X_0 = ζ`, the generator of its transition operators on `L²(ζ)` is `ornsteinUhlenbeckGenerator`,
with the same domain. So the next two theorems describe it. -/
theorem semigroupGenerator_eq_ornsteinUhlenbeckGenerator {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P)
    (hX0 : ∀ h, X 0 h =ᵐ[P] ζ h) {T : ℝ≥0 → IsonormalL2 ζ P →L[ℝ] IsonormalL2 ζ P}
    (hT : IsOrnsteinUhlenbeckTransition ζ X P T) :
    semigroupGenerator T = ornsteinUhlenbeckGenerator hζ := by
  have hTeq := (isOrnsteinUhlenbeckTransition_iff_eq_ornsteinUhlenbeckSemigroup hζ hζm hX hX0 T).1 hT
  rw [hTeq, ornsteinUhlenbeckGenerator]

end

end Kallenberg.Internal.MalliavinCalculus
