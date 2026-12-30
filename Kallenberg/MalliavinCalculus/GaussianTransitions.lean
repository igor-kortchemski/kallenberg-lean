/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GaussianDynamics
public import Kallenberg.Internal.MalliavinCalculus.GeneratorDomain
public import Kallenberg.Internal.MalliavinCalculus.GeneratorSeries
public import Kallenberg.Internal.MalliavinCalculus.TransitionIdentity
public import Kallenberg.Internal.MalliavinCalculus.TransitionPairing

/-! # Conditional expectations of an Ornstein–Uhlenbeck field and the domain of the generator

[kallenberg2021], 21.23, 21.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

/-! ### Definitions -/

namespace Kallenberg

open MeasureTheory

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Theorem 21.23: the Ornstein--Uhlenbeck semigroup -/

/-- In the setting of [kallenberg2021], Theorem 21.23, let `ζ` be isonormal with measurable
coordinates, let `X` be an Ornstein--Uhlenbeck field with `X_0 h = ζ h` almost surely for each `h`,
and let `t ≥ 0`. Every `ξ` in `L²(ζ)` is represented almost surely by `f ∘ ζ` for a measurable `f`
on `ℝ^H`. For every such `f`, the variable `f ∘ X_t` is square integrable and its conditional
expectation given `ζ` is the `L²(ζ)` sum of `∑ e^{-n t} J_n ξ`. This sum is `T_t ξ` and does not
depend on the representative `f`. -/
theorem hasSum_condExp_ornsteinUhlenbeckField {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P) (hX0 : ∀ h, X 0 h =ᵐ[P] ζ h) (t : ℝ≥0)
    (ξ : IsonormalL2 ζ P) :
    (∃ f : (H → ℝ) → ℝ, Measurable f ∧ (ξ : Lp ℝ 2 P) =ᵐ[P] fun ω ↦ f (fun h ↦ ζ h ω)) ∧
      ∀ f : (H → ℝ) → ℝ, Measurable f → (ξ : Lp ℝ 2 P) =ᵐ[P] (fun ω ↦ f (fun h ↦ ζ h ω)) →
        MemLp (fun ω ↦ f (fun h ↦ X t h ω)) 2 P ∧
          ∃ η : IsonormalL2 ζ P,
            (η : Lp ℝ 2 P) =ᵐ[P] P[fun ω ↦ f (fun h ↦ X t h ω) | processMeasurableSpace ζ] ∧
            HasSum (fun n : ℕ ↦ Real.exp (-(n * t : ℝ)) • isonormalChaosProjection hζ n ξ) η := by
  exact Kallenberg.Internal.MalliavinCalculus.hasSum_condExp_ornsteinUhlenbeckField hζ hζm hX hX0 t ξ

/-- [kallenberg2021], Theorem 21.23, for the operators: for every Ornstein--Uhlenbeck field `X` with
`X_0 h = ζ h` almost surely for each `h`, if each `ζ h` is measurable, the semigroup
`∑ e^{-n t} J_n` is the one and only family of transition operators of `X` on `L²(ζ)`. -/
theorem isOrnsteinUhlenbeckTransition_iff_eq_ornsteinUhlenbeckSemigroup {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P)
    (hX0 : ∀ h, X 0 h =ᵐ[P] ζ h) (T : ℝ≥0 → IsonormalL2 ζ P →L[ℝ] IsonormalL2 ζ P) :
    IsOrnsteinUhlenbeckTransition ζ X P T ↔ T = ornsteinUhlenbeckSemigroup hζ := by
  exact Kallenberg.Internal.MalliavinCalculus.isOrnsteinUhlenbeckTransition_iff_eq_ornsteinUhlenbeckSemigroup hζ hζm hX hX0 T

/-! ### Theorem 21.24: the generator -/

/-- [kallenberg2021], Theorem 21.24, first sentence: for every Ornstein--Uhlenbeck field `X` with
`X_0 = ζ`, the generator of its transition operators on `L²(ζ)` is `ornsteinUhlenbeckGenerator`,
with the same domain. So the next two theorems describe it. -/
theorem semigroupGenerator_eq_ornsteinUhlenbeckGenerator {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {X : ℝ≥0 → H → Ω → ℝ} (hX : IsOrnsteinUhlenbeckField X P)
    (hX0 : ∀ h, X 0 h =ᵐ[P] ζ h) {T : ℝ≥0 → IsonormalL2 ζ P →L[ℝ] IsonormalL2 ζ P}
    (hT : IsOrnsteinUhlenbeckTransition ζ X P T) :
    semigroupGenerator T = ornsteinUhlenbeckGenerator hζ := by
  exact Kallenberg.Internal.MalliavinCalculus.semigroupGenerator_eq_ornsteinUhlenbeckGenerator hζ hζm hX hX0 hT

/-- [kallenberg2021], Theorem 21.24 (i): `ξ` is in the domain of the generator exactly when
`∑ n² ‖J_n ξ‖²` is finite. The term `n = 0` is zero. -/
theorem mem_domain_ornsteinUhlenbeckGenerator_iff_summable {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (ξ : IsonormalL2 ζ P) :
    ξ ∈ (ornsteinUhlenbeckGenerator hζ).domain ↔
      Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖isonormalChaosProjection hζ n ξ‖ ^ 2 := by
  exact Kallenberg.Internal.MalliavinCalculus.mem_domain_ornsteinUhlenbeckGenerator_iff_summable hζ ξ

/-- [kallenberg2021], Theorem 21.24 (ii) and (iii): for `ξ` in the domain, each `J_n ξ` is in the
domain, with `L (J_n ξ) = -n J_n ξ`; the series of the `L (J_n ξ)` converges to `L ξ` in `L²`, and
the squared norms add up. The sums start at `n = 0`, where the term is zero. -/
theorem hasSum_ornsteinUhlenbeckGenerator {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (ξ : (ornsteinUhlenbeckGenerator hζ).domain) :
    ∃ hJ : ∀ n, isonormalChaosProjection hζ n ξ ∈ (ornsteinUhlenbeckGenerator hζ).domain,
      (∀ n, ornsteinUhlenbeckGenerator hζ ⟨_, hJ n⟩ = -(n : ℝ) • isonormalChaosProjection hζ n ξ) ∧
      HasSum (fun n ↦ ornsteinUhlenbeckGenerator hζ ⟨_, hJ n⟩) (ornsteinUhlenbeckGenerator hζ ξ) ∧
      HasSum (fun n : ℕ ↦ -(n : ℝ) • isonormalChaosProjection hζ n ξ) (ornsteinUhlenbeckGenerator hζ ξ) ∧
      HasSum (fun n ↦ ‖ornsteinUhlenbeckGenerator hζ ⟨_, hJ n⟩‖ ^ 2) (‖ornsteinUhlenbeckGenerator hζ ξ‖ ^ 2) ∧
      HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖isonormalChaosProjection hζ n ξ‖ ^ 2)
        (‖ornsteinUhlenbeckGenerator hζ ξ‖ ^ 2) := by
  exact Kallenberg.Internal.MalliavinCalculus.hasSum_ornsteinUhlenbeckGenerator hζ ξ

end Kallenberg
