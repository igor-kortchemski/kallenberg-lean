/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.GaussianSeriesConvergence
public import Kallenberg.Internal.Exchangeability.GaussianRotatableSufficiency
public import Kallenberg.Internal.Exchangeability.SeparateRotatableRepresentation
public import Kallenberg.Internal.Exchangeability.JointRotatableRepresentation
public import Kallenberg.Internal.Exchangeability.RotatableArrayMoments
public import Kallenberg.Internal.Exchangeability.RotatableRowColumnFunctions
public import Kallenberg.Internal.Exchangeability.CenteredRotatableArrays

/-! # Representations of rotatable arrays

[kallenberg2021], 28.19 to 28.22. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### Theorem 28.19: representation of rotatable arrays -/

section Rotatable

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

/-- [kallenberg2021], Theorem 28.19 (i), the convergence of the series: the partial sums of
`σ ζ_{ij} + ∑_k α_k ξ_{ki} η_{kj}` converge almost surely. The convergence is not absolute in
general, for example for `α_k = 1 / (k + 1)`. -/
theorem exists_ae_tendsto_separateGaussianSum {σ : Ω → ℝ} {α : ℕ → Ω → ℝ} {ξ η ζ : ℕ → ℕ → Ω → ℝ} (h : IsSeparateGaussianSystem σ α ξ η ζ P)
    (i j : ℕ) : ∀ᵐ ω ∂P, ∃ x, Tendsto (fun n ↦ separateGaussianSum σ α ξ η ζ n i j ω) atTop (𝓝 x) := by
  exact Kallenberg.Internal.Exchangeability.exists_ae_tendsto_separateGaussianSum h i j

/-- [kallenberg2021], Theorem 28.19 (i) (Aldous, Kallenberg): a real array on `ℕ²` is separately
rotatable iff, on an extension of the probability space, `X_{ij} = σ ζ_{ij} + ∑_k α_k ξ_{ki} η_{kj}`
almost surely for all `i, j`, for independent G-arrays `ξ, η, ζ` and an independent group of random
variables `σ, α_0, α_1, …` with `∑ α_k² < ∞` almost surely. The series is the limit of its partial
sums. -/
theorem isSeparatelyRotatable_iff_exists_isSeparateGaussianSystem [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) :
    IsSeparatelyRotatable X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → ℝ) (α : ℕ → Ω' → ℝ) (ξ η ζ : ℕ → ℕ → Ω' → ℝ),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsSeparateGaussianSystem σ α ξ η ζ P' ∧
          ∀ i j, ∀ᵐ ω ∂P', Tendsto (fun n ↦ separateGaussianSum σ α ξ η ζ n i j ω) atTop (𝓝 (X i j (π ω))) := by
  exact Kallenberg.Internal.Exchangeability.isSeparatelyRotatable_iff_exists_isSeparateGaussianSystem hX

/-- [kallenberg2021], after Theorem 28.19: a separately rotatable array has the same law as the
transposed array. -/
theorem identDistrib_transpose_of_isSeparatelyRotatable [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsSeparatelyRotatable X P) :
    IdentDistrib (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) (fun ω (t : ℕ × ℕ) ↦ X t.2 t.1 ω) P P := by
  exact Kallenberg.Internal.Exchangeability.identDistrib_transpose_of_isSeparatelyRotatable hX hrot

/-- [kallenberg2021], Theorem 28.19 (ii) and the remark after it, the convergence of the double
series: the partial sums over the squares `h, k < n` converge almost surely. -/
theorem exists_ae_tendsto_jointGaussianSum {ρ σ σ' : Ω → ℝ} {α : ℕ → ℕ → Ω → ℝ} {ξ ζ : ℕ → ℕ → Ω → ℝ} (h : IsJointGaussianSystem ρ σ σ' α ξ ζ P)
    (i j : ℕ) : ∀ᵐ ω ∂P, ∃ x, Tendsto (fun n ↦ jointGaussianSum ρ σ σ' α ξ ζ n i j ω) atTop (𝓝 x) := by
  exact Kallenberg.Internal.Exchangeability.exists_ae_tendsto_jointGaussianSum h i j

/-- [kallenberg2021], after Theorem 28.19: without the centering term `δ_{ij} δ_{hk}` the double
series of part (ii) need not converge: for `i = j` and `α_{hk} = δ_{hk} / (h + 1)` the partial sums
tend to infinity, although `∑ α_{hk}² < ∞`. -/
theorem ae_tendsto_atTop_sum_sq_div_of_isStandardGaussianFamily {ξ : ℕ → ℕ → Ω → ℝ} (hξ : IsStandardGaussianFamily (fun t : ℕ × ℕ ↦ ξ t.1 t.2) P)
    (i : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n, (if h = k then 1 / ((h : ℝ) + 1) else 0) * (ξ h i ω * ξ k i ω))
      atTop atTop := by
  exact Kallenberg.Internal.Exchangeability.ae_tendsto_atTop_sum_sq_div_of_isStandardGaussianFamily hξ i

/-- [kallenberg2021], Theorem 28.19 (ii), sufficiency: let, on an extension of the probability
space, `X_{ij} = ρ δ_{ij} + σ ζ_{ij} + σ' ζ_{ji} + ∑_{h, k} α_{hk} (ξ_{hi} ξ_{kj} - δ_{ij} δ_{hk})`
almost surely for all `i, j`, for independent G-arrays `ξ, ζ` and an independent group of random
variables `ρ, σ, σ', α_{hk}` with `∑ α_{hk}² < ∞` almost surely. Then `X` is jointly rotatable. The
double series is the limit of its partial sums over the squares `h, k < n`. -/
theorem isJointlyRotatable_of_isJointGaussianSystem (hX : ∀ i j, Measurable (X i j)) {Ω' : Type w} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {ρ σ σ' : Ω' → ℝ} {α : ℕ → ℕ → Ω' → ℝ} {ξ ζ : ℕ → ℕ → Ω' → ℝ}
    (h : IsJointGaussianSystem ρ σ σ' α ξ ζ P')
    (hrep : ∀ i j, ∀ᵐ ω ∂P', Tendsto (fun n ↦ jointGaussianSum ρ σ σ' α ξ ζ n i j ω) atTop (𝓝 (X i j (π ω)))) :
    IsJointlyRotatable X P := by
  exact Kallenberg.Internal.Exchangeability.isJointlyRotatable_of_isJointGaussianSystem hX hπ h hrep

/-- [kallenberg2021], Theorem 28.19 (ii), necessity (Aldous, Kallenberg). **The book gives no proof
of this part.** A jointly rotatable real array on `ℕ²` has, on an extension of the probability
space, the representation of `isJointlyRotatable_of_isJointGaussianSystem`. -/
theorem exists_isJointGaussianSystem_of_isJointlyRotatable [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j)) (hrot : IsJointlyRotatable X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ρ σ σ' : Ω' → ℝ) (α : ℕ → ℕ → Ω' → ℝ) (ξ ζ : ℕ → ℕ → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsJointGaussianSystem ρ σ σ' α ξ ζ P' ∧
        ∀ i j, ∀ᵐ ω ∂P', Tendsto (fun n ↦ jointGaussianSum ρ σ σ' α ξ ζ n i j ω) atTop (𝓝 (X i j (π ω))) := by
  exact Kallenberg.Internal.Exchangeability.exists_isJointGaussianSystem_of_isJointlyRotatable hX hrot

end Rotatable

/-! ### Lemmas 28.20 to 28.22 -/

section RotatableLemmas

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

/-- [kallenberg2021], Lemma 28.20: let `X` be an array on `ℕ²` with an extension `Z` to `ℤ²` that is
separately rotatable, and let `X⁻` be the restriction of `Z` to `ℤ₋²`. Then `E(|X_{ij}|^p | X⁻) < ∞`
almost surely for all `p > 0`. The conditional moment is `[0, ∞]`-valued, since `|X_{ij}|^p` need
not be integrable. -/
theorem ae_condLExp_abs_rpow_lt_top_of_isSeparatelyRotatable [IsProbabilityMeasure P] {Z : ℤ → ℤ → Ω → ℝ} (hZ : ∀ i j, Measurable (Z i j))
    (hrot : IsSeparatelyRotatable Z P) (hext : ∀ (i j : ℕ) (ω : Ω), Z i j ω = X i j ω) {p : ℝ} (hp : 0 < p) (i j : ℕ) :
    ∀ᵐ ω ∂P, P⁻[fun ω' ↦ ENNReal.ofReal (|X i j ω'| ^ p) | negativeQuadrantField Z] ω < ∞ := by
  exact Kallenberg.Internal.Exchangeability.ae_condLExp_abs_rpow_lt_top_of_isSeparatelyRotatable hZ hrot hext hp i j

/-- [kallenberg2021], Lemma 28.21 (Aldous): let `X` be a separately rotatable array with
`X_{ij} = f (ξ_i, η_j)`, for a measurable function `f` on `[0, 1]²` and i.i.d. uniform variables
`ξ_i, η_j`. Then, on an extension of the probability space, `X_{ij} = ∑_k c_k φ_{ki} ψ_{kj}` almost
surely, for independent G-arrays `φ, ψ` and constants `c_k` with `∑ c_k² < ∞`. The series is the
limit of its partial sums. An extension may be needed to supply independent Gaussian variables for
the zero coefficients in the finite-rank case. -/
theorem exists_tendsto_sum_of_isSeparatelyRotatable_of_product {f : I × I → ℝ} (hf : Measurable f) {ξ η : ℕ → Ω → I}
    (hU : IsUniformFamily (Sum.elim ξ η) P) (hX : ∀ i j, ∀ᵐ ω ∂P, X i j ω = f (ξ i ω, η j ω)) (hrot : IsSeparatelyRotatable X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (c : ℕ → ℝ) (φ ψ : ℕ → ℕ → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (Summable fun k ↦ c k ^ 2) ∧
        IsStandardGaussianFamily (Sum.elim (fun t : ℕ × ℕ ↦ φ t.1 t.2) fun t : ℕ × ℕ ↦ ψ t.1 t.2) P' ∧
          ∀ i j, ∀ᵐ ω ∂P', Tendsto (fun n ↦ ∑ k ∈ Finset.range n, c k * φ k i ω * ψ k j ω) atTop (𝓝 (X i j (π ω))) := by
  exact Kallenberg.Internal.Exchangeability.exists_tendsto_sum_of_isSeparatelyRotatable_of_product hf hU hX hrot

/-- [kallenberg2021], Lemma 28.22 (Aldous): let `X` be a dissociated, separately rotatable array on
`ℕ²` with `E(X_{ij} | 𝓢) = 0` for its shell σ-field `𝓢`. Then the `X_{ij}` are i.i.d. centered
Gaussian. The variance `v` may be `0`. The integrability of the `X_{ij}`, without which `condExp`
would be `0` by convention, is not a hypothesis: it follows from the first two assumptions, see
`integrable_abs_rpow_of_isDissociated_of_isSeparatelyRotatable`. -/
theorem exists_hasLaw_gaussianReal_and_iIndepFun_of_condExp_shellField_eq_zero [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j))
    (hdis : IsDissociated X P) (hrot : IsSeparatelyRotatable X P) (h0 : ∀ i j, P[X i j | shellField (finTwoArray X)] =ᵐ[P] 0) :
    ∃ v : ℝ≥0, (∀ i j, HasLaw (X i j) (gaussianReal 0 v) P) ∧ iIndepFun (fun t : ℕ × ℕ ↦ X t.1 t.2) P := by
  exact Kallenberg.Internal.Exchangeability.exists_hasLaw_gaussianReal_and_iIndepFun_of_condExp_shellField_eq_zero hX hdis hrot h0

/-- [kallenberg2021], proof of Theorem 28.19 (i): the entries of a dissociated, separately rotatable
array have finite moments of all orders. -/
theorem integrable_abs_rpow_of_isDissociated_of_isSeparatelyRotatable [IsProbabilityMeasure P] (hX : ∀ i j, Measurable (X i j))
    (hdis : IsDissociated X P) (hrot : IsSeparatelyRotatable X P) {p : ℝ} (hp : 0 < p) (i j : ℕ) :
    Integrable (fun ω ↦ |X i j ω| ^ p) P := by
  exact Kallenberg.Internal.Exchangeability.integrable_abs_rpow_of_isDissociated_of_isSeparatelyRotatable hX hdis hrot hp i j

end RotatableLemmas

end Kallenberg

