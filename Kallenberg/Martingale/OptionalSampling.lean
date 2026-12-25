/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Martingale.Definitions
public import Kallenberg.Internal.Martingale.DoobDecomposition
public import Kallenberg.Internal.Martingale.OptionalSampling
public import Kallenberg.Internal.Martingale.Inequalities

/-! # Discrete-time martingales, optional sampling and maximum inequalities

[kallenberg2021], 9.10 to 9.17. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 9.10 and 9.11: Doob decomposition and convex maps -/

section Decomposition

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Lemma 9.10, existence: an integrable adapted sequence is the sum of a
martingale and a predictable sequence that starts at `0`. -/
theorem exists_martingale_add_predictable {𝓕 : Filtration ℕ m} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ n, Integrable (X n) P) :
    ∃ M A : ℕ → Ω → ℝ, Martingale M 𝓕 P ∧ IsStronglyPredictable 𝓕 A ∧ A 0 = 0 ∧
      ∀ n ω, X n ω = M n ω + A n ω := by
  exact Kallenberg.Internal.Martingale.exists_martingale_add_predictable hX hint

/-- [kallenberg2021], Lemma 9.10, uniqueness: two decompositions of the same sequence, each valid
almost surely, agree almost surely for all times at once. -/
theorem martingale_add_predictable_unique {𝓕 : Filtration ℕ m} {X M M' A A' : ℕ → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hA : IsStronglyPredictable 𝓕 A) (hA0 : A 0 =ᵐ[P] 0)
    (hX : ∀ n, X n =ᵐ[P] M n + A n)
    (hM' : Martingale M' 𝓕 P) (hA' : IsStronglyPredictable 𝓕 A') (hA0' : A' 0 =ᵐ[P] 0)
    (hX' : ∀ n, X n =ᵐ[P] M' n + A' n) :
    ∀ᵐ ω ∂P, ∀ n, M n ω = M' n ω ∧ A n ω = A' n ω := by
  exact Kallenberg.Internal.Martingale.martingale_add_predictable_unique hM hA hA0 hX hM' hA' hA0' hX'

/-- [kallenberg2021], Lemma 9.10, last assertion: `X = M + A` is a sub-martingale iff `A` is almost
surely non-decreasing. -/
theorem submartingale_iff_ae_monotone {𝓕 : Filtration ℕ m} {X M A : ℕ → Ω → ℝ}
    (hXad : StronglyAdapted 𝓕 X) (hint : ∀ n, Integrable (X n) P) (hM : Martingale M 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hA0 : A 0 =ᵐ[P] 0) (hX : ∀ n, X n =ᵐ[P] M n + A n) :
    Submartingale X 𝓕 P ↔ ∀ᵐ ω ∂P, Monotone fun n ↦ A n ω := by
  exact Kallenberg.Internal.Martingale.submartingale_iff_ae_monotone hXad hint hM hA hA0 hX

/-- [kallenberg2021], Lemma 9.11 (i): an integrable convex function of a martingale in `ℝᵈ` is a
sub-martingale. As in the book, a martingale in `ℝᵈ` is a process whose coordinates are martingales;
the index set is arbitrary. -/
theorem submartingale_convexOn_comp {ι : Type*} [Preorder ι] {𝓕 : Filtration ι m} {d : ℕ}
    {M : ι → Ω → EuclideanSpace ℝ (Fin d)} (hM : ∀ k, Martingale (fun t ω ↦ M t ω k) 𝓕 P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hint : ∀ t, Integrable (fun ω ↦ f (M t ω)) P) :
    Submartingale (fun t ω ↦ f (M t ω)) 𝓕 P := by
  exact Kallenberg.Internal.Martingale.submartingale_convexOn_comp hM hf hint

/-- [kallenberg2021], Lemma 9.11 (ii): an integrable non-decreasing convex function of a real
sub-martingale is a sub-martingale. -/
theorem submartingale_monotone_convexOn_comp {ι : Type*} [Preorder ι] {𝓕 : Filtration ι m}
    {M : ι → Ω → ℝ} (hM : Submartingale M 𝓕 P) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hmono : Monotone f) (hint : ∀ t, Integrable (fun ω ↦ f (M t ω)) P) :
    Submartingale (fun t ω ↦ f (M t ω)) 𝓕 P := by
  exact Kallenberg.Internal.Martingale.submartingale_monotone_convexOn_comp hM hf hmono hint

end Decomposition

/-! ### 9.12 to 9.15: optional sampling and its consequences -/

section Sampling

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] {𝓕 : Filtration ι m}

/-- [kallenberg2021], Theorem 9.12 (Doob): for a martingale indexed by a countable set and optional
times `σ`, `τ` with `τ` bounded almost surely, `M_τ` is integrable and `M_{σ ∧ τ} = E(M_τ | 𝓕_σ)`
a.s. -/
theorem stoppedValue_min_ae_eq_condExp [Countable ι] [Nonempty ι] {M : ι → Ω → ℝ}
    (hM : Martingale M 𝓕 P) {σ τ : Ω → WithTop ι} (hσ : IsStoppingTime 𝓕 σ)
    (hτ : IsStoppingTime 𝓕 τ) (hbdd : IsAEBoundedTime P τ) :
    Integrable (stoppedValue M τ) P ∧
      stoppedValue M (fun ω ↦ min (σ ω) (τ ω)) =ᵐ[P] P[stoppedValue M τ | hσ.ambientSpace] := by
  exact Kallenberg.Internal.Martingale.stoppedValue_min_ae_eq_condExp hM hσ hτ hbdd

/-- [kallenberg2021], Corollary 9.13: the time change of a martingale by an ordered family of
bounded optional times, each with countably many values, is a martingale for `𝓖 s = 𝓕_{τ s}`. -/
theorem martingale_timeChange {κ : Type*} [Preorder κ] [Nonempty ι] {M : ι → Ω → ℝ}
    (hM : Martingale M 𝓕 P) {τ : κ → Ω → WithTop ι} (hτ : ∀ s, IsStoppingTime 𝓕 (τ s))
    (hmono : ∀ ω, Monotone fun s ↦ τ s ω) (hbdd : ∀ s, IsAEBoundedTime P (τ s))
    (hcount : ∀ s, (Set.range (τ s)).Countable) :
    Martingale (fun s ↦ stoppedValue M (τ s)) (𝓕.timeChange τ hτ hmono) P := by
  exact Kallenberg.Internal.Martingale.martingale_timeChange hM hτ hmono hbdd hcount

/-- [kallenberg2021], Corollary 9.14: for an integrable adapted process `M`, equivalent are: `M` is
a martingale; `E M_σ = E M_τ`, with `M_σ` and `M_τ` integrable, for all bounded optional times in
the index set with countably many values; the same equality for times with at most two values, for
which boundedness and integrability are automatic. -/
theorem martingale_tfae_integral_eq {M : ι → Ω → ℝ} (hM : StronglyAdapted 𝓕 M)
    (hint : ∀ t, Integrable (M t) P) :
    List.TFAE [
      Martingale M 𝓕 P,
      ∀ σ τ : Ω → ι, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ι)) →
        IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ι)) →
        IsAEBoundedTime P (fun ω ↦ (σ ω : WithTop ι)) →
        IsAEBoundedTime P (fun ω ↦ (τ ω : WithTop ι)) →
        (Set.range σ).Countable → (Set.range τ).Countable →
        Integrable (fun ω ↦ M (σ ω) ω) P ∧ Integrable (fun ω ↦ M (τ ω) ω) P ∧
          ∫ ω, M (σ ω) ω ∂P = ∫ ω, M (τ ω) ω ∂P,
      ∀ σ τ : Ω → ι, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ι)) →
        IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ι)) →
        (Set.range σ).encard ≤ 2 → (Set.range τ).encard ≤ 2 →
        ∫ ω, M (σ ω) ω ∂P = ∫ ω, M (τ ω) ω ∂P] := by
  exact Kallenberg.Internal.Martingale.martingale_tfae_integral_eq hM hint

/-- [kallenberg2021], Corollary 9.15: if `τ` is an optional time with countably many values and `η`
is bounded and `𝓕_τ`-measurable, then `η (M t - M (t ∧ τ))` is a martingale. -/
theorem martingale_mul_sub_stoppedProcess [Nonempty ι] {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) (hcount : (Set.range τ).Countable) {η : Ω → ℝ}
    (hη : Measurable[hτ.ambientSpace] η) {C : ℝ} (hC : ∀ᵐ ω ∂P, |η ω| ≤ C) :
    Martingale (fun t ω ↦ η ω * (M t ω - stoppedProcess M τ t ω)) 𝓕 P := by
  exact Kallenberg.Internal.Martingale.martingale_mul_sub_stoppedProcess hM hτ hcount hη hC

/-- [kallenberg2021], after Corollary 9.15, optional stopping: a martingale stopped at an optional
time with countably many values is a martingale. -/
theorem martingale_stoppedProcess [Nonempty ι] {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) (hcount : (Set.range τ).Countable) :
    Martingale (stoppedProcess M τ) 𝓕 P := by
  exact Kallenberg.Internal.Martingale.martingale_stoppedProcess hM hτ hcount

/-- [kallenberg2021], after Corollary 9.15: the elementary stochastic integral
`∑ k, η k (X t - X (t ∧ τ k))` with respect to a martingale is a martingale, for optional times
`τ k` with countably many values and `𝓕_(τ k)`-measurable coefficients `η k` with a common bound. -/
theorem martingale_sum_mul_sub_stoppedProcess [Nonempty ι] {X : ι → Ω → ℝ} (hX : Martingale X 𝓕 P)
    {n : ℕ} {τ : Fin n → Ω → WithTop ι} (hτ : ∀ k, IsStoppingTime 𝓕 (τ k))
    (hcount : ∀ k, (Set.range (τ k)).Countable) {η : Fin n → Ω → ℝ}
    (hη : ∀ k, Measurable[(hτ k).ambientSpace] (η k)) {C : ℝ} (hC : ∀ k, ∀ᵐ ω ∂P, |η k ω| ≤ C) :
    Martingale (fun t ω ↦ ∑ k, η k ω * (X t ω - stoppedProcess X (τ k) t ω)) 𝓕 P := by
  exact Kallenberg.Internal.Martingale.martingale_sum_mul_sub_stoppedProcess hX hτ hcount hη hC

/-- [kallenberg2021], after Corollary 9.15, for sub-martingales: the elementary stochastic integral
of a non-negative predictable step process `∑ k, η k 1{t > τ k}`, with `τ 0 ≤ τ 1 ≤ ⋯` optional
times with countably many values and coefficients with a common bound, is a sub-martingale. The
index set is assumed to have a first element. -/
theorem submartingale_sum_mul_sub_stoppedProcess [OrderBot ι] {X : ι → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) {n : ℕ} {τ : Fin n → Ω → WithTop ι}
    (hτ : ∀ k, IsStoppingTime 𝓕 (τ k)) (hmono : ∀ ω, Monotone fun k ↦ τ k ω)
    (hcount : ∀ k, (Set.range (τ k)).Countable) {η : Fin n → Ω → ℝ}
    (hη : ∀ k, Measurable[(hτ k).ambientSpace] (η k)) {C : ℝ} (hC : ∀ k, ∀ᵐ ω ∂P, |η k ω| ≤ C)
    (hV : ∀ (t : ι) (ω : Ω), 0 ≤ ∑ k, {ω | τ k ω < t}.indicator (η k) ω) :
    Submartingale (fun t ω ↦ ∑ k, η k ω * (X t ω - stoppedProcess X (τ k) t ω)) 𝓕 P := by
  exact Kallenberg.Internal.Martingale.submartingale_sum_mul_sub_stoppedProcess hX hτ hmono hcount hη hC hV

/-- [kallenberg2021], after Corollary 9.15, in discrete time: for a bounded predictable sequence
`V`, the sums `∑_{1 ≤ k ≤ n} V k (X k - X (k - 1))` form a martingale if `X` is one, and a
sub-martingale if `X` is one and `V ≥ 0`. -/
theorem martingale_and_submartingale_sum_mul_sub {𝓕 : Filtration ℕ m} {X V : ℕ → Ω → ℝ}
    (hV : IsStronglyPredictable 𝓕 V) {C : ℝ} (hC : ∀ n, ∀ᵐ ω ∂P, |V n ω| ≤ C) :
    (Martingale X 𝓕 P →
      Martingale (fun n ω ↦ ∑ k ∈ Finset.range n, V (k + 1) ω * (X (k + 1) ω - X k ω)) 𝓕 P) ∧
    (Submartingale X 𝓕 P → (∀ n, ∀ᵐ ω ∂P, 0 ≤ V n ω) →
      Submartingale (fun n ω ↦ ∑ k ∈ Finset.range n, V (k + 1) ω * (X (k + 1) ω - X k ω)) 𝓕 P) := by
  exact Kallenberg.Internal.Martingale.martingale_and_submartingale_sum_mul_sub hV hC

end Sampling

/-! ### 9.16 and 9.17: maximum and norm inequalities -/

section Inequalities

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] [Countable ι] {𝓕 : Filtration ι m}

/-- [kallenberg2021], Theorem 9.16 (i) (Bernstein, Lévy): for a sub-martingale indexed by a
countable set, `r P{sup_{t ≤ u} X t ≥ r} ≤ E(X u ; sup_{t ≤ u} X t ≥ r) ≤ E (X u)⁺`. The supremum is
taken in `EReal`. The book takes `r ≥ 0`; every real `r` is allowed. -/
theorem mul_measureReal_iSup_ge_le {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) (r : ℝ) (u : ι) :
    r * P.real {ω | (r : EReal) ≤ ⨆ t ≤ u, (X t ω : EReal)} ≤
        ∫ ω in {ω | (r : EReal) ≤ ⨆ t ≤ u, (X t ω : EReal)}, X u ω ∂P ∧
      ∫ ω in {ω | (r : EReal) ≤ ⨆ t ≤ u, (X t ω : EReal)}, X u ω ∂P ≤ ∫ ω, max (X u ω) 0 ∂P := by
  exact Kallenberg.Internal.Martingale.mul_measureReal_iSup_ge_le hX r u

/-- [kallenberg2021], Theorem 9.16 (ii) (Bernstein, Lévy): for a sub-martingale indexed by a
countable set, `r P{sup_t |X t| ≥ r} ≤ 3 sup_t E|X t|`, in `[0, ∞]`. -/
theorem mul_measure_iSup_enorm_ge_le {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) (r : ℝ≥0) :
    (r : ℝ≥0∞) * P {ω | (r : ℝ≥0∞) ≤ ⨆ t, ‖X t ω‖ₑ} ≤ 3 * ⨆ t, ∫⁻ ω, ‖X t ω‖ₑ ∂P := by
  exact Kallenberg.Internal.Martingale.mul_measure_iSup_enorm_ge_le hX r

/-- [kallenberg2021], Theorem 9.17 (Doob): for a martingale indexed by a countable set and conjugate
exponents `p, q > 1`, `‖sup_{s ≤ t} |M s|‖_p ≤ q ‖M t‖_p`. Both sides may be infinite. -/
theorem eLpNorm_iSup_enorm_le {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P) {p q : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) (t : ι) :
    eLpNorm (fun ω ↦ ⨆ s ≤ t, ‖M s ω‖ₑ) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal q * eLpNorm (M t) (ENNReal.ofReal p) P := by
  exact Kallenberg.Internal.Martingale.eLpNorm_iSup_enorm_le hM hp hq hpq t

end Inequalities

end Kallenberg

