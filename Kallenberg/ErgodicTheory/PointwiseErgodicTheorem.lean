/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.Definitions
public import Kallenberg.Internal.ErgodicTheory.MaximalErgodicInequality
public import Kallenberg.Internal.ErgodicTheory.BirkhoffPointwiseConvergence
public import Kallenberg.Internal.ErgodicTheory.BirkhoffLpConvergence
public import Kallenberg.Internal.ErgodicTheory.VaryingFunctionErgodicTheorem
public import Kallenberg.Internal.ErgodicTheory.FlowErgodicAverages
public import Kallenberg.Internal.ErgodicTheory.FlowAverageLpConvergence

/-! # Pointwise ergodic theorems

[kallenberg2021], 25.6 to 25.9. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 25.6 to 25.8: the ergodic theorem in discrete time -/

section Discrete

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], Theorem 25.6 (Birkhoff), almost sure convergence for `f ≥ 0`: if `T` preserves
the law of `ξ`, then `n⁻¹ ∑_{k < n} f(T^k ξ) → E(f(ξ) | 𝓘_ξ)` almost surely, for every measurable
`f` with values in `[0, ∞]`. The limit may be infinite. -/
theorem ae_tendsto_inv_mul_sum_condLExp_invariants [IsProbabilityMeasure P] {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S}
    (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] (ξ ω))) atTop
      (𝓝 (P⁻[fun ω ↦ f (ξ ω) | (MeasurableSpace.invariants T).comap ξ] ω)) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_inv_mul_sum_condLExp_invariants hξ hT hf

/-- [kallenberg2021], Theorem 25.6 (Birkhoff), almost sure convergence for an integrable real
function `f`, of any sign. -/
theorem ae_tendsto_inv_mul_sum_condExp_invariants [IsProbabilityMeasure P] {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S}
    (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) {f : S → ℝ} (hf : Integrable f (P.map ξ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] (ξ ω))) atTop
      (𝓝 (P[fun ω ↦ f (ξ ω) | (MeasurableSpace.invariants T).comap ξ] ω)) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_inv_mul_sum_condExp_invariants hξ hT hf

/-- [kallenberg2021], Theorem 25.6 (Birkhoff), convergence in `L^p`: if `f` is in `L^p` for the law
of `ξ`, with `1 ≤ p < ∞`, then the averages converge in `L^p`. The function `f` is real, of any
sign. -/
theorem tendsto_eLpNorm_inv_mul_sum_sub_condExp_invariants [IsProbabilityMeasure P] {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S}
    (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : S → ℝ} (hf : MemLp f p (P.map ξ)) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] (ξ ω)) -
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.invariants T).comap ξ] ω) p P) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.tendsto_eLpNorm_inv_mul_sum_sub_condExp_invariants hξ hT hp hp' hf

/-- [kallenberg2021], Lemma 25.7 (Hopf), the maximal ergodic lemma: for a stationary sequence of
integrable variables, `E(ξ_1 ; sup_{n ≥ 1} S_n > 0) ≥ 0`. The book's `ξ_1` is `ξ 0`, the book's
`S_{n+1}` is the sum in the statement, and the supremum is taken in `(-∞, ∞]`. -/
theorem setIntegral_iSup_sum_pos_nonneg {ξ : ℕ → Ω → ℝ} (hξ : IsStationaryProcess ξ P) (hint : Integrable (ξ 0) P) :
    0 ≤ ∫ ω in {ω | (0 : EReal) < ⨆ n : ℕ, ((∑ k ∈ Finset.range (n + 1), ξ k ω : ℝ) : EReal)}, ξ 0 ω ∂P := by
  exact Kallenberg.Internal.ErgodicTheory.setIntegral_iSup_sum_pos_nonneg hξ hint

/-- [kallenberg2021], Corollary 25.8 (i) (Maker): let `f_{m,k} → f` almost everywhere for the law of
`ξ`, as `m, k → ∞` independently, and let `sup_{m,k} |f_{m,k}|` be integrable. Then
`n⁻¹ ∑_{k < n} f_{m,k}(T^k ξ) → E(f(ξ) | 𝓘_ξ)` almost surely, as `m, n → ∞` independently. The limit
`f` is almost everywhere equal to a measurable function, so its measurability is not a hypothesis.
-/
theorem ae_tendsto_inv_mul_sum_varying_condExp_invariants [IsProbabilityMeasure P] {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S}
    (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) {f : S → ℝ} {F : ℕ → ℕ → S → ℝ}
    (hF : ∀ m k, Measurable (F m k)) (hlim : ∀ᵐ s ∂P.map ξ, Tendsto (fun q : ℕ × ℕ ↦ F q.1 q.2 s) (atTop ×ˢ atTop) (𝓝 (f s)))
    (hsup : (∫⁻ s, (⨆ (m : ℕ) (k : ℕ), ‖F m k s‖ₑ) ∂P.map ξ) < ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun q : ℕ × ℕ ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, F q.1 k (T^[k] (ξ ω))) (atTop ×ˢ atTop)
      (𝓝 (P[fun ω ↦ f (ξ ω) | (MeasurableSpace.invariants T).comap ξ] ω)) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_inv_mul_sum_varying_condExp_invariants hξ hT hF hlim hsup

/-- [kallenberg2021], Corollary 25.8 (ii): let `f_{m,k} → f` in `L^p`, `1 ≤ p < ∞`, as `m, k → ∞`
independently, and let `sup_m ‖f_{m,k}‖_p < ∞` for every fixed `k`. Then the averages of part (i)
converge in `L^p`, as `m, n → ∞` independently. Without the second hypothesis the averages need not
converge, see `exists_tendsto_eLpNorm_not_tendsto_eLpNorm_average`. -/
theorem tendsto_eLpNorm_inv_mul_sum_varying_sub_condExp_invariants [IsProbabilityMeasure P] {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S}
    (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : S → ℝ} (hf : Measurable f)
    {F : ℕ → ℕ → S → ℝ} (hF : ∀ m k, Measurable (F m k))
    (hlim : Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 q.2 - f) p (P.map ξ)) (atTop ×ˢ atTop) (𝓝 0))
    (hbdd : ∀ k, (⨆ m, eLpNorm (F m k) p (P.map ξ)) < ∞) :
    Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (fun ω ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, F q.1 k (T^[k] (ξ ω)) -
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.invariants T).comap ξ] ω) p P) (atTop ×ˢ atTop) (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.tendsto_eLpNorm_inv_mul_sum_varying_sub_condExp_invariants hξ hT hp hp' hf hF hlim hbdd

end Discrete

/-! ### 25.9: the ergodic theorem in continuous time -/

section Continuous

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S] {ξ : Ω → S}
  {T : ℝ≥0 → S → S}

/-- [kallenberg2021], Corollary 25.9, almost sure convergence for `f ≥ 0`: if every map of a
measurable flow `(T_s)_{s ≥ 0}` preserves the law of `ξ`, then
`t⁻¹ ∫_0^t f(T_s ξ) ds → E(f(ξ) | 𝓘_ξ)` almost surely, as `t → ∞` through the real numbers, for
every measurable `f` with values in `[0, ∞]`. The σ-field `𝓘` consists of the measurable sets that
are invariant under every `T_s`. -/
theorem ae_tendsto_inv_mul_setLIntegral_condLExp_jointInvariants (hξ : Measurable ξ) (hT : IsMeasurableFlow T)
    (hTξ : ∀ t, MeasurePreserving (T t) (P.map ξ) (P.map ξ)) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 t, f (T s (ξ ω)) ∂lebesgueNNReal) atTop
      (𝓝 (P⁻[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω)) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_inv_mul_setLIntegral_condLExp_jointInvariants hξ hT hTξ hf

/-- [kallenberg2021], Corollary 25.9, almost sure convergence for an integrable real function `f`,
of any sign. Almost surely, the integral over `(0, t]` exists for every `t`. -/
theorem ae_integrableOn_and_tendsto_inv_mul_setIntegral_condExp_jointInvariants (hξ : Measurable ξ) (hT : IsMeasurableFlow T)
    (hTξ : ∀ t, MeasurePreserving (T t) (P.map ξ) (P.map ξ)) {f : S → ℝ} (hf : Integrable f (P.map ξ)) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntegrableOn (fun s ↦ f (T s (ξ ω))) (Set.Ioc 0 t) lebesgueNNReal) ∧
      Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s (ξ ω)) ∂lebesgueNNReal) atTop
        (𝓝 (P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω)) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_integrableOn_and_tendsto_inv_mul_setIntegral_condExp_jointInvariants hξ hT hTξ hf

/-- [kallenberg2021], Corollary 25.9, convergence in `L^p`: if `f` is in `L^p` for the law of `ξ`,
with `1 ≤ p < ∞`, then the averages converge in `L^p`. The function `f` is real, of any sign. -/
theorem tendsto_eLpNorm_inv_mul_setIntegral_sub_condExp_jointInvariants (hξ : Measurable ξ) (hT : IsMeasurableFlow T)
    (hTξ : ∀ t, MeasurePreserving (T t) (P.map ξ) (P.map ξ)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : S → ℝ}
    (hf : MemLp f p (P.map ξ)) :
    Tendsto (fun t : ℝ≥0 ↦ eLpNorm (fun ω ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s (ξ ω)) ∂lebesgueNNReal -
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω) p P) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.tendsto_eLpNorm_inv_mul_setIntegral_sub_condExp_jointInvariants hξ hT hTξ hp hp' hf

end Continuous

end Kallenberg

