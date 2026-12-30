/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.RogersShephardInequality
public import Kallenberg.Internal.ErgodicTheory.ConvexBoundaryNeighborhoods
public import Kallenberg.Internal.ErgodicTheory.DisjointConvexTranslations
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureMaximalInequality
public import Kallenberg.Internal.ErgodicTheory.WienerAlmostSureConvergence
public import Kallenberg.Internal.ErgodicTheory.WienerNonnegativeConvergence
public import Kallenberg.Internal.ErgodicTheory.WienerLpConvergence
public import Kallenberg.Internal.ErgodicTheory.ProcessFlowMeanErgodic
public import Kallenberg.Internal.ErgodicTheory.PathInvariantMeanCounterexample

/-! # Ergodic averages over convex sets

[kallenberg2021], 25.14 to 25.16, 25.18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg

/-! ### A6.5 and 25.15: volumes of convex sets, space filling -/

section Convex

variable {d : ℕ}

/-- [kallenberg2021], Lemma A6.5 (i) (Rogers and Shephard): `λ^d(B - B) ≤ (2d choose d) λ^d B` for a
convex set `B` in `ℝ^d`. The set can be empty or unbounded, and it need not be a Borel set. -/
theorem volume_sub_self_le_choose_mul_of_convex {B : Set (EuclideanSpace ℝ (Fin d))} (hB : Convex ℝ B) :
    volume (B - B) ≤ (2 * d).choose d * volume B := by
  exact Kallenberg.Internal.ErgodicTheory.volume_sub_self_le_choose_mul_of_convex hB

/-- [kallenberg2021], Lemma A6.5 (ii): `λ^d(∂_ε B) ≤ 2 ((1 + ε / r)^d - 1) λ^d B`, for a convex set
`B` that contains an open ball of radius `r > 0`. The book takes for `r` the largest such radius,
which gives the best bound. Here `∂_ε B` is the set of the points at distance at most `ε` from the
boundary of `B`; it contains the open `ε`-neighborhood. If `B` has no interior point then the book's
`ε / r` has no meaning. -/
theorem volume_cthickening_frontier_le_of_convex {B : Set (EuclideanSpace ℝ (Fin d))} (hB : Convex ℝ B) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin d)} (hx : Metric.ball x r ⊆ B) :
    volume (Metric.cthickening ε (frontier B)) ≤ ENNReal.ofReal (2 * ((1 + ε / r) ^ d - 1)) * volume B := by
  exact Kallenberg.Internal.ErgodicTheory.volume_cthickening_frontier_le_of_convex hB hr hε hx

/-- [kallenberg2021], Lemma 25.15: let `B_0 ⊆ ⋯ ⊆ B_m` be bounded convex sets in `ℝ^d` with
`λ^d B_0 > 0`, let `K` be bounded, and let `h` map `K` to the indices. Then there is a finite set
`M ⊆ K` such that the sets `B_{h(x)} + x`, for `x ∈ M`, are disjoint, and
`λ^d K ≤ (2d choose d) ∑_{x ∈ M} λ^d B_{h(x)}`. The book has `m` sets, numbered from `1`, and
assumes that they and `K` are Borel sets, which is not needed. The values of `h` outside `K` play no
role. -/
theorem exists_finset_pairwiseDisjoint_volume_le_choose_mul_sum {m : ℕ} {B : Fin (m + 1) → Set (EuclideanSpace ℝ (Fin d))}
    (hmono : Monotone B) (hconv : ∀ i, Convex ℝ (B i)) (hbdd : ∀ i, Bornology.IsBounded (B i)) (h0 : 0 < volume (B 0))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Bornology.IsBounded K) (h : EuclideanSpace ℝ (Fin d) → Fin (m + 1)) :
    ∃ M : Finset (EuclideanSpace ℝ (Fin d)), (M : Set (EuclideanSpace ℝ (Fin d))) ⊆ K ∧
      (M : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x ↦ x +ᵥ B (h x)) ∧
        volume K ≤ (2 * d).choose d * ∑ x ∈ M, volume (B (h x)) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_finset_pairwiseDisjoint_volume_le_choose_mul_sum hmono hconv hbdd h0 hK h

end Convex

/-! ### 25.14 and 25.16: averages over increasing convex sets -/

section ConvexAverages

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Lemma 25.16: let `ξ` be a stationary random measure on `ℝ^d` with intensity
`m`, that is `E ξ = m λ^d`, and let `B_0 ⊆ B_1 ⊆ …` be bounded convex Borel sets with `λ^d B_0 > 0`.
Then `r P {sup_k ξ B_k / λ^d B_k > r} ≤ m (2d choose d)` for every `r`. The intensity can be
infinite. It always exists, see `bind_eq_smul_volume_of_isStationaryRandomMeasure`. The book's `B_k`
is `B (k - 1)`. -/
theorem mul_measure_lt_iSup_div_volume_le {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hξ : IsStationaryRandomMeasure ξ P) {c : ℝ≥0∞}
    (hc : P.bind ξ = c • volume) {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hmono : Monotone B) (hconv : ∀ k, Convex ℝ (B k))
    (hmeas : ∀ k, MeasurableSet (B k)) (hbdd : ∀ k, Bornology.IsBounded (B k)) (h0 : 0 < volume (B 0)) (r : ℝ≥0∞) :
    r * P {ω | r < ⨆ k, ξ ω (B k) / volume (B k)} ≤ c * (2 * d).choose d := by
  exact Kallenberg.Internal.ErgodicTheory.mul_measure_lt_iSup_div_volume_le hξ hc hmono hconv hmeas hbdd h0 r

variable {S : Type*} [MeasurableSpace S] {ξ : Ω → S} {T : EuclideanSpace ℝ (Fin d) → S → S} {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 25.14 (Wiener), almost sure convergence for `f ≥ 0`: let the maps of a
measurable flow `(T_s)`, `s ∈ ℝ^d`, preserve the law of `ξ`, and let `B_0 ⊆ B_1 ⊆ …` be bounded
convex Borel sets whose inner radius tends to infinity. Then
`(λ^d B_n)⁻¹ ∫_{B_n} f(T_s ξ) ds → E(f(ξ) | 𝓘_ξ)` almost surely, for every measurable `f` with
values in `[0, ∞]`. The limit may be infinite. The volume of `B_n` is positive when `n` is large. -/
theorem ae_tendsto_inv_volume_mul_setLIntegral_condLExp_jointInvariants (hξ : Measurable ξ) (hT : IsMeasurableFlow T)
    (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ)) (hB : IsConvexAveragingSequence B) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, f (T s (ξ ω))) atTop
      (𝓝 (P⁻[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω)) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_tendsto_inv_volume_mul_setLIntegral_condLExp_jointInvariants hξ hT hTξ hB hf

/-- [kallenberg2021], Theorem 25.14 (Wiener), almost sure convergence for an integrable real
function `f`, of any sign, as in the first part of the proof. Almost surely, the integral over `B_n`
exists for every `n`. -/
theorem ae_integrableOn_and_tendsto_inv_volume_mul_setIntegral_condExp_jointInvariants (hξ : Measurable ξ) (hT : IsMeasurableFlow T)
    (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ)) (hB : IsConvexAveragingSequence B) {f : S → ℝ}
    (hf : Integrable f (P.map ξ)) :
    ∀ᵐ ω ∂P, (∀ n, IntegrableOn (fun s ↦ f (T s (ξ ω))) (B n)) ∧
      Tendsto (fun n ↦ (volume.real (B n))⁻¹ * ∫ s in B n, f (T s (ξ ω))) atTop
        (𝓝 (P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω)) := by
  exact Kallenberg.Internal.ErgodicTheory.ae_integrableOn_and_tendsto_inv_volume_mul_setIntegral_condExp_jointInvariants hξ hT hTξ hB hf

/-- [kallenberg2021], Theorem 25.14 (Wiener), convergence in `L^p`: if `f` is in `L^p` for the law
of `ξ`, with `1 ≤ p < ∞`, then the averages converge in `L^p`. The function `f` is real, of any
sign. -/
theorem tendsto_eLpNorm_inv_volume_mul_setIntegral_sub_condExp_jointInvariants (hξ : Measurable ξ) (hT : IsMeasurableFlow T)
    (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ)) (hB : IsConvexAveragingSequence B) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {f : S → ℝ} (hf : MemLp f p (P.map ξ)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ (volume.real (B n))⁻¹ * (∫ s in B n, f (T s (ξ ω))) -
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω) p P) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.tendsto_eLpNorm_inv_volume_mul_setIntegral_sub_condExp_jointInvariants hξ hT hTξ hB hp hp' hf

end ConvexAverages

/-! ### 25.18: the mean ergodic theorem -/

section MeanErgodic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- [kallenberg2021], Corollary 25.18, for processes: let `X` be a stationary, jointly measurable
real process on `ℝ^d` with `X_0` in `L^p`, `1 ≤ p < ∞`, and let the probability measures `μ_n` be
asymptotically invariant. Then `∫ X_s μ_n(ds) → E(X_t | 𝓘_X)` in `L^p`, for every `t`. Here `𝓘_X` is
given by the sets of paths that are invariant up to null events, `processInvariants`. With exactly
invariant sets of paths the statement can fail, see
`exists_isStationaryProcess_not_tendsto_condExp_jointInvariants`. -/
theorem tendsto_eLpNorm_integral_sub_condExp_processInvariants {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hX : Measurable fun q : EuclideanSpace ℝ (Fin d) × Ω ↦ X q.1 q.2) (hst : IsStationaryProcess X P) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hXp : MemLp (X 0) p P) (hμ : Measure.IsAsymptoticallyInvariant μ atTop) (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∫ s, X s ω ∂μ n - P[X t | processInvariants X P] ω) p P) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.tendsto_eLpNorm_integral_sub_condExp_processInvariants hX hst hp hp' hXp hμ t

/-- [kallenberg2021], Corollary 25.18, for a measurable flow `(T_s)`, `s ∈ ℝ^d`, that preserves the
law of `ξ`, and `X_s = f(T_s ξ)`: then `∫ X_s μ_n(ds) → E(f(ξ) | 𝓘_ξ)` in `L^p`, with the exactly
invariant σ-field of the flow. This applies to processes with paths in a space where the shift is
jointly measurable, see `isMeasurableFlow_shift`. -/
theorem tendsto_eLpNorm_integral_flow_sub_condExp_jointInvariants {S : Type*} [MeasurableSpace S] {ξ : Ω → S} (hξ : Measurable ξ)
    {T : EuclideanSpace ℝ (Fin d) → S → S} (hT : IsMeasurableFlow T) (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : S → ℝ} (hf : MemLp f p (P.map ξ)) (hμ : Measure.IsAsymptoticallyInvariant μ atTop) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∫ s, f (T s (ξ ω)) ∂μ n -
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω) p P) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.tendsto_eLpNorm_integral_flow_sub_condExp_jointInvariants hξ hT hTξ hp hp' hf hμ

/-- [kallenberg2021], Corollary 25.18 does not hold if `𝓘_X` is given by the exactly invariant sets
in the space of all paths. Let `X_s = ζ` for all `s ∈ ℝ`, where `ζ` is `0` or `1` with probability
`1/2`. The averages are `ζ`, but the exactly invariant σ-field is trivial and the conditional
expectation is `1/2`. -/
theorem exists_isStationaryProcess_not_tendsto_condExp_jointInvariants :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : EuclideanSpace ℝ (Fin 1) → Ω → ℝ) (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure P ∧ (Measurable fun q : EuclideanSpace ℝ (Fin 1) × Ω ↦ X q.1 q.2) ∧ IsStationaryProcess X P ∧
        MemLp (X 0) 1 P ∧ (∀ n, IsProbabilityMeasure (μ n)) ∧ Measure.IsAsymptoticallyInvariant μ atTop ∧
          ¬ Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∫ s, X s ω ∂μ n -
            P[X 0 | (MeasurableSpace.jointInvariants fun s : EuclideanSpace ℝ (Fin 1) ↦ shiftPath (S := ℝ) s).comap fun ω s ↦ X s ω] ω)
              1 P) atTop (𝓝 0) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_isStationaryProcess_not_tendsto_condExp_jointInvariants

end MeanErgodic

end Kallenberg

