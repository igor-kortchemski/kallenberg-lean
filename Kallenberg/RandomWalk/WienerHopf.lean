/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.WienerHopfDefinitions
public import Kallenberg.Internal.Renewal.LadderLaws
public import Kallenberg.Internal.Renewal.WienerHopf
public import Kallenberg.Internal.Renewal.Baxter
public import Kallenberg.Internal.Renewal.DivergenceCriteria

/-! # The Wiener–Hopf factorization and ladder transforms

[kallenberg2021], 12.16 to 12.18.

The factorization is stated twice: with sums of measures, without subtraction, and with signed
measures. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S]

/-- Check of `ladderLaw`: the mass of `B` is the probability that the first ladder time `T` is
finite and that the pair `(T, X_T)` is in `B`. -/
theorem ladderLaw_apply {r : S → S → Prop} (hr : MeasurableSet {p : S × S | r p.1 p.2}) {X : ℕ → Ω → S}
    (hX : ∀ n, AEMeasurable (X n) P) {B : Set (ℕ × S)} (hB : MeasurableSet B) :
    ladderLaw r X P B = P {ω | ladderTime r (fun k ↦ X k ω) 1 < ⊤ ∧
      ((ladderTime r (fun k ↦ X k ω) 1).toNat, X (ladderTime r (fun k ↦ X k ω) 1).toNat ω) ∈ B} := by
  exact Kallenberg.Internal.Renewal.ladderLaw_apply hr hX hB

/-- [kallenberg2021], before Theorem 12.16: the measures `χ_n^±` and `ψ_n^±`. The part of the law at
time `n` gives to `B` the probability that the first ladder time is `n` and that `X n ∈ B`. -/
theorem ladderLaw_singleton_prod {r : S → S → Prop} (hr : MeasurableSet {p : S × S | r p.1 p.2}) {X : ℕ → Ω → S}
    (hX : ∀ n, AEMeasurable (X n) P) (n : ℕ) {B : Set S} (hB : MeasurableSet B) :
    ladderLaw r X P ({n} ×ˢ B) = P {ω | ladderTime r (fun k ↦ X k ω) 1 = n ∧ X n ω ∈ B} := by
  exact Kallenberg.Internal.Renewal.ladderLaw_singleton_prod hr hX n hB

/-- Check of `ladderLaw`: its total mass is the probability that the first ladder time is finite. -/
theorem ladderLaw_univ {r : S → S → Prop} (hr : MeasurableSet {p : S × S | r p.1 p.2}) {X : ℕ → Ω → S}
    (hX : ∀ n, AEMeasurable (X n) P) :
    ladderLaw r X P Set.univ = P {ω | ladderTime r (fun k ↦ X k ω) 1 < ⊤} := by
  exact Kallenberg.Internal.Renewal.ladderLaw_univ hr hX

/-- Check of `firstZeroAfterPosLaw`: its mass at `n`. -/
theorem firstZeroAfterPosLaw_singleton (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    firstZeroAfterPosLaw X P {n} = P {ω | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω = 0} := by
  exact Kallenberg.Internal.Renewal.firstZeroAfterPosLaw_singleton X P n

/-- Check of `SignedMeasure.conv`: the product in the definition exists, so its value is not a
default value. -/
theorem hasProd_signedMeasure {M : Type*} [MeasurableSpace M] (μ ν : SignedMeasure M) :
    VectorMeasure.HasProd μ ν (ContinuousLinearMap.mul ℝ ℝ) := by
  exact Kallenberg.Internal.Renewal.hasProd_signedMeasure μ ν

/-- Check of `SignedMeasure.conv`: for finite measures it is the usual convolution. -/
theorem toSignedMeasure_conv {M : Type*} [AddMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M] (μ ν : Measure M)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    SignedMeasure.conv μ.toSignedMeasure ν.toSignedMeasure = (μ ∗ ν).toSignedMeasure := by
  exact Kallenberg.Internal.Renewal.toSignedMeasure_conv μ ν

/-- Check of `SignedMeasure.conv`: it is compatible with differences on both sides. -/
theorem signedMeasure_sub_conv_and_conv_sub {M : Type*} [AddMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M]
    (μ ν ρ : SignedMeasure M) :
    SignedMeasure.conv (μ - ν) ρ = SignedMeasure.conv μ ρ - SignedMeasure.conv ν ρ ∧
      SignedMeasure.conv ρ (μ - ν) = SignedMeasure.conv ρ μ - SignedMeasure.conv ρ ν := by
  exact Kallenberg.Internal.Renewal.signedMeasure_sub_conv_and_conv_sub μ ν ρ

/-- Check of the exponential used in 12.18: for `x` in `[0, ∞]`, `EReal.exp (-x)` is `e^{-x}`, with
the value `0` at `x = ∞`. -/
theorem ereal_exp_neg_coe (x : ℝ≥0∞) :
    EReal.exp (-(x : EReal)) = if x = ∞ then 0 else ENNReal.ofReal (Real.exp (-x.toReal)) := by
  exact Kallenberg.Internal.Renewal.ereal_exp_neg_coe x

end Checks

/-! ### 12.16: Wiener–Hopf factorization -/

section WienerHopf

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], before Theorem 12.16: the two expressions of `χ⁰`. For `n ≥ 1`, the
probability that `X_1, …, X_{n-1}` are positive and `X_n = 0` is the probability that they are
negative and `X_n = 0`. For `n = 1` both are `P(X_1 = 0)`. -/
theorem firstZeroAfterPosLaw_singleton_eq (hX : IsRandomWalk X P) {n : ℕ} (hn : 0 < n) :
    firstZeroAfterPosLaw X P {n} = P {ω | (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω = 0} ∧
      firstZeroAfterPosLaw X P {n} = P {ω | (∀ k, 0 < k → k < n → X k ω < 0) ∧ X n ω = 0} := by
  exact Kallenberg.Internal.Renewal.firstZeroAfterPosLaw_singleton_eq hX hn

/-- [kallenberg2021], proof of Theorem 12.16 (ii): the parts of `ψ⁺` and of `ψ⁻` at height `0` are
both equal to `χ⁰`, seen on `ℕ × {0}`. -/
theorem weakLaw_restrict_height_zero (hX : IsRandomWalk X P) :
    (weakAscLaw X P).restrict {p | p.2 = 0} = (firstZeroAfterPosLaw X P).prod (Measure.dirac 0) ∧
      (weakDescLaw X P).restrict {p | p.2 = 0} = (firstZeroAfterPosLaw X P).prod (Measure.dirac 0) := by
  exact Kallenberg.Internal.Renewal.weakLaw_restrict_height_zero hX

/-- [kallenberg2021], Theorem 12.16 (i) (Wiener–Hopf factorization), without subtraction. For a real
random walk with step law `μ`, as measures on `ℕ × ℝ`, `χ⁺ + ψ⁻ = δ_1 ⊗ μ + χ⁺ ∗ ψ⁻` and
`ψ⁺ + χ⁻ = δ_1 ⊗ μ + ψ⁺ ∗ χ⁻`. These are the two identities
`δ_0 - δ_1 ⊗ μ = (δ_0 - χ⁺) ∗ (δ_0 - ψ⁻) = (δ_0 - ψ⁺) ∗ (δ_0 - χ⁻)`, expanded, with the terms moved
to the side where they are positive. All the measures are finite. -/
theorem wienerHopf_add_eq (hX : IsRandomWalk X P) :
    strictAscLaw X P + weakDescLaw X P =
        (Measure.dirac 1).prod (P.map (X 1)) + strictAscLaw X P ∗ weakDescLaw X P ∧
      weakAscLaw X P + strictDescLaw X P =
        (Measure.dirac 1).prod (P.map (X 1)) + weakAscLaw X P ∗ strictDescLaw X P := by
  exact Kallenberg.Internal.Renewal.wienerHopf_add_eq hX

/-- [kallenberg2021], Theorem 12.16 (ii), without subtraction. For a real random walk, as measures
on `ℕ × ℝ`, `ψ^± + χ^± ∗ χ⁰ = χ^± + χ⁰`, where `χ⁰` is seen on `ℕ × {0}`. This is the identity
`δ_0 - ψ^± = (δ_0 - χ^±) ∗ (δ_0 - χ⁰)`, expanded, with the terms moved to the side where they are
positive. All the measures are finite. -/
theorem wienerHopf_weak_strict_add_eq (hX : IsRandomWalk X P) :
    weakAscLaw X P + strictAscLaw X P ∗ (firstZeroAfterPosLaw X P).prod (Measure.dirac 0) =
        strictAscLaw X P + (firstZeroAfterPosLaw X P).prod (Measure.dirac 0) ∧
      weakDescLaw X P + strictDescLaw X P ∗ (firstZeroAfterPosLaw X P).prod (Measure.dirac 0) =
        strictDescLaw X P + (firstZeroAfterPosLaw X P).prod (Measure.dirac 0) := by
  exact Kallenberg.Internal.Renewal.wienerHopf_weak_strict_add_eq hX

/-- [kallenberg2021], Theorem 12.16 (ii), with the convolution in the time variable only, as in the
remark after the theorem: for each time `n` and each Borel set `B`,
`ψ_n^± B + ∑_{0 < k < n} χ⁰_k χ_{n-k}^± B = χ_n^± B + χ⁰_n δ_0 B`. -/
theorem wienerHopf_weak_strict_apply (hX : IsRandomWalk X P) (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    weakAscLaw X P ({n} ×ˢ B) +
          ∑ k ∈ Finset.Ioo 0 n, firstZeroAfterPosLaw X P {k} * strictAscLaw X P ({n - k} ×ˢ B) =
        strictAscLaw X P ({n} ×ˢ B) + firstZeroAfterPosLaw X P {n} * Measure.dirac (0 : ℝ) B ∧
      weakDescLaw X P ({n} ×ˢ B) +
          ∑ k ∈ Finset.Ioo 0 n, firstZeroAfterPosLaw X P {k} * strictDescLaw X P ({n - k} ×ˢ B) =
        strictDescLaw X P ({n} ×ˢ B) + firstZeroAfterPosLaw X P {n} * Measure.dirac (0 : ℝ) B := by
  exact Kallenberg.Internal.Renewal.wienerHopf_weak_strict_apply hX n hB

/-- [kallenberg2021], Theorem 12.16 (i) (Wiener–Hopf factorization), with signed measures on
`ℕ × ℝ`: for a real random walk with step law `μ`,
`δ_0 - δ_1 ⊗ μ = (δ_0 - χ⁺) ∗ (δ_0 - ψ⁻) = (δ_0 - ψ⁺) ∗ (δ_0 - χ⁻)`. Here `δ_0` is the unit mass at
`(0, 0)`. -/
theorem wienerHopf_factorization [IsProbabilityMeasure P] (hX : IsRandomWalk X P) :
    (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure - ((Measure.dirac (1 : ℕ)).prod (P.map (X 1))).toSignedMeasure =
        SignedMeasure.conv ((Measure.dirac 0).toSignedMeasure - (strictAscLaw X P).toSignedMeasure)
          ((Measure.dirac 0).toSignedMeasure - (weakDescLaw X P).toSignedMeasure) ∧
      (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure - ((Measure.dirac (1 : ℕ)).prod (P.map (X 1))).toSignedMeasure =
        SignedMeasure.conv ((Measure.dirac 0).toSignedMeasure - (weakAscLaw X P).toSignedMeasure)
          ((Measure.dirac 0).toSignedMeasure - (strictDescLaw X P).toSignedMeasure) := by
  exact Kallenberg.Internal.Renewal.wienerHopf_factorization hX

/-- [kallenberg2021], Theorem 12.16 (ii), with signed measures on `ℕ × ℝ`: for a real random walk,
the measure `χ⁰` is finite and `δ_0 - ψ^± = (δ_0 - χ^±) ∗ (δ_0 - χ⁰)`, where `χ⁰` is seen on
`ℕ × {0}`. -/
theorem wienerHopf_factorization_weak_strict [IsProbabilityMeasure P] (hX : IsRandomWalk X P) :
    ∃ _ : IsFiniteMeasure (firstZeroAfterPosLaw X P),
      (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure - (weakAscLaw X P).toSignedMeasure =
          SignedMeasure.conv ((Measure.dirac 0).toSignedMeasure - (strictAscLaw X P).toSignedMeasure)
            ((Measure.dirac 0).toSignedMeasure -
              ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))).toSignedMeasure) ∧
        (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure - (weakDescLaw X P).toSignedMeasure =
          SignedMeasure.conv ((Measure.dirac 0).toSignedMeasure - (strictDescLaw X P).toSignedMeasure)
            ((Measure.dirac 0).toSignedMeasure -
              ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))).toSignedMeasure) := by
  exact Kallenberg.Internal.Renewal.wienerHopf_factorization_weak_strict hX

end WienerHopf

/-! ### 12.17: the joint law of the first ladder time and height -/

section LadderTransform

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The expectations in Theorem 12.17 exist: for `|s| < 1` and `u ≥ 0`, all the functions under the
integral signs are integrable. -/
theorem integrableOn_ladder_transform (hX : IsRandomWalk X P) {s u : ℝ} (hs : |s| < 1) (hu : 0 ≤ u) :
    IntegrableOn (fun ω ↦ s ^ (strictAscTime X 1 ω).toNat * Real.exp (-u * X (strictAscTime X 1 ω).toNat ω))
        {ω | strictAscTime X 1 ω < ⊤} P ∧
      IntegrableOn (fun ω ↦ s ^ (weakAscTime X 1 ω).toNat * Real.exp (-u * X (weakAscTime X 1 ω).toNat ω))
        {ω | weakAscTime X 1 ω < ⊤} P ∧
      ∀ n, IntegrableOn (fun ω ↦ Real.exp (-u * X n ω)) {ω | 0 ≤ X n ω} P := by
  exact Kallenberg.Internal.Renewal.integrableOn_ladder_transform hX hs hu

/-- [kallenberg2021], Theorem 12.17 (Sparre-Andersen, Baxter): for a real random walk, `|s| < 1` and
`u ≥ 0`, `E(s^{τ₁} e^{-u X_{τ₁}}) = 1 - exp(-∑_{n ≥ 1} (s^n / n) E(e^{-u X_n}; X_n > 0))`, where
`τ₁` is the first strict ascending ladder time. The left side is over the event `τ₁ < ⊤`: the
variable counts as `0` where `τ₁ = ⊤`, for `s = 0` too. The series converges absolutely. In Lean its
index starts at `0`, and the term of index `n` is the term `n + 1` of the series. -/
theorem integral_strictAscTime_transform (hX : IsRandomWalk X P) {s u : ℝ} (hs : |s| < 1) (hu : 0 ≤ u) :
    (Summable fun n : ℕ ↦ s ^ (n + 1) / (n + 1) * ∫ ω in {ω | 0 < X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P) ∧
      ∫ ω in {ω | strictAscTime X 1 ω < ⊤},
          s ^ (strictAscTime X 1 ω).toNat * Real.exp (-u * X (strictAscTime X 1 ω).toNat ω) ∂P =
        1 - Real.exp (-∑' n : ℕ,
          s ^ (n + 1) / (n + 1) * ∫ ω in {ω | 0 < X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P) := by
  exact Kallenberg.Internal.Renewal.integral_strictAscTime_transform hX hs hu

/-- [kallenberg2021], Theorem 12.17, for the first weak ascending ladder time `σ₁`: for a real
random walk, `|s| < 1` and `u ≥ 0`,
`E(s^{σ₁} e^{-u X_{σ₁}}) = 1 - exp(-∑_{n ≥ 1} (s^n / n) E(e^{-u X_n}; X_n ≥ 0))`. The conventions
are those of `integral_strictAscTime_transform`. -/
theorem integral_weakAscTime_transform (hX : IsRandomWalk X P) {s u : ℝ} (hs : |s| < 1) (hu : 0 ≤ u) :
    (Summable fun n : ℕ ↦ s ^ (n + 1) / (n + 1) * ∫ ω in {ω | 0 ≤ X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P) ∧
      ∫ ω in {ω | weakAscTime X 1 ω < ⊤},
          s ^ (weakAscTime X 1 ω).toNat * Real.exp (-u * X (weakAscTime X 1 ω).toNat ω) ∂P =
        1 - Real.exp (-∑' n : ℕ,
          s ^ (n + 1) / (n + 1) * ∫ ω in {ω | 0 ≤ X (n + 1) ω}, Real.exp (-u * X (n + 1) ω) ∂P) := by
  exact Kallenberg.Internal.Renewal.integral_weakAscTime_transform hX hs hu

end LadderTransform

/-! ### 12.18: boundedness and divergence -/

section Divergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], before Corollary 12.18: `τ₁ = ⊤` means that the walk stays nonpositive, and
`σ₁ = ⊤` that it stays negative from time `1` on, up to null sets. -/
theorem measure_ascTime_eq_top (hX : IsRandomWalk X P) :
    P {ω | strictAscTime X 1 ω = ⊤} = P {ω | ∀ n, 0 < n → X n ω ≤ 0} ∧
      P {ω | weakAscTime X 1 ω = ⊤} = P {ω | ∀ n, 0 < n → X n ω < 0} := by
  exact Kallenberg.Internal.Renewal.measure_ascTime_eq_top hX

/-- [kallenberg2021], Corollary 12.18 (i): for a real random walk,
`P(τ₁ = ∞) = 1 / E σ₁⁻ = exp(-∑_{n ≥ 1} P(X_n > 0) / n)`. The mean and the series are in `[0, ∞]`,
with `1 / ∞ = 0` and `exp(-∞) = 0`; `EReal.exp` is the exponential from `[-∞, ∞]` to `[0, ∞]`. The
term of index `n` is the term `n + 1` of the series. -/
theorem measure_strictAscTime_eq_top (hX : IsRandomWalk X P) :
    P {ω | strictAscTime X 1 ω = ⊤} = (∫⁻ ω, (weakDescTime X 1 ω : ℝ≥0∞) ∂P)⁻¹ ∧
      P {ω | strictAscTime X 1 ω = ⊤} =
        EReal.exp (-((∑' n : ℕ, P {ω | 0 < X (n + 1) ω} / (n + 1) : ℝ≥0∞) : EReal)) := by
  exact Kallenberg.Internal.Renewal.measure_strictAscTime_eq_top hX

/-- [kallenberg2021], Corollary 12.18 (ii): for a real random walk,
`P(σ₁ = ∞) = 1 / E τ₁⁻ = exp(-∑_{n ≥ 1} P(X_n ≥ 0) / n)`, with the conventions of
`measure_strictAscTime_eq_top`. -/
theorem measure_weakAscTime_eq_top (hX : IsRandomWalk X P) :
    P {ω | weakAscTime X 1 ω = ⊤} = (∫⁻ ω, (strictDescTime X 1 ω : ℝ≥0∞) ∂P)⁻¹ ∧
      P {ω | weakAscTime X 1 ω = ⊤} =
        EReal.exp (-((∑' n : ℕ, P {ω | 0 ≤ X (n + 1) ω} / (n + 1) : ℝ≥0∞) : EReal)) := by
  exact Kallenberg.Internal.Renewal.measure_weakAscTime_eq_top hX

/-- [kallenberg2021], Corollary 12.18, last assertion, first condition: for a real random walk whose
steps are not almost surely `0`, `X_n → -∞` almost surely iff `∑_{n ≥ 1} P(X_n > 0) / n < ∞`. For
the walk with steps `0`, the equivalence fails: see `tsum_and_not_tendsto_of_ae_eq_zero`. -/
theorem ae_tendsto_atBot_iff_tsum_pos_lt_top (hX : IsRandomWalk X P) (hnd : ¬ X 1 =ᵐ[P] 0) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atBot) ↔
      ∑' n : ℕ, P {ω | 0 < X (n + 1) ω} / (n + 1) < ∞ := by
  exact Kallenberg.Internal.Renewal.ae_tendsto_atBot_iff_tsum_pos_lt_top hX hnd

/-- [kallenberg2021], Corollary 12.18, last assertion, second condition: for every real random walk,
`X_n → -∞` almost surely iff `∑_{n ≥ 1} P(X_n ≥ 0) / n < ∞`. The walk with steps `0` is allowed:
both sides are then false. -/
theorem ae_tendsto_atBot_iff_tsum_nonneg_lt_top (hX : IsRandomWalk X P) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atBot) ↔
      ∑' n : ℕ, P {ω | 0 ≤ X (n + 1) ω} / (n + 1) < ∞ := by
  exact Kallenberg.Internal.Renewal.ae_tendsto_atBot_iff_tsum_nonneg_lt_top hX

/-- The case excluded in `ae_tendsto_atBot_iff_tsum_pos_lt_top`: for a walk whose steps are almost
surely `0`, the first series of Corollary 12.18 is `0` and the second is `∞`, and almost surely
`X_n` does not tend to `-∞`. -/
theorem tsum_and_not_tendsto_of_ae_eq_zero (hX : IsRandomWalk X P) (h0 : X 1 =ᵐ[P] 0) :
    ∑' n : ℕ, P {ω | 0 < X (n + 1) ω} / (n + 1) = 0 ∧
      ∑' n : ℕ, P {ω | 0 ≤ X (n + 1) ω} / (n + 1) = ∞ ∧
      ∀ᵐ ω ∂P, ¬ Tendsto (fun n ↦ X n ω) atTop atBot := by
  exact Kallenberg.Internal.Renewal.tsum_and_not_tendsto_of_ae_eq_zero hX h0

end Divergence

end Kallenberg

