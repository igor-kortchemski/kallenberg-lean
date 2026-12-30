/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Kallenberg.LimitTheorems.NullArrays
public import Kallenberg.LimitTheorems.Attraction

/-! # Infinitely divisible laws, Poisson processes, Lévy measures and characteristics

[kallenberg2021], Chapter 7.

A law on `ℝ^d` has characteristics `(a, b, ν)` when it is the law of
`b + ζ + ∫_{|x| ≤ 1} x (η - ν)(dx) + ∫_{|x| > 1} x η(dx)`, with `ζ` centered Gaussian of covariance
`a` and `η` an independent Poisson process of intensity `ν`, as in Theorem 7.5, and not merely when
its characteristic function has the corresponding form. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal Nat

namespace MeasureTheory

section General

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- [kallenberg2021], before Corollary 7.4: `μ` is infinitely divisible when, for every `n ≥ 1`,
it is the `n`-fold convolution power of some probability measure. Meant for spaces with measurable
addition (`MeasurableAdd₂ E`), such as `ℝ^d`; otherwise convolution has junk values. -/
def Measure.IsInfinitelyDivisible (μ : Measure E) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ ρ : Measure E, IsProbabilityMeasure ρ ∧ ρ.convPower n = μ

/-- [kallenberg2021], Lemma 7.1: the compound Poisson law with characteristic measure `ν`, as the
convolution exponential `exp (-‖ν‖) ∑ ν^{*n} / n!`. It is used for finite `ν`; the zero measure is
allowed, and mass at `0` has no effect. For infinite `ν`, or without measurable addition, the value
is junk. -/
noncomputable def Measure.compoundPoisson (ν : Measure E) : Measure E :=
  ENNReal.ofReal (Real.exp (-ν.real Set.univ)) •
    Measure.sum fun n : ℕ ↦ ((n ! : ℝ≥0∞)⁻¹) • ν.convPower n

/-- [kallenberg2021], Theorem 7.5(i): the measures allowed as Lévy measures on the whole space. -/
structure Measure.IsLevyMeasure (ν : Measure E) : Prop where
  /-- There is no mass at the origin. -/
  zero : ν {0} = 0
  /-- `∫ (|x|² ∧ 1) dν < ∞`. -/
  lintegral_lt_top : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν < ∞

/-- [kallenberg2021], footnote to Theorem 7.7: the test functions for vague convergence on the
one-point compactification without the origin: continuous, nonnegative, zero near `0`, with a finite
limit at infinity. -/
structure IsPuncturedTest (f : E → ℝ) : Prop where
  continuous : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  eventually_eq_zero : ∀ᶠ x in 𝓝 0, f x = 0
  tendsto_cocompact : ∃ l : ℝ, Tendsto f (cocompact E) (𝓝 l)

/-- [kallenberg2021], footnote to Theorem 7.7: vague convergence away from the origin, on the
one-point compactification: no mass is lost at infinity, and mass near `0` is not seen. -/
def TendstoPunctured {ι : Type*} (ν' : ι → Measure E) (l : Filter ι) (ν : Measure E) : Prop :=
  ∀ f : E → ℝ, IsPuncturedTest f →
    Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂ν' i) l (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂ν))

/-- [kallenberg2021], before Proposition 7.2: the relation `∼` between two sequences of laws. Along
every subsequence, one side converges weakly iff the other does, with the same limit. -/
def SubseqEquiv [OpensMeasurableSpace E] (μ ν : ℕ → ProbabilityMeasure E) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → ∀ ρ : ProbabilityMeasure E,
    Tendsto (μ ∘ k) atTop (𝓝 ρ) ↔ Tendsto (ν ∘ k) atTop (𝓝 ρ)

end General

end MeasureTheory

namespace ProbabilityTheory

/-- [kallenberg2021], Section 7 (basic definition used in Lemma 7.1): a Poisson process with
σ-finite intensity `ν`, as a random measure whose values on disjoint measurable sets of finite
intensity are independent and Poisson distributed. Without σ-finiteness the condition can be empty:
`ν = ∞ • δ₁` and `η = 0` would satisfy it. -/
structure IsPoissonProcess {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (η : Ω → Measure S) (ν : Measure S) (P : Measure Ω) : Prop where
  measurable : Measurable η
  sigmaFinite : SigmaFinite ν
  hasLaw_apply : ∀ B, MeasurableSet B → ν B ≠ ∞ →
    HasLaw (fun ω ↦ η ω B) ((poissonMeasure (ν B).toNNReal).map fun n : ℕ ↦ (n : ℝ≥0∞)) P
  iIndepFun_apply : ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) →
    (∀ i, ν (B i) ≠ ∞) → Pairwise (Function.onFun Disjoint B) →
      iIndepFun (fun i ω ↦ η ω (B i)) P

/-- [kallenberg2021], before Proposition 7.2: an i.i.d. array has rows of independent, identically
distributed vectors whose lengths tend to infinity. It is not assumed to be null. -/
structure IsIIDArray {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {m : ℕ → ℕ}
    (ξ : (n : ℕ) → Fin (m n) → Ω → E) (P : Measure Ω) : Prop where
  measurable : ∀ n j, Measurable (ξ n j)
  iIndepFun_row : ∀ n, iIndepFun (ξ n) P
  identDistrib : ∀ n i j, IdentDistrib (ξ n i) (ξ n j) P P
  tendsto_length : Tendsto m atTop atTop

variable {d : ℕ}

/-- [kallenberg2021], Theorem 7.5(i): `Z` is the compensated integral `∫_{|x| ≤ 1} x (η - ν)(dx)`,
the limit in `L²` of the integrals over `ε < |x| ≤ 1` as `ε → 0`. -/
def IsCompensatedIntegral {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → EuclideanSpace ℝ (Fin d))
    (η : Ω → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (P : Measure Ω) : Prop :=
  MemLp Z 2 P ∧
    Tendsto (fun ε : ℝ ↦ eLpNorm (fun ω ↦ (∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂η ω) -
      (∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν) - Z ω) 2 P) (𝓝[>] 0) (𝓝 0)

/-- [kallenberg2021], after Theorem 7.5: a characteristic triple `(a, b, ν)` on `ℝ^d`. -/
structure LevyTriple (d : ℕ) where
  /-- The Gaussian covariance matrix. -/
  cov : Matrix (Fin d) (Fin d) ℝ
  /-- The drift, for the truncation `|x| ≤ 1`. -/
  drift : EuclideanSpace ℝ (Fin d)
  /-- The Lévy measure. -/
  levy : Measure (EuclideanSpace ℝ (Fin d))
  posSemidef : cov.PosSemidef
  isLevyMeasure : levy.IsLevyMeasure

namespace LevyTriple

/-- [kallenberg2021], before Theorem 7.7: `a^h = a + ∫_{|x| ≤ h} x xᵀ dν`. -/
noncomputable def truncCov (T : LevyTriple d) (h : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ T.cov i j + ∫ x in {x | ‖x‖ ≤ h}, x i * x j ∂T.levy

/-- [kallenberg2021], before Theorem 7.7: `b^h = b - ∫_{h < |x| ≤ 1} x dν` for `h ≤ 1`, and
`b + ∫_{1 < |x| ≤ h} x dν` for `h > 1`; one of the two integrals is always over the empty set. -/
noncomputable def truncDrift (T : LevyTriple d) (h : ℝ) : EuclideanSpace ℝ (Fin d) :=
  T.drift - (∫ x in {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy) +
    ∫ x in {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}, x ∂T.levy

end LevyTriple

/-- [kallenberg2021], after Theorem 7.5: `μ` has characteristics `(a, b, ν)` when it is the law of
`b + ζ + ∫_{|x| ≤ 1} x (η - ν)(dx) + ∫_{|x| > 1} x η(dx)`, with `ζ` centered Gaussian of covariance
`a` and `η` an independent Poisson process of intensity `ν`. -/
def HasCharacteristics (μ : Measure (EuclideanSpace ℝ (Fin d))) (T : LevyTriple d) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ζ Z : Ω → EuclideanSpace ℝ (Fin d))
    (η : Ω → Measure (EuclideanSpace ℝ (Fin d))),
    IsProbabilityMeasure P ∧ HasLaw ζ (multivariateGaussian 0 T.cov) P ∧
      IsPoissonProcess η T.levy P ∧ IndepFun ζ η P ∧ IsCompensatedIntegral Z η T.levy P ∧
        HasLaw (fun ω ↦ T.drift + ζ ω + Z ω + ∫ x in {x | 1 < ‖x‖}, x ∂η ω) μ P

/-- [kallenberg2021], Theorem 7.5(ii): a characteristic pair `(a, ν)` on the nonnegative orthant. -/
structure OrthantPair (d : ℕ) where
  /-- The constant part. -/
  drift : EuclideanSpace ℝ (Fin d)
  /-- The Lévy measure. -/
  levy : Measure (EuclideanSpace ℝ (Fin d))
  drift_mem : drift ∈ nonnegOrthant d
  levy_compl : levy (nonnegOrthant d)ᶜ = 0
  levy_zero : levy {0} = 0
  lintegral_lt_top : ∫⁻ x, min ‖x‖ₑ 1 ∂levy < ∞

/-- [kallenberg2021], before Theorem 7.7: `a^h = a + ∫_{|x| ≤ h} x dν`, with the cutoff read for the
Euclidean norm. -/
noncomputable def OrthantPair.truncDrift (T : OrthantPair d) (h : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  T.drift + ∫ x in {x | ‖x‖ ≤ h}, x ∂T.levy

/-- [kallenberg2021], before Theorem 7.7: `a^h = a + ∫_{x ≤ h} x dν`, with the cutoff `x ≤ h` read
componentwise. Used only for the componentwise reading of Theorem 7.7(iii). -/
noncomputable def OrthantPair.componentwiseTruncDrift (T : OrthantPair d) (h : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  T.drift + ∫ x in {x | ∀ i, x i ≤ h}, x ∂T.levy

/-- [kallenberg2021], after Theorem 7.5: `μ` has characteristics `(a, ν)` on the orthant when it is
the law of `a + ∫ x η(dx)` for a Poisson process `η` of intensity `ν`. -/
def HasOrthantCharacteristics (μ : Measure (EuclideanSpace ℝ (Fin d))) (T : OrthantPair d) :
    Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (η : Ω → Measure (EuclideanSpace ℝ (Fin d))),
    IsProbabilityMeasure P ∧ IsPoissonProcess η T.levy P ∧
      HasLaw (fun ω ↦ T.drift + ∫ x, x ∂η ω) μ P

/-! ### Real random variables -/

/-- The isometry `x ↦ (x)` from `ℝ` to `ℝ^1`, used to read the one-dimensional items. -/
noncomputable def toEuclideanOne (x : ℝ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 x

/-- [kallenberg2021], after Theorem 7.5, for `d = 1`: the law `μ` on `ℝ` has characteristics
`(a, b, ν)`, with `a ≥ 0` the Gaussian variance and `ν` a Lévy measure on `ℝ`. -/
def HasRealCharacteristics (μ : Measure ℝ) (a : ℝ≥0) (b : ℝ) (ν : Measure ℝ) : Prop :=
  ∃ T : LevyTriple 1, T.cov = (fun _ _ ↦ (a : ℝ)) ∧ T.drift = toEuclideanOne b ∧
    T.levy = ν.map toEuclideanOne ∧ HasCharacteristics (μ.map toEuclideanOne) T

/-- [kallenberg2021], after Theorem 7.5, for `d = 1`: the law `μ` on `ℝ₊` has characteristics
`(a, ν)`. -/
def HasNonnegCharacteristics (μ : Measure ℝ) (a : ℝ≥0) (ν : Measure ℝ) : Prop :=
  ∃ T : OrthantPair 1, T.drift = toEuclideanOne a ∧ T.levy = ν.map toEuclideanOne ∧
    HasOrthantCharacteristics (μ.map toEuclideanOne) T

/-- [kallenberg2021], before Lemma 7.8: the modified drift
`c = b + ∫ (x / (1 + x²) - x 1{|x| ≤ 1}) dν`. -/
noncomputable def modifiedDrift (b : ℝ) (ν : Measure ℝ) : ℝ :=
  b + ∫ x, (x / (1 + x ^ 2) - Set.indicator {x : ℝ | |x| ≤ 1} id x) ∂ν

/-- [kallenberg2021], before Lemma 7.8: the modified measure
`ν̃ = a δ₀ + x² / (1 + x²) ν` on `ℝ`. -/
noncomputable def modifiedMeasure (a : ℝ≥0) (ν : Measure ℝ) : Measure ℝ :=
  (a : ℝ≥0∞) • Measure.dirac 0 + ν.withDensity fun x ↦ ENNReal.ofReal (x ^ 2 / (1 + x ^ 2))

/-- [kallenberg2021], before Lemma 7.8: the modified measure
`ν̃ = a δ₀ + (1 - e^{-x}) ν` on `ℝ₊`. -/
noncomputable def modifiedNonnegMeasure (a : ℝ≥0) (ν : Measure ℝ) : Measure ℝ :=
  (a : ℝ≥0∞) • Measure.dirac 0 + ν.withDensity fun x ↦ ENNReal.ofReal (1 - Real.exp (-x))

end ProbabilityTheory

namespace Kallenberg

/-- [kallenberg2021], Theorem 7.7(iii), componentwise reading, as a proposition: the cutoff in `a^h`
is componentwise. It is not a theorem. -/
def TendstoIffOrthantCharacteristicsComponentwiseCutoff : Prop :=
  ∀ (d : ℕ) (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (T : ℕ → OrthantPair d)
    (T₀ : OrthantPair d),
    (∀ n, HasOrthantCharacteristics (μ n : Measure (EuclideanSpace ℝ (Fin d))) (T n)) →
      HasOrthantCharacteristics (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) T₀ →
        ∀ h : ℝ, 0 < h → T₀.levy {x | ‖x‖ = h} = 0 →
          (Tendsto μ atTop (𝓝 μ₀) ↔
            Tendsto (fun n ↦ (T n).componentwiseTruncDrift h) atTop (𝓝 (T₀.componentwiseTruncDrift h)) ∧
              TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy)

/-- [kallenberg2021], (4): the truncated means `b_{nj} = E(ξ_{nj}; |ξ_{nj}| ≤ h)`. -/
noncomputable def truncMean {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {m : ℕ → ℕ}
    (ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) (h : ℝ) (n : ℕ) (j : Fin (m n)) : EuclideanSpace ℝ (Fin d) :=
  ∫ ω in {ω | ‖ξ n j ω‖ ≤ h}, ξ n j ω ∂P

end Kallenberg
