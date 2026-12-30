/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.GaussianDensityLocalization
public import Kallenberg.Internal.BrownianCalculus.Predictable
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.ConditionalLawChecks
public import Kallenberg.Internal.BrownianCalculus.IsonormalTerminalValues
public import Kallenberg.Internal.BrownianCalculus.TerminalIntegralsCompensators
public import Kallenberg.Compensator.Discounted
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.Complex.OperatorNorm

/-! # Auxiliary results: conditional reduction for discounted compensators

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Reduction`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.BrownianCalculus

section Localization

variable {Ω T J : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {K S : J → Type*} [∀ j, MeasurableSpace (K j)] [∀ j, Bornology (K j)]
  [∀ j, LocalizedSpace (K j)] [∀ j, MeasurableSpace (S j)]
  {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {Q : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
  {U : T → Fin d → ℝ≥0 → Ω → ℝ} {ρ : T → T → Ω → ℝ}
  {X : T → Ω → ℝ} {Jst : T → Fin d → ℝ≥0 → Ω → ℝ}
  {τ : J → Ω → WithTop ℝ≥0} {χ : ∀ j, Ω → K j}
  {η ζ : ∀ j, Ω → Measure (ℝ≥0 × K j)}
  {Y : ∀ j, ℝ≥0 → Ω → K j → S j} {μ : ∀ j, Ω → Measure (S j)}

/-- Multiplying the complex exponential at the terminal value by `exp (-q / 2)` removes the
variance factor. -/
private lemma exp_neg_half_mul_exp_terminal (x q : ℝ) :
    ((Real.exp (-(q / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x : ℂ) + (q : ℂ) / 2) =
      Complex.exp (Complex.I * (x : ℂ)) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- [kallenberg2021], proof of Proposition 19.15: the mixed characteristic function against a
product of centered indicators vanishes, for a real continuous linear form on `ℂ`. -/
private theorem integral_mul_theta_exp_terminal_prod_eq_zero
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j))
    (hJ : ∀ t i, IsStochasticIntegral 𝓕 P (fun r ω ↦ M r ω i) (U t i) (Jst t i))
    (hJlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ ∑ i : Fin d, Jst t i u ω) atTop (𝓝 (X t ω)))
    (hρ0 : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hρ : ∀ s t, ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i : Fin d, ∑ j : Fin d,
        finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω)
      atTop (𝓝 (ρ s t ω)))
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (Kf : Finset T) (c : T → ℝ)
    (θ : ℂ →L[ℝ] ℝ) (hθn : ‖θ‖ ≤ 1) (hθa : θ (1 : ℂ) = 0 ∨ θ (1 : ℂ) = 1)
    (I : Finset J) (hI : I.Nonempty) (B : ∀ j, Set (S j)) (hB : ∀ j, MeasurableSet (B j))
    {Z : Ω → ℝ} (hZ : Measurable[𝓕 0] Z) {C : ℝ} (hC0 : 0 ≤ C) (hZC : ∀ᵐ ω ∂P, |Z ω| ≤ C) :
    ∫ ω, Z ω * θ (Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ))) *
      (∏ j ∈ I, (valueIndicator Y τ χ B j ω - (μ j ω).real (B j))) ∂P = 0 := by
  classical
  obtain ⟨-, -, -, -, hqmeas, -, -, hqnonneg⟩ :=
    linearCombination_properties (Jst := Jst) h𝓕 hQ hJ hJlim hρ0 hρ Kf c
  let qv : Ω → ℝ := linCombCovLimit ρ Kf c
  let θexp : Ω → ℂ := fun ω => Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ))
  let v : ∀ j, Ω → ℝ := fun j ω => valueIndicator Y τ χ B j ω - (μ j ω).real (B j)
  have hXmeas : ∀ t, Measurable (X t) := fun t =>
    measurable_terminal_of_isStochasticIntegral (𝓕 := 𝓕) (P := P) h𝓕
      (ι := Fin d) (M := fun i r ω ↦ M r ω i) (U := fun i ↦ U t i)
      (Jst := Jst t) (x := X t) (hJ t) (hJlim t)
  have hNinf_meas : Measurable (linCombTerminal X Kf c) := by
    unfold linCombTerminal
    exact Finset.measurable_fun_sum Kf fun t _ => (hXmeas t).const_mul (c t)
  have hθexp_meas : Measurable θexp :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul ((Complex.continuous_ofReal.measurable).comp hNinf_meas))
  have hv_meas : ∀ j, Measurable (v j) := by
    intro j
    have h1 : Measurable (valueIndicator Y τ χ B j) := by
      have hvj : valueIndicator Y τ χ B j = fun ω => (B j).indicator (fun _ : S j => (1 : ℝ))
          (valueAtPair (Y j) (τ j) (χ j) ω) := rfl
      rw [hvj]
      exact measurable_valueIndicator h𝓕 j (hη j) (hfin j) (hY j) (hB j)
    have h2 : Measurable (fun ω => (μ j ω).real (B j)) :=
      (measurable_measureReal_zero (S₀ := S j) (hμ j) (hB j)).mono (𝓕.le 0) le_rfl
    exact h1.sub h2
  have hvb : ∀ᵐ ω ∂P, |∏ j ∈ I, v j ω| ≤ 1 := by
    have hb : ∀ᵐ ω ∂P, ∀ j ∈ I, |v j ω| ≤ 1 :=
      (Finset.eventually_all I).2 fun j _ => by
        filter_upwards [hμ1 j] with ω hp
        exact abs_valueIndicator_sub_real_le_one (Y := Y) (τ := τ) (χ := χ) (μ := μ)
          (B := B) j ω hp
    filter_upwards [hb] with ω hω
    calc |∏ j ∈ I, v j ω| = ∏ j ∈ I, |v j ω| := Finset.abs_prod _ _
      _ ≤ 1 := Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j hj => hω j hj)
  have hlog : ∀ n : ℕ,
      ∫ ω, Z ω * (truncationEvent qv (n : ℝ≥0)).indicator (fun _ : Ω => (1 : ℝ)) ω *
        θ (θexp ω) * (∏ j ∈ I, v j ω) ∂P = 0 := by
    intro n
    let Gn : Set Ω := truncationEvent qv (n : ℝ≥0)
    let Zn : Ω → ℝ := fun ω => Z ω * Gn.indicator (fun _ : Ω => (1 : ℝ)) ω *
      Real.exp (-(qv ω / 2))
    have hGn0 : MeasurableSet[𝓕 0] Gn := hqmeas (measurableSet_Iic)
    have hZn : Measurable[𝓕 0] Zn := by
      refine (hZ.mul (measurable_const.indicator hGn0)).mul ?_
      exact ((Real.continuous_exp.comp (by fun_prop : Continuous fun x : ℝ => -(x / 2))).measurable).comp
        hqmeas
    have hZCn : ∀ᵐ ω ∂P, |Zn ω| ≤ C := by
      filter_upwards [hZC, hqnonneg] with ω hZCω hqnn
      have hexp_le : Real.exp (-(qv ω / 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      have hind_le : |Gn.indicator (fun _ : Ω => (1 : ℝ)) ω| ≤ 1 := by
        by_cases hω : ω ∈ Gn <;> simp [Set.indicator, hω]
      have hexp_abs : |Real.exp (-(qv ω / 2))| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact hexp_le
      calc |Zn ω| = |Z ω| * |Gn.indicator (fun _ : Ω => (1 : ℝ)) ω| *
            |Real.exp (-(qv ω / 2))| := by simp [Zn, abs_mul]
        _ ≤ C * 1 * 1 := by gcongr
        _ = C := by ring
    have hloc := integral_indicator_theta_exp_terminal_prod_eq_zero (h𝓕 := h𝓕) (hQ := hQ)
      (hJ := hJ) (hJlim := hJlim) (hρ0 := hρ0) (hρ := hρ) (hη := hη) (hζ := hζ)
      (hfin := hfin) (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle)
      (Kf := Kf) (c := c) (θ := θ) (hθn := hθn) (hθa := hθa) (L := (n : ℝ≥0))
      (I := I) (hI := hI) (B := B) (hB := hB) (Z := Zn) (hZ := hZn)
      (hC0 := hC0) (hZC := hZCn)
    have hfun : ∀ ω, Gn.indicator (fun _ : Ω => (1 : ℝ)) ω *
        θ (Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ) + (qv ω : ℂ) / 2)) *
        Zn ω * (∏ j ∈ I, v j ω) =
        Z ω * Gn.indicator (fun _ : Ω => (1 : ℝ)) ω * θ (θexp ω) *
          (∏ j ∈ I, v j ω) := by
      intro ω
      by_cases hω : ω ∈ Gn
      · have h1 : Gn.indicator (fun _ : Ω => (1 : ℝ)) ω = 1 := by simp [Set.indicator, hω]
        let z : ℂ := Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ) + (qv ω : ℂ) / 2)
        let r : ℝ := Real.exp (-(qv ω / 2))
        have he : ((r : ℝ) : ℂ) * z = θexp ω :=
          exp_neg_half_mul_exp_terminal (linCombTerminal X Kf c ω) (qv ω)
        have hlin : θ z * r = θ (θexp ω) := by
          calc θ z * r = r * θ z := by ring
            _ = θ (r • z) := (map_smul θ r z).symm
            _ = θ ((r : ℂ) * z) := by rw [Complex.real_smul]
            _ = θ (θexp ω) := by rw [he]
        calc Gn.indicator (fun _ : Ω => (1 : ℝ)) ω * θ z * Zn ω * (∏ j ∈ I, v j ω)
            = (Z ω * 1) * (θ z * r) * (∏ j ∈ I, v j ω) := by
                simp only [Zn, h1]; ring
          _ = (Z ω * 1) * θ (θexp ω) * (∏ j ∈ I, v j ω) := by rw [hlin]
          _ = Z ω * Gn.indicator (fun _ : Ω => (1 : ℝ)) ω * θ (θexp ω) *
                (∏ j ∈ I, v j ω) := by rw [h1]
      · have hzero : Gn.indicator (fun _ : Ω => (1 : ℝ)) ω = 0 :=
          Set.indicator_of_notMem hω (fun _ : Ω => (1 : ℝ))
        simp [hzero]
    have hloc' := hloc
    change (∫ ω, Gn.indicator (fun _ : Ω => (1 : ℝ)) ω *
        θ (Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ) + (qv ω : ℂ) / 2)) *
        Zn ω * (∏ j ∈ I, v j ω) ∂P) = 0 at hloc'
    rw [integral_congr_ae (Filter.Eventually.of_forall hfun)] at hloc'
    exact hloc'
  let F : ℕ → Ω → ℝ := fun n ω =>
    Z ω * (truncationEvent qv (n : ℝ≥0)).indicator (fun _ : Ω => (1 : ℝ)) ω * θ (θexp ω) *
      (∏ j ∈ I, v j ω)
  let Tlimit : Ω → ℝ := fun ω =>
    Z ω * θ (θexp ω) * (∏ j ∈ I, v j ω)
  have hFmeas : ∀ n, Measurable (F n) := by
    intro n
    have hG0 : MeasurableSet[𝓕 0] (truncationEvent qv (n : ℝ≥0)) := hqmeas (measurableSet_Iic)
    have hG : MeasurableSet (truncationEvent qv (n : ℝ≥0)) := (𝓕.le 0) _ hG0
    have h1 : Measurable (fun ω => (truncationEvent qv (n : ℝ≥0)).indicator
        (fun _ : Ω => (1 : ℝ)) ω) := measurable_const.indicator hG
    have h2 : Measurable (fun ω => θ (θexp ω)) := θ.continuous.measurable.comp hθexp_meas
    have h3 : Measurable (fun ω => ∏ j ∈ I, v j ω) :=
      Finset.measurable_fun_prod _ fun j _ => hv_meas j
    exact (((hZ.mono (𝓕.le 0) le_rfl).mul h1).mul h2).mul h3
  have hFbound : ∀ n, ∀ᵐ ω ∂P, |F n ω| ≤ C := by
    intro n
    filter_upwards [hZC, hvb] with ω hZCω hω
    have hθb : |θ (θexp ω)| ≤ 1 := by
      have h1 : |θ (θexp ω)| ≤ Real.exp ((0 : ℝ) / 2) := by
        simpa [θexp] using abs_exp_terminal_clm_le θ hθn (linCombTerminal X Kf c ω) 0
      simpa using h1
    have hind : |(truncationEvent qv (n : ℝ≥0)).indicator (fun _ : Ω => (1 : ℝ)) ω| ≤ 1 := by
      by_cases hmem : ω ∈ truncationEvent qv (n : ℝ≥0) <;> simp [Set.indicator, hmem]
    calc |F n ω| = |Z ω| * |(truncationEvent qv (n : ℝ≥0)).indicator (fun _ : Ω => (1 : ℝ)) ω| *
          |θ (θexp ω)| * |∏ j ∈ I, v j ω| := by simp [F, abs_mul]
      _ ≤ C * 1 * 1 * 1 := by gcongr
      _ = C := by ring
  have hF_zero : ∀ n, ∫ ω, F n ω ∂P = 0 := fun n => hlog n
  have hlim_point : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => F n ω) atTop (𝓝 (Tlimit ω)) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    have hqevent : ∀ᶠ n : ℕ in atTop, qv ω ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (qv ω))
    have hev : ∀ᶠ n : ℕ in atTop, F n ω = Tlimit ω := by
      filter_upwards [hqevent] with n hn
      have hmem : ω ∈ truncationEvent qv (n : ℝ≥0) := hn
      have h1 : (truncationEvent qv (n : ℝ≥0)).indicator (fun _ : Ω => (1 : ℝ)) ω = 1 := by
        simp [Set.indicator, hmem]
      simp [F, Tlimit, h1]
    refine (tendsto_const_nhds (x := Tlimit ω)).congr' ?_
    filter_upwards [hev] with n hn
    exact hn.symm
  have hdom := tendsto_integral_of_dominated_convergence (μ := P)
    (F := F) (f := Tlimit) (bound := fun _ : Ω => C)
    (fun n => (hFmeas n).aestronglyMeasurable)
    (integrable_const C)
    (fun n => by
      filter_upwards [hFbound n] with ω hω
      simpa [Real.norm_eq_abs] using hω)
    hlim_point
  have hzero : Tendsto (fun n : ℕ => ∫ ω, F n ω ∂P) atTop (𝓝 (0 : ℝ)) := by
    have hfun : (fun n : ℕ => ∫ ω, F n ω ∂P) = fun _ => (0 : ℝ) := by
      funext n; exact hF_zero n
    rw [hfun]
    exact tendsto_const_nhds
  have hTzero : ∫ ω, Tlimit ω ∂P = 0 := tendsto_nhds_unique hdom hzero
  simpa [Tlimit, θexp, v] using hTzero

/-- [kallenberg2021], proof of Proposition 19.15: the complex mixed characteristic function against
a product of centered indicators vanishes. -/
private theorem integral_mul_complex_exp_terminal_prod_eq_zero
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j))
    (hJ : ∀ t i, IsStochasticIntegral 𝓕 P (fun r ω ↦ M r ω i) (U t i) (Jst t i))
    (hJlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ ∑ i : Fin d, Jst t i u ω) atTop (𝓝 (X t ω)))
    (hρ0 : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hρ : ∀ s t, ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i : Fin d, ∑ j : Fin d,
        finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω)
      atTop (𝓝 (ρ s t ω)))
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (Kf : Finset T) (c : T → ℝ)
    (I : Finset J) (hI : I.Nonempty) (B : ∀ j, Set (S j)) (hB : ∀ j, MeasurableSet (B j))
    {Z : Ω → ℝ} (hZ : Measurable[𝓕 0] Z) {C : ℝ} (hC0 : 0 ≤ C) (hZC : ∀ᵐ ω ∂P, |Z ω| ≤ C) :
    ∫ ω, (Z ω : ℂ) * Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) *
      (∏ j ∈ I, ((valueIndicator Y τ χ B j ω - (μ j ω).real (B j) : ℝ) : ℂ)) ∂P = 0 := by
  classical
  let v : ∀ j, Ω → ℝ := fun j ω => valueIndicator Y τ χ B j ω - (μ j ω).real (B j)
  let g : Ω → ℂ := fun ω => (Z ω : ℂ) *
    Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) *
    (∏ j ∈ I, ((v j ω : ℝ) : ℂ))
  have hXmeas : ∀ t, Measurable (X t) := fun t =>
    measurable_terminal_of_isStochasticIntegral (𝓕 := 𝓕) (P := P) h𝓕
      (ι := Fin d) (M := fun i r ω ↦ M r ω i) (U := fun i ↦ U t i)
      (Jst := Jst t) (x := X t) (hJ t) (hJlim t)
  have hNinf_meas : Measurable (linCombTerminal X Kf c) := by
    unfold linCombTerminal
    exact Finset.measurable_fun_sum Kf fun t _ => (hXmeas t).const_mul (c t)
  have hθexp_meas : Measurable (fun ω => Complex.exp
      (Complex.I * (linCombTerminal X Kf c ω : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul ((Complex.continuous_ofReal.measurable).comp hNinf_meas))
  have hv_meas : ∀ j, Measurable (v j) := by
    intro j
    have h1 : Measurable (valueIndicator Y τ χ B j) := by
      have hvj : valueIndicator Y τ χ B j = fun ω => (B j).indicator (fun _ : S j => (1 : ℝ))
          (valueAtPair (Y j) (τ j) (χ j) ω) := rfl
      rw [hvj]
      exact measurable_valueIndicator h𝓕 j (hη j) (hfin j) (hY j) (hB j)
    have h2 : Measurable (fun ω => (μ j ω).real (B j)) :=
      (measurable_measureReal_zero (S₀ := S j) (hμ j) (hB j)).mono (𝓕.le 0) le_rfl
    exact h1.sub h2
  have hvb : ∀ᵐ ω ∂P, |∏ j ∈ I, v j ω| ≤ 1 := by
    have hb : ∀ᵐ ω ∂P, ∀ j ∈ I, |v j ω| ≤ 1 :=
      (Finset.eventually_all I).2 fun j _ => by
        filter_upwards [hμ1 j] with ω hp
        exact abs_valueIndicator_sub_real_le_one (Y := Y) (τ := τ) (χ := χ) (μ := μ)
          (B := B) j ω hp
    filter_upwards [hb] with ω hω
    calc |∏ j ∈ I, v j ω| = ∏ j ∈ I, |v j ω| := Finset.abs_prod _ _
      _ ≤ 1 := Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j hj => hω j hj)
  have hg_eq : ∀ ω, g ω = ((Z ω * ∏ j ∈ I, v j ω : ℝ) : ℂ) *
      Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) := by
    intro ω
    simp only [g]
    rw [← Complex.ofReal_prod I (fun j => v j ω)]
    simp only [Complex.ofReal_mul]
    ring
  have hg_meas : Measurable g := by
    refine ((hZ.mono (𝓕.le 0) le_rfl).complex_ofReal.mul hθexp_meas).mul ?_
    have hprod : Measurable (fun ω => ∏ j ∈ I, v j ω) :=
      Finset.measurable_fun_prod _ fun j _ => hv_meas j
    simpa [Complex.ofReal_prod] using hprod.complex_ofReal
  have hg_bound : ∀ᵐ ω ∂P, ‖g ω‖ ≤ C := by
    filter_upwards [hZC, hvb] with ω hZCω hvbω
    have hnormexp : ‖Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ))‖ = 1 := by
      simp
    have hprodcast : ‖(∏ j ∈ I, ((v j ω : ℝ) : ℂ))‖ = |∏ j ∈ I, v j ω| := by
      rw [← Complex.ofReal_prod I (fun j => v j ω), Complex.norm_real, Real.norm_eq_abs]
    calc ‖g ω‖ = |Z ω| * 1 * |∏ j ∈ I, v j ω| := by
          simp only [g, norm_mul, hnormexp, hprodcast, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C * 1 * 1 := by gcongr
      _ = C := by ring
  have hg_int : Integrable g P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C hg_bound
  have hre := integral_mul_theta_exp_terminal_prod_eq_zero (h𝓕 := h𝓕) (hQ := hQ)
    (hJ := hJ) (hJlim := hJlim) (hρ0 := hρ0) (hρ := hρ) (hη := hη) (hζ := hζ)
    (hfin := hfin) (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle)
    (Kf := Kf) (c := c) (θ := Complex.reCLM) (hθn := by rw [Complex.reCLM_norm])
    (hθa := Or.inr (by simp)) (I := I) (hI := hI) (B := B) (hB := hB)
    (Z := Z) (hZ := hZ) (hC0 := hC0) (hZC := hZC)
  have him := integral_mul_theta_exp_terminal_prod_eq_zero (h𝓕 := h𝓕) (hQ := hQ)
    (hJ := hJ) (hJlim := hJlim) (hρ0 := hρ0) (hρ := hρ) (hη := hη) (hζ := hζ)
    (hfin := hfin) (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle)
    (Kf := Kf) (c := c) (θ := Complex.imCLM) (hθn := by rw [Complex.imCLM_norm])
    (hθa := Or.inl (by simp)) (I := I) (hI := hI) (B := B) (hB := hB)
    (Z := Z) (hZ := hZ) (hC0 := hC0) (hZC := hZC)
  have hre_point : ∀ ω, (g ω).re = Z ω *
      Complex.reCLM (Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ))) *
      (∏ j ∈ I, v j ω) := by
    intro ω
    rw [hg_eq ω, Complex.re_ofReal_mul, Complex.reCLM_apply]
    ring
  have him_point : ∀ ω, (g ω).im = Z ω *
      Complex.imCLM (Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ))) *
      (∏ j ∈ I, v j ω) := by
    intro ω
    rw [hg_eq ω, Complex.im_ofReal_mul, Complex.imCLM_apply]
    ring
  have hreq : (∫ ω, g ω ∂P).re = 0 := by
    have h1 : ∫ ω, (g ω).re ∂P = (∫ ω, g ω ∂P).re := by
      simpa using integral_re hg_int
    rw [← h1]
    rw [integral_congr_ae (Filter.Eventually.of_forall hre_point)]
    exact hre
  have himq : (∫ ω, g ω ∂P).im = 0 := by
    have h1 : ∫ ω, (g ω).im ∂P = (∫ ω, g ω ∂P).im := by
      simpa using integral_im hg_int
    rw [← h1]
    rw [integral_congr_ae (Filter.Eventually.of_forall him_point)]
    exact him
  have hg_zero : ∫ ω, g ω ∂P = 0 := Complex.ext hreq himq
  simpa [g, v] using hg_zero

set_option linter.unusedVariables false in
/-- [kallenberg2021], Lemma 19.2, with a bounded `𝓕 0`-measurable real factor: the mixed integral
against the complex exponential equals the Gaussian factor. -/
private lemma integral_mul_complex_exp_terminal_eq
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j))
    (hJ : ∀ t i, IsStochasticIntegral 𝓕 P (fun r ω ↦ M r ω i) (U t i) (Jst t i))
    (hJlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ ∑ i : Fin d, Jst t i u ω) atTop (𝓝 (X t ω)))
    (hρ0 : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hρ : ∀ s t, ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i : Fin d, ∑ j : Fin d,
        finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω)
      atTop (𝓝 (ρ s t ω)))
    (Kf : Finset T) (c : T → ℝ)
    {Z : Ω → ℝ} (hZ : Measurable[𝓕 0] Z) {C : ℝ} (hC0 : 0 ≤ C) (hZC : ∀ᵐ ω ∂P, |Z ω| ≤ C) :
    ∫ ω, (Z ω : ℂ) * Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) ∂P =
      ∫ ω, (Z ω : ℂ) * Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) ∂P := by
  classical
  obtain ⟨hN_lm, hN0, hNlim, hWcov, hqmeas, hWlim, -, -⟩ :=
    linearCombination_properties (Jst := Jst) h𝓕 hQ hJ hJlim hρ0 hρ Kf c
  have hZc_sm : StronglyMeasurable[𝓕 0] fun ω => (Z ω : ℂ) :=
    Complex.continuous_ofReal.comp_stronglyMeasurable ((hZ.stronglyMeasurable))
  have hZc_int : Integrable (fun ω => (Z ω : ℂ)) P := by
    refine Integrable.of_bound ((hZ.mono (𝓕.le 0) le_rfl).complex_ofReal).aestronglyMeasurable C ?_
    filter_upwards [hZC] with ω hω
    simpa [Complex.norm_real, Real.norm_eq_abs] using hω
  have hce := condExp_mul_exp_terminal (h𝓕 := h𝓕) hN_lm hN0 hWcov hqmeas hWlim hNlim
    hZc_sm hZc_int
  calc ∫ ω, (Z ω : ℂ) * Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) ∂P
      = ∫ ω, (P[fun ω => (Z ω : ℂ) *
          Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) | 𝓕 0]) ω ∂P :=
          (integral_condExp (μ := P) (m := 𝓕 0) (m₀ := m) (𝓕.le 0)).symm
    _ = ∫ ω, (Z ω : ℂ) * Complex.exp (-(linCombCovLimit ρ Kf c ω / 2 : ℝ)) ∂P :=
          integral_congr_ae hce
    _ = ∫ ω, (Z ω : ℂ) * Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) ∂P := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          apply congrArg (fun z : ℂ => (Z ω : ℂ) * Complex.exp z)
          push_cast
          ring

/-- Expansion of the mixed complex characteristic integral over indicators: only the term without
centered factors survives. -/
private theorem integral_complex_exp_mul_prod_valueIndicator_eq
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j))
    (hJ : ∀ t i, IsStochasticIntegral 𝓕 P (fun r ω ↦ M r ω i) (U t i) (Jst t i))
    (hJlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ ∑ i : Fin d, Jst t i u ω) atTop (𝓝 (X t ω)))
    (hρ0 : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hρ : ∀ s t, ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i : Fin d, ∑ j : Fin d,
        finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω)
      atTop (𝓝 (ρ s t ω)))
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (Kf : Finset T) (c : T → ℝ)
    (I : Finset J) (B : ∀ j, Set (S j)) (hB : ∀ j, MeasurableSet (B j))
    {Z : Ω → ℝ} (hZ : Measurable[𝓕 0] Z) {C : ℝ} (hC0 : 0 ≤ C) (hZC : ∀ᵐ ω ∂P, |Z ω| ≤ C) :
    ∫ ω, (Z ω : ℂ) * Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) *
      (∏ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ)) ∂P =
      ∫ ω, (Z ω : ℂ) * Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) *
        (∏ j ∈ I, (((μ j ω).real (B j) : ℝ) : ℂ)) ∂P := by
  classical
  let v : ∀ j, Ω → ℝ := fun j ω => valueIndicator Y τ χ B j ω - (μ j ω).real (B j)
  let m : ∀ j, Ω → ℝ := fun j ω => (μ j ω).real (B j)
  let Eterm : Ω → ℂ := fun ω => Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ))
  let Term : Finset J → Ω → ℂ := fun T ω =>
    (Z ω : ℂ) * Eterm ω * (∏ j ∈ T, (v j ω : ℂ)) * (∏ j ∈ I \ T, (m j ω : ℂ))
  have hXmeas : ∀ t, Measurable (X t) := fun t =>
    measurable_terminal_of_isStochasticIntegral (𝓕 := 𝓕) (P := P) h𝓕
      (ι := Fin d) (M := fun i r ω ↦ M r ω i) (U := fun i ↦ U t i)
      (Jst := Jst t) (x := X t) (hJ t) (hJlim t)
  have hNinf_meas : Measurable (linCombTerminal X Kf c) := by
    unfold linCombTerminal
    exact Finset.measurable_fun_sum Kf fun t _ => (hXmeas t).const_mul (c t)
  have hEterm_meas : Measurable Eterm := by
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul ((Complex.continuous_ofReal.measurable).comp hNinf_meas))
  have hv_meas : ∀ j, Measurable (v j) := by
    intro j
    have h1 : Measurable (valueIndicator Y τ χ B j) := by
      have hvj : valueIndicator Y τ χ B j = fun ω => (B j).indicator (fun _ : S j => (1 : ℝ))
          (valueAtPair (Y j) (τ j) (χ j) ω) := rfl
      rw [hvj]
      exact measurable_valueIndicator h𝓕 j (hη j) (hfin j) (hY j) (hB j)
    have h2 : Measurable (fun ω => (μ j ω).real (B j)) :=
      (measurable_measureReal_zero (S₀ := S j) (hμ j) (hB j)).mono (𝓕.le 0) le_rfl
    exact h1.sub h2
  have hm_meas : ∀ j, Measurable[𝓕 0] (m j) := fun j =>
    measurable_measureReal_zero (S₀ := S j) (hμ j) (hB j)
  have hvbI : ∀ᵐ ω ∂P, ∀ j ∈ I, |v j ω| ≤ 1 :=
    (Finset.eventually_all I).2 fun j _ => by
      filter_upwards [hμ1 j] with ω hp
      exact abs_valueIndicator_sub_real_le_one (Y := Y) (τ := τ) (χ := χ) (μ := μ)
        (B := B) j ω hp
  have hm_boundI : ∀ᵐ ω ∂P, ∀ j ∈ I, 0 ≤ m j ω ∧ m j ω ≤ 1 :=
    (Finset.eventually_all I).2 fun j _ => by
      filter_upwards [hμ1 j] with ω hp
      let : IsProbabilityMeasure (μ j ω) := hp
      exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hTerm_int : ∀ T : Finset J, T ⊆ I → Integrable (Term T) P := by
    intro T hTI
    have hTmeas : Measurable (Term T) := by
      have hprodv : Measurable (fun ω => ∏ j ∈ T, (v j ω : ℂ)) :=
        Finset.measurable_fun_prod T fun j _ => (hv_meas j).complex_ofReal
      have hprodm : Measurable (fun ω => ∏ j ∈ I \ T, (m j ω : ℂ)) :=
        Finset.measurable_fun_prod (I \ T) fun j _ =>
          (hm_meas j).mono (𝓕.le 0) le_rfl |>.complex_ofReal
      exact ((((hZ.mono (𝓕.le 0) le_rfl).complex_ofReal).mul hEterm_meas).mul hprodv).mul hprodm
    have hbound : ∀ᵐ ω ∂P, ‖Term T ω‖ ≤ C := by
      filter_upwards [hZC, hvbI, hm_boundI] with ω hZCω hvbω hmbω
      have hnormE : ‖Eterm ω‖ = 1 := by
        simp [Eterm]
      have hv_le : ‖∏ j ∈ T, (v j ω : ℂ)‖ ≤ 1 := by
        rw [norm_prod]
        have hcast : ∀ j ∈ T, ‖(v j ω : ℂ)‖ = |v j ω| := fun j _ => by
          rw [Complex.norm_real, Real.norm_eq_abs]
        rw [Finset.prod_congr rfl hcast]
        refine Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j hj => hvbω j (hTI hj)
      have hm_le : ‖∏ j ∈ I \ T, (m j ω : ℂ)‖ ≤ 1 := by
        rw [norm_prod]
        have hcast : ∀ j ∈ I \ T, ‖(m j ω : ℂ)‖ = m j ω := fun j hj => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmbω j (Finset.mem_sdiff.mp hj).1).1]
        rw [Finset.prod_congr rfl hcast]
        refine Finset.prod_le_one₀ (fun j hj => (hmbω j (Finset.mem_sdiff.mp hj).1).1)
          fun j hj => (hmbω j (Finset.mem_sdiff.mp hj).1).2
      calc ‖Term T ω‖ = |Z ω| * ‖Eterm ω‖ * ‖∏ j ∈ T, (v j ω : ℂ)‖ *
            ‖∏ j ∈ I \ T, (m j ω : ℂ)‖ := by
              simp only [Term, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ = |Z ω| * 1 * ‖∏ j ∈ T, (v j ω : ℂ)‖ * ‖∏ j ∈ I \ T, (m j ω : ℂ)‖ := by
              rw [hnormE]
        _ ≤ C * 1 * 1 * 1 := by gcongr
        _ = C := by ring
    exact Integrable.of_bound hTmeas.aestronglyMeasurable C hbound
  have hsplit : ∀ ω, (Z ω : ℂ) * Eterm ω *
      (∏ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ)) =
      ∑ T ∈ I.powerset, Term T ω := by
    intro ω
    have hpoint : (∏ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ)) =
        ∑ T ∈ I.powerset, (∏ j ∈ T, (v j ω : ℂ)) * (∏ j ∈ I \ T, (m j ω : ℂ)) := by
      have h1 : ∀ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ) =
          (v j ω : ℂ) + (m j ω : ℂ) := by
        intro j _
        simp only [v, m]
        rw [← Complex.ofReal_add]
        congr 1
        ring
      rw [Finset.prod_congr rfl h1, Finset.prod_add]
    rw [hpoint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [Term]
    ring
  have hL : ∫ ω, (Z ω : ℂ) * Eterm ω *
      (∏ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ)) ∂P =
      ∑ T ∈ I.powerset, ∫ ω, Term T ω ∂P := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hsplit)]
    exact integral_finsetSum _ fun T hT => hTerm_int T (Finset.mem_powerset.mp hT)
  have hT_zero : ∀ T ∈ I.powerset, T.Nonempty → ∫ ω, Term T ω ∂P = 0 := by
    intro T hTpow hTne
    have hTI : T ⊆ I := Finset.mem_powerset.mp hTpow
    let ZT : Ω → ℝ := fun ω => Z ω * ∏ j ∈ I \ T, m j ω
    have hZT : Measurable[𝓕 0] ZT := by
      exact hZ.mul (Finset.measurable_fun_prod _ fun j _ => hm_meas j)
    have hZTC : ∀ᵐ ω ∂P, |ZT ω| ≤ C := by
      filter_upwards [hZC, hm_boundI] with ω hZCω hmbω
      have hm_le : |∏ j ∈ I \ T, m j ω| ≤ 1 := by
        have hnonneg : ∀ j ∈ I \ T, 0 ≤ m j ω := fun j hj =>
          (hmbω j (Finset.mem_sdiff.mp hj).1).1
        calc |∏ j ∈ I \ T, m j ω| = ∏ j ∈ I \ T, m j ω := abs_of_nonneg (Finset.prod_nonneg hnonneg)
          _ ≤ 1 := Finset.prod_le_one₀ hnonneg fun j hj =>
              (hmbω j (Finset.mem_sdiff.mp hj).1).2
      calc |ZT ω| = |Z ω| * |∏ j ∈ I \ T, m j ω| := by simp [ZT, abs_mul]
        _ ≤ C * 1 := mul_le_mul hZCω hm_le (abs_nonneg _) hC0
        _ = C := by ring
    have hzero := integral_mul_complex_exp_terminal_prod_eq_zero (h𝓕 := h𝓕) (hQ := hQ)
      (hJ := hJ) (hJlim := hJlim) (hρ0 := hρ0) (hρ := hρ) (hη := hη) (hζ := hζ)
      (hfin := hfin) (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle)
      (Kf := Kf) (c := c) (I := T) (hI := hTne) (B := B) (hB := hB)
      (Z := ZT) (hZ := hZT) (hC0 := hC0) (hZC := hZTC)
    have hfun : ∀ ω, Term T ω = ZT ω *
        Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) *
        (∏ j ∈ T, ((valueIndicator Y τ χ B j ω - (μ j ω).real (B j) : ℝ) : ℂ)) := by
      intro ω
      simp only [Term, ZT, Eterm, v]
      rw [← Complex.ofReal_prod (I \ T) (fun j => m j ω),
        ← Complex.ofReal_prod T (fun j => valueIndicator Y τ χ B j ω - (μ j ω).real (B j))]
      simp only [Complex.ofReal_mul]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hfun)]
    exact hzero
  -- the term T = ∅
  have hEmpty : ∫ ω, Term ∅ ω ∂P =
      ∫ ω, (Z ω : ℂ) * Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) *
        (∏ j ∈ I, (((μ j ω).real (B j) : ℝ) : ℂ)) ∂P := by
    let ZI : Ω → ℝ := fun ω => Z ω * ∏ j ∈ I, m j ω
    have hZI : Measurable[𝓕 0] ZI := hZ.mul (Finset.measurable_fun_prod _ fun j _ => hm_meas j)
    have hZIC : ∀ᵐ ω ∂P, |ZI ω| ≤ C := by
      filter_upwards [hZC, hm_boundI] with ω hZCω hmbω
      have hm_le : |∏ j ∈ I, m j ω| ≤ 1 := by
        have hnonneg : ∀ j ∈ I, 0 ≤ m j ω := fun j hj => (hmbω j hj).1
        calc |∏ j ∈ I, m j ω| = ∏ j ∈ I, m j ω := abs_of_nonneg (Finset.prod_nonneg hnonneg)
          _ ≤ 1 := Finset.prod_le_one₀ hnonneg fun j hj => (hmbω j hj).2
      calc |ZI ω| = |Z ω| * |∏ j ∈ I, m j ω| := by simp [ZI, abs_mul]
        _ ≤ C * 1 := mul_le_mul hZCω hm_le (abs_nonneg _) hC0
        _ = C := by ring
    have hterminal := integral_mul_complex_exp_terminal_eq (h𝓕 := h𝓕) (hQ := hQ)
      (hJ := hJ) (hJlim := hJlim) (hρ0 := hρ0) (hρ := hρ) (Kf := Kf) (c := c)
      (Z := ZI) (hZ := hZI) (hC0 := hC0) (hZC := hZIC)
    have hfunL : ∀ ω, Term ∅ ω = (ZI ω : ℂ) *
        Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) := by
      intro ω
      simp only [Term, ZI, Eterm, Finset.prod_empty, Finset.sdiff_empty]
      rw [← Complex.ofReal_prod I (fun j => m j ω)]
      simp only [Complex.ofReal_mul]
      ring
    have hfunR : ∀ ω, (Z ω : ℂ) *
        Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) *
        (∏ j ∈ I, (((μ j ω).real (B j) : ℝ) : ℂ)) =
        (ZI ω : ℂ) * Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) := by
      intro ω
      simp only [ZI]
      rw [← Complex.ofReal_prod I (fun j => m j ω)]
      simp only [Complex.ofReal_mul]
      ring
    calc ∫ ω, Term ∅ ω ∂P
        = ∫ ω, (ZI ω : ℂ) * Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall hfunL)
      _ = ∫ ω, (ZI ω : ℂ) * Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) ∂P := hterminal
      _ = ∫ ω, (Z ω : ℂ) * Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) *
            (∏ j ∈ I, (((μ j ω).real (B j) : ℝ) : ℂ)) ∂P :=
          (integral_congr_ae (Filter.Eventually.of_forall hfunR)).symm
  calc ∫ ω, (Z ω : ℂ) * Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) *
        (∏ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ)) ∂P
      = ∑ T ∈ I.powerset, ∫ ω, Term T ω ∂P := hL
    _ = ∫ ω, Term ∅ ω ∂P := by
        rw [Finset.sum_eq_single ∅]
        · intro T hTpow hTne
          exact hT_zero T hTpow (Finset.nonempty_iff_ne_empty.mpr hTne)
        · intro h
          exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset I)) h
    _ = ∫ ω, (Z ω : ℂ) * Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) *
          (∏ j ∈ I, (((μ j ω).real (B j) : ℝ) : ℂ)) ∂P := hEmpty

/-- [kallenberg2021], proof of Proposition 19.15: the conditional characteristic function of the
linear combination against a product of indicators factorizes. -/
private theorem condExp_complex_exp_mul_prod_valueIndicator
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j))
    (hJ : ∀ t i, IsStochasticIntegral 𝓕 P (fun r ω ↦ M r ω i) (U t i) (Jst t i))
    (hJlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ ∑ i : Fin d, Jst t i u ω) atTop (𝓝 (X t ω)))
    (hρ0 : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hρ : ∀ s t, ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i : Fin d, ∑ j : Fin d,
        finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω)
      atTop (𝓝 (ρ s t ω)))
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (Kf : Finset T) (c : T → ℝ)
    (I : Finset J) (B : ∀ j, Set (S j)) (hB : ∀ j, MeasurableSet (B j)) :
    P[fun ω => Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) *
        (∏ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ)) | 𝓕 0] =ᵐ[P]
      fun ω => Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) *
        (∏ j ∈ I, (((μ j ω).real (B j) : ℝ) : ℂ)) := by
  classical
  obtain ⟨-, -, -, -, hqmeas, -, -, hqnonneg⟩ :=
    linearCombination_properties (Jst := Jst) h𝓕 hQ hJ hJlim hρ0 hρ Kf c
  let f : Ω → ℂ := fun ω => Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) *
    (∏ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ))
  let g : Ω → ℂ := fun ω => Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) *
    (∏ j ∈ I, (((μ j ω).real (B j) : ℝ) : ℂ))
  have hXmeas : ∀ t, Measurable (X t) := fun t =>
    measurable_terminal_of_isStochasticIntegral (𝓕 := 𝓕) (P := P) h𝓕
      (ι := Fin d) (M := fun i r ω ↦ M r ω i) (U := fun i ↦ U t i)
      (Jst := Jst t) (x := X t) (hJ t) (hJlim t)
  have hNinf_meas : Measurable (linCombTerminal X Kf c) := by
    unfold linCombTerminal
    exact Finset.measurable_fun_sum Kf fun t _ => (hXmeas t).const_mul (c t)
  have hqamb : Measurable (linCombCovLimit ρ Kf c) := hqmeas.mono (𝓕.le 0) le_rfl
  have hf_meas : Measurable f := by
    have h1 : Measurable (fun ω => Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul ((Complex.continuous_ofReal.measurable).comp hNinf_meas))
    have hind : ∀ j, Measurable (valueIndicator Y τ χ B j) := by
      intro j
      have hvj : valueIndicator Y τ χ B j = fun ω => (B j).indicator (fun _ : S j => (1 : ℝ))
          (valueAtPair (Y j) (τ j) (χ j) ω) := rfl
      rw [hvj]
      exact measurable_valueIndicator h𝓕 j (hη j) (hfin j) (hY j) (hB j)
    have hprod : Measurable (fun ω => ∏ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ)) :=
      Finset.measurable_fun_prod I fun j _ => (hind j).complex_ofReal
    exact h1.mul hprod
  have hg_meas0 : Measurable[𝓕 0] g := by
    have h1 : Measurable[𝓕 0] (fun ω => Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul ((Complex.continuous_ofReal.measurable).comp hqmeas))
    have hm : ∀ j, Measurable[𝓕 0] (fun ω => ((μ j ω).real (B j) : ℂ)) := fun j =>
      (measurable_measureReal_zero (S₀ := S j) (hμ j) (hB j)).complex_ofReal
    have hprod : Measurable[𝓕 0] (fun ω => ∏ j ∈ I, (((μ j ω).real (B j) : ℝ) : ℂ)) :=
      Finset.measurable_fun_prod I fun j _ => hm j
    exact h1.mul hprod
  have hg_meas : Measurable g := hg_meas0.mono (𝓕.le 0) le_rfl
  have hf_int : Integrable f P := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    have hprod : ‖(∏ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ))‖ ≤ 1 := by
      rw [norm_prod]
      have hcast : ∀ j ∈ I,
          ‖((valueIndicator Y τ χ B j ω : ℝ) : ℂ)‖ = |valueIndicator Y τ χ B j ω| := by
        intro j _; rw [Complex.norm_real, Real.norm_eq_abs]
      rw [Finset.prod_congr rfl hcast]
      refine Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => ?_
      have hval : valueIndicator Y τ χ B j ω = (if valueAtPair (Y j) (τ j) (χ j) ω ∈ B j then 1 else 0) := by
        simp only [valueIndicator, Set.indicator]
      rw [hval]
      split_ifs <;> simp
    calc ‖f ω‖ = ‖Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ))‖ *
          ‖(∏ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ))‖ := by
            simp [f]
      _ ≤ 1 * 1 := by
            gcongr
            show ‖Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ))‖ ≤ 1
            simp
      _ = 1 := by ring
  have hg_int : Integrable g P := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
    have hmb : ∀ᵐ ω ∂P, ∀ j ∈ I, 0 ≤ (μ j ω).real (B j) ∧ (μ j ω).real (B j) ≤ 1 :=
      (Finset.eventually_all I).2 fun j _ => by
        filter_upwards [hμ1 j] with ω hp
        let : IsProbabilityMeasure (μ j ω) := hp
        exact ⟨measureReal_nonneg, measureReal_le_one⟩
    filter_upwards [hqnonneg, hmb] with ω hqnn hmbω
    have hexp_le : Real.exp (-(1 / 2) * linCombCovLimit ρ Kf c ω) ≤ 1 := by
      have hle0 : -(1 / 2) * linCombCovLimit ρ Kf c ω ≤ 0 := by linarith
      simpa using Real.exp_le_exp.mpr hle0
    have hnormexp : ‖Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ))‖ ≤ 1 := by
      have h1 : Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) =
          (Real.exp (-(1 / 2) * linCombCovLimit ρ Kf c ω) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact hexp_le
    have hprod_le : ‖(∏ j ∈ I, (((μ j ω).real (B j) : ℝ) : ℂ))‖ ≤ 1 := by
      rw [norm_prod]
      have hcast : ∀ j ∈ I, ‖(((μ j ω).real (B j) : ℝ) : ℂ)‖ = (μ j ω).real (B j) := by
        intro j hj
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmbω j hj).1]
      rw [Finset.prod_congr rfl hcast]
      exact Finset.prod_le_one₀ (fun j hj => (hmbω j hj).1) (fun j hj => (hmbω j hj).2)
    calc ‖g ω‖ = ‖Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ))‖ *
          ‖(∏ j ∈ I, (((μ j ω).real (B j) : ℝ) : ℂ))‖ := by simp [g]
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := by ring
  refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (m := 𝓕 0) (m₀ := m) (𝓕.le 0)
    hf_int (fun s _ _ => hg_int.integrableOn) ?_ hg_meas0.aestronglyMeasurable).symm
  intro s hs _
  have hsm : MeasurableSet s := (𝓕.le 0) s hs
  let Zs : Ω → ℝ := s.indicator (fun _ : Ω => (1 : ℝ))
  have hZs : Measurable[𝓕 0] Zs := measurable_const.indicator hs
  have hZCs : ∀ᵐ ω ∂P, |Zs ω| ≤ 1 := Filter.Eventually.of_forall fun ω => by
    by_cases hω : ω ∈ s <;> simp [Zs, hω]
  have h := integral_complex_exp_mul_prod_valueIndicator_eq (h𝓕 := h𝓕) (hQ := hQ)
    (hJ := hJ) (hJlim := hJlim) (hρ0 := hρ0) (hρ := hρ) (hη := hη) (hζ := hζ)
    (hfin := hfin) (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle)
    (Kf := Kf) (c := c) (I := I) (B := B) (hB := hB) (Z := Zs)
    (hZ := hZs) (hC0 := zero_le_one) (hZC := hZCs)
  have hLfun : (fun ω => (Zs ω : ℂ) * Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) *
      (∏ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ))) = s.indicator f := by
    funext ω
    by_cases hω : ω ∈ s <;> simp [Zs, f, Set.indicator, hω]
  have hRfun : (fun ω => (Zs ω : ℂ) * Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) *
      (∏ j ∈ I, (((μ j ω).real (B j) : ℝ) : ℂ))) = s.indicator g := by
    funext ω
    by_cases hω : ω ∈ s <;> simp [Zs, g, Set.indicator, hω]
  rw [hLfun, integral_indicator hsm, hRfun, integral_indicator hsm] at h
  exact h.symm

/-- The conditional probability of a finite intersection of transformed marker events factorizes. -/
private lemma condExp_indicator_iInter_eq
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (I : Finset J) (B : ∀ j, Set (S j)) (hB : ∀ j, MeasurableSet (B j)) :
    P⟦⋂ j ∈ I, {ω | valueAtPair (Y j) (τ j) (χ j) ω ∈ B j} | 𝓕 0⟧ =ᵐ[P]
      fun ω => ∏ j ∈ I, (μ j ω).real (B j) := by
  have h := condExp_prod_valueIndicator (h𝓕 := h𝓕) (hη := hη) (hζ := hζ) (hfin := hfin)
    (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle) (I := I) (B := B) (hB := hB)
  have hfun : (fun ω => ∏ j ∈ I, valueIndicator Y τ χ B j ω) =ᵐ[P]
      (⋂ j ∈ I, {ω | valueAtPair (Y j) (τ j) (χ j) ω ∈ B j}).indicator (fun _ : Ω => (1 : ℝ)) :=
    Filter.Eventually.of_forall fun ω => prod_valueIndicator_eq_indicator_iInter Y τ χ B I ω
  have hce := condExp_congr_ae (μ := P) (m := 𝓕 0) hfun
  exact hce.symm.trans h

/-- Conditional characteristic function of a finite linear combination of the terminal variables. -/
private lemma condExp_complex_exp_terminal
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j))
    (hJ : ∀ t i, IsStochasticIntegral 𝓕 P (fun r ω ↦ M r ω i) (U t i) (Jst t i))
    (hJlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ ∑ i : Fin d, Jst t i u ω) atTop (𝓝 (X t ω)))
    (hρ0 : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hρ : ∀ s t, ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i : Fin d, ∑ j : Fin d,
        finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω)
      atTop (𝓝 (ρ s t ω)))
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (Kf : Finset T) (c : T → ℝ) :
    P[fun ω => Complex.exp (Complex.I * (linCombTerminal X Kf c ω : ℂ)) | 𝓕 0] =ᵐ[P]
      fun ω => Complex.exp (-(1 / 2) * (linCombCovLimit ρ Kf c ω : ℂ)) := by
  classical
  have h := condExp_complex_exp_mul_prod_valueIndicator (h𝓕 := h𝓕) (hQ := hQ) (hJ := hJ)
    (hJlim := hJlim) (hρ0 := hρ0) (hρ := hρ) (hη := hη) (hζ := hζ) (hfin := hfin)
    (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle) (Kf := Kf) (c := c)
    (I := ∅) (B := fun _ => Set.univ) (hB := fun _ => MeasurableSet.univ)
  simpa using h

/-- The π-system of finite intersections of transformed-marker events. -/
private noncomputable def gammaCylinders (Y : ∀ j, ℝ≥0 → Ω → K j → S j)
    (τ : J → Ω → WithTop ℝ≥0) (χ : ∀ j, Ω → K j) (I : Finset J) : Set (Set Ω) :=
  {H | ∃ B : ∀ j, Set (S j), (∀ j, MeasurableSet (B j)) ∧
    H = ⋂ j ∈ I, {ω | valueAtPair (Y j) (τ j) (χ j) ω ∈ B j}}

/-- [kallenberg2021], proof of Proposition 19.15: conditional independence of the terminal variable
of a linear combination from the transformed marks, against the cylinder σ-field of a finite set of
indices. -/
private theorem condIndepField_X_gamma
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j))
    (hJ : ∀ t i, IsStochasticIntegral 𝓕 P (fun r ω ↦ M r ω i) (U t i) (Jst t i))
    (hJlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ ∑ i : Fin d, Jst t i u ω) atTop (𝓝 (X t ω)))
    (hρ0 : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hρ : ∀ s t, ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i : Fin d, ∑ j : Fin d,
        finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω)
      atTop (𝓝 (ρ s t ω)))
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j))
    (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst)
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) (hμ : ∀ j, Measurable[𝓕 0] (μ j))
    (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (hXmeas : ∀ t, Measurable (X t)) (I : Finset J) :
    CondIndepField (𝓕 0) (MeasurableSpace.comap (fun ω (t : T) ↦ X t ω) inferInstance)
      (MeasurableSpace.generateFrom (gammaCylinders (J := J) (K := K) (S := S) Y τ χ I)) P := by
  classical
  refine condIndepField_of_forall_condExp (𝓖 := 𝓕 0) (𝓗 :=
    MeasurableSpace.generateFrom (gammaCylinders (J := J) (K := K) (S := S) Y τ χ I))
    (𝒞 := gammaCylinders (J := J) (K := K) (S := S) Y τ χ I) (𝓕.le 0) ?_ hXmeas ?_ rfl ?_
  · -- generated σ-field contained in ambient one
    refine MeasurableSpace.generateFrom_le ?_
    rintro H ⟨B, hB, rfl⟩
    have hγmeas : ∀ j, Measurable (fun ω ↦ valueAtPair (Y j) (τ j) (χ j) ω) := fun j =>
      Kallenberg.Internal.Discounted.measurable_valueAtPair_of_isPredictableOnMarks (E := S j)
        h𝓕 (hη j) (hY j) (hfin j)
    refine MeasurableSet.biInter I.finite_toSet.countable fun j hj => ?_
    exact hγmeas j (hB j)
  · -- π-system
    rintro H1 ⟨B1, hB1, rfl⟩ H2 ⟨B2, hB2, rfl⟩ _
    refine ⟨fun j => B1 j ∩ B2 j, fun j => (hB1 j).inter (hB2 j), ?_⟩
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      exact ⟨h1 j hj, h2 j hj⟩
    · intro h
      exact ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩
  · intro Jf c H hH
    rcases hH with ⟨B, hB, rfl⟩
    let Hset : Set Ω := ⋂ j ∈ I, {ω | valueAtPair (Y j) (τ j) (χ j) ω ∈ B j}
    have hpoint : ∀ ω,
        Complex.exp (Complex.I * (linCombTerminal X Jf c ω : ℂ)) *
          (∏ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (∑ t ∈ Jf, c t * X t ω : ℝ)) *
          Hset.indicator (fun _ : Ω => (1 : ℂ)) ω := by
      intro ω
      rw [show linCombTerminal X Jf c ω = ∑ t ∈ Jf, c t * X t ω from rfl]
      congr 1
      have hc : (∏ j ∈ I, ((valueIndicator Y τ χ B j ω : ℝ) : ℂ)) =
          ((∏ j ∈ I, valueIndicator Y τ χ B j ω : ℝ) : ℂ) :=
        (Complex.ofReal_prod I (fun j => valueIndicator Y τ χ B j ω)).symm
      rw [hc, prod_valueIndicator_eq_indicator_iInter Y τ χ B I ω]
      by_cases hmem : ω ∈ Hset
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; simp
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]; simp
    have hjoint := condExp_complex_exp_mul_prod_valueIndicator (h𝓕 := h𝓕) (hQ := hQ)
      (hJ := hJ) (hJlim := hJlim) (hρ0 := hρ0) (hρ := hρ) (hη := hη) (hζ := hζ)
      (hfin := hfin) (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle)
      (Kf := Jf) (c := c) (I := I) (B := B) (hB := hB)
    have hce_joint : P[fun ω => Complex.exp (Complex.I * (∑ t ∈ Jf, c t * X t ω : ℝ)) *
        Hset.indicator (fun _ : Ω => (1 : ℂ)) ω | 𝓕 0] =ᵐ[P]
        fun ω => Complex.exp (-(1 / 2) * (linCombCovLimit ρ Jf c ω : ℂ)) *
          (∏ j ∈ I, (((μ j ω).real (B j) : ℝ) : ℂ)) := by
      have hc := condExp_congr_ae (μ := P) (m := 𝓕 0)
        (Filter.Eventually.of_forall fun ω => hpoint ω)
      exact hc.symm.trans hjoint
    have hce_exp : P[fun ω => Complex.exp (Complex.I * (∑ t ∈ Jf, c t * X t ω : ℝ)) | 𝓕 0] =ᵐ[P]
        fun ω => Complex.exp (-(1 / 2) * (linCombCovLimit ρ Jf c ω : ℂ)) := by
      have h := condExp_complex_exp_terminal (h𝓕 := h𝓕) (hQ := hQ) (hJ := hJ) (hJlim := hJlim)
        (hρ0 := hρ0) (hρ := hρ) (hη := hη) (hζ := hζ) (hfin := hfin) (horth := horth)
        (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle) (Kf := Jf) (c := c)
      exact h
    have hce_H := condExp_indicator_iInter_eq (h𝓕 := h𝓕) (hη := hη) (hζ := hζ) (hfin := hfin)
      (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle) (I := I) (B := B) (hB := hB)
    have hce_H' : P⟦Hset | 𝓕 0⟧ =ᵐ[P] fun ω => ∏ j ∈ I, (μ j ω).real (B j) := hce_H
    have hrhs : (fun ω => (P[fun ω => Complex.exp (Complex.I * (∑ t ∈ Jf, c t * X t ω : ℝ)) | 𝓕 0]) ω *
        ↑((P[Hset.indicator (fun _ : Ω => (1 : ℝ)) | 𝓕 0]) ω)) =ᵐ[P]
        fun ω => Complex.exp (-(1 / 2) * (linCombCovLimit ρ Jf c ω : ℂ)) *
          (∏ j ∈ I, (((μ j ω).real (B j) : ℝ) : ℂ)) := by
      filter_upwards [hce_exp, hce_H'] with ω h1 h2
      rw [h1, h2, Complex.ofReal_prod I (fun j => (μ j ω).real (B j))]
    exact hce_joint.trans hrhs.symm

end Localization

section Target

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
  {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Q : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
  {U : T → Fin d → ℝ≥0 → Ω → ℝ} {ρ : T → T → Ω → ℝ}

/-- [kallenberg2021], Proposition 19.15: conditional reduction for discounted compensators. -/
theorem hasConditionalLaw_and_isConditionallyCenteredGaussian (h𝓕 : 𝓕.IsCompleteFor P) {J : Type*}
    {K S : J → Type*} [∀ j, MeasurableSpace (K j)] [∀ j, Bornology (K j)]
    [∀ j, LocalizedSpace (K j)] [∀ j, MeasurableSpace (S j)]
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j))
    {τ : J → Ω → WithTop ℝ≥0} {χ : ∀ j, Ω → K j} {η ζ : ∀ j, Ω → Measure (ℝ≥0 × K j)}
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (τ j) (χ j)) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (τ j) (η j) (ζ j)) (hfin : ∀ j, ∀ᵐ ω ∂P, τ j ω < ⊤)
    (horth : IsOrthogonalTimes P τ fun j ω ↦ (η j ω).fst) {Y : ∀ j, ℝ≥0 → Ω → K j → S j}
    (hY : ∀ j, IsPredictableOnMarks 𝓕 (Y j)) {μ : ∀ j, Ω → Measure (S j)}
    (hμ : ∀ j, Measurable[𝓕 0] (μ j)) (hμ1 : ∀ j, ∀ᵐ ω ∂P, IsProbabilityMeasure (μ j ω))
    (hle : ∀ j, ∀ᵐ ω ∂P, (ζ j ω).map (fun q ↦ Y j q.1 ω q.2) ≤ μ j ω)
    (hρ0 : ∀ s t, Measurable[𝓕 0] (ρ s t))
    (hρ : ∀ s t, ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i, ∑ j, finiteVariationIntegral (fun r ω ↦ U s i r ω * U t j r ω) (Q i j) u ω)
      atTop (𝓝 (ρ s t ω)))
    {X : T → Ω → ℝ} (hX : ∀ t, IsTerminalIntegral 𝓕 P (fun i r ω ↦ M r ω i) (U t) (X t)) :
    iCondIndepField (𝓕 0) (fun o : Option J ↦ o.elim (MeasurableSpace.comap (fun ω t ↦ X t ω) inferInstance)
      fun j ↦ MeasurableSpace.comap (valueAtPair (Y j) (τ j) (χ j)) inferInstance) P ∧
      (∀ j, HasConditionalLaw (𝓕 0) (valueAtPair (Y j) (τ j) (χ j)) (μ j) P) ∧
        IsConditionallyCenteredGaussian (𝓕 0) X ρ P := by
  classical
  choose Jst hJt using hX
  have hJ : ∀ t i, IsStochasticIntegral 𝓕 P (fun r ω ↦ M r ω i) (U t i) (Jst t i) :=
    fun t i => (hJt t).1 i
  have hJlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ ∑ i : Fin d, Jst t i u ω) atTop (𝓝 (X t ω)) :=
    fun t => (hJt t).2
  have hXmeas : ∀ t, Measurable (X t) := fun t =>
    measurable_terminal_of_isStochasticIntegral (𝓕 := 𝓕) (P := P) h𝓕
      (ι := Fin d) (M := fun i r ω ↦ M r ω i) (U := fun i ↦ U t i)
      (Jst := Jst t) (x := X t) (hJ t) (hJlim t)
  have hLaw : ∀ j, HasConditionalLaw (𝓕 0) (valueAtPair (Y j) (τ j) (χ j)) (μ j) P := fun j =>
    hasConditionalLaw_valueAtPair (Y := Y) (τ := τ) (χ := χ) h𝓕 hη hζ hfin horth hY hμ hμ1 hle j
  have hGauss : IsConditionallyCenteredGaussian (𝓕 0) X ρ P := by
    refine ⟨fun t => (hXmeas t).aemeasurable, ?_⟩
    intro Jf c
    have h := condExp_complex_exp_mul_prod_valueIndicator (h𝓕 := h𝓕) (hQ := hQ) (hJ := hJ)
      (hJlim := hJlim) (hρ0 := hρ0) (hρ := hρ) (hη := hη) (hζ := hζ) (hfin := hfin)
      (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle) (Kf := Jf) (c := c)
      (I := ∅) (B := fun _ => Set.univ) (hB := fun _ => MeasurableSet.univ)
    simpa [linCombTerminal, linCombCovLimit, Finset.prod_empty] using h
  let γ : ∀ j, Ω → S j := fun j ω => valueAtPair (Y j) (τ j) (χ j) ω
  let Xall : Ω → T → ℝ := fun ω t => X t ω
  have hIndepX : ∀ I : Finset J, CondIndepField (𝓕 0)
      (MeasurableSpace.comap Xall inferInstance)
      (MeasurableSpace.generateFrom (gammaCylinders (J := J) (K := K) (S := S) Y τ χ I)) P :=
    fun I => condIndepField_X_gamma (h𝓕 := h𝓕) (hQ := hQ) (hJ := hJ) (hJlim := hJlim)
      (hρ0 := hρ0) (hρ := hρ) (hη := hη) (hζ := hζ) (hfin := hfin) (horth := horth)
      (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle) (hXmeas := hXmeas) I
  refine ⟨?_, hLaw, hGauss⟩
  intro s A hA
  by_cases hnone : none ∈ s
  · -- the index `none` belongs to the finite set
    let s' : Finset (Option J) := s.erase none
    have hInj : Set.InjOn (Option.some : J → Option J) (Option.some ⁻¹' ↑s') :=
      fun _ _ _ _ h => Option.some.inj h
    let I : Finset J := s'.preimage Option.some hInj
    have hIeq : ∀ j, j ∈ I ↔ some j ∈ s' := fun j => Finset.mem_preimage
    have hsome_s : ∀ j ∈ I, some j ∈ s := fun j hj => Finset.mem_of_mem_erase ((hIeq j).mp hj)
    let B : ∀ j, Set (S j) := fun j =>
      if hj : j ∈ I then
        Classical.choose (MeasurableSpace.measurableSet_comap.mp (hA (some j) (hsome_s j hj)))
      else Set.univ
    have hBmeas : ∀ j, MeasurableSet (B j) := by
      intro j; dsimp [B]; split_ifs with hj
      · exact (Classical.choose_spec (MeasurableSpace.measurableSet_comap.mp
          (hA (some j) (hsome_s j hj)))).1
      · exact MeasurableSet.univ
    have hBpre : ∀ j (hj : j ∈ I), γ j ⁻¹' B j = A (some j) := by
      intro j hj; dsimp [B]; rw [dite_eq_left hj]
      exact (Classical.choose_spec (MeasurableSpace.measurableSet_comap.mp
        (hA (some j) (hsome_s j hj)))).2
    let H : Set Ω := ⋂ j ∈ I, {ω | γ j ω ∈ B j}
    have hHmem : H ∈ gammaCylinders (J := J) (K := K) (S := S) Y τ χ I :=
      ⟨B, hBmeas, rfl⟩
    have hHmeas : MeasurableSet[MeasurableSpace.generateFrom
        (gammaCylinders (J := J) (K := K) (S := S) Y τ χ I)] H :=
      MeasurableSpace.measurableSet_generateFrom hHmem
    have hA_none : MeasurableSet[MeasurableSpace.comap Xall inferInstance] (A none) :=
      hA none hnone
    have hCI := (hIndepX I) (A none) H hA_none hHmeas
    have hHeq : H = ⋂ o ∈ s', A o := by
      ext ω
      simp only [H, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h o ho
        rcases o with _ | j
        · exact absurd ho (Finset.notMem_erase none s)
        · have hj : j ∈ I := (hIeq j).mpr ho
          have hmem : ω ∈ γ j ⁻¹' B j := h j hj
          rwa [hBpre j hj] at hmem
      · intro h j hj
        have hmem : ω ∈ A (some j) := h (some j) ((hIeq j).mp hj)
        rw [← hBpre j hj] at hmem
        exact hmem
    have hs_eq : s = insert none s' := (Finset.insert_erase hnone).symm
    have hInter_s : (⋂ o ∈ s, A o) = A none ∩ H := by
      rw [hs_eq, hHeq]
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert]
      constructor
      · intro h
        exact ⟨h none (Or.inl rfl), fun o ho => h o (Or.inr ho)⟩
      · rintro ⟨h0, hs'⟩ o ho
        rcases ho with rfl | ho
        · exact h0
        · exact hs' o ho
    have hHcond : P⟦H | 𝓕 0⟧ =ᵐ[P] fun ω => ∏ o ∈ s', (P⟦A o | 𝓕 0⟧) ω := by
      have h1 : P⟦H | 𝓕 0⟧ =ᵐ[P] fun ω => ∏ j ∈ I, (μ j ω).real (B j) :=
        condExp_indicator_iInter_eq (h𝓕 := h𝓕) (hη := hη) (hζ := hζ) (hfin := hfin)
          (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle) (I := I) (B := B)
          (hB := hBmeas)
      have hsing : ∀ᵐ ω ∂P, ∀ j ∈ I, (μ j ω).real (B j) = (P⟦A (some j) | 𝓕 0⟧) ω :=
        (Finset.eventually_all I).2 fun j hj => by
          have hce : P⟦γ j ⁻¹' B j | 𝓕 0⟧ =ᵐ[P] fun ω => (μ j ω).real (B j) :=
            (hLaw j).condExp_eq (B j) (hBmeas j)
          rw [hBpre j hj] at hce
          exact hce.symm
      have h2 : (fun ω => ∏ j ∈ I, (μ j ω).real (B j)) =ᵐ[P]
          fun ω => ∏ j ∈ I, (P⟦A (some j) | 𝓕 0⟧) ω := by
        filter_upwards [hsing] with ω hω
        exact Finset.prod_congr rfl fun j hj => hω j hj
      have h3 : (fun ω => ∏ j ∈ I, (P⟦A (some j) | 𝓕 0⟧) ω) =
          fun ω => ∏ o ∈ s', (P⟦A o | 𝓕 0⟧) ω := by
        funext ω
        have hpre := Finset.prod_preimage Option.some s' hInj
          (fun o => (P⟦A o | 𝓕 0⟧) ω) (by
            intro o ho hnot
            rcases o with _ | j
            · exact absurd ho (Finset.notMem_erase none s)
            · exact absurd ⟨j, rfl⟩ hnot)
        simpa using hpre
      exact (h1.trans h2).trans (Filter.Eventually.of_forall fun ω => by simpa using congrFun h3 ω)
    have hStep2 : P⟦A none | 𝓕 0⟧ * P⟦H | 𝓕 0⟧ =ᵐ[P]
        fun ω => (P⟦A none | 𝓕 0⟧) ω * ∏ o ∈ s', (P⟦A o | 𝓕 0⟧) ω := by
      filter_upwards [hHcond] with ω hω
      rw [Pi.mul_apply, hω]
    have hStep3 : (fun ω => (P⟦A none | 𝓕 0⟧) ω * ∏ o ∈ s', (P⟦A o | 𝓕 0⟧) ω) =
        fun ω => ∏ o ∈ s, (P⟦A o | 𝓕 0⟧) ω := by
      funext ω
      rw [← Finset.mul_prod_erase s (fun o => (P⟦A o | 𝓕 0⟧) ω) hnone]
    rw [hInter_s]
    exact hCI.trans (hStep2.trans (Filter.Eventually.of_forall fun ω => by simpa using congrFun hStep3 ω))
  · -- none is not in the finite set
    have hInj : Set.InjOn (Option.some : J → Option J) (Option.some ⁻¹' ↑s) :=
      fun _ _ _ _ h => Option.some.inj h
    let I : Finset J := s.preimage Option.some hInj
    have hIeq : ∀ j, j ∈ I ↔ some j ∈ s := fun j => Finset.mem_preimage
    let B : ∀ j, Set (S j) := fun j =>
      if hj : j ∈ I then
        Classical.choose (MeasurableSpace.measurableSet_comap.mp (hA (some j) ((hIeq j).mp hj)))
      else Set.univ
    have hBmeas : ∀ j, MeasurableSet (B j) := by
      intro j; dsimp [B]; split_ifs with hj
      · exact (Classical.choose_spec (MeasurableSpace.measurableSet_comap.mp
          (hA (some j) ((hIeq j).mp hj)))).1
      · exact MeasurableSet.univ
    have hBpre : ∀ j (hj : j ∈ I), γ j ⁻¹' B j = A (some j) := by
      intro j hj; dsimp [B]; rw [dite_eq_left hj]
      exact (Classical.choose_spec (MeasurableSpace.measurableSet_comap.mp
        (hA (some j) ((hIeq j).mp hj)))).2
    have hseteq : (⋂ j ∈ I, {ω | γ j ω ∈ B j}) = ⋂ o ∈ s, A o := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h o ho
        rcases o with _ | j
        · exact absurd ho hnone
        · have hj : j ∈ I := (hIeq j).mpr ho
          have hmem : ω ∈ γ j ⁻¹' B j := h j hj
          rwa [hBpre j hj] at hmem
      · intro h j hj
        have hmem : ω ∈ A (some j) := h (some j) ((hIeq j).mp hj)
        rw [← hBpre j hj] at hmem
        exact hmem
    have hHcond : P⟦⋂ j ∈ I, {ω | γ j ω ∈ B j} | 𝓕 0⟧ =ᵐ[P]
        fun ω => ∏ j ∈ I, (μ j ω).real (B j) :=
      condExp_indicator_iInter_eq (h𝓕 := h𝓕) (hη := hη) (hζ := hζ) (hfin := hfin)
        (horth := horth) (hY := hY) (hμ := hμ) (hμ1 := hμ1) (hle := hle) (I := I) (B := B)
        (hB := hBmeas)
    have hsing : ∀ᵐ ω ∂P, ∀ j ∈ I, (μ j ω).real (B j) = (P⟦A (some j) | 𝓕 0⟧) ω :=
      (Finset.eventually_all I).2 fun j hj => by
        have hce : P⟦γ j ⁻¹' B j | 𝓕 0⟧ =ᵐ[P] fun ω => (μ j ω).real (B j) :=
          (hLaw j).condExp_eq (B j) (hBmeas j)
        rw [hBpre j hj] at hce
        exact hce.symm
    have h2 : (fun ω => ∏ j ∈ I, (μ j ω).real (B j)) =ᵐ[P]
        fun ω => ∏ j ∈ I, (P⟦A (some j) | 𝓕 0⟧) ω := by
      filter_upwards [hsing] with ω hω
      exact Finset.prod_congr rfl fun j hj => hω j hj
    have h3 : (fun ω => ∏ j ∈ I, (P⟦A (some j) | 𝓕 0⟧) ω) =
        fun ω => ∏ o ∈ s, (P⟦A o | 𝓕 0⟧) ω := by
      funext ω
      have hpre := Finset.prod_preimage Option.some s hInj
        (fun o => (P⟦A o | 𝓕 0⟧) ω) (by
          intro o ho hnot
          rcases o with _ | j
          · exact absurd ho hnone
          · exact absurd ⟨j, rfl⟩ hnot)
      simpa using hpre
    have hAeq : P⟦⋂ o ∈ s, A o | 𝓕 0⟧ = P⟦⋂ j ∈ I, {ω | γ j ω ∈ B j} | 𝓕 0⟧ := by
      rw [hseteq]
    rw [hAeq]
    exact hHcond.trans (h2.trans (Filter.Eventually.of_forall fun ω => by simpa using congrFun h3 ω))

end Target

end Kallenberg.Internal.BrownianCalculus
