/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.LocalTimePotential
public import Kallenberg.Internal.LocalTime.FunctionalFromPotential
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus

/-! # Auxiliary results ([kallenberg2021], 29.24 (ii): two local times at a point are proportional)

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditiveLocalTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace ProbabilityTheory

/-- [kallenberg2021], before Lemma 29.19: a nonnegative multiple of a continuous additive functional
is a continuous additive functional. -/
theorem IsContinuousAdditiveFunctional.const_mul {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω}
    {P : Kernel E Ω} {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω} {ζ : Ω → WithTop ℝ≥0}
    {A : ℝ≥0 → Ω → ℝ} (hA : IsContinuousAdditiveFunctional P 𝓕 θ ζ A) {c : ℝ} (hc : 0 ≤ c) :
    IsContinuousAdditiveFunctional P 𝓕 θ ζ (fun t ω ↦ c * A t ω) where
  adapted t := (hA.adapted t).const_mul c
  ae_zero x := by
    filter_upwards [hA.ae_zero x] with ω hω
    simp [hω]
  ae_monotone x := by
    filter_upwards [hA.ae_monotone x] with ω hω
    exact hω.const_mul hc
  ae_continuous x := by
    filter_upwards [hA.ae_continuous x] with ω hω
    exact hω.const_mul c
  ae_eq_of_lifetime_le x := by
    filter_upwards [hA.ae_eq_of_lifetime_le x] with ω hω s t hs hst
    rw [hω s t hs hst]
  ae_add x s := by
    filter_upwards [hA.ae_add x s] with ω hω t hs
    rw [hω t hs, mul_add]

end ProbabilityTheory

namespace Kallenberg.Internal.LocalTime

/-- [kallenberg2021], before Lemma 29.19: the `α`-potential of a nonnegative multiple of a path is
the multiple of its `α`-potential. -/
theorem additivePotential_const_mul {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω}
    {P : Kernel E Ω} {A : ℝ≥0 → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (α : ℝ≥0) (x : E)
    (hmono : ∀ y, ∀ᵐ ω ∂P y, Monotone fun t ↦ A t ω)
    (hcont : ∀ y, ∀ᵐ ω ∂P y, Continuous fun t ↦ A t ω) :
    additivePotential P (fun t ω ↦ c * A t ω) α x = ENNReal.ofReal c * additivePotential P A α x := by
  unfold additivePotential
  calc
    ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) ∂pathMeasure (fun t ↦ c * A t ω) ∂P x
        = ∫⁻ ω, ENNReal.ofReal c *
            (∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) ∂pathMeasure (fun t ↦ A t ω)) ∂P x := by
          refine lintegral_congr_ae ?_
          filter_upwards [hmono x, hcont x] with ω hm hcω
          rw [Kallenberg.Internal.StochasticCalculus.pathMeasure_const_mul hm hcω.isRightContinuous hc,
            lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal c *
          ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) ∂pathMeasure (fun t ↦ A t ω) ∂P x :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

section LocalTime

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- If the unit potential of a continuous path measure vanishes and the path starts at `0`, is
nondecreasing and continuous, then the path is identically `0`. -/
private lemma eq_zero_of_lintegral_exp_neg_pathMeasure_eq_zero {f : ℝ≥0 → ℝ}
    (hmono : Monotone f) (hcont : Continuous f) (h0 : f 0 = 0)
    (hint : ∫⁻ t, ENNReal.ofReal (Real.exp (-((1 : ℝ≥0) * t))) ∂pathMeasure f = 0) :
    ∀ t, f t = 0 := by
  by_contra h
  rw [not_forall] at h
  obtain ⟨t0, ht0⟩ := h
  have hnonneg : 0 ≤ f t0 := by
    simpa [h0] using hmono zero_le
  have hpos : 0 < f t0 := lt_of_le_of_ne hnonneg (Ne.symm ht0)
  have hmass : pathMeasure f (Set.Ioc 0 t0) = ENNReal.ofReal (f t0) := by
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hmono hcont.isRightContinuous).1 0 t0, h0, sub_zero]
  have hmass_pos : 0 < pathMeasure f (Set.Ioc 0 t0) := by
    rw [hmass]
    exact ENNReal.ofReal_pos.mpr hpos
  let c0 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((1 : ℝ≥0) * t0)))
  have hc0_pos : 0 < c0 := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hw_ge : ∀ t ∈ Set.Ioc 0 t0,
      c0 ≤ ENNReal.ofReal (Real.exp (-((1 : ℝ≥0) * t))) := by
    intro t ht
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hleR : (t : ℝ) ≤ (t0 : ℝ) := NNReal.coe_le_coe.2 ht.2
    push_cast
    linarith
  have hle0 : c0 * pathMeasure f (Set.Ioc 0 t0) ≤ 0 := by
    rw [← hint]
    calc c0 * pathMeasure f (Set.Ioc 0 t0)
        = ∫⁻ t in Set.Ioc 0 t0, c0 ∂pathMeasure f := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ t in Set.Ioc 0 t0, ENNReal.ofReal (Real.exp (-((1 : ℝ≥0) * t))) ∂pathMeasure f :=
            setLIntegral_mono' measurableSet_Ioc hw_ge
      _ ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (-((1 : ℝ≥0) * t))) ∂pathMeasure f :=
            setLIntegral_le_lintegral _ _
  have hposprod : 0 < c0 * pathMeasure f (Set.Ioc 0 t0) :=
    ENNReal.mul_pos hc0_pos.ne' hmass_pos.ne'
  exact absurd (lt_of_lt_of_le hposprod hle0) (lt_irrefl 0)

omit [SecondCountableTopology S] [BorelSpace (OnePoint S)] in
/-- If the unit potential of a local time vanishes under a law, then the local time is identically
`0` almost surely under that law. -/
private lemma ae_forall_eq_zero_of_additivePotential_one_eq_zero {a : S} {L : ℝ≥0 → FellerPath S → ℝ}
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1)
      (fun t ω ↦ ω.1 t) (a : OnePoint S) L)
    (x : OnePoint S) (hzero : additivePotential Q L 1 x = 0) :
    ∀ᵐ ω ∂Q x, ∀ t, L t ω = 0 := by
  have hLa := hL.isPerfectAdditiveFunctional.adapted
  have hAmeas : ∀ t, Measurable (L t) := fun t => (hLa t).mono ((fellerFiltration S).le t) le_rfl
  obtain ⟨R, hRmeas, hRreg, hRL⟩ := exists_measurable_regular_version hAmeas
  have hreg : ∀ y : OnePoint S, ∀ᵐ ω ∂Q y, L 0 ω = 0 ∧ Monotone (fun t ↦ L t ω) ∧
      Continuous (fun t ↦ L t ω) := by
    intro y
    filter_upwards [hL.isPerfectAdditiveFunctional.ae_zero y,
      hL.isPerfectAdditiveFunctional.ae_monotone y,
      hL.isPerfectAdditiveFunctional.ae_continuous y] with ω h0 hm hc
    exact ⟨h0, hm, hc⟩
  have hzeroR : additivePotential Q R 1 x = 0 :=
    (additivePotential_eq_of_regular_version hRL hreg 1 x).symm.trans hzero
  unfold additivePotential at hzeroR
  have hmonoR : ∀ ω, Monotone fun t ↦ R t ω := fun ω => (hRreg ω).2.1
  let w : ℝ≥0 × FellerPath S → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (-((1 : ℝ≥0) * p.1)))
  have hwmeas : Measurable w := by
    unfold w
    fun_prop
  have hFmeas : Measurable fun ω : FellerPath S =>
      ∫⁻ t, w (t, ω) ∂pathMeasure (fun t ↦ R t ω) :=
    measurable_lintegral_pathMeasure hmonoR hRmeas hwmeas
  have hFzero : ∀ᵐ ω ∂Q x, (∫⁻ t, w (t, ω) ∂pathMeasure (fun t ↦ R t ω)) = 0 := by
    have h := (lintegral_eq_zero_iff hFmeas).1 hzeroR
    filter_upwards [h] with ω hω
    exact hω
  filter_upwards [hFzero, hreg x] with ω hFω hregω
  have hRzero : ∀ t, R t ω = 0 := by
    refine eq_zero_of_lintegral_exp_neg_pathMeasure_eq_zero (hRreg ω).2.1 (hRreg ω).2.2 (hRreg ω).1 ?_
    simpa [w] using hFω
  have hRLω : ∀ t, R t ω = L t ω := hRL ω hregω.1 hregω.2.1 hregω.2.2
  intro t
  rw [← hRLω t]
  exact hRzero t

/-- The unit potential of a local time at its starting point is nonzero. -/
private lemma additivePotential_one_ne_zero_of_isAdditiveLocalTime (hQ : IsFellerFamily T Q) {a : S}
    {L : ℝ≥0 → FellerPath S → ℝ}
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1)
      (fun t ω ↦ ω.1 t) (a : OnePoint S) L) :
    additivePotential Q L 1 (a : OnePoint S) ≠ 0 := by
  intro hu0
  apply hL.not_ae_zero
  intro x
  have hpotx : additivePotential Q L 1 x = 0 := by
    have h := (additivePotential_one_eq_mul_of_isAdditiveLocalTime hQ hL x).1
    rw [hu0, zero_mul] at h
    exact h
  exact ae_forall_eq_zero_of_additivePotential_one_eq_zero hL x hpotx

/-- [kallenberg2021], Theorem 29.24 (ii): two local times of a Feller process at the same point
`a ∈ S` are proportional: `L' = c L` almost surely, for a constant `c > 0` which is the same for all
starting points. -/
theorem exists_indistinguishable_mul_of_isAdditiveLocalTime (hQ : IsFellerFamily T Q) {a : S} {L L' : ℝ≥0 → FellerPath S → ℝ}
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) (a : OnePoint S) L)
    (hL' : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) (a : OnePoint S)
      L') :
    ∃ c : ℝ, 0 < c ∧ ∀ x, Indistinguishable (Q x) L' fun t ω ↦ c * L t ω := by
  set u : ℝ≥0∞ := additivePotential Q L 1 (a : OnePoint S)
  set u' : ℝ≥0∞ := additivePotential Q L' 1 (a : OnePoint S)
  have hu_ne_zero : u ≠ 0 := additivePotential_one_ne_zero_of_isAdditiveLocalTime hQ hL
  have hu_ne_top : u ≠ ∞ := (additivePotential_one_eq_mul_of_isAdditiveLocalTime hQ hL (a : OnePoint S)).2.ne
  have hu'_ne_zero : u' ≠ 0 := additivePotential_one_ne_zero_of_isAdditiveLocalTime hQ hL'
  have hu'_ne_top : u' ≠ ∞ := (additivePotential_one_eq_mul_of_isAdditiveLocalTime hQ hL' (a : OnePoint S)).2.ne
  set c : ℝ := (u' / u).toReal
  have hdiv_ne_top : u' / u ≠ ∞ := ENNReal.div_ne_top hu'_ne_top hu_ne_zero
  have hdiv_ne_zero : u' / u ≠ 0 := ENNReal.div_ne_zero.2 ⟨hu'_ne_zero, hu_ne_top⟩
  have hc_pos : 0 < c := ENNReal.toReal_pos hdiv_ne_zero hdiv_ne_top
  have hc_ofReal : ENNReal.ofReal c = u' / u := ENNReal.ofReal_toReal hdiv_ne_top
  have hpot_const : ∀ x : OnePoint S, additivePotential Q (fun t ω ↦ c * L t ω) 1 x =
      u' * (∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal
        (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω))) ∂Q x) := by
    intro x
    have hstep : additivePotential Q (fun t ω ↦ c * L t ω) 1 x =
        ENNReal.ofReal c * additivePotential Q L 1 x :=
      additivePotential_const_mul hc_pos.le 1 x hL.isPerfectAdditiveFunctional.ae_monotone
        hL.isPerfectAdditiveFunctional.ae_continuous
    rw [hstep, (additivePotential_one_eq_mul_of_isAdditiveLocalTime hQ hL x).1]
    have hmul : ENNReal.ofReal c * u = u' := by
      rw [hc_ofReal]
      exact ENNReal.div_mul_cancel hu_ne_zero hu_ne_top
    rw [← mul_assoc, hmul]
  have hAB : ∀ x : S, additivePotential Q L' 1 x = additivePotential Q (fun t ω ↦ c * L t ω) 1 x := by
    intro x
    rw [hpot_const (x : OnePoint S), (additivePotential_one_eq_mul_of_isAdditiveLocalTime hQ hL' (x : OnePoint S)).1]
  have hfin : ∀ x : S, additivePotential Q L' 1 x < ∞ :=
    fun x => (additivePotential_one_eq_mul_of_isAdditiveLocalTime hQ hL' (x : OnePoint S)).2
  refine ⟨c, hc_pos, fun x => ?_⟩
  exact indistinguishable_of_additivePotential_eq_of_isFellerFamily hQ
    hL'.isPerfectAdditiveFunctional.toIsContinuousAdditiveFunctional
    (IsContinuousAdditiveFunctional.const_mul hL.isPerfectAdditiveFunctional.toIsContinuousAdditiveFunctional hc_pos.le)
    1 hAB hfin x

end LocalTime

end Kallenberg.Internal.LocalTime
