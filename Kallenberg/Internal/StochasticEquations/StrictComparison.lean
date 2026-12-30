/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
public import Kallenberg.Internal.StochasticEquations.LinearEquations
public import Kallenberg.Internal.BrownianCalculus.BrownianLinear
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Strict comparison

Used for the statements of `Kallenberg.StochasticEquations.PathwiseComparison`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open ContinuousMap
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.BrownianCalculus

namespace Kallenberg.Internal.StochasticEquations

/-- A deterministic comparison lemma: if `φ` is continuous on `[0, ∞)`, `R(t) = R(0) + ∫_0^t φ`,
`R(0) ≥ 0`, and `φ(t) > 0` whenever `R(t) = 0`, then `R` is positive on `(0, ∞)`. -/
theorem pos_of_deriv_pos_at_zeros {φ R : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Ici 0))
    (hRcont : ContinuousOn R (Set.Ici 0))
    (hR : ∀ t : ℝ, 0 ≤ t → R t = R 0 + ∫ x in (0 : ℝ)..t, φ x)
    (hR0 : 0 ≤ R 0) (hzero : ∀ t : ℝ, 0 ≤ t → R t = 0 → 0 < φ t) :
    ∀ t : ℝ, 0 < t → 0 < R t := by
  -- Integrability of `φ` on intervals in `[0, ∞)`.
  have hintφ : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable φ volume a b := by
    intro a b ha hab
    refine (hφ.mono ?_).intervalIntegrable
    intro x hx
    rw [Set.mem_Ici]
    exact ha.trans (by
      have := hx
      rw [Set.uIcc_of_le hab] at this
      exact this.1)
  -- Positivity of `R` on a right-neighbourhood of `0`.
  have hδ : ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → 0 < R t := by
    rcases lt_or_eq_of_le hR0 with hR0pos | hR0eq
    · obtain ⟨δ, hδpos, hδ⟩ :=
        (Metric.continuousWithinAt_iff.1 (hRcont 0 (Set.mem_Ici.mpr le_rfl)))
          (R 0 / 2) (half_pos hR0pos)
      refine ⟨δ, hδpos, fun t ht0 htδ => ?_⟩
      have hmem : t ∈ Set.Ici (0 : ℝ) := le_of_lt ht0
      have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
        exact htδ
      have hb := hδ hmem hdist
      rw [Real.dist_eq] at hb
      have hlt := (abs_lt.mp hb).1
      linarith
    · have hR0eq' : R 0 = 0 := hR0eq.symm
      have hφ0 : 0 < φ 0 := hzero 0 le_rfl hR0eq'
      obtain ⟨δ, hδpos, hδ⟩ :=
        (Metric.continuousWithinAt_iff.1 (hφ 0 (Set.mem_Ici.mpr le_rfl)))
          (φ 0 / 2) (half_pos hφ0)
      refine ⟨δ, hδpos, fun t ht0 htδ => ?_⟩
      have hmem : t ∈ Set.Ici (0 : ℝ) := le_of_lt ht0
      have hlower : ∀ x ∈ Set.Icc (0 : ℝ) t, φ 0 / 2 ≤ φ x := by
        intro x hx
        have hdist : dist x 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
          exact hx.2.trans_lt htδ
        have hb := hδ (Set.mem_Ici.mpr hx.1) hdist
        rw [Real.dist_eq] at hb
        have hlt := (abs_lt.mp hb).1
        linarith
      have hint_const : IntervalIntegrable (fun _ : ℝ => φ 0 / 2) volume 0 t :=
        intervalIntegrable_const
      have hint_f : IntervalIntegrable φ volume 0 t := hintφ le_rfl (le_of_lt ht0)
      have hmono : ∫ x in (0 : ℝ)..t, (φ 0 / 2) ≤ ∫ x in (0 : ℝ)..t, φ x :=
        intervalIntegral.integral_mono_on (le_of_lt ht0) hint_const hint_f hlower
      have hconstval : ∫ x in (0 : ℝ)..t, (φ 0 / 2) = t * (φ 0 / 2) := by
        rw [intervalIntegral.integral_const]
        simp [smul_eq_mul]
      rw [hR t (le_of_lt ht0), hR0eq', zero_add]
      have hpos : 0 < t * (φ 0 / 2) := mul_pos ht0 (half_pos hφ0)
      have hpos_const : 0 < ∫ x in (0 : ℝ)..t, (φ 0 / 2) := by
        rw [hconstval]
        exact hpos
      exact lt_of_lt_of_le hpos_const hmono
  obtain ⟨δ, hδpos, hδ⟩ := hδ
  by_contra hnot
  push Not at hnot
  obtain ⟨t, ht0, hRtle⟩ := hnot
  let S : Set ℝ := {s : ℝ | 0 < s ∧ R s ≤ 0}
  have hSne : S.Nonempty := ⟨t, ht0, hRtle⟩
  have hSge : ∀ s ∈ S, δ ≤ s := by
    intro s hs
    by_contra hlt
    push Not at hlt
    have := hδ s hs.1 hlt
    linarith [hs.2]
  have hSclosed : IsClosed S := by
    have hS0 : IsClosed (Set.Ici (0 : ℝ) ∩ R ⁻¹' Set.Iic 0) :=
      hRcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
    have heq : S = (Set.Ici (0 : ℝ) ∩ R ⁻¹' Set.Iic 0) ∩ Set.Ici δ := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨le_of_lt hx.1, hx.2⟩, hSge x hx⟩
      · rintro ⟨⟨hx0, hxR⟩, hxδ⟩
        exact ⟨lt_of_lt_of_le hδpos hxδ, hxR⟩
    rw [heq]
    exact hS0.inter isClosed_Ici
  have hbdd : BddBelow S := ⟨δ, hSge⟩
  let s : ℝ := sInf S
  have hsS : s ∈ S := hSclosed.csInf_mem hSne hbdd
  have hs_pos : 0 < s := hsS.1
  have hRsle : R s ≤ 0 := hsS.2
  have hs_nhds : Set.Ici (0 : ℝ) ∈ 𝓝 s :=
    mem_of_superset (Ioi_mem_nhds hs_pos) (fun x hx => le_of_lt hx)
  have hRat : ContinuousAt R s := hRcont.continuousAt hs_nhds
  have hφat : ContinuousAt φ s := hφ.continuousAt hs_nhds
  -- `R s` cannot be strictly negative.
  have hRs0 : R s = 0 := by
    rcases lt_or_eq_of_le hRsle with hRneg | hReq
    · exfalso
      obtain ⟨η, hηpos, hη⟩ :=
        (Metric.continuousAt_iff.1 hRat) (-R s) (neg_pos.mpr hRneg)
      let ε : ℝ := min (η / 2) (s / 2)
      have hεpos : 0 < ε := lt_min (half_pos hηpos) (half_pos hs_pos)
      have hεη : ε < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hηpos)
      have hεs : ε < s := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hs_pos)
      let r : ℝ := s - ε
      have hr_pos : 0 < r := by linarith
      have hr_lt : r < s := by linarith
      have hdist : dist r s < η := by
        rw [Real.dist_eq, abs_of_neg (by linarith : r - s < 0)]
        linarith
      have hb := hη hdist
      rw [Real.dist_eq] at hb
      have hlt := (abs_lt.mp hb).2
      have hRr_neg : R r < 0 := by linarith
      have hrmem : r ∈ S := ⟨hr_pos, le_of_lt hRr_neg⟩
      have hle := csInf_le hbdd hrmem
      have : s ≤ r := by simpa [s] using hle
      linarith
    · exact hReq
  have hφs_pos : 0 < φ s := hzero s (le_of_lt hs_pos) hRs0
  -- Take `r < s` so that `φ` is bounded below by a positive constant on `[r, s]`.
  obtain ⟨η, hηpos, hη⟩ :=
    (Metric.continuousAt_iff.1 hφat) (φ s / 2) (half_pos hφs_pos)
  let ε : ℝ := min (η / 2) (s / 2)
  have hεpos : 0 < ε := lt_min (half_pos hηpos) (half_pos hs_pos)
  have hεη : ε < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hηpos)
  have hεs : ε < s := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hs_pos)
  let r : ℝ := s - ε
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < s := by linarith
  have hRr_pos : 0 < R r := by
    by_contra hle
    push Not at hle
    have hrmem : r ∈ S := ⟨hr_pos, hle⟩
    have hle' := csInf_le hbdd hrmem
    have : s ≤ r := by simpa [s] using hle'
    linarith
  have hint_r : IntervalIntegrable φ volume r s := hintφ (le_of_lt hr_pos) (le_of_lt hr_lt)
  have hφ_lower : ∀ x ∈ Set.Icc r s, φ s / 2 ≤ φ x := by
    intro x hx
    have hdist : dist x s < η := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]
      linarith [hx.1]
    have hb := hη hdist
    rw [Real.dist_eq] at hb
    have hlt := (abs_lt.mp hb).1
    linarith
  have hint_const : IntervalIntegrable (fun _ : ℝ => φ s / 2) volume r s :=
    intervalIntegrable_const
  have hmono : ∫ x in r..s, (φ s / 2) ≤ ∫ x in r..s, φ x :=
    intervalIntegral.integral_mono_on (le_of_lt hr_lt) hint_const hint_r hφ_lower
  have hconstval : ∫ x in r..s, (φ s / 2) = (s - r) * (φ s / 2) := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hpos_int : 0 < ∫ x in r..s, φ x := by
    have hpos : 0 < (s - r) * (φ s / 2) := mul_pos (by linarith) (half_pos hφs_pos)
    have hpos_const : 0 < ∫ x in r..s, (φ s / 2) := by
      rw [hconstval]
      exact hpos
    exact lt_of_lt_of_le hpos_const hmono
  have hsplit : ∫ x in (0 : ℝ)..s, φ x =
      (∫ x in (0 : ℝ)..r, φ x) + ∫ x in r..s, φ x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hintφ le_rfl (le_of_lt hr_pos)) hint_r).symm
  have hdiff : R s - R r = ∫ x in r..s, φ x := by
    rw [hR s (le_of_lt hs_pos), hR r (le_of_lt hr_pos), hsplit]
    ring
  rw [← hdiff, hRs0] at hpos_int
  linarith

/-- Version of `pos_of_deriv_pos_at_zeros` for a time set `ℝ≥0` and the Lebesgue integral on `ℝ≥0`.
-/
private lemma pos_of_integral_pos_at_zeros_nnreal {φ R : ℝ≥0 → ℝ} (hφ : Continuous φ)
    (hR : ∀ t : ℝ≥0, R t = R 0 + ∫ s in Set.Ioc 0 t, φ s ∂lebesgueNNReal)
    (hR0 : 0 ≤ R 0) (hzero : ∀ t : ℝ≥0, R t = 0 → 0 < φ t) :
    ∀ t : ℝ≥0, 0 < t → 0 < R t := by
  let Φ : ℝ → ℝ := fun x => φ x.toNNReal
  let R' : ℝ → ℝ := fun x => R x.toNNReal
  have hΦcont : Continuous Φ := hφ.comp continuous_real_toNNReal
  have hprim : Continuous fun x : ℝ => ∫ y in (0 : ℝ)..x, Φ y :=
    intervalIntegral.continuous_primitive
      (fun a b => hΦcont.intervalIntegrable a b) 0
  have hRcont : ContinuousOn R' (Set.Ici (0 : ℝ)) := by
    have hEq : Set.EqOn R' (fun x : ℝ => R 0 + ∫ y in (0 : ℝ)..x, Φ y) (Set.Ici (0 : ℝ)) := by
      intro x hx
      have hx' : 0 ≤ x := hx
      have hbco : ((x.toNNReal : ℝ≥0) : ℝ) = x := by
        rw [Real.coe_toNNReal x hx']
      calc
        R' x = R x.toNNReal := rfl
        _ = R 0 + ∫ s in Set.Ioc 0 x.toNNReal, φ s ∂lebesgueNNReal := hR x.toNNReal
        _ = R 0 + ∫ y in (0 : ℝ)..((x.toNNReal : ℝ≥0) : ℝ), Φ y := by
          rw [Kallenberg.Internal.BrownianCalculus.setIntegral_Ioc_lebesgueNNReal_eq (g := φ)
            (a := 0) (b := x.toNNReal) (zero_le : (0 : ℝ≥0) ≤ x.toNNReal)]
          rfl
        _ = R 0 + ∫ y in (0 : ℝ)..x, Φ y := by rw [hbco]
    have hcont_fun : Continuous fun x : ℝ => R 0 + ∫ y in (0 : ℝ)..x, Φ y :=
      continuous_const.add hprim
    exact hcont_fun.continuousOn.congr hEq
  have hR' : ∀ t : ℝ, 0 ≤ t → R' t = R' 0 + ∫ x in (0 : ℝ)..t, Φ x := by
    intro t ht
    have hbco : ((t.toNNReal : ℝ≥0) : ℝ) = t := by
      rw [Real.coe_toNNReal t ht]
    have h0 : ((0 : ℝ).toNNReal : ℝ) = 0 := by simp
    calc
      R' t = R t.toNNReal := rfl
      _ = R 0 + ∫ s in Set.Ioc 0 t.toNNReal, φ s ∂lebesgueNNReal := hR t.toNNReal
      _ = R 0 + ∫ x in (0 : ℝ)..((t.toNNReal : ℝ≥0) : ℝ), Φ x := by
        rw [Kallenberg.Internal.BrownianCalculus.setIntegral_Ioc_lebesgueNNReal_eq (g := φ)
          (a := 0) (b := t.toNNReal) (zero_le : (0 : ℝ≥0) ≤ t.toNNReal)]
        rfl
      _ = R' 0 + ∫ x in (0 : ℝ)..t, Φ x := by
        rw [hbco]
        simp [R', Φ]
  have hR0' : 0 ≤ R' 0 := by simpa [R'] using hR0
  have hzero' : ∀ t : ℝ, 0 ≤ t → R' t = 0 → 0 < Φ t := by
    intro t ht h0
    have htnn : t.toNNReal = ⟨t, ht⟩ := Subtype.ext (by simp [Real.coe_toNNReal t ht])
    have hZ : R ⟨t, ht⟩ = 0 := by
      simpa [R', htnn] using h0
    have := hzero ⟨t, ht⟩ hZ
    simpa [Φ, htnn] using this
  have hmain := pos_of_deriv_pos_at_zeros hΦcont.continuousOn hRcont hR' hR0' hzero'
  intro t ht
  have ht' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have := hmain (t : ℝ) ht'
  have htt : (t : ℝ).toNNReal = t := Subtype.ext (by simp)
  simpa [R', htt] using this

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))} {σ b₁ b₂ : ℝ → ℝ} {X₁ X₂ : Ω → C(ℝ≥0, Fin 1 → ℝ)}

/-- [kallenberg2021], Theorem 33.6 (strict comparison): let `X₁` and `X₂` solve the equations
`(σ, b₁)` and `(σ, b₂)` for the same filtration and the same Brownian motion, where `σ` is Lipschitz
continuous, and `b₁` and `b₂` are continuous. If `b₁(x) > b₂(x)` for every `x`, and `X₁ ≥ X₂` almost
surely at time `0`, then almost surely `X₁ > X₂` at all times `t > 0`. The initial values may be
equal. -/
theorem ae_forall_lt_of_drift_lt {K : ℝ≥0} (hσ : LipschitzWith K σ) (hb₁ : Continuous b₁) (hb₂ : Continuous b₂)
    (hX₁ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₁) 𝓕 P B X₁)
    (hX₂ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₂) 𝓕 P B X₂) (hb : ∀ x, b₂ x < b₁ x)
    (h0 : ∀ᵐ ω ∂P, X₂ ω 0 0 ≤ X₁ ω 0 0) : ∀ᵐ ω ∂P, ∀ t, 0 < t → X₂ ω t 0 < X₁ ω t 0 := by
  classical
  let x₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦ X₁ ω t 0
  let x₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ X₂ ω t 0
  let β : ℝ≥0 → Ω → ℝ := fun t ω ↦ B ω t 0
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ x₁ t ω - x₂ t ω
  let q : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if x₁ t ω = x₂ t ω then 0 else (σ (x₁ t ω) - σ (x₂ t ω)) / (x₁ t ω - x₂ t ω)
  let φ : ℝ≥0 → Ω → ℝ := fun t ω ↦ b₁ (x₁ t ω) - b₂ (x₂ t ω)
  let clock : ℝ≥0 → Ω → ℝ := fun t _ ↦ (t : ℝ)
  let U : ℝ≥0 → Ω → ℝ := finiteVariationIntegral φ clock
  let C : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun t ω ↦ q t ω ^ 2) clock

  have hProgDrift : ∀ {b : ℝ → ℝ}, Continuous b → IsProgressiveFunctional (scalarDrift b) := by
    intro b hb
    refine isProgressiveFunctional_stateFunctional ?_
    have hcont : Continuous fun x : Fin 1 → ℝ ↦ (fun _ : Fin 1 ↦ b (x 0)) :=
      continuous_pi fun _ => hb.comp (continuous_apply 0)
    exact hcont.stronglyMeasurable
  have hProgσ : IsProgressiveFunctional (scalarDiffusion σ) := by
    have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin 1) (Fin 1) ℝ) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 1 → Fin 1 → ℝ))
    refine isProgressiveFunctional_stateFunctional ?_
    have hcont : Continuous fun x : Fin 1 → ℝ ↦ (Matrix.of fun _ _ ↦ σ (x 0) : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact hσ.continuous.comp (continuous_apply 0)
    exact hcont.stronglyMeasurable
  obtain ⟨hRC, hComp, hB, hAd₁, hInt₁, J₁, hJ₁, hEq₁⟩ :=
    (isSDESolution_iff hProgσ (hProgDrift hb₁)).1 hX₁
  obtain ⟨-, -, -, hAd₂, hInt₂, J₂, hJ₂, hEq₂⟩ :=
    (isSDESolution_iff hProgσ (hProgDrift hb₂)).1 hX₂
  have hEq₁' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      x₁ t ω = x₁ 0 ω + J₁ 0 0 t ω + ∫ s in Set.Ioc 0 t, b₁ (x₁ s ω) ∂lebesgueNNReal := by
    filter_upwards [hEq₁] with ω hω t
    have h := hω t 0
    simpa [x₁, scalarDrift, stateFunctional, Fin.sum_univ_one] using h
  have hEq₂' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      x₂ t ω = x₂ 0 ω + J₂ 0 0 t ω + ∫ s in Set.Ioc 0 t, b₂ (x₂ s ω) ∂lebesgueNNReal := by
    filter_upwards [hEq₂] with ω hω t
    have h := hω t 0
    simpa [x₂, scalarDrift, stateFunctional, Fin.sum_univ_one] using h
  have hJ₁' : IsStochasticIntegral 𝓕 P β (fun t ω ↦ σ (x₁ t ω)) (J₁ 0 0) := by
    have h := hJ₁ 0 0
    simpa [β, x₁, scalarDiffusion, stateFunctional] using h
  have hJ₂' : IsStochasticIntegral 𝓕 P β (fun t ω ↦ σ (x₂ t ω)) (J₂ 0 0) := by
    have h := hJ₂ 0 0
    simpa [β, x₂, scalarDiffusion, stateFunctional] using h
  have hAdx₁ : Adapted 𝓕 x₁ := by
    intro t
    exact (measurable_pi_apply (0 : Fin 1)).comp (hAd₁ t)
  have hAdx₂ : Adapted 𝓕 x₂ := by
    intro t
    exact (measurable_pi_apply (0 : Fin 1)).comp (hAd₂ t)
  have hx₁prog : IsStronglyProgressive 𝓕 x₁ :=
    hAdx₁.stronglyAdapted.isStronglyProgressive_of_continuous
      fun ω => (continuous_apply (0 : Fin 1)).comp (X₁ ω).continuous
  have hx₂prog : IsStronglyProgressive 𝓕 x₂ :=
    hAdx₂.stronglyAdapted.isStronglyProgressive_of_continuous
      fun ω => (continuous_apply (0 : Fin 1)).comp (X₂ ω).continuous
  have hqprog : IsStronglyProgressive 𝓕 q := by
    intro i
    let m : MeasurableSpace (Set.Iic i × Ω) := Subtype.instMeasurableSpace.prod (𝓕 i)
    change StronglyMeasurable[m] (fun p : Set.Iic i × Ω ↦ q p.1 p.2)
    have hm₁ : Measurable[m] (fun p : Set.Iic i × Ω ↦ x₁ p.1 p.2) := (hx₁prog i).measurable
    have hm₂ : Measurable[m] (fun p : Set.Iic i × Ω ↦ x₂ p.1 p.2) := (hx₂prog i).measurable
    have hnum : StronglyMeasurable[m] (fun p : Set.Iic i × Ω ↦ σ (x₁ p.1 p.2) - σ (x₂ p.1 p.2)) :=
      (hσ.continuous.comp_stronglyMeasurable (hx₁prog i)).sub
        (hσ.continuous.comp_stronglyMeasurable (hx₂prog i))
    have hden : StronglyMeasurable[m] (fun p : Set.Iic i × Ω ↦ x₁ p.1 p.2 - x₂ p.1 p.2) :=
      (hx₁prog i).sub (hx₂prog i)
    have hratio : StronglyMeasurable[m] (fun p : Set.Iic i × Ω ↦
        (σ (x₁ p.1 p.2) - σ (x₂ p.1 p.2)) / (x₁ p.1 p.2 - x₂ p.1 p.2)) :=
      hnum.div hden
    have hset : MeasurableSet[m] {p : Set.Iic i × Ω | x₁ p.1 p.2 = x₂ p.1 p.2} := by
      have := (hm₁.sub hm₂) (measurableSet_singleton (0 : ℝ))
      simpa [Set.preimage, sub_eq_zero] using this
    exact StronglyMeasurable.ite hset stronglyMeasurable_const hratio
  have hqbound : ∀ t ω, |q t ω| ≤ (K : ℝ) := by
    intro t ω
    simp only [q]
    split_ifs with h
    · simp [K.coe_nonneg]
    · have hne : x₁ t ω - x₂ t ω ≠ 0 := sub_ne_zero.mpr h
      have hdist := hσ.dist_le_mul (x₁ t ω) (x₂ t ω)
      rw [Real.dist_eq, Real.dist_eq] at hdist
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hne)]
      exact hdist
  have hqmeas : Measurable (Function.uncurry q) := IsStronglyProgressive.measurable_uncurry hqprog
  have hqsec : ∀ ω, Measurable fun s : ℝ≥0 ↦ q s ω := fun ω =>
    hqmeas.comp (measurable_id.prodMk measurable_const)
  have hφprog : IsStronglyProgressive 𝓕 φ := by
    intro i
    exact (hb₁.comp_stronglyMeasurable (hx₁prog i)).sub (hb₂.comp_stronglyMeasurable (hx₂prog i))

  have hx₁cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ x₁ t ω :=
    fun ω => (continuous_apply (0 : Fin 1)).comp (X₁ ω).continuous
  have hx₂cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ x₂ t ω :=
    fun ω => (continuous_apply (0 : Fin 1)).comp (X₂ ω).continuous
  have hφ_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ φ t ω :=
    fun ω => (hb₁.comp (hx₁cont ω)).sub (hb₂.comp (hx₂cont ω))
  have hclock_ad : Adapted 𝓕 clock := fun _ => measurable_const
  have hclock_cont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ clock t ω :=
    ae_of_all P fun _ => NNReal.continuous_coe
  have hclock_var : HasLocallyFiniteVariation P clock :=
    ae_of_all P fun _ => MonotoneOn.locallyBoundedVariationOn (s := Set.univ)
      (NNReal.coe_mono.monotoneOn Set.univ)
  have hzero_clm : IsContinuousLocalMartingale 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) :=
    (Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ => (0 : ℝ))
      measurable_const).1
  have hclock_dec : IsContinuousSemimartingaleDecomposition 𝓕 P clock (fun _ _ ↦ 0) clock :=
    { adapted := hclock_ad
      isContinuousLocalMartingale := hzero_clm
      adapted_variation := hclock_ad
      continuous_variation := hclock_cont
      zero_variation := ae_of_all P fun _ => by simp [clock]
      hasLocallyFiniteVariation := hclock_var
      indistinguishable := .of_forall fun _ _ => by simp }
  have hφ_var : IsVariationIntegrand 𝓕 P clock φ :=
    isVariationIntegrand_of_bounded hclock_cont hclock_var hφprog
      (by filter_upwards with ω t; exact exists_abs_le_of_continuous (hφ_cont ω) t)
  have hUint : IsSemimartingaleIntegral 𝓕 P clock φ U :=
    ((Kallenberg.isSemimartingaleIntegral_special_cases hComp (V := φ) (Y := U)).2 clock
      hclock_dec hφ_var).mpr (Indistinguishable.refl P U)
  have hU_sm : IsContinuousSemimartingale 𝓕 P U :=
    (IsSemimartingaleIntegral.isContinuousSemimartingale hComp hUint).2
  have hU_eq : ∀ (t : ℝ≥0) (ω : Ω), U t ω = ∫ s in Set.Ioc 0 t, φ s ω ∂lebesgueNNReal := by
    intro t ω
    exact finiteVariationIntegral_time_eq_integral (V := φ) t ω
  obtain ⟨hUad, hUcont_ae, hU0_ae, hUvar⟩ :=
    finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation hComp
      hclock_ad hclock_cont hclock_var hφ_var
  have hUdec : IsContinuousSemimartingaleDecomposition 𝓕 P U (fun _ _ ↦ 0) U :=
    { adapted := hUad
      isContinuousLocalMartingale := hzero_clm
      adapted_variation := hUad
      continuous_variation := hUcont_ae
      zero_variation := hU0_ae
      hasLocallyFiniteVariation := hUvar
      indistinguishable := .of_forall fun _ _ => by simp }
  -- Covariation of the Brownian coordinate
  have hβBrown : IsFiltrationBrownianReal 𝓕 P β :=
    isFiltrationBrownianReal_coord (B := fun t ω ↦ B ω t) hB 0
  have hβcovpair : IsContinuousLocalMartingale 𝓕 P β ∧ IsCovariation 𝓕 P β β clock :=
    Kallenberg.isCovariation_brownian hβBrown.isBrownianReal hβBrown.hasIndepFutureIncrements
  have hβclm : IsContinuousLocalMartingale 𝓕 P β := hβcovpair.1
  have hβcov : IsCovariation 𝓕 P β β clock := hβcovpair.2
  -- The integrand q and its stochastic integral
  have hq_mint : IsMartingaleIntegrand 𝓕 P β q :=
    isMartingaleIntegrand_of_bounded hComp hβclm hqprog
      (.of_forall fun ω t => ⟨(K : ℝ), fun s _ => hqbound s ω⟩)
  obtain ⟨V, hVstoch, hVreg⟩ :=
    Kallenberg.exists_isStochasticIntegral hComp hβclm hq_mint
  have hVcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ V t ω := fun ω => (hVreg ω).1
  have hV0 : ∀ ω, V 0 ω = 0 := fun ω => (hVreg ω).2
  have hVint : IsSemimartingaleIntegral 𝓕 P β q V :=
    ((Kallenberg.isSemimartingaleIntegral_special_cases hComp (V := q) (Y := V)).1 β
      hβclm hq_mint).mpr hVstoch
  have hV_sm : IsContinuousSemimartingale 𝓕 P V :=
    (IsSemimartingaleIntegral.isContinuousSemimartingale hComp hVint).2
  have hVprog : IsStronglyProgressive 𝓕 V :=
    hVstoch.isContinuousLocalMartingale.stronglyAdapted.isStronglyProgressive_of_continuous hVcont
  -- Integrability of q and q^2 on finite intervals
  have hq_int : ∀ (ω : Ω) (t : ℝ≥0),
      IntegrableOn (fun s : ℝ≥0 ↦ q s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    intro ω t
    have hfin : lebesgueNNReal (Set.Ioc 0 t) < ∞ := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
    refine IntegrableOn.of_bound hfin ((hqsec ω).aestronglyMeasurable.restrict) (K : ℝ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    exact hqbound s ω
  have hq2_int : ∀ (ω : Ω) (t : ℝ≥0),
      IntegrableOn (fun s : ℝ≥0 ↦ q s ω * q s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    intro ω t
    have hfin : lebesgueNNReal (Set.Ioc 0 t) < ∞ := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
    refine IntegrableOn.of_bound hfin (((hqsec ω).mul (hqsec ω)).aestronglyMeasurable.restrict)
      ((K : ℝ) ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_mul, pow_two]
    exact mul_le_mul (hqbound s ω) (hqbound s ω) (abs_nonneg _) K.coe_nonneg
  have hC_eq : ∀ (t : ℝ≥0) (ω : Ω), C t ω = ∫ s in Set.Ioc 0 t, q s ω ^ 2 ∂lebesgueNNReal := by
    intro t ω
    exact finiteVariationIntegral_time_eq_integral (V := fun s ω => q s ω ^ 2) t ω
  have hCcont_all : ∀ ω, Continuous fun t : ℝ≥0 ↦ C t ω := by
    intro ω
    have hI : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 ↦ q s ω ^ 2) (Set.Ioc 0 t)
        (pathVariationMeasure fun s : ℝ≥0 ↦ (s : ℝ)) := by
      intro t
      rw [Kallenberg.Internal.BrownianCalculus.pathVariationMeasure_coe]
      simpa [pow_two] using hq2_int ω t
    have hcont := Kallenberg.Internal.StochasticCalculus.continuous_pathIntegral
      (x := fun s : ℝ≥0 ↦ (s : ℝ)) (v := fun s : ℝ≥0 ↦ q s ω ^ 2)
      Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe NNReal.continuous_coe hI
    simpa [C, finiteVariationIntegral, clock] using hcont
  have hq2prog : IsStronglyProgressive 𝓕 (fun t ω ↦ q t ω ^ 2) := by
    have := hqprog.mul hqprog
    simpa [pow_two] using this
  have hq2_var : IsVariationIntegrand 𝓕 P clock (fun t ω ↦ q t ω ^ 2) := by
    refine isVariationIntegrand_of_bounded hclock_cont hclock_var hq2prog ?_
    filter_upwards with ω t
    refine ⟨(K : ℝ) ^ 2, fun s _ => ?_⟩
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hqbound s ω) 2
  obtain ⟨hCad, hCcont_ae, hC0_ae, hCvar⟩ :=
    finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation hComp
      hclock_ad hclock_cont hclock_var hq2_var
  have hCprog : IsStronglyProgressive 𝓕 C :=
    hCad.stronglyAdapted.isStronglyProgressive_of_continuous hCcont_all
  have hβV : IsCovariation 𝓕 P β V (finiteVariationIntegral q clock) :=
    Kallenberg.isCovariation_comm.1
      (hVstoch.isCovariation β clock hβclm hβcov)
  have hVV_cov_fin : IsCovariation 𝓕 P V V
      (finiteVariationIntegral q (finiteVariationIntegral q clock)) :=
    hVstoch.isCovariation V (finiteVariationIntegral q clock)
      hVstoch.isContinuousLocalMartingale hβV
  have hdouble_eq : ∀ (ω : Ω) (t : ℝ≥0),
      finiteVariationIntegral q (finiteVariationIntegral q clock) t ω = C t ω := by
    intro ω t
    rw [hC_eq t ω]
    have hinner : (fun s : ℝ≥0 ↦ finiteVariationIntegral q clock s ω) =
        fun s : ℝ≥0 ↦ ∫ r in Set.Ioc 0 s, q r ω ∂lebesgueNNReal := by
      funext s
      exact finiteVariationIntegral_time_eq_integral (V := q) s ω
    rw [finiteVariationIntegral, hinner]
    rw [Kallenberg.Internal.BrownianCalculus.pathIntegral_density (a := fun s : ℝ≥0 ↦ q s ω)
      (u := fun s : ℝ≥0 ↦ q s ω) (fun s => hq_int ω s) (hq2_int ω t)]
    congr 1
    funext s
    ring
  have hC_cov : IsCovariation 𝓕 P V V C :=
    IsCovariation.congr hComp hVV_cov_fin (Indistinguishable.refl P V)
      (Indistinguishable.refl P V) (.of_forall fun ω t => hdouble_eq ω t)
  have hC_semcov : IsSemimartingaleCovariation 𝓕 P V V C :=
    isSemimartingaleCovariation_of_isCovariation hVstoch.isContinuousLocalMartingale
      hVstoch.isContinuousLocalMartingale hC_cov
  have hVU_zero : IsSemimartingaleCovariation 𝓕 P V U (fun _ _ ↦ (0 : ℝ)) :=
    isSemimartingaleCovariation_of_finiteVariation hComp hV_sm hUdec
      (.of_forall fun _ _ => rfl)
  have hUV_semcov : IsSemimartingaleCovariation 𝓕 P U V (fun _ _ ↦ (0 : ℝ)) :=
    isSemimartingaleCovariation_comm.1 hVU_zero
  -- The exponential `Z`, its inverse, and the integral `K`
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ realExponential V C t ω
  let ψ : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Z t ω)⁻¹ * φ t ω
  let K : ℝ≥0 → Ω → ℝ := finiteVariationIntegral ψ clock
  have hZinv_eq : (fun t ω ↦ (Z t ω)⁻¹) = fun t ω ↦ Real.exp (-(V t ω - C t ω / 2)) := by
    funext t ω
    simp only [Z, realExponential]
    rw [← Real.exp_neg]
  have hZinv_prog : IsStronglyProgressive 𝓕 (fun t ω ↦ (Z t ω)⁻¹) := by
    rw [hZinv_eq]
    intro i
    exact Real.continuous_exp.comp_stronglyMeasurable
      (((hVprog i).sub ((continuous_id.div_const (2 : ℝ)).comp_stronglyMeasurable (hCprog i))).neg)
  have hZinv_ad : Adapted 𝓕 (fun t ω ↦ (Z t ω)⁻¹) := hZinv_prog.stronglyAdapted.adapted
  have hZpos : ∀ (t : ℝ≥0) (ω : Ω), 0 < Z t ω := by
    intro t ω
    simp only [Z, realExponential]
    exact Real.exp_pos _
  have hZcont_all : ∀ ω, Continuous fun t : ℝ≥0 ↦ Z t ω := by
    intro ω
    simp only [Z, realExponential]
    exact Real.continuous_exp.comp ((hVcont ω).sub ((hCcont_all ω).div_const 2))
  have hZinv_cont_all : ∀ ω, Continuous fun t : ℝ≥0 ↦ (Z t ω)⁻¹ := by
    intro ω
    exact (hZcont_all ω).inv₀ fun t => (hZpos t ω).ne'
  have hZ0 : ∀ ω, Z 0 ω = 1 := by
    intro ω
    have hC0 : C 0 ω = 0 := by rw [hC_eq 0 ω]; simp
    simp [Z, realExponential, hV0 ω, hC0]
  have hK_eq : ∀ (t : ℝ≥0) (ω : Ω), K t ω = ∫ s in Set.Ioc 0 t, ψ s ω ∂lebesgueNNReal := by
    intro t ω
    exact finiteVariationIntegral_time_eq_integral (V := ψ) t ω
  have hψprog : IsStronglyProgressive 𝓕 ψ := hZinv_prog.mul hφprog
  have hψ_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ ψ t ω :=
    fun ω => (hZinv_cont_all ω).mul (hφ_cont ω)
  have hψ_var : IsVariationIntegrand 𝓕 P clock ψ :=
    isVariationIntegrand_of_bounded hclock_cont hclock_var hψprog
      (by filter_upwards with ω t; exact exists_abs_le_of_continuous (hψ_cont ω) t)
  have hK_clock_int : IsSemimartingaleIntegral 𝓕 P clock ψ K :=
    ((Kallenberg.isSemimartingaleIntegral_special_cases hComp (V := ψ) (Y := K)).2 clock
      hclock_dec hψ_var).mpr (Indistinguishable.refl P K)
  have hKint : IsSemimartingaleIntegral 𝓕 P U (fun t ω ↦ (Z t ω)⁻¹) K :=
    (IsSemimartingaleIntegral.chain hComp hZinv_ad (ae_of_all P hZinv_cont_all) hUint K).mpr
      hK_clock_int

  -- The difference of the two solutions solves a linear equation
  have hJdiff_stoch : IsStochasticIntegral 𝓕 P β
      (fun t ω ↦ σ (x₁ t ω) - σ (x₂ t ω))
      (fun t ω ↦ J₁ 0 0 t ω - J₂ 0 0 t ω) := by
    have hlin := Kallenberg.isStochasticIntegral_linear_integrand hComp hJ₁' hJ₂' (1 : ℝ) (-1)
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using hlin
  have hJdiff_sem : IsSemimartingaleIntegral 𝓕 P β
      (fun t ω ↦ σ (x₁ t ω) - σ (x₂ t ω))
      (fun t ω ↦ J₁ 0 0 t ω - J₂ 0 0 t ω) :=
    ((Kallenberg.isSemimartingaleIntegral_special_cases hComp
      (V := fun t ω ↦ σ (x₁ t ω) - σ (x₂ t ω))
      (Y := fun t ω ↦ J₁ 0 0 t ω - J₂ 0 0 t ω)).1 β hβclm
      hJdiff_stoch.integrand).mpr hJdiff_stoch
  have hDq : ∀ t ω, σ (x₁ t ω) - σ (x₂ t ω) = D t ω * q t ω := by
    intro t ω
    simp only [D, q]
    split_ifs with h
    · rw [h]
      simp
    · have hne : x₁ t ω - x₂ t ω ≠ 0 := sub_ne_zero.mpr h
      exact (mul_div_cancel₀ (σ (x₁ t ω) - σ (x₂ t ω)) hne).symm
  have hJ_beta : IsSemimartingaleIntegral 𝓕 P β (fun t ω ↦ D t ω * q t ω)
      (fun t ω ↦ J₁ 0 0 t ω - J₂ 0 0 t ω) :=
    IsSemimartingaleIntegral.congr_integrand hJdiff_sem hDq
  have hDad : Adapted 𝓕 D := hAdx₁.sub hAdx₂
  have hDcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ D t ω :=
    ae_of_all P fun ω => (hx₁cont ω).sub (hx₂cont ω)
  have hJ_V : IsSemimartingaleIntegral 𝓕 P V D
      (fun t ω ↦ J₁ 0 0 t ω - J₂ 0 0 t ω) :=
    (IsSemimartingaleIntegral.chain hComp hDad hDcont hVint
      (fun t ω ↦ J₁ 0 0 t ω - J₂ 0 0 t ω)).mpr hJ_beta
  have hsubint : ∀ (ω : Ω) (t : ℝ≥0),
      ∫ s in Set.Ioc 0 t, φ s ω ∂lebesgueNNReal =
        (∫ s in Set.Ioc 0 t, b₁ (x₁ s ω) ∂lebesgueNNReal) -
          ∫ s in Set.Ioc 0 t, b₂ (x₂ s ω) ∂lebesgueNNReal := by
    intro ω t
    have h1 : Continuous fun s : ℝ≥0 => b₁ (x₁ s ω) := hb₁.comp (hx₁cont ω)
    have h2 : Continuous fun s : ℝ≥0 => b₂ (x₂ s ω) := hb₂.comp (hx₂cont ω)
    have hfin : lebesgueNNReal (Set.Ioc 0 t) < ∞ := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
    obtain ⟨C1, hC1⟩ := exists_abs_le_of_continuous h1 t
    obtain ⟨C2, hC2⟩ := exists_abs_le_of_continuous h2 t
    have hint1 : IntegrableOn (fun s : ℝ≥0 => b₁ (x₁ s ω)) (Set.Ioc 0 t) lebesgueNNReal := by
      refine IntegrableOn.of_bound hfin (h1.aestronglyMeasurable.restrict) C1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs]
      exact hC1 s hs.2
    have hint2 : IntegrableOn (fun s : ℝ≥0 => b₂ (x₂ s ω)) (Set.Ioc 0 t) lebesgueNNReal := by
      refine IntegrableOn.of_bound hfin (h2.aestronglyMeasurable.restrict) C2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs]
      exact hC2 s hs.2
    simpa [φ] using integral_sub hint1 hint2
  have hDind : Indistinguishable P D
      (fun t ω ↦ D 0 ω + (U t ω - U 0 ω) + (J₁ 0 0 t ω - J₂ 0 0 t ω)) := by
    filter_upwards [hEq₁', hEq₂', hU0_ae] with ω h1 h2 hU0ω t
    have hUeq := hU_eq t ω
    have hsub := hsubint ω t
    calc
      D t ω = x₁ t ω - x₂ t ω := rfl
      _ = (x₁ 0 ω + J₁ 0 0 t ω + ∫ s in Set.Ioc 0 t, b₁ (x₁ s ω) ∂lebesgueNNReal) -
            (x₂ 0 ω + J₂ 0 0 t ω + ∫ s in Set.Ioc 0 t, b₂ (x₂ s ω) ∂lebesgueNNReal) := by
              rw [h1 t, h2 t]
      _ = (x₁ 0 ω - x₂ 0 ω) + (U t ω - 0) + (J₁ 0 0 t ω - J₂ 0 0 t ω) := by
            rw [hUeq, hsub]
            ring
      _ = D 0 ω + (U t ω - U 0 ω) + (J₁ 0 0 t ω - J₂ 0 0 t ω) := by
            rw [show U 0 ω = 0 from hU0ω]
  have hDsol : IsLinearEquationSolution 𝓕 P U V D :=
    { adapted := hDad
      exists_integral := ⟨fun t ω ↦ J₁ 0 0 t ω - J₂ 0 0 t ω, hJ_V, hDind⟩ }
  have hD0meas : Measurable[𝓕 0] (D 0) := (hAdx₁ 0).sub (hAdx₂ 0)
  have hKint' : IsSemimartingaleIntegral 𝓕 P
      (fun t ω ↦ U t ω - (fun _ _ ↦ (0 : ℝ)) t ω)
      (fun t ω ↦ (realExponential (fun t ω ↦ V t ω - V 0 ω) C t ω)⁻¹) K := by
    have hKintU0 : IsSemimartingaleIntegral 𝓕 P
        (fun t ω ↦ U t ω - (fun _ _ ↦ (0 : ℝ)) t ω)
        (fun t ω ↦ (Z t ω)⁻¹) K :=
      IsSemimartingaleIntegral.congr hComp hKint
        (.of_forall fun ω t => by simp) (Indistinguishable.refl P K)
    refine IsSemimartingaleIntegral.congr_integrand hKintU0 ?_
    intro t ω
    have hZeq : realExponential (fun t ω ↦ V t ω - V 0 ω) C t ω = Z t ω := by
      simp [Z, realExponential, hV0 ω]
    rw [hZeq]
  have hlin := (isLinearEquationSolution_iff_indistinguishable hComp hU_sm hV_sm hC_semcov
    hUV_semcov hD0meas).2 K hKint'
  have hDindZ0 : Indistinguishable P D
      (fun t ω ↦ realExponential (fun t ω ↦ V t ω - V 0 ω) C t ω * (D 0 ω + K t ω)) :=
    (hlin D).mp ⟨hDsol, ae_of_all P fun ω => rfl⟩
  have hDindZ : Indistinguishable P D (fun t ω ↦ Z t ω * (D 0 ω + K t ω)) := by
    filter_upwards [hDindZ0] with ω hω t
    rw [hω t]
    congr 1
    simp [Z, realExponential, hV0 ω]
  -- Pathwise conclusion
  filter_upwards [h0, hDindZ] with ω h0ω hDZω
  intro t ht
  let R : ℝ≥0 → ℝ := fun s => D s ω / Z s ω
  let Ψ : ℝ≥0 → ℝ := fun s => ψ s ω
  have hD0_nonneg : 0 ≤ D 0 ω := by
    have hle : x₂ 0 ω ≤ x₁ 0 ω := h0ω
    simp only [D, x₁, x₂]
    linarith
  have hK0 : K 0 ω = 0 := by
    rw [hK_eq 0 ω]
    simp
  have hR_eq : ∀ s : ℝ≥0, R s = D 0 ω + K s ω := by
    intro s
    have hZs : Z s ω ≠ 0 := (hZpos s ω).ne'
    simp only [R]
    rw [hDZω s]
    field_simp [hZs]
  have hR0 : 0 ≤ R 0 := by
    rw [hR_eq 0, hK0]
    simpa using hD0_nonneg
  have hR_int : ∀ s : ℝ≥0, R s = R 0 + ∫ r in Set.Ioc 0 s, Ψ r ∂lebesgueNNReal := by
    intro s
    rw [hR_eq s, hR_eq 0, hK_eq s ω, hK0]
    simp only [Ψ]
    ring
  have hΨ_cont : Continuous Ψ := hψ_cont ω
  have hzero : ∀ s : ℝ≥0, R s = 0 → 0 < Ψ s := by
    intro s hs
    have hDs : D s ω = 0 := by
      have hZs : Z s ω ≠ 0 := (hZpos s ω).ne'
      have hR : R s = D s ω / Z s ω := rfl
      rw [hR] at hs
      exact (div_eq_zero_iff.mp hs).resolve_right hZs
    have hxeq : x₁ s ω = x₂ s ω := by
      simp only [D] at hDs
      linarith
    have hφpos : 0 < φ s ω := by
      simp only [φ, hxeq]
      have := hb (x₂ s ω)
      linarith
    have hZinvpos : 0 < (Z s ω)⁻¹ := inv_pos.mpr (hZpos s ω)
    simp only [Ψ, ψ]
    exact mul_pos hZinvpos hφpos
  have hRpos := pos_of_integral_pos_at_zeros_nnreal hΨ_cont hR_int hR0 hzero
  have hRt : 0 < R t := hRpos t ht
  have hDt : 0 < D t ω := by
    rw [hDZω t, ← hR_eq t]
    exact mul_pos (hZpos t ω) hRt
  simp only [D, x₁, x₂] at hDt
  linarith

end Kallenberg.Internal.StochasticEquations
