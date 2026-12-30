/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.LocalTime.LevelRegularity
public import Kallenberg.LocalTime.TanakaFormula
public import Kallenberg.Internal.LocalTime.TanakaTransform
public import Kallenberg.Internal.LocalTime.GaussianSquares
public import Kallenberg.Internal.LocalTime.BesselLaws
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.Feller.DynkinFormula
public import Kallenberg.Internal.Markov.Shift
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Mathlib.Data.Finset.Max
public import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Finite transforms by increasing levels

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RayKnightLaw`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.LocalTime

/-- The coordinate `W r` is measurable for the induced filtration of `W` at time `r`. -/
private lemma measurable_induced_self {Ω : Type*} {m : MeasurableSpace Ω}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hWm : ∀ t, Measurable (W t)) (r : ℝ≥0) :
    Measurable[Filtration.induced W hWm r] (W r) := by
  have hle : MeasurableSpace.comap (W r) inferInstance ≤ Filtration.induced W hWm r := by
    change MeasurableSpace.comap (W r) inferInstance ≤
      ⨆ s, ⨆ (_ : s ≤ r), MeasurableSpace.comap (W s) inferInstance
    exact le_iSup₂_of_le r le_rfl le_rfl
  exact Measurable.of_comap_le hle

/-- Planar Brownian induction: for a finite set `S ⊆ [0, H]` of levels and nonnegative weights
`a`, the joint Laplace transform of `‖W (H - x)‖²` at the levels `x ∈ S` equals `1 / f H`, where
`f` is built by increasing levels. The induction maintains the identity for every `z ≥ max S`
against bounded past tests. -/
private lemma planar_laplace_eq_inv_f {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hWm : ∀ t, Measurable (W t))
    (hW : IsBrownianVec W P)
    {H : ℝ} (a : ℝ → ℝ) (ha : ∀ x ∈ Set.Icc 0 H, 0 ≤ a x)
    (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Set.Icc 0 H) :
    ∃ b : ℝ → ℝ,
      (∀ x ∈ S, 0 ≤ b x) ∧
      (∀ x ∈ S, b x = a x * (1 + ∑ y ∈ S, 2 * b y * max (x - y) 0)) ∧
      ∀ z, 0 ≤ z → z ≤ H → (∀ y ∈ S, y ≤ z) → ∀ {Z : Ω → ℝ},
        Measurable[Filtration.induced W hWm (H - z).toNNReal] Z → (∀ ω, |Z ω| ≤ 1) →
        ∫ ω, Z ω * Real.exp (-∑ y ∈ S, a y * ‖W (H - y).toNNReal ω‖ ^ 2) ∂P =
          (1 + ∑ y ∈ S, 2 * b y * (z - y))⁻¹ *
            ∫ ω, Z ω * Real.exp (-(((∑ y ∈ S, b y) / (1 + ∑ y ∈ S, 2 * b y * (z - y))) *
              ‖W (H - z).toNNReal ω‖ ^ 2)) ∂P := by
  classical
  suffices h : ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Set.Icc 0 H) → ∃ b : ℝ → ℝ,
      (∀ x ∈ S, 0 ≤ b x) ∧
      (∀ x ∈ S, b x = a x * (1 + ∑ y ∈ S, 2 * b y * max (x - y) 0)) ∧
      ∀ z, 0 ≤ z → z ≤ H → (∀ y ∈ S, y ≤ z) → ∀ {Z : Ω → ℝ},
        Measurable[Filtration.induced W hWm (H - z).toNNReal] Z → (∀ ω, |Z ω| ≤ 1) →
        ∫ ω, Z ω * Real.exp (-∑ y ∈ S, a y * ‖W (H - y).toNNReal ω‖ ^ 2) ∂P =
          (1 + ∑ y ∈ S, 2 * b y * (z - y))⁻¹ *
            ∫ ω, Z ω * Real.exp (-(((∑ y ∈ S, b y) / (1 + ∑ y ∈ S, 2 * b y * (z - y))) *
              ‖W (H - z).toNNReal ω‖ ^ 2)) ∂P from h S hS
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    intro _
    refine ⟨fun _ => 0, by simp, by simp, ?_⟩
    intro z _ _ _ Z _ _
    simp
  | insert x S hlt ih =>
    intro hS
    have hxnot : x ∉ S := fun h => lt_irrefl x (hlt x h)
    have hS' : ∀ y ∈ S, y ∈ Set.Icc 0 H := fun y hy => hS y (Finset.mem_insert_of_mem hy)
    obtain ⟨b, hb0, hbeq, hid⟩ := ih hS'
    have hxIcc : x ∈ Set.Icc 0 H := hS x (Finset.mem_insert_self x S)
    have hx0 : 0 ≤ x := hxIcc.1
    have hxH : x ≤ H := hxIcc.2
    set fx : ℝ := 1 + ∑ y ∈ S, 2 * b y * (x - y) with hfx_def
    set bx : ℝ := a x * fx with hbx_def
    let b' : ℝ → ℝ := Function.update b x bx
    set m : ℝ := ∑ y ∈ S, b y with hm_def
    set m' : ℝ := ∑ y ∈ insert x S, b' y with hm'_def
    have hfx_ge_one : 1 ≤ fx := by
      rw [hfx_def]
      refine le_add_of_nonneg_right ?_
      exact Finset.sum_nonneg fun y hy =>
        mul_nonneg (mul_nonneg zero_le_two (hb0 y hy)) (sub_nonneg.2 (hlt y hy).le)
    have hfx_pos : 0 < fx := lt_of_lt_of_le zero_lt_one hfx_ge_one
    have hfx_ne : fx ≠ 0 := ne_of_gt hfx_pos
    have hbx_nonneg : 0 ≤ bx := by
      rw [hbx_def]
      exact mul_nonneg (ha x hxIcc) (le_trans zero_le_one hfx_ge_one)
    have hm'_eq : m' = bx + m := by
      rw [hm'_def, hm_def, Finset.sum_insert hxnot]
      congr 1
      · simp [b']
      · refine Finset.sum_congr rfl fun y hy => ?_
        simp [b', ne_of_lt (hlt y hy)]
    -- the equations for `b'`
    have hsum_x : ∑ u ∈ insert x S, 2 * b' u * max (x - u) 0 =
        ∑ u ∈ S, 2 * b u * (x - u) := by
      rw [Finset.sum_insert hxnot]
      have hterm : 2 * b' x * max (x - x) 0 = 0 := by simp [b']
      rw [hterm, zero_add]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [show b' u = b u by simp [b', ne_of_lt (hlt u hu)],
        max_eq_left (sub_nonneg.2 (le_of_lt (hlt u hu)))]
    have heq_x : b' x = a x * (1 + ∑ u ∈ insert x S, 2 * b' u * max (x - u) 0) := by
      have h1 : b' x = a x * fx := by simp [b', hbx_def]
      rw [h1, hfx_def, hsum_x]
    have heq_y (y : ℝ) (hyS : y ∈ S) :
        b' y = a y * (1 + ∑ u ∈ insert x S, 2 * b' u * max (y - u) 0) := by
      have hne : y ≠ x := ne_of_lt (hlt y hyS)
      have hsum_y : ∑ u ∈ insert x S, 2 * b' u * max (y - u) 0 =
          ∑ u ∈ S, 2 * b u * max (y - u) 0 := by
        rw [Finset.sum_insert hxnot]
        have hterm : 2 * b' x * max (y - x) 0 = 0 := by
          rw [max_eq_right (sub_neg.2 (hlt y hyS)).le, mul_zero]
        rw [hterm, zero_add]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [show b' u = b u by simp [b', ne_of_lt (hlt u hu)]]
      have hb'y : b' y = b y := by simp [b', hne]
      rw [hb'y, hsum_y, hbeq y hyS]
    have hb'eq : ∀ y ∈ insert x S,
        b' y = a y * (1 + ∑ u ∈ insert x S, 2 * b' u * max (y - u) 0) := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hyS
      · exact heq_x
      · exact heq_y y hyS
    have hb'_nonneg : ∀ y ∈ insert x S, 0 ≤ b' y := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hyS
      · simp [b', hbx_nonneg]
      · rw [show b' y = b y by simp [b', ne_of_lt (hlt y hyS)]]
        exact hb0 y hyS
    refine ⟨b', hb'_nonneg, hb'eq, ?_⟩
    intro z hz0 hzH hzle Z hZmeas hZb
    have hxz : x ≤ z := hzle x (Finset.mem_insert_self x S)
    -- arithmetic identities for the induction step
    have hfz_eq : 1 + ∑ y ∈ S, 2 * b y * (z - y) = fx + 2 * (z - x) * m := by
      rw [hfx_def, hm_def]
      have hsplit : ∑ y ∈ S, 2 * b y * (z - y) =
          ∑ y ∈ S, (2 * b y * (x - y) + 2 * b y * (z - x)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [hsplit, Finset.sum_add_distrib]
      have h2 : ∑ y ∈ S, 2 * b y * (z - x) = 2 * (z - x) * ∑ y ∈ S, b y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [h2]
      ring
    have hfz'_eq : 1 + ∑ y ∈ insert x S, 2 * b' y * (z - y) =
        fx + 2 * (z - x) * m' := by
      rw [Finset.sum_insert hxnot]
      have hsum : ∑ y ∈ S, 2 * b' y * (z - y) = ∑ y ∈ S, 2 * b y * (z - y) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [show b' y = b y by simp [b', ne_of_lt (hlt y hy)]]
      have hbx' : b' x = bx := by simp [b']
      rw [hbx', hsum, hm'_eq]
      have h1 : 1 + (2 * bx * (z - x) + ∑ y ∈ S, 2 * b y * (z - y)) =
          (1 + ∑ y ∈ S, 2 * b y * (z - y)) + 2 * bx * (z - x) := by ring
      rw [h1, hfz_eq]
      ring
    have hle_time : (H - z).toNNReal ≤ (H - x).toNNReal := by
      rw [Real.toNNReal_le_toNNReal_iff (sub_nonneg.2 hxH)]
      linarith
    have hm'_nonneg : 0 ≤ m' := by
      rw [hm'_def]
      exact Finset.sum_nonneg fun y hy => hb'_nonneg y hy
    let Zold : Ω → ℝ := fun ω => Z ω * Real.exp (-(a x * ‖W (H - x).toNNReal ω‖ ^ 2))
    have hZ_induced : Measurable[Filtration.induced W hWm (H - x).toNNReal] Z := by
      have hmono : Filtration.induced W hWm (H - z).toNNReal ≤
          Filtration.induced W hWm (H - x).toNNReal :=
        (Filtration.induced W hWm).mono hle_time
      exact hZmeas.mono hmono le_rfl
    have hExp_meas : Measurable[Filtration.induced W hWm (H - x).toNNReal]
        fun ω => Real.exp (-(a x * ‖W (H - x).toNNReal ω‖ ^ 2)) := by
      have hcont : Continuous fun v : EuclideanSpace ℝ (Fin 2) =>
          Real.exp (-(a x * ‖v‖ ^ 2)) := by fun_prop
      exact hcont.measurable.comp (measurable_induced_self hWm _)
    have hZold_meas : Measurable[Filtration.induced W hWm (H - x).toNNReal] Zold :=
      hZ_induced.mul hExp_meas
    have hZold_b : ∀ ω, |Zold ω| ≤ 1 := by
      intro ω
      dsimp only [Zold]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-(a x * ‖W (H - x).toNNReal ω‖ ^ 2)) ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.2
        have hnn : 0 ≤ a x * ‖W (H - x).toNNReal ω‖ ^ 2 :=
          mul_nonneg (ha x hxIcc) (sq_nonneg _)
        linarith
      calc |Z ω| * Real.exp (-(a x * ‖W (H - x).toNNReal ω‖ ^ 2))
          ≤ 1 * 1 := mul_le_mul (hZb ω) hexp_le (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have hold := hid x hx0 hxH (fun y hy => le_of_lt (hlt y hy)) hZold_meas hZold_b
    rw [← hfx_def] at hold
    -- rewrite the left-hand side of the new identity
    have hLHS_eq :
        ∫ ω, Z ω * Real.exp (-∑ y ∈ insert x S, a y * ‖W (H - y).toNNReal ω‖ ^ 2) ∂P =
          ∫ ω, Zold ω * Real.exp (-∑ y ∈ S, a y * ‖W (H - y).toNNReal ω‖ ^ 2) ∂P := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only [Zold]
      rw [Finset.sum_insert hxnot]
      have hexp : Real.exp (-(a x * ‖W (H - x).toNNReal ω‖ ^ 2 +
            ∑ y ∈ S, a y * ‖W (H - y).toNNReal ω‖ ^ 2)) =
          Real.exp (-(a x * ‖W (H - x).toNNReal ω‖ ^ 2)) *
            Real.exp (-∑ y ∈ S, a y * ‖W (H - y).toNNReal ω‖ ^ 2) := by
        rw [show -(a x * ‖W (H - x).toNNReal ω‖ ^ 2 +
            ∑ y ∈ S, a y * ‖W (H - y).toNNReal ω‖ ^ 2) =
            -(a x * ‖W (H - x).toNNReal ω‖ ^ 2) +
              (-∑ y ∈ S, a y * ‖W (H - y).toNNReal ω‖ ^ 2) by ring, Real.exp_add]
      rw [hexp]
      ring
    -- rewrite the right-hand side of the old identity
    have hRHS_old :
        ∫ ω, Zold ω * Real.exp (-((m / fx) * ‖W (H - x).toNNReal ω‖ ^ 2)) ∂P =
          ∫ ω, Z ω * Real.exp (-((m' / fx) * ‖W (H - x).toNNReal ω‖ ^ 2)) ∂P := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only [Zold]
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      have hcoef : -(a x * ‖W (H - x).toNNReal ω‖ ^ 2) +
            -((m / fx) * ‖W (H - x).toNNReal ω‖ ^ 2) =
          -((m' / fx) * ‖W (H - x).toNNReal ω‖ ^ 2) := by
        rw [hm'_eq, hbx_def]
        field_simp [hfx_ne]
        ring
      rw [hcoef]
    -- apply the planar transition
    have hs_nonneg : 0 ≤ m' / fx := div_nonneg hm'_nonneg hfx_pos.le
    have hdiff : (((H - x).toNNReal - (H - z).toNNReal : ℝ≥0) : ℝ) = z - x := by
      rw [NNReal.coe_sub hle_time, Real.coe_toNNReal (H - x) (sub_nonneg.2 hxH),
        Real.coe_toNNReal (H - z) (sub_nonneg.2 hzH)]
      ring
    have hden_eq :
        1 + 2 * (((H - x).toNNReal - (H - z).toNNReal : ℝ≥0) : ℝ) * (m' / fx) =
          (1 + ∑ y ∈ insert x S, 2 * b' y * (z - y)) / fx := by
      rw [hdiff, hfz'_eq]
      field_simp [hfx_ne]
    have hfz'_pos : 0 < 1 + ∑ y ∈ insert x S, 2 * b' y * (z - y) := by
      rw [hfz'_eq]
      have h1 : 0 ≤ 2 * (z - x) * m' :=
        mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 hxz)) hm'_nonneg
      linarith
    have hstep :
        ∫ ω, Z ω * Real.exp (-((m' / fx) * ‖W (H - x).toNNReal ω‖ ^ 2)) ∂P =
          (fx / (1 + ∑ y ∈ insert x S, 2 * b' y * (z - y))) *
            ∫ ω, Z ω * Real.exp (-(((m' / (1 + ∑ y ∈ insert x S, 2 * b' y * (z - y)))) *
              ‖W (H - z).toNNReal ω‖ ^ 2)) ∂P := by
      have hraw := planar_step hWm hW hle_time hs_nonneg hZmeas hZb
      rw [hden_eq] at hraw
      have hfz'_ne : 1 + ∑ y ∈ insert x S, 2 * b' y * (z - y) ≠ 0 := ne_of_gt hfz'_pos
      have h1 : (((1 + ∑ y ∈ insert x S, 2 * b' y * (z - y)) / fx)⁻¹) =
          fx / (1 + ∑ y ∈ insert x S, 2 * b' y * (z - y)) := by
        field_simp [hfx_ne, hfz'_ne]
      have h2 : (m' / fx) / ((1 + ∑ y ∈ insert x S, 2 * b' y * (z - y)) / fx) =
          m' / (1 + ∑ y ∈ insert x S, 2 * b' y * (z - y)) := by
        field_simp [hfx_ne, hfz'_ne]
      rw [h1, h2] at hraw
      exact hraw
    -- assemble
    rw [hLHS_eq, hold, hRHS_old, hstep]
    have hscal : fx⁻¹ * (fx / (1 + ∑ y ∈ insert x S, 2 * b' y * (z - y))) =
        (1 + ∑ y ∈ insert x S, 2 * b' y * (z - y))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hfx_ne, one_mul]
    rw [← mul_assoc, hscal]

/-- At the terminal level `H`, the joint Laplace transform of `‖W (H - x)‖²` for the weights
constructed by the increasing-level induction is `1 / f H`. -/
private lemma planar_laplace_eq_inv {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hWm : ∀ t, Measurable (W t))
    (hW : IsBrownianVec W P) (hW0 : ∀ ω, W 0 ω = 0)
    {H : ℝ} (hH : 0 < H) (a : ℝ → ℝ) (ha : ∀ x ∈ Set.Icc 0 H, 0 ≤ a x)
    (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Set.Icc 0 H) :
    ∃ b : ℝ → ℝ,
      (∀ x ∈ S, 0 ≤ b x) ∧
      (∀ x ∈ S, b x = a x * (1 + ∑ y ∈ S, 2 * b y * max (x - y) 0)) ∧
      ∫ ω, Real.exp (-∑ y ∈ S, a y * ‖W (H - y).toNNReal ω‖ ^ 2) ∂P =
        (1 + ∑ y ∈ S, 2 * b y * (H - y))⁻¹ := by
  obtain ⟨b, hb0, hbeq, hid⟩ := planar_laplace_eq_inv_f hWm hW a ha S hS
  refine ⟨b, hb0, hbeq, ?_⟩
  have h := hid H hH.le le_rfl (fun y hy => (hS y hy).2) (Z := fun _ => (1 : ℝ))
    measurable_const (fun _ => by norm_num)
  have h' : ∫ ω, Real.exp (-∑ y ∈ S, a y * ‖W (H - y).toNNReal ω‖ ^ 2) ∂P =
      (1 + ∑ y ∈ S, 2 * b y * (H - y))⁻¹ := by
    simpa [hW0] using h
  exact h'

/-- At a fixed level `a`, the local time evaluated at the first positive hitting time of `H` is
almost everywhere measurable. -/
private lemma aemeasurable_localTime_hittingPos {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {B : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B) (hL : IsSemimartingaleLocalTimeField 𝓕 P B L)
    {H : ℝ} (a : ℝ) :
    AEMeasurable (fun ω => L a ((hittingPos B {H} ω).untopD 0) ω) P := by
  have hBM : IsContinuousLocalMartingale 𝓕 P B := (Kallenberg.isCovariation_brownian hB.1 hB.2).1
  have hBX : IsContinuousSemimartingale 𝓕 P B := Kallenberg.isContinuousSemimartingale_examples.1 B hBM
  obtain ⟨Y, hYstrong, hYcont, hBY⟩ :=
    Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕 hBM.stronglyAdapted hBM.continuous
  have hτ : IsStoppingTime 𝓕 (hittingPos Y {H}) := by
    have h1 := Kallenberg.isWeaklyOptional_iff.1 (Kallenberg.isWeaklyOptional_hittingPos_of_isClosed
      (fun t => (hYstrong t).measurable) hYcont (isClosed_singleton (x := H)))
    rwa [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] at h1
  have hτmeas : Measurable fun ω => (hittingPos Y {H} ω).untopD 0 :=
    Kallenberg.Internal.Feller.measurable_untopD_of_isStoppingTime hτ
  obtain ⟨hLad, hLcont⟩ := (Kallenberg.exists_isSemimartingaleLocalTime_and_unique h𝓕 hBX a).2.2
    (L a) (hL.isSemimartingaleLocalTime a)
  have hLstrong : StronglyAdapted 𝓕 (L a) := fun t => (hLad t).stronglyMeasurable
  obtain ⟨L', hL'strong, hL'cont, hLL'⟩ :=
    Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕 hLstrong
      (hLcont.mono fun ω h => h.1)
  have hL'eval : Measurable fun ω => L' ((hittingPos Y {H} ω).untopD 0) ω :=
    Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
      (fun t => (hL'strong t).measurable.mono (𝓕.le t) le_rfl) (fun ω => (hL'cont ω).isRightContinuous) hτmeas
  refine hL'eval.aemeasurable.congr ?_
  filter_upwards [hBY, hLL'] with ω hBYω hLL'ω
  have hhit : hittingPos B {H} ω = hittingPos Y {H} ω := by
    have hset : {t : ℝ≥0 | 0 < t ∧ B t ω ∈ ({H} : Set ℝ)} =
        {t : ℝ≥0 | 0 < t ∧ Y t ω ∈ ({H} : Set ℝ)} := by
      ext t
      simp [hBYω t]
    simp only [hittingPos, hset]
  rw [hhit]
  exact (hLL'ω ((hittingPos Y {H} ω).untopD 0)).symm

/-- Almost surely, the local time at the levels `H * (1 - t)` evaluated at the first hitting time
of `H` is continuous in `t ∈ [0, 1]`. -/
private lemma ae_continuous_localTime_hittingPos {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {B : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B) (hL : IsSemimartingaleLocalTimeField 𝓕 P B L)
    (H : ℝ) :
    ∀ᵐ ω ∂P, Continuous fun t : I => L (H * (1 - (t : ℝ))) ((hittingPos B {H} ω).untopD 0) ω := by
  have hBM : IsContinuousLocalMartingale 𝓕 P B := (Kallenberg.isCovariation_brownian hB.1 hB.2).1
  have hcont_uncurry := Kallenberg.ae_continuous_uncurry_of_isSemimartingaleLocalTimeField h𝓕 hBM hL
  filter_upwards [hcont_uncurry] with ω hcontω
  let T : ℝ≥0 := (hittingPos B {H} ω).untopD 0
  have hφc : Continuous fun t : I => H * (1 - (t : ℝ)) := by fun_prop
  have hpair : Continuous fun t : I => (H * (1 - (t : ℝ)), T) := hφc.prodMk continuous_const
  exact hcontω.comp hpair

/-- [kallenberg2021], Theorem 29.17 (Ray, Knight): the local times of a Brownian motion at the
levels `H * (1 - t)` up to the first positive hitting time of `H > 0` form, as a process on
`[0, 1]`, the same process as the squared norm of a planar Brownian motion sampled at times
`H * t`. -/
theorem RayKnight.ray_height {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {B : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B) (hL : IsSemimartingaleLocalTimeField 𝓕 P B L)
    {H : ℝ} (hH : 0 < H) :
    (∀ᵐ ω ∂P, hittingPos B {H} ω ≠ ⊤) ∧
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
        (W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 2)),
        IsProbabilityMeasure P' ∧ IsBrownianVec W P' ∧
          IdentDistrib
            (fun ω (t : I) ↦ L (H * (1 - (t : ℝ))) ((hittingPos B {H} ω).untopD 0) ω)
            (fun ω (t : I) ↦ ‖W (H.toNNReal * unitInterval.toNNReal t) ω‖ ^ 2) P P' := by
  classical
  have hfin : ∀ᵐ ω ∂P, hittingPos B {H} ω ≠ ⊤ :=
    (Kallenberg.Internal.LocalTime.TanakaTransform.transform (L := L) h𝓕 hB hH ∅ (by simp)
      (fun _ => 0) (fun _ => 0) (by simp) (by simp) (by simp) (by simp)).1
  obtain ⟨Ω', m', P', W, hP', hWm, hW0, hWcont, hW⟩ :=
    Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous 2
  have nodeRayKnightProbabilityMeasure : IsProbabilityMeasure P' := hP'
  let X : I → Ω → ℝ := fun t ω => L (H * (1 - (t : ℝ))) ((hittingPos B {H} ω).untopD 0) ω
  let Y : I → Ω' → ℝ := fun t ω => ‖W (H.toNNReal * unitInterval.toNNReal t) ω‖ ^ 2
  have hXm : ∀ t : I, AEMeasurable (X t) P := fun t =>
    aemeasurable_localTime_hittingPos h𝓕 hB hL (H * (1 - (t : ℝ)))
  have hXc : ∀ᵐ ω ∂P, Continuous fun t : I => X t ω :=
    ae_continuous_localTime_hittingPos h𝓕 hB hL H
  have hmono := Kallenberg.ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓕 hL
  have hXnn : ∀ t : I, ∀ᵐ ω ∂P, 0 ≤ X t ω := by
    intro t
    filter_upwards [hmono] with ω hω
    dsimp only [X]
    have h1 : L (H * (1 - (t : ℝ))) 0 ω = 0 := (hω.1 (H * (1 - (t : ℝ)))).1
    have h2 : Monotone fun s => L (H * (1 - (t : ℝ))) s ω :=
      (hω.1 (H * (1 - (t : ℝ)))).2.1
    have h3 : L (H * (1 - (t : ℝ))) 0 ω ≤
        L (H * (1 - (t : ℝ))) ((hittingPos B {H} ω).untopD 0) ω :=
      h2 zero_le
    rwa [h1] at h3
  have hYm : ∀ t : I, AEMeasurable (Y t) P' := by
    intro t
    dsimp only [Y]
    exact (((continuous_norm.pow 2).measurable).comp (hWm _)).aemeasurable
  have hYc : ∀ᵐ ω ∂P', Continuous fun t : I => Y t ω := by
    filter_upwards with ω
    dsimp only [Y]
    have hcont : Continuous fun t : I => H.toNNReal * unitInterval.toNNReal t :=
      continuous_const.mul unitInterval.toNNReal_continuous
    exact ((hWcont ω).comp hcont).norm.pow 2
  have hYnn : ∀ t : I, ∀ᵐ ω ∂P', 0 ≤ Y t ω := by
    intro t
    filter_upwards with ω
    dsimp only [Y]
    exact sq_nonneg _
  have hLap : ∀ (J : Finset I) (a : I → ℝ), (∀ i ∈ J, 0 ≤ a i) →
      ∫ ω, Real.exp (-∑ i ∈ J, a i * X i ω) ∂P =
        ∫ ω, Real.exp (-∑ i ∈ J, a i * Y i ω) ∂P' := by
    intro J a ha
    let φ : I → ℝ := fun t => H * (1 - (t : ℝ))
    have hφ_inj : ∀ t₁ t₂ : I, φ t₁ = φ t₂ → t₁ = t₂ := by
      intro t₁ t₂ h
      apply Subtype.ext
      have hHne : H ≠ 0 := ne_of_gt hH
      dsimp only [φ] at h
      have hsub : 1 - (t₁ : ℝ) = 1 - (t₂ : ℝ) := by
        exact mul_left_cancel₀ hHne h
      linarith
    set S : Finset ℝ := J.image φ with hS_def
    let aR : ℝ → ℝ := fun x => if h : ∃ t ∈ J, φ t = x then a (Classical.choose h) else 0
    have haR : ∀ x ∈ Set.Icc 0 H, 0 ≤ aR x := by
      intro x _
      dsimp only [aR]
      split_ifs with h
      · exact ha (Classical.choose h) (Classical.choose_spec h).1
      · exact le_rfl
    have hS : ∀ x ∈ S, x ∈ Set.Icc 0 H := by
      intro x hx
      rw [hS_def] at hx
      rcases Finset.mem_image.1 hx with ⟨t, htJ, rfl⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      constructor
      · dsimp only [φ]; nlinarith
      · dsimp only [φ]; nlinarith
    have htime (t : I) : H.toNNReal * unitInterval.toNNReal t = (H - φ t).toNNReal := by
      apply NNReal.coe_injective
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have hHφ : 0 ≤ H - φ t := by
        dsimp only [φ]
        nlinarith [mul_nonneg hH.le ht0]
      rw [NNReal.coe_mul, Real.coe_toNNReal' (H - φ t), max_eq_left hHφ,
        Real.coe_toNNReal H hH.le]
      change H * (t : ℝ) = H - φ t
      dsimp only [φ]
      ring
    have haR_phi : ∀ t ∈ J, aR (φ t) = a t := by
      intro t ht
      dsimp only [aR]
      have hex : ∃ t' ∈ J, φ t' = φ t := ⟨t, ht, rfl⟩
      rw [dite_eq_left hex]
      congr 1
      exact hφ_inj _ _ (Classical.choose_spec hex).2
    have hsum_R (g : ℝ → ℝ) :
        ∑ x ∈ S, aR x * g x = ∑ t ∈ J, a t * g (φ t) := by
      rw [hS_def, Finset.sum_image (fun t₁ _ t₂ _ heq => hφ_inj t₁ t₂ heq)]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [haR_phi t ht]
    obtain ⟨b, hb0, hbeq, hplanar⟩ :=
      planar_laplace_eq_inv hWm hW hW0 hH aR haR S hS
    have htanaka := Kallenberg.Internal.LocalTime.TanakaTransform.transform h𝓕 hB hH S hS aR b
      (fun x hx => haR x (hS x hx)) hb0 hbeq (fun x _ => hL.isSemimartingaleLocalTime x)
    have hmain :
        ∫ ω, Real.exp (-∑ x ∈ S, aR x * L x ((hittingPos B {H} ω).untopD 0) ω) ∂P =
          ∫ ω, Real.exp (-∑ x ∈ S, aR x * ‖W (H - x).toNNReal ω‖ ^ 2) ∂P' :=
      htanaka.2.trans hplanar.symm
    calc
      ∫ ω, Real.exp (-∑ i ∈ J, a i * X i ω) ∂P
          = ∫ ω, Real.exp (-∑ x ∈ S, aR x * L x ((hittingPos B {H} ω).untopD 0) ω) ∂P := by
            congr 1
            funext ω
            congr 1
            congr 1
            dsimp only [X, φ]
            exact (hsum_R (fun x => L x ((hittingPos B {H} ω).untopD 0) ω)).symm
      _ = ∫ ω, Real.exp (-∑ x ∈ S, aR x * ‖W (H - x).toNNReal ω‖ ^ 2) ∂P' := hmain
      _ = ∫ ω, Real.exp (-∑ i ∈ J, a i * Y i ω) ∂P' := by
            congr 1
            funext ω
            congr 1
            congr 1
            dsimp only [Y]
            simp_rw [htime]
            rw [← hsum_R (fun x => ‖W (H - x).toNNReal ω‖ ^ 2)]
  have hident : IdentDistrib (fun ω (t : I) => X t ω) (fun ω (t : I) => Y t ω) P P' :=
    Kallenberg.Internal.LocalTime.identDistrib_of_laplace hXm hYm hXc hYc hXnn hYnn hLap
  refine ⟨hfin, Ω', m', P', W, hP', hW, ?_⟩
  simpa only [X, Y] using hident

/-- [kallenberg2021], Theorem 29.17 (Ray, Knight): let `B` be an `𝓕`-Brownian motion with local time
`L`, in the version that is regular in the level, and let `τ = inf {t > 0 ; B_t = 1}`, which is
almost surely finite. Then the process `S_t = L_τ^{1 - t}`, `t ∈ [0, 1]`, is a squared Bessel
process of order `2`, started at `0`. -/
theorem isSquaredBesselOnUnitInterval_localTime_hittingPos {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {B : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B) (hL : IsSemimartingaleLocalTimeField 𝓕 P B L) :
    (∀ᵐ ω ∂P, hittingPos B {1} ω ≠ ⊤) ∧
      IsSquaredBesselOnUnitInterval 2 (fun t ω ↦ L (1 - (t : ℝ)) ((hittingPos B {1} ω).untopD 0) ω) P := by
  obtain ⟨hfin, Ω', m', P', W, hP', hW, hident⟩ := RayKnight.ray_height h𝓕 hB hL zero_lt_one
  refine ⟨hfin, ?_⟩
  refine ⟨by simpa using ae_continuous_localTime_hittingPos h𝓕 hB hL 1, ?_⟩
  refine ⟨Ω', m', P', W, hP', hW, ?_⟩
  simpa using hident

end Kallenberg.Internal.LocalTime
