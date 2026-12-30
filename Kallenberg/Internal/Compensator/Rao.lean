/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Martingale.ContinuousTime
public import Kallenberg.LimitTheorems.Series
public import Kallenberg.Internal.Compensator.NullSets
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Auxiliary results ([kallenberg2021], 10.7)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.DoobMeyer`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0

namespace Kallenberg.Internal.Compensator

/-! ### Dyadic grids -/

/-- The `k`-th point of the `n`-th dyadic grid, `k / 2^n`. -/
private noncomputable def dyadicTime (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / (2 ^ n : ℝ≥0)

private lemma dyadicTime_zero (n : ℕ) : dyadicTime n 0 = 0 := by
  simp [dyadicTime]

private lemma dyadicTime_succ (n k : ℕ) :
    dyadicTime n (k + 1) = dyadicTime n k + (2 ^ n : ℝ≥0)⁻¹ := by
  unfold dyadicTime
  rw [Nat.cast_add, Nat.cast_one, add_div, div_eq_mul_inv, div_eq_mul_inv]
  ring

private lemma dyadicTime_strictMono (n : ℕ) : StrictMono (dyadicTime n) := by
  intro a b hab
  unfold dyadicTime
  exact div_lt_div_of_pos_right (by exact_mod_cast hab) (by positivity)

private lemma dyadicTime_mono (n : ℕ) : Monotone (dyadicTime n) :=
  (dyadicTime_strictMono n).monotone

private lemma dyadicTime_tendsto_atTop (n : ℕ) : Tendsto (dyadicTime n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨k, hk⟩ := exists_nat_gt (b * (2 ^ n : ℝ≥0))
  refine ⟨k, fun j hj => ?_⟩
  have hk1 : b * (2 ^ n : ℝ≥0) < (k : ℝ≥0) := by exact_mod_cast hk
  have hj1 : (k : ℝ≥0) ≤ (j : ℝ≥0) := by exact_mod_cast hj
  unfold dyadicTime
  rw [le_div_iff₀ (by positivity)]
  exact (hk1.le).trans hj1

private lemma dyadicTime_le_iff (n : ℕ) (k : ℕ) (t : ℝ≥0) :
    dyadicTime n k ≤ t ↔ k ≤ ⌊(2 ^ n : ℝ≥0) * t⌋₊ := by
  have hmain : dyadicTime n k ≤ t ↔ (k : ℝ≥0) ≤ (2 ^ n : ℝ≥0) * t := by
    unfold dyadicTime
    rw [div_le_iff₀ (by positivity)]
    constructor <;> intro h
    · simpa [mul_comm] using h
    · simpa [mul_comm] using h
  rw [hmain]
  constructor
  · intro h
    exact Nat.le_floor (by exact_mod_cast h)
  · intro h
    have hk : (k : ℝ≥0) ≤ ((⌊(2 ^ n : ℝ≥0) * t⌋₊ : ℕ) : ℝ≥0) := by exact_mod_cast h
    have h2 : ((⌊(2 ^ n : ℝ≥0) * t⌋₊ : ℕ) : ℝ≥0) ≤ (2 ^ n : ℝ≥0) * t := by
      have hle := Nat.floor_le (a := (2 ^ n : ℝ≥0) * t) (by positivity : (0 : ℝ≥0) ≤ _)
      exact_mod_cast hle
    exact hk.trans h2

/-- The filtration sampled on the `n`-th dyadic grid. -/
private noncomputable def dyadicFiltration {Ω : Type*} {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) (n : ℕ) : Filtration ℕ m where
  seq k := 𝓕 (dyadicTime n k)
  mono' _ _ hij A hA := 𝓕.mono (dyadicTime_mono n hij) A hA
  le' k A hA := 𝓕.le (dyadicTime n k) A hA

/-- The process sampled on the `n`-th dyadic grid. -/
private noncomputable def dyadicProcess {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℕ → Ω → ℝ :=
  fun k ω => X (dyadicTime n k) ω

private lemma dyadicProcess_submartingale {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P) (n : ℕ) :
    Submartingale (dyadicProcess X n) (dyadicFiltration 𝓕 n) P := by
  refine ⟨fun k => (hX.1 (dyadicTime n k)).mono (by rfl), ?_, fun k => hX.2.2 (dyadicTime n k)⟩
  intro i j hij
  exact hX.2.1 (dyadicTime n i) (dyadicTime n j) (dyadicTime_mono n hij)

/-- The discrete compensator on the `n`-th dyadic grid. -/
private noncomputable def gridAn {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℕ → Ω → ℝ :=
  predictablePart (dyadicProcess X n) (dyadicFiltration 𝓕 n) P

/-- The martingale part on the `n`-th dyadic grid. -/
private noncomputable def gridMn {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℕ → Ω → ℝ :=
  martingalePart (dyadicProcess X n) (dyadicFiltration 𝓕 n) P

private lemma gridAn_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) : gridAn 𝓕 P X n 0 = 0 := by
  simp [gridAn]

private lemma gridAn_add_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n k : ℕ) :
    gridAn 𝓕 P X n (k + 1) = gridAn 𝓕 P X n k +
      P[X (dyadicTime n (k + 1)) - X (dyadicTime n k) | 𝓕 (dyadicTime n k)] := by
  unfold gridAn predictablePart
  rw [Finset.sum_range_succ]
  simp only [dyadicFiltration]
  rfl

private lemma gridAn_monotone {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P) (n : ℕ) :
    ∀ᵐ ω ∂P, Monotone fun k => gridAn 𝓕 P X n k ω :=
  (dyadicProcess_submartingale hX n).monotone_predictablePart

private lemma gridAn_nonneg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ k, 0 ≤ gridAn 𝓕 P X n k ω :=
  (dyadicProcess_submartingale hX n).predictablePart_nonneg

private lemma gridAn_measurable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n k : ℕ) :
    Measurable (gridAn 𝓕 P X n k) := by
  classical
  unfold gridAn predictablePart
  exact (Finset.stronglyMeasurable_sum (Finset.range k) fun i _ =>
    (stronglyMeasurable_condExp (μ := P) (m := 𝓕 (dyadicTime n i))
      (f := dyadicProcess X n (i + 1) - dyadicProcess X n i)).mono (𝓕.le _)).measurable

private lemma gridAn_stronglyMeasurable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n k : ℕ) :
    StronglyMeasurable (gridAn 𝓕 P X n k) :=
  (gridAn_measurable 𝓕 X n k).stronglyMeasurable

private lemma gridMn_martingale {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (n : ℕ) :
    Martingale (gridMn 𝓕 P X n) (dyadicFiltration 𝓕 n) P :=
  martingale_martingalePart (fun k => hX.1 (dyadicTime n k)) (fun k => hX.2.2 (dyadicTime n k))

private lemma gridMn_integrable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (n k : ℕ) :
    Integrable (gridMn 𝓕 P X n k) P :=
  (gridMn_martingale hX n).integrable k

private lemma gridAn_integrable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (n k : ℕ) :
    Integrable (gridAn 𝓕 P X n k) P := by
  have hEq : gridAn 𝓕 P X n k = dyadicProcess X n k - gridMn 𝓕 P X n k := by
    unfold gridMn
    rw [martingalePart]
    abel
  rw [hEq]
  exact (hX.2.2 (dyadicTime n k)).sub (gridMn_integrable hX n k)

private lemma gridAn_integral_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (n k : ℕ) :
    ∫ ω, gridAn 𝓕 P X n k ω ∂P =
      (∫ ω, X (dyadicTime n k) ω ∂P) - ∫ ω, X 0 ω ∂P := by
  induction k with
  | zero =>
    simp only [gridAn_zero, Pi.zero_apply, integral_zero, dyadicTime_zero]
    rw [sub_self]
  | succ k ih =>
    rw [gridAn_add_one]
    change ∫ ω, gridAn 𝓕 P X n k ω +
      (P[X (dyadicTime n (k + 1)) - X (dyadicTime n k) | 𝓕 (dyadicTime n k)]) ω ∂P = _
    rw [integral_add (gridAn_integrable hX n k) integrable_condExp]
    change (∫ ω, gridAn 𝓕 P X n k ω ∂P) + (∫ ω,
      (P[X (dyadicTime n (k + 1)) - X (dyadicTime n k) | 𝓕 (dyadicTime n k)]) ω ∂P) = _
    rw [integral_condExp (𝓕.le _)]
    change (∫ ω, gridAn 𝓕 P X n k ω ∂P) +
      (∫ ω, (X (dyadicTime n (k + 1)) - X (dyadicTime n k)) ω ∂P) = _
    have hsub : (∫ ω, (X (dyadicTime n (k + 1)) - X (dyadicTime n k)) ω ∂P) =
        (∫ ω, X (dyadicTime n (k + 1)) ω ∂P) - ∫ ω, X (dyadicTime n k) ω ∂P := by
      simpa only [Pi.sub_apply] using
        integral_sub (hX.2.2 (dyadicTime n (k + 1))) (hX.2.2 (dyadicTime n k))
    rw [hsub, ih]
    ring

/-! ### Uniform integrability of the submartingale and its terminal value -/

private lemma uniformIntegrable_of_classD {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hD : IsClassD 𝓕 P X) :
    UniformIntegrable (fun t : ℝ≥0 => X t) 1 P := by
  let g : ℝ≥0 → {τ : Ω → ℝ≥0 // IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)} :=
    fun t => ⟨fun _ => t, isStoppingTime_const 𝓕 t⟩
  refine ⟨hD.uniformIntegrable.1.comp g, ?_⟩
  obtain ⟨C, hC⟩ := hD.uniformIntegrable.2
  exact ⟨C, fun t => hC (g t)⟩

private lemma eLpNorm_pos_part_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    eLpNorm (fun ω => (f ω)⁺) 1 P ≤ eLpNorm f 1 P := by
  have hpos : AEStronglyMeasurable (fun ω => (f ω)⁺) P := by
    have h0 : AEStronglyMeasurable (fun _ : Ω => (0 : ℝ)) P := aestronglyMeasurable_const
    convert hf.sup h0 using 1
  refine eLpNorm_mono hpos ?_
  intro ω
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

private lemma uniformIntegrable_pos_part {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ι : Type*} {f : ι → Ω → ℝ} (hf : UniformIntegrable f 1 P) :
    UniformIntegrable (fun i ω => (f i ω)⁺) 1 P := by
  refine ⟨?_, ?_⟩
  · rw [unifIntegrable_iff]
    have hfu : UnifIntegrable f 1 P := hf.1
    rw [unifIntegrable_iff] at hfu
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hfu ε hε
    refine ⟨δ, hδ, fun i s hs => ?_⟩
    exact (eLpNorm_pos_part_le ((hf.aestronglyMeasurable i).restrict)).trans (hδ' i s hs)
  · obtain ⟨C, hC⟩ := hf.2
    exact ⟨C, fun i => (eLpNorm_pos_part_le (hf.aestronglyMeasurable i)).trans (hC i)⟩

private lemma mean_mono {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P) {s t : ℝ≥0}
    (hst : s ≤ t) : (∫ ω, X s ω ∂P) ≤ ∫ ω, X t ω ∂P := by
  have h1 := hX.2.1 s t hst
  have h2 : ∫ ω, X s ω ∂P ≤ ∫ ω, P[X t | 𝓕 s] ω ∂P :=
    integral_mono_ae (hX.2.2 s) integrable_condExp h1
  have h3 : ∫ ω, P[X t | 𝓕 s] ω ∂P = ∫ ω, X t ω ∂P :=
    integral_condExp (𝓕.le s)
  exact h2.trans_eq h3

private lemma tendsto_integral_of_UI_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : UniformIntegrable f 1 P) (hg : Integrable g P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
  have hLp := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 1)
    ENNReal.one_ne_top (fun n => (hf.memLp n).aestronglyMeasurable)
    (memLp_one_iff_integrable.2 hg) hf.1 hlim
  have htoReal : Tendsto (fun n => (eLpNorm (f n - g) 1 P).toReal) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hLp
  have hle (n : ℕ) : ‖(∫ ω, f n ω ∂P) - ∫ ω, g ω ∂P‖ ≤
      (eLpNorm (f n - g) 1 P).toReal := by
    have hIntN : Integrable (f n) P := memLp_one_iff_integrable.1 (hf.memLp n)
    have hsub : (∫ ω, f n ω ∂P) - ∫ ω, g ω ∂P = ∫ ω, (f n ω - g ω) ∂P :=
      (integral_sub hIntN hg).symm
    rw [hsub]
    have hInt : Integrable (fun ω => f n ω - g ω) P := hIntN.sub hg
    calc
      ‖∫ ω, f n ω - g ω ∂P‖ ≤ ∫ ω, ‖f n ω - g ω‖ ∂P := norm_integral_le_integral_norm _
      _ = (eLpNorm (f n - g) 1 P).toReal := by
        change ∫ ω, ‖f n ω - g ω‖ ∂P = (eLpNorm (fun ω => f n ω - g ω) 1 P).toReal
        rw [eLpNorm_one_eq_lintegral_enorm hInt.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_enorm hInt]
        have hint_nonneg : 0 ≤ ∫ ω, ‖f n ω - g ω‖ ∂P :=
          integral_nonneg (fun ω => norm_nonneg _)
        exact (ENNReal.toReal_ofReal hint_nonneg).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htoReal
    (fun n => norm_nonneg _) hle

private lemma uniformIntegrable_comp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ι ι' : Type*} {f : ι → Ω → ℝ} (g : ι' → ι) (hf : UniformIntegrable f 1 P) :
    UniformIntegrable (f ∘ g) 1 P := by
  refine ⟨hf.1.comp g, ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨C, fun i => hC (g i)⟩

/-- The extended-real supremum of the dyadic compensator. -/
private noncomputable def gridAInfE {Ω : Type*} {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ k, ENNReal.ofReal (gridAn 𝓕 P X n k ω)

/-- The terminal value of the dyadic compensator. -/
private noncomputable def gridAInf {Ω : Type*} {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => (gridAInfE 𝓕 P X n ω).toReal

private lemma gridAInfE_measurable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) :
    Measurable (gridAInfE 𝓕 P X n) := by
  unfold gridAInfE
  exact Measurable.iSup fun k => (gridAn_measurable 𝓕 X n k).ennreal_ofReal

private lemma gridAInf_measurable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) :
    Measurable (gridAInf 𝓕 P X n) :=
  ENNReal.measurable_toReal.comp (gridAInfE_measurable 𝓕 X n)

private lemma gridAInf_nonneg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ gridAInf 𝓕 P X n ω :=
  ENNReal.toReal_nonneg

private lemma gridAn_lintegral_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (n k : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (gridAn 𝓕 P X n k ω) ∂P) =
      ENNReal.ofReal ((∫ ω, X (dyadicTime n k) ω ∂P) - ∫ ω, X 0 ω ∂P) := by
  have hnn : 0 ≤ᵐ[P] gridAn 𝓕 P X n k :=
    (gridAn_nonneg hX n).mono fun ω hω => hω k
  rw [← ofReal_integral_eq_lintegral_ofReal (gridAn_integrable hX n k) hnn,
    gridAn_integral_eq hX n k]

private lemma gridAInfE_lintegral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (n : ℕ) :
    (∫⁻ ω, gridAInfE 𝓕 P X n ω ∂P) =
      ⨆ k, ENNReal.ofReal ((∫ ω, X (dyadicTime n k) ω ∂P) - ∫ ω, X 0 ω ∂P) := by
  unfold gridAInfE
  rw [lintegral_iSup' (fun k => ((gridAn_measurable 𝓕 X n k).ennreal_ofReal).aemeasurable)]
  · exact iSup_congr fun k => gridAn_lintegral_eq hX n k
  · filter_upwards [gridAn_monotone hX n] with ω hm
    exact fun i j hij => ENNReal.ofReal_le_ofReal (hm hij)

private lemma gridAInfE_lintegral_of_tendsto {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω))) (n : ℕ) :
    (∫⁻ ω, gridAInfE 𝓕 P X n ω ∂P) =
      ENNReal.ofReal ((∫ ω, ξ ω ∂P) - ∫ ω, X 0 ω ∂P) := by
  rw [gridAInfE_lintegral hX n]
  let s : ℕ → ℝ := fun k => (∫ ω, X (dyadicTime n k) ω ∂P) - ∫ ω, X 0 ω ∂P
  have hseqUI : UniformIntegrable (fun k : ℕ => X (dyadicTime n k)) 1 P := by
    simpa [Function.comp_def] using uniformIntegrable_comp (fun k : ℕ => dyadicTime n k) hXUI
  have hlimseq : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => X (dyadicTime n k) ω) atTop (𝓝 (ξ ω)) :=
    hlim.mono fun ω hω => hω.comp (dyadicTime_tendsto_atTop n)
  have hmeanT : Tendsto s atTop (𝓝 ((∫ ω, ξ ω ∂P) - ∫ ω, X 0 ω ∂P)) :=
    (tendsto_integral_of_UI_ae hseqUI hξ hlimseq).sub_const _
  have hmono : Monotone fun k => ENNReal.ofReal (s k) := by
    intro i j hij
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (mean_mono hX (dyadicTime_mono n hij)) _)
  have hTENN : Tendsto (fun k => ENNReal.ofReal (s k)) atTop
      (𝓝 (ENNReal.ofReal ((∫ ω, ξ ω ∂P) - ∫ ω, X 0 ω ∂P))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hmeanT
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) hTENN

private lemma gridAn_gridAInf_lim {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω))) (n : ℕ) :
    (∀ᵐ ω ∂P, gridAInfE 𝓕 P X n ω ≠ ⊤) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k => gridAn 𝓕 P X n k ω) atTop
        (𝓝 (gridAInf 𝓕 P X n ω)) := by
  have hlin := gridAInfE_lintegral_of_tendsto hX hXUI hξ hlim n
  have hne : (∫⁻ ω, gridAInfE 𝓕 P X n ω ∂P) ≠ ⊤ := by
    rw [hlin]
    exact ENNReal.ofReal_ne_top
  have hlt := ae_lt_top (gridAInfE_measurable 𝓕 X n) hne
  have hneae : ∀ᵐ ω ∂P, gridAInfE 𝓕 P X n ω ≠ ⊤ :=
    hlt.mono fun ω hω => hω.ne
  refine ⟨hneae, ?_⟩
  filter_upwards [gridAn_monotone hX n, gridAn_nonneg hX n, hneae] with ω hm hn htop
  have hmonoE : Monotone fun k => ENNReal.ofReal (gridAn 𝓕 P X n k ω) :=
    fun i j hij => ENNReal.ofReal_le_ofReal (hm hij)
  have hTE := tendsto_atTop_iSup (f := fun k => ENNReal.ofReal (gridAn 𝓕 P X n k ω)) hmonoE
  have hcont := (ENNReal.continuousAt_toReal htop).tendsto.comp hTE
  refine hcont.congr' ?_
  filter_upwards with k
  exact ENNReal.toReal_ofReal (hn k)

private lemma gridAInf_integrable_and_integral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω))) (n : ℕ) :
    Integrable (gridAInf 𝓕 P X n) P ∧
      (∫ ω, gridAInf 𝓕 P X n ω ∂P) = (∫ ω, ξ ω ∂P) - ∫ ω, X 0 ω ∂P := by
  have hlin := gridAInfE_lintegral_of_tendsto hX hXUI hξ hlim n
  have hAe : ∀ᵐ ω ∂P, ENNReal.ofReal (gridAInf 𝓕 P X n ω) = gridAInfE 𝓕 P X n ω := by
    filter_upwards [(gridAn_gridAInf_lim hX hXUI hξ hlim n).1] with ω hω
    exact ENNReal.ofReal_toReal hω
  have hlinA : (∫⁻ ω, ENNReal.ofReal (gridAInf 𝓕 P X n ω) ∂P) =
      ENNReal.ofReal ((∫ ω, ξ ω ∂P) - ∫ ω, X 0 ω ∂P) := by
    rw [lintegral_congr_ae hAe, hlin]
  have hne : (∫⁻ ω, ENNReal.ofReal (gridAInf 𝓕 P X n ω) ∂P) ≠ ⊤ := by
    rw [hlinA]
    exact ENNReal.ofReal_ne_top
  have hInt : Integrable (gridAInf 𝓕 P X n) P :=
    (lintegral_ofReal_ne_top_iff_integrable (gridAInf_measurable 𝓕 X n).aestronglyMeasurable
      (Eventually.of_forall (gridAInf_nonneg 𝓕 X n))).1 hne
  refine ⟨hInt, ?_⟩
  have hnorm : ENNReal.ofReal (∫ ω, gridAInf 𝓕 P X n ω ∂P) =
      ENNReal.ofReal ((∫ ω, ξ ω ∂P) - ∫ ω, X 0 ω ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (gridAInf_nonneg 𝓕 X n))]
    exact hlinA
  have hnonneg : 0 ≤ (∫ ω, ξ ω ∂P) - ∫ ω, X 0 ω ∂P := by
    have hseqUI : UniformIntegrable (fun k : ℕ => X (dyadicTime n k)) 1 P := by
      simpa [Function.comp_def] using uniformIntegrable_comp (fun k : ℕ => dyadicTime n k) hXUI
    have hlimseq : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => X (dyadicTime n k) ω) atTop (𝓝 (ξ ω)) :=
      hlim.mono fun ω hω => hω.comp (dyadicTime_tendsto_atTop n)
    have hmeanT : Tendsto (fun k : ℕ => (∫ ω, X (dyadicTime n k) ω ∂P) - ∫ ω, X 0 ω ∂P)
        atTop (𝓝 ((∫ ω, ξ ω ∂P) - ∫ ω, X 0 ω ∂P)) :=
      (tendsto_integral_of_UI_ae hseqUI hξ hlimseq).sub_const _
    refine ge_of_tendsto' hmeanT fun k => sub_nonneg.2 ?_
    simpa [dyadicTime_zero] using mean_mono hX (dyadicTime_mono n (Nat.zero_le k))
  have hInt_nonneg : 0 ≤ ∫ ω, gridAInf 𝓕 P X n ω ∂P := integral_nonneg (gridAInf_nonneg 𝓕 X n)
  exact (ENNReal.ofReal_eq_ofReal_iff hInt_nonneg hnonneg).mp hnorm

/-! ### Crossing times for the dyadic compensator -/

open Classical in
private noncomputable def gridCrossIdx {Ω : Type*} {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) (ω : Ω) :
    WithTop ℕ :=
  if h : ∃ k, r < gridAn 𝓕 P X n (k + 1) ω then (Nat.find h : WithTop ℕ) else ⊤

private lemma gridCrossIdx_le_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) (k : ℕ) (ω : Ω) :
    gridCrossIdx 𝓕 P X n r ω ≤ (k : WithTop ℕ) ↔
      ∃ j ≤ k, r < gridAn 𝓕 P X n (j + 1) ω := by
  classical
  unfold gridCrossIdx
  split_ifs with h
  · constructor
    · intro hle
      exact ⟨Nat.find h, WithTop.coe_le_coe.1 hle, Nat.find_spec h⟩
    · rintro ⟨j, hjk, hj⟩
      exact WithTop.coe_le_coe.2 ((Nat.find_min' h hj).trans hjk)
  · constructor
    · intro hle
      simp at hle
    · rintro ⟨j, -, hj⟩
      exact absurd ⟨j, hj⟩ h

private noncomputable def gridCrossTime {Ω : Type*} {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) :
    Ω → WithTop ℝ≥0 :=
  fun ω => (gridCrossIdx 𝓕 P X n r ω).map (dyadicTime n)

private lemma gridCrossTime_le_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) (t : ℝ≥0) (ω : Ω) :
    gridCrossTime 𝓕 P X n r ω ≤ t ↔
      gridCrossIdx 𝓕 P X n r ω ≤ (⌊(2 ^ n : ℝ≥0) * t⌋₊ : WithTop ℕ) := by
  unfold gridCrossTime
  cases gridCrossIdx 𝓕 P X n r ω with
  | top =>
    rw [WithTop.map_top]
    exact iff_of_false (WithTop.not_top_le_coe t) (WithTop.not_top_le_coe _)
  | coe k =>
    rw [WithTop.map_coe]
    have h1 : ((dyadicTime n k : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ↔ dyadicTime n k ≤ t :=
      WithTop.coe_le_coe
    have h2 : (k : WithTop ℕ) ≤ (⌊(2 ^ n : ℝ≥0) * t⌋₊ : WithTop ℕ) ↔
        k ≤ ⌊(2 ^ n : ℝ≥0) * t⌋₊ := WithTop.coe_le_coe
    exact h1.trans ((dyadicTime_le_iff n k t).trans h2.symm)

private lemma measurableSet_gridCrossIdx_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) (K : ℕ) :
    MeasurableSet[dyadicFiltration 𝓕 n K]
      {ω | gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ)} := by
  have hset : {ω | gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ)} =
      ⋃ j ∈ Finset.range (K + 1), {ω | r < gridAn 𝓕 P X n (j + 1) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro h
      obtain ⟨j, hjK, hj⟩ := (gridCrossIdx_le_iff 𝓕 X n r K ω).1 h
      exact ⟨j, Nat.lt_succ_of_le hjK, hj⟩
    · rintro ⟨j, hjlt, hj⟩
      exact (gridCrossIdx_le_iff 𝓕 X n r K ω).2 ⟨j, Nat.le_of_lt_succ hjlt, hj⟩
  rw [hset]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj => ?_
  have hjK : j ≤ K := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have hmeas : Measurable[dyadicFiltration 𝓕 n j] (gridAn 𝓕 P X n (j + 1)) :=
    (stronglyAdapted_predictablePart (f := dyadicProcess X n) (ℱ := dyadicFiltration 𝓕 n)
      (μ := P) j).measurable
  exact (dyadicFiltration 𝓕 n).mono hjK _ (measurableSet_lt measurable_const hmeas)

private lemma gridCrossTime_isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) :
    IsStoppingTime 𝓕 (gridCrossTime 𝓕 P X n r) := by
  intro t
  have hset : {ω | gridCrossTime 𝓕 P X n r ω ≤ t} =
      {ω | gridCrossIdx 𝓕 P X n r ω ≤ (⌊(2 ^ n : ℝ≥0) * t⌋₊ : WithTop ℕ)} := by
    ext ω
    exact gridCrossTime_le_iff 𝓕 X n r t ω
  rw [hset]
  let K := ⌊(2 ^ n : ℝ≥0) * t⌋₊
  have hK : dyadicTime n K ≤ t := (dyadicTime_le_iff n K t).2 (Nat.le_refl K)
  exact 𝓕.mono hK _ (measurableSet_gridCrossIdx_le 𝓕 X n r K)

private noncomputable def gridCrossIdxTrunc {Ω : Type*} {m : MeasurableSpace Ω}
    (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) (K : ℕ)
    (ω : Ω) : ℕ :=
  WithTop.recTopCoe (C := fun _ => ℕ) K id
    (min (gridCrossIdx 𝓕 P X n r ω) (K : WithTop ℕ))

private lemma gridCrossIdxTrunc_eq_of_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) (K : ℕ) {ω : Ω}
    (h : gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ)) :
    gridCrossIdxTrunc 𝓕 P X n r K ω =
      WithTop.recTopCoe (C := fun _ => ℕ) 0 id (gridCrossIdx 𝓕 P X n r ω) := by
  unfold gridCrossIdxTrunc
  rw [min_eq_left h]
  cases hc : gridCrossIdx 𝓕 P X n r ω with
  | top => rw [hc] at h; simp at h
  | coe j =>
    rw [WithTop.recTopCoe_coe, WithTop.recTopCoe_coe]

private lemma gridCrossIdxTrunc_eq_K_of_not_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) (K : ℕ) {ω : Ω}
    (h : ¬ gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ)) :
    gridCrossIdxTrunc 𝓕 P X n r K ω = K := by
  unfold gridCrossIdxTrunc
  rw [min_eq_right (le_of_not_ge h)]
  rfl

private lemma gridCrossIdxTrunc_le_K {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) (K : ℕ) (ω : Ω) :
    gridCrossIdxTrunc 𝓕 P X n r K ω ≤ K := by
  by_cases h : gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ)
  · rw [gridCrossIdxTrunc_eq_of_le 𝓕 X n r K h]
    cases hc : gridCrossIdx 𝓕 P X n r ω with
    | top => rw [hc] at h; simp at h
    | coe j =>
      have hj : j ≤ K := WithTop.coe_le_coe.1 (hc ▸ h)
      rw [WithTop.recTopCoe_coe]
      exact hj
  · rw [gridCrossIdxTrunc_eq_K_of_not_le 𝓕 X n r K h]

private lemma gridCrossIdxTrunc_le_iff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) (K m : ℕ) (ω : Ω) :
    gridCrossIdxTrunc 𝓕 P X n r K ω ≤ m ↔
      (m < K → gridCrossIdx 𝓕 P X n r ω ≤ (m : WithTop ℕ)) := by
  constructor
  · intro h hm
    by_cases hle : gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ)
    · rw [gridCrossIdxTrunc_eq_of_le 𝓕 X n r K hle] at h
      cases hc : gridCrossIdx 𝓕 P X n r ω with
      | top => rw [hc] at hle; simp at hle
      | coe j =>
        rw [hc] at h
        rw [WithTop.recTopCoe_coe] at h
        exact WithTop.coe_le_coe.2 h
    · rw [gridCrossIdxTrunc_eq_K_of_not_le 𝓕 X n r K hle] at h
      omega
  · intro h
    by_cases hm : m < K
    · have hle0 := h hm
      have hleK : gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ) :=
        hle0.trans (WithTop.coe_le_coe.2 hm.le)
      rw [gridCrossIdxTrunc_eq_of_le 𝓕 X n r K hleK]
      cases hc : gridCrossIdx 𝓕 P X n r ω with
      | top => rw [hc] at hle0; simp at hle0
      | coe j =>
        have hj : j ≤ m := WithTop.coe_le_coe.1 (hc ▸ hle0)
        rw [WithTop.recTopCoe_coe]
        exact hj
    · exact (gridCrossIdxTrunc_le_K 𝓕 X n r K ω).trans (Nat.le_of_not_lt hm)

private lemma gridCrossIdxTrunc_isStoppingTime_grid {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) (K : ℕ) :
    IsStoppingTime (dyadicFiltration 𝓕 n)
      (fun ω => (gridCrossIdxTrunc 𝓕 P X n r K ω : WithTop ℕ)) := by
  intro m
  change MeasurableSet[dyadicFiltration 𝓕 n m]
    {ω | (gridCrossIdxTrunc 𝓕 P X n r K ω : WithTop ℕ) ≤ (m : WithTop ℕ)}
  by_cases hm : m < K
  · have hset : {ω | (gridCrossIdxTrunc 𝓕 P X n r K ω : WithTop ℕ) ≤ (m : WithTop ℕ)} =
        {ω | gridCrossIdx 𝓕 P X n r ω ≤ (m : WithTop ℕ)} := by
      ext ω
      have h := gridCrossIdxTrunc_le_iff (P := P) 𝓕 X n r K m ω
      constructor
      · intro hh
        have hle : gridCrossIdxTrunc 𝓕 P X n r K ω ≤ m := WithTop.coe_le_coe.1 hh
        exact h.1 hle hm
      · intro hh
        exact WithTop.coe_le_coe.2 (h.2 (fun _ => hh))
    rw [hset]
    exact measurableSet_gridCrossIdx_le 𝓕 X n r m
  · have hset : {ω | (gridCrossIdxTrunc 𝓕 P X n r K ω : WithTop ℕ) ≤ (m : WithTop ℕ)} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact WithTop.coe_le_coe.2 ((gridCrossIdxTrunc_le_K 𝓕 X n r K ω).trans (Nat.le_of_not_lt hm))
    rw [hset]
    exact MeasurableSet.univ

private lemma gridCrossTimeTrunc_isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) (K : ℕ) :
    IsStoppingTime 𝓕
      (fun ω => (dyadicTime n (gridCrossIdxTrunc 𝓕 P X n r K ω) : WithTop ℝ≥0)) := by
  intro t
  let M := ⌊(2 ^ n : ℝ≥0) * t⌋₊
  have hset : {ω | (dyadicTime n (gridCrossIdxTrunc 𝓕 P X n r K ω) : WithTop ℝ≥0) ≤ t} =
      {ω | (gridCrossIdxTrunc 𝓕 P X n r K ω : WithTop ℕ) ≤ (M : WithTop ℕ)} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    have h1 : ((dyadicTime n (gridCrossIdxTrunc 𝓕 P X n r K ω) : ℝ≥0) : WithTop ℝ≥0) ≤
        (t : WithTop ℝ≥0) ↔ dyadicTime n (gridCrossIdxTrunc 𝓕 P X n r K ω) ≤ t :=
      WithTop.coe_le_coe
    have h2 : (gridCrossIdxTrunc 𝓕 P X n r K ω : WithTop ℕ) ≤ (M : WithTop ℕ) ↔
        gridCrossIdxTrunc 𝓕 P X n r K ω ≤ M := WithTop.coe_le_coe
    exact h1.trans ((dyadicTime_le_iff n _ t).trans h2.symm)
  rw [hset]
  have hM : dyadicTime n M ≤ t := (dyadicTime_le_iff n M t).2 (Nat.le_refl M)
  exact 𝓕.mono hM _ (gridCrossIdxTrunc_isStoppingTime_grid 𝓕 X n r K M)

private lemma gridCrossIdxTrunc_spec_lt {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (r : ℝ) (K : ℕ) {ω : Ω}
    (hω : gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ)) :
    r < gridAn 𝓕 P X n (gridCrossIdxTrunc 𝓕 P X n r K ω + 1) ω := by
  have hle : gridCrossIdxTrunc 𝓕 P X n r K ω ≤ K :=
    (gridCrossIdxTrunc_le_K 𝓕 X n r K ω)
  -- first identify the truncated index with the true crossing index
  cases hc : gridCrossIdx 𝓕 P X n r ω with
  | top => rw [hc] at hω; simp at hω
  | coe j =>
    have hjK : j ≤ K := WithTop.coe_le_coe.1 (hc ▸ hω)
    have htr : gridCrossIdxTrunc 𝓕 P X n r K ω = j := by
      rw [gridCrossIdxTrunc_eq_of_le 𝓕 X n r K hω]
      rw [hc]
      exact WithTop.recTopCoe_coe (C := fun _ => ℕ) 0 (fun k => k) j
    rw [htr]
    have hc' : gridCrossIdx 𝓕 P X n r ω = (j : WithTop ℕ) := hc
    unfold gridCrossIdx at hc'
    classical
    split_ifs at hc' with h
    · have hfind : Nat.find h = j := WithTop.coe_eq_coe.1 hc'
      rw [← hfind]
      exact Nat.find_spec h
    · simp at hc'

private lemma gridCrossIdxTrunc_spec_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    {r : ℝ} (hr : 0 ≤ r) (n K : ℕ) {ω : Ω}
    (hω : gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ)) :
    gridAn 𝓕 P X n (gridCrossIdxTrunc 𝓕 P X n r K ω) ω ≤ r := by
  cases hc : gridCrossIdx 𝓕 P X n r ω with
  | top => rw [hc] at hω; simp at hω
  | coe j =>
    have htr : gridCrossIdxTrunc 𝓕 P X n r K ω = j := by
      rw [gridCrossIdxTrunc_eq_of_le 𝓕 X n r K hω]
      rw [hc]
      exact WithTop.recTopCoe_coe (C := fun _ => ℕ) 0 (fun k => k) j
    rw [htr]
    cases j with
    | zero => simpa [gridAn_zero] using hr
    | succ i =>
      by_contra hnot
      have hgt : r < gridAn 𝓕 P X n (i + 1) ω := lt_of_not_ge hnot
      have hle : gridCrossIdx 𝓕 P X n r ω ≤ (i : WithTop ℕ) :=
        (gridCrossIdx_le_iff 𝓕 X n r i ω).2 ⟨i, le_refl i, hgt⟩
      rw [hc] at hle
      exact absurd (WithTop.coe_le_coe.1 hle) (Nat.not_succ_le_self i)

/-! ### Uniform integrability of the terminal dyadic compensators -/

private lemma gridCrossIdxTrunc_spec_le_global {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {r : ℝ} (hr : 0 ≤ r) (n K : ℕ) (ω : Ω) :
    gridAn 𝓕 P X n (gridCrossIdxTrunc 𝓕 P X n r K ω) ω ≤ r := by
  by_cases h : gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ)
  · exact gridCrossIdxTrunc_spec_le (𝓕 := 𝓕) (X := X) hr n K h
  · rw [gridCrossIdxTrunc_eq_K_of_not_le 𝓕 X n r K h]
    cases K with
    | zero => simpa [gridAn_zero] using hr
    | succ i =>
      by_contra hnot
      have hgt : r < gridAn 𝓕 P X n (i + 1) ω := lt_of_not_ge hnot
      have hle : gridCrossIdx 𝓕 P X n r ω ≤ ((i + 1 : ℕ) : WithTop ℕ) :=
        (gridCrossIdx_le_iff (P := P) 𝓕 X n r (i + 1) ω).2 ⟨i, Nat.le_succ i, hgt⟩
      exact h hle

private lemma gridAn_le_gridAInf_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω))) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ k, gridAn 𝓕 P X n k ω ≤ gridAInf 𝓕 P X n ω := by
  filter_upwards [gridAn_monotone hX n, (gridAn_gridAInf_lim hX hXUI hξ hlim n).2] with ω hmono htend
  intro k
  exact ge_of_tendsto htend (eventually_atTop.2 ⟨k, fun j hj => hmono hj⟩)

private lemma classD_stopped_integrable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hD : IsClassD 𝓕 P X)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) :
    Integrable (fun ω => X (τ ω) ω) P :=
  memLp_one_iff_integrable.1 (hD.uniformIntegrable.memLp ⟨τ, hτ⟩)

private lemma integral_eq_of_stoppingTime_bounded {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ}
    (hM : Martingale M 𝓕 P) {σ τ : Ω → ℕ}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℕ))
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℕ))
    (hσb : IsAEBoundedTime P fun ω => (σ ω : WithTop ℕ))
    (hτb : IsAEBoundedTime P fun ω => (τ ω : WithTop ℕ))
    (hσc : (Set.range σ).Countable) (hτc : (Set.range τ).Countable) :
    Integrable (fun ω => M (σ ω) ω) P ∧ Integrable (fun ω => M (τ ω) ω) P ∧
      ∫ ω, M (σ ω) ω ∂P = ∫ ω, M (τ ω) ω ∂P := by
  have h := martingale_tfae_integral_eq (𝓕 := 𝓕) (M := M) hM.stronglyAdapted
    (fun k => hM.integrable k)
  have h2 : ∀ σ τ : Ω → ℕ,
      IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℕ)) →
      IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℕ)) →
      IsAEBoundedTime P (fun ω => (σ ω : WithTop ℕ)) →
      IsAEBoundedTime P (fun ω => (τ ω : WithTop ℕ)) →
      (Set.range σ).Countable → (Set.range τ).Countable →
      Integrable (fun ω => M (σ ω) ω) P ∧ Integrable (fun ω => M (τ ω) ω) P ∧
        ∫ ω, M (σ ω) ω ∂P = ∫ ω, M (τ ω) ω ∂P := by
    exact (h.out 1 2).mp hM
  exact h2 σ τ hσ hτ hσb hτb hσc hτc

private lemma integral_gridAn_gridCrossIdxTrunc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hD : IsClassD 𝓕 P X) (n : ℕ) (r : ℝ) (K : ℕ) :
    (∫ ω, gridAn 𝓕 P X n (gridCrossIdxTrunc 𝓕 P X n r K ω) ω ∂P) =
      (∫ ω, X (dyadicTime n (gridCrossIdxTrunc 𝓕 P X n r K ω)) ω ∂P) -
        ∫ ω, X 0 ω ∂P := by
  let κ : Ω → ℕ := fun ω => gridCrossIdxTrunc 𝓕 P X n r K ω
  let F : Filtration ℕ m := dyadicFiltration 𝓕 n
  have hM : Martingale (gridMn 𝓕 P X n) F P := gridMn_martingale hX n
  have hMI := martingale_tfae_integral_eq (𝓕 := F) (M := gridMn 𝓕 P X n)
    hM.stronglyAdapted (gridMn_integrable hX n)
  have hκ_st : IsStoppingTime F (fun ω => (κ ω : WithTop ℕ)) :=
    gridCrossIdxTrunc_isStoppingTime_grid 𝓕 X n r K
  have h0_st : IsStoppingTime F (fun _ : Ω => ((0 : ℕ) : WithTop ℕ)) :=
    isStoppingTime_const F 0
  have hκ_bdd : IsAEBoundedTime P (fun ω => (κ ω : WithTop ℕ)) :=
    ⟨K, Eventually.of_forall fun ω => WithTop.coe_le_coe.2 (gridCrossIdxTrunc_le_K 𝓕 X n r K ω)⟩
  have h0_bdd : IsAEBoundedTime P (fun _ : Ω => ((0 : ℕ) : WithTop ℕ)) :=
    ⟨0, Eventually.of_forall fun _ => le_rfl⟩
  have hκ_count : (Set.range κ).Countable := Set.to_countable _
  have h0_count : (Set.range fun _ : Ω => (0 : ℕ)).Countable := Set.to_countable _
  have hIntEq := integral_eq_of_stoppingTime_bounded hM hκ_st h0_st hκ_bdd h0_bdd
    hκ_count h0_count
  have hIntMκ : Integrable (fun ω => gridMn 𝓕 P X n (κ ω) ω) P := hIntEq.1
  have hIntEqM : (∫ ω, gridMn 𝓕 P X n (κ ω) ω ∂P) = ∫ ω, gridMn 𝓕 P X n 0 ω ∂P := hIntEq.2.2
  have hκ_time : IsStoppingTime 𝓕
      (fun ω => (dyadicTime n (κ ω) : WithTop ℝ≥0)) :=
    gridCrossTimeTrunc_isStoppingTime 𝓕 X n r K
  have hIntXκ : Integrable (fun ω => X (dyadicTime n (κ ω)) ω) P :=
    classD_stopped_integrable hD hκ_time
  have hdec : ∀ ω, gridAn 𝓕 P X n (κ ω) ω =
      X (dyadicTime n (κ ω)) ω - gridMn 𝓕 P X n (κ ω) ω := by
    intro ω
    have h := congrFun (congrFun (martingalePart_add_predictablePart (dyadicFiltration 𝓕 n) P
      (dyadicProcess X n)) (κ ω)) ω
    change gridMn 𝓕 P X n (κ ω) ω + gridAn 𝓕 P X n (κ ω) ω =
      dyadicProcess X n (κ ω) ω at h
    unfold dyadicProcess at h
    linarith
  have hIntMn0 : (∫ ω, gridMn 𝓕 P X n 0 ω ∂P) = ∫ ω, X 0 ω ∂P := by
    congr 1
    funext ω
    simp [gridMn, dyadicProcess, dyadicTime_zero]
  calc
    ∫ ω, gridAn 𝓕 P X n (κ ω) ω ∂P
        = ∫ ω, (X (dyadicTime n (κ ω)) ω - gridMn 𝓕 P X n (κ ω) ω) ∂P :=
          integral_congr_ae (Eventually.of_forall hdec)
    _ = (∫ ω, X (dyadicTime n (κ ω)) ω ∂P) - ∫ ω, gridMn 𝓕 P X n (κ ω) ω ∂P :=
          integral_sub hIntXκ hIntMκ
    _ = (∫ ω, X (dyadicTime n (κ ω)) ω ∂P) - ∫ ω, X 0 ω ∂P := by
          rw [hIntEqM, hIntMn0]

private lemma integral_gridAInf_sub_cross {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    (hD : IsClassD 𝓕 P X) {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω))) (n : ℕ) (r : ℝ) (K : ℕ) :
    (∫ ω, (gridAInf 𝓕 P X n ω -
        gridAn 𝓕 P X n (gridCrossIdxTrunc 𝓕 P X n r K ω) ω) ∂P) =
      (∫ ω, ξ ω ∂P) -
        ∫ ω, X (dyadicTime n (gridCrossIdxTrunc 𝓕 P X n r K ω)) ω ∂P := by
  let κ : Ω → ℕ := fun ω => gridCrossIdxTrunc 𝓕 P X n r K ω
  have hAInf_int : Integrable (gridAInf 𝓕 P X n) P :=
    (gridAInf_integrable_and_integral hX hXUI hξ hlim n).1
  have hAInf_eq : (∫ ω, gridAInf 𝓕 P X n ω ∂P) = (∫ ω, ξ ω ∂P) - ∫ ω, X 0 ω ∂P :=
    (gridAInf_integrable_and_integral hX hXUI hξ hlim n).2
  have hIntAn_cross := integral_gridAn_gridCrossIdxTrunc hX hD n r K
  have hκ_time : IsStoppingTime 𝓕 (fun ω => (dyadicTime n (κ ω) : WithTop ℝ≥0)) :=
    gridCrossTimeTrunc_isStoppingTime 𝓕 X n r K
  have hIntXκ : Integrable (fun ω => X (dyadicTime n (κ ω)) ω) P :=
    classD_stopped_integrable hD hκ_time
  have hIntMκ : Integrable (fun ω => gridMn 𝓕 P X n (κ ω) ω) P := by
    let F : Filtration ℕ m := dyadicFiltration 𝓕 n
    have hM : Martingale (gridMn 𝓕 P X n) F P := gridMn_martingale hX n
    have hMI := martingale_tfae_integral_eq (𝓕 := F) (M := gridMn 𝓕 P X n)
      hM.stronglyAdapted (gridMn_integrable hX n)
    have hκ_st : IsStoppingTime F (fun ω => (κ ω : WithTop ℕ)) :=
      gridCrossIdxTrunc_isStoppingTime_grid 𝓕 X n r K
    have hκ_bdd : IsAEBoundedTime P (fun ω => (κ ω : WithTop ℕ)) :=
      ⟨K, Eventually.of_forall fun ω => WithTop.coe_le_coe.2 (gridCrossIdxTrunc_le_K 𝓕 X n r K ω)⟩
    have hIntEq := integral_eq_of_stoppingTime_bounded hM hκ_st (isStoppingTime_const F 0)
      hκ_bdd ⟨0, Eventually.of_forall fun _ => le_rfl⟩ (Set.to_countable _) (Set.to_countable _)
    exact hIntEq.1
  have hdec : ∀ ω, gridAn 𝓕 P X n (κ ω) ω =
      X (dyadicTime n (κ ω)) ω - gridMn 𝓕 P X n (κ ω) ω := by
    intro ω
    have h := congrFun (congrFun (martingalePart_add_predictablePart (dyadicFiltration 𝓕 n) P
      (dyadicProcess X n)) (κ ω)) ω
    change gridMn 𝓕 P X n (κ ω) ω + gridAn 𝓕 P X n (κ ω) ω =
      dyadicProcess X n (κ ω) ω at h
    unfold dyadicProcess at h
    linarith
  have hIntAn_cross' : Integrable (fun ω => gridAn 𝓕 P X n (κ ω) ω) P :=
    (hIntXκ.sub hIntMκ).congr (Eventually.of_forall fun ω => (hdec ω).symm)
  calc
    ∫ ω, (gridAInf 𝓕 P X n ω - gridAn 𝓕 P X n (κ ω) ω) ∂P
        = (∫ ω, gridAInf 𝓕 P X n ω ∂P) -
            ∫ ω, gridAn 𝓕 P X n (κ ω) ω ∂P := integral_sub hAInf_int hIntAn_cross'
    _ = ((∫ ω, ξ ω ∂P) - ∫ ω, X 0 ω ∂P) -
          ((∫ ω, X (dyadicTime n (κ ω)) ω ∂P) - ∫ ω, X 0 ω ∂P) := by
          rw [hAInf_eq, hIntAn_cross]
    _ = (∫ ω, ξ ω ∂P) -
          ∫ ω, X (dyadicTime n (κ ω)) ω ∂P := by ring

private lemma gridAInf_tail_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    (hD : IsClassD 𝓕 P X) {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω)))
    (n : ℕ) {r : ℝ} (hr : 0 < r) (K : ℕ) :
    (1 / 2 : ℝ) * ∫ ω in {ω | 2 * r < gridAInf 𝓕 P X n ω},
        gridAInf 𝓕 P X n ω ∂P ≤
      (∫ ω in {ω | gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ)},
          (|ξ ω| + |X (dyadicTime n (gridCrossIdxTrunc 𝓕 P X n r K ω)) ω|) ∂P) +
        ∫ ω, |ξ ω - X (dyadicTime n K) ω| ∂P := by
  let κ : Ω → ℕ := fun ω => gridCrossIdxTrunc 𝓕 P X n r K ω
  let Ainf : Ω → ℝ := gridAInf 𝓕 P X n
  let Aκ : Ω → ℝ := fun ω => gridAn 𝓕 P X n (κ ω) ω
  let E : Set Ω := {ω | 2 * r < Ainf ω}
  let B : Set Ω := {ω | gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ)}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (gridAInf_measurable 𝓕 X n)
  have hB_meas : MeasurableSet B :=
    (𝓕.le (dyadicTime n K)) B (measurableSet_gridCrossIdx_le 𝓕 X n r K)
  have hAInf_int : Integrable Ainf P :=
    (gridAInf_integrable_and_integral hX hXUI hξ hlim n).1
  have hκ_time : IsStoppingTime 𝓕 (fun ω => (dyadicTime n (κ ω) : WithTop ℝ≥0)) :=
    gridCrossTimeTrunc_isStoppingTime 𝓕 X n r K
  have hIntXκ : Integrable (fun ω => X (dyadicTime n (κ ω)) ω) P :=
    classD_stopped_integrable hD hκ_time
  have hIntMκ : Integrable (fun ω => gridMn 𝓕 P X n (κ ω) ω) P := by
    let F : Filtration ℕ m := dyadicFiltration 𝓕 n
    have hM : Martingale (gridMn 𝓕 P X n) F P := gridMn_martingale hX n
    have hMI := martingale_tfae_integral_eq (𝓕 := F) (M := gridMn 𝓕 P X n)
      hM.stronglyAdapted (gridMn_integrable hX n)
    have hκ_st : IsStoppingTime F (fun ω => (κ ω : WithTop ℕ)) :=
      gridCrossIdxTrunc_isStoppingTime_grid 𝓕 X n r K
    have hκ_bdd : IsAEBoundedTime P (fun ω => (κ ω : WithTop ℕ)) :=
      ⟨K, Eventually.of_forall fun ω => WithTop.coe_le_coe.2 (gridCrossIdxTrunc_le_K 𝓕 X n r K ω)⟩
    have hIntEq := integral_eq_of_stoppingTime_bounded hM hκ_st (isStoppingTime_const F 0)
      hκ_bdd ⟨0, Eventually.of_forall fun _ => le_rfl⟩ (Set.to_countable _) (Set.to_countable _)
    exact hIntEq.1
  have hdec : ∀ ω, Aκ ω = X (dyadicTime n (κ ω)) ω - gridMn 𝓕 P X n (κ ω) ω := by
    intro ω
    have h := congrFun (congrFun (martingalePart_add_predictablePart (dyadicFiltration 𝓕 n) P
      (dyadicProcess X n)) (κ ω)) ω
    change gridMn 𝓕 P X n (κ ω) ω + Aκ ω = dyadicProcess X n (κ ω) ω at h
    unfold dyadicProcess at h
    linarith
  have hAκ_int : Integrable Aκ P :=
    (hIntXκ.sub hIntMκ).congr (Eventually.of_forall fun ω => (hdec ω).symm)
  have hBc_tk : ∀ ω ∈ Bᶜ, dyadicTime n (κ ω) = dyadicTime n K := by
    intro ω hω
    have hnot : ¬ gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ) := by
      simpa [B] using hω
    simp [κ, gridCrossIdxTrunc_eq_K_of_not_le 𝓕 X n r K hnot]
  have hE_bound : ∀ᵐ ω ∂P,
      (1 / 2 : ℝ) * E.indicator Ainf ω ≤ E.indicator (fun ω => Ainf ω - Aκ ω) ω := by
    filter_upwards [gridAn_le_gridAInf_ae hX hXUI hξ hlim n] with ω hle
    have hAκ_le_r : Aκ ω ≤ r := gridCrossIdxTrunc_spec_le_global (𝓕 := 𝓕) (X := X)
      (P := P) hr.le n K ω
    have hAge : Aκ ω ≤ Ainf ω := hle (κ ω)
    by_cases hE : ω ∈ E
    · have h2r : 2 * r < Ainf ω := hE
      have hhalf : (1 / 2 : ℝ) * Ainf ω ≤ Ainf ω - Aκ ω := by linarith
      simpa [Set.indicator_of_mem hE] using hhalf
    · simp [Set.indicator_of_notMem hE]
  have hsub_nonneg : 0 ≤ᵐ[P] fun ω => Ainf ω - Aκ ω := by
    filter_upwards [gridAn_le_gridAInf_ae hX hXUI hξ hlim n] with ω hle
    exact sub_nonneg.2 (hle (κ ω))
  have hstep1 : (1 / 2 : ℝ) * ∫ ω in E, Ainf ω ∂P ≤
      ∫ ω, (Ainf ω - Aκ ω) ∂P := by
    have hEhalf_int : IntegrableOn (fun ω => (1 / 2 : ℝ) * Ainf ω) E P :=
      (hAInf_int.const_mul (1 / 2 : ℝ)).integrableOn
    have hEdiff_int : IntegrableOn (fun ω => Ainf ω - Aκ ω) E P :=
      (hAInf_int.sub hAκ_int).integrableOn
    have hmono_E : (∫ ω in E, (1 / 2 : ℝ) * Ainf ω ∂P) ≤
        ∫ ω in E, (Ainf ω - Aκ ω) ∂P := by
      refine setIntegral_mono_on hEhalf_int hEdiff_int hE_meas ?_
      intro ω hω
      have h2r : 2 * r < Ainf ω := hω
      have hAκ_le_r : Aκ ω ≤ r :=
        gridCrossIdxTrunc_spec_le_global (𝓕 := 𝓕) (X := X) (P := P) hr.le n K ω
      linarith
    have hsub : (∫ ω in E, (Ainf ω - Aκ ω) ∂P) ≤
        ∫ ω, (Ainf ω - Aκ ω) ∂P :=
      setIntegral_le_integral (hAInf_int.sub hAκ_int) hsub_nonneg
    calc
      (1 / 2 : ℝ) * ∫ ω in E, Ainf ω ∂P
          = ∫ ω in E, (1 / 2 : ℝ) * Ainf ω ∂P := by
              rw [integral_const_mul (1 / 2 : ℝ)]
      _ ≤ ∫ ω in E, (Ainf ω - Aκ ω) ∂P := hmono_E
      _ ≤ ∫ ω, (Ainf ω - Aκ ω) ∂P := hsub
  have hstep2 : (∫ ω, (Ainf ω - Aκ ω) ∂P) = (∫ ω, ξ ω ∂P) -
      ∫ ω, X (dyadicTime n (κ ω)) ω ∂P :=
    integral_gridAInf_sub_cross hX hXUI hD hξ hlim n r K
  have hInt_ξXκ : Integrable (fun ω => ξ ω - X (dyadicTime n (κ ω)) ω) P :=
    hξ.sub hIntXκ
  have hsplit : (∫ ω, (ξ ω - X (dyadicTime n (κ ω)) ω) ∂P) =
      (∫ ω in B, (ξ ω - X (dyadicTime n (κ ω)) ω) ∂P) +
        ∫ ω in Bᶜ, (ξ ω - X (dyadicTime n (κ ω)) ω) ∂P :=
    (integral_add_compl hB_meas hInt_ξXκ).symm
  have hB_bound : (∫ ω in B, (ξ ω - X (dyadicTime n (κ ω)) ω) ∂P) ≤
      ∫ ω in B, (|ξ ω| + |X (dyadicTime n (κ ω)) ω|) ∂P := by
    refine setIntegral_mono_on (hInt_ξXκ.integrableOn)
      ((hξ.abs.add hIntXκ.abs).integrableOn) hB_meas ?_
    intro ω _
    rw [sub_eq_add_neg]
    exact add_le_add (le_abs_self (ξ ω)) (neg_le_abs (X (dyadicTime n (κ ω)) ω))
  have hBc_bound : (∫ ω in Bᶜ, (ξ ω - X (dyadicTime n (κ ω)) ω) ∂P) ≤
      ∫ ω, |ξ ω - X (dyadicTime n K) ω| ∂P := by
    have hEq : (∫ ω in Bᶜ, (ξ ω - X (dyadicTime n (κ ω)) ω) ∂P) =
        ∫ ω in Bᶜ, (ξ ω - X (dyadicTime n K) ω) ∂P := by
      refine setIntegral_congr_fun ?_ ?_
      · exact hB_meas.compl
      · intro ω hω
        change ξ ω - X (dyadicTime n (κ ω)) ω = ξ ω - X (dyadicTime n K) ω
        rw [hBc_tk ω hω]
    rw [hEq]
    calc
      ∫ ω in Bᶜ, (ξ ω - X (dyadicTime n K) ω) ∂P
          ≤ ∫ ω in Bᶜ, |ξ ω - X (dyadicTime n K) ω| ∂P := by
            refine setIntegral_mono_on
              ((hξ.sub (hX.2.2 (dyadicTime n K))).integrableOn)
              ((hξ.sub (hX.2.2 (dyadicTime n K))).abs.integrableOn) hB_meas.compl ?_
            intro ω _
            exact le_abs_self _
      _ ≤ ∫ ω, |ξ ω - X (dyadicTime n K) ω| ∂P :=
            setIntegral_le_integral ((hξ.sub (hX.2.2 (dyadicTime n K))).abs)
              (Eventually.of_forall fun _ => abs_nonneg _)
  calc
    (1 / 2 : ℝ) * ∫ ω in {ω | 2 * r < gridAInf 𝓕 P X n ω}, gridAInf 𝓕 P X n ω ∂P
        = (1 / 2 : ℝ) * ∫ ω in E, Ainf ω ∂P := rfl
    _ ≤ ∫ ω, (Ainf ω - Aκ ω) ∂P := hstep1
    _ = (∫ ω, ξ ω ∂P) - ∫ ω, X (dyadicTime n (κ ω)) ω ∂P := hstep2
    _ = ∫ ω, (ξ ω - X (dyadicTime n (κ ω)) ω) ∂P :=
          (integral_sub hξ hIntXκ).symm
    _ = (∫ ω in B, (ξ ω - X (dyadicTime n (κ ω)) ω) ∂P) +
          ∫ ω in Bᶜ, (ξ ω - X (dyadicTime n (κ ω)) ω) ∂P := hsplit
    _ ≤ (∫ ω in B, (|ξ ω| + |X (dyadicTime n (κ ω)) ω|) ∂P) +
          ∫ ω, |ξ ω - X (dyadicTime n K) ω| ∂P := add_le_add hB_bound hBc_bound

private lemma exists_pos_real_of_pos_ennreal {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ENNReal.ofReal d ≤ a := by
  by_cases htop : a = ⊤
  · exact ⟨1, zero_lt_one, by simp [htop]⟩
  · have hpos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' htop
    refine ⟨a.toReal / 2, by linarith, ?_⟩
    calc
      ENNReal.ofReal (a.toReal / 2) ≤ ENNReal.ofReal a.toReal :=
        ENNReal.ofReal_le_ofReal (half_lt_self hpos).le
      _ = a := ENNReal.ofReal_toReal htop

private lemma eLpNorm_indicator_one_eq_ofReal_integral_abs {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) {s : Set Ω} (hs : MeasurableSet s) :
    eLpNorm (s.indicator f) 1 P = ENNReal.ofReal (∫ ω in s, |f ω| ∂P) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  have hfr : Integrable f (P.restrict s) := hf.restrict
  rw [eLpNorm_one_eq_lintegral_enorm hfr.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hfr]
  congr 1

private lemma integral_abs_le_of_eLpNorm_indicator_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) {s : Set Ω} (hs : MeasurableSet s)
    {η : ℝ} (hη : 0 ≤ η)
    (h : eLpNorm (s.indicator f) 1 P ≤ ENNReal.ofReal η) :
    ∫ ω in s, |f ω| ∂P ≤ η := by
  rw [eLpNorm_indicator_one_eq_ofReal_integral_abs hf hs] at h
  have hnonneg : 0 ≤ ∫ ω in s, |f ω| ∂P := integral_nonneg (fun ω => abs_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hη).mp h

private lemma tendsto_integral_abs_sub_of_UI_ae {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : UniformIntegrable f 1 P) (hg : Integrable g P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => ∫ ω, |f n ω - g ω| ∂P) atTop (𝓝 0) := by
  have hLp := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 1)
    ENNReal.one_ne_top (fun n => hf.aestronglyMeasurable n)
    (memLp_one_iff_integrable.2 hg) hf.1 hlim
  have htoReal : Tendsto (fun n => (eLpNorm (f n - g) 1 P).toReal) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hLp
  refine htoReal.congr' ?_
  filter_upwards with n
  have hInt : Integrable (fun ω => f n ω - g ω) P :=
    (memLp_one_iff_integrable.1 (hf.memLp n)).sub hg
  have hEq : (∫ ω, |f n ω - g ω| ∂P) = (eLpNorm (fun ω => f n ω - g ω) 1 P).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm hInt.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hInt]
    have hnonneg : 0 ≤ ∫ ω, ‖f n ω - g ω‖ ∂P := integral_nonneg (fun ω => norm_nonneg _)
    rw [ENNReal.toReal_ofReal hnonneg]
    congr 1
  rw [hEq]
  rfl

private lemma gridAInf_uniform_tail {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    (hD : IsClassD 𝓕 P X) {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω)))
    {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ,
      ∫ ω in {ω | R ≤ gridAInf 𝓕 P X n ω}, gridAInf 𝓕 P X n ω ∂P ≤ η := by
  let c : ℝ := (∫ ω, ξ ω ∂P) - ∫ ω, X 0 ω ∂P
  have hc_eq : ∀ n : ℕ, (∫ ω, gridAInf 𝓕 P X n ω ∂P) = c :=
    fun n => (gridAInf_integrable_and_integral hX hXUI hξ hlim n).2
  have hc_nonneg : 0 ≤ c := by
    rw [← hc_eq 0]
    exact integral_nonneg (gridAInf_nonneg 𝓕 X 0)
  have hUI_D := unifIntegrable_iff.1 hD.uniformIntegrable.1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hUI_D (ENNReal.ofReal (η / 8))
    (ENNReal.ofReal_pos.mpr (by linarith))
  obtain ⟨d₁, hd₁_pos, hd₁_le⟩ := exists_pos_real_of_pos_ennreal hδ₁_pos
  have hUI_const : UniformIntegrable (fun _ : ℕ => ξ) 1 P :=
    uniformIntegrable_const (by norm_num : (1 : ℝ≥0∞) ≤ 1) ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 hξ)
  have hUI_xi := unifIntegrable_iff.1 hUI_const.1
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hUI_xi (ENNReal.ofReal (η / 8))
    (ENNReal.ofReal_pos.mpr (by linarith))
  obtain ⟨d₂, hd₂_pos, hd₂_le⟩ := exists_pos_real_of_pos_ennreal hδ₂_pos
  let d : ℝ := min d₁ d₂
  have hd_pos : 0 < d := lt_min hd₁_pos hd₂_pos
  have hd_le₁ : ENNReal.ofReal d ≤ δ₁ :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hd₁_le
  have hd_le₂ : ENNReal.ofReal d ≤ δ₂ :=
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hd₂_le
  let r : ℝ := c / d + 1
  have hr_pos : 0 < r := by
    have : 0 ≤ c / d := div_nonneg hc_nonneg hd_pos.le
    linarith
  have hr_c : c / r ≤ d := by
    rw [div_le_iff₀ hr_pos]
    have hmul : d * r = c + d := by
      dsimp [r]
      field_simp [hd_pos.ne']
    linarith
  refine ⟨2 * r + 1, by linarith, fun n => ?_⟩
  have hseqUI : UniformIntegrable (fun K : ℕ => X (dyadicTime n K)) 1 P := by
    simpa [Function.comp_def] using uniformIntegrable_comp (fun K : ℕ => dyadicTime n K) hXUI
  have hlimseq : ∀ᵐ ω ∂P, Tendsto (fun K : ℕ => X (dyadicTime n K) ω) atTop (𝓝 (ξ ω)) :=
    hlim.mono fun ω hω => hω.comp (dyadicTime_tendsto_atTop n)
  have hTendAbs := tendsto_integral_abs_sub_of_UI_ae hseqUI hξ hlimseq
  have hTendAbs' : Tendsto (fun K => ∫ ω, |ξ ω - X (dyadicTime n K) ω| ∂P) atTop (𝓝 0) := by
    refine hTendAbs.congr' ?_
    filter_upwards with K
    congr 1
    funext ω
    exact abs_sub_comm _ _
  have hKex : ∀ᶠ K in atTop, ∫ ω, |ξ ω - X (dyadicTime n K) ω| ∂P ≤ η / 4 :=
    hTendAbs'.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < η / 4))
  rw [eventually_atTop] at hKex
  obtain ⟨K₀, hK₀⟩ := hKex
  let K : ℕ := K₀
  have hK : ∫ ω, |ξ ω - X (dyadicTime n K) ω| ∂P ≤ η / 4 := hK₀ K le_rfl
  have htail := gridAInf_tail_le hX hXUI hD hξ hlim n hr_pos K
  let κ : Ω → ℕ := fun ω => gridCrossIdxTrunc 𝓕 P X n r K ω
  let B : Set Ω := {ω | gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ)}
  have hB_meas : MeasurableSet B :=
    (𝓕.le (dyadicTime n K)) B (measurableSet_gridCrossIdx_le 𝓕 X n r K)
  have hle_ae := gridAn_le_gridAInf_ae hX hXUI hξ hlim n
  have hN : P {ω | ¬ ∀ k, gridAn 𝓕 P X n k ω ≤ gridAInf 𝓕 P X n ω} = 0 := by
    rw [ae_iff] at hle_ae
    exact hle_ae
  have hB_sub : B ⊆ {ω | r < gridAInf 𝓕 P X n ω} ∪
      {ω | ¬ ∀ k, gridAn 𝓕 P X n k ω ≤ gridAInf 𝓕 P X n ω} := by
    intro ω hω
    by_cases hgood : ω ∈ {ω | ¬ ∀ k, gridAn 𝓕 P X n k ω ≤ gridAInf 𝓕 P X n ω}
    · exact Or.inr hgood
    · left
      have hle : ∀ k, gridAn 𝓕 P X n k ω ≤ gridAInf 𝓕 P X n ω := by
        by_contra hnot
        exact hgood hnot
      have hcross : gridCrossIdx 𝓕 P X n r ω ≤ (K : WithTop ℕ) := by simpa [B] using hω
      have hlt := gridCrossIdxTrunc_spec_lt 𝓕 X n r K hcross
      exact lt_of_lt_of_le hlt (hle _)
  have hMarkov : r * P.real {ω | r ≤ gridAInf 𝓕 P X n ω} ≤ c := by
    have h := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (Eventually.of_forall (gridAInf_nonneg 𝓕 X n))
      (gridAInf_integrable_and_integral hX hXUI hξ hlim n).1 r
    rwa [hc_eq n] at h
  have hB_enn : P B ≤ ENNReal.ofReal d := by
    calc
      P B ≤ P ({ω | r < gridAInf 𝓕 P X n ω} ∪
          {ω | ¬ ∀ k, gridAn 𝓕 P X n k ω ≤ gridAInf 𝓕 P X n ω}) :=
            measure_mono hB_sub
      _ ≤ P {ω | r < gridAInf 𝓕 P X n ω} +
          P {ω | ¬ ∀ k, gridAn 𝓕 P X n k ω ≤ gridAInf 𝓕 P X n ω} := measure_union_le _ _
      _ = P {ω | r < gridAInf 𝓕 P X n ω} := by rw [hN, add_zero]
      _ ≤ P {ω | r ≤ gridAInf 𝓕 P X n ω} := by
            refine measure_mono ?_
            intro ω hω
            exact show r ≤ gridAInf 𝓕 P X n ω from le_of_lt hω
      _ = ENNReal.ofReal (P.real {ω | r ≤ gridAInf 𝓕 P X n ω}) := by
            rw [measureReal_def, ENNReal.ofReal_toReal]
            exact measure_ne_top P _
      _ ≤ ENNReal.ofReal d := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hPr_le : P.real {ω | r ≤ gridAInf 𝓕 P X n ω} ≤ c / r := by
              rw [le_div_iff₀ hr_pos]
              simpa [mul_comm] using hMarkov
            exact hPr_le.trans hr_c
  have hτ_st : IsStoppingTime 𝓕
      (fun ω => (dyadicTime n (κ ω) : WithTop ℝ≥0)) :=
    gridCrossTimeTrunc_isStoppingTime 𝓕 X n r K
  have hIntXκ : Integrable (fun ω => X (dyadicTime n (κ ω)) ω) P :=
    classD_stopped_integrable hD hτ_st
  have hBXκ : (∫ ω in B, |X (dyadicTime n (κ ω)) ω| ∂P) ≤ η / 8 := by
    have hE : eLpNorm (B.indicator (fun ω => X (dyadicTime n (κ ω)) ω)) 1 P ≤
        ENNReal.ofReal (η / 8) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hB_meas.nullMeasurableSet]
      exact hδ₁ ⟨fun ω => dyadicTime n (κ ω), hτ_st⟩ B (hB_enn.trans hd_le₁)
    exact integral_abs_le_of_eLpNorm_indicator_le hIntXκ hB_meas (by linarith) hE
  have hBξ : (∫ ω in B, |ξ ω| ∂P) ≤ η / 8 := by
    have hE : eLpNorm (B.indicator ξ) 1 P ≤ ENNReal.ofReal (η / 8) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hB_meas.nullMeasurableSet]
      exact hδ₂ 0 B (hB_enn.trans hd_le₂)
    exact integral_abs_le_of_eLpNorm_indicator_le hξ hB_meas (by linarith) hE
  have hsum : (∫ ω in B, (|ξ ω| + |X (dyadicTime n (κ ω)) ω|) ∂P) =
      (∫ ω in B, |ξ ω| ∂P) + ∫ ω in B, |X (dyadicTime n (κ ω)) ω| ∂P := by
    rw [integral_add]
    · exact hξ.abs.integrableOn
    · exact hIntXκ.abs.integrableOn
  have hI : (∫ ω in {ω | 2 * r < gridAInf 𝓕 P X n ω},
      gridAInf 𝓕 P X n ω ∂P) ≤ η := by
    have hRHS : (∫ ω in B, (|ξ ω| + |X (dyadicTime n (κ ω)) ω|) ∂P) +
        ∫ ω, |ξ ω - X (dyadicTime n K) ω| ∂P ≤ η / 2 := by
      rw [hsum]
      linarith
    linarith [htail]
  have hsupp : {ω | 2 * r + 1 ≤ gridAInf 𝓕 P X n ω} ⊆
      {ω | 2 * r < gridAInf 𝓕 P X n ω} := by
    intro ω hω
    exact show 2 * r < gridAInf 𝓕 P X n ω from by
      have hω' : 2 * r + 1 ≤ gridAInf 𝓕 P X n ω := hω
      linarith
  calc
    ∫ ω in {ω | 2 * r + 1 ≤ gridAInf 𝓕 P X n ω}, gridAInf 𝓕 P X n ω ∂P
        ≤ ∫ ω in {ω | 2 * r < gridAInf 𝓕 P X n ω}, gridAInf 𝓕 P X n ω ∂P :=
          setIntegral_mono_set
            ((gridAInf_integrable_and_integral hX hXUI hξ hlim n).1.integrableOn)
            (Eventually.of_forall (gridAInf_nonneg 𝓕 X n))
            hsupp.eventuallySubset
    _ ≤ η := hI

private lemma gridAInf_uniformIntegrable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    (hD : IsClassD 𝓕 P X) {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω))) :
    UniformIntegrable (fun n : ℕ => gridAInf 𝓕 P X n) 1 P := by
  refine uniformIntegrable_of (by norm_num : (1 : ℝ≥0∞) ≤ 1) ENNReal.one_ne_top
    (fun n => (gridAInf_measurable 𝓕 X n).aestronglyMeasurable) ?_
  intro ε hε
  obtain ⟨d, hd_pos, hd_le⟩ := exists_pos_real_of_pos_ennreal hε
  obtain ⟨R, hR_pos, hR⟩ :=
    gridAInf_uniform_tail hX hXUI hD hξ hlim (η := d / 2) (by linarith)
  let C : ℝ≥0 := ⟨R + 1, by linarith⟩
  refine ⟨C, fun n => ?_⟩
  let S : Set Ω := {ω | C ≤ ‖gridAInf 𝓕 P X n ω‖₊}
  have hS_eq : S = {ω | (C : ℝ) ≤ gridAInf 𝓕 P X n ω} := by
    ext ω
    have hnn : (‖gridAInf 𝓕 P X n ω‖₊ : ℝ) = gridAInf 𝓕 P X n ω := by
      rw [coe_nnnorm, Real.norm_of_nonneg (gridAInf_nonneg 𝓕 X n ω)]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← NNReal.coe_le_coe, hnn]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact measurableSet_le measurable_const (gridAInf_measurable 𝓕 X n)
  have hS_sub : S ⊆ {ω | R ≤ gridAInf 𝓕 P X n ω} := by
    intro ω hω
    rw [hS_eq] at hω
    have hC : (C : ℝ) = R + 1 := rfl
    rw [hC] at hω
    exact le_trans (by linarith : R ≤ R + 1) hω
  have hInt_abs_eq : (∫ ω in S, |gridAInf 𝓕 P X n ω| ∂P) =
      ∫ ω in S, gridAInf 𝓕 P X n ω ∂P := by
    refine setIntegral_congr_fun hS_meas ?_
    intro ω _
    exact abs_of_nonneg (gridAInf_nonneg 𝓕 X n ω)
  have hInt_le : (∫ ω in S, gridAInf 𝓕 P X n ω ∂P) ≤ d / 2 := by
    calc
      ∫ ω in S, gridAInf 𝓕 P X n ω ∂P
          ≤ ∫ ω in {ω | R ≤ gridAInf 𝓕 P X n ω}, gridAInf 𝓕 P X n ω ∂P :=
            setIntegral_mono_set
              ((gridAInf_integrable_and_integral hX hXUI hξ hlim n).1.integrableOn)
              (Eventually.of_forall (gridAInf_nonneg 𝓕 X n))
              hS_sub.eventuallySubset
      _ ≤ d / 2 := hR n
  change eLpNorm (S.indicator (gridAInf 𝓕 P X n)) 1 P ≤ ε
  rw [eLpNorm_indicator_one_eq_ofReal_integral_abs
    (gridAInf_integrable_and_integral hX hXUI hξ hlim n).1 hS_meas, hInt_abs_eq]
  calc
    ENNReal.ofReal (∫ ω in S, gridAInf 𝓕 P X n ω ∂P)
        ≤ ENNReal.ofReal (d / 2) := ENNReal.ofReal_le_ofReal hInt_le
    _ ≤ ENNReal.ofReal d := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ε := hd_le

/-! ### Weak limit of the terminal dyadic compensators and the càdlàg martingale -/

private lemma exists_weak_limit_gridAInf {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    (hD : IsClassD 𝓕 P X) {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω))) :
    ∃ (φ : ℕ → ℕ) (α : Ω → ℝ), StrictMono φ ∧ Measurable α ∧ Integrable α P ∧
      ∀ g : Ω → ℝ, MemLp g ∞ P →
        Tendsto (fun m => ∫ ω, gridAInf 𝓕 P X (φ m) ω * g ω ∂P) atTop
          (𝓝 (∫ ω, α ω * g ω ∂P)) := by
  obtain ⟨φ, hφ, α, hα_meas, hα_int, hweak⟩ :=
    exists_subsequence_weak_l1_of_uniformIntegrable (fun n => gridAInf_measurable 𝓕 X n)
      (gridAInf_uniformIntegrable hX hXUI hD hξ hlim)
  exact ⟨φ, α, hφ, hα_meas, hα_int, hweak⟩

private lemma measurableSet_augmentation_iff_of_isCompleteFor {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (t : ℝ≥0) {A : Set Ω} :
    MeasurableSet[𝓕.augmentation P t] A ↔ MeasurableSet[𝓕 t] A := by
  constructor
  · intro hA
    obtain ⟨B, hB, hAB⟩ := (augmentation_eq 𝓕 P t).1 A |>.1 hA
    have ht_eq : 𝓕 t = ⨅ u > t, 𝓕 u := by
      have h : 𝓕 t = 𝓕.rightCont t :=
        congrArg (fun (𝓖 : Filtration ℝ≥0 m) => 𝓖 t)
          (Filtration.IsRightContinuous.eq (𝓕 := 𝓕)).symm
      rw [h, Filtration.rightCont_eq (𝓕 := 𝓕) t]
    have hBt : MeasurableSet[𝓕 t] B := by
      rw [ht_eq]
      simp only [MeasurableSpace.measurableSet_iInf]
      exact hB
    have hAB' : P (symmDiff A B) = 0 := measure_symmDiff_eq_zero_iff.2 hAB
    have hBA_null : P (B \ A) = 0 :=
      measure_mono_null (by intro ω hω; exact Or.inr hω) hAB'
    have hAB_null : P (A \ B) = 0 :=
      measure_mono_null (by intro ω hω; exact Or.inl hω) hAB'
    have hA_eq : A = (B \ (B \ A)) ∪ (A \ B) := by
      ext ω
      simp only [Set.mem_union, Set.mem_sdiff]
      tauto
    rw [hA_eq]
    exact (hBt.diff (h𝓕.measurableSet_of_null t (B \ A) hBA_null)).union
      (h𝓕.measurableSet_of_null t (A \ B) hAB_null)
  · intro hA
    exact (augmentation_isLeast 𝓕 P).1.2.2 t A hA

private lemma exists_cadlag_condExp_martingale {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {η : Ω → ℝ} (hη : Integrable η P) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P ∧ UniformIntegrable M 1 P ∧
      (∀ ω, IsCadlag fun t => M t ω) ∧ ∀ t, M t =ᵐ[P] P[η | 𝓕 t] := by
  let Y : ℝ≥0 → Ω → ℝ := fun t => P[η | 𝓕 t]
  have hY_mart : Martingale Y 𝓕 P := martingale_condExp η 𝓕 P
  have hY_UI : UniformIntegrable Y 1 P := hη.uniformIntegrable_condExp_filtration
  obtain ⟨Z, hZ_meas, hZ_cad, hZ_ver, hZ_mart_aug⟩ :=
    martingale_exists_isCadlag_version hY_mart
  have hZ_strong : StronglyAdapted 𝓕 Z := by
    intro t
    have hmeas_aug : Measurable[𝓕.augmentation P t] (Z t) :=
      (hZ_mart_aug.stronglyAdapted t).measurable
    refine Measurable.stronglyMeasurable ?_
    intro B hB
    exact (measurableSet_augmentation_iff_of_isCompleteFor h𝓕 t).1 (hmeas_aug hB)
  have hZ_mart : Martingale Z 𝓕 P := by
    refine ⟨hZ_strong, fun s t hst => ?_⟩
    calc
      P[Z t | 𝓕 s] =ᵐ[P] P[Y t | 𝓕 s] := condExp_congr_ae (hZ_ver t).symm
      _ =ᵐ[P] Y s := hY_mart.condExp_ae_eq hst
      _ =ᵐ[P] Z s := hZ_ver s
  have hZ_UI : UniformIntegrable Z 1 P := hY_UI.ae_eq hZ_ver
  exact ⟨Z, hZ_mart, hZ_UI, hZ_cad, fun t => (hZ_ver t).symm⟩

/-! ### Dyadic times: weak convergence and monotonicity -/

private lemma ae_bound_of_memLp_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → ℝ} (hg : MemLp g ∞ P) :
    ∃ C : ℝ, ∀ᵐ ω ∂P, |g ω| ≤ C := by
  have hfin : eLpNorm g ∞ P < ⊤ := hg
  rw [eLpNorm_exponent_top hg.aestronglyMeasurable] at hfin
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hfin
  refine ⟨(C : ℝ), ?_⟩
  filter_upwards [hC] with ω hω
  have hω' : ‖g ω‖₊ ≤ C := hω
  have h1 : (‖g ω‖₊ : ℝ) ≤ (C : ℝ) := by exact_mod_cast hω'
  rw [coe_nnnorm] at h1
  rw [Real.norm_eq_abs] at h1
  exact h1

private lemma dyadicTime_floor_eq_of_le {n₀ n : ℕ} (hn : n₀ ≤ n) (k : ℕ) :
    dyadicTime n (⌊(2 ^ n : ℝ≥0) * dyadicTime n₀ k⌋₊) = dyadicTime n₀ k := by
  have hpow : (2 ^ n : ℝ≥0) = (2 ^ n₀ : ℝ≥0) * (2 ^ (n - n₀) : ℝ≥0) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hmul : (2 ^ n : ℝ≥0) * dyadicTime n₀ k =
      ((k * 2 ^ (n - n₀) : ℕ) : ℝ≥0) := by
    unfold dyadicTime
    rw [hpow, Nat.cast_mul, Nat.cast_pow]
    field_simp [pow_ne_zero n₀ (by norm_num : (2 : ℝ≥0) ≠ 0)]
    ring
  rw [hmul, Nat.floor_natCast]
  unfold dyadicTime
  rw [hpow, Nat.cast_mul, Nat.cast_pow]
  field_simp [pow_ne_zero n₀ (by norm_num : (2 : ℝ≥0) ≠ 0)]
  ring

private lemma integral_condExp_mul {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {m' : MeasurableSpace Ω} (hm : m' ≤ m) {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) {C : ℝ} (hC : ∀ᵐ ω ∂P, |g ω| ≤ C) :
    ∫ ω, P[f | m'] ω * g ω ∂P = ∫ ω, f ω * P[g | m'] ω ∂P := by
  have hprod_int : Integrable (fun ω => P[f | m'] ω * g ω) P := by
    refine (integrable_condExp (f := f) (m := m')).mul_bdd (c := C) hg.aestronglyMeasurable ?_
    filter_upwards [hC] with ω hω
    rwa [Real.norm_eq_abs]
  have hcond_g_bdd : ∀ᵐ ω ∂P, |P[g | m'] ω| ≤ C := by
    have h1 := ae_bdd_norm_condExp_of_ae_bdd_norm (μ := P) (m := m') (f := g) (R := C) ?_
    · filter_upwards [h1] with ω hω
      rwa [Real.norm_eq_abs] at hω
    · filter_upwards [hC] with ω hω
      rwa [Real.norm_eq_abs]
  have hprod_int' : Integrable (fun ω => f ω * P[g | m'] ω) P := by
    refine hf.mul_bdd (c := C) (integrable_condExp (f := g) (m := m')).aestronglyMeasurable ?_
    filter_upwards [hcond_g_bdd] with ω hω
    rwa [Real.norm_eq_abs]
  have step1 : (∫ ω, P[f | m'] ω * g ω ∂P) =
      ∫ ω, P[P[f | m'] * g | m'] ω ∂P :=
    (integral_condExp (f := P[f | m'] * g) hm).symm
  have step2 : P[P[f | m'] * g | m'] =ᵐ[P] fun ω => P[f | m'] ω * P[g | m'] ω :=
    condExp_mul_of_stronglyMeasurable_left (f := P[f | m']) (g := g)
      stronglyMeasurable_condExp hprod_int hg
  have step3 : P[f * P[g | m'] | m'] =ᵐ[P] fun ω => P[f | m'] ω * P[g | m'] ω :=
    condExp_mul_of_stronglyMeasurable_right (f := f) (g := P[g | m'])
      stronglyMeasurable_condExp hprod_int' hf
  calc
    ∫ ω, P[f | m'] ω * g ω ∂P
        = ∫ ω, P[P[f | m'] * g | m'] ω ∂P := step1
    _ = ∫ ω, P[f | m'] ω * P[g | m'] ω ∂P := integral_congr_ae step2
    _ = ∫ ω, P[f * P[g | m'] | m'] ω ∂P := (integral_congr_ae step3).symm
    _ = ∫ ω, f ω * P[g | m'] ω ∂P := integral_condExp (f := f * P[g | m']) hm

private lemma indicator_one_memLp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {F : Set Ω} (hF : MeasurableSet F) :
    MemLp (F.indicator (fun _ : Ω => (1 : ℝ))) ∞ P :=
  MemLp.of_bound (measurable_const.indicator hF).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by by_cases hω : ω ∈ F <;> simp [hω])

private lemma integral_mul_indicator_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {F : Set Ω} (hF : MeasurableSet F) (f : Ω → ℝ) :
    ∫ ω, f ω * F.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P = ∫ ω in F, f ω ∂P := by
  rw [← integral_indicator hF]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  by_cases hω : ω ∈ F <;> simp [hω]

private lemma gridMn_eq_condExp_gridAInf {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    (hD : IsClassD 𝓕 P X) {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω))) (n k : ℕ) :
    gridMn 𝓕 P X n k =ᵐ[P] P[ξ - gridAInf 𝓕 P X n | 𝓕 (dyadicTime n k)] := by
  have hAInf_int : Integrable (gridAInf 𝓕 P X n) P :=
    (gridAInf_integrable_and_integral hX hXUI hξ hlim n).1
  have hInt_η : Integrable (ξ - gridAInf 𝓕 P X n) P := hξ.sub hAInf_int
  have hAn_UI : UnifIntegrable (fun k : ℕ => gridAn 𝓕 P X n k) 1 P := by
    rw [unifIntegrable_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ :=
      unifIntegrable_iff.1 (gridAInf_uniformIntegrable hX hXUI hD hξ hlim).1 ε hε
    refine ⟨δ, hδ, fun j s hs => ?_⟩
    have hle : ∀ᵐ ω ∂P, ‖gridAn 𝓕 P X n j ω‖ ≤ ‖gridAInf 𝓕 P X n ω‖ := by
      filter_upwards [gridAn_le_gridAInf_ae hX hXUI hξ hlim n, gridAn_nonneg hX n] with ω hle hnn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnn j),
        abs_of_nonneg (gridAInf_nonneg 𝓕 X n ω)]
      exact hle j
    calc
      eLpNorm (gridAn 𝓕 P X n j) 1 (P.restrict s) ≤
          eLpNorm (gridAInf 𝓕 P X n) 1 (P.restrict s) :=
        eLpNorm_mono_ae (gridAn_measurable 𝓕 X n j).aestronglyMeasurable.restrict
          (ae_restrict_of_ae hle)
      _ ≤ ε := hδ' n s hs
  have hXseq_UI : UnifIntegrable (fun k : ℕ => X (dyadicTime n k)) 1 P :=
    hXUI.1.comp (fun k : ℕ => dyadicTime n k)
  have hMn_point : ∀ k : ℕ, gridMn 𝓕 P X n k = X (dyadicTime n k) - gridAn 𝓕 P X n k := by
    intro j
    funext ω
    have hω := congrFun (congrFun (martingalePart_add_predictablePart (dyadicFiltration 𝓕 n) P
      (dyadicProcess X n)) j) ω
    change gridMn 𝓕 P X n j ω + gridAn 𝓕 P X n j ω = dyadicProcess X n j ω at hω
    unfold dyadicProcess at hω
    change gridMn 𝓕 P X n j ω = X (dyadicTime n j) ω - gridAn 𝓕 P X n j ω
    linarith
  have hMn_UI : UnifIntegrable (fun k : ℕ => gridMn 𝓕 P X n k) 1 P := by
    have hsub : UnifIntegrable (fun k : ℕ => X (dyadicTime n k) - gridAn 𝓕 P X n k) 1 P :=
      hXseq_UI.sub hAn_UI (by norm_num : (1 : ℝ≥0∞) ≤ 1)
    exact hsub.ae_eq (fun k => Eventually.of_forall fun ω =>
      congrFun (hMn_point k).symm ω)
  have hMn_meas : ∀ k : ℕ, AEStronglyMeasurable (gridMn 𝓕 P X n k) P := by
    intro j
    exact (((gridMn_martingale hX n).stronglyAdapted j).mono
      (𝓕.le (dyadicTime n j))).aestronglyMeasurable
  have hlimMn : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => gridMn 𝓕 P X n k ω) atTop
      (𝓝 (ξ ω - gridAInf 𝓕 P X n ω)) := by
    have hlimX : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => X (dyadicTime n k) ω) atTop (𝓝 (ξ ω)) :=
      hlim.mono fun ω hω => hω.comp (dyadicTime_tendsto_atTop n)
    filter_upwards [hlimX, (gridAn_gridAInf_lim hX hXUI hξ hlim n).2] with ω hXlim hAnlim
    have hfun : (fun k : ℕ => gridMn 𝓕 P X n k ω) =
        fun k => X (dyadicTime n k) ω - gridAn 𝓕 P X n k ω := by
      funext j
      exact congrFun (hMn_point j) ω
    rw [hfun]
    exact hXlim.sub hAnlim
  have hLp := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 1) ENNReal.one_ne_top
    hMn_meas (memLp_one_iff_integrable.2 hInt_η) hMn_UI hlimMn
  exact (martingale_uniformIntegrable_tfae (gridMn_martingale hX n)).2
    (ξ - gridAInf 𝓕 P X n) hInt_η hLp k

private lemma dyadic_sub_gridAn_eq_condExp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    (hD : IsClassD 𝓕 P X) {ξ α : Ω → ℝ} (hξ : Integrable ξ P) (hα : Integrable α P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω)))
    {M : ℝ≥0 → Ω → ℝ}
    (hM_ver : ∀ t, M t =ᵐ[P] P[ξ - α | 𝓕 t]) (n k : ℕ) :
    (fun ω => (X (dyadicTime n k) ω - M (dyadicTime n k) ω) - gridAn 𝓕 P X n k ω)
      =ᵐ[P] P[α - gridAInf 𝓕 P X n | 𝓕 (dyadicTime n k)] := by
  have hMn := gridMn_eq_condExp_gridAInf hX hXUI hD hξ hlim n k
  have hMk := hM_ver (dyadicTime n k)
  have hdec : ∀ ω, (X (dyadicTime n k) ω - M (dyadicTime n k) ω) - gridAn 𝓕 P X n k ω =
      gridMn 𝓕 P X n k ω - M (dyadicTime n k) ω := by
    intro ω
    have hω := congrFun (congrFun (martingalePart_add_predictablePart (dyadicFiltration 𝓕 n) P
      (dyadicProcess X n)) k) ω
    change gridMn 𝓕 P X n k ω + gridAn 𝓕 P X n k ω = dyadicProcess X n k ω at hω
    unfold dyadicProcess at hω
    change X (dyadicTime n k) ω - M (dyadicTime n k) ω - gridAn 𝓕 P X n k ω =
      gridMn 𝓕 P X n k ω - M (dyadicTime n k) ω
    linarith
  have hsub : (fun ω => gridMn 𝓕 P X n k ω - M (dyadicTime n k) ω) =ᵐ[P]
      fun ω => P[ξ - gridAInf 𝓕 P X n | 𝓕 (dyadicTime n k)] ω -
        P[ξ - α | 𝓕 (dyadicTime n k)] ω :=
    hMn.sub hMk
  have hAInf_int : Integrable (gridAInf 𝓕 P X n) P :=
    (gridAInf_integrable_and_integral hX hXUI hξ hlim n).1
  have hsub_ce := condExp_sub (hξ.sub hAInf_int) (hξ.sub hα) (𝓕 (dyadicTime n k))
  have harg : (ξ - gridAInf 𝓕 P X n) - (ξ - α) = α - gridAInf 𝓕 P X n := by
    funext ω
    simp only [Pi.sub_apply]
    ring
  rw [harg] at hsub_ce
  have hcond : (fun ω => P[ξ - gridAInf 𝓕 P X n | 𝓕 (dyadicTime n k)] ω -
        P[ξ - α | 𝓕 (dyadicTime n k)] ω) =ᵐ[P]
      P[α - gridAInf 𝓕 P X n | 𝓕 (dyadicTime n k)] := hsub_ce.symm
  filter_upwards [hsub, hcond] with ω hsubω hcondω
  rw [hdec ω]
  exact hsubω.trans hcondω

private lemma dyadic_weak_convergence {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    (hD : IsClassD 𝓕 P X) {ξ α : Ω → ℝ} (hξ : Integrable ξ P) (hα : Integrable α P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω)))
    {M : ℝ≥0 → Ω → ℝ}
    (hM_ver : ∀ t, M t =ᵐ[P] P[ξ - α | 𝓕 t])
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hweak : ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun m => ∫ ω, gridAInf 𝓕 P X (φ m) ω * g ω ∂P) atTop
        (𝓝 (∫ ω, α ω * g ω ∂P)))
    (t : ℝ≥0) (ht : ∃ n₀ k₀, t = dyadicTime n₀ k₀) :
    ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun m => ∫ ω, ((X t ω - M t ω) - gridAn 𝓕 P X (φ m)
        (⌊(2 ^ (φ m) : ℝ≥0) * t⌋₊) ω) * g ω ∂P) atTop (𝓝 0) := by
  obtain ⟨n₀, k₀, rfl⟩ := ht
  intro g hg
  let q : Ω → ℝ := P[g | 𝓕 (dyadicTime n₀ k₀)]
  obtain ⟨C, hC⟩ := ae_bound_of_memLp_top hg
  have hg_int : Integrable g P := hg.integrable (by simp : (1 : ℝ≥0∞) ≤ ∞)
  have hq_mem : MemLp q ∞ P := hg.condExp (by simp : (1 : ℝ≥0∞) ≤ ∞)
  have hq_int : Integrable q P := hq_mem.integrable (by simp : (1 : ℝ≥0∞) ≤ ∞)
  obtain ⟨Cq, hCq⟩ := ae_bound_of_memLp_top hq_mem
  have hφ_ge : ∀ᶠ m in atTop, n₀ ≤ φ m :=
    eventually_atTop.2 ⟨n₀, fun m hm => hm.trans (hφ.id_le m)⟩
  have hint_eq : (fun m => ∫ ω, ((X (dyadicTime n₀ k₀) ω - M (dyadicTime n₀ k₀) ω) -
      gridAn 𝓕 P X (φ m) (⌊(2 ^ (φ m) : ℝ≥0) * dyadicTime n₀ k₀⌋₊) ω) * g ω ∂P)
      =ᶠ[atTop] fun m => ∫ ω, (α ω - gridAInf 𝓕 P X (φ m) ω) * q ω ∂P := by
    filter_upwards [hφ_ge] with m hm
    let km : ℕ := ⌊(2 ^ (φ m) : ℝ≥0) * dyadicTime n₀ k₀⌋₊
    have hdt : dyadicTime (φ m) km = dyadicTime n₀ k₀ :=
      dyadicTime_floor_eq_of_le hm k₀
    have hsub := dyadic_sub_gridAn_eq_condExp hX hXUI hD hξ hα hlim hM_ver (φ m) km
    rw [hdt] at hsub
    have hint1 : (∫ ω, ((X (dyadicTime n₀ k₀) ω - M (dyadicTime n₀ k₀) ω) -
        gridAn 𝓕 P X (φ m) km ω) * g ω ∂P) =
        ∫ ω, P[α - gridAInf 𝓕 P X (φ m) | 𝓕 (dyadicTime n₀ k₀)] ω * g ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hsub] with ω hω
      rw [hω]
    have hη_int : Integrable (α - gridAInf 𝓕 P X (φ m)) P :=
      hα.sub (gridAInf_integrable_and_integral hX hXUI hξ hlim (φ m)).1
    have hcond_mul := integral_condExp_mul (𝓕.le (dyadicTime n₀ k₀))
      (f := α - gridAInf 𝓕 P X (φ m)) (g := g) hη_int hg_int hC
    change (∫ ω, ((X (dyadicTime n₀ k₀) ω - M (dyadicTime n₀ k₀) ω) -
        gridAn 𝓕 P X (φ m) km ω) * g ω ∂P) =
      ∫ ω, (α ω - gridAInf 𝓕 P X (φ m) ω) * q ω ∂P
    calc
      ∫ ω, ((X (dyadicTime n₀ k₀) ω - M (dyadicTime n₀ k₀) ω) -
          gridAn 𝓕 P X (φ m) km ω) * g ω ∂P
          = ∫ ω, P[α - gridAInf 𝓕 P X (φ m) | 𝓕 (dyadicTime n₀ k₀)] ω * g ω ∂P := hint1
      _ = ∫ ω, (α ω - gridAInf 𝓕 P X (φ m) ω) * q ω ∂P := hcond_mul
  have hlim_right : Tendsto (fun m => ∫ ω, (α ω - gridAInf 𝓕 P X (φ m) ω) * q ω ∂P)
      atTop (𝓝 0) := by
    have hweak_q := hweak q hq_mem
    have hq_bdd : ∀ᵐ ω ∂P, ‖q ω‖ ≤ Cq := by
      filter_upwards [hCq] with ω hω
      rwa [Real.norm_eq_abs]
    have hαq_int : Integrable (fun ω => α ω * q ω) P :=
      hα.mul_bdd (c := Cq) hq_int.aestronglyMeasurable hq_bdd
    have hAq_int : ∀ m : ℕ,
        Integrable (fun ω => gridAInf 𝓕 P X (φ m) ω * q ω) P := fun m =>
      (gridAInf_integrable_and_integral hX hXUI hξ hlim (φ m)).1.mul_bdd
        (c := Cq) hq_int.aestronglyMeasurable hq_bdd
    have hEqDiff : ∀ m : ℕ,
        (∫ ω, (α ω - gridAInf 𝓕 P X (φ m) ω) * q ω ∂P) =
        (∫ ω, α ω * q ω ∂P) - ∫ ω, gridAInf 𝓕 P X (φ m) ω * q ω ∂P := by
      intro m
      have hfun : (fun ω => (α ω - gridAInf 𝓕 P X (φ m) ω) * q ω) =
          fun ω => α ω * q ω - gridAInf 𝓕 P X (φ m) ω * q ω := by
        funext ω
        ring
      rw [hfun, integral_sub hαq_int (hAq_int m)]
    have hTendSub : Tendsto (fun m => (∫ ω, α ω * q ω ∂P) -
        ∫ ω, gridAInf 𝓕 P X (φ m) ω * q ω ∂P) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := ∫ ω, α ω * q ω ∂P)).sub hweak_q
      simpa using h
    exact hTendSub.congr (fun m => (hEqDiff m).symm)
  exact hlim_right.congr' hint_eq.symm

private lemma dyadic_mono_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    (hD : IsClassD 𝓕 P X) {ξ α : Ω → ℝ} (hξ : Integrable ξ P) (hα : Integrable α P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω)))
    {M : ℝ≥0 → Ω → ℝ} (hM_mart : Martingale M 𝓕 P)
    (hM_ver : ∀ t, M t =ᵐ[P] P[ξ - α | 𝓕 t])
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hweak : ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun m => ∫ ω, gridAInf 𝓕 P X (φ m) ω * g ω ∂P) atTop
        (𝓝 (∫ ω, α ω * g ω ∂P)))
    {n₀ k₀ n₁ k₁ : ℕ} (hst : dyadicTime n₀ k₀ ≤ dyadicTime n₁ k₁) :
    ∀ᵐ ω ∂P, X (dyadicTime n₀ k₀) ω - M (dyadicTime n₀ k₀) ω ≤
      X (dyadicTime n₁ k₁) ω - M (dyadicTime n₁ k₁) ω := by
  let s := dyadicTime n₀ k₀
  let t := dyadicTime n₁ k₁
  let As : Ω → ℝ := fun ω => X s ω - M s ω
  let At : Ω → ℝ := fun ω => X t ω - M t ω
  have hAs_int : Integrable As P := (hX.2.2 s).sub (hM_mart.integrable s)
  have hAt_int : Integrable At P := (hX.2.2 t).sub (hM_mart.integrable t)
  have hInt_nonneg : ∀ F : Set Ω, MeasurableSet F →
      0 ≤ ∫ ω in F, (At ω - As ω) ∂P := by
    intro F hF
    let g : Ω → ℝ := F.indicator (fun _ => 1)
    have hg_mem : MemLp g ∞ P := indicator_one_memLp hF
    have hweak_s := dyadic_weak_convergence hX hXUI hD hξ hα hlim hM_ver hφ hweak s
      ⟨n₀, k₀, rfl⟩ g hg_mem
    have hweak_t := dyadic_weak_convergence hX hXUI hD hξ hα hlim hM_ver hφ hweak t
      ⟨n₁, k₁, rfl⟩ g hg_mem
    let Gs : ℕ → Ω → ℝ := fun m ω => gridAn 𝓕 P X (φ m)
      (⌊(2 ^ (φ m) : ℝ≥0) * s⌋₊) ω
    let Gt : ℕ → Ω → ℝ := fun m ω => gridAn 𝓕 P X (φ m)
      (⌊(2 ^ (φ m) : ℝ≥0) * t⌋₊) ω
    have hg_bdd : ∀ᵐ ω ∂P, ‖g ω‖ ≤ 1 := by
      filter_upwards with ω
      by_cases hω : ω ∈ F <;> simp [g, hω]
    have hDiff_eq : ∀ m : ℕ,
        (∫ ω, ((At ω - As ω) - (Gt m ω - Gs m ω)) * g ω ∂P) =
        (∫ ω, (At ω - Gt m ω) * g ω ∂P) - ∫ ω, (As ω - Gs m ω) * g ω ∂P := by
      intro m
      have hfun : (fun ω => ((At ω - As ω) - (Gt m ω - Gs m ω)) * g ω) =
          fun ω => (At ω - Gt m ω) * g ω - (As ω - Gs m ω) * g ω := by
        funext ω
        ring
      rw [hfun, integral_sub]
      · exact ((hAt_int.sub (gridAn_integrable hX (φ m) _)).mul_bdd (c := 1)
          hg_mem.aestronglyMeasurable hg_bdd)
      · exact ((hAs_int.sub (gridAn_integrable hX (φ m) _)).mul_bdd (c := 1)
          hg_mem.aestronglyMeasurable hg_bdd)
    have hTend_diff : Tendsto (fun m => ∫ ω,
        ((At ω - As ω) - (Gt m ω - Gs m ω)) * g ω ∂P) atTop (𝓝 0) := by
      have hsubTend := hweak_t.sub hweak_s
      have hsubTend0 : Tendsto (fun m => (∫ ω, (At ω - Gt m ω) * g ω ∂P) -
          ∫ ω, (As ω - Gs m ω) * g ω ∂P) atTop (𝓝 0) := by
        simpa using hsubTend
      exact hsubTend0.congr (fun m => (hDiff_eq m).symm)
    have hφ_ge : ∀ᶠ m in atTop, max n₀ n₁ ≤ φ m :=
      eventually_atTop.2 ⟨max n₀ n₁, fun m hm => hm.trans (hφ.id_le m)⟩
    have hG_nonneg : ∀ᶠ m in atTop, 0 ≤ ∫ ω, (Gt m ω - Gs m ω) * g ω ∂P := by
      filter_upwards [hφ_ge] with m hm
      have hk_le : ⌊(2 ^ (φ m) : ℝ≥0) * s⌋₊ ≤ ⌊(2 ^ (φ m) : ℝ≥0) * t⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left hst (by positivity))
      have hge_ae : ∀ᵐ ω ∂P, 0 ≤ (Gt m ω - Gs m ω) * g ω := by
        filter_upwards [gridAn_monotone hX (φ m)] with ω hmono
        have hle : Gs m ω ≤ Gt m ω := hmono hk_le
        by_cases hω : ω ∈ F
        · simp [g, hω, sub_nonneg.2 hle]
        · simp [g, hω]
      exact integral_nonneg_of_ae hge_ae
    have hTend_G : Tendsto (fun m => ∫ ω, (Gt m ω - Gs m ω) * g ω ∂P)
        atTop (𝓝 (∫ ω, (At ω - As ω) * g ω ∂P)) := by
      have hDiff_eq2 : ∀ m : ℕ,
          (∫ ω, ((At ω - As ω) - (Gt m ω - Gs m ω)) * g ω ∂P) =
          (∫ ω, (At ω - As ω) * g ω ∂P) - ∫ ω, (Gt m ω - Gs m ω) * g ω ∂P := by
        intro m
        have hfun : (fun ω => ((At ω - As ω) - (Gt m ω - Gs m ω)) * g ω) =
            fun ω => (At ω - As ω) * g ω - (Gt m ω - Gs m ω) * g ω := by
          funext ω
          ring
        rw [hfun, integral_sub]
        · exact ((hAt_int.sub hAs_int).mul_bdd (c := 1)
            hg_mem.aestronglyMeasurable hg_bdd)
        · exact ((gridAn_integrable hX (φ m) _).sub (gridAn_integrable hX (φ m) _)).mul_bdd
            (c := 1) hg_mem.aestronglyMeasurable hg_bdd
      have hTend_AG : Tendsto (fun m => (∫ ω, (At ω - As ω) * g ω ∂P) -
          ∫ ω, (Gt m ω - Gs m ω) * g ω ∂P) atTop (𝓝 0) :=
        hTend_diff.congr (fun m => hDiff_eq2 m)
      have h := (tendsto_const_nhds (x := ∫ ω, (At ω - As ω) * g ω ∂P)).sub hTend_AG
      simpa using h
    have hLimit_nonneg : 0 ≤ ∫ ω, (At ω - As ω) * g ω ∂P :=
      ge_of_tendsto hTend_G hG_nonneg
    rwa [integral_mul_indicator_one hF (fun ω => At ω - As ω)] at hLimit_nonneg
  let F : Set Ω := {ω | At ω < As ω}
  have hAt_meas : Measurable At :=
    (((hX.1 t).mono (𝓕.le t)).sub ((hM_mart.stronglyAdapted t).mono (𝓕.le t))).measurable
  have hAs_meas : Measurable As :=
    (((hX.1 s).mono (𝓕.le s)).sub ((hM_mart.stronglyAdapted s).mono (𝓕.le s))).measurable
  have hF_meas : MeasurableSet F := measurableSet_lt hAt_meas hAs_meas
  have hInt_le : (∫ ω in F, (At ω - As ω) ∂P) ≤ 0 := by
    have hpos_ae : ∀ᵐ ω ∂P, ω ∈ F → 0 ≤ (As ω - At ω) := by
      filter_upwards with ω hω
      have hlt : At ω < As ω := hω
      exact sub_nonneg.2 (le_of_lt hlt)
    have hneg : 0 ≤ ∫ ω in F, (As ω - At ω) ∂P := setIntegral_nonneg_ae hF_meas hpos_ae
    have hsub : (fun ω => At ω - As ω) = fun ω => -(As ω - At ω) := by
      funext ω
      ring
    rw [hsub, integral_neg]
    exact neg_nonpos.2 hneg
  have hzero_AtAs : (∫ ω in F, (At ω - As ω) ∂P) = 0 :=
    le_antisymm hInt_le (hInt_nonneg F hF_meas)
  have hzero_AsAt : (∫ ω in F, (As ω - At ω) ∂P) = 0 := by
    have hsub : (fun ω => As ω - At ω) = fun ω => -(At ω - As ω) := by
      funext ω
      ring
    rw [hsub, integral_neg, hzero_AtAs, neg_zero]
  have hdiff_nonneg : 0 ≤ᵐ[P.restrict F] (fun ω => As ω - At ω) := by
    filter_upwards [ae_restrict_mem hF_meas] with ω hω
    have hlt : At ω < As ω := hω
    exact sub_nonneg.2 (le_of_lt hlt)
  have hdiff_int : IntegrableOn (fun ω => As ω - At ω) F P :=
    (hAs_int.sub hAt_int).integrableOn
  have hzero_ae : (fun ω => As ω - At ω) =ᵐ[P.restrict F] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).1 hzero_AsAt
  have hF_null : P F = 0 := by
    have h1 : P.restrict F {ω | As ω - At ω ≠ 0} = 0 := (ae_iff).1 hzero_ae
    have hFsub : F ⊆ {ω | As ω - At ω ≠ 0} := by
      intro ω hω
      have hlt : At ω < As ω := hω
      exact sub_ne_zero.2 (ne_of_gt hlt)
    have h2 : P.restrict F F = 0 := measure_mono_null hFsub h1
    rwa [Measure.restrict_apply hF_meas, Set.inter_self] at h2
  rw [ae_iff]
  have hset : {ω | ¬ As ω ≤ At ω} = F := by
    ext ω
    simp [F, not_le]
  rw [hset]
  exact hF_null

private lemma A_zero_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    (hD : IsClassD 𝓕 P X) {ξ α : Ω → ℝ} (hξ : Integrable ξ P) (hα : Integrable α P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω)))
    {M : ℝ≥0 → Ω → ℝ} (hM_mart : Martingale M 𝓕 P)
    (hM_ver : ∀ t, M t =ᵐ[P] P[ξ - α | 𝓕 t])
    {φ : ℕ → ℕ}
    (hweak : ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun m => ∫ ω, gridAInf 𝓕 P X (φ m) ω * g ω ∂P) atTop
        (𝓝 (∫ ω, α ω * g ω ∂P))) :
    (fun ω => X 0 ω - M 0 ω) =ᵐ[P] 0 := by
  have hA0_eq : ∀ m : ℕ, (fun ω => X 0 ω - M 0 ω) =ᵐ[P]
      P[α - gridAInf 𝓕 P X (φ m) | 𝓕 0] := by
    intro m
    have h := dyadic_sub_gridAn_eq_condExp hX hXUI hD hξ hα hlim hM_ver (φ m) 0
    simpa [dyadicTime_zero, gridAn_zero] using h
  have hEqZero : ∀ F : Set Ω, MeasurableSet[𝓕 0] F →
      ∫ ω in F, (X 0 ω - M 0 ω) ∂P = 0 := by
    intro F hF
    have hFamb : MeasurableSet F := 𝓕.le 0 F hF
    let g : Ω → ℝ := F.indicator (fun _ => 1)
    have hg_mem : MemLp g ∞ P := indicator_one_memLp hFamb
    have hTendF : Tendsto (fun m => ∫ ω in F, gridAInf 𝓕 P X (φ m) ω ∂P)
        atTop (𝓝 (∫ ω in F, α ω ∂P)) := by
      have hαMul : (∫ ω in F, α ω ∂P) = ∫ ω, α ω * g ω ∂P := by
        rw [← integral_indicator hFamb]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        by_cases hω : ω ∈ F <;> simp [g, hω]
      have hMul : ∀ m, (∫ ω in F, gridAInf 𝓕 P X (φ m) ω ∂P) =
          ∫ ω, gridAInf 𝓕 P X (φ m) ω * g ω ∂P := by
        intro m
        rw [← integral_indicator hFamb]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        by_cases hω : ω ∈ F <;> simp [g, hω]
      have hweakF := hweak g hg_mem
      rw [← hαMul] at hweakF
      exact hweakF.congr (fun m => (hMul m).symm)
    have hConst : ∀ m : ℕ, (∫ ω in F, (X 0 ω - M 0 ω) ∂P) =
        ∫ ω in F, (α ω - gridAInf 𝓕 P X (φ m) ω) ∂P := by
      intro m
      have h1 : (∫ ω in F, (X 0 ω - M 0 ω) ∂P) =
          ∫ ω in F, P[α - gridAInf 𝓕 P X (φ m) | 𝓕 0] ω ∂P :=
        setIntegral_congr_ae hFamb
          ((ae_restrict_iff' hFamb).1 (ae_restrict_of_ae (hA0_eq m)))
      have h2 : (∫ ω in F, P[α - gridAInf 𝓕 P X (φ m) | 𝓕 0] ω ∂P) =
          ∫ ω in F, (α ω - gridAInf 𝓕 P X (φ m) ω) ∂P := by
        have hη_int : Integrable (α - gridAInf 𝓕 P X (φ m)) P :=
          hα.sub (gridAInf_integrable_and_integral hX hXUI hξ hlim (φ m)).1
        exact setIntegral_condExp (𝓕.le 0) hη_int hF
      exact h1.trans h2
    have hTendSub : Tendsto (fun m => ∫ ω in F, (α ω - gridAInf 𝓕 P X (φ m) ω) ∂P)
        atTop (𝓝 0) := by
      have hEqSeq : ∀ m, (∫ ω in F, (α ω - gridAInf 𝓕 P X (φ m) ω) ∂P) =
          (∫ ω in F, α ω ∂P) - ∫ ω in F, gridAInf 𝓕 P X (φ m) ω ∂P := by
        intro m
        exact integral_sub hα.integrableOn
          (gridAInf_integrable_and_integral hX hXUI hξ hlim (φ m)).1.integrableOn
      have hsub := (tendsto_const_nhds (x := ∫ ω in F, α ω ∂P)).sub hTendF
      have hsub0 : Tendsto (fun m => (∫ ω in F, α ω ∂P) -
          ∫ ω in F, gridAInf 𝓕 P X (φ m) ω ∂P) atTop (𝓝 0) := by
        simpa using hsub
      exact hsub0.congr (fun m => (hEqSeq m).symm)
    have hConstTend : Tendsto (fun _ : ℕ => ∫ ω in F, (X 0 ω - M 0 ω) ∂P)
        atTop (𝓝 0) := hTendSub.congr (fun m => (hConst m).symm)
    exact tendsto_const_nhds_iff.1 hConstTend
  have hA0_int : Integrable (fun ω => X 0 ω - M 0 ω) P :=
    (hX.2.2 0).sub (hM_mart.integrable 0)
  have hA0_meas : AEStronglyMeasurable[𝓕 0] (fun ω => X 0 ω - M 0 ω) P :=
    ((hX.1 0).sub (hM_mart.stronglyAdapted 0)).aestronglyMeasurable
  have hEqCond := ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (m := 𝓕 0) (m₀ := m)
    (f := fun _ : Ω => (0 : ℝ)) (g := fun ω => X 0 ω - M 0 ω)
    (𝓕.le 0) (integrable_zero _ _ _)
    (fun F hF _ => hA0_int.integrableOn)
    (fun F hF _ => by rw [hEqZero F hF, integral_zero])
    hA0_meas
  have hzero : P[(fun _ : Ω => (0 : ℝ)) | 𝓕 0] = (0 : Ω → ℝ) := condExp_zero
  rw [hzero] at hEqCond
  exact hEqCond

/-! ### From dyadic monotonicity to monotonicity for all times -/

private noncomputable def rightDyadicApprox (n : ℕ) (u : ℝ≥0) : ℝ≥0 :=
  dyadicTime n (⌊(2 ^ n : ℝ≥0) * u⌋₊ + 1)

private lemma rightDyadicApprox_gt (n : ℕ) (u : ℝ≥0) : u < rightDyadicApprox n u := by
  unfold rightDyadicApprox dyadicTime
  rw [lt_div_iff₀ (by positivity)]
  have h : (2 ^ n : ℝ≥0) * u < ((⌊(2 ^ n : ℝ≥0) * u⌋₊ + 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.lt_floor_add_one ((2 ^ n : ℝ≥0) * u)
  simpa [mul_comm] using h

private lemma rightDyadicApprox_le (n : ℕ) (u : ℝ≥0) :
    rightDyadicApprox n u ≤ u + (2 ^ n : ℝ≥0)⁻¹ := by
  unfold rightDyadicApprox dyadicTime
  rw [div_le_iff₀ (by positivity)]
  have h : ((⌊(2 ^ n : ℝ≥0) * u⌋₊ + 1 : ℕ) : ℝ≥0) ≤ (2 ^ n : ℝ≥0) * u + 1 := by
    have h1 : ((⌊(2 ^ n : ℝ≥0) * u⌋₊ : ℕ) : ℝ≥0) ≤ (2 ^ n : ℝ≥0) * u := by
      exact_mod_cast Nat.floor_le (by positivity : (0 : ℝ≥0) ≤ (2 ^ n : ℝ≥0) * u)
    push_cast
    gcongr
  calc
    ((⌊(2 ^ n : ℝ≥0) * u⌋₊ + 1 : ℕ) : ℝ≥0) ≤ (2 ^ n : ℝ≥0) * u + 1 := h
    _ = (u + (2 ^ n : ℝ≥0)⁻¹) * (2 ^ n : ℝ≥0) := by
      field_simp

private lemma rightDyadicApprox_tendsto (u : ℝ≥0) :
    Tendsto (fun n : ℕ => rightDyadicApprox n u) atTop (𝓝[>] u) := by
  have hpow_top : Tendsto (fun n : ℕ => (2 ^ n : ℝ≥0)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ≥0) < 2)
  have hinv_zero : Tendsto (fun n : ℕ => (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow_top
  have hlim : Tendsto (fun n : ℕ => rightDyadicApprox n u) atTop (𝓝 u) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (rightDyadicApprox_gt n u).le) (fun n => rightDyadicApprox_le n u)
    simpa using tendsto_const_nhds.add hinv_zero
  exact tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall (fun n => rightDyadicApprox_gt n u)⟩

private lemma rightDyadicApprox_mono (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    rightDyadicApprox n s ≤ rightDyadicApprox n t := by
  unfold rightDyadicApprox dyadicTime
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  gcongr

private lemma monotone_of_dyadic_mono {a : ℝ≥0 → ℝ}
    (hdyad : ∀ n₀ k₀ n₁ k₁, dyadicTime n₀ k₀ ≤ dyadicTime n₁ k₁ →
      a (dyadicTime n₀ k₀) ≤ a (dyadicTime n₁ k₁))
    (hrc : IsRightContinuous a) : Monotone a := by
  intro s t hst
  have hlim_s : Tendsto (fun n => a (rightDyadicApprox n s)) atTop (𝓝 (a s)) :=
    (hrc s).tendsto.comp (rightDyadicApprox_tendsto s)
  have hlim_t : Tendsto (fun n => a (rightDyadicApprox n t)) atTop (𝓝 (a t)) :=
    (hrc t).tendsto.comp (rightDyadicApprox_tendsto t)
  refine le_of_tendsto_of_tendsto hlim_s hlim_t (Eventually.of_forall fun n => ?_)
  exact hdyad n (⌊(2 ^ n : ℝ≥0) * s⌋₊ + 1) n (⌊(2 ^ n : ℝ≥0) * t⌋₊ + 1)
    (rightDyadicApprox_mono n hst)

private lemma A_mono_all_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    (hD : IsClassD 𝓕 P X) {ξ α : Ω → ℝ} (hξ : Integrable ξ P) (hα : Integrable α P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω)))
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => X t ω)
    {M : ℝ≥0 → Ω → ℝ} (hM_mart : Martingale M 𝓕 P)
    (hM_cad : ∀ ω, IsCadlag fun t => M t ω)
    (hM_ver : ∀ t, M t =ᵐ[P] P[ξ - α | 𝓕 t])
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hweak : ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun m => ∫ ω, gridAInf 𝓕 P X (φ m) ω * g ω ∂P) atTop
        (𝓝 (∫ ω, α ω * g ω ∂P))) :
    ∀ᵐ ω ∂P, (X 0 ω - M 0 ω = 0) ∧ Monotone fun t => X t ω - M t ω := by
  have hdyad_all : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ × ℕ × ℕ,
      dyadicTime p.1 p.2.1 ≤ dyadicTime p.2.2.1 p.2.2.2 →
      X (dyadicTime p.1 p.2.1) ω - M (dyadicTime p.1 p.2.1) ω ≤
        X (dyadicTime p.2.2.1 p.2.2.2) ω - M (dyadicTime p.2.2.1 p.2.2.2) ω := by
    rw [ae_all_iff]
    rintro ⟨n₀, k₀, n₁, k₁⟩
    by_cases hst : dyadicTime n₀ k₀ ≤ dyadicTime n₁ k₁
    · filter_upwards [dyadic_mono_ae hX hXUI hD hξ hα hlim hM_mart hM_ver hφ hweak hst]
        with ω hω
      exact fun _ => hω
    · exact Eventually.of_forall fun ω h => absurd h hst
  have hA0 := A_zero_ae hX hXUI hD hξ hα hlim hM_mart hM_ver hweak
  have hA_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t : ℝ≥0 => X t ω - M t ω := by
    filter_upwards [hrc] with ω hω
    exact hω.sub (hM_cad ω).isRightContinuous
  filter_upwards [hdyad_all, hA0, hA_rc] with ω hdyad hA0ω hrcω
  refine ⟨hA0ω, ?_⟩
  exact monotone_of_dyadic_mono
    (fun n₀ k₀ n₁ k₁ hst => hdyad (n₀, k₀, n₁, k₁) hst) hrcω

private lemma hasIntegrableLimit_of_integral_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hint : ∀ t : ℝ≥0, Integrable (A t) P) {C : ℝ}
    (hint_le : ∀ t : ℝ≥0, (∫ ω, A t ω ∂P) ≤ C) :
    HasIntegrableLimit P A := by
  have hnonneg : ∀ t ω, 0 ≤ A t ω := fun t ω => by
    have h : A 0 ω ≤ A t ω := hA.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA.zero ω] at h
  have hterm_eq : ∀ ω, terminalValue A ω =
      ⨆ n : ℕ, ENNReal.ofReal (A (n : ℝ≥0) ω) := by
    intro ω
    unfold terminalValue
    refine le_antisymm ?_ ?_
    · refine iSup_le fun t => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt t
      exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (hA.mono ω hn.le))
    · refine iSup_le fun n => ?_
      exact le_iSup_of_le (n : ℝ≥0) le_rfl
  have hterm_lintegral : (∫⁻ ω, terminalValue A ω ∂P) =
      ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (A (n : ℝ≥0) ω) ∂P := by
    rw [lintegral_congr_ae (Eventually.of_forall hterm_eq)]
    exact lintegral_iSup
      (fun n => (((hA.adapted n).mono (𝓕.le n) le_rfl).ennreal_ofReal))
      (fun i j hij ω => ENNReal.ofReal_le_ofReal (hA.mono ω (Nat.cast_le.2 hij)))
  unfold HasIntegrableLimit
  rw [hterm_lintegral]
  have hle : (⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (A (n : ℝ≥0) ω) ∂P) ≤ ENNReal.ofReal C := by
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n)
      (Eventually.of_forall (hnonneg (n : ℝ≥0)))]
    exact ENNReal.ofReal_le_ofReal (hint_le (n : ℝ≥0))
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

private lemma exists_isIncreasingProcess_version {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : Submartingale X 𝓕 P)
    (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P) (hD : IsClassD 𝓕 P X)
    {ξ α : Ω → ℝ} (hξ : Integrable ξ P) (hα : Integrable α P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω)))
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => X t ω)
    {M : ℝ≥0 → Ω → ℝ} (hM_mart : Martingale M 𝓕 P)
    (hM_cad : ∀ ω, IsCadlag fun t => M t ω)
    (hM_ver : ∀ t, M t =ᵐ[P] P[ξ - α | 𝓕 t])
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hweak : ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun m => ∫ ω, gridAInf 𝓕 P X (φ m) ω * g ω ∂P) atTop
        (𝓝 (∫ ω, α ω * g ω ∂P))) :
    ∃ A' : ℝ≥0 → Ω → ℝ, IsIncreasingProcess 𝓕 A' ∧ HasIntegrableLimit P A' ∧
      Indistinguishable P (fun t ω => X t ω - M t ω) A' := by
  let A : ℝ≥0 → Ω → ℝ := fun t ω => X t ω - M t ω
  have hA_adapted : Adapted 𝓕 A := by
    intro t
    exact ((hX.1 t).sub (hM_mart.stronglyAdapted t)).measurable
  have hA_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => A t ω := by
    filter_upwards [hrc] with ω hω
    exact hω.sub (hM_cad ω).isRightContinuous
  have hA_mono : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Monotone fun t => A t ω :=
    A_mono_all_ae hX hXUI hD hξ hα hlim hrc hM_mart hM_cad hM_ver hφ hweak
  obtain ⟨A', hA'_inc, hA'_indist⟩ :=
    (exists_isRightContinuous_indistinguishable h𝓕 hA_adapted hA_rc).2 hA_mono
  have hA'_int : ∀ t : ℝ≥0, Integrable (A' t) P := by
    intro t
    have hEq : A t =ᵐ[P] A' t := hA'_indist.mono fun ω hω => hω t
    exact ((hX.2.2 t).sub (hM_mart.integrable t)).congr hEq
  have hα_nonneg : 0 ≤ ∫ ω, α ω ∂P := by
    have hone : MemLp (fun _ : Ω => (1 : ℝ)) ∞ P :=
      MemLp.of_bound aestronglyMeasurable_const 1
        (Eventually.of_forall fun _ => by simp)
    have hweak1 := hweak (fun _ : Ω => (1 : ℝ)) hone
    have hweak1' : Tendsto (fun m => ∫ ω, gridAInf 𝓕 P X (φ m) ω ∂P)
        atTop (𝓝 (∫ ω, α ω ∂P)) := by simpa using hweak1
    exact ge_of_tendsto hweak1' (Eventually.of_forall fun m =>
      integral_nonneg (gridAInf_nonneg 𝓕 X (φ m)))
  have hXt_le : ∀ t : ℝ≥0, (∫ ω, X t ω ∂P) ≤ ∫ ω, ξ ω ∂P := by
    intro t
    have hseqUI : UniformIntegrable (fun n : ℕ => X (n : ℝ≥0)) 1 P := by
      simpa [Function.comp_def] using uniformIntegrable_comp (fun n : ℕ => (n : ℝ≥0)) hXUI
    have hlimseq : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => X (n : ℝ≥0) ω) atTop (𝓝 (ξ ω)) :=
      hlim.mono fun ω hω => hω.comp tendsto_natCast_atTop_atTop
    have hTend := tendsto_integral_of_UI_ae hseqUI hξ hlimseq
    have hmean_n : Monotone fun n : ℕ => ∫ ω, X (n : ℝ≥0) ω ∂P :=
      fun i j hij => mean_mono hX (Nat.cast_le.2 hij)
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have h1 : (∫ ω, X t ω ∂P) ≤ ∫ ω, X (n : ℝ≥0) ω ∂P := mean_mono hX hn.le
    have h2 : (∫ ω, X (n : ℝ≥0) ω ∂P) ≤ ∫ ω, ξ ω ∂P :=
      ge_of_tendsto hTend (eventually_atTop.2 ⟨n, fun m hm => hmean_n hm⟩)
    exact h1.trans h2
  have hA'_integral_le : ∀ t : ℝ≥0, (∫ ω, A' t ω ∂P) ≤ ∫ ω, α ω ∂P := by
    intro t
    have hA'_eq : (∫ ω, A' t ω ∂P) = ∫ ω, A t ω ∂P :=
      integral_congr_ae (hA'_indist.mono fun ω hω => (hω t).symm)
    have hA_eq : (∫ ω, A t ω ∂P) = (∫ ω, X t ω ∂P) - ∫ ω, M t ω ∂P :=
      integral_sub (hX.2.2 t) (hM_mart.integrable t)
    have hM_eq : (∫ ω, M t ω ∂P) = (∫ ω, ξ ω ∂P) - ∫ ω, α ω ∂P := by
      have h1 : (∫ ω, M t ω ∂P) = ∫ ω, P[ξ - α | 𝓕 t] ω ∂P :=
        integral_congr_ae (hM_ver t)
      rw [h1, integral_condExp (𝓕.le t)]
      exact integral_sub hξ hα
    calc
      (∫ ω, A' t ω ∂P) = ∫ ω, A t ω ∂P := hA'_eq
      _ = (∫ ω, X t ω ∂P) - ∫ ω, M t ω ∂P := hA_eq
      _ = (∫ ω, X t ω ∂P) - ((∫ ω, ξ ω ∂P) - ∫ ω, α ω ∂P) := by rw [hM_eq]
      _ ≤ ∫ ω, α ω ∂P := by linarith [hXt_le t, hα_nonneg]
  have hA'_limit : HasIntegrableLimit P A' :=
    hasIntegrableLimit_of_integral_le hA'_inc hA'_int hA'_integral_le
  exact ⟨A', hA'_inc, hA'_limit, hA'_indist⟩

/-! ### Pathwise Stieltjes integrals of dyadic step functions -/

private lemma pathMeasure_eq_stieltjesFunction_measure {a : ℝ≥0 → ℝ} (ha_mono : Monotone a) :
    pathMeasure a = ha_mono.stieltjesFunction.measure := by
  simp [pathMeasure, ha_mono]

private lemma stieltjesFunction_eq_of_rightContinuous {a : ℝ≥0 → ℝ}
    (ha_mono : Monotone a) (ha_rc : IsRightContinuous a) :
    (ha_mono.stieltjesFunction : ℝ≥0 → ℝ) = a := by
  funext s
  rw [ha_mono.stieltjesFunction_eq s]
  exact (ha_mono.continuousWithinAt_Ioi_iff_rightLim_eq).mp (ha_rc s)

private lemma pathMeasure_Ioc {a : ℝ≥0 → ℝ} (ha_mono : Monotone a)
    (ha_rc : IsRightContinuous a) (s t : ℝ≥0) :
    pathMeasure a (Set.Ioc s t) = ENNReal.ofReal (a t - a s) := by
  rw [pathMeasure_eq_stieltjesFunction_measure ha_mono, StieltjesFunction.measure_Ioc,
    stieltjesFunction_eq_of_rightContinuous ha_mono ha_rc]

private lemma pathMeasure_singleton_zero {a : ℝ≥0 → ℝ} (ha_mono : Monotone a) :
    pathMeasure a {0} = 0 := by
  rw [pathMeasure_eq_stieltjesFunction_measure ha_mono, StieltjesFunction.measure_singleton]
  have hbot : Function.leftLim (ha_mono.stieltjesFunction : ℝ≥0 → ℝ) 0 =
      ha_mono.stieltjesFunction 0 :=
    leftLim_eq_of_isBot (f := (ha_mono.stieltjesFunction : ℝ≥0 → ℝ)) (a := 0)
      (fun b => by positivity)
  rw [hbot, sub_self, ENNReal.ofReal_zero]

private lemma pathMeasure_isFiniteMeasure {a : ℝ≥0 → ℝ} (ha_mono : Monotone a)
    {M : ℝ} (ha_bdd : ∀ t, 0 ≤ a t ∧ a t ≤ M) :
    IsFiniteMeasure (pathMeasure a) := by
  have hM : 0 ≤ M := (ha_bdd 0).1.trans (ha_bdd 0).2
  rw [pathMeasure_eq_stieltjesFunction_measure ha_mono]
  refine ha_mono.stieltjesFunction.isFiniteMeasure_of_forall_abs_le (C := M) ?_
  intro x
  rw [ha_mono.stieltjesFunction_eq x]
  have hlow : 0 ≤ Function.rightLim a x := by
    have h := ha_mono.le_rightLim (x := x) (y := 0) (by positivity : (0 : ℝ≥0) ≤ x)
    exact (ha_bdd 0).1.trans h
  have hhigh : Function.rightLim a x ≤ M := by
    have h := ha_mono.rightLim_le (x := x + 1) (y := x) (lt_add_one x)
    exact h.trans (ha_bdd (x + 1)).2
  rw [abs_le]
  exact ⟨by linarith, hhigh⟩

private noncomputable def leftDyadicClamp (n : ℕ) (s : ℝ≥0) : ℝ≥0 :=
  dyadicTime n (Nat.ceil ((2 ^ n : ℝ≥0) * s) - 1)

private noncomputable def rightDyadicClamp (n : ℕ) (s : ℝ≥0) : ℝ≥0 :=
  dyadicTime n (Nat.ceil ((2 ^ n : ℝ≥0) * s))

private lemma leftDyadicClamp_eq_of_mem_Ioc {n k : ℕ} {s : ℝ≥0}
    (hs : s ∈ Set.Ioc (dyadicTime n k) (dyadicTime n (k + 1))) :
    leftDyadicClamp n s = dyadicTime n k := by
  have hs1' : (k : ℝ≥0) / (2 ^ n : ℝ≥0) < s := hs.1
  have hs2' : s ≤ ((k + 1 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) := hs.2
  have hk_lt : (k : ℝ≥0) < (2 ^ n : ℝ≥0) * s := by
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ≥0) < (2 ^ n : ℝ≥0))).1 hs1'
    rwa [mul_comm] at h
  have hxn_le : (2 ^ n : ℝ≥0) * s ≤ (k + 1 : ℕ) := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ≥0) < (2 ^ n : ℝ≥0))).1 hs2'
    rwa [mul_comm] at h
  have hceil : Nat.ceil ((2 ^ n : ℝ≥0) * s) = k + 1 := by
    refine (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).2 ⟨?_, ?_⟩
    · simpa using hk_lt
    · simpa using hxn_le
  unfold leftDyadicClamp
  rw [hceil]
  simp

private lemma rightDyadicClamp_eq_of_mem_Ioc {n k : ℕ} {s : ℝ≥0}
    (hs : s ∈ Set.Ioc (dyadicTime n k) (dyadicTime n (k + 1))) :
    rightDyadicClamp n s = dyadicTime n (k + 1) := by
  have hs1' : (k : ℝ≥0) / (2 ^ n : ℝ≥0) < s := hs.1
  have hs2' : s ≤ ((k + 1 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) := hs.2
  have hk_lt : (k : ℝ≥0) < (2 ^ n : ℝ≥0) * s := by
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ≥0) < (2 ^ n : ℝ≥0))).1 hs1'
    rwa [mul_comm] at h
  have hxn_le : (2 ^ n : ℝ≥0) * s ≤ (k + 1 : ℕ) := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ≥0) < (2 ^ n : ℝ≥0))).1 hs2'
    rwa [mul_comm] at h
  have hceil : Nat.ceil ((2 ^ n : ℝ≥0) * s) = k + 1 := by
    refine (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).2 ⟨?_, ?_⟩
    · simpa using hk_lt
    · simpa using hxn_le
  unfold rightDyadicClamp
  rw [hceil]

private lemma leftDyadicClamp_lt {n : ℕ} {s : ℝ≥0} (hs : 0 < s) :
    leftDyadicClamp n s < s := by
  have hxpos : 0 < (2 ^ n : ℝ≥0) * s := mul_pos (by positivity) hs
  have hceil_pos : 0 < Nat.ceil ((2 ^ n : ℝ≥0) * s) := Nat.ceil_pos.2 hxpos
  set k := Nat.ceil ((2 ^ n : ℝ≥0) * s) - 1 with hkdef
  have hk_succ : k + 1 = Nat.ceil ((2 ^ n : ℝ≥0) * s) := by omega
  have hI := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).1 hk_succ.symm
  have hk_lt : (k : ℝ≥0) < (2 ^ n : ℝ≥0) * s := by simpa using hI.1
  have hleft : leftDyadicClamp n s = dyadicTime n k := by
    unfold leftDyadicClamp
    rw [← hkdef]
  rw [hleft]
  unfold dyadicTime
  change (k : ℝ≥0) / (2 ^ n : ℝ≥0) < s
  rw [div_lt_iff₀ (by positivity)]
  rwa [mul_comm] at hk_lt

private lemma leftDyadicClamp_ge_sub {n : ℕ} {s : ℝ≥0} (hs : 0 < s) :
    s - (2 ^ n : ℝ≥0)⁻¹ ≤ leftDyadicClamp n s := by
  have hxpos : 0 < (2 ^ n : ℝ≥0) * s := mul_pos (by positivity) hs
  have hceil_pos : 0 < Nat.ceil ((2 ^ n : ℝ≥0) * s) := Nat.ceil_pos.2 hxpos
  set k := Nat.ceil ((2 ^ n : ℝ≥0) * s) - 1 with hkdef
  have hk_succ : k + 1 = Nat.ceil ((2 ^ n : ℝ≥0) * s) := by omega
  have hI := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).1 hk_succ.symm
  have hle : (2 ^ n : ℝ≥0) * s ≤ (k + 1 : ℕ) := by simpa using hI.2
  have hdt_le : s ≤ dyadicTime n (k + 1) := by
    unfold dyadicTime
    rw [le_div_iff₀ (by positivity)]
    rwa [mul_comm] at hle
  have hsucc : dyadicTime n (k + 1) = dyadicTime n k + (2 ^ n : ℝ≥0)⁻¹ :=
    dyadicTime_succ n k
  rw [hsucc] at hdt_le
  have hleft : leftDyadicClamp n s = dyadicTime n k := by
    unfold leftDyadicClamp
    rw [← hkdef]
  rw [hleft, tsub_le_iff_left, add_comm]
  exact hdt_le

private lemma rightDyadicClamp_ge (n : ℕ) (s : ℝ≥0) :
    s ≤ rightDyadicClamp n s := by
  have h : (2 ^ n : ℝ≥0) * s ≤ (Nat.ceil ((2 ^ n : ℝ≥0) * s) : ℕ) :=
    Nat.le_ceil ((2 ^ n : ℝ≥0) * s)
  unfold rightDyadicClamp dyadicTime
  rw [le_div_iff₀ (by positivity)]
  calc
    s * (2 ^ n : ℝ≥0) = (2 ^ n : ℝ≥0) * s := mul_comm _ _
    _ ≤ (Nat.ceil ((2 ^ n : ℝ≥0) * s) : ℕ) := h

private lemma rightDyadicClamp_lt_add (n : ℕ) (s : ℝ≥0) :
    rightDyadicClamp n s < s + (2 ^ n : ℝ≥0)⁻¹ := by
  have h : ((Nat.ceil ((2 ^ n : ℝ≥0) * s) : ℕ) : ℝ≥0) < (2 ^ n : ℝ≥0) * s + 1 :=
    Nat.ceil_lt_add_one (by positivity : (0 : ℝ≥0) ≤ (2 ^ n : ℝ≥0) * s)
  unfold rightDyadicClamp dyadicTime
  rw [div_lt_iff₀ (by positivity)]
  calc
    ((Nat.ceil ((2 ^ n : ℝ≥0) * s) : ℕ) : ℝ≥0) < (2 ^ n : ℝ≥0) * s + 1 := h
    _ = (s + (2 ^ n : ℝ≥0)⁻¹) * (2 ^ n : ℝ≥0) := by field_simp

private lemma leftDyadicClamp_tendsto {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun n : ℕ => leftDyadicClamp n s) atTop (𝓝[<] s) := by
  have hpow_top : Tendsto (fun n : ℕ => (2 ^ n : ℝ≥0)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ≥0) < 2)
  have hinv : Tendsto (fun n : ℕ => (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow_top
  have hlow : Tendsto (fun n : ℕ => s - (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).sub hinv
  have hlim : Tendsto (fun n : ℕ => leftDyadicClamp n s) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => leftDyadicClamp_ge_sub (n := n) hs)
      (fun n => (leftDyadicClamp_lt (n := n) hs).le)
  exact tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => leftDyadicClamp_lt (n := n) hs⟩

private lemma rightDyadicClamp_tendsto (s : ℝ≥0) :
    Tendsto (fun n : ℕ => rightDyadicClamp n s) atTop (𝓝 s) := by
  have hpow_top : Tendsto (fun n : ℕ => (2 ^ n : ℝ≥0)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ≥0) < 2)
  have hinv : Tendsto (fun n : ℕ => (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow_top
  have hhigh : Tendsto (fun n : ℕ => s + (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).add hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhigh
    (fun n => rightDyadicClamp_ge n s) (fun n => (rightDyadicClamp_lt_add n s).le)

private lemma measurable_dyadicTime (n : ℕ) : Measurable (dyadicTime n) :=
  measurable_of_countable (dyadicTime n)

private lemma measurable_leftDyadicClamp (n : ℕ) : Measurable (leftDyadicClamp n) := by
  have hceil : Measurable fun s : ℝ≥0 => Nat.ceil ((2 ^ n : ℝ≥0) * s) :=
    Nat.measurable_ceil.comp (measurable_const.mul measurable_id)
  have hsub : Measurable fun s : ℝ≥0 => Nat.ceil ((2 ^ n : ℝ≥0) * s) - 1 :=
    (measurable_of_countable (fun k : ℕ => k - 1)).comp hceil
  exact (measurable_dyadicTime n).comp hsub

private lemma measurable_rightDyadicClamp (n : ℕ) : Measurable (rightDyadicClamp n) := by
  have hceil : Measurable fun s : ℝ≥0 => Nat.ceil ((2 ^ n : ℝ≥0) * s) :=
    Nat.measurable_ceil.comp (measurable_const.mul measurable_id)
  exact (measurable_dyadicTime n).comp hceil

private lemma aemeasurable_leftDyadic_comp {a : ℝ≥0 → ℝ} (ha_mono : Monotone a)
    (n : ℕ) (b : ℝ≥0 → ℝ) :
    AEStronglyMeasurable (fun s : ℝ≥0 => b (leftDyadicClamp n s)) (pathMeasure a) := by
  let I : ℕ → Set ℝ≥0 := fun k => Set.Ioc (dyadicTime n k) (dyadicTime n (k + 1))
  let FK : ℕ → ℝ≥0 → ℝ := fun K s => ∑ k ∈ Finset.range K,
    (I k).indicator (fun _ => b (dyadicTime n k)) s
  have hFK_meas : ∀ K, Measurable (FK K) := by
    intro K
    refine Finset.measurable_sum _ fun k _ => ?_
    exact measurable_const.indicator measurableSet_Ioc
  have hlim : ∀ᵐ s ∂pathMeasure a,
      Tendsto (fun K => FK K s) atTop (𝓝 (b (leftDyadicClamp n s))) := by
    refine (ae_iff).2 ?_
    have hset : {s : ℝ≥0 | ¬ Tendsto (fun K => FK K s) atTop
        (𝓝 (b (leftDyadicClamp n s)))} ⊆ {0} := by
      intro s hs
      by_contra hs0
      apply hs
      have hs_pos : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm hs0)
      let k : ℕ := Nat.ceil ((2 ^ n : ℝ≥0) * s) - 1
      have hleft : leftDyadicClamp n s = dyadicTime n k := rfl
      have hceil_pos : 0 < Nat.ceil ((2 ^ n : ℝ≥0) * s) :=
        Nat.ceil_pos.2 (mul_pos (by positivity) hs_pos)
      have hk_succ : k + 1 = Nat.ceil ((2 ^ n : ℝ≥0) * s) := by omega
      have hright : rightDyadicClamp n s = dyadicTime n (k + 1) := by
        unfold rightDyadicClamp
        rw [hk_succ]
      have hmem : s ∈ I k := by
        refine ⟨?_, ?_⟩
        · exact leftDyadicClamp_lt (n := n) hs_pos
        · rw [← hright]
          exact rightDyadicClamp_ge n s
      have hconst : ∀ᶠ K in atTop, FK K s = b (dyadicTime n k) := by
        refine eventually_atTop.2 ⟨k + 1, fun K hK => ?_⟩
        have hkK : k ∈ Finset.range K := Finset.mem_range.2 (by omega)
        have hsingle : FK K s = (I k).indicator (fun _ => b (dyadicTime n k)) s := by
          refine Finset.sum_eq_single k ?_ ?_
          · intro j _ hj
            have hnotmem : s ∉ I j := by
              intro hmemj
              have h1 : leftDyadicClamp n s = dyadicTime n j :=
                leftDyadicClamp_eq_of_mem_Ioc hmemj
              have h2 : leftDyadicClamp n s = dyadicTime n k := hleft
              have hjk : dyadicTime n j = dyadicTime n k := h1.symm.trans h2
              exact hj ((dyadicTime_strictMono n).injective hjk)
            simp [hnotmem]
          · intro hknot
            exact absurd hkK hknot
        rw [hsingle, Set.indicator_of_mem hmem]
      have hconst' : (fun K : ℕ => FK K s) =ᶠ[atTop] fun _ : ℕ => b (dyadicTime n k) := hconst
      exact (tendsto_congr' hconst').2 tendsto_const_nhds
    exact measure_mono_null hset (pathMeasure_singleton_zero ha_mono)
  exact (aemeasurable_of_tendsto_metrizable_ae' (fun K => (hFK_meas K).aemeasurable) hlim).aestronglyMeasurable

private lemma aemeasurable_rightDyadic_comp {a : ℝ≥0 → ℝ} (ha_mono : Monotone a)
    (n : ℕ) (b : ℝ≥0 → ℝ) :
    AEStronglyMeasurable (fun s : ℝ≥0 => b (rightDyadicClamp n s)) (pathMeasure a) := by
  let I : ℕ → Set ℝ≥0 := fun k => Set.Ioc (dyadicTime n k) (dyadicTime n (k + 1))
  let FK : ℕ → ℝ≥0 → ℝ := fun K s => ∑ k ∈ Finset.range K,
    (I k).indicator (fun _ => b (dyadicTime n (k + 1))) s
  have hFK_meas : ∀ K, Measurable (FK K) := by
    intro K
    refine Finset.measurable_sum _ fun k _ => ?_
    exact measurable_const.indicator measurableSet_Ioc
  have hlim : ∀ᵐ s ∂pathMeasure a,
      Tendsto (fun K => FK K s) atTop (𝓝 (b (rightDyadicClamp n s))) := by
    refine (ae_iff).2 ?_
    have hset : {s : ℝ≥0 | ¬ Tendsto (fun K => FK K s) atTop
        (𝓝 (b (rightDyadicClamp n s)))} ⊆ {0} := by
      intro s hs
      by_contra hs0
      apply hs
      have hs_pos : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm hs0)
      let k : ℕ := Nat.ceil ((2 ^ n : ℝ≥0) * s) - 1
      have hk_succ : k + 1 = Nat.ceil ((2 ^ n : ℝ≥0) * s) := by
        have hceil_pos : 0 < Nat.ceil ((2 ^ n : ℝ≥0) * s) :=
          Nat.ceil_pos.2 (mul_pos (by positivity) hs_pos)
        omega
      have hright : rightDyadicClamp n s = dyadicTime n (k + 1) := by
        unfold rightDyadicClamp
        rw [hk_succ]
      have hmem : s ∈ I k := by
        refine ⟨?_, ?_⟩
        · exact leftDyadicClamp_lt (n := n) hs_pos
        · rw [← hright]
          exact rightDyadicClamp_ge n s
      have hconst : ∀ᶠ K in atTop, FK K s = b (dyadicTime n (k + 1)) := by
        refine eventually_atTop.2 ⟨k + 1, fun K hK => ?_⟩
        have hkK : k ∈ Finset.range K := Finset.mem_range.2 (by omega)
        have hsingle : FK K s = (I k).indicator (fun _ => b (dyadicTime n (k + 1))) s := by
          refine Finset.sum_eq_single k ?_ ?_
          · intro j _ hj
            have hnotmem : s ∉ I j := by
              intro hmemj
              have h1 : rightDyadicClamp n s = dyadicTime n (j + 1) :=
                rightDyadicClamp_eq_of_mem_Ioc hmemj
              have h2 : rightDyadicClamp n s = dyadicTime n (k + 1) := hright
              have hjk : dyadicTime n (j + 1) = dyadicTime n (k + 1) := h1.symm.trans h2
              have hjeq : j + 1 = k + 1 := (dyadicTime_strictMono n).injective hjk
              exact hj (Nat.succ.inj hjeq)
            simp [hnotmem]
          · intro hknot
            exact absurd hkK hknot
        rw [hsingle, Set.indicator_of_mem hmem]
      rw [hright]
      have hconst' : (fun K : ℕ => FK K s) =ᶠ[atTop] fun _ : ℕ => b (dyadicTime n (k + 1)) := hconst
      exact (tendsto_congr' hconst').2 tendsto_const_nhds
    exact measure_mono_null hset (pathMeasure_singleton_zero ha_mono)
  exact (aemeasurable_of_tendsto_metrizable_ae' (fun K => (hFK_meas K).aemeasurable) hlim).aestronglyMeasurable

private lemma tendsto_setIntegral_Ioc_zero {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hμ0 : μ {0} = 0) {u : ℕ → ℝ≥0} (hu : Tendsto u atTop atTop)
    {F : ℝ≥0 → ℝ} (hF_meas : AEStronglyMeasurable F μ) {C : ℝ} (hC : 0 ≤ C)
    (hF_bdd : ∀ᵐ s ∂μ, ‖F s‖ ≤ C) :
    Tendsto (fun K : ℕ => ∫ s in Set.Ioc 0 (u K), F s ∂μ) atTop (𝓝 (∫ s, F s ∂μ)) := by
  let G : ℕ → ℝ≥0 → ℝ := fun K s => (Set.Ioc 0 (u K)).indicator F s
  have hG_meas : ∀ K, AEStronglyMeasurable (G K) μ :=
    fun K => hF_meas.indicator₀ measurableSet_Ioc.nullMeasurableSet
  have hG_bdd : ∀ K, ∀ᵐ s ∂μ, ‖G K s‖ ≤ C := by
    intro K
    filter_upwards [hF_bdd] with s hs
    by_cases hmem : s ∈ Set.Ioc 0 (u K)
    · simpa [G, Set.indicator_of_mem hmem] using hs
    · simp [G, Set.indicator_of_notMem hmem, hC]
  have hG_lim : ∀ᵐ s ∂μ, Tendsto (fun K => G K s) atTop (𝓝 (F s)) := by
    have hne : ∀ᵐ s ∂μ, s ≠ 0 := by
      refine (ae_iff (μ := μ) (p := fun s => s ≠ 0)).2 ?_
      have hset : {s : ℝ≥0 | ¬ s ≠ 0} = {0} := by
        ext s
        simp
      rw [hset]
      exact hμ0
    filter_upwards [hne] with s hs
    have hpos : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm hs)
    have hev : ∀ᶠ K in atTop, s ∈ Set.Ioc 0 (u K) := by
      filter_upwards [hu.eventually (eventually_ge_atTop s)] with K hK
      exact ⟨hpos, hK⟩
    have hEq : (fun _ : ℕ => F s) =ᶠ[atTop] fun K => G K s := by
      filter_upwards [hev] with K hK
      simp [G, Set.indicator_of_mem hK]
    exact tendsto_const_nhds.congr' hEq
  have hTend := tendsto_integral_of_dominated_convergence (F := G) (f := F)
    (fun _ : ℝ≥0 => C) hG_meas (integrable_const C) hG_bdd hG_lim
  refine hTend.congr (fun K => ?_)
  simpa [G] using (integral_indicator (μ := μ) (f := F) (s := Set.Ioc 0 (u K)) measurableSet_Ioc)

private lemma summable_dyadic_left_terms {a b : ℝ≥0 → ℝ} (ha_mono : Monotone a)
    {M C : ℝ} (ha_bdd : ∀ t, 0 ≤ a t ∧ a t ≤ M) (hC : 0 ≤ C)
    (hb_bdd : ∀ t, |b t| ≤ C) (n : ℕ) :
    Summable (fun k : ℕ => b (dyadicTime n k) *
      (a (dyadicTime n (k + 1)) - a (dyadicTime n k))) := by
  have habs : Summable (fun k : ℕ => |b (dyadicTime n k) *
      (a (dyadicTime n (k + 1)) - a (dyadicTime n k))|) := by
    refine summable_of_sum_range_le (fun k => abs_nonneg _) (c := C * (M - a 0)) ?_
    intro K
    have hincr (k : ℕ) : 0 ≤ a (dyadicTime n (k + 1)) - a (dyadicTime n k) :=
      sub_nonneg.2 (ha_mono (dyadicTime_mono n (Nat.le_succ k)))
    calc
      ∑ k ∈ Finset.range K, |b (dyadicTime n k) *
          (a (dyadicTime n (k + 1)) - a (dyadicTime n k))|
          ≤ ∑ k ∈ Finset.range K, C * (a (dyadicTime n (k + 1)) - a (dyadicTime n k)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (hincr k)]
            exact mul_le_mul_of_nonneg_right (hb_bdd _) (hincr k)
      _ = C * (a (dyadicTime n K) - a 0) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => a (dyadicTime n k)) K,
              dyadicTime_zero]
      _ ≤ C * (M - a 0) := by
            gcongr
            linarith [(ha_bdd (dyadicTime n K)).2]
  exact habs.of_abs

private lemma summable_dyadic_right_terms {a b : ℝ≥0 → ℝ} (ha_mono : Monotone a)
    {M C : ℝ} (ha_bdd : ∀ t, 0 ≤ a t ∧ a t ≤ M) (hC : 0 ≤ C)
    (hb_bdd : ∀ t, |b t| ≤ C) (n : ℕ) :
    Summable (fun k : ℕ => b (dyadicTime n (k + 1)) *
      (a (dyadicTime n (k + 1)) - a (dyadicTime n k))) := by
  have habs : Summable (fun k : ℕ => |b (dyadicTime n (k + 1)) *
      (a (dyadicTime n (k + 1)) - a (dyadicTime n k))|) := by
    refine summable_of_sum_range_le (fun k => abs_nonneg _) (c := C * (M - a 0)) ?_
    intro K
    have hincr (k : ℕ) : 0 ≤ a (dyadicTime n (k + 1)) - a (dyadicTime n k) :=
      sub_nonneg.2 (ha_mono (dyadicTime_mono n (Nat.le_succ k)))
    calc
      ∑ k ∈ Finset.range K, |b (dyadicTime n (k + 1)) *
          (a (dyadicTime n (k + 1)) - a (dyadicTime n k))|
          ≤ ∑ k ∈ Finset.range K, C * (a (dyadicTime n (k + 1)) - a (dyadicTime n k)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (hincr k)]
            exact mul_le_mul_of_nonneg_right (hb_bdd _) (hincr k)
      _ = C * (a (dyadicTime n K) - a 0) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => a (dyadicTime n k)) K,
              dyadicTime_zero]
      _ ≤ C * (M - a 0) := by
            gcongr
            linarith [(ha_bdd (dyadicTime n K)).2]
  exact habs.of_abs

private lemma dyadic_left_sum_eq_stieltjes_integral {a b : ℝ≥0 → ℝ}
    (ha_mono : Monotone a) (ha_rc : IsRightContinuous a)
    {M C : ℝ} (ha_bdd : ∀ t, 0 ≤ a t ∧ a t ≤ M) (hC : 0 ≤ C)
    (hb_bdd : ∀ t, |b t| ≤ C) (n : ℕ) :
    ∑' k : ℕ, b (dyadicTime n k) *
        (a (dyadicTime n (k + 1)) - a (dyadicTime n k)) =
      ∫ s, b (leftDyadicClamp n s) ∂pathMeasure a := by
  let F : ℝ≥0 → ℝ := fun s => b (leftDyadicClamp n s)
  have nodeFinitePathMeasure : IsFiniteMeasure (pathMeasure a) :=
    pathMeasure_isFiniteMeasure ha_mono ha_bdd
  have hF_meas : AEStronglyMeasurable F (pathMeasure a) :=
    aemeasurable_leftDyadic_comp ha_mono n b
  have hF_bdd : ∀ᵐ s ∂pathMeasure a, ‖F s‖ ≤ C := by
    filter_upwards with s
    rw [Real.norm_eq_abs]
    exact hb_bdd _
  have hF_int : Integrable F (pathMeasure a) := Integrable.of_bound hF_meas C hF_bdd
  have hpartial : ∀ K : ℕ,
      ∫ s in Set.Ioc 0 (dyadicTime n K), F s ∂pathMeasure a =
        ∑ k ∈ Finset.range K, b (dyadicTime n k) *
          (a (dyadicTime n (k + 1)) - a (dyadicTime n k)) := by
    intro K
    induction K with
    | zero => simp [dyadicTime_zero]
    | succ K ih =>
      have hdt_mono : dyadicTime n K ≤ dyadicTime n (K + 1) :=
        dyadicTime_mono n (Nat.le_succ K)
      have hunion : Set.Ioc 0 (dyadicTime n (K + 1)) =
          Set.Ioc 0 (dyadicTime n K) ∪
            Set.Ioc (dyadicTime n K) (dyadicTime n (K + 1)) := by
        ext s
        constructor
        · intro hs
          by_cases hle : s ≤ dyadicTime n K
          · exact Or.inl ⟨hs.1, hle⟩
          · exact Or.inr ⟨lt_of_not_ge hle, hs.2⟩
        · rintro (⟨h0, hle⟩ | ⟨hgt, hle⟩)
          · exact ⟨h0, hle.trans hdt_mono⟩
          · exact ⟨lt_of_le_of_lt (by positivity : (0 : ℝ≥0) ≤ dyadicTime n K) hgt, hle⟩
      have hdisj : Disjoint (Set.Ioc 0 (dyadicTime n K))
          (Set.Ioc (dyadicTime n K) (dyadicTime n (K + 1))) := by
        rw [Set.disjoint_left]
        intro s hs1 hs2
        exact not_lt_of_ge hs1.2 hs2.1
      have hright : (∫ s in Set.Ioc (dyadicTime n K) (dyadicTime n (K + 1)),
          F s ∂pathMeasure a) = b (dyadicTime n K) *
            (a (dyadicTime n (K + 1)) - a (dyadicTime n K)) := by
        have hconst : ∀ s ∈ Set.Ioc (dyadicTime n K) (dyadicTime n (K + 1)),
            F s = b (dyadicTime n K) := by
          intro s hs
          exact congrArg b (leftDyadicClamp_eq_of_mem_Ioc hs)
        rw [setIntegral_congr_fun measurableSet_Ioc hconst, setIntegral_const, smul_eq_mul,
          measureReal_def, pathMeasure_Ioc ha_mono ha_rc,
          ENNReal.toReal_ofReal
            (sub_nonneg.2 (ha_mono (dyadicTime_mono n (Nat.le_succ K))))]
        ring
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc hF_int.integrableOn
        hF_int.integrableOn, ih, Finset.sum_range_succ, hright]
  have hTendInt : Tendsto (fun K => ∫ s in Set.Ioc 0 (dyadicTime n K), F s ∂pathMeasure a)
      atTop (𝓝 (∫ s, F s ∂pathMeasure a)) :=
    tendsto_setIntegral_Ioc_zero (pathMeasure_singleton_zero ha_mono)
      (dyadicTime_tendsto_atTop n) hF_meas hC hF_bdd
  have hsum := summable_dyadic_left_terms ha_mono ha_bdd hC hb_bdd n
  have hTendSum : Tendsto (fun K => ∑ k ∈ Finset.range K, b (dyadicTime n k) *
      (a (dyadicTime n (k + 1)) - a (dyadicTime n k))) atTop
      (𝓝 (∑' k : ℕ, b (dyadicTime n k) *
        (a (dyadicTime n (k + 1)) - a (dyadicTime n k)))) :=
    hsum.hasSum.tendsto_sum_nat
  have hTendSum' : Tendsto (fun K => ∫ s in Set.Ioc 0 (dyadicTime n K), F s ∂pathMeasure a)
      atTop (𝓝 (∑' k : ℕ, b (dyadicTime n k) *
        (a (dyadicTime n (k + 1)) - a (dyadicTime n k)))) := by
    refine hTendSum.congr (fun K => ?_)
    exact (hpartial K).symm
  exact (tendsto_nhds_unique hTendInt hTendSum').symm

private lemma dyadic_right_sum_eq_stieltjes_integral {a b : ℝ≥0 → ℝ}
    (ha_mono : Monotone a) (ha_rc : IsRightContinuous a)
    {M C : ℝ} (ha_bdd : ∀ t, 0 ≤ a t ∧ a t ≤ M) (hC : 0 ≤ C)
    (hb_bdd : ∀ t, |b t| ≤ C) (n : ℕ) :
    ∑' k : ℕ, b (dyadicTime n (k + 1)) *
        (a (dyadicTime n (k + 1)) - a (dyadicTime n k)) =
      ∫ s, b (rightDyadicClamp n s) ∂pathMeasure a := by
  let F : ℝ≥0 → ℝ := fun s => b (rightDyadicClamp n s)
  have nodeFinitePathMeasure : IsFiniteMeasure (pathMeasure a) :=
    pathMeasure_isFiniteMeasure ha_mono ha_bdd
  have hF_meas : AEStronglyMeasurable F (pathMeasure a) :=
    aemeasurable_rightDyadic_comp ha_mono n b
  have hF_bdd : ∀ᵐ s ∂pathMeasure a, ‖F s‖ ≤ C := by
    filter_upwards with s
    rw [Real.norm_eq_abs]
    exact hb_bdd _
  have hF_int : Integrable F (pathMeasure a) := Integrable.of_bound hF_meas C hF_bdd
  have hpartial : ∀ K : ℕ,
      ∫ s in Set.Ioc 0 (dyadicTime n K), F s ∂pathMeasure a =
        ∑ k ∈ Finset.range K, b (dyadicTime n (k + 1)) *
          (a (dyadicTime n (k + 1)) - a (dyadicTime n k)) := by
    intro K
    induction K with
    | zero => simp [dyadicTime_zero]
    | succ K ih =>
      have hdt_mono : dyadicTime n K ≤ dyadicTime n (K + 1) :=
        dyadicTime_mono n (Nat.le_succ K)
      have hunion : Set.Ioc 0 (dyadicTime n (K + 1)) =
          Set.Ioc 0 (dyadicTime n K) ∪
            Set.Ioc (dyadicTime n K) (dyadicTime n (K + 1)) := by
        ext s
        constructor
        · intro hs
          by_cases hle : s ≤ dyadicTime n K
          · exact Or.inl ⟨hs.1, hle⟩
          · exact Or.inr ⟨lt_of_not_ge hle, hs.2⟩
        · rintro (⟨h0, hle⟩ | ⟨hgt, hle⟩)
          · exact ⟨h0, hle.trans hdt_mono⟩
          · exact ⟨lt_of_le_of_lt (by positivity : (0 : ℝ≥0) ≤ dyadicTime n K) hgt, hle⟩
      have hdisj : Disjoint (Set.Ioc 0 (dyadicTime n K))
          (Set.Ioc (dyadicTime n K) (dyadicTime n (K + 1))) := by
        rw [Set.disjoint_left]
        intro s hs1 hs2
        exact not_lt_of_ge hs1.2 hs2.1
      have hright : (∫ s in Set.Ioc (dyadicTime n K) (dyadicTime n (K + 1)),
          F s ∂pathMeasure a) = b (dyadicTime n (K + 1)) *
            (a (dyadicTime n (K + 1)) - a (dyadicTime n K)) := by
        have hconst : ∀ s ∈ Set.Ioc (dyadicTime n K) (dyadicTime n (K + 1)),
            F s = b (dyadicTime n (K + 1)) := by
          intro s hs
          exact congrArg b (rightDyadicClamp_eq_of_mem_Ioc hs)
        rw [setIntegral_congr_fun measurableSet_Ioc hconst, setIntegral_const, smul_eq_mul,
          measureReal_def, pathMeasure_Ioc ha_mono ha_rc,
          ENNReal.toReal_ofReal
            (sub_nonneg.2 (ha_mono (dyadicTime_mono n (Nat.le_succ K))))]
        ring
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc hF_int.integrableOn
        hF_int.integrableOn, ih, Finset.sum_range_succ, hright]
  have hTendInt : Tendsto (fun K => ∫ s in Set.Ioc 0 (dyadicTime n K), F s ∂pathMeasure a)
      atTop (𝓝 (∫ s, F s ∂pathMeasure a)) :=
    tendsto_setIntegral_Ioc_zero (pathMeasure_singleton_zero ha_mono)
      (dyadicTime_tendsto_atTop n) hF_meas hC hF_bdd
  have hsum := summable_dyadic_right_terms ha_mono ha_bdd hC hb_bdd n
  have hTendSum : Tendsto (fun K => ∑ k ∈ Finset.range K, b (dyadicTime n (k + 1)) *
      (a (dyadicTime n (k + 1)) - a (dyadicTime n k))) atTop
      (𝓝 (∑' k : ℕ, b (dyadicTime n (k + 1)) *
        (a (dyadicTime n (k + 1)) - a (dyadicTime n k)))) :=
    hsum.hasSum.tendsto_sum_nat
  have hTendSum' : Tendsto (fun K => ∫ s in Set.Ioc 0 (dyadicTime n K), F s ∂pathMeasure a)
      atTop (𝓝 (∑' k : ℕ, b (dyadicTime n (k + 1)) *
        (a (dyadicTime n (k + 1)) - a (dyadicTime n k)))) := by
    refine hTendSum.congr (fun K => ?_)
    exact (hpartial K).symm
  exact (tendsto_nhds_unique hTendInt hTendSum').symm

private lemma tendsto_left_stieltjes_integral {a b : ℝ≥0 → ℝ}
    (ha_mono : Monotone a)
    {M : ℝ} (ha_bdd : ∀ t, 0 ≤ a t ∧ a t ≤ M)
    (hb_cad : IsCadlag b) {C : ℝ} (hb_bdd : ∀ t, |b t| ≤ C) :
    Tendsto (fun n : ℕ => ∫ s, b (leftDyadicClamp n s) ∂pathMeasure a) atTop
      (𝓝 (∫ s, Function.leftLim b s ∂pathMeasure a)) := by
  have nodeFinitePathMeasure : IsFiniteMeasure (pathMeasure a) :=
    pathMeasure_isFiniteMeasure ha_mono ha_bdd
  have hmeas : ∀ n, AEStronglyMeasurable (fun s : ℝ≥0 => b (leftDyadicClamp n s))
      (pathMeasure a) := fun n => aemeasurable_leftDyadic_comp ha_mono n b
  have hbound : ∀ n, ∀ᵐ s ∂pathMeasure a, ‖b (leftDyadicClamp n s)‖ ≤ C := by
    intro n
    filter_upwards with s
    rw [Real.norm_eq_abs]
    exact hb_bdd _
  have hlim : ∀ᵐ s ∂pathMeasure a, Tendsto (fun n : ℕ => b (leftDyadicClamp n s))
      atTop (𝓝 (Function.leftLim b s)) := by
    refine Eventually.of_forall fun s => ?_
    by_cases hs0 : s = 0
    · subst s
      have hclamp : ∀ n, leftDyadicClamp n 0 = 0 := by
        intro n
        unfold leftDyadicClamp
        simp [dyadicTime_zero]
      have hleft0 : Function.leftLim b 0 = b 0 :=
        leftLim_eq_of_isBot (f := b) (a := 0) (fun b' => by positivity)
      rw [hleft0]
      have hEq : (fun _ : ℕ => b 0) =ᶠ[atTop] fun n => b (leftDyadicClamp n 0) := by
        filter_upwards with n
        rw [hclamp n]
      exact tendsto_const_nhds.congr' hEq
    · have hs : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm hs0)
      exact (hb_cad.tendsto_nhdsLT_leftLim s).comp (leftDyadicClamp_tendsto hs)
  exact tendsto_integral_of_dominated_convergence (F := fun n s => b (leftDyadicClamp n s))
    (f := fun s => Function.leftLim b s) (fun _ : ℝ≥0 => C) hmeas (integrable_const C) hbound hlim

private lemma tendsto_right_stieltjes_integral {a b : ℝ≥0 → ℝ}
    (ha_mono : Monotone a)
    {M : ℝ} (ha_bdd : ∀ t, 0 ≤ a t ∧ a t ≤ M)
    (hb_cad : IsCadlag b) {C : ℝ} (hb_bdd : ∀ t, |b t| ≤ C) :
    Tendsto (fun n : ℕ => ∫ s, b (rightDyadicClamp n s) ∂pathMeasure a) atTop
      (𝓝 (∫ s, b s ∂pathMeasure a)) := by
  have nodeFinitePathMeasure : IsFiniteMeasure (pathMeasure a) :=
    pathMeasure_isFiniteMeasure ha_mono ha_bdd
  have hmeas : ∀ n, AEStronglyMeasurable (fun s : ℝ≥0 => b (rightDyadicClamp n s))
      (pathMeasure a) := fun n => aemeasurable_rightDyadic_comp ha_mono n b
  have hbound : ∀ n, ∀ᵐ s ∂pathMeasure a, ‖b (rightDyadicClamp n s)‖ ≤ C := by
    intro n
    filter_upwards with s
    rw [Real.norm_eq_abs]
    exact hb_bdd _
  have hlim : ∀ᵐ s ∂pathMeasure a, Tendsto (fun n : ℕ => b (rightDyadicClamp n s))
      atTop (𝓝 (b s)) := by
    refine Eventually.of_forall fun s => ?_
    have hwithin : Tendsto (fun n : ℕ => rightDyadicClamp n s) atTop (𝓝[≥] s) :=
      tendsto_nhdsWithin_iff.2 ⟨rightDyadicClamp_tendsto s,
        Eventually.of_forall fun n => rightDyadicClamp_ge n s⟩
    have hrc_s : ContinuousWithinAt b (Set.Ici s) s :=
      continuousWithinAt_Ioi_iff_Ici.1 (hb_cad.isRightContinuous s)
    exact hrc_s.tendsto.comp hwithin
  exact tendsto_integral_of_dominated_convergence (F := fun n s => b (rightDyadicClamp n s))
    (f := fun s => b s) (fun _ : ℝ≥0 => C) hmeas (integrable_const C) hbound hlim

/-! ### Limits of bounded martingales along dyadic grids -/

private lemma iSup_dyadicFiltration_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} (n : ℕ) :
    (⨆ k : ℕ, (dyadicFiltration 𝓕 n) k) = ⨆ t : ℝ≥0, 𝓕 t := by
  refine le_antisymm ?_ ?_
  · exact iSup_le fun k => le_iSup (fun t : ℝ≥0 => 𝓕 t) (dyadicTime n k)
  · refine iSup_le fun t => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ((2 ^ n : ℝ≥0) * t)
    have htk : t ≤ dyadicTime n k := by
      unfold dyadicTime
      rw [le_div_iff₀ (by positivity)]
      have hk' : (2 ^ n : ℝ≥0) * t ≤ (k : ℝ≥0) := le_of_lt hk
      calc
        t * (2 ^ n : ℝ≥0) = (2 ^ n : ℝ≥0) * t := mul_comm _ _
        _ ≤ (k : ℝ≥0) := hk'
    exact (𝓕.mono htk).trans (le_iSup (fun k : ℕ => (dyadicFiltration 𝓕 n) k) k)

private lemma tendsto_along_dyadicGrid_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {η : Ω → ℝ} (hη : Integrable η P)
    (n : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => (P[η | 𝓕 (dyadicTime n k)]) ω) atTop
      (𝓝 ((P[η | ⨆ t, 𝓕 t]) ω)) := by
  have h := (tendsto_condExp_atTop (dyadicFiltration 𝓕 n) hη).1
  rwa [iSup_dyadicFiltration_eq n] at h

private lemma uniformIntegrable_of_ae_bounded {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} {f : ι → Ω → ℝ}
    (hmeas : ∀ i, AEStronglyMeasurable (f i) P)
    {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ i, |f i ω| ≤ C) :
    UniformIntegrable f 1 P := by
  have hbad : P {ω | ¬ ∀ i, |f i ω| ≤ C} = 0 := by
    rw [ae_iff] at hC
    exact hC
  let C' : ℝ≥0 := ⟨|C| + 1, by positivity⟩
  refine uniformIntegrable_of (by norm_num : (1 : ℝ≥0∞) ≤ 1) ENNReal.one_ne_top
    hmeas ?_
  intro ε hε
  refine ⟨C', fun i => ?_⟩
  let S : Set Ω := {ω | C' ≤ ‖f i ω‖₊}
  have hSsub : S ⊆ {ω | ¬ ∀ j, |f j ω| ≤ C} := by
    intro ω hmem hgood
    have h1 : C' ≤ ‖f i ω‖₊ := hmem
    have h2 : (C' : ℝ) ≤ |f i ω| := by
      have h3 : (C' : ℝ) ≤ (‖f i ω‖₊ : ℝ) := by exact_mod_cast h1
      rwa [coe_nnnorm, Real.norm_eq_abs] at h3
    have h3 : |f i ω| ≤ C := hgood i
    have hC' : (C' : ℝ) = |C| + 1 := rfl
    linarith [le_abs_self C]
  have hS_null : P S = 0 := measure_mono_null hSsub hbad
  have hzero_ae : S.indicator (f i) =ᵐ[P] 0 := by
    have hcompl : ∀ᵐ ω ∂P, ω ∉ S := by
      rw [ae_iff]
      simpa using hS_null
    filter_upwards [hcompl] with ω hω
    exact Set.indicator_of_notMem hω _
  have hzero : eLpNorm (S.indicator (f i)) 1 P = 0 := by
    rw [eLpNorm_congr_ae hzero_ae]
    simp
  exact hzero.le.trans hε.le

private lemma exists_limit_of_bounded_martingale {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {N : ℝ≥0 → Ω → ℝ}
    (hN : IsBoundedCadlagMartingale 𝓕 P N) :
    ∃ (Ninf : Ω → ℝ) (C : ℝ), Integrable Ninf P ∧
      (∀ t, N t =ᵐ[P] P[Ninf | 𝓕 t]) ∧
      (∀ n : ℕ, ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => N (dyadicTime n k) ω) atTop (𝓝 (Ninf ω))) ∧
      (∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ C) ∧
      (∀ᵐ ω ∂P, |Ninf ω| ≤ C) := by
  obtain ⟨C, hC⟩ := hN.bounded
  have hN_meas : ∀ t, AEStronglyMeasurable (N t) P := fun t =>
    ((hN.martingale.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
  have hN_UI : UniformIntegrable N 1 P :=
    uniformIntegrable_of_ae_bounded hN_meas hC
  have hTF := martingale_uniformIntegrable_tfae hN.martingale
  obtain ⟨η, hη_int, hN_ver⟩ := (hTF.1.out 1 2).mp hN_UI
  let Ninf : Ω → ℝ := P[η | ⨆ t, 𝓕 t]
  have hNinf_int : Integrable Ninf P := integrable_condExp
  have hN_ver' : ∀ t, N t =ᵐ[P] P[Ninf | 𝓕 t] := by
    intro t
    have hsup_le : (⨆ s : ℝ≥0, 𝓕 s) ≤ m := iSup_le fun s => 𝓕.le s
    have htower : P[Ninf | 𝓕 t] =ᵐ[P] P[η | 𝓕 t] :=
      condExp_condExp_of_le (le_iSup (fun s : ℝ≥0 => 𝓕 s) t) hsup_le
    exact (hN_ver t).trans htower.symm
  have hNlim : ∀ n : ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun k : ℕ => N (dyadicTime n k) ω) atTop (𝓝 (Ninf ω)) := by
    intro n
    filter_upwards [tendsto_along_dyadicGrid_ae hη_int n,
      ae_all_iff.2 (fun k => hN_ver (dyadicTime n k))] with ω hcond hNk
    have hfun : (fun k : ℕ => N (dyadicTime n k) ω) =
        fun k => (P[η | 𝓕 (dyadicTime n k)]) ω := by
      funext k
      exact hNk k
    rw [hfun]
    exact hcond
  have hNinf_bdd : ∀ᵐ ω ∂P, |Ninf ω| ≤ C := by
    filter_upwards [hNlim 0, hC] with ω hlim hCω
    have habs_lim : Tendsto (fun k : ℕ => |N (dyadicTime 0 k) ω|) atTop (𝓝 |Ninf ω|) :=
      hlim.abs
    exact le_of_tendsto habs_lim (Eventually.of_forall fun k => hCω (dyadicTime 0 k))
  exact ⟨Ninf, C, hNinf_int, hN_ver', hNlim, hC, hNinf_bdd⟩

/-! ### The terminal value of an increasing process as a real function -/

private noncomputable def processLimit {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  (terminalValue A ω).toReal

private lemma terminalValue_eq_iSup_nat {Ω : Type*} {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t => A t ω) (ω : Ω) :
    terminalValue A ω = ⨆ n : ℕ, ENNReal.ofReal (A (n : ℝ≥0) ω) := by
  unfold terminalValue
  refine le_antisymm ?_ ?_
  · refine iSup_le fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (hmono ω hn.le))
  · refine iSup_le fun n => ?_
    exact le_iSup_of_le (n : ℝ≥0) le_rfl

private lemma measurable_terminalValue {Ω : Type*} {m : MeasurableSpace Ω}
    {A : ℝ≥0 → Ω → ℝ} (hmono : ∀ ω, Monotone fun t => A t ω) (hmeas : ∀ t, Measurable (A t)) :
    Measurable (terminalValue A) := by
  have hEq : terminalValue A = fun ω => ⨆ n : ℕ, ENNReal.ofReal (A (n : ℝ≥0) ω) := by
    funext ω
    exact terminalValue_eq_iSup_nat hmono ω
  rw [hEq]
  exact Measurable.iSup fun n => (hmeas n).ennreal_ofReal

private lemma processLimit_eq_iSup_nat {Ω : Type*} {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t => A t ω) (hnonneg : ∀ t ω, 0 ≤ A t ω) (ω : Ω) :
    processLimit A ω = ⨆ n : ℕ, A (n : ℝ≥0) ω := by
  unfold processLimit
  rw [terminalValue_eq_iSup_nat hmono ω, ENNReal.toReal_iSup (fun n => ENNReal.ofReal_ne_top)]
  exact iSup_congr fun n => ENNReal.toReal_ofReal (hnonneg (n : ℝ≥0) ω)

private lemma measurable_processLimit {Ω : Type*} {m : MeasurableSpace Ω}
    {A : ℝ≥0 → Ω → ℝ} (hmono : ∀ ω, Monotone fun t => A t ω) (hnonneg : ∀ t ω, 0 ≤ A t ω)
    (hmeas : ∀ t, Measurable (A t)) : Measurable (processLimit A) := by
  have hEq : processLimit A = fun ω => ⨆ n : ℕ, A (n : ℝ≥0) ω := by
    funext ω
    exact processLimit_eq_iSup_nat hmono hnonneg ω
  rw [hEq]
  exact Measurable.iSup fun n => hmeas n

private lemma terminalValue_lt_top_ae_of_hasIntegrableLimit {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t => A t ω) (hmeas : ∀ t, Measurable (A t))
    (hint : HasIntegrableLimit P A) :
    ∀ᵐ ω ∂P, terminalValue A ω < ⊤ :=
  ae_lt_top (measurable_terminalValue hmono hmeas) hint.ne

private lemma le_processLimit_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {A : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hfin : ∀ᵐ ω ∂P, terminalValue A ω < ⊤) :
    ∀ᵐ ω ∂P, A t ω ≤ processLimit A ω := by
  filter_upwards [hfin] with ω hω
  have ht : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
    le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
  exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 ht

private lemma processLimit_nonneg {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} (ω : Ω) :
    0 ≤ processLimit A ω :=
  ENNReal.toReal_nonneg

private lemma integrable_processLimit_of_hasIntegrableLimit {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t => A t ω) (hnonneg : ∀ t ω, 0 ≤ A t ω)
    (hmeas : ∀ t, Measurable (A t)) (hint : HasIntegrableLimit P A) :
    Integrable (processLimit A) P := by
  have hfin := terminalValue_lt_top_ae_of_hasIntegrableLimit hmono hmeas hint
  have hEq : (fun ω => ENNReal.ofReal (processLimit A ω)) =ᵐ[P] terminalValue A := by
    filter_upwards [hfin] with ω hω
    unfold processLimit
    exact ENNReal.ofReal_toReal hω.ne
  have hne : (∫⁻ ω, ENNReal.ofReal (processLimit A ω) ∂P) ≠ ⊤ := by
    rw [lintegral_congr_ae hEq]
    exact hint.ne
  have hmeasL : Measurable (processLimit A) :=
    measurable_processLimit hmono hnonneg hmeas
  exact (lintegral_ofReal_ne_top_iff_integrable hmeasL.aestronglyMeasurable
    (Eventually.of_forall fun ω => processLimit_nonneg ω)).1 hne

private lemma tendsto_processLimit_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hfin : ∀ᵐ ω ∂P, terminalValue A ω < ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => A t ω) atTop (𝓝 (processLimit A ω)) := by
  filter_upwards [hfin] with ω hfinω
  have hmono : Monotone fun t : ℝ≥0 => A t ω := hA.mono ω
  have hnonneg : ∀ t, 0 ≤ A t ω := fun t => by
    have h : A 0 ω ≤ A t ω := hA.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA.zero ω] at h
  have hbound : BddAbove (Set.range fun t : ℝ≥0 => A t ω) := by
    refine ⟨processLimit A ω, ?_⟩
    rintro y ⟨t, rfl⟩
    have ht : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
    exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
  have hlim_sSup : Tendsto (fun t : ℝ≥0 => A t ω) atTop
      (𝓝 (sSup (Set.range fun t : ℝ≥0 => A t ω))) :=
    tendsto_atTop_ciSup hmono hbound
  have hEnnTend : Tendsto (fun n : ℕ => ENNReal.ofReal (A (n : ℝ≥0) ω)) atTop
      (𝓝 (terminalValue A ω)) := by
    rw [terminalValue_eq_iSup_nat hA.mono ω]
    exact tendsto_atTop_iSup (fun i j hij => ENNReal.ofReal_le_ofReal (hmono (Nat.cast_le.2 hij)))
  have hNlim : Tendsto (fun n : ℕ => A (n : ℝ≥0) ω) atTop (𝓝 (processLimit A ω)) := by
    have hcont := (ENNReal.continuousAt_toReal hfinω.ne).tendsto.comp hEnnTend
    have hcont' : Tendsto (fun n : ℕ => (ENNReal.ofReal (A (n : ℝ≥0) ω)).toReal)
        atTop (𝓝 (terminalValue A ω).toReal) := hcont
    have hEq : (fun n : ℕ => (ENNReal.ofReal (A (n : ℝ≥0) ω)).toReal) =
        fun n : ℕ => A (n : ℝ≥0) ω := by
      funext n
      exact ENNReal.toReal_ofReal (hnonneg n)
    rw [hEq] at hcont'
    exact hcont' 
  have hlim_n : Tendsto (fun n : ℕ => A (n : ℝ≥0) ω) atTop
      (𝓝 (sSup (Set.range fun t : ℝ≥0 => A t ω))) :=
    hlim_sSup.comp tendsto_natCast_atTop_atTop
  have hsup_eq : sSup (Set.range fun t : ℝ≥0 => A t ω) = processLimit A ω :=
    tendsto_nhds_unique hlim_n hNlim
  rwa [hsup_eq] at hlim_sSup

private lemma integrable_mul_of_bdd_norm {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg_meas : AEStronglyMeasurable g P)
    {C : ℝ} (hC : ∀ᵐ ω ∂P, ‖g ω‖ ≤ C) :
    Integrable (fun ω => f ω * g ω) P :=
  hf.mul_bdd (c := C) hg_meas hC

private lemma expectation_Ninf_mul_processLimit {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    (hD : IsClassD 𝓕 P X) {ξ α : Ω → ℝ} (hξ : Integrable ξ P) (hα : Integrable α P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω)))
    {M : ℝ≥0 → Ω → ℝ}
    (hM_ver : ∀ t, M t =ᵐ[P] P[ξ - α | 𝓕 t])
    {A' : ℝ≥0 → Ω → ℝ} (hA'_inc : IsIncreasingProcess 𝓕 A')
    (hA'_limit : HasIntegrableLimit P A')
    (hA'_indist : Indistinguishable P (fun t ω => X t ω - M t ω) A')
    {Ninf : Ω → ℝ} (hNinf_int : Integrable Ninf P)
    {C : ℝ} (hC : 0 ≤ C) (hNinf_bdd : ∀ᵐ ω ∂P, |Ninf ω| ≤ C)
    {N : ℝ≥0 → Ω → ℝ} (hN_int : ∀ t, Integrable (N t) P)
    (hN_ver : ∀ t, N t =ᵐ[P] P[Ninf | 𝓕 t])
    (hNbdd : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ C)
    (hNlim : ∀ n : ℕ, ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => N (dyadicTime n k) ω) atTop (𝓝 (Ninf ω))) :
    (∫ ω, Ninf ω * processLimit A' ω ∂P) = (∫ ω, Ninf ω * α ω ∂P) := by
  have hA'_meas : ∀ t, Measurable (A' t) := fun t =>
    (hA'_inc.adapted t).mono (𝓕.le t) le_rfl
  have hA'_nonneg : ∀ t ω, 0 ≤ A' t ω := fun t ω => by
    have h : A' 0 ω ≤ A' t ω := hA'_inc.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA'_inc.zero ω] at h
  have hAfin : ∀ᵐ ω ∂P, terminalValue A' ω < ⊤ :=
    terminalValue_lt_top_ae_of_hasIntegrableLimit hA'_inc.mono hA'_meas hA'_limit
  have hAinf_int : Integrable (processLimit A') P :=
    integrable_processLimit_of_hasIntegrableLimit hA'_inc.mono hA'_nonneg hA'_meas hA'_limit
  have hAle : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, A' t ω ≤ processLimit A' ω :=
    fun t => le_processLimit_ae hAfin
  have hAtend : ∀ n : ℕ, ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => A' (dyadicTime n k) ω)
      atTop (𝓝 (processLimit A' ω)) := by
    intro n
    filter_upwards [tendsto_processLimit_ae hA'_inc hAfin] with ω hω
    exact hω.comp (dyadicTime_tendsto_atTop n)
  have hNinf_norm : ∀ᵐ ω ∂P, ‖Ninf ω‖ ≤ C := by
    filter_upwards [hNinf_bdd] with ω hω
    rwa [Real.norm_eq_abs]
  let n : ℕ := 0
  have hA'_decomp : ∀ k : ℕ, A' (dyadicTime n k) =ᵐ[P]
      fun ω => gridAn 𝓕 P X n k ω + P[α - gridAInf 𝓕 P X n | 𝓕 (dyadicTime n k)] ω := by
    intro k
    have h1 := dyadic_sub_gridAn_eq_condExp hX hXUI hD hξ hα hlim hM_ver n k
    have hAeq : A' (dyadicTime n k) =ᵐ[P]
        fun ω => X (dyadicTime n k) ω - M (dyadicTime n k) ω := by
      filter_upwards [hA'_indist] with ω hω
      exact (hω (dyadicTime n k)).symm
    have h2 : (fun ω => X (dyadicTime n k) ω - M (dyadicTime n k) ω) =ᵐ[P]
        fun ω => gridAn 𝓕 P X n k ω +
          P[α - gridAInf 𝓕 P X n | 𝓕 (dyadicTime n k)] ω := by
      filter_upwards [h1] with ω hω
      linarith
    exact hAeq.trans h2
  have hAInf_int : Integrable (gridAInf 𝓕 P X n) P :=
    (gridAInf_integrable_and_integral hX hXUI hξ hlim n).1
  have hη_int : Integrable (α - gridAInf 𝓕 P X n) P := hα.sub hAInf_int
  have hgrid_decomp : ∀ k : ℕ,
      (∫ ω, Ninf ω * A' (dyadicTime n k) ω ∂P) =
        (∫ ω, Ninf ω * gridAn 𝓕 P X n k ω ∂P) +
        ∫ ω, (α ω - gridAInf 𝓕 P X n ω) * N (dyadicTime n k) ω ∂P := by
    intro k
    have hInt1 : Integrable (fun ω => Ninf ω * gridAn 𝓕 P X n k ω) P :=
      (integrable_mul_of_bdd_norm (gridAn_integrable hX n k)
        hNinf_int.aestronglyMeasurable hNinf_norm).congr
        (Eventually.of_forall fun ω => by ring)
    have hInt2 : Integrable (fun ω => Ninf ω *
        P[α - gridAInf 𝓕 P X n | 𝓕 (dyadicTime n k)] ω) P :=
      (integrable_mul_of_bdd_norm
        (integrable_condExp (f := α - gridAInf 𝓕 P X n) (m := 𝓕 (dyadicTime n k)))
        hNinf_int.aestronglyMeasurable hNinf_norm).congr
        (Eventually.of_forall fun ω => by ring)
    have hInt12 : (∫ ω, Ninf ω * A' (dyadicTime n k) ω ∂P) =
        (∫ ω, Ninf ω * gridAn 𝓕 P X n k ω ∂P) +
        ∫ ω, Ninf ω * P[α - gridAInf 𝓕 P X n | 𝓕 (dyadicTime n k)] ω ∂P := by
      have hprod : (fun ω => Ninf ω * A' (dyadicTime n k) ω) =ᵐ[P]
          fun ω => Ninf ω * gridAn 𝓕 P X n k ω +
            Ninf ω * P[α - gridAInf 𝓕 P X n | 𝓕 (dyadicTime n k)] ω := by
        filter_upwards [hA'_decomp k] with ω hω
        rw [hω]
        ring
      rw [integral_congr_ae hprod, integral_add hInt1 hInt2]
    have hcond := integral_condExp_mul (𝓕.le (dyadicTime n k)) hη_int hNinf_int hNinf_bdd
    have hcond' : (∫ ω, Ninf ω * P[α - gridAInf 𝓕 P X n | 𝓕 (dyadicTime n k)] ω ∂P) =
        ∫ ω, (α ω - gridAInf 𝓕 P X n ω) * N (dyadicTime n k) ω ∂P := by
      have hcomm : (∫ ω, Ninf ω * P[α - gridAInf 𝓕 P X n | 𝓕 (dyadicTime n k)] ω ∂P) =
          ∫ ω, P[α - gridAInf 𝓕 P X n | 𝓕 (dyadicTime n k)] ω * Ninf ω ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        ring
      have hNver : P[Ninf | 𝓕 (dyadicTime n k)] =ᵐ[P] N (dyadicTime n k) :=
        (hN_ver (dyadicTime n k)).symm
      rw [hcomm, hcond]
      refine integral_congr_ae ?_
      filter_upwards [hNver] with ω hω
      rw [hω]
      simp only [Pi.sub_apply]
    rw [hInt12, hcond']
  have hLHS_tend : Tendsto (fun k : ℕ => ∫ ω, Ninf ω * A' (dyadicTime n k) ω ∂P)
      atTop (𝓝 (∫ ω, Ninf ω * processLimit A' ω ∂P)) := by
    have hmeas : ∀ k, AEStronglyMeasurable (fun ω => Ninf ω * A' (dyadicTime n k) ω) P :=
      fun k => hNinf_int.aestronglyMeasurable.mul (hA'_meas _).aestronglyMeasurable
    have hbound : ∀ k, ∀ᵐ ω ∂P, ‖Ninf ω * A' (dyadicTime n k) ω‖ ≤ C * processLimit A' ω := by
      intro k
      filter_upwards [hNinf_bdd, hAle (dyadicTime n k), hAfin] with ω hN hAleω hfinω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA'_nonneg _ ω)]
      exact mul_le_mul hN hAleω (hA'_nonneg _ ω) hC
    have hbound_int : Integrable (fun ω => C * processLimit A' ω) P := hAinf_int.const_mul C
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => Ninf ω * A' (dyadicTime n k) ω) atTop
        (𝓝 (Ninf ω * processLimit A' ω)) := by
      filter_upwards [hAtend n] with ω hω
      exact tendsto_const_nhds.mul hω
    exact tendsto_integral_of_dominated_convergence (F := fun k ω =>
      Ninf ω * A' (dyadicTime n k) ω) (f := fun ω => Ninf ω * processLimit A' ω)
      (fun ω => C * processLimit A' ω) hmeas hbound_int hbound hlim
  have hRHS1_tend : Tendsto (fun k : ℕ => ∫ ω, Ninf ω * gridAn 𝓕 P X n k ω ∂P)
      atTop (𝓝 (∫ ω, Ninf ω * gridAInf 𝓕 P X n ω ∂P)) := by
    have hmeas : ∀ k, AEStronglyMeasurable (fun ω => Ninf ω * gridAn 𝓕 P X n k ω) P :=
      fun k => hNinf_int.aestronglyMeasurable.mul (gridAn_measurable 𝓕 X n k).aestronglyMeasurable
    have hbound : ∀ k, ∀ᵐ ω ∂P, ‖Ninf ω * gridAn 𝓕 P X n k ω‖ ≤ C * gridAInf 𝓕 P X n ω := by
      intro k
      filter_upwards [hNinf_bdd, gridAn_le_gridAInf_ae hX hXUI hξ hlim n, gridAn_nonneg hX n]
        with ω hN hle hnn
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn k)]
      exact mul_le_mul hN (hle k) (hnn k) hC
    have hbound_int : Integrable (fun ω => C * gridAInf 𝓕 P X n ω) P := hAInf_int.const_mul C
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => Ninf ω * gridAn 𝓕 P X n k ω) atTop
        (𝓝 (Ninf ω * gridAInf 𝓕 P X n ω)) := by
      filter_upwards [(gridAn_gridAInf_lim hX hXUI hξ hlim n).2] with ω hω
      exact tendsto_const_nhds.mul hω
    exact tendsto_integral_of_dominated_convergence (F := fun k ω => Ninf ω * gridAn 𝓕 P X n k ω)
      (f := fun ω => Ninf ω * gridAInf 𝓕 P X n ω)
      (fun ω => C * gridAInf 𝓕 P X n ω) hmeas hbound_int hbound hlim
  have hRHS2_tend : Tendsto (fun k : ℕ =>
      ∫ ω, (α ω - gridAInf 𝓕 P X n ω) * N (dyadicTime n k) ω ∂P)
      atTop (𝓝 (∫ ω, (α ω - gridAInf 𝓕 P X n ω) * Ninf ω ∂P)) := by
    have hmeas : ∀ k, AEStronglyMeasurable
        (fun ω => (α ω - gridAInf 𝓕 P X n ω) * N (dyadicTime n k) ω) P :=
      fun k => hη_int.aestronglyMeasurable.mul (hN_int _).aestronglyMeasurable
    have hbound : ∀ k, ∀ᵐ ω ∂P,
        ‖(α ω - gridAInf 𝓕 P X n ω) * N (dyadicTime n k) ω‖ ≤
          C * |α ω - gridAInf 𝓕 P X n ω| := by
      intro k
      filter_upwards [hNbdd] with ω hN
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |N (dyadicTime n k) ω| ≤ C := hN (dyadicTime n k)
      have h2 : |α ω - gridAInf 𝓕 P X n ω| * |N (dyadicTime n k) ω| ≤
          |α ω - gridAInf 𝓕 P X n ω| * C :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      calc
        |α ω - gridAInf 𝓕 P X n ω| * |N (dyadicTime n k) ω|
            ≤ |α ω - gridAInf 𝓕 P X n ω| * C := h2
        _ = C * |α ω - gridAInf 𝓕 P X n ω| := mul_comm _ _
    have hbound_int : Integrable (fun ω => C * |α ω - gridAInf 𝓕 P X n ω|) P :=
      hη_int.abs.const_mul C
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ =>
        (α ω - gridAInf 𝓕 P X n ω) * N (dyadicTime n k) ω) atTop
        (𝓝 ((α ω - gridAInf 𝓕 P X n ω) * Ninf ω)) := by
      filter_upwards [hNlim n] with ω hω
      exact tendsto_const_nhds.mul hω
    exact tendsto_integral_of_dominated_convergence (F := fun k ω =>
      (α ω - gridAInf 𝓕 P X n ω) * N (dyadicTime n k) ω)
      (f := fun ω => (α ω - gridAInf 𝓕 P X n ω) * Ninf ω)
      (fun ω => C * |α ω - gridAInf 𝓕 P X n ω|) hmeas hbound_int hbound hlim
  have hsum_tend : Tendsto (fun k : ℕ =>
      (∫ ω, Ninf ω * gridAn 𝓕 P X n k ω ∂P) +
        ∫ ω, (α ω - gridAInf 𝓕 P X n ω) * N (dyadicTime n k) ω ∂P)
      atTop (𝓝 ((∫ ω, Ninf ω * gridAInf 𝓕 P X n ω ∂P) +
        ∫ ω, (α ω - gridAInf 𝓕 P X n ω) * Ninf ω ∂P)) :=
    hRHS1_tend.add hRHS2_tend
  have hLHS_tend' : Tendsto (fun k : ℕ =>
      (∫ ω, Ninf ω * gridAn 𝓕 P X n k ω ∂P) +
        ∫ ω, (α ω - gridAInf 𝓕 P X n ω) * N (dyadicTime n k) ω ∂P)
      atTop (𝓝 (∫ ω, Ninf ω * processLimit A' ω ∂P)) := by
    exact hLHS_tend.congr (fun k => hgrid_decomp k)
  have hEq : (∫ ω, Ninf ω * processLimit A' ω ∂P) =
      (∫ ω, Ninf ω * gridAInf 𝓕 P X n ω ∂P) +
        ∫ ω, (α ω - gridAInf 𝓕 P X n ω) * Ninf ω ∂P :=
    tendsto_nhds_unique hLHS_tend' hsum_tend
  rw [hEq]
  have hInt_grid : Integrable (fun ω => Ninf ω * gridAInf 𝓕 P X n ω) P :=
    (integrable_mul_of_bdd_norm hAInf_int hNinf_int.aestronglyMeasurable hNinf_norm).congr
      (Eventually.of_forall fun ω => by ring)
  have hInt_diff : Integrable (fun ω => Ninf ω * (α ω - gridAInf 𝓕 P X n ω)) P :=
    (integrable_mul_of_bdd_norm hη_int hNinf_int.aestronglyMeasurable hNinf_norm).congr
      (Eventually.of_forall fun ω => by
        simp only [Pi.sub_apply]
        ring)
  have hInt_diff' : Integrable (fun ω => (α ω - gridAInf 𝓕 P X n ω) * Ninf ω) P :=
    hInt_diff.congr (Eventually.of_forall fun ω => by ring)
  have hlin : (∫ ω, Ninf ω * gridAInf 𝓕 P X n ω ∂P) +
      (∫ ω, (α ω - gridAInf 𝓕 P X n ω) * Ninf ω ∂P) =
      ∫ ω, Ninf ω * α ω ∂P := by
    rw [← integral_add hInt_grid hInt_diff']
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    ring
  exact hlin

private lemma integral_condExp_mul_of_stronglyMeasurable {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    {f g : Ω → ℝ} (hf : Integrable f P) {Cf : ℝ} (hCf : ∀ᵐ ω ∂P, |f ω| ≤ Cf)
    (hg : Integrable g P) (hg_meas : StronglyMeasurable[m'] g) :
    ∫ ω, P[f | m'] ω * g ω ∂P = ∫ ω, f ω * g ω ∂P := by
  have hf_norm : ∀ᵐ ω ∂P, ‖f ω‖ ≤ Cf := by
    filter_upwards [hCf] with ω hω
    rwa [Real.norm_eq_abs]
  have hfg_int : Integrable (fun ω => f ω * g ω) P :=
    (hg.mul_bdd (c := Cf) hf.aestronglyMeasurable hf_norm).congr
      (Eventually.of_forall fun ω => by ring)
  have hmul : P[f * g | m'] =ᵐ[P] fun ω => P[f | m'] ω * g ω :=
    condExp_mul_of_stronglyMeasurable_right (f := f) (g := g) hg_meas hfg_int hf
  have hint : (∫ ω, P[f * g | m'] ω ∂P) = ∫ ω, f ω * g ω ∂P :=
    integral_condExp (f := f * g) hm
  rw [← hint]
  exact (integral_congr_ae hmul).symm

private lemma integral_mul_condExp_of_stronglyMeasurable {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    {f g : Ω → ℝ} {Cf : ℝ} (hCf : ∀ᵐ ω ∂P, |f ω| ≤ Cf)
    (hf_meas : StronglyMeasurable[m'] f) (hf : Integrable f P) (hg : Integrable g P) :
    ∫ ω, f ω * P[g | m'] ω ∂P = ∫ ω, f ω * g ω ∂P := by
  have hf_norm : ∀ᵐ ω ∂P, ‖f ω‖ ≤ Cf := by
    filter_upwards [hCf] with ω hω
    rwa [Real.norm_eq_abs]
  have hfg_int : Integrable (fun ω => f ω * g ω) P :=
    (hg.mul_bdd (c := Cf) hf.aestronglyMeasurable hf_norm).congr
      (Eventually.of_forall fun ω => by ring)
  have hmul : P[f * g | m'] =ᵐ[P] fun ω => f ω * P[g | m'] ω :=
    condExp_mul_of_stronglyMeasurable_left (f := f) (g := g) hf_meas hfg_int hg
  have hint : (∫ ω, P[f * g | m'] ω ∂P) = ∫ ω, f ω * g ω ∂P :=
    integral_condExp (f := f * g) hm
  rw [← hint]
  exact (integral_congr_ae hmul).symm

private lemma increasingProcess_dyadic_hasSum {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (hAtend : ∀ n : ℕ, ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => A (dyadicTime n k) ω) atTop
      (𝓝 (processLimit A ω))) (n : ℕ) :
    ∀ᵐ ω ∂P, HasSum (fun k : ℕ => A (dyadicTime n (k + 1)) ω - A (dyadicTime n k) ω)
      (processLimit A ω) := by
  filter_upwards [hAtend n] with ω hω
  have hnonneg : ∀ k : ℕ, 0 ≤ A (dyadicTime n (k + 1)) ω - A (dyadicTime n k) ω :=
    fun k => sub_nonneg.2 (hA.mono ω (dyadicTime_mono n (Nat.le_succ k)))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg (processLimit A ω)]
  have hEq : ∀ K : ℕ, ∑ k ∈ Finset.range K,
      (A (dyadicTime n (k + 1)) ω - A (dyadicTime n k) ω) = A (dyadicTime n K) ω := by
    intro K
    rw [Finset.sum_range_sub (fun k => A (dyadicTime n k) ω) K, dyadicTime_zero, hA.zero ω,
      sub_zero]
  exact hω.congr (fun K => (hEq K).symm)

private lemma gridAn_dyadic_hasSum {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω))) (n : ℕ) :
    ∀ᵐ ω ∂P, HasSum (fun k : ℕ => gridAn 𝓕 P X n (k + 1) ω - gridAn 𝓕 P X n k ω)
      (gridAInf 𝓕 P X n ω) := by
  filter_upwards [gridAn_monotone hX n, (gridAn_gridAInf_lim hX hXUI hξ hlim n).2] with ω hmono htend
  have hnonneg : ∀ k : ℕ, 0 ≤ gridAn 𝓕 P X n (k + 1) ω - gridAn 𝓕 P X n k ω :=
    fun k => sub_nonneg.2 (hmono (Nat.le_succ k))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg (gridAInf 𝓕 P X n ω)]
  have hEq : ∀ K : ℕ, ∑ k ∈ Finset.range K,
      (gridAn 𝓕 P X n (k + 1) ω - gridAn 𝓕 P X n k ω) = gridAn 𝓕 P X n K ω := by
    intro K
    rw [Finset.sum_range_sub (fun k => gridAn 𝓕 P X n k ω) K, gridAn_zero]
    simp
  exact htend.congr (fun K => (hEq K).symm)

private lemma hasSum_integral_mul_of_hasSum {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {L G : Ω → ℝ} {C : ℝ}
    (hf_nonneg : ∀ k : ℕ, ∀ᵐ ω ∂P, 0 ≤ f k ω)
    (hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f k) P)
    (hG_meas : AEStronglyMeasurable G P) (hG_bdd : ∀ᵐ ω ∂P, |G ω| ≤ C)
    (hasSum_f : ∀ᵐ ω ∂P, HasSum (fun k => f k ω) (L ω)) (hL_int : Integrable L P) :
    HasSum (fun k : ℕ => ∫ ω, G ω * f k ω ∂P) (∫ ω, G ω * L ω ∂P) := by
  have hF_meas : ∀ k, AEStronglyMeasurable (fun ω => G ω * f k ω) P :=
    fun k => hG_meas.mul (hf_meas k)
  have h_bound : ∀ k, ∀ᵐ ω ∂P, ‖G ω * f k ω‖ ≤ C * f k ω := by
    intro k
    filter_upwards [hG_bdd, hf_nonneg k] with ω hGω hfk
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfk]
    exact mul_le_mul_of_nonneg_right hGω hfk
  have hsum_bound : ∀ᵐ ω ∂P, Summable fun k => C * f k ω := by
    filter_upwards [hasSum_f] with ω hω
    exact (hω.mul_left C).summable
  have hsum_eq : ∀ᵐ ω ∂P, (∑' k, C * f k ω) = C * L ω := by
    filter_upwards [hasSum_f] with ω hω
    exact (hω.mul_left C).tsum_eq
  have hbound_int : Integrable (fun ω => ∑' k, C * f k ω) P :=
    (hL_int.const_mul C).congr (hsum_eq.mono fun ω hω => hω.symm)
  have h_lim : ∀ᵐ ω ∂P, HasSum (fun k => G ω * f k ω) (G ω * L ω) := by
    filter_upwards [hasSum_f] with ω hω
    exact hω.mul_left (G ω)
  exact hasSum_integral_of_dominated_convergence (fun k ω => C * f k ω) hF_meas h_bound
    hsum_bound hbound_int h_lim

private lemma hasSum_dyadic_left_integral_path {a b : ℝ≥0 → ℝ} (ha_mono : Monotone a)
    (ha_rc : IsRightContinuous a) {M C : ℝ} (ha_bdd : ∀ t, 0 ≤ a t ∧ a t ≤ M)
    (hC : 0 ≤ C) (hb_bdd : ∀ t, |b t| ≤ C) (n : ℕ)
    (ha_sum : HasSum (fun k : ℕ => a (dyadicTime n (k + 1)) - a (dyadicTime n k)) M) :
    HasSum (fun k : ℕ => b (dyadicTime n k) *
        (a (dyadicTime n (k + 1)) - a (dyadicTime n k)))
      (∫ s, b (leftDyadicClamp n s) ∂pathMeasure a) := by
  have hincr (k : ℕ) : 0 ≤ a (dyadicTime n (k + 1)) - a (dyadicTime n k) :=
    sub_nonneg.2 (ha_mono (dyadicTime_mono n (Nat.le_succ k)))
  have hbound_summ : Summable fun k : ℕ => C * (a (dyadicTime n (k + 1)) - a (dyadicTime n k)) :=
    (ha_sum.mul_left C).summable
  have hnorm (k : ℕ) : ‖b (dyadicTime n k) * (a (dyadicTime n (k + 1)) - a (dyadicTime n k))‖ ≤
      C * (a (dyadicTime n (k + 1)) - a (dyadicTime n k)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hincr k)]
    exact mul_le_mul_of_nonneg_right (hb_bdd _) (hincr k)
  have hsum_N : Summable fun k : ℕ => b (dyadicTime n k) *
      (a (dyadicTime n (k + 1)) - a (dyadicTime n k)) :=
    hbound_summ.of_norm_bounded hnorm
  have hHas := hsum_N.hasSum
  have hEq := dyadic_left_sum_eq_stieltjes_integral (a := a) (b := b) ha_mono ha_rc
    (M := M) ha_bdd hC hb_bdd n
  rw [hEq] at hHas
  exact hHas

private lemma hasSum_dyadic_right_integral_path {a b : ℝ≥0 → ℝ} (ha_mono : Monotone a)
    (ha_rc : IsRightContinuous a) {M C : ℝ} (ha_bdd : ∀ t, 0 ≤ a t ∧ a t ≤ M)
    (hC : 0 ≤ C) (hb_bdd : ∀ t, |b t| ≤ C) (n : ℕ)
    (ha_sum : HasSum (fun k : ℕ => a (dyadicTime n (k + 1)) - a (dyadicTime n k)) M) :
    HasSum (fun k : ℕ => b (dyadicTime n (k + 1)) *
        (a (dyadicTime n (k + 1)) - a (dyadicTime n k)))
      (∫ s, b (rightDyadicClamp n s) ∂pathMeasure a) := by
  have hincr (k : ℕ) : 0 ≤ a (dyadicTime n (k + 1)) - a (dyadicTime n k) :=
    sub_nonneg.2 (ha_mono (dyadicTime_mono n (Nat.le_succ k)))
  have hbound_summ : Summable fun k : ℕ => C * (a (dyadicTime n (k + 1)) - a (dyadicTime n k)) :=
    (ha_sum.mul_left C).summable
  have hnorm (k : ℕ) : ‖b (dyadicTime n (k + 1)) * (a (dyadicTime n (k + 1)) - a (dyadicTime n k))‖ ≤
      C * (a (dyadicTime n (k + 1)) - a (dyadicTime n k)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hincr k)]
    exact mul_le_mul_of_nonneg_right (hb_bdd _) (hincr k)
  have hsum_N : Summable fun k : ℕ => b (dyadicTime n (k + 1)) *
      (a (dyadicTime n (k + 1)) - a (dyadicTime n k)) :=
    hbound_summ.of_norm_bounded hnorm
  have hHas := hsum_N.hasSum
  have hEq := dyadic_right_sum_eq_stieltjes_integral (a := a) (b := b) ha_mono ha_rc
    (M := M) ha_bdd hC hb_bdd n
  rw [hEq] at hHas
  exact hHas

private lemma integral_Ninf_mul_gridAn_diff {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) {M : ℝ≥0 → Ω → ℝ} (hM_mart : Martingale M 𝓕 P)
    {A' : ℝ≥0 → Ω → ℝ}
    (hA'_indist : Indistinguishable P (fun t ω => X t ω - M t ω) A')
    {Ninf : Ω → ℝ} (hNinf_int : Integrable Ninf P)
    {C : ℝ} (hNinf_bdd : ∀ᵐ ω ∂P, |Ninf ω| ≤ C)
    {N : ℝ≥0 → Ω → ℝ} (hN_mart : Martingale N 𝓕 P)
    (hN_int : ∀ t, Integrable (N t) P)
    (hN_ver : ∀ t, N t =ᵐ[P] P[Ninf | 𝓕 t])
    (hNbdd : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ C) (n k : ℕ) :
    (∫ ω, Ninf ω * (gridAn 𝓕 P X n (k + 1) ω - gridAn 𝓕 P X n k ω) ∂P) =
      (∫ ω, N (dyadicTime n k) ω *
        (A' (dyadicTime n (k + 1)) ω - A' (dyadicTime n k) ω) ∂P) := by
  let t : ℝ≥0 := dyadicTime n k
  let t1 : ℝ≥0 := dyadicTime n (k + 1)
  let c : Ω → ℝ := fun ω => gridAn 𝓕 P X n (k + 1) ω - gridAn 𝓕 P X n k ω
  let Xdiff : Ω → ℝ := fun ω => X t1 ω - X t ω
  let Mdiff : Ω → ℝ := fun ω => M t1 ω - M t ω
  let a : Ω → ℝ := fun ω => A' t1 ω - A' t ω
  have hA_int : ∀ s : ℝ≥0, Integrable (A' s) P := by
    intro s
    have hEq : A' s =ᵐ[P] fun ω => X s ω - M s ω := by
      filter_upwards [hA'_indist] with ω hω
      exact (hω s).symm
    exact ((hX.2.2 s).sub (hM_mart.integrable s)).congr (by
      filter_upwards [hEq] with ω hω
      exact hω.symm)
  -- Strong measurability and integrability of `c`.
  have hc_strong : StronglyMeasurable[𝓕 t] c := by
    have h1 : StronglyMeasurable[𝓕 t] (gridAn 𝓕 P X n (k + 1)) :=
      stronglyAdapted_predictablePart (f := dyadicProcess X n) (ℱ := dyadicFiltration 𝓕 n) (μ := P) k
    have h0 : StronglyMeasurable[𝓕 t] (gridAn 𝓕 P X n k) :=
      stronglyAdapted_predictablePart' (f := dyadicProcess X n) (ℱ := dyadicFiltration 𝓕 n) (μ := P) k
    exact h1.sub h0
  have hc_int : Integrable c P :=
    (gridAn_integrable hX n (k + 1)).sub (gridAn_integrable hX n k)
  have hc_eq : c = P[Xdiff | 𝓕 t] := by
    funext ω
    have h := congrFun (gridAn_add_one (𝓕 := 𝓕) (P := P) (X := X) n k) ω
    dsimp [dyadicProcess] at h
    change gridAn 𝓕 P X n (k + 1) ω - gridAn 𝓕 P X n k ω = P[Xdiff | 𝓕 t] ω
    rw [show P[Xdiff | 𝓕 t] ω = P[X (dyadicTime n (k + 1)) - X (dyadicTime n k) | 𝓕 t] ω from rfl]
    linarith
  -- Step A: replace `Ninf` by its conditional expectation given `𝓕 t`.
  have hStepA0 := integral_condExp_mul_of_stronglyMeasurable (𝓕.le t) hNinf_int hNinf_bdd
    hc_int hc_strong
  have hNver_t : P[Ninf | 𝓕 t] =ᵐ[P] N t := (hN_ver t).symm
  have hStepA : (∫ ω, Ninf ω * c ω ∂P) = ∫ ω, N t ω * c ω ∂P := by
    have h2 : (∫ ω, P[Ninf | 𝓕 t] ω * c ω ∂P) = ∫ ω, N t ω * c ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hNver_t] with ω hω
      rw [hω]
    exact hStepA0.symm.trans h2
  -- Step B: replace `c` by `Xdiff`.
  have hN_strong : StronglyMeasurable[𝓕 t] (N t) := hN_mart.stronglyAdapted t
  have hNbdd_t : ∀ᵐ ω ∂P, |N t ω| ≤ C := hNbdd.mono fun ω hω => hω t
  have hXdiff_int : Integrable Xdiff P := (hX.2.2 t1).sub (hX.2.2 t)
  have hStepB0 := integral_mul_condExp_of_stronglyMeasurable (𝓕.le t) hNbdd_t hN_strong
    (hN_int t) hXdiff_int
  have hStepB : (∫ ω, N t ω * c ω ∂P) = ∫ ω, N t ω * Xdiff ω ∂P := by
    have hEq : (fun ω => N t ω * c ω) = fun ω => N t ω * P[Xdiff | 𝓕 t] ω := by
      funext ω
      rw [show c ω = P[Xdiff | 𝓕 t] ω from congrFun hc_eq ω]
    rw [hEq]
    exact hStepB0
  -- Step C: replace `Xdiff` by `a = A'_{t1} - A'_t` using `A' = X - M` and the martingale property.
  have hA'_eq_XM : ∀ s : ℝ≥0, A' s =ᵐ[P] fun ω => X s ω - M s ω := by
    intro s
    filter_upwards [hA'_indist] with ω hω
    exact (hω s).symm
  have ha_eq : a =ᵐ[P] fun ω => Xdiff ω - Mdiff ω := by
    filter_upwards [hA'_eq_XM t1, hA'_eq_XM t] with ω h1 h2
    dsimp [a, Xdiff, Mdiff]
    rw [h1, h2]
    ring
  have hMdiff_int : Integrable Mdiff P := (hM_mart.integrable t1).sub (hM_mart.integrable t)
  have hN_norm : ∀ᵐ ω ∂P, ‖N t ω‖ ≤ C := by
    filter_upwards [hNbdd_t] with ω hω
    rwa [Real.norm_eq_abs]
  have hNX_int : Integrable (fun ω => N t ω * Xdiff ω) P :=
    (integrable_mul_of_bdd_norm hXdiff_int (hN_int t).aestronglyMeasurable hN_norm).congr
      (Eventually.of_forall fun ω => by ring)
  have hNM_int : Integrable (fun ω => N t ω * Mdiff ω) P :=
    (integrable_mul_of_bdd_norm hMdiff_int (hN_int t).aestronglyMeasurable hN_norm).congr
      (Eventually.of_forall fun ω => by ring)
  have hStepC : (∫ ω, N t ω * Xdiff ω ∂P) = ∫ ω, N t ω * a ω ∂P := by
    have h1 : (∫ ω, N t ω * a ω ∂P) =
        ∫ ω, N t ω * (Xdiff ω - Mdiff ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [ha_eq] with ω hω
      rw [hω]
    have h2 : (∫ ω, N t ω * (Xdiff ω - Mdiff ω) ∂P) =
        (∫ ω, N t ω * Xdiff ω ∂P) - ∫ ω, N t ω * Mdiff ω ∂P := by
      have hfun : (fun ω => N t ω * (Xdiff ω - Mdiff ω)) =
          fun ω => N t ω * Xdiff ω - N t ω * Mdiff ω := by
        funext ω
        ring
      rw [hfun, integral_sub hNX_int hNM_int]
    have hMzero : (∫ ω, N t ω * Mdiff ω ∂P) = 0 := by
      have hMcond : P[Mdiff | 𝓕 t] =ᵐ[P] 0 := by
        have hsub := condExp_sub (hM_mart.integrable t1) (hM_mart.integrable t) (𝓕 t)
        have h1 : P[M t1 | 𝓕 t] =ᵐ[P] M t :=
          hM_mart.condExp_ae_eq (dyadicTime_mono n (Nat.le_succ k))
        have h2 : P[M t | 𝓕 t] =ᵐ[P] M t :=
          Eventually.of_forall fun ω =>
            congrFun (condExp_of_stronglyMeasurable (𝓕.le t) (hM_mart.stronglyAdapted t)
              (hM_mart.integrable t)) ω
        filter_upwards [hsub, h1, h2] with ω hsubω h1ω h2ω
        have hsub' : P[Mdiff | 𝓕 t] ω = P[M t1 | 𝓕 t] ω - P[M t | 𝓕 t] ω := by
          change P[Mdiff | 𝓕 t] ω = (P[M t1 | 𝓕 t] - P[M t | 𝓕 t]) ω at hsubω
          exact hsubω
        change P[Mdiff | 𝓕 t] ω = (0 : ℝ)
        rw [hsub', h1ω, h2ω, sub_self]
      have h0 : (∫ ω, N t ω * P[Mdiff | 𝓕 t] ω ∂P) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hMcond] with ω hω
        have hω' : P[Mdiff | 𝓕 t] ω = 0 := by simpa using hω
        change N t ω * P[Mdiff | 𝓕 t] ω = (0 : ℝ)
        rw [hω', mul_zero]
      have hEq := integral_mul_condExp_of_stronglyMeasurable (𝓕.le t) hNbdd_t hN_strong
        (hN_int t) hMdiff_int
      exact hEq.symm.trans h0
    rw [h1, h2, hMzero, sub_zero]
  exact hStepA.trans (hStepB.trans hStepC)

private lemma integral_Ninf_mul_A'_diff_eq_right {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {A' : ℝ≥0 → Ω → ℝ}
    (hA'_inc : IsIncreasingProcess 𝓕 A') (hA'_int : ∀ t : ℝ≥0, Integrable (A' t) P)
    {Ninf : Ω → ℝ} (hNinf_int : Integrable Ninf P)
    {C : ℝ} (hNinf_bdd : ∀ᵐ ω ∂P, |Ninf ω| ≤ C)
    {N : ℝ≥0 → Ω → ℝ}
    (hN_ver : ∀ t, N t =ᵐ[P] P[Ninf | 𝓕 t]) (n k : ℕ) :
    (∫ ω, Ninf ω * (A' (dyadicTime n (k + 1)) ω - A' (dyadicTime n k) ω) ∂P) =
      (∫ ω, N (dyadicTime n (k + 1)) ω *
        (A' (dyadicTime n (k + 1)) ω - A' (dyadicTime n k) ω) ∂P) := by
  let t : ℝ≥0 := dyadicTime n k
  let t1 : ℝ≥0 := dyadicTime n (k + 1)
  let g : Ω → ℝ := fun ω => A' t1 ω - A' t ω
  have hst : t ≤ t1 := dyadicTime_mono n (Nat.le_succ k)
  have hg_strong : StronglyMeasurable[𝓕 t1] g := by
    have h1 : StronglyMeasurable[𝓕 t1] (A' t1) :=
      (hA'_inc.adapted t1).stronglyMeasurable
    have h0 : StronglyMeasurable[𝓕 t1] (A' t) :=
      ((hA'_inc.adapted t).mono (𝓕.mono hst) le_rfl).stronglyMeasurable
    exact h1.sub h0
  have hg_int : Integrable g P := (hA'_int t1).sub (hA'_int t)
  have h0 := integral_condExp_mul_of_stronglyMeasurable (𝓕.le t1) hNinf_int hNinf_bdd
    hg_int hg_strong
  have hNver_t1 : P[Ninf | 𝓕 t1] =ᵐ[P] N t1 := (hN_ver t1).symm
  have h2 : (∫ ω, P[Ninf | 𝓕 t1] ω * g ω ∂P) = ∫ ω, N t1 ω * g ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hNver_t1] with ω hω
    rw [hω]
  exact h0.symm.trans h2

private lemma aestronglyMeasurable_dyadic_left_integral {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {A' : ℝ≥0 → Ω → ℝ} (hA'_inc : IsIncreasingProcess 𝓕 A')
    (hA'_limit : HasIntegrableLimit P A')
    {N : ℝ≥0 → Ω → ℝ} (hN_int : ∀ t, Integrable (N t) P)
    (hN_cad : ∀ᵐ ω ∂P, IsCadlag fun t => N t ω)
    {C : ℝ} (hC : 0 ≤ C) (hNbdd : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ C) (n : ℕ) :
    AEStronglyMeasurable (fun ω => ∫ s, N (leftDyadicClamp n s) ω
        ∂pathMeasure (fun t => A' t ω)) P := by
  have hA'_meas : ∀ t, Measurable (A' t) := fun t =>
    (hA'_inc.adapted t).mono (𝓕.le t) le_rfl
  have hA'_nonneg : ∀ t ω, 0 ≤ A' t ω := fun t ω => by
    have h : A' 0 ω ≤ A' t ω := hA'_inc.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA'_inc.zero ω] at h
  have hAfin : ∀ᵐ ω ∂P, terminalValue A' ω < ⊤ :=
    terminalValue_lt_top_ae_of_hasIntegrableLimit hA'_inc.mono hA'_meas hA'_limit
  have hAtend : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => A' (dyadicTime n k) ω)
      atTop (𝓝 (processLimit A' ω)) := by
    filter_upwards [tendsto_processLimit_ae hA'_inc hAfin] with ω hω
    exact hω.comp (dyadicTime_tendsto_atTop n)
  let PK : ℕ → Ω → ℝ := fun K ω => ∑ k ∈ Finset.range K, N (dyadicTime n k) ω *
    (A' (dyadicTime n (k + 1)) ω - A' (dyadicTime n k) ω)
  have hPK_meas : ∀ K, AEStronglyMeasurable (PK K) P := by
    intro K
    induction K with
    | zero =>
      simpa [PK] using aestronglyMeasurable_const (μ := P) (b := (0 : ℝ))
    | succ K ih =>
      have hterm : AEStronglyMeasurable (fun ω => N (dyadicTime n K) ω *
          (A' (dyadicTime n (K + 1)) ω - A' (dyadicTime n K) ω)) P :=
        (hN_int _).aestronglyMeasurable.mul
          ((hA'_meas _).aestronglyMeasurable.sub (hA'_meas _).aestronglyMeasurable)
      have hsum := ih.add hterm
      have hfun : ((fun ω => ∑ k ∈ Finset.range K, N (dyadicTime n k) ω *
          (A' (dyadicTime n (k + 1)) ω - A' (dyadicTime n k) ω)) +
          fun ω => N (dyadicTime n K) ω *
            (A' (dyadicTime n (K + 1)) ω - A' (dyadicTime n K) ω)) =
          fun ω => ∑ k ∈ Finset.range (K + 1), N (dyadicTime n k) ω *
            (A' (dyadicTime n (k + 1)) ω - A' (dyadicTime n k) ω) := by
        funext ω
        rw [Pi.add_apply, Finset.sum_range_succ]
      rw [hfun] at hsum
      exact hsum
  have h_tendsto : ∀ᵐ ω ∂P, Tendsto (fun K => PK K ω) atTop
      (𝓝 (∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω))) := by
    filter_upwards [hAfin, hN_cad, hNbdd, increasingProcess_dyadic_hasSum hA'_inc
      (fun n => by
        filter_upwards [tendsto_processLimit_ae hA'_inc hAfin] with ω hω
        exact hω.comp (dyadicTime_tendsto_atTop n)) n] with ω hfinω hcadω hbddω hsumω
    have hAle : ∀ t : ℝ≥0, 0 ≤ A' t ω ∧ A' t ω ≤ processLimit A' ω := by
      intro t
      refine ⟨hA'_nonneg t ω, ?_⟩
      have ht : ENNReal.ofReal (A' t ω) ≤ terminalValue A' ω :=
        le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A' s ω)) t
      exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
    have hHas := hasSum_dyadic_left_integral_path (a := fun t => A' t ω) (b := fun t => N t ω)
      (hA'_inc.mono ω) (hA'_inc.isRightContinuous ω) (M := processLimit A' ω) hAle hC
      (fun t => hbddω t) n hsumω
    exact hHas.tendsto_sum_nat
  exact (aemeasurable_of_tendsto_metrizable_ae' (fun K => (hPK_meas K).aemeasurable) h_tendsto).aestronglyMeasurable

private lemma aestronglyMeasurable_dyadic_right_integral {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {A' : ℝ≥0 → Ω → ℝ} (hA'_inc : IsIncreasingProcess 𝓕 A')
    (hA'_limit : HasIntegrableLimit P A')
    {N : ℝ≥0 → Ω → ℝ} (hN_int : ∀ t, Integrable (N t) P)
    (hN_cad : ∀ᵐ ω ∂P, IsCadlag fun t => N t ω)
    {C : ℝ} (hC : 0 ≤ C) (hNbdd : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ C) (n : ℕ) :
    AEStronglyMeasurable (fun ω => ∫ s, N (rightDyadicClamp n s) ω
        ∂pathMeasure (fun t => A' t ω)) P := by
  have hA'_meas : ∀ t, Measurable (A' t) := fun t =>
    (hA'_inc.adapted t).mono (𝓕.le t) le_rfl
  have hA'_nonneg : ∀ t ω, 0 ≤ A' t ω := fun t ω => by
    have h : A' 0 ω ≤ A' t ω := hA'_inc.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA'_inc.zero ω] at h
  have hAfin : ∀ᵐ ω ∂P, terminalValue A' ω < ⊤ :=
    terminalValue_lt_top_ae_of_hasIntegrableLimit hA'_inc.mono hA'_meas hA'_limit
  let PK : ℕ → Ω → ℝ := fun K ω => ∑ k ∈ Finset.range K, N (dyadicTime n (k + 1)) ω *
    (A' (dyadicTime n (k + 1)) ω - A' (dyadicTime n k) ω)
  have hPK_meas : ∀ K, AEStronglyMeasurable (PK K) P := by
    intro K
    induction K with
    | zero =>
      simpa [PK] using aestronglyMeasurable_const (μ := P) (b := (0 : ℝ))
    | succ K ih =>
      have hterm : AEStronglyMeasurable (fun ω => N (dyadicTime n (K + 1)) ω *
          (A' (dyadicTime n (K + 1)) ω - A' (dyadicTime n K) ω)) P :=
        (hN_int _).aestronglyMeasurable.mul
          ((hA'_meas _).aestronglyMeasurable.sub (hA'_meas _).aestronglyMeasurable)
      have hsum := ih.add hterm
      have hfun : ((fun ω => ∑ k ∈ Finset.range K, N (dyadicTime n (k + 1)) ω *
          (A' (dyadicTime n (k + 1)) ω - A' (dyadicTime n k) ω)) +
          fun ω => N (dyadicTime n (K + 1)) ω *
            (A' (dyadicTime n (K + 1)) ω - A' (dyadicTime n K) ω)) =
          fun ω => ∑ k ∈ Finset.range (K + 1), N (dyadicTime n (k + 1)) ω *
            (A' (dyadicTime n (k + 1)) ω - A' (dyadicTime n k) ω) := by
        funext ω
        rw [Pi.add_apply, Finset.sum_range_succ]
      rw [hfun] at hsum
      exact hsum
  have h_tendsto : ∀ᵐ ω ∂P, Tendsto (fun K => PK K ω) atTop
      (𝓝 (∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω))) := by
    filter_upwards [hAfin, hN_cad, hNbdd, increasingProcess_dyadic_hasSum hA'_inc
      (fun n => by
        filter_upwards [tendsto_processLimit_ae hA'_inc hAfin] with ω hω
        exact hω.comp (dyadicTime_tendsto_atTop n)) n] with ω hfinω hcadω hbddω hsumω
    have hAle : ∀ t : ℝ≥0, 0 ≤ A' t ω ∧ A' t ω ≤ processLimit A' ω := by
      intro t
      refine ⟨hA'_nonneg t ω, ?_⟩
      have ht : ENNReal.ofReal (A' t ω) ≤ terminalValue A' ω :=
        le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A' s ω)) t
      exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
    have hHas := hasSum_dyadic_right_integral_path (a := fun t => A' t ω) (b := fun t => N t ω)
      (hA'_inc.mono ω) (hA'_inc.isRightContinuous ω) (M := processLimit A' ω) hAle hC
      (fun t => hbddω t) n hsumω
    exact hHas.tendsto_sum_nat
  exact (aemeasurable_of_tendsto_metrizable_ae' (fun K => (hPK_meas K).aemeasurable) h_tendsto).aestronglyMeasurable

private lemma left_dyadic_expectation_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω)))
    {M : ℝ≥0 → Ω → ℝ} (hM_mart : Martingale M 𝓕 P)
    {A' : ℝ≥0 → Ω → ℝ} (hA'_inc : IsIncreasingProcess 𝓕 A')
    (hA'_limit : HasIntegrableLimit P A')
    (hA'_indist : Indistinguishable P (fun t ω => X t ω - M t ω) A')
    {Ninf : Ω → ℝ} (hNinf_int : Integrable Ninf P)
    {C : ℝ} (hC : 0 ≤ C) (hNinf_bdd : ∀ᵐ ω ∂P, |Ninf ω| ≤ C)
    {N : ℝ≥0 → Ω → ℝ} (hN_mart : Martingale N 𝓕 P)
    (hN_int : ∀ t, Integrable (N t) P)
    (hN_cad : ∀ᵐ ω ∂P, IsCadlag fun t => N t ω)
    (hN_ver : ∀ t, N t =ᵐ[P] P[Ninf | 𝓕 t])
    (hNbdd : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ C) (n : ℕ) :
    (∫ ω, (∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) ∂P) =
      (∫ ω, Ninf ω * gridAInf 𝓕 P X n ω ∂P) := by
  have hA'_meas : ∀ t, Measurable (A' t) := fun t =>
    (hA'_inc.adapted t).mono (𝓕.le t) le_rfl
  have hA'_nonneg : ∀ t ω, 0 ≤ A' t ω := fun t ω => by
    have h : A' 0 ω ≤ A' t ω := hA'_inc.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA'_inc.zero ω] at h
  have hA'_int : ∀ t, Integrable (A' t) P := by
    intro t
    have hEq : (fun ω => X t ω - M t ω) =ᵐ[P] A' t := by
      filter_upwards [hA'_indist] with ω hω
      exact hω t
    exact ((hX.2.2 t).sub (hM_mart.integrable t)).congr hEq
  have hAfin : ∀ᵐ ω ∂P, terminalValue A' ω < ⊤ :=
    terminalValue_lt_top_ae_of_hasIntegrableLimit hA'_inc.mono hA'_meas hA'_limit
  have hAinf_int : Integrable (processLimit A') P :=
    integrable_processLimit_of_hasIntegrableLimit hA'_inc.mono hA'_nonneg hA'_meas hA'_limit
  have hAtend : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => A' (dyadicTime n k) ω)
      atTop (𝓝 (processLimit A' ω)) := by
    filter_upwards [tendsto_processLimit_ae hA'_inc hAfin] with ω hω
    exact hω.comp (dyadicTime_tendsto_atTop n)
  have hAtend_all : ∀ n : ℕ, ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => A' (dyadicTime n k) ω)
      atTop (𝓝 (processLimit A' ω)) := by
    intro n
    filter_upwards [tendsto_processLimit_ae hA'_inc hAfin] with ω hω
    exact hω.comp (dyadicTime_tendsto_atTop n)
  let a : ℕ → Ω → ℝ := fun k ω => A' (dyadicTime n (k + 1)) ω - A' (dyadicTime n k) ω
  let c : ℕ → Ω → ℝ := fun k ω => gridAn 𝓕 P X n (k + 1) ω - gridAn 𝓕 P X n k ω
  have ha_nonneg : ∀ k ω, 0 ≤ a k ω := fun k ω =>
    sub_nonneg.2 (hA'_inc.mono ω (dyadicTime_mono n (Nat.le_succ k)))
  have ha_meas : ∀ k, AEStronglyMeasurable (a k) P := fun k =>
    ((hA'_meas _).aestronglyMeasurable.sub (hA'_meas _).aestronglyMeasurable)
  have hc_nonneg : ∀ k, ∀ᵐ ω ∂P, 0 ≤ c k ω := by
    intro k
    filter_upwards [gridAn_monotone hX n] with ω hmono
    exact sub_nonneg.2 (hmono (Nat.le_succ k))
  have hc_meas : ∀ k, AEStronglyMeasurable (c k) P := fun k =>
    ((gridAn_measurable 𝓕 X n (k + 1)).aestronglyMeasurable.sub
      (gridAn_measurable 𝓕 X n k).aestronglyMeasurable)
  have ha_hasSum : ∀ᵐ ω ∂P, HasSum (fun k => a k ω) (processLimit A' ω) :=
    increasingProcess_dyadic_hasSum hA'_inc hAtend_all n
  have hc_hasSum : ∀ᵐ ω ∂P, HasSum (fun k => c k ω) (gridAInf 𝓕 P X n ω) :=
    gridAn_dyadic_hasSum hX hXUI hξ hlim n
  have hAInf_int : Integrable (gridAInf 𝓕 P X n) P :=
    (gridAInf_integrable_and_integral hX hXUI hξ hlim n).1
  have hSumC : HasSum (fun k : ℕ => ∫ ω, Ninf ω * c k ω ∂P)
      (∫ ω, Ninf ω * gridAInf 𝓕 P X n ω ∂P) :=
    hasSum_integral_mul_of_hasSum (f := c) (L := gridAInf 𝓕 P X n) (G := Ninf) (C := C)
      hc_nonneg hc_meas hNinf_int.aestronglyMeasurable hNinf_bdd hc_hasSum hAInf_int
  have hTerm_left : ∀ k : ℕ, (∫ ω, Ninf ω * c k ω ∂P) =
      ∫ ω, N (dyadicTime n k) ω * a k ω ∂P := by
    intro k
    have h := integral_Ninf_mul_gridAn_diff (hX := hX) (hM_mart := hM_mart)
      (hA'_indist := hA'_indist) (hNinf_int := hNinf_int) (hNinf_bdd := hNinf_bdd)
      (hN_mart := hN_mart) (hN_int := hN_int) (hN_ver := hN_ver) (hNbdd := hNbdd) n k
    exact h
  have hSummableN : Summable (fun k : ℕ => ∫ ω, N (dyadicTime n k) ω * a k ω ∂P) :=
    hSumC.summable.congr (fun k => hTerm_left k)
  have hTsumN : (∑' k : ℕ, ∫ ω, N (dyadicTime n k) ω * a k ω ∂P) =
      ∫ ω, Ninf ω * gridAInf 𝓕 P X n ω ∂P := by
    rw [← hSumC.tsum_eq]
    exact tsum_congr (fun k => (hTerm_left k).symm)
  have hSumN_left : HasSum (fun k : ℕ => ∫ ω, N (dyadicTime n k) ω * a k ω ∂P)
      (∫ ω, Ninf ω * gridAInf 𝓕 P X n ω ∂P) := by
    rw [← hTsumN]
    exact hSummableN.hasSum
  have hPath_left : ∀ᵐ ω ∂P, HasSum (fun k : ℕ => N (dyadicTime n k) ω * a k ω)
      (∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) := by
    filter_upwards [hAfin, hN_cad, hNbdd, ha_hasSum] with ω hfinω hcadω hbddω hsumω
    have hAle : ∀ t : ℝ≥0, 0 ≤ A' t ω ∧ A' t ω ≤ processLimit A' ω := by
      intro t
      refine ⟨hA'_nonneg t ω, ?_⟩
      have ht : ENNReal.ofReal (A' t ω) ≤ terminalValue A' ω :=
        le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A' s ω)) t
      exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
    exact hasSum_dyadic_left_integral_path (a := fun t => A' t ω) (b := fun t => N t ω)
      (hA'_inc.mono ω) (hA'_inc.isRightContinuous ω) (M := processLimit A' ω) hAle hC
      (fun t => hbddω t) n hsumω
  have hNinf_norm : ∀ᵐ ω ∂P, ‖Ninf ω‖ ≤ C := by
    filter_upwards [hNinf_bdd] with ω hω
    rwa [Real.norm_eq_abs]
  have hBound_summ : ∀ᵐ ω ∂P, Summable fun k : ℕ => C * a k ω := by
    filter_upwards [ha_hasSum] with ω hω
    exact (hω.mul_left C).summable
  have hBound_tsum : ∀ᵐ ω ∂P, (∑' k : ℕ, C * a k ω) = C * processLimit A' ω := by
    filter_upwards [ha_hasSum] with ω hω
    exact (hω.mul_left C).tsum_eq
  have hBound_int : Integrable (fun ω => ∑' k : ℕ, C * a k ω) P :=
    (hAinf_int.const_mul C).congr (hBound_tsum.mono fun ω hω => hω.symm)
  have hNested_sum : HasSum (fun k : ℕ => ∫ ω, N (dyadicTime n k) ω * a k ω ∂P)
      (∫ ω, (∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) ∂P) := by
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable
        (fun ω => N (dyadicTime n k) ω * a k ω) P := fun k =>
      (hN_int _).aestronglyMeasurable.mul (ha_meas k)
    have h_bound : ∀ k : ℕ, ∀ᵐ ω ∂P, ‖N (dyadicTime n k) ω * a k ω‖ ≤ C * a k ω := by
      intro k
      filter_upwards [hNbdd, ha_hasSum] with ω hbddω _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nonneg k ω)]
      exact mul_le_mul_of_nonneg_right (hbddω (dyadicTime n k)) (ha_nonneg k ω)
    exact hasSum_integral_of_dominated_convergence (F := fun k ω =>
        N (dyadicTime n k) ω * a k ω) (f := fun ω =>
        ∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω))
      (fun k ω => C * a k ω) hF_meas h_bound hBound_summ hBound_int hPath_left
  exact hNested_sum.tsum_eq.symm.trans hSumN_left.tsum_eq

private lemma right_dyadic_expectation_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P)
    {M : ℝ≥0 → Ω → ℝ} (hM_mart : Martingale M 𝓕 P)
    {A' : ℝ≥0 → Ω → ℝ} (hA'_inc : IsIncreasingProcess 𝓕 A')
    (hA'_limit : HasIntegrableLimit P A')
    (hA'_indist : Indistinguishable P (fun t ω => X t ω - M t ω) A')
    {Ninf : Ω → ℝ} (hNinf_int : Integrable Ninf P)
    {C : ℝ} (hC : 0 ≤ C) (hNinf_bdd : ∀ᵐ ω ∂P, |Ninf ω| ≤ C)
    {N : ℝ≥0 → Ω → ℝ}
    (hN_int : ∀ t, Integrable (N t) P)
    (hN_cad : ∀ᵐ ω ∂P, IsCadlag fun t => N t ω)
    (hN_ver : ∀ t, N t =ᵐ[P] P[Ninf | 𝓕 t])
    (hNbdd : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ C) (n : ℕ) :
    (∫ ω, (∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) ∂P) =
      (∫ ω, Ninf ω * processLimit A' ω ∂P) := by
  have hA'_meas : ∀ t, Measurable (A' t) := fun t =>
    (hA'_inc.adapted t).mono (𝓕.le t) le_rfl
  have hA'_nonneg : ∀ t ω, 0 ≤ A' t ω := fun t ω => by
    have h : A' 0 ω ≤ A' t ω := hA'_inc.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA'_inc.zero ω] at h
  have hA'_int : ∀ t, Integrable (A' t) P := by
    intro t
    have hEq : (fun ω => X t ω - M t ω) =ᵐ[P] A' t := by
      filter_upwards [hA'_indist] with ω hω
      exact hω t
    exact ((hX.2.2 t).sub (hM_mart.integrable t)).congr hEq
  have hAfin : ∀ᵐ ω ∂P, terminalValue A' ω < ⊤ :=
    terminalValue_lt_top_ae_of_hasIntegrableLimit hA'_inc.mono hA'_meas hA'_limit
  have hAinf_int : Integrable (processLimit A') P :=
    integrable_processLimit_of_hasIntegrableLimit hA'_inc.mono hA'_nonneg hA'_meas hA'_limit
  have hAtend_all : ∀ n : ℕ, ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => A' (dyadicTime n k) ω)
      atTop (𝓝 (processLimit A' ω)) := by
    intro n
    filter_upwards [tendsto_processLimit_ae hA'_inc hAfin] with ω hω
    exact hω.comp (dyadicTime_tendsto_atTop n)
  let a : ℕ → Ω → ℝ := fun k ω => A' (dyadicTime n (k + 1)) ω - A' (dyadicTime n k) ω
  have ha_nonneg : ∀ k ω, 0 ≤ a k ω := fun k ω =>
    sub_nonneg.2 (hA'_inc.mono ω (dyadicTime_mono n (Nat.le_succ k)))
  have ha_meas : ∀ k, AEStronglyMeasurable (a k) P := fun k =>
    ((hA'_meas _).aestronglyMeasurable.sub (hA'_meas _).aestronglyMeasurable)
  have ha_hasSum : ∀ᵐ ω ∂P, HasSum (fun k => a k ω) (processLimit A' ω) :=
    increasingProcess_dyadic_hasSum hA'_inc hAtend_all n
  have hSumA : HasSum (fun k : ℕ => ∫ ω, Ninf ω * a k ω ∂P)
      (∫ ω, Ninf ω * processLimit A' ω ∂P) :=
    hasSum_integral_mul_of_hasSum (f := a) (L := processLimit A') (G := Ninf) (C := C)
      (fun k => Eventually.of_forall fun ω => ha_nonneg k ω)
      ha_meas hNinf_int.aestronglyMeasurable hNinf_bdd ha_hasSum hAinf_int
  have hTerm_right : ∀ k : ℕ, (∫ ω, Ninf ω * a k ω ∂P) =
      ∫ ω, N (dyadicTime n (k + 1)) ω * a k ω ∂P := by
    intro k
    exact integral_Ninf_mul_A'_diff_eq_right (hA'_inc := hA'_inc) (hA'_int := hA'_int)
      (hNinf_int := hNinf_int) (hNinf_bdd := hNinf_bdd) (hN_ver := hN_ver) n k
  have hSummableN : Summable (fun k : ℕ =>
      ∫ ω, N (dyadicTime n (k + 1)) ω * a k ω ∂P) :=
    hSumA.summable.congr (fun k => hTerm_right k)
  have hTsumN : (∑' k : ℕ, ∫ ω, N (dyadicTime n (k + 1)) ω * a k ω ∂P) =
      ∫ ω, Ninf ω * processLimit A' ω ∂P := by
    rw [← hSumA.tsum_eq]
    exact tsum_congr (fun k => (hTerm_right k).symm)
  have hSumN_right : HasSum (fun k : ℕ =>
      ∫ ω, N (dyadicTime n (k + 1)) ω * a k ω ∂P)
      (∫ ω, Ninf ω * processLimit A' ω ∂P) := by
    rw [← hTsumN]
    exact hSummableN.hasSum
  have hPath_right : ∀ᵐ ω ∂P, HasSum (fun k : ℕ =>
      N (dyadicTime n (k + 1)) ω * a k ω)
      (∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) := by
    filter_upwards [hAfin, hN_cad, hNbdd, ha_hasSum] with ω hfinω hcadω hbddω hsumω
    have hAle : ∀ t : ℝ≥0, 0 ≤ A' t ω ∧ A' t ω ≤ processLimit A' ω := by
      intro t
      refine ⟨hA'_nonneg t ω, ?_⟩
      have ht : ENNReal.ofReal (A' t ω) ≤ terminalValue A' ω :=
        le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A' s ω)) t
      exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
    exact hasSum_dyadic_right_integral_path (a := fun t => A' t ω) (b := fun t => N t ω)
      (hA'_inc.mono ω) (hA'_inc.isRightContinuous ω) (M := processLimit A' ω) hAle hC
      (fun t => hbddω t) n hsumω
  have hBound_summ : ∀ᵐ ω ∂P, Summable fun k : ℕ => C * a k ω := by
    filter_upwards [ha_hasSum] with ω hω
    exact (hω.mul_left C).summable
  have hBound_tsum : ∀ᵐ ω ∂P, (∑' k : ℕ, C * a k ω) = C * processLimit A' ω := by
    filter_upwards [ha_hasSum] with ω hω
    exact (hω.mul_left C).tsum_eq
  have hBound_int : Integrable (fun ω => ∑' k : ℕ, C * a k ω) P :=
    (hAinf_int.const_mul C).congr (hBound_tsum.mono fun ω hω => hω.symm)
  have hNested_sum : HasSum (fun k : ℕ =>
      ∫ ω, N (dyadicTime n (k + 1)) ω * a k ω ∂P)
      (∫ ω, (∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) ∂P) := by
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable
        (fun ω => N (dyadicTime n (k + 1)) ω * a k ω) P := fun k =>
      (hN_int _).aestronglyMeasurable.mul (ha_meas k)
    have h_bound : ∀ k : ℕ, ∀ᵐ ω ∂P,
        ‖N (dyadicTime n (k + 1)) ω * a k ω‖ ≤ C * a k ω := by
      intro k
      filter_upwards [hNbdd, ha_hasSum] with ω hbddω _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nonneg k ω)]
      exact mul_le_mul_of_nonneg_right (hbddω (dyadicTime n (k + 1))) (ha_nonneg k ω)
    exact hasSum_integral_of_dominated_convergence (F := fun k ω =>
        N (dyadicTime n (k + 1)) ω * a k ω) (f := fun ω =>
        ∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω))
      (fun k ω => C * a k ω) hF_meas h_bound hBound_summ hBound_int hPath_right
  exact hNested_sum.tsum_eq.symm.trans hSumN_right.tsum_eq

private lemma pathMeasure_real_univ_le_of_monotone {a : ℝ≥0 → ℝ} (ha_mono : Monotone a)
    (ha_rc : IsRightContinuous a) (ha0 : a 0 = 0) {M : ℝ}
    (ha_bdd : ∀ t, 0 ≤ a t ∧ a t ≤ M) :
    (pathMeasure a).real Set.univ ≤ M := by
  have h0 : pathMeasure a {0} = 0 := pathMeasure_singleton_zero ha_mono
  let U : Set ℝ≥0 := ⋃ n : ℕ, Set.Ioc 0 (n : ℝ≥0)
  have huniv : Set.univ = ({0} : Set ℝ≥0) ∪ U := by
    ext s
    constructor
    · intro _
      by_cases hs : s = 0
      · exact Or.inl hs
      · right
        have hpos : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm hs)
        obtain ⟨n, hn⟩ := exists_nat_gt s
        dsimp [U]
        exact Set.mem_iUnion.2 ⟨n, ⟨hpos, le_of_lt hn⟩⟩
    · intro _
      trivial
  have hmono_sets : Monotone fun n : ℕ => Set.Ioc 0 (n : ℝ≥0) := by
    intro m n hmn
    exact Set.Ioc_subset_Ioc_right (Nat.cast_le.2 hmn)
  have hμU_le : pathMeasure a U ≤ pathMeasure a Set.univ := measure_mono (Set.subset_univ U)
  have hμuniv_le : pathMeasure a Set.univ ≤ pathMeasure a U := by
    rw [huniv]
    have h : pathMeasure a (({0} : Set ℝ≥0) ∪ U) ≤
        pathMeasure a ({0} : Set ℝ≥0) + pathMeasure a U := measure_union_le _ _
    simpa [h0] using h
  have hμuniv : pathMeasure a Set.univ = pathMeasure a U := le_antisymm hμuniv_le hμU_le
  have hμ_le : pathMeasure a Set.univ ≤ ENNReal.ofReal M := by
    rw [hμuniv]
    rw [show U = ⋃ n : ℕ, Set.Ioc 0 (n : ℝ≥0) from rfl, hmono_sets.measure_iUnion]
    refine iSup_le fun n => ?_
    rw [pathMeasure_Ioc ha_mono ha_rc, ha0, sub_zero]
    exact ENNReal.ofReal_le_ofReal (ha_bdd n).2
  have hM_nonneg : 0 ≤ M := (ha_bdd 0).1.trans (ha_bdd 0).2
  rw [measureReal_def]
  calc
    (pathMeasure a Set.univ).toReal ≤ (ENNReal.ofReal M).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le
    _ = M := ENNReal.toReal_ofReal hM_nonneg

private lemma abs_leftLim_le_of_isCadlag {b : ℝ≥0 → ℝ} (hcad : IsCadlag b) {C : ℝ}
    (hb : ∀ t, |b t| ≤ C) (t : ℝ≥0) : |Function.leftLim b t| ≤ C := by
  by_cases hbot : 𝓝[<] t = ⊥
  · rw [leftLim_eq_of_eq_bot b hbot]
    exact hb t
  · have nodeNeBotNhd : (𝓝[<] t).NeBot := neBot_iff.2 hbot
    have hlim := (hcad.tendsto_nhdsLT_leftLim t).abs
    exact le_of_tendsto hlim (Eventually.of_forall fun s => hb s)

/-! ### Stieltjes integrals of dyadic approximations: convergence in expectation -/

private lemma aestronglyMeasurable_of_isCadlag {a b : ℝ≥0 → ℝ} (ha_mono : Monotone a)
    (hb_cad : IsCadlag b) :
    AEStronglyMeasurable b (pathMeasure a) := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun s : ℝ≥0 => b (rightDyadicClamp n s))
      (pathMeasure a) := fun n => aemeasurable_rightDyadic_comp ha_mono n b
  have hlim : ∀ᵐ s ∂pathMeasure a,
      Tendsto (fun n : ℕ => b (rightDyadicClamp n s)) atTop (𝓝 (b s)) := by
    refine Eventually.of_forall fun s => ?_
    have hwithin : Tendsto (fun n : ℕ => rightDyadicClamp n s) atTop (𝓝[≥] s) :=
      tendsto_nhdsWithin_iff.2 ⟨rightDyadicClamp_tendsto s,
        Eventually.of_forall fun n => rightDyadicClamp_ge n s⟩
    have hrc_s : ContinuousWithinAt b (Set.Ici s) s :=
      continuousWithinAt_Ioi_iff_Ici.1 (hb_cad.isRightContinuous s)
    exact hrc_s.tendsto.comp hwithin
  exact (aemeasurable_of_tendsto_metrizable_ae'
    (fun n => (hmeas n).aemeasurable) hlim).aestronglyMeasurable

private lemma aestronglyMeasurable_leftLim_of_isCadlag {a b : ℝ≥0 → ℝ} (ha_mono : Monotone a)
    (hb_cad : IsCadlag b) :
    AEStronglyMeasurable (Function.leftLim b) (pathMeasure a) := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun s : ℝ≥0 => b (leftDyadicClamp n s))
      (pathMeasure a) := fun n => aemeasurable_leftDyadic_comp ha_mono n b
  have hlim : ∀ᵐ s ∂pathMeasure a,
      Tendsto (fun n : ℕ => b (leftDyadicClamp n s)) atTop (𝓝 (Function.leftLim b s)) := by
    refine Eventually.of_forall fun s => ?_
    by_cases hs0 : s = 0
    · subst s
      have hclamp : ∀ n : ℕ, leftDyadicClamp n 0 = 0 := by
        intro n
        unfold leftDyadicClamp
        simp [dyadicTime_zero]
      have hleft0 : Function.leftLim b 0 = b 0 :=
        leftLim_eq_of_isBot (f := b) (a := 0) (fun b' => by positivity)
      rw [hleft0]
      have hEq : (fun _ : ℕ => b 0) =ᶠ[atTop] fun n : ℕ => b (leftDyadicClamp n 0) := by
        filter_upwards with n
        rw [hclamp n]
      exact tendsto_const_nhds.congr' hEq
    · have hs : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm hs0)
      exact (hb_cad.tendsto_nhdsLT_leftLim s).comp (leftDyadicClamp_tendsto hs)
  exact (aemeasurable_of_tendsto_metrizable_ae'
    (fun n => (hmeas n).aemeasurable) hlim).aestronglyMeasurable

private lemma abs_integral_le_mul_processLimit {a b : ℝ≥0 → ℝ}
    (ha_mono : Monotone a) (ha_rc : IsRightContinuous a) (ha0 : a 0 = 0)
    {M C : ℝ} (hC : 0 ≤ C) (ha_bdd : ∀ t, 0 ≤ a t ∧ a t ≤ M)
    (hb_bdd : ∀ t, |b t| ≤ C) :
    ‖∫ s, b s ∂pathMeasure a‖ ≤ C * M := by
  have hμfin : IsFiniteMeasure (pathMeasure a) :=
    pathMeasure_isFiniteMeasure ha_mono ha_bdd
  have hμ_le : (pathMeasure a).real Set.univ ≤ M :=
    pathMeasure_real_univ_le_of_monotone ha_mono ha_rc ha0 ha_bdd
  calc
    ‖∫ s, b s ∂pathMeasure a‖ ≤ ∫ s, ‖b s‖ ∂pathMeasure a :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ s, C ∂pathMeasure a := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun s => norm_nonneg _)
        (integrable_const C) ?_
      filter_upwards with s
      rw [Real.norm_eq_abs]
      exact hb_bdd s
    _ = C * (pathMeasure a).real Set.univ := by
      rw [integral_const, smul_eq_mul, mul_comm]
    _ ≤ C * M := mul_le_mul_of_nonneg_left hμ_le hC

private lemma tendsto_left_stieltjes_integral_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {A' : ℝ≥0 → Ω → ℝ} (hA'_inc : IsIncreasingProcess 𝓕 A')
    (hA'_limit : HasIntegrableLimit P A')
    {N : ℝ≥0 → Ω → ℝ}
    (hN_cad : ∀ᵐ ω ∂P, IsCadlag fun t => N t ω)
    {C : ℝ} (hNbdd : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      ∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) atTop
      (𝓝 (∫ s, Function.leftLim (fun t => N t ω) s
        ∂pathMeasure (fun t => A' t ω))) := by
  have hA'_meas : ∀ t, Measurable (A' t) := fun t =>
    (hA'_inc.adapted t).mono (𝓕.le t) le_rfl
  have hA'_nonneg : ∀ t ω, 0 ≤ A' t ω := fun t ω => by
    have h : A' 0 ω ≤ A' t ω := hA'_inc.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA'_inc.zero ω] at h
  have hAfin : ∀ᵐ ω ∂P, terminalValue A' ω < ⊤ :=
    terminalValue_lt_top_ae_of_hasIntegrableLimit hA'_inc.mono hA'_meas hA'_limit
  filter_upwards [hAfin, hN_cad, hNbdd] with ω hfinω hcadω hbddω
  have hAle : ∀ t : ℝ≥0, 0 ≤ A' t ω ∧ A' t ω ≤ processLimit A' ω := by
    intro t
    refine ⟨hA'_nonneg t ω, ?_⟩
    have ht : ENNReal.ofReal (A' t ω) ≤ terminalValue A' ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A' s ω)) t
    exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
  exact tendsto_left_stieltjes_integral (hA'_inc.mono ω) hAle hcadω hbddω

private lemma tendsto_right_stieltjes_integral_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {A' : ℝ≥0 → Ω → ℝ} (hA'_inc : IsIncreasingProcess 𝓕 A')
    (hA'_limit : HasIntegrableLimit P A')
    {N : ℝ≥0 → Ω → ℝ}
    (hN_cad : ∀ᵐ ω ∂P, IsCadlag fun t => N t ω)
    {C : ℝ} (hNbdd : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      ∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) atTop
      (𝓝 (∫ s, N s ω ∂pathMeasure (fun t => A' t ω))) := by
  have hA'_meas : ∀ t, Measurable (A' t) := fun t =>
    (hA'_inc.adapted t).mono (𝓕.le t) le_rfl
  have hA'_nonneg : ∀ t ω, 0 ≤ A' t ω := fun t ω => by
    have h : A' 0 ω ≤ A' t ω := hA'_inc.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA'_inc.zero ω] at h
  have hAfin : ∀ᵐ ω ∂P, terminalValue A' ω < ⊤ :=
    terminalValue_lt_top_ae_of_hasIntegrableLimit hA'_inc.mono hA'_meas hA'_limit
  filter_upwards [hAfin, hN_cad, hNbdd] with ω hfinω hcadω hbddω
  have hAle : ∀ t : ℝ≥0, 0 ≤ A' t ω ∧ A' t ω ≤ processLimit A' ω := by
    intro t
    refine ⟨hA'_nonneg t ω, ?_⟩
    have ht : ENNReal.ofReal (A' t ω) ≤ terminalValue A' ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A' s ω)) t
    exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
  exact tendsto_right_stieltjes_integral (hA'_inc.mono ω) hAle hcadω hbddω

private lemma tendsto_integral_left_stieltjes {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {A' : ℝ≥0 → Ω → ℝ} (hA'_inc : IsIncreasingProcess 𝓕 A')
    (hA'_limit : HasIntegrableLimit P A')
    {N : ℝ≥0 → Ω → ℝ} (hN_int : ∀ t, Integrable (N t) P)
    (hN_cad : ∀ᵐ ω ∂P, IsCadlag fun t => N t ω)
    {C : ℝ} (hC : 0 ≤ C) (hNbdd : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ C) :
    Tendsto (fun n : ℕ =>
      ∫ ω, (∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) ∂P)
      atTop (𝓝 (∫ ω, (∫ s, Function.leftLim (fun t => N t ω) s
        ∂pathMeasure (fun t => A' t ω)) ∂P)) := by
  have hA'_meas : ∀ t, Measurable (A' t) := fun t =>
    (hA'_inc.adapted t).mono (𝓕.le t) le_rfl
  have hA'_nonneg : ∀ t ω, 0 ≤ A' t ω := fun t ω => by
    have h : A' 0 ω ≤ A' t ω := hA'_inc.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA'_inc.zero ω] at h
  have hAfin : ∀ᵐ ω ∂P, terminalValue A' ω < ⊤ :=
    terminalValue_lt_top_ae_of_hasIntegrableLimit hA'_inc.mono hA'_meas hA'_limit
  have hAinf_int : Integrable (processLimit A') P :=
    integrable_processLimit_of_hasIntegrableLimit hA'_inc.mono hA'_nonneg hA'_meas hA'_limit
  have hBound_int : Integrable (fun ω => C * processLimit A' ω) P := hAinf_int.const_mul C
  refine tendsto_integral_of_dominated_convergence
    (F := fun n ω => ∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω))
    (f := fun ω => ∫ s, Function.leftLim (fun t => N t ω) s
      ∂pathMeasure (fun t => A' t ω))
    (fun ω => C * processLimit A' ω)
    (fun n => aestronglyMeasurable_dyadic_left_integral hA'_inc hA'_limit hN_int hN_cad hC hNbdd n)
    hBound_int ?_ (tendsto_left_stieltjes_integral_ae hA'_inc hA'_limit hN_cad hNbdd)
  intro n
  filter_upwards [hAfin, hNbdd] with ω hfinω hbddω
  have hAle : ∀ t : ℝ≥0, 0 ≤ A' t ω ∧ A' t ω ≤ processLimit A' ω := by
    intro t
    refine ⟨hA'_nonneg t ω, ?_⟩
    have ht : ENNReal.ofReal (A' t ω) ≤ terminalValue A' ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A' s ω)) t
    exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
  exact abs_integral_le_mul_processLimit (hA'_inc.mono ω) (hA'_inc.isRightContinuous ω)
    (hA'_inc.zero ω) hC hAle (fun t => hbddω (leftDyadicClamp n t))

private lemma tendsto_integral_right_stieltjes {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {A' : ℝ≥0 → Ω → ℝ} (hA'_inc : IsIncreasingProcess 𝓕 A')
    (hA'_limit : HasIntegrableLimit P A')
    {N : ℝ≥0 → Ω → ℝ} (hN_int : ∀ t, Integrable (N t) P)
    (hN_cad : ∀ᵐ ω ∂P, IsCadlag fun t => N t ω)
    {C : ℝ} (hC : 0 ≤ C) (hNbdd : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ C) :
    Tendsto (fun n : ℕ =>
      ∫ ω, (∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) ∂P)
      atTop (𝓝 (∫ ω, (∫ s, N s ω ∂pathMeasure (fun t => A' t ω)) ∂P)) := by
  have hA'_meas : ∀ t, Measurable (A' t) := fun t =>
    (hA'_inc.adapted t).mono (𝓕.le t) le_rfl
  have hA'_nonneg : ∀ t ω, 0 ≤ A' t ω := fun t ω => by
    have h : A' 0 ω ≤ A' t ω := hA'_inc.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA'_inc.zero ω] at h
  have hAfin : ∀ᵐ ω ∂P, terminalValue A' ω < ⊤ :=
    terminalValue_lt_top_ae_of_hasIntegrableLimit hA'_inc.mono hA'_meas hA'_limit
  have hAinf_int : Integrable (processLimit A') P :=
    integrable_processLimit_of_hasIntegrableLimit hA'_inc.mono hA'_nonneg hA'_meas hA'_limit
  have hBound_int : Integrable (fun ω => C * processLimit A' ω) P := hAinf_int.const_mul C
  refine tendsto_integral_of_dominated_convergence
    (F := fun n ω => ∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω))
    (f := fun ω => ∫ s, N s ω ∂pathMeasure (fun t => A' t ω))
    (fun ω => C * processLimit A' ω)
    (fun n => aestronglyMeasurable_dyadic_right_integral hA'_inc hA'_limit hN_int hN_cad hC hNbdd n)
    hBound_int ?_ (tendsto_right_stieltjes_integral_ae hA'_inc hA'_limit hN_cad hNbdd)
  intro n
  filter_upwards [hAfin, hNbdd] with ω hfinω hbddω
  have hAle : ∀ t : ℝ≥0, 0 ≤ A' t ω ∧ A' t ω ≤ processLimit A' ω := by
    intro t
    refine ⟨hA'_nonneg t ω, ?_⟩
    have ht : ENNReal.ofReal (A' t ω) ≤ terminalValue A' ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A' s ω)) t
    exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
  exact abs_integral_le_mul_processLimit (hA'_inc.mono ω) (hA'_inc.isRightContinuous ω)
    (hA'_inc.zero ω) hC hAle (fun t => hbddω (rightDyadicClamp n t))

/-! ### Naturality of the increasing process -/

private lemma integral_jump_eq_zero_of_dyadic {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) (hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P)
    (hD : IsClassD 𝓕 P X) {ξ α : Ω → ℝ} (hξ : Integrable ξ P) (hα : Integrable α P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (ξ ω)))
    {M : ℝ≥0 → Ω → ℝ} (hM_mart : Martingale M 𝓕 P)
    (hM_ver : ∀ t, M t =ᵐ[P] P[ξ - α | 𝓕 t])
    {A' : ℝ≥0 → Ω → ℝ} (hA'_inc : IsIncreasingProcess 𝓕 A')
    (hA'_limit : HasIntegrableLimit P A')
    (hA'_indist : Indistinguishable P (fun t ω => X t ω - M t ω) A')
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hweak : ∀ g : Ω → ℝ, MemLp g ∞ P →
      Tendsto (fun m => ∫ ω, gridAInf 𝓕 P X (φ m) ω * g ω ∂P) atTop
        (𝓝 (∫ ω, α ω * g ω ∂P)))
    {N : ℝ≥0 → Ω → ℝ} (hN : IsBoundedCadlagMartingale 𝓕 P N) :
    ∫ ω, stieltjesIntegral (fun t ω => pathJump (fun s => N s ω) t) A' ω ∂P = 0 := by
  obtain ⟨Ninf, C, hNinf_int, hN_ver, hNlim, hNbdd, hNinf_bdd⟩ :=
    exists_limit_of_bounded_martingale hN
  have hC_nonneg : 0 ≤ C := by
    by_contra hC
    have hC_lt : C < 0 := lt_of_not_ge hC
    have h1 : ∀ᵐ ω ∂P, (0 : ℝ) ≤ C :=
      hNbdd.mono fun ω hω => (abs_nonneg _).trans (hω 0)
    rw [ae_iff] at h1
    have hset : {ω : Ω | ¬ ((0 : ℝ) ≤ C)} = (Set.univ : Set Ω) := by
      ext ω
      simp [not_le, hC_lt]
    rw [hset, measure_univ] at h1
    norm_num at h1
  have hN_int : ∀ t, Integrable (N t) P := fun t => hN.martingale.integrable t
  have hN_mart : Martingale N 𝓕 P := hN.martingale
  have hN_cad : ∀ᵐ ω ∂P, IsCadlag fun t => N t ω := hN.isCadlag
  have hNinf_norm : ∀ᵐ ω ∂P, ‖Ninf ω‖ ≤ C :=
    hNinf_bdd.mono fun ω hω => by rwa [Real.norm_eq_abs]
  have hNinf_memLp : MemLp Ninf ∞ P :=
    MemLp.of_bound hNinf_int.aestronglyMeasurable C hNinf_norm
  have hA'_meas : ∀ t, Measurable (A' t) := fun t =>
    (hA'_inc.adapted t).mono (𝓕.le t) le_rfl
  have hA'_nonneg : ∀ t ω, 0 ≤ A' t ω := fun t ω => by
    have h : A' 0 ω ≤ A' t ω := hA'_inc.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA'_inc.zero ω] at h
  have hAfin : ∀ᵐ ω ∂P, terminalValue A' ω < ⊤ :=
    terminalValue_lt_top_ae_of_hasIntegrableLimit hA'_inc.mono hA'_meas hA'_limit
  have hAinf_int : Integrable (processLimit A') P :=
    integrable_processLimit_of_hasIntegrableLimit hA'_inc.mono hA'_nonneg hA'_meas hA'_limit
  have hBound_int : Integrable (fun ω => C * processLimit A' ω) P := hAinf_int.const_mul C
  let F : Ω → ℝ := fun ω => ∫ s, N s ω ∂pathMeasure (fun t => A' t ω)
  let G : Ω → ℝ := fun ω => ∫ s, Function.leftLim (fun t => N t ω) s
    ∂pathMeasure (fun t => A' t ω)
  -- Left-clamped integrals converge to the integral of the left limit.
  have hLeftTend : Tendsto (fun n : ℕ =>
      ∫ ω, (∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) ∂P)
      atTop (𝓝 (∫ ω, G ω ∂P)) :=
    tendsto_integral_left_stieltjes hA'_inc hA'_limit hN_int hN_cad hC_nonneg hNbdd
  have hLeftTendφ : Tendsto (fun m : ℕ =>
      ∫ ω, (∫ s, N (leftDyadicClamp (φ m) s) ω ∂pathMeasure (fun t => A' t ω)) ∂P)
      atTop (𝓝 (∫ ω, G ω ∂P)) := hLeftTend.comp hφ.tendsto_atTop
  have hLeftTendφ' : Tendsto (fun m : ℕ => ∫ ω, Ninf ω * gridAInf 𝓕 P X (φ m) ω ∂P)
      atTop (𝓝 (∫ ω, G ω ∂P)) := by
    refine hLeftTendφ.congr fun m => ?_
    exact left_dyadic_expectation_eq hX hXUI hξ hlim hM_mart hA'_inc hA'_limit
      hA'_indist hNinf_int hC_nonneg hNinf_bdd hN_mart hN_int hN_cad hN_ver hNbdd (φ m)
  -- Weak convergence identifies the limit with `∫ α * N_∞`.
  have hWeak : Tendsto (fun m : ℕ => ∫ ω, gridAInf 𝓕 P X (φ m) ω * Ninf ω ∂P)
      atTop (𝓝 (∫ ω, α ω * Ninf ω ∂P)) := hweak Ninf hNinf_memLp
  have hWeak' : Tendsto (fun m : ℕ => ∫ ω, Ninf ω * gridAInf 𝓕 P X (φ m) ω ∂P)
      atTop (𝓝 (∫ ω, α ω * Ninf ω ∂P)) := by
    refine hWeak.congr fun m => ?_
    exact integral_congr_ae
      (Eventually.of_forall fun ω => mul_comm (gridAInf 𝓕 P X (φ m) ω) (Ninf ω))
  have hLeft_eq : (∫ ω, G ω ∂P) = ∫ ω, α ω * Ninf ω ∂P :=
    tendsto_nhds_unique hLeftTendφ' hWeak'
  -- Right-clamped integrals converge to the integral of the process itself.
  have hRightTend : Tendsto (fun n : ℕ =>
      ∫ ω, (∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) ∂P)
      atTop (𝓝 (∫ ω, F ω ∂P)) :=
    tendsto_integral_right_stieltjes hA'_inc hA'_limit hN_int hN_cad hC_nonneg hNbdd
  have hRightTendφ : Tendsto (fun m : ℕ =>
      ∫ ω, (∫ s, N (rightDyadicClamp (φ m) s) ω ∂pathMeasure (fun t => A' t ω)) ∂P)
      atTop (𝓝 (∫ ω, F ω ∂P)) := hRightTend.comp hφ.tendsto_atTop
  have hRightTendφ' : Tendsto (fun _ : ℕ => ∫ ω, Ninf ω * processLimit A' ω ∂P)
      atTop (𝓝 (∫ ω, F ω ∂P)) := by
    refine hRightTendφ.congr fun m => ?_
    exact right_dyadic_expectation_eq hX hM_mart hA'_inc hA'_limit hA'_indist
      hNinf_int hC_nonneg hNinf_bdd hN_int hN_cad hN_ver hNbdd (φ m)
  have hRight_eq : (∫ ω, F ω ∂P) = ∫ ω, Ninf ω * processLimit A' ω ∂P :=
    tendsto_nhds_unique hRightTendφ' tendsto_const_nhds
  have hPinf_eq : (∫ ω, Ninf ω * processLimit A' ω ∂P) = ∫ ω, Ninf ω * α ω ∂P :=
    expectation_Ninf_mul_processLimit hX hXUI hD hξ hα hlim hM_ver hA'_inc hA'_limit
      hA'_indist hNinf_int hC_nonneg hNinf_bdd hN_int hN_ver hNbdd hNlim
  have hTarget_eq : (∫ ω, Ninf ω * α ω ∂P) = ∫ ω, α ω * Ninf ω ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  have hEqFG : (∫ ω, G ω ∂P) = ∫ ω, F ω ∂P := by
    rw [hLeft_eq, ← hTarget_eq, ← hPinf_eq, ← hRight_eq]
  -- Integrability in `ω` of both limits.
  have hG_meas : AEStronglyMeasurable G P := by
    have hseq : ∀ n : ℕ, AEStronglyMeasurable (fun ω =>
        ∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) P :=
      fun n => aestronglyMeasurable_dyadic_left_integral hA'_inc hA'_limit hN_int hN_cad
        hC_nonneg hNbdd n
    have hconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
        ∫ s, N (leftDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) atTop (𝓝 (G ω)) :=
      tendsto_left_stieltjes_integral_ae hA'_inc hA'_limit hN_cad hNbdd
    exact (aemeasurable_of_tendsto_metrizable_ae'
      (fun n => (hseq n).aemeasurable) hconv).aestronglyMeasurable
  have hF_meas : AEStronglyMeasurable F P := by
    have hseq : ∀ n : ℕ, AEStronglyMeasurable (fun ω =>
        ∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) P :=
      fun n => aestronglyMeasurable_dyadic_right_integral hA'_inc hA'_limit hN_int hN_cad
        hC_nonneg hNbdd n
    have hconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
        ∫ s, N (rightDyadicClamp n s) ω ∂pathMeasure (fun t => A' t ω)) atTop (𝓝 (F ω)) :=
      tendsto_right_stieltjes_integral_ae hA'_inc hA'_limit hN_cad hNbdd
    exact (aemeasurable_of_tendsto_metrizable_ae'
      (fun n => (hseq n).aemeasurable) hconv).aestronglyMeasurable
  have hAle_of : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ A' t ω ∧ A' t ω ≤ processLimit A' ω := by
    filter_upwards [hAfin] with ω hfinω
    intro t
    refine ⟨hA'_nonneg t ω, ?_⟩
    have ht : ENNReal.ofReal (A' t ω) ≤ terminalValue A' ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A' s ω)) t
    exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1 ht
  have hG_bound : ∀ᵐ ω ∂P, ‖G ω‖ ≤ C * processLimit A' ω := by
    filter_upwards [hAle_of, hN_cad, hNbdd] with ω hAleω hcadω hbddω
    exact abs_integral_le_mul_processLimit (hA'_inc.mono ω) (hA'_inc.isRightContinuous ω)
      (hA'_inc.zero ω) hC_nonneg hAleω
      (fun t => abs_leftLim_le_of_isCadlag hcadω hbddω t)
  have hF_bound : ∀ᵐ ω ∂P, ‖F ω‖ ≤ C * processLimit A' ω := by
    filter_upwards [hAle_of, hNbdd] with ω hAleω hbddω
    exact abs_integral_le_mul_processLimit (hA'_inc.mono ω) (hA'_inc.isRightContinuous ω)
      (hA'_inc.zero ω) hC_nonneg hAleω hbddω
  have hG_int : Integrable G P := Integrable.mono' hBound_int hG_meas hG_bound
  have hF_int : Integrable F P := Integrable.mono' hBound_int hF_meas hF_bound
  -- Pathwise subtraction of the left limit.
  have hpathwise : ∀ᵐ ω ∂P,
      stieltjesIntegral (fun t ω => pathJump (fun s => N s ω) t) A' ω = F ω - G ω := by
    filter_upwards [hAle_of, hN_cad, hNbdd] with ω hAleω hcadω hbddω
    let a : ℝ≥0 → ℝ := fun t => A' t ω
    let b : ℝ≥0 → ℝ := fun t => N t ω
    have hμfin : IsFiniteMeasure (pathMeasure a) :=
      pathMeasure_isFiniteMeasure (hA'_inc.mono ω) hAleω
    have hb_meas : AEStronglyMeasurable b (pathMeasure a) :=
      aestronglyMeasurable_of_isCadlag (hA'_inc.mono ω) hcadω
    have hleft_meas : AEStronglyMeasurable (Function.leftLim b) (pathMeasure a) :=
      aestronglyMeasurable_leftLim_of_isCadlag (hA'_inc.mono ω) hcadω
    have hb_int : Integrable b (pathMeasure a) :=
      Integrable.mono' (integrable_const C) hb_meas
        (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hbddω s)
    have hleft_int : Integrable (Function.leftLim b) (pathMeasure a) :=
      Integrable.mono' (integrable_const C) hleft_meas
        (Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs]
          exact abs_leftLim_le_of_isCadlag hcadω hbddω s)
    have hsub := integral_sub hb_int hleft_int
    rw [stieltjesIntegral]
    have hfun : (fun t : ℝ≥0 => pathJump (fun s => N s ω) t) =
        fun t => b t - Function.leftLim b t := by
      funext t
      rfl
    rw [hfun]
    have hFω : F ω = ∫ s, b s ∂pathMeasure a := rfl
    have hGω : G ω = ∫ s, Function.leftLim b s ∂pathMeasure a := rfl
    rw [hFω, hGω]
    exact hsub
  calc
    ∫ ω, stieltjesIntegral (fun t ω => pathJump (fun s => N s ω) t) A' ω ∂P
        = ∫ ω, (F ω - G ω) ∂P := integral_congr_ae hpathwise
    _ = (∫ ω, F ω ∂P) - (∫ ω, G ω ∂P) := integral_sub hF_int hG_int
    _ = 0 := by
      rw [show (∫ ω, G ω ∂P) = ∫ ω, F ω ∂P from hEqFG]
      exact sub_self _

/-- [kallenberg2021], Lemma 10.7: a right-continuous sub-martingale of class (D) is almost surely
the sum of a uniformly integrable martingale and of a natural increasing process. The value `X_0` is
arbitrary. -/
theorem exists_martingale_add_isNatural {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) (hD : IsClassD 𝓕 P X) :
    ∃ M A : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P ∧ UniformIntegrable M 1 P ∧ (∀ ω, IsCadlag fun t ↦ M t ω) ∧
      IsNatural 𝓕 P A ∧ Indistinguishable P X fun t ω ↦ M t ω + A t ω := by
  have hXUI : UniformIntegrable (fun t : ℝ≥0 => X t) 1 P := uniformIntegrable_of_classD hD
  have hposUI : UniformIntegrable (fun t ω => (X t ω)⁺) 1 P :=
    uniformIntegrable_pos_part hXUI
  have hTF := Kallenberg.submartingale_uniformIntegrable_posPart_tfae hX hrc
  obtain ⟨ξ, hξ_int, hξ_lim, _⟩ := (hTF.out 1 2).mp hposUI
  obtain ⟨φ, α, hφ, hα_meas, hα_int, hweak⟩ :=
    exists_weak_limit_gridAInf hX hXUI hD hξ_int hξ_lim
  obtain ⟨M, hM_mart, hM_UI, hM_cad, hM_ver⟩ :=
    exists_cadlag_condExp_martingale h𝓕 (hξ_int.sub hα_int)
  obtain ⟨A', hA'_inc, hA'_limit, hA'_indist⟩ :=
    exists_isIncreasingProcess_version h𝓕 hX hXUI hD hξ_int hα_int hξ_lim hrc
      hM_mart hM_cad hM_ver hφ hweak
  have hA'_natural : IsNatural 𝓕 P A' := by
    refine ⟨hA'_inc, hA'_limit, fun N hN => ?_⟩
    exact integral_jump_eq_zero_of_dyadic hX hXUI hD hξ_int hα_int hξ_lim hM_mart hM_ver
      hA'_inc hA'_limit hA'_indist hφ hweak hN
  have h_indist : Indistinguishable P X fun t ω => M t ω + A' t ω := by
    filter_upwards [hA'_indist] with ω hω
    intro t
    have ht := hω t
    linarith
  exact ⟨M, A', hM_mart, hM_UI, hM_cad, hA'_natural, h_indist⟩

end Kallenberg.Internal.Compensator
