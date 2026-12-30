/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.BridgePaths
public import Kallenberg.Internal.Exchangeability.InvarianceLawChecks
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Probability.StrongLaw

/-! # The dyadic approximation of an exchangeable process on `[0, 1]`

Let `X` be an exchangeable process on `[0, 1]` and let `τ 0, τ 1, …` be independent uniform times,
independent of `X`. The process with the jumps `X ((j + 1) / 2ⁿ) - X (j / 2ⁿ)` at the times `τ j`,
for `j < 2ⁿ`, approximates `X` in law.
* `dyadicTime`: the times `j / 2ⁿ`.
* `dyadicCount`: the number of the `j < 2ⁿ` with `τ j ≤ t`. By the strong law of large numbers,
  `dyadicCount n t τ / 2ⁿ → t`.
* `identDistrib_dyadicSum_grid`: by exchangeability, the approximation has the finite dimensional
  laws of `X` at the times `dyadicCount n t τ / 2ⁿ`.
* `tendsto_integral_cexp_dyadicSum`: the convergence of the characteristic functions of the finite
  dimensional laws. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### The number of the uniform times before a given time -/

/-- The number of indices `j < 2^n` with `τ_j ≤ t`. -/
noncomputable def dyadicCount (n : ℕ) (t : I) (τ : ℕ → I) : ℕ :=
  ((Finset.range (2 ^ n)).filter fun j ↦ τ j ≤ t).card

private noncomputable def intervalIndicator (t : I) (x : I) : ℝ :=
  (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) x

private lemma measurable_intervalIndicator (t : I) : Measurable (intervalIndicator t) :=
  measurable_const.indicator measurableSet_Iic

private lemma dyadicCount_le (n : ℕ) (t : I) (τ : ℕ → I) : dyadicCount n t τ ≤ 2 ^ n := by
  simpa [dyadicCount] using Finset.card_filter_le (Finset.range (2 ^ n)) (fun j ↦ τ j ≤ t)

private lemma dyadicCount_eq_sum {n : ℕ} {t : I} {τ : ℕ → I} :
    (dyadicCount n t τ : ℝ) =
      ∑ j ∈ Finset.range (2 ^ n), intervalIndicator t (τ j) := by
  classical
  rw [dyadicCount]
  have h : ∑ j ∈ Finset.range (2 ^ n), intervalIndicator t (τ j) =
      ∑ j ∈ Finset.range (2 ^ n), if τ j ≤ t then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : τ j ≤ t <;> simp [intervalIndicator, Set.indicator, hj]
  rw [h, Finset.sum_boole]

private lemma integral_intervalIndicator (t : I) :
    ∫ x : I, intervalIndicator t x ∂(volume : Measure I) = (t : ℝ) := by
  simp only [intervalIndicator]
  exact integral_indicator_Iic_unitInterval t

/-- The empirical proportion of indices `j < 2^n` with `τ_j ≤ t` converges in probability to `t`. -/
theorem tendstoInMeasure_dyadicCount_div (t : I) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
      (fun n τ ↦ (dyadicCount n t τ : ℝ) / (2 : ℝ) ^ n) atTop (fun _ => (t : ℝ)) := by
  classical
  let μ : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  let B : ℕ → (ℕ → I) → ℝ := fun j τ ↦ intervalIndicator t (τ j)
  have hBmeas : ∀ j, Measurable (B j) := fun j =>
    (measurable_intervalIndicator t).comp (measurable_pi_apply j)
  have hBbound : ∀ j τ, ‖B j τ‖ ≤ 1 := by
    intro j τ
    rw [Real.norm_eq_abs, abs_le]
    by_cases h : τ j ≤ t
    · simp [B, intervalIndicator, Set.indicator, h]
    · simp [B, intervalIndicator, Set.indicator, h]
  have hBint : Integrable (B 0) μ :=
    Integrable.of_bound (hBmeas 0).aestronglyMeasurable 1 (Eventually.of_forall (hBbound 0))
  have hcoord : iIndepFun (fun (j : ℕ) (τ : ℕ → I) ↦ τ j) μ := isUniformFamily_infinitePi.iIndepFun
  have hBindep : Pairwise (Function.onFun (fun x y => x ⟂ᵢ[μ] y) B) := by
    intro i j hij
    exact (hcoord.comp (fun _ => intervalIndicator t) (fun _ => measurable_intervalIndicator t)).indepFun hij
  have hcoordLaw : ∀ j, HasLaw (fun τ : ℕ → I ↦ τ j) volume μ := isUniformFamily_infinitePi.hasLaw
  have hBlaw : ∀ j, HasLaw (B j) (volume.map (intervalIndicator t)) μ := fun j =>
    (hasLaw_map (measurable_intervalIndicator t).aemeasurable).comp (hcoordLaw j)
  have hBident : ∀ j, IdentDistrib (B j) (B 0) μ μ := fun j =>
    ⟨(hBlaw j).aemeasurable, (hBlaw 0).aemeasurable, (hBlaw j).map_eq.trans (hBlaw 0).map_eq.symm⟩
  have hBintegral : ∫ τ, B 0 τ ∂μ = (t : ℝ) := by
    have hφmeas : Measurable (fun τ : ℕ → I => τ (0 : ℕ)) := measurable_pi_apply 0
    have h1 : ∫ y : I, intervalIndicator t y ∂(μ.map fun τ : ℕ → I => τ (0 : ℕ)) =
        ∫ τ, intervalIndicator t (τ 0) ∂μ :=
      integral_map (μ := μ) hφmeas.aemeasurable (measurable_intervalIndicator t).aestronglyMeasurable
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure I)) 0).map_eq] at h1
    rw [← h1, integral_intervalIndicator]
  have hSL := strong_law_ae (μ := μ) B hBint hBindep hBident
  have h2ntop : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hae : ∀ᵐ τ ∂μ,
      Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ * ∑ j ∈ Finset.range (2 ^ n), B j τ) atTop
        (𝓝 (t : ℝ)) := by
    filter_upwards [hSL] with τ hτ
    rw [hBintegral] at hτ
    simpa [Function.comp_def, Nat.cast_pow] using hτ.comp h2ntop
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun τ : ℕ → I => ((2 : ℝ) ^ n)⁻¹ * ∑ j ∈ Finset.range (2 ^ n), B j τ) μ := by
    intro n
    exact (((Finset.measurable_fun_sum _ fun j _ => hBmeas j).const_mul _).aestronglyMeasurable)
  have htm := tendstoInMeasure_of_tendsto_ae hmeas hae
  refine htm.congr (fun n => ?_) (EventuallyEq.rfl)
  filter_upwards with τ
  have hsum := dyadicCount_eq_sum (n := n) (t := t) (τ := τ)
  simp only [B]
  rw [← hsum]
  field_simp [pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)]

/-! ### Dyadic times -/

/-- The dyadic time `min (r / 2^n) 1` in `[0, 1]`. -/
noncomputable def dyadicTime (n r : ℕ) : I :=
  ⟨min ((r : ℝ) / (2 : ℝ) ^ n) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

/-- The value of the dyadic time `r / 2ⁿ`, for `r ≤ 2ⁿ`. -/
theorem coe_dyadicTime_of_le {n r : ℕ} (hr : r ≤ 2 ^ n) : (dyadicTime n r : ℝ) = r / 2 ^ n := by
  have h : (r : ℝ) / 2 ^ n ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hr)
  exact min_eq_left h

/-- The dyadic time of index `0` is `0`. -/
theorem dyadicTime_zero (n : ℕ) : dyadicTime n 0 = 0 :=
  Subtype.ext (by rw [coe_dyadicTime_of_le (Nat.zero_le _)]; simp)

/-- The dyadic time of index `2ⁿ` is `1`. -/
theorem dyadicTime_two_pow (n : ℕ) : dyadicTime n (2 ^ n) = 1 :=
  Subtype.ext (by rw [coe_dyadicTime_of_le le_rfl]; simp)

/-- The dyadic times of a given order are nondecreasing. -/
theorem dyadicTime_mono (n : ℕ) : Monotone (dyadicTime n) := fun i j h ↦
  Subtype.mk_le_mk.2 (min_le_min_right _ (by gcongr))

/-- The dyadic count `τ ↦ dyadicCount n t τ` is measurable. -/
theorem measurable_dyadicCount (n : ℕ) (t : I) :
    Measurable (fun τ : ℕ → I => dyadicCount n t τ) := by
  classical
  apply measurable_to_countable'
  intro r
  have hsum_meas : Measurable (fun τ : ℕ → I =>
      ∑ j ∈ Finset.range (2 ^ n), intervalIndicator t (τ j)) := by
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    exact (measurable_intervalIndicator t).comp (measurable_pi_apply j)
  have hset : {τ : ℕ → I | dyadicCount n t τ = r} =
      (fun τ : ℕ → I => ∑ j ∈ Finset.range (2 ^ n), intervalIndicator t (τ j)) ⁻¹' {(r : ℝ)} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← dyadicCount_eq_sum, h]
    · intro h
      have hc : (dyadicCount n t τ : ℝ) = (r : ℝ) := by
        rw [dyadicCount_eq_sum, h]
      exact_mod_cast hc
  change MeasurableSet {τ : ℕ → I | dyadicCount n t τ = r}
  rw [hset]
  exact hsum_meas (measurableSet_singleton (r : ℝ))

private lemma measurable_dyadicTime (n : ℕ) :
    Measurable (dyadicTime n : ℕ → I) :=
  measurable_of_countable _

/-- The random dyadic time `τ ↦ dyadicTime n (dyadicCount n t τ)` is measurable. -/
theorem measurable_dyadicTime_dyadicCount (n : ℕ) (t : I) :
    Measurable (fun τ : ℕ → I => dyadicTime n (dyadicCount n t τ)) :=
  (measurable_dyadicTime n).comp (measurable_dyadicCount n t)

/-- The random dyadic time `dyadicTime n (dyadicCount n t τ)` converges in probability to `t`. -/
theorem tendstoInMeasure_dyadicTime_dyadicCount (t : I) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
      (fun n τ => dyadicTime n (dyadicCount n t τ)) atTop (fun _ => t) := by
  have h := tendstoInMeasure_dyadicCount_div t
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  refine (h ε hε).congr fun n => ?_
  have hset : {τ : ℕ → I | ε ≤ dist (dyadicTime n (dyadicCount n t τ)) t} =
      {τ : ℕ → I | ε ≤ dist ((dyadicCount n t τ : ℝ) / (2 : ℝ) ^ n) (t : ℝ)} := by
    ext τ
    simp only [Set.mem_ofPred_eq]
    have hN := dyadicCount_le n t τ
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, coe_dyadicTime_of_le hN]
  rw [hset]

/-- For measurable `X`, the function `p ↦ X (dyadicTime n (dyadicCount n t p.2)) p.1` is measurable.
-/
theorem measurable_apply_dyadicTime_dyadicCount {Ω : Type*} {m : MeasurableSpace Ω}
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : I → Ω → E} (hXm : ∀ s, Measurable (X s)) (n : ℕ) (t : I) :
    Measurable (fun p : Ω × (ℕ → I) => X (dyadicTime n (dyadicCount n t p.2)) p.1) := by
  classical
  let U : Finset ℕ := Finset.range (2 ^ n + 1)
  have hUmeas : ∀ r : ℕ, MeasurableSet {τ : ℕ → I | dyadicCount n t τ = r} :=
    fun r => (measurable_dyadicCount n t) (measurableSet_singleton r)
  let S : ℕ → Set (Ω × (ℕ → I)) := fun r => {p | dyadicCount n t p.2 = r}
  have hfun : (fun p : Ω × (ℕ → I) => X (dyadicTime n (dyadicCount n t p.2)) p.1) =
      fun p => ∑ r ∈ U, (S r).indicator (fun p => X (dyadicTime n r) p.1) p := by
    funext p
    have hN : dyadicCount n t p.2 ∈ U := by
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (dyadicCount_le n t p.2))
    rw [Finset.sum_eq_single (dyadicCount n t p.2)]
    · simp [S, Set.indicator]
    · intro r _ hr
      have hne : dyadicCount n t p.2 ≠ r := fun h => hr h.symm
      simp [S, Set.indicator, hne]
    · intro h
      exact absurd hN h
  rw [hfun]
  refine Finset.measurable_fun_sum _ fun r _ => ?_
  have hbase : Measurable (fun p : Ω × (ℕ → I) => X (dyadicTime n r) p.1) :=
    (hXm (dyadicTime n r)).comp measurable_fst
  have hset : MeasurableSet (S r) := (hUmeas r).preimage measurable_snd
  exact hbase.indicator hset

/-- If `X` is continuous in probability, then the values of `X` at the random times
`dyadicTime n (dyadicCount n t τ)` converge in probability to `X t`, on the product space. -/
theorem tendstoInMeasure_apply_dyadicTime_dyadicCount {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X : I → Ω → E}
    (hX : IsContinuousInProbability X P) (hXm : ∀ s, Measurable (X s)) (t : I) :
    TendstoInMeasure (P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)))
      (fun n p => X (dyadicTime n (dyadicCount n t p.2)) p.1) atTop (fun p => X t p.1) := by
  classical
  let μ : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  have hT : TendstoInMeasure μ (fun n τ => dyadicTime n (dyadicCount n t τ)) atTop (fun _ => t) :=
    tendstoInMeasure_dyadicTime_dyadicCount t
  rw [tendstoInMeasure_iff_dist] at hT ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rw [eventually_atTop]
  by_cases hηtop : η = ⊤
  · exact ⟨0, fun n _ => by simp [hηtop]⟩
  have hηpos : (0 : ℝ≥0∞) < η := hη
  have hhalfpos : (0 : ℝ≥0∞) < η / 2 := ENNReal.div_pos hηpos.ne' (by norm_num)
  have hηfin : η ≠ ⊤ := hηtop
  -- Continuity at t gives a radius δ where the bad-set probability is at most η/2.
  have hcont := hX t
  rw [tendstoInMeasure_iff_dist] at hcont
  have hcont_nhds : Tendsto (fun s : I => P {ω | ε ≤ dist (X s ω) (X t ω)}) (𝓝 t) (𝓝 0) :=
    hcont ε hε
  rw [ENNReal.tendsto_nhds_zero] at hcont_nhds
  have hgood := hcont_nhds (η / 2) hhalfpos
  rw [Metric.eventually_nhds_iff] at hgood
  obtain ⟨δ, hδpos, hδ⟩ := hgood
  -- Random dyadic times converge to t in probability.
  have hbd := hT δ hδpos
  rw [ENNReal.tendsto_nhds_zero] at hbd
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbd (η / 2) hhalfpos)
  refine ⟨N, fun n hn => ?_⟩
  let T : ℕ → (ℕ → I) → I := fun m τ => dyadicTime m (dyadicCount m t τ)
  let g : I → ℝ≥0∞ := fun s => P {ω | ε ≤ dist (X s ω) (X t ω)}
  let A : Set (Ω × (ℕ → I)) := {p | ε ≤ dist (X (T n p.2) p.1) (X t p.1)}
  have hAmeas : MeasurableSet A := by
    have hjoint : Measurable (fun p : Ω × (ℕ → I) => X (T n p.2) p.1) :=
      measurable_apply_dyadicTime_dyadicCount hXm n t
    have hother : Measurable (fun p : Ω × (ℕ → I) => X t p.1) :=
      (hXm t).comp measurable_fst
    exact measurableSet_le measurable_const (hjoint.dist hother)
  have hAeq : (P.prod μ) A = ∫⁻ τ, g (T n τ) ∂μ := by
    rw [Measure.prod_apply_symm hAmeas]
    refine lintegral_congr fun τ => ?_
    rfl
  have hg_le_one : ∀ s : I, g s ≤ 1 := by
    intro s
    calc g s ≤ P Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  let B : Set (ℕ → I) := {τ | dist (T n τ) t < δ}
  have hBmeas : MeasurableSet B := by
    have hTmeas : Measurable (T n) := measurable_dyadicTime_dyadicCount n t
    exact measurableSet_lt ((hTmeas.dist measurable_const)) measurable_const
  have hBcompl_meas : MeasurableSet Bᶜ := hBmeas.compl
  have hBcompl_le : μ Bᶜ ≤ η / 2 := by
    have hset : Bᶜ = {τ | δ ≤ dist (T n τ) t} := by
      ext τ
      simp [B, not_lt]
    rw [hset]
    exact hN n hn
  have hpoint : ∀ τ, g (T n τ) ≤ (η / 2) * B.indicator (fun _ => (1 : ℝ≥0∞)) τ +
      (1 : ℝ≥0∞) * Bᶜ.indicator (fun _ => (1 : ℝ≥0∞)) τ := by
    intro τ
    by_cases hτ : τ ∈ B
    · have hgd : g (T n τ) ≤ η / 2 := by
        exact hδ (by simpa [B] using hτ)
      simp [Set.indicator, hτ, hgd]
    · have hgd : g (T n τ) ≤ 1 := hg_le_one _
      simp [Set.indicator, hτ, hgd]
  have hint_le : ∫⁻ τ, g (T n τ) ∂μ ≤
      ∫⁻ τ, ((η / 2) * B.indicator (fun _ => (1 : ℝ≥0∞)) τ +
        (1 : ℝ≥0∞) * Bᶜ.indicator (fun _ => (1 : ℝ≥0∞)) τ) ∂μ :=
    lintegral_mono hpoint
  have hint_eval : ∫⁻ τ, ((η / 2) * B.indicator (fun _ => (1 : ℝ≥0∞)) τ +
        (1 : ℝ≥0∞) * Bᶜ.indicator (fun _ => (1 : ℝ≥0∞)) τ) ∂μ =
      (η / 2) * μ B + μ Bᶜ := by
    rw [lintegral_add_left (f := fun τ => (η / 2) * B.indicator (fun _ => (1 : ℝ≥0∞)) τ)
      (g := fun τ => (1 : ℝ≥0∞) * Bᶜ.indicator (fun _ => (1 : ℝ≥0∞)) τ)
      (measurable_const.mul (measurable_const.indicator hBmeas))]
    rw [lintegral_const_mul (η / 2) (measurable_const.indicator hBmeas),
      lintegral_const_mul (1 : ℝ≥0∞) (measurable_const.indicator hBcompl_meas)]
    rw [lintegral_indicator hBmeas (fun _ => (1 : ℝ≥0∞)),
      lintegral_indicator hBcompl_meas (fun _ => (1 : ℝ≥0∞))]
    simp
  have hμB_le : μ B ≤ 1 := by
    calc μ B ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hmain : (P.prod μ) A ≤ η := by
    rw [hAeq]
    calc ∫⁻ τ, g (T n τ) ∂μ
        ≤ (η / 2) * μ B + μ Bᶜ := hint_le.trans_eq hint_eval
      _ ≤ (η / 2) * 1 + η / 2 := by gcongr
      _ = η := by
        rw [mul_one, ENNReal.add_halves]
  simpa [A, T, g, μ] using hmain

/-! ### Permutations that map initial segments to given sets -/

private lemma exists_perm_image_eq_finset {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (hcard : A.card = B.card) :
    ∃ π : Equiv.Perm α, π '' (A : Set α) = (B : Set α) := by
  classical
  let e : ↥A ≃ ↥B := Finset.equivOfCardEq hcard
  have hcard' : Fintype.card ↥A = Fintype.card ↥B := by
    simpa [Fintype.card_coe] using hcard
  have hcompl : Fintype.card ↥(Aᶜ : Set α) = Fintype.card ↥(Bᶜ : Set α) := by
    exact Fintype.card_compl_eq_card_compl (p := (· ∈ A)) (q := (· ∈ B)) hcard'
  let e' : ↥(Aᶜ : Set α) ≃ ↥(Bᶜ : Set α) := Fintype.equivOfCardEq hcompl
  let eA : ↥(A : Set α) ⊕ ↥(Aᶜ : Set α) ≃ α := Equiv.Set.sumCompl (A : Set α)
  let eB : ↥(B : Set α) ⊕ ↥(Bᶜ : Set α) ≃ α := Equiv.Set.sumCompl (B : Set α)
  let π : Equiv.Perm α := eA.symm.trans ((Equiv.sumCongr e e').trans eB)
  refine ⟨π, ?_⟩
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h2 : eB (Sum.inl (e ⟨a, ha⟩)) = ((e ⟨a, ha⟩ : ↥B) : α) :=
      Equiv.Set.sumCompl_apply_inl (B : Set α) (e ⟨a, ha⟩)
    have hπa : π a = (e ⟨a, ha⟩ : α) := by
      simpa [π, eA, Equiv.Set.sumCompl_symm_apply_of_mem ha] using h2
    rw [hπa]
    exact (e ⟨a, ha⟩).2
  · intro hx
    let a : ↥A := e.symm ⟨x, hx⟩
    refine ⟨a.1, a.2, ?_⟩
    have h2 : eB (Sum.inl (e a)) = ((e a : ↥B) : α) :=
      Equiv.Set.sumCompl_apply_inl (B : Set α) (e a)
    have hπa : π a.1 = (e a : α) := by
      simpa [π, eA, Equiv.Set.sumCompl_symm_apply_of_mem a.2] using h2
    rw [hπa]
    have : e a = ⟨x, hx⟩ := by simp [a]
    rw [this]

private lemma card_filter_compl_subtype {α : Type*} [Fintype α] [DecidableEq α]
    {A0 A : Finset α} (h0 : A0 ⊆ A) :
    (Finset.univ.filter (fun x : ↥(A0ᶜ : Set α) => (x : α) ∈ A)).card = A.card - A0.card := by
  classical
  have h1 : (Finset.univ.filter (fun x : ↥(A0ᶜ : Set α) => (x : α) ∈ A)).card =
      Fintype.card {x : ↥(A0ᶜ : Set α) // (x : α) ∈ A} := by
    simpa using (Fintype.card_subtype (fun x : ↥(A0ᶜ : Set α) => (x : α) ∈ A)).symm
  have h2 : Fintype.card {x : ↥(A0ᶜ : Set α) // (x : α) ∈ A} = (A \ A0).card := by
    let f : {x : ↥(A0ᶜ : Set α) // (x : α) ∈ A} → ↥(A \ A0) := fun x =>
      ⟨x.1.1, Finset.mem_sdiff.mpr ⟨x.2, x.1.2⟩⟩
    let g : ↥(A \ A0) → {x : ↥(A0ᶜ : Set α) // (x : α) ∈ A} := fun y =>
      ⟨⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩, (Finset.mem_sdiff.mp y.2).1⟩
    have hfg : Function.LeftInverse g f := by
      intro x; ext; rfl
    have hgf : Function.RightInverse g f := by
      intro y; ext; rfl
    calc Fintype.card {x : ↥(A0ᶜ : Set α) // (x : α) ∈ A}
        = Fintype.card ↥(A \ A0) := Fintype.card_congr (Equiv.mk f g hfg hgf)
      _ = (A \ A0).card := Fintype.card_coe _
  rw [h1, h2, Finset.card_sdiff]
  have hdiff : (A0 ∩ A).card = A0.card := by
    have : A0 ∩ A = A0 := Finset.inter_eq_left.mpr h0
    rw [this]
  rw [hdiff]

private lemma exists_perm_image_eq_finset_fixing {α : Type*} [Fintype α] [DecidableEq α]
    (A0 A B : Finset α) (hA0A : A0 ⊆ A) (hA0B : A0 ⊆ B) (hcard : A.card = B.card) :
    ∃ π : Equiv.Perm α, (∀ x ∈ A0, π x = x) ∧ π '' (A : Set α) = (B : Set α) := by
  classical
  let A' : Finset ↥(A0ᶜ : Set α) := Finset.univ.filter (fun x => (x : α) ∈ A)
  let B' : Finset ↥(A0ᶜ : Set α) := Finset.univ.filter (fun x => (x : α) ∈ B)
  have hcard' : A'.card = B'.card := by
    rw [show A'.card = A.card - A0.card from card_filter_compl_subtype hA0A,
      show B'.card = B.card - A0.card from card_filter_compl_subtype hA0B, hcard]
  obtain ⟨σ', hσ'⟩ := exists_perm_image_eq_finset A' B' hcard'
  let eA : ↥(A0 : Set α) ⊕ ↥(A0ᶜ : Set α) ≃ α := Equiv.Set.sumCompl (A0 : Set α)
  let σ : Equiv.Perm α := eA.symm.trans ((Equiv.sumCongr (Equiv.refl ↥(A0 : Set α)) σ').trans eA)
  have hfix : ∀ x ∈ A0, σ x = x := by
    intro x hx
    have h2 : eA (Sum.inl (⟨x, hx⟩ : ↥(A0 : Set α))) = x :=
      Equiv.Set.sumCompl_apply_inl (A0 : Set α) ⟨x, hx⟩
    have hσx : σ x = x := by
      simpa [σ, eA, Equiv.Set.sumCompl_symm_apply_of_mem hx] using h2
    exact hσx
  refine ⟨σ, hfix, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hxA, rfl⟩
    by_cases hx0 : x ∈ A0
    · rw [hfix x hx0]
      exact hA0B hx0
    · have hx0' : x ∉ (A0 : Set α) := by simpa using hx0
      have hx' : (⟨x, hx0'⟩ : ↥(A0ᶜ : Set α)) ∈ A' := by
        simp only [A', Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using hxA
      have hmem_set : σ' ⟨x, hx0'⟩ ∈ (B' : Set ↥(A0ᶜ : Set α)) := by
        rw [← hσ']
        exact ⟨⟨x, hx0'⟩, hx', rfl⟩
      have hmem : σ' ⟨x, hx0'⟩ ∈ B' := by simpa using hmem_set
      have h2 : eA (Sum.inr (σ' ⟨x, hx0'⟩)) = ((σ' ⟨x, hx0'⟩ : ↥(A0ᶜ : Set α)) : α) :=
        Equiv.Set.sumCompl_apply_inr (A0 : Set α) (σ' ⟨x, hx0'⟩)
      have hσx : σ x = (σ' ⟨x, hx0'⟩ : α) := by
        simpa [σ, eA, Equiv.Set.sumCompl_symm_apply_of_notMem hx0'] using h2
      rw [hσx]
      have hB : ((σ' ⟨x, hx0'⟩ : ↥(A0ᶜ : Set α)) : α) ∈ B := by
        simpa using (Finset.mem_filter.mp hmem).2
      exact hB
  · intro hyB
    by_cases hy0 : y ∈ A0
    · refine ⟨y, hA0A hy0, ?_⟩
      exact hfix y hy0
    · have hy0' : y ∉ (A0 : Set α) := by simpa using hy0
      have hy' : (⟨y, hy0'⟩ : ↥(A0ᶜ : Set α)) ∈ B' := by
        simp only [B', Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using hyB
      have hmem_set : (⟨y, hy0'⟩ : ↥(A0ᶜ : Set α)) ∈ σ' '' (A' : Set ↥(A0ᶜ : Set α)) := by
        rw [hσ']
        simpa using hy'
      obtain ⟨x, hxA', hσx⟩ := hmem_set
      refine ⟨x.1, ?_, ?_⟩
      · simpa using (Finset.mem_filter.mp hxA').2
      · have h2 : eA (Sum.inr (σ' x)) = ((σ' x : ↥(A0ᶜ : Set α)) : α) :=
          Equiv.Set.sumCompl_apply_inr (A0 : Set α) (σ' x)
        have hσ : σ x.1 = (σ' x : α) := by
          simpa [σ, eA, Equiv.Set.sumCompl_symm_apply_of_notMem x.2] using h2
        rw [hσ]
        exact congrArg Subtype.val hσx

private def finPrefix (M r : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun j => (j : ℕ) < r

private lemma card_finPrefix {M r : ℕ} (hr : r ≤ M) : (finPrefix M r).card = r := by
  classical
  have h1 : (finPrefix M r).card = Fintype.card {j : Fin M // (j : ℕ) < r} := by
    simp only [finPrefix]
    simpa using (Fintype.card_subtype (fun j : Fin M => (j : ℕ) < r)).symm
  have h2 : Fintype.card {j : Fin M // (j : ℕ) < r} = Fintype.card (Fin r) := by
    refine Fintype.card_congr ?_
    exact { toFun := fun j => ⟨j.1.val, j.2⟩,
            invFun := fun i => ⟨⟨i.1, lt_of_lt_of_le i.2 hr⟩, i.2⟩,
            left_inv := fun j => by ext; rfl,
            right_inv := fun i => by ext; rfl }
  rw [h1, h2, Fintype.card_fin]

private lemma image_trans_perm {α : Type*} (e f : Equiv.Perm α) (s : Set α) : (e.trans f) '' s = f '' (e '' s) := by
  rw [Equiv.coe_trans, Set.image_comp]

private lemma exists_perm_prefix_eq_finsets {M : ℕ} :
    ∀ (K : ℕ) (S : Fin K → Finset (Fin M)),
      (∀ i j, i ≤ j → S i ⊆ S j) →
      ∃ π : Equiv.Perm (Fin M), ∀ k : Fin K,
        π '' (finPrefix M (S k).card : Set (Fin M)) = (S k : Set (Fin M)) := by
  classical
  intro K
  induction K with
  | zero =>
      intro S hmono
      exact ⟨1, fun k => Fin.elim0 k⟩
  | succ K ih =>
      intro S hmono
      let S0 : Fin K → Finset (Fin M) := Fin.init S
      let T : Finset (Fin M) := S (Fin.last K)
      have hmono0 : ∀ i j : Fin K, i ≤ j → S0 i ⊆ S0 j := by
        intro i j hij
        exact hmono i.castSucc j.castSucc (by simpa using hij)
      obtain ⟨π₀, hπ₀⟩ := ih S0 hmono0
      let A0 : Finset (Fin M) := if h : K = 0 then ∅ else S0 ⟨K - 1, by omega⟩
      have hA0T : A0 ⊆ T := by
        by_cases hK : K = 0
        · simp [A0, hK]
        · have h1 : S0 ⟨K - 1, by omega⟩ ⊆ T := by
            refine hmono (Fin.castSucc ⟨K - 1, by omega⟩) (Fin.last K) ?_
            simp [Fin.le_def]
          simpa [A0, hK] using h1
      have hTcard_le : T.card ≤ M := by
        simpa [Fintype.card_fin] using Finset.card_le_univ T
      let P_last : Finset (Fin M) := finPrefix M T.card
      have hPlast_card : P_last.card = T.card := card_finPrefix hTcard_le
      let Q : Finset (Fin M) := P_last.image π₀
      have hQcard : Q.card = T.card := by
        rw [Finset.card_image_of_injective _ π₀.injective, hPlast_card]
      have hA0Q : A0 ⊆ Q := by
        by_cases hK : K = 0
        · simp [A0, hK]
        · have hA0eq : A0 = S0 ⟨K - 1, by omega⟩ := by simp [A0, hK]
          have hcard_le : (S0 ⟨K - 1, by omega⟩).card ≤ T.card := by
            rw [← hA0eq]
            exact Finset.card_le_card hA0T
          have hsub_prefix : finPrefix M (S0 ⟨K - 1, by omega⟩).card ⊆ P_last := by
            intro x hx
            simp only [finPrefix, P_last, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact lt_of_lt_of_le hx hcard_le
          have hsub_image : (finPrefix M (S0 ⟨K - 1, by omega⟩).card).image π₀ ⊆ Q :=
            Finset.image_subset_image hsub_prefix
          have hA0eq : A0 = S0 ⟨K - 1, by omega⟩ := by simp [A0, hK]
          rw [hA0eq]
          have hπprev := hπ₀ ⟨K - 1, by omega⟩
          have himg : (S0 ⟨K - 1, by omega⟩ : Set (Fin M)) =
              π₀ '' (finPrefix M (S0 ⟨K - 1, by omega⟩).card : Set (Fin M)) := hπprev.symm
          have hset : (S0 ⟨K - 1, by omega⟩ : Set (Fin M)) ⊆ (Q : Set (Fin M)) := by
            rw [himg]
            have := Finset.coe_subset.mpr hsub_image
            rw [Finset.coe_image] at this
            exact this
          exact Finset.coe_subset.mp hset
      obtain ⟨σ, hfix, hσQ⟩ := exists_perm_image_eq_finset_fixing A0 Q T hA0Q hA0T (by rw [hQcard])
      refine ⟨π₀.trans σ, fun k => ?_⟩
      by_cases hk : k = Fin.last K
      · have hk' : k = Fin.last K := hk
        subst hk'
        have hcomp : (π₀.trans σ) '' (finPrefix M (S (Fin.last K)).card : Set (Fin M)) =
            σ '' (π₀ '' (finPrefix M (S (Fin.last K)).card : Set (Fin M))) :=
          image_trans_perm π₀ σ _
        have hQeq : π₀ '' (finPrefix M T.card : Set (Fin M)) = (Q : Set (Fin M)) := by
          rw [show T.card = T.card from rfl]
          exact Finset.coe_image.symm
        rw [hcomp, hQeq, hσQ]
      · let k0 : Fin K := k.castPred hk
        have hkcast : k0.castSucc = k := Fin.castSucc_castPred k hk
        have hSeq : S k = S0 k0 := by
          rw [← hkcast]
          rfl
        have hπprev : (π₀.trans σ) '' (finPrefix M (S k).card : Set (Fin M)) =
            σ '' (π₀ '' (finPrefix M (S0 k0).card : Set (Fin M))) := by
          rw [hSeq]
          exact image_trans_perm π₀ σ _
        rw [hπprev, hπ₀ k0]
        have hSsub : S k ⊆ A0 := by
          have hKpos : 0 < K := by
            have hkval : k.val < K := by
              have := k.2
              have hne : k.val ≠ K := by
                intro h; exact hk (Fin.ext h)
              omega
            omega
          have hA0eq : A0 = S0 ⟨K - 1, by omega⟩ := by simp [A0, Nat.ne_of_gt hKpos]
          rw [hSeq, hA0eq]
          refine hmono0 k0 ⟨K - 1, by omega⟩ ?_
          simp [Fin.le_def]
          have := k0.2; omega
        have hset : σ '' (S k : Set (Fin M)) = (S k : Set (Fin M)) := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx0 : x ∈ A0 := hSsub hx
            rw [hfix x hx0]
            exact hx
          · intro hy
            exact ⟨y, hy, hfix y (hSsub hy)⟩
        exact hset

/-! ### The laws of the sums of dyadic increments -/

private lemma dist_dyadicTime (n : ℕ) (j : Fin (2 ^ n)) :
    dist (dyadicTime n (j : ℕ)) (dyadicTime n ((j : ℕ) + 1)) = (1 : ℝ) / (2 : ℝ) ^ n := by
  have hj : (j : ℕ) ≤ 2 ^ n := by omega
  have hj1 : (j : ℕ) + 1 ≤ 2 ^ n := by have := j.2; omega
  rw [Subtype.dist_eq, Real.dist_eq, coe_dyadicTime_of_le hj, coe_dyadicTime_of_le hj1]
  push_cast
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hle : (j : ℝ) / (2 : ℝ) ^ n ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ n := by
    gcongr
    norm_num
  have hnonpos : (j : ℝ) / (2 : ℝ) ^ n - ((j : ℝ) + 1) / (2 : ℝ) ^ n ≤ 0 := by
    rw [sub_nonpos]
    exact hle
  rw [abs_of_nonpos hnonpos]
  field_simp [h2.ne']
  ring

private lemma isDisjointEqualLength_dyadic (n : ℕ) :
    IsDisjointEqualLength (fun j : Fin (2 ^ n) ↦ dyadicTime n (j : ℕ))
      (fun j : Fin (2 ^ n) ↦ dyadicTime n ((j : ℕ) + 1)) ((1 : ℝ) / (2 : ℝ) ^ n) where
  le _ := dyadicTime_mono n (Nat.le_succ _)
  dist_eq j := dist_dyadicTime n j
  pairwise_disjoint _ _ hij := (dyadicTime_mono n).pairwise_disjoint_on_Ioc_succ (Fin.val_ne_of_ne hij)

private lemma isExchangeable_dyadicIncrement {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {X : I → Ω → E}
    (hX : IsExchangeableProcess X P) (n : ℕ) :
    IsExchangeable (fun (j : Fin (2 ^ n)) ω ↦
      X (dyadicTime n ((j : ℕ) + 1)) ω - X (dyadicTime n (j : ℕ)) ω) P :=
  hX.hasExchangeableIncrements (2 ^ n) (fun j : Fin (2 ^ n) ↦ dyadicTime n (j : ℕ))
    (fun j : Fin (2 ^ n) ↦ dyadicTime n ((j : ℕ) + 1)) ((1 : ℝ) / (2 : ℝ) ^ n)
    (isDisjointEqualLength_dyadic n)

private lemma identDistrib_sum_nested_prefix {M K : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {ξ : Fin M → Ω → E} (hξ : IsExchangeable ξ P)
    {S : Fin K → Finset (Fin M)} (hmono : ∀ i j, i ≤ j → S i ⊆ S j) :
    IdentDistrib (fun (ω : Ω) (k : Fin K) ↦ ∑ j ∈ S k, ξ j ω)
      (fun (ω : Ω) (k : Fin K) ↦ ∑ j ∈ finPrefix M (S k).card, ξ j ω) P P := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm_prefix_eq_finsets K S hmono
  have hξπ : IdentDistrib (fun ω (j : Fin M) ↦ ξ (π j) ω)
      (fun ω (j : Fin M) ↦ ξ j ω) P P :=
    (isExchangeable_iff_forall_perm.mp hξ) π
  let G : (Fin M → E) → (Fin K → E) := fun x k ↦ ∑ j ∈ finPrefix M (S k).card, x j
  have hGmeas : Measurable G := by
    rw [measurable_pi_iff]
    intro k
    exact Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j
  have hcomp := hξπ.comp hGmeas
  convert hcomp using 1
  · funext ω k
    simp only [Function.comp_apply, G]
    have himg : (finPrefix M (S k).card).image π = S k := by
      apply Finset.coe_injective
      rw [Finset.coe_image]
      exact hπ k
    calc ∑ j ∈ S k, ξ j ω
        = ∑ j ∈ (finPrefix M (S k).card).image π, ξ j ω := by rw [himg]
      _ = ∑ j ∈ finPrefix M (S k).card, ξ (π j) ω := by
        rw [Finset.sum_image]
        exact π.injective.injOn
  · funext ω k
    rfl

private lemma sum_finPrefix_dyadicIncrement {Ω E : Type*} [AddCommGroup E]
    (X : I → Ω → E) (n r : ℕ) (hr : r ≤ 2 ^ n) (ω : Ω) :
    ∑ j ∈ finPrefix (2 ^ n) r,
      (X (dyadicTime n ((j : ℕ) + 1)) ω - X (dyadicTime n (j : ℕ)) ω)
      = X (dyadicTime n r) ω - X (dyadicTime n 0) ω := by
  classical
  induction r with
  | zero => simp [finPrefix]
  | succ r ih =>
      have hlt : r < 2 ^ n := by omega
      have hrle : r ≤ 2 ^ n := by omega
      let j : Fin (2 ^ n) := ⟨r, hlt⟩
      have hfin : finPrefix (2 ^ n) (r + 1) = insert j (finPrefix (2 ^ n) r) := by
        ext x
        simp only [finPrefix, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, j]
        constructor
        · intro hx
          by_cases hxr : (x : ℕ) < r
          · exact Or.inr hxr
          · left
            apply Fin.ext
            change (x : ℕ) = r
            omega
        · rintro (rfl | hx)
          · simp
          · omega
      have hjnot : j ∉ finPrefix (2 ^ n) r := by
        simp [finPrefix, j]
      rw [hfin, Finset.sum_insert hjnot, ih hrle]
      rw [show ((j : Fin (2 ^ n)) : ℕ) = r from rfl]
      abel

private lemma identDistrib_dyadicSum_fiber {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X : I → Ω → E}
    (hX : IsExchangeableProcess X P) {K : ℕ} {t : Fin K → I} (ht : StrictMono t)
    (n : ℕ) (τ : ℕ → I) :
    IdentDistrib
      (fun (ω : Ω) (k : Fin K) ↦
        ∑ j ∈ (Finset.univ.filter fun j : Fin (2 ^ n) ↦ τ j ≤ t k),
          (X (dyadicTime n ((j : ℕ) + 1)) ω - X (dyadicTime n (j : ℕ)) ω))
      (fun (ω : Ω) (k : Fin K) ↦
        X (dyadicTime n ((Finset.univ.filter fun j : Fin (2 ^ n) ↦ τ j ≤ t k).card)) ω)
      P P := by
  classical
  let S : Fin K → Finset (Fin (2 ^ n)) := fun k ↦
    Finset.univ.filter fun j : Fin (2 ^ n) ↦ τ j ≤ t k
  have hmono : ∀ i j : Fin K, i ≤ j → S i ⊆ S j := by
    intro i j hij x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans (ht.monotone hij)
  let ξ : Fin (2 ^ n) → Ω → E := fun j ω ↦
    X (dyadicTime n ((j : ℕ) + 1)) ω - X (dyadicTime n (j : ℕ)) ω
  have hξ : IsExchangeable ξ P := isExchangeable_dyadicIncrement hX n
  have h1 : IdentDistrib (fun (ω : Ω) (k : Fin K) ↦ ∑ j ∈ S k, ξ j ω)
      (fun (ω : Ω) (k : Fin K) ↦ ∑ j ∈ finPrefix (2 ^ n) (S k).card, ξ j ω) P P :=
    identDistrib_sum_nested_prefix hξ hmono
  have h2 : (fun (ω : Ω) (k : Fin K) ↦ ∑ j ∈ finPrefix (2 ^ n) (S k).card, ξ j ω) =ᵐ[P]
      (fun (ω : Ω) (k : Fin K) ↦ X (dyadicTime n (S k).card) ω) := by
    filter_upwards [Filter.eventually_all.2 fun _ : Fin K ↦ hX.zero] with ω hω
    funext k
    simp only [ξ]
    have hcard : (S k).card ≤ 2 ^ n := by simpa using Finset.card_le_univ (S k)
    rw [sum_finPrefix_dyadicIncrement X n (S k).card hcard ω]
    have hzero : X (dyadicTime n 0) ω = 0 := by simpa [dyadicTime_zero] using hω k
    rw [hzero, sub_zero]
  refine ⟨h1.aemeasurable_fst, h1.aemeasurable_snd.congr h2, ?_⟩
  rw [h1.map_eq, Measure.map_congr h2]

private lemma card_filter_fin_eq_dyadicCount (n : ℕ) (t : I) (τ : ℕ → I) :
    (Finset.univ.filter (fun j : Fin (2 ^ n) ↦ τ j ≤ t)).card = dyadicCount n t τ := by
  classical
  let e : Fin (2 ^ n) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hmap : (Finset.univ.filter (fun j : Fin (2 ^ n) ↦ τ j ≤ t)).map e =
      (Finset.range (2 ^ n)).filter (fun i : ℕ ↦ τ i ≤ t) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, e]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.2, hj⟩
    · rintro ⟨hi, hτ⟩
      exact ⟨⟨i, hi⟩, hτ, rfl⟩
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map] at hcard
  rw [dyadicCount]
  exact hcard

/-- The finite dyadic approximation `Y^n_t = ∑_{j < 2^n} 1{τ_j ≤ t} • (X_{(j+1)/2^n} - X_{j/2^n})`
on `Ω × (ℕ → I)`. -/
noncomputable def dyadicSumProcess {Ω E : Type*} [AddCommGroup E] [Module ℝ E] (X : I → Ω → E) (n K : ℕ) (t : Fin K → I) :
    Ω × (ℕ → I) → (Fin K → E) :=
  fun p k ↦ ∑ j : Fin (2 ^ n),
    ((Set.Iic (t k)).indicator (fun _ ↦ (1 : ℝ)) (p.2 j)) •
      (X (dyadicTime n ((j : ℕ) + 1)) p.1 - X (dyadicTime n (j : ℕ)) p.1)

/-- The grid process `X (N^n_t / 2^n)` on `Ω × (ℕ → I)`, where `N^n_t = #{j < 2^n | τ_j ≤ t}`. -/
noncomputable def gridProcess {Ω E : Type*} (X : I → Ω → E) (n K : ℕ) (t : Fin K → I) :
    Ω × (ℕ → I) → (Fin K → E) :=
  fun p k ↦ X (dyadicTime n (dyadicCount n (t k) p.2)) p.1

/-- The dyadic sum process `Y^n` is measurable when the process `X` is measurable. -/
theorem measurable_dyadicSumProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {X : I → Ω → E} (hXm : ∀ s, Measurable (X s)) (n K : ℕ) (t : Fin K → I) :
    Measurable (dyadicSumProcess X n K t) := by
  classical
  rw [measurable_pi_iff]
  intro k
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  have hsm : Measurable (fun p : Ω × (ℕ → I) ↦
      (Set.Iic (t k)).indicator (fun _ ↦ (1 : ℝ)) (p.2 j)) := by
    have hbase : Measurable (fun x : I ↦ (Set.Iic (t k)).indicator (fun _ ↦ (1 : ℝ)) x) :=
      measurable_const.indicator measurableSet_Iic
    have harg : Measurable (fun p : Ω × (ℕ → I) ↦ p.2 j) :=
      (measurable_pi_apply (j : ℕ)).comp measurable_snd
    exact hbase.comp harg
  have hvm : Measurable (fun p : Ω × (ℕ → I) ↦
      X (dyadicTime n ((j : ℕ) + 1)) p.1 - X (dyadicTime n (j : ℕ)) p.1) :=
    ((hXm (dyadicTime n ((j : ℕ) + 1))).comp measurable_fst).sub
      ((hXm (dyadicTime n (j : ℕ))).comp measurable_fst)
  exact hsm.smul hvm

/-- The grid process `X (N^n_t / 2^n)` is measurable when the process `X` is measurable. -/
theorem measurable_gridProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {X : I → Ω → E} (hXm : ∀ s, Measurable (X s)) (n K : ℕ) (t : Fin K → I) :
    Measurable (gridProcess X n K t) := by
  rw [measurable_pi_iff]
  intro k
  exact measurable_apply_dyadicTime_dyadicCount hXm n (t k)

private lemma measurable_dyadicSumProcess_fiber {Ω : Type*} {m : MeasurableSpace Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {X : I → Ω → E} (hXm : ∀ s, Measurable (X s)) (n K : ℕ) (t : Fin K → I) (τ : ℕ → I) :
    Measurable (fun ω : Ω ↦ dyadicSumProcess X n K t (ω, τ)) := by
  classical
  change Measurable (fun ω : Ω ↦ fun k : Fin K ↦ ∑ j : Fin (2 ^ n),
    ((Set.Iic (t k)).indicator (fun _ ↦ (1 : ℝ)) (τ j)) •
      (X (dyadicTime n ((j : ℕ) + 1)) ω - X (dyadicTime n (j : ℕ)) ω))
  rw [measurable_pi_iff]
  intro k
  exact Finset.measurable_fun_sum _ fun j _ ↦
    (((hXm (dyadicTime n ((j : ℕ) + 1))).sub (hXm (dyadicTime n (j : ℕ)))).const_smul _)

private lemma measurable_gridProcess_fiber {Ω : Type*} {m : MeasurableSpace Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {X : I → Ω → E} (hXm : ∀ s, Measurable (X s)) (n K : ℕ) (t : Fin K → I) (τ : ℕ → I) :
    Measurable (fun ω : Ω ↦ gridProcess X n K t (ω, τ)) := by
  classical
  change Measurable (fun ω : Ω ↦ fun k : Fin K ↦
    X (dyadicTime n (dyadicCount n (t k) τ)) ω)
  rw [measurable_pi_iff]
  intro k
  exact hXm _

private lemma identDistrib_dyadicSum_grid_fiber {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X : I → Ω → E}
    (hX : IsExchangeableProcess X P)
    {K : ℕ} {t : Fin K → I} (ht : StrictMono t) (n : ℕ) (τ : ℕ → I) :
    IdentDistrib (fun ω : Ω ↦ dyadicSumProcess X n K t (ω, τ))
      (fun ω : Ω ↦ gridProcess X n K t (ω, τ)) P P := by
  classical
  have h := identDistrib_dyadicSum_fiber hX ht n τ
  have hleft : (fun (ω : Ω) (k : Fin K) ↦
      ∑ j ∈ (Finset.univ.filter fun j : Fin (2 ^ n) ↦ τ j ≤ t k),
        (X (dyadicTime n ((j : ℕ) + 1)) ω - X (dyadicTime n (j : ℕ)) ω))
      = (fun ω : Ω ↦ dyadicSumProcess X n K t (ω, τ)) := by
    funext ω k
    simp only [dyadicSumProcess, Finset.sum_filter, Set.indicator]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hτj : τ j ≤ t k <;> simp [hτj]
  have hright : (fun (ω : Ω) (k : Fin K) ↦
      X (dyadicTime n ((Finset.univ.filter fun j : Fin (2 ^ n) ↦ τ j ≤ t k).card)) ω)
      = (fun ω : Ω ↦ gridProcess X n K t (ω, τ)) := by
    funext ω k
    simp only [gridProcess]
    rw [card_filter_fin_eq_dyadicCount]
  rw [hleft, hright] at h
  exact h

/-- For exchangeable `X` and `t_0 < ⋯ < t_{K-1}`, the vector `(Y^n_{t_k})_k` of the values of the
dyadic approximation has the law of the vector `(X (N^n_{t_k} / 2^n))_k`. -/
theorem identDistrib_dyadicSum_grid {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X : I → Ω → E}
    (hX : IsExchangeableProcess X P) (hXm : ∀ s, Measurable (X s))
    {K : ℕ} {t : Fin K → I} (ht : StrictMono t) (n : ℕ) :
    IdentDistrib (dyadicSumProcess X n K t) (gridProcess X n K t)
      (P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)))
      (P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) := by
  classical
  let μ : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  have hdm : Measurable (dyadicSumProcess X n K t) := measurable_dyadicSumProcess hXm n K t
  have hgm : Measurable (gridProcess X n K t) := measurable_gridProcess hXm n K t
  refine ⟨hdm.aemeasurable, hgm.aemeasurable, ?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hdm hA, Measure.map_apply hgm hA]
  rw [Measure.prod_apply_symm (hdm hA), Measure.prod_apply_symm (hgm hA)]
  refine lintegral_congr fun τ ↦ ?_
  change P ((fun ω : Ω ↦ dyadicSumProcess X n K t (ω, τ)) ⁻¹' A) =
    P ((fun ω : Ω ↦ gridProcess X n K t (ω, τ)) ⁻¹' A)
  have hfib := identDistrib_dyadicSum_grid_fiber hX ht n τ
  have hmf : Measurable (fun ω : Ω ↦ dyadicSumProcess X n K t (ω, τ)) :=
    measurable_dyadicSumProcess_fiber hXm n K t τ
  have hmg : Measurable (fun ω : Ω ↦ gridProcess X n K t (ω, τ)) :=
    measurable_gridProcess_fiber hXm n K t τ
  rw [← Measure.map_apply hmf hA, ← Measure.map_apply hmg hA, hfib.map_eq]

/-- If `X` is continuous in probability, then `(X (N^n_{t_k} / 2^n))_k` converges in probability to
`(X_{t_k})_k` on the product space. -/
theorem tendstoInMeasure_gridProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X : I → Ω → E}
    (hX : IsContinuousInProbability X P) (hXm : ∀ s, Measurable (X s))
    {K : ℕ} (t : Fin K → I) :
    TendstoInMeasure (P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)))
      (fun n p ↦ gridProcess X n K t p) atTop
      (fun p (k : Fin K) ↦ X (t k) p.1) := by
  classical
  let μ : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have hcoord : ∀ k : Fin K, Tendsto (fun n : ℕ ↦
      (P.prod μ) {p : Ω × (ℕ → I) | ε / 2 ≤ dist (gridProcess X n K t p k) (X (t k) p.1)})
      atTop (𝓝 0) := by
    intro k
    have hk := tendstoInMeasure_apply_dyadicTime_dyadicCount hX hXm (t k)
    rw [tendstoInMeasure_iff_dist] at hk
    exact hk (ε / 2) hε2
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin K)) (fun k _ ↦ hcoord k)
  simp only [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) (fun n ↦ ?_)
  calc (P.prod μ) {p : Ω × (ℕ → I) |
        ε ≤ dist (gridProcess X n K t p) (fun k ↦ X (t k) p.1)}
      ≤ (P.prod μ) (⋃ k : Fin K, {p : Ω × (ℕ → I) |
          ε / 2 ≤ dist (gridProcess X n K t p k) (X (t k) p.1)}) := by
        refine measure_mono ?_
        intro p hp
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
        have hp' : ε ≤ dist (gridProcess X n K t p) (fun k : Fin K ↦ X (t k) p.1) := hp
        have hdist : dist (gridProcess X n K t p) (fun k : Fin K ↦ X (t k) p.1) ≤ ε / 2 := by
          rw [dist_pi_le_iff (by positivity)]
          exact fun k ↦ (hnot k).le
        linarith
    _ ≤ ∑ k : Fin K, (P.prod μ) {p : Ω × (ℕ → I) |
          ε / 2 ≤ dist (gridProcess X n K t p k) (X (t k) p.1)} := by
        simpa using measure_biUnion_finset_le (Finset.univ : Finset (Fin K))
          (fun k : Fin K ↦ {p : Ω × (ℕ → I) |
            ε / 2 ≤ dist (gridProcess X n K t p k) (X (t k) p.1)})

/-- For exchangeable `X`, the characteristic functions of the finite dimensional laws of the dyadic
approximation converge: for `t_0 < ⋯ < t_{K-1}` and vectors `u_k`, the expectation of
`exp (i ∑_k ⟨u_k, Y^n_{t_k}⟩)` tends to that of `exp (i ∑_k ⟨u_k, X_{t_k}⟩)`. -/
theorem tendsto_integral_cexp_dyadicSum {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : I → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsExchangeableProcess X P) (hXm : ∀ s, Measurable (X s))
    {K : ℕ} {t : Fin K → I} (ht : StrictMono t) (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦
      ∫ p, Complex.exp (Complex.I * ((∑ k : Fin K,
          inner ℝ (u k) (dyadicSumProcess X n K t p k) : ℝ) : ℂ))
        ∂(P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))))
      atTop (𝓝 (∫ ω, Complex.exp (Complex.I * ((∑ k : Fin K,
          inner ℝ (u k) (X (t k) ω) : ℝ) : ℂ)) ∂P)) := by
  classical
  let μ : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  let φ : (Fin K → EuclideanSpace ℝ (Fin d)) →ᵇ ℂ :=
    { toFun := fun y ↦ Complex.exp (Complex.I * ((∑ k : Fin K, inner ℝ (u k) (y k) : ℝ) : ℂ))
      continuous_toFun := by
        refine Complex.continuous_exp.comp (continuous_const.mul ?_)
        exact Complex.continuous_ofReal.comp
          (continuous_finsetSum Finset.univ fun k _ ↦
            continuous_const.inner (continuous_apply k))
      map_bounded' := by
        refine ⟨2, fun x y ↦ ?_⟩
        have hnorm : ∀ z : Fin K → EuclideanSpace ℝ (Fin d),
            ‖Complex.exp (Complex.I * ((∑ k : Fin K, inner ℝ (u k) (z k) : ℝ) : ℂ))‖ = 1 := by
          intro z
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        calc dist (Complex.exp (Complex.I * ((∑ k : Fin K, inner ℝ (u k) (x k) : ℝ) : ℂ)))
              (Complex.exp (Complex.I * ((∑ k : Fin K, inner ℝ (u k) (y k) : ℝ) : ℂ)))
            = ‖Complex.exp (Complex.I * ((∑ k : Fin K, inner ℝ (u k) (x k) : ℝ) : ℂ)) -
                Complex.exp (Complex.I * ((∑ k : Fin K, inner ℝ (u k) (y k) : ℝ) : ℂ))‖ :=
              dist_eq_norm _ _
          _ ≤ ‖Complex.exp (Complex.I * ((∑ k : Fin K, inner ℝ (u k) (x k) : ℝ) : ℂ))‖ +
                ‖Complex.exp (Complex.I * ((∑ k : Fin K, inner ℝ (u k) (y k) : ℝ) : ℂ))‖ :=
              norm_sub_le _ _
          _ = 2 := by rw [hnorm x, hnorm y]; norm_num }
  have hgrid_conv : TendstoInMeasure (P.prod μ)
      (fun n p ↦ gridProcess X n K t p) atTop (fun p (k : Fin K) ↦ X (t k) p.1) :=
    tendstoInMeasure_gridProcess hX.isContinuousInProbability hXm t
  have hgrid_meas : ∀ n : ℕ, AEMeasurable (fun p : Ω × (ℕ → I) ↦ gridProcess X n K t p) (P.prod μ) :=
    fun n ↦ (measurable_gridProcess hXm n K t).aemeasurable
  have hlim_meas : Measurable (fun p : Ω × (ℕ → I) ↦ fun k : Fin K ↦ X (t k) p.1) := by
    rw [measurable_pi_iff]
    intro k
    exact (hXm (t k)).comp measurable_fst
  have hdist := hgrid_conv.tendstoInDistribution hgrid_meas
  have hchar := (tendstoInDistribution_iff_forall_integral_rclike_tendsto (𝕜 := ℂ)
    hgrid_meas hlim_meas.aemeasurable).mp hdist φ
  have hint_eq : ∀ n : ℕ,
      ∫ p, φ (dyadicSumProcess X n K t p) ∂(P.prod μ) =
        ∫ p, φ (gridProcess X n K t p) ∂(P.prod μ) := fun n ↦ by
    exact ((identDistrib_dyadicSum_grid hX hXm ht n).comp φ.continuous.measurable).integral_eq
  have hconv_dyadic : Tendsto (fun n : ℕ ↦
      ∫ p, φ (dyadicSumProcess X n K t p) ∂(P.prod μ)) atTop
      (𝓝 (∫ p, φ (fun k : Fin K ↦ X (t k) p.1) ∂(P.prod μ))) := by
    refine hchar.congr' (Eventually.of_forall fun n ↦ ?_)
    exact (hint_eq n).symm
  have hgmeas : Measurable (fun ω : Ω ↦ φ (fun k : Fin K ↦ X (t k) ω)) := by
    refine φ.continuous.measurable.comp ?_
    rw [measurable_pi_iff]
    intro k
    exact hXm (t k)
  have hlim_eq : ∫ p, φ (fun k : Fin K ↦ X (t k) p.1) ∂(P.prod μ) =
      ∫ ω, φ (fun k : Fin K ↦ X (t k) ω) ∂P := by
    have h1 := integral_map (μ := P.prod μ) (φ := Prod.fst)
      (f := fun ω : Ω ↦ φ (fun k : Fin K ↦ X (t k) ω))
      (measurePreserving_fst (μ := P) (ν := μ)).aemeasurable hgmeas.aestronglyMeasurable
    rw [(measurePreserving_fst (μ := P) (ν := μ)).map_eq] at h1
    simpa [Function.comp_def] using h1.symm
  rw [hlim_eq] at hconv_dyadic
  simpa [φ, μ] using hconv_dyadic

end Kallenberg.Internal.Exchangeability
