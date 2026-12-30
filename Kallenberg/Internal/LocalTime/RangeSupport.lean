/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.BrownianRange
public import Kallenberg.Internal.StochasticCalculus.TimeChangeCrossing
import all Kallenberg.Internal.StochasticCalculus.TimeChangeCrossing

import Kallenberg.LocalTime.LevelRegularity
import Kallenberg.LocalTime.SpatialApproximation
import Kallenberg.LocalTime.TanakaFormula
import Kallenberg.BrownianCalculus.TimeChange
import Kallenberg.BrownianCalculus.DefinitionChecks
import Kallenberg.Internal.BrownianCalculus.InfiniteClockTimeChange
import Kallenberg.Internal.BrownianCalculus.BrownianLinear
import Kallenberg.Internal.BrownianCalculus.Covariation
import Kallenberg.StochasticCalculus.CovariationChecks
import Kallenberg.StochasticCalculus.IntegrationByParts
import Kallenberg.StochasticCalculus.QuadraticVariation
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.BrownianCalculus.IdentityPath
import Kallenberg.Brownian.StrongMarkov
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.Internal.LocalTime.UniformLocalTimeLevels
import Kallenberg.Internal.LocalTime.OccupationDensityFormula
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-! # Auxiliary results: Time change and descent to the original space

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.MartingaleRange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- The occupation measure of `M` for the clock `Q` is the translate by `M 0` of the occupation
measure of a time-changed process `B0` for the identity clock. -/
private lemma occupationMeasure_translate
    {Ω Ω' : Type*} {M : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Ω → ℝ} {B0 : ℝ≥0 → Ω' → ℝ} {ω : Ω} {ω' : Ω'}
    (hQmono : Monotone fun t => Q t ω) (hQ0 : Q 0 ω = 0)
    (hQcont : Continuous fun t => Q t ω)
    (hB0cont : Continuous fun t => B0 t ω')
    (hDDS : ∀ t, M t ω = B0 ((Q t ω).toNNReal) ω' + M 0 ω) :
    ∀ t : ℝ≥0,
      clockOccupationMeasure M Q t ω =
        (clockOccupationMeasure B0 (fun s _ => (s : ℝ)) ((Q t ω).toNNReal) ω').map
          (fun y => y + M 0 ω) := by
  let θ : ℝ≥0 → ℝ≥0 := fun t => (Q t ω).toNNReal
  let z : ℝ := M 0 ω
  have hQnn : ∀ t, 0 ≤ Q t ω := fun t => by
    rw [← hQ0]
    exact hQmono zero_le
  have hQeq : (fun t => Q t ω) = fun t => (θ t : ℝ) := by
    funext t
    exact (Real.coe_toNNReal _ (hQnn t)).symm
  have hθmono : Monotone θ := fun a b hab => Real.toNNReal_mono (hQmono hab)
  have hθcont : Continuous θ := continuous_real_toNNReal.comp hQcont
  have hθrc : IsRightContinuous θ := hθcont.isRightContinuous
  have hθ0 : θ 0 = 0 := by simp [θ, hQ0]
  have hflat : ∀ s u : ℝ≥0, (∀ r < s, θ r ≤ u) → u ≤ θ s → (u : ℝ) = (θ s : ℝ) := by
    intro s u hbelow hle
    have hus : u = θ s := by
      rcases eq_or_lt_of_le (zero_le (a := s)) with h0 | hpos
      · rw [← h0] at hle ⊢
        rw [hθ0] at hle ⊢
        exact le_antisymm hle zero_le
      · have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
        have hlim : Tendsto θ (𝓝[<] s) (𝓝 (θ s)) :=
          (hθcont.tendsto s).mono_left nhdsWithin_le_nhds
        have hle' : θ s ≤ u :=
          le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr => hbelow r hr)
        exact le_antisymm hle hle'
    rw [hus]
  have hmap := Kallenberg.Internal.StochasticCalculus.map_restrict_pathMeasure_comp_timeChange
    (τ := θ) (x := fun u : ℝ≥0 => (u : ℝ))
    hθmono hθrc NNReal.continuous_coe NNReal.coe_mono hflat
  intro t
  unfold clockOccupationMeasure
  rw [hQeq]
  have hm1 : Measurable (fun u : ℝ≥0 => B0 u ω' + z) := hB0cont.measurable.add_const z
  have hm2 : Measurable (fun y : ℝ => y + z) := measurable_id.add_const z
  calc
    ((pathMeasure fun s : ℝ≥0 => (θ s : ℝ)).restrict (Set.Ioc 0 t)).map (fun s => M s ω)
        = ((pathMeasure fun s : ℝ≥0 => (θ s : ℝ)).restrict (Set.Ioc 0 t)).map
            (fun s => B0 (θ s) ω' + z) := by
          congr 1
          funext s
          exact hDDS s
    _ = (Measure.map θ ((pathMeasure fun s : ℝ≥0 => (θ s : ℝ)).restrict (Set.Ioc 0 t))).map
            (fun u => B0 u ω' + z) := by
          rw [Measure.map_map hm1 hθcont.measurable]
          rfl
    _ = ((pathMeasure fun u : ℝ≥0 => (u : ℝ)).restrict (Set.Ioc 0 (θ t))).map
            (fun u => B0 u ω' + z) := by
          rw [hmap t]
    _ = (((pathMeasure fun u : ℝ≥0 => (u : ℝ)).restrict (Set.Ioc 0 (θ t))).map
            (fun u => B0 u ω')).map (fun y => y + z) := by
          rw [Measure.map_map hm2 hB0cont.measurable]
          rfl
    _ = (clockOccupationMeasure B0 (fun s _ => (s : ℝ)) (θ t) ω').map (fun y => y + z) := rfl

/-- Equality of occupation measures of `Ico` sets under the time change. -/
private lemma occupationMeasure_real_Ico_translate
    {Ω Ω' : Type*} {M : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Ω → ℝ} {B0 : ℝ≥0 → Ω' → ℝ} {ω : Ω} {ω' : Ω'}
    (hQmono : Monotone fun t => Q t ω) (hQ0 : Q 0 ω = 0)
    (hQcont : Continuous fun t => Q t ω)
    (hB0cont : Continuous fun t => B0 t ω')
    (hDDS : ∀ t, M t ω = B0 ((Q t ω).toNNReal) ω' + M 0 ω)
    (x h : ℝ) (t : ℝ≥0) :
    (clockOccupationMeasure M Q t ω).real (Set.Ico x (x + h)) =
      (clockOccupationMeasure B0 (fun s _ => (s : ℝ)) ((Q t ω).toNNReal) ω').real
        (Set.Ico (x - M 0 ω) (x - M 0 ω + h)) := by
  have hμ := occupationMeasure_translate hQmono hQ0 hQcont hB0cont hDDS t
  let z : ℝ := M 0 ω
  have hf : Measurable (fun y : ℝ => y + z) := measurable_id.add_const z
  rw [hμ, Measure.real_def, Measure.real_def, Measure.map_apply hf measurableSet_Ico]
  have hpre : (fun y : ℝ => y + z) ⁻¹' Set.Ico x (x + h) = Set.Ico (x - z) (x - z + h) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Ico]
    constructor <;> intro hy <;> constructor <;> linarith [hy.1, hy.2]
  rw [hpre]

/-- Simultaneous identification of the local time fields of `M` and of its Brownian time change. -/
private lemma localTime_eq_of_timeChange
    {Ω Ω' : Type*} {M : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Ω → ℝ} {B0 : ℝ≥0 → Ω' → ℝ}
    {L : ℝ → ℝ≥0 → Ω → ℝ} {L' : ℝ → ℝ≥0 → Ω' → ℝ}
    {ω : Ω} {ω' : Ω'}
    (hQmono : Monotone fun t => Q t ω) (hQ0 : Q 0 ω = 0)
    (hQcont : Continuous fun t => Q t ω)
    (hB0cont : Continuous fun t => B0 t ω')
    (hDDS : ∀ t, M t ω = B0 ((Q t ω).toNNReal) ω' + M 0 ω)
    (hLlimM : ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) =>
        h⁻¹ * (clockOccupationMeasure M Q t ω).real (Set.Ico x (x + h)))
        (fun t => L x t ω) (𝓝[>] 0) (Set.Iic T))
    (hLlimB : ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) =>
        h⁻¹ * (clockOccupationMeasure B0 (fun s _ => (s : ℝ)) t ω').real (Set.Ico x (x + h)))
        (fun t => L' x t ω') (𝓝[>] 0) (Set.Iic T)) :
    ∀ (x : ℝ) (t : ℝ≥0), L x t ω = L' (x - M 0 ω) ((Q t ω).toNNReal) ω' := by
  intro x t
  let z : ℝ := M 0 ω
  let θt : ℝ≥0 := (Q t ω).toNNReal
  have hMlim : Tendsto (fun h : ℝ => h⁻¹ * (clockOccupationMeasure M Q t ω).real (Set.Ico x (x + h)))
      (𝓝[>] 0) (𝓝 (L x t ω)) :=
    (hLlimM x t).tendsto_at (Set.mem_Iic.mpr le_rfl)
  have hBlim : Tendsto (fun h : ℝ => h⁻¹ * (clockOccupationMeasure B0 (fun s _ => (s : ℝ)) θt ω').real
      (Set.Ico (x - z) ((x - z) + h))) (𝓝[>] 0) (𝓝 (L' (x - z) θt ω')) :=
    (hLlimB (x - z) θt).tendsto_at (Set.mem_Iic.mpr le_rfl)
  have hseq : (fun h : ℝ => h⁻¹ * (clockOccupationMeasure M Q t ω).real (Set.Ico x (x + h))) =
      fun h : ℝ => h⁻¹ * (clockOccupationMeasure B0 (fun s _ => (s : ℝ)) θt ω').real
        (Set.Ico (x - z) ((x - z) + h)) := by
    funext h
    rw [occupationMeasure_real_Ico_translate hQmono hQ0 hQcont hB0cont hDDS x h t]
  rw [hseq] at hMlim
  exact tendsto_nhds_unique hMlim hBlim

/-- Positivity of the local time forces the path to take values both below and above the level. -/
private lemma ae_pos_imp_exists_lt_and_lt
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hL : IsSemimartingaleLocalTimeField 𝓕 P M L) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (t : ℝ≥0), 0 < L x t ω →
      (∃ s ≤ t, M s ω < x) ∧ (∃ v ≤ t, x < M v ω) := by
  have hcont := Kallenberg.ae_continuous_uncurry_of_isSemimartingaleLocalTimeField h𝓕 hM hL
  have hzero := Kallenberg.ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓕 hL
  have havoid := Kallenberg.Internal.LocalTime.ae_forall_eq_of_forall_ne_of_isSemimartingaleLocalTimeField h𝓕 hL
  filter_upwards [hcont, hzero, havoid] with ω hcontω hzeroω havoidω x t hpos
  have hnotlow : ¬ (∃ s ≤ t, M s ω < x) → False := by
    intro hno
    push Not at hno
    have hLzero : ∀ y < x, L y t ω = 0 := by
      intro y hyx
      have havoid_y : ∀ s ∈ Set.Icc (0 : ℝ≥0) t, M s ω ≠ y := by
        intro s hs hEq
        have hxs : x ≤ M s ω := hno s hs.2
        linarith
      rw [havoidω y 0 t zero_le havoid_y, (hzeroω.1 y).1]
    have hseq : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using (tendsto_const_nhds (x := x) : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).sub h1
    have hval : ∀ n : ℕ, L (x - 1 / ((n : ℝ) + 1)) t ω = 0 := by
      intro n
      apply hLzero
      have hpos' : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hlim : Tendsto (fun n : ℕ => L (x - 1 / ((n : ℝ) + 1)) t ω) atTop (𝓝 (L x t ω)) := by
      have hpair : Tendsto (fun n : ℕ => (x - 1 / ((n : ℝ) + 1), t)) atTop (𝓝 (x, t)) := by
        simpa [nhds_prod_eq] using hseq.prodMk (tendsto_const_nhds (x := t))
      exact (hcontω.tendsto (x, t)).comp hpair
    have hconst : Tendsto (fun n : ℕ => L (x - 1 / ((n : ℝ) + 1)) t ω) atTop (𝓝 0) := by
      simpa only [hval] using (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))
    have : L x t ω = 0 := tendsto_nhds_unique hlim hconst
    linarith
  have hnothigh : ¬ (∃ v ≤ t, x < M v ω) → False := by
    intro hno
    push Not at hno
    have hLzero : ∀ y > x, L y t ω = 0 := by
      intro y hyx
      have havoid_y : ∀ s ∈ Set.Icc (0 : ℝ≥0) t, M s ω ≠ y := by
        intro s hs hEq
        have hxs : M s ω ≤ x := hno s hs.2
        linarith
      rw [havoidω y 0 t zero_le havoid_y, (hzeroω.1 y).1]
    have hseq : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using (tendsto_const_nhds (x := x) : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).add h1
    have hval : ∀ n : ℕ, L (x + 1 / ((n : ℝ) + 1)) t ω = 0 := by
      intro n
      apply hLzero
      have hpos' : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hlim : Tendsto (fun n : ℕ => L (x + 1 / ((n : ℝ) + 1)) t ω) atTop (𝓝 (L x t ω)) := by
      have hpair : Tendsto (fun n : ℕ => (x + 1 / ((n : ℝ) + 1), t)) atTop (𝓝 (x, t)) := by
        simpa [nhds_prod_eq] using hseq.prodMk (tendsto_const_nhds (x := t))
      exact (hcontω.tendsto (x, t)).comp hpair
    have hconst : Tendsto (fun n : ℕ => L (x + 1 / ((n : ℝ) + 1)) t ω) atTop (𝓝 0) := by
      simpa only [hval] using (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))
    have : L x t ω = 0 := tendsto_nhds_unique hlim hconst
    linarith
  exact ⟨by by_contra h; exact hnotlow h, by by_contra h; exact hnothigh h⟩

/-- A small rational time below a given upper point where a continuous function stays below a level.
-/
private lemma exists_rat_lt_of_continuous_lt {f : ℝ≥0 → ℝ} {s u : ℝ≥0} {c : ℝ}
    (hf : ContinuousAt f s) (hsc : f s < c) (hsu : s < u) :
    ∃ r : ℚ≥0, (r : ℝ≥0) < u ∧ f (r : ℝ≥0) < c := by
  rcases eq_or_lt_of_le (zero_le (a := s)) with hs0 | hspos
  · exact ⟨0, by simpa [← hs0] using hsu, by simpa [← hs0] using hsc⟩
  · have hsR : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hspos
    have hsuR : (s : ℝ) < (u : ℝ) := NNReal.coe_lt_coe.mpr hsu
    have huR : (0 : ℝ) < (u : ℝ) := lt_trans hsR hsuR
    have hev : ∀ᶠ x in 𝓝 s, f x < c := hf.eventually (Iio_mem_nhds hsc)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1 hev
    let ε : ℝ := min (δ / 2) (min ((s : ℝ) / 2) (((u : ℝ) - (s : ℝ)) / 2))
    have hεpos : 0 < ε := by
      simp only [ε, lt_min_iff]
      exact ⟨by linarith, by positivity, by linarith⟩
    let a : ℝ := max 0 ((s : ℝ) - ε)
    let b : ℝ := min (u : ℝ) ((s : ℝ) + ε)
    have hab : a < b := by
      simp only [a, b, max_lt_iff, lt_min_iff]
      exact ⟨⟨huR, by linarith⟩, by linarith, by linarith⟩
    obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
    have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp (le_of_lt (lt_of_le_of_lt (le_max_left (0 : ℝ) ((s : ℝ) - ε)) hqa))
    let qnn : ℚ≥0 := ⟨q, hq0⟩
    have hcoeq : ((qnn : ℝ≥0) : ℝ) = (q : ℝ) := (map_nnratCast NNReal.toRealHom qnn).trans rfl
    have hqeq : Real.toNNReal (q : ℝ) = (qnn : ℝ≥0) := by
      ext
      rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 hq0)]
      exact hcoeq.symm
    refine ⟨qnn, ?_, ?_⟩
    · have hq_lt_b : (q : ℝ) < (u : ℝ) := lt_of_lt_of_le hqb (min_le_left _ _)
      exact NNReal.coe_lt_coe.mp (by rw [hcoeq]; exact hq_lt_b)
    · have hq_s : |(q : ℝ) - (s : ℝ)| < δ := by
        have hlow : (s : ℝ) - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right (0 : ℝ) ((s : ℝ) - ε)) hqa
        have hhigh : (q : ℝ) < (s : ℝ) + ε := lt_of_lt_of_le hqb (min_le_right _ _)
        have hεδ : ε ≤ δ / 2 := min_le_left _ _
        rw [abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hdist : dist (Real.toNNReal (q : ℝ)) s < δ := by
        rw [NNReal.dist_eq]
        have hcoe : (Real.toNNReal (q : ℝ) : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (Rat.cast_nonneg.2 hq0)
        rw [hcoe]
        simpa [Real.dist_eq] using hq_s
      have hkey : f (Real.toNNReal (q : ℝ)) < c := hδ hdist
      rwa [hqeq] at hkey

/-- A small rational time below a given upper point where a continuous function stays above a level.
-/
private lemma exists_rat_gt_of_continuous_gt {f : ℝ≥0 → ℝ} {s u : ℝ≥0} {c : ℝ}
    (hf : ContinuousAt f s) (hsc : c < f s) (hsu : s < u) :
    ∃ r : ℚ≥0, (r : ℝ≥0) < u ∧ c < f (r : ℝ≥0) := by
  obtain ⟨r, hr, hfr⟩ :=
    exists_rat_lt_of_continuous_lt (f := fun x => -f x) (c := -c) hf.neg (by linarith) hsu
  exact ⟨r, hr, by linarith⟩

/-- A rational time strictly between a lower point and a time where a continuous function stays
below a level. -/
private lemma exists_rat_lt_between_of_continuous_lt {f : ℝ≥0 → ℝ} {t lo : ℝ≥0} {c : ℝ}
    (hf : ContinuousAt f t) (hftc : f t < c) (hlot : lo < t) :
    ∃ r : ℚ≥0, lo < (r : ℝ≥0) ∧ (r : ℝ≥0) < t ∧ f (r : ℝ≥0) < c := by
  have hloR : (lo : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hlot
  have htposR : (0 : ℝ) < (t : ℝ) := lt_of_le_of_lt lo.coe_nonneg hloR
  have hev : ∀ᶠ x in 𝓝 t, f x < c := hf.eventually (Iio_mem_nhds hftc)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1 hev
  let ε : ℝ := min (δ / 2) (((t : ℝ) - (lo : ℝ)) / 2)
  have hεpos : 0 < ε := by
    simp only [ε, lt_min_iff]
    exact ⟨by linarith, by linarith⟩
  have hlo_lt : (lo : ℝ) < (t : ℝ) - ε := by
    have hε : ε ≤ ((t : ℝ) - (lo : ℝ)) / 2 := min_le_right _ _
    linarith
  have ha_lt_t : max (lo : ℝ) ((t : ℝ) - ε) < (t : ℝ) := by
    rw [max_lt_iff]
    exact ⟨hloR, by linarith⟩
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn ha_lt_t
  have hq0 : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp (le_of_lt (lt_of_le_of_lt (le_trans lo.coe_nonneg (le_max_left (lo : ℝ) ((t : ℝ) - ε))) hqa))
  let qnn : ℚ≥0 := ⟨q, hq0⟩
  have hcoeq : ((qnn : ℝ≥0) : ℝ) = (q : ℝ) := (map_nnratCast NNReal.toRealHom qnn).trans rfl
  refine ⟨qnn, ?_, ?_, ?_⟩
  · have h1 : (lo : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left (lo : ℝ) ((t : ℝ) - ε)) hqa
    exact NNReal.coe_lt_coe.mp (by rw [hcoeq]; exact h1)
  · have h2 : (q : ℝ) < (t : ℝ) := hqb
    exact NNReal.coe_lt_coe.mp (by rw [hcoeq]; exact h2)
  · have hdist : dist (Real.toNNReal (q : ℝ)) t < δ := by
      rw [NNReal.dist_eq]
      have hcoe : (Real.toNNReal (q : ℝ) : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (Rat.cast_nonneg.2 hq0)
      rw [hcoe]
      have hlow : (t : ℝ) - (q : ℝ) < ε := by
        have h1 : (t : ℝ) - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right (lo : ℝ) ((t : ℝ) - ε)) hqa
        linarith
      have hεδ : ε ≤ δ / 2 := min_le_left _ _
      have habs : |(t : ℝ) - (q : ℝ)| < δ := by
        rw [abs_of_pos (sub_pos.mpr hqb)]
        linarith
      rw [abs_sub_comm]
      exact habs
    have hkey : f (Real.toNNReal (q : ℝ)) < c := hδ hdist
    have hqeq : Real.toNNReal (q : ℝ) = (qnn : ℝ≥0) := by
      ext
      rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 hq0)]
      exact hcoeq.symm
    rwa [hqeq] at hkey

/-- A rational time strictly between a lower point and a time where a continuous function stays
above a level. -/
private lemma exists_rat_gt_between_of_continuous_gt {f : ℝ≥0 → ℝ} {t lo : ℝ≥0} {c : ℝ}
    (hf : ContinuousAt f t) (hct : c < f t) (hlot : lo < t) :
    ∃ r : ℚ≥0, lo < (r : ℝ≥0) ∧ (r : ℝ≥0) < t ∧ c < f (r : ℝ≥0) := by
  obtain ⟨r, h1, h2, h3⟩ :=
    exists_rat_lt_between_of_continuous_lt (f := fun x => -f x) (c := -c) hf.neg (by linarith) hlot
  exact ⟨r, h1, h2, by linarith⟩

/-- A continuous path with values strictly below and strictly above `x` admits a rational time band
around `x`, with the two witness times before a common rational time `q ≤ t`. -/
private lemma exists_rat_time_band {M : ℝ≥0 → ℝ} (hMcont : Continuous M) {x : ℝ} {t : ℝ≥0}
    (hs : ∃ s ≤ t, M s < x) (hv : ∃ v ≤ t, x < M v) :
    ∃ (q s₁ v₁ : ℚ≥0) (a b : ℚ),
      s₁ ≤ q ∧ v₁ ≤ q ∧ q ≤ t ∧ (a : ℝ) < x ∧ x < (b : ℝ) ∧
        M (s₁ : ℝ≥0) < (a : ℝ) ∧ (b : ℝ) < M (v₁ : ℝ≥0) := by
  obtain ⟨s, hst, hMs⟩ := hs
  obtain ⟨v, hvt, hMv⟩ := hv
  have hsv : s ≠ v := by
    intro h
    rw [h] at hMs
    linarith
  have hmain : ∃ (q s₁ v₁ : ℚ≥0), s₁ ≤ q ∧ v₁ ≤ q ∧ q ≤ t ∧
      M (s₁ : ℝ≥0) < x ∧ x < M (v₁ : ℝ≥0) := by
    rcases lt_or_eq_of_le hst with hstlt | hst_eq
    · rcases lt_or_eq_of_le hvt with hvtlt | hvt_eq
      · let m : ℝ≥0 := max s v
        have hmt : m < t := max_lt hstlt hvtlt
        obtain ⟨qR, hqm, hqt⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hmt : (m : ℝ) < (t : ℝ))
        have hq0 : (0 : ℚ) ≤ qR := Rat.cast_nonneg.mp (le_of_lt (lt_of_le_of_lt m.coe_nonneg hqm))
        let q : ℚ≥0 := ⟨qR, hq0⟩
        have hqcoeq : ((q : ℝ≥0) : ℝ) = (qR : ℝ) := (map_nnratCast NNReal.toRealHom q).trans rfl
        have hsqR : (s : ℝ) < (q : ℝ≥0) := by
          have h1 : (s : ℝ) ≤ (m : ℝ) := NNReal.coe_le_coe.mpr (le_max_left _ _)
          linarith [hqcoeq, hqm]
        have hvqR : (v : ℝ) < (q : ℝ≥0) := by
          have h1 : (v : ℝ) ≤ (m : ℝ) := NNReal.coe_le_coe.mpr (le_max_right _ _)
          linarith [hqcoeq, hqm]
        have hsq : s < (q : ℝ≥0) := NNReal.coe_lt_coe.mp hsqR
        have hvq : v < (q : ℝ≥0) := NNReal.coe_lt_coe.mp hvqR
        have hqle : (q : ℝ≥0) ≤ t := by
          apply NNReal.coe_le_coe.mp
          linarith [hqcoeq, hqt]
        obtain ⟨s₁, hs₁q, hMs₁⟩ :=
          exists_rat_lt_of_continuous_lt (f := M) hMcont.continuousAt hMs hsq
        obtain ⟨v₁, hv₁q, hMv₁⟩ :=
          exists_rat_gt_of_continuous_gt (f := M) hMcont.continuousAt hMv hvq
        exact ⟨q, s₁, v₁, by exact_mod_cast hs₁q.le, by exact_mod_cast hv₁q.le, hqle, hMs₁, hMv₁⟩
      · subst v
        have hstlt' : s < t := lt_of_le_of_ne hst hsv
        obtain ⟨q, hsq, hqt, hMq⟩ :=
          exists_rat_gt_between_of_continuous_gt (f := M) hMcont.continuousAt hMv hstlt'
        obtain ⟨s₁, hs₁q, hMs₁⟩ :=
          exists_rat_lt_of_continuous_lt (f := M) hMcont.continuousAt hMs hsq
        exact ⟨q, s₁, q, by exact_mod_cast hs₁q.le, le_rfl, hqt.le, hMs₁, hMq⟩
    · subst s
      have hvtlt' : v < t := lt_of_le_of_ne hvt (Ne.symm hsv)
      obtain ⟨q, hvq, hqt, hMq⟩ :=
        exists_rat_lt_between_of_continuous_lt (f := M) hMcont.continuousAt hMs hvtlt'
      obtain ⟨v₁, hv₁q, hMv₁⟩ :=
        exists_rat_gt_of_continuous_gt (f := M) hMcont.continuousAt hMv hvq
      exact ⟨q, q, v₁, le_rfl, by exact_mod_cast hv₁q.le, hqt.le, hMq, hMv₁⟩
  obtain ⟨q, s₁, v₁, hs₁q, hv₁q, hqt, hMs₁, hMv₁⟩ := hmain
  obtain ⟨a, hMa, hax⟩ := exists_rat_btwn hMs₁
  obtain ⟨b, hxb, hbMv⟩ := exists_rat_btwn hMv₁
  exact ⟨q, s₁, v₁, a, b, hs₁q, hv₁q, hqt, hax, hxb, hMa, hbMv⟩

/-- The set of paths where the local time at time `q` has a uniform positive lower bound on the
rational levels of `[a, b]`. -/
private def lowerBoundSet {Ω : Type*} (L : ℝ → ℝ≥0 → Ω → ℝ) (q : ℚ≥0) (a b : ℚ) : Set Ω :=
  {ω | ∃ c : ℚ, 0 < (c : ℝ) ∧ ∀ r : ℚ, a ≤ r → r ≤ b → (c : ℝ) ≤ L (r : ℝ) (q : ℝ≥0) ω}

/-- The measurable set of paths carrying all rational bands of positivity of the local time. -/
private def goodEvent {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (L : ℝ → ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | ∀ (q : ℚ≥0) (a b : ℚ) (s₁ s₂ : ℚ≥0),
    s₁ ≤ q → s₂ ≤ q → a < b →
    M (s₁ : ℝ≥0) ω < (a : ℝ) → (b : ℝ) < M (s₂ : ℝ≥0) ω →
      ∃ c : ℚ, 0 < (c : ℝ) ∧ ∀ r : ℚ, a ≤ r → r ≤ b → (c : ℝ) ≤ L (r : ℝ) (q : ℝ≥0) ω}

/-- The set `lowerBoundSet L q a b` is measurable when `L` is measurable at rational levels and
times. -/
private lemma measurableSet_lowerBoundSet {Ω : Type*} [MeasurableSpace Ω]
    {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : ∀ (r : ℚ) (q : ℚ≥0), Measurable fun ω => L (r : ℝ) (q : ℝ≥0) ω)
    (q : ℚ≥0) (a b : ℚ) : MeasurableSet (lowerBoundSet L q a b) := by
  have hEq : lowerBoundSet L q a b =
      ⋃ c : {c : ℚ // 0 < (c : ℝ)}, ⋂ r : {r : ℚ // a ≤ r ∧ r ≤ b},
        {ω | (c.1 : ℝ) ≤ L (r.1 : ℝ) (q : ℝ≥0) ω} := by
    ext ω
    simp only [lowerBoundSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨c, hc, h⟩
      exact ⟨⟨c, hc⟩, fun r => h r r.2.1 r.2.2⟩
    · rintro ⟨⟨c, hc⟩, h⟩
      exact ⟨c, hc, fun r hr1 hr2 => h ⟨r, hr1, hr2⟩⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun c => MeasurableSet.iInter fun r =>
    measurableSet_le measurable_const (hL r.1 q)

/-- The event `goodEvent M L` is measurable when `M` is measurable at rational times and `L` at
rational levels and times. -/
private lemma measurableSet_goodEvent {Ω : Type*} [MeasurableSpace Ω]
    {M : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hM : ∀ t : ℝ≥0, Measurable (M t))
    (hL : ∀ (r : ℚ) (q : ℚ≥0), Measurable fun ω => L (r : ℝ) (q : ℝ≥0) ω) :
    MeasurableSet (goodEvent M L) := by
  have hEq : goodEvent M L =
      ⋂ (q : ℚ≥0), ⋂ (a : ℚ), ⋂ (b : ℚ), ⋂ (s₁ : ℚ≥0), ⋂ (s₂ : ℚ≥0),
        ({ω | M (s₁ : ℝ≥0) ω < (a : ℝ) ∧ (b : ℝ) < M (s₂ : ℝ≥0) ω}ᶜ ∪
          (if s₁ ≤ q ∧ s₂ ≤ q ∧ a < b then lowerBoundSet L q a b else Set.univ)) := by
    ext ω
    simp only [goodEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
    constructor
    · intro h q a b s₁ s₂
      by_cases hq : s₁ ≤ q ∧ s₂ ≤ q ∧ a < b
      · rw [ite_eq_left hq]
        by_cases hbr : M (s₁ : ℝ≥0) ω < (a : ℝ) ∧ (b : ℝ) < M (s₂ : ℝ≥0) ω
        · exact Or.inr (h q a b s₁ s₂ hq.1 hq.2.1 hq.2.2 hbr.1 hbr.2)
        · exact Or.inl hbr
      · rw [ite_eq_right hq]
        exact Or.inr trivial
    · intro h q a b s₁ s₂ hq1 hq2 hab h1 h2
      have := h q a b s₁ s₂
      rw [ite_eq_left (And.intro hq1 (And.intro hq2 hab))] at this
      rcases this with hnot | hpos
      · exact absurd (And.intro h1 h2) hnot
      · exact hpos
  rw [hEq]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
    MeasurableSet.iInter fun s₁ => MeasurableSet.iInter fun s₂ => ?_
  split_ifs with h
  · exact ((measurableSet_lt (hM (s₁ : ℝ≥0)) measurable_const).inter
      (measurableSet_lt measurable_const (hM (s₂ : ℝ≥0)))).compl.union
      (measurableSet_lowerBoundSet hL q a b)
  · simp

/-- Every real level in a rational band bracketed by two rational-time values of the time-changed
process has strictly positive local time. -/
private lemma pos_on_Icc_of_bracket
    {Ω Ω' : Type*} {M : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Ω → ℝ} {B0 : ℝ≥0 → Ω' → ℝ}
    {L : ℝ → ℝ≥0 → Ω → ℝ} {L' : ℝ → ℝ≥0 → Ω' → ℝ}
    {ω : Ω} {ω' : Ω'}
    (hQmono : Monotone fun t => Q t ω) (hQ0 : Q 0 ω = 0)
    (hQcont : Continuous fun t => Q t ω)
    (hB0cont : Continuous fun t => B0 t ω')
    (hDDS : ∀ t, M t ω = B0 ((Q t ω).toNNReal) ω' + M 0 ω)
    (hLlimM : ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) =>
        h⁻¹ * (clockOccupationMeasure M Q t ω).real (Set.Ico x (x + h)))
        (fun t => L x t ω) (𝓝[>] 0) (Set.Iic T))
    (hLlimB : ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) =>
        h⁻¹ * (clockOccupationMeasure B0 (fun s _ => (s : ℝ)) t ω').real (Set.Ico x (x + h)))
        (fun t => L' x t ω') (𝓝[>] 0) (Set.Iic T))
    (hBinter : ∀ (x : ℝ) (t : ℝ≥0),
      (∃ u ≤ t, B0 u ω' < x) → (∃ v ≤ t, x < B0 v ω') → 0 < L' x t ω')
    (q : ℚ≥0) (a b : ℚ) (s₁ s₂ : ℚ≥0)
    (hs₁q : s₁ ≤ q) (hs₂q : s₂ ≤ q)
    (hMs₁ : M (s₁ : ℝ≥0) ω < (a : ℝ)) (hMs₂ : (b : ℝ) < M (s₂ : ℝ≥0) ω) :
    ∀ r : ℝ, (a : ℝ) ≤ r → r ≤ (b : ℝ) → 0 < L r (q : ℝ≥0) ω := by
  have hfield := localTime_eq_of_timeChange hQmono hQ0 hQcont hB0cont hDDS hLlimM hLlimB
  have hθmono : Monotone fun t : ℝ≥0 => (Q t ω).toNNReal := fun u v huv =>
    Real.toNNReal_mono (hQmono huv)
  have hθs₁ : (Q (s₁ : ℝ≥0) ω).toNNReal ≤ (Q (q : ℝ≥0) ω).toNNReal :=
    hθmono (by exact_mod_cast hs₁q)
  have hθs₂ : (Q (s₂ : ℝ≥0) ω).toNNReal ≤ (Q (q : ℝ≥0) ω).toNNReal :=
    hθmono (by exact_mod_cast hs₂q)
  intro r har hrb
  let z : ℝ := M 0 ω
  have hlow : ∃ u ≤ (Q (q : ℝ≥0) ω).toNNReal, B0 u ω' < r - z := by
    refine ⟨(Q (s₁ : ℝ≥0) ω).toNNReal, hθs₁, ?_⟩
    have hD := hDDS (s₁ : ℝ≥0)
    dsimp [z]
    linarith
  have hhigh : ∃ v ≤ (Q (q : ℝ≥0) ω).toNNReal, r - z < B0 v ω' := by
    refine ⟨(Q (s₂ : ℝ≥0) ω).toNNReal, hθs₂, ?_⟩
    have hD := hDDS (s₂ : ℝ≥0)
    dsimp [z]
    linarith
  have hpos' : 0 < L' (r - z) ((Q (q : ℝ≥0) ω).toNNReal) ω' :=
    hBinter (r - z) ((Q (q : ℝ≥0) ω).toNNReal) hlow hhigh
  have hEq := hfield r (q : ℝ≥0)
  rw [hEq]
  simpa [z] using hpos'

/-- If all real levels of a compact rational interval have strictly positive local time at a fixed
time, then the local time has a uniform positive rational lower bound on the rational levels. -/
private lemma lowerBoundSet_of_pos_Icc
    {Ω : Type*} {L : ℝ → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hLcont : Continuous fun p : ℝ × ℝ≥0 => L p.1 p.2 ω)
    (q : ℚ≥0) (a b : ℚ) (hab : a < b)
    (hpos : ∀ r : ℝ, (a : ℝ) ≤ r → r ≤ (b : ℝ) → 0 < L r (q : ℝ≥0) ω) :
    ω ∈ lowerBoundSet L q a b := by
  let f : ℝ → ℝ := fun r => L r (q : ℝ≥0) ω
  have hf : Continuous f := hLcont.comp (continuous_id.prodMk continuous_const)
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.le
  have hne : (Set.Icc (a : ℝ) (b : ℝ)).Nonempty := ⟨(a : ℝ), le_rfl, habR⟩
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (f := f) hne hf.continuousOn
  have hr₀pos : 0 < f r₀ := hpos r₀ hr₀.1 hr₀.2
  obtain ⟨c, hc0, hcmin⟩ := exists_rat_btwn hr₀pos
  refine ⟨c, hc0, ?_⟩
  intro r har hrb
  have hmem : (r : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) := by
    constructor
    · exact_mod_cast har
    · exact_mod_cast hrb
  have hle : f r₀ ≤ f r := hmin hmem
  have hcr : (c : ℝ) ≤ f r := le_trans hcmin.le hle
  exact hcr

/-- If all the data of the time change are available at a pair `(ω, ω')`, then `ω` belongs to the
rational band event `goodEvent`. -/
private lemma mem_goodEvent_of_data
    {Ω Ω' : Type*} {M : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Ω → ℝ} {B0 : ℝ≥0 → Ω' → ℝ}
    {L : ℝ → ℝ≥0 → Ω → ℝ} {L' : ℝ → ℝ≥0 → Ω' → ℝ}
    {ω : Ω} {ω' : Ω'}
    (hQmono : Monotone fun t => Q t ω) (hQzero : Q 0 ω = 0)
    (hQcont : Continuous fun t => Q t ω)
    (hB0cont : Continuous fun t => B0 t ω')
    (hDDS : ∀ t, M t ω = B0 ((Q t ω).toNNReal) ω' + M 0 ω)
    (hLcont : Continuous fun p : ℝ × ℝ≥0 => L p.1 p.2 ω)
    (hLlimM : ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) =>
        h⁻¹ * (clockOccupationMeasure M Q t ω).real (Set.Ico x (x + h)))
        (fun t => L x t ω) (𝓝[>] 0) (Set.Iic T))
    (hLlimB : ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) =>
        h⁻¹ * (clockOccupationMeasure B0 (fun s _ => (s : ℝ)) t ω').real (Set.Ico x (x + h)))
        (fun t => L' x t ω') (𝓝[>] 0) (Set.Iic T))
    (hBinter : ∀ (x : ℝ) (t : ℝ≥0),
      (∃ u ≤ t, B0 u ω' < x) → (∃ v ≤ t, x < B0 v ω') → 0 < L' x t ω') :
    ω ∈ goodEvent M L := by
  intro q a b s₁ s₂ hs₁q hs₂q hab hMs₁ hMs₂
  have hpos := pos_on_Icc_of_bracket hQmono hQzero hQcont hB0cont hDDS hLlimM hLlimB hBinter
    q a b s₁ s₂ hs₁q hs₂q hMs₁ hMs₂
  exact lowerBoundSet_of_pos_Icc hLcont q a b hab hpos

/-- For real `a < x < b`, there is a sequence of rationals in `[a, b]` tending to `x`. -/
private lemma exists_rat_seq_tendsto_of_Ioo {a b x : ℝ} (hax : a < x) (hxb : x < b) :
    ∃ r : ℕ → ℚ, (∀ n : ℕ, a ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ b) ∧
      Tendsto (fun n : ℕ => (r n : ℝ)) atTop (𝓝 x) := by
  have hchoose : ∀ n : ℕ, ∃ q : ℚ, max a (x - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧
      (q : ℝ) < min b (x + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : max a (x - 1 / ((n : ℝ) + 1)) < min b (x + 1 / ((n : ℝ) + 1)) := by
      rw [lt_min_iff]
      constructor
      · rw [max_lt_iff]
        exact ⟨hax.trans hxb, by linarith⟩
      · rw [max_lt_iff]
        exact ⟨by linarith [hax], by linarith⟩
    exact exists_rat_btwn hlt
  choose r hr1 hr2 using hchoose
  have hbound : ∀ n : ℕ, a ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ b := by
    intro n
    exact ⟨(le_max_left _ _).trans (hr1 n).le, (hr2 n).le.trans (min_le_left _ _)⟩
  refine ⟨r, hbound, ?_⟩
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlow : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x) : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).sub hlim
  have hup : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x) : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).add hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun n => ?_) (fun n => ?_)
  · exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) (hr1 n))
  · exact le_of_lt (lt_of_lt_of_le (hr2 n) (min_le_right _ _))

/-- Descent of the rational band event from a measure-preserving extension carrying a time-changed
Brownian motion. -/
private lemma ae_goodEvent_of_brownian_timeChange
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω}
    (hπ : MeasurePreserving π P' P)
    {M : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Ω → ℝ} {B0 : ℝ≥0 → Ω' → ℝ}
    {L : ℝ → ℝ≥0 → Ω → ℝ} {L' : ℝ → ℝ≥0 → Ω' → ℝ}
    (hMmeas : ∀ t : ℝ≥0, Measurable (M t))
    (hLmeas : ∀ (r : ℚ) (q : ℚ≥0), Measurable fun ω => L (r : ℝ) (q : ℝ≥0) ω)
    (hQcont : ∀ᵐ ω ∂P, Continuous fun t => Q t ω)
    (hQmono : ∀ᵐ ω ∂P, Monotone fun t => Q t ω)
    (hQzero : ∀ᵐ ω ∂P, Q 0 ω = 0)
    (hLcont : ∀ᵐ ω ∂P, Continuous fun p : ℝ × ℝ≥0 => L p.1 p.2 ω)
    (hLlimM : ∀ᵐ ω ∂P, ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) =>
        h⁻¹ * (clockOccupationMeasure M Q t ω).real (Set.Ico x (x + h)))
        (fun t => L x t ω) (𝓝[>] 0) (Set.Iic T))
    (hB0cont : ∀ᵐ ω' ∂P', Continuous fun t => B0 t ω')
    (hBinter : ∀ᵐ ω' ∂P', ∀ (x : ℝ) (t : ℝ≥0),
      (∃ u ≤ t, B0 u ω' < x) → (∃ v ≤ t, x < B0 v ω') → 0 < L' x t ω')
    (hLlimB : ∀ᵐ ω' ∂P', ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) =>
        h⁻¹ * (clockOccupationMeasure B0 (fun s _ => (s : ℝ)) t ω').real (Set.Ico x (x + h)))
        (fun t => L' x t ω') (𝓝[>] 0) (Set.Iic T))
    (hDDS : ∀ᵐ ω' ∂P', ∀ t : ℝ≥0, M t (π ω') = B0 ((Q t (π ω')).toNNReal) ω' + M 0 (π ω')) :
    ∀ᵐ ω ∂P, ω ∈ goodEvent M L := by
  have hgood' : ∀ᵐ ω' ∂P', π ω' ∈ goodEvent M L := by
    have hQcont' : ∀ᵐ ω' ∂P', Continuous fun t => Q t (π ω') := by
      have h1 : ∀ᵐ ω ∂P, Continuous fun t => Q t ω := hQcont
      have h2 : ∀ᵐ ω ∂P'.map π, Continuous fun t => Q t ω := by rwa [hπ.map_eq]
      exact ae_of_ae_map hπ.measurable.aemeasurable h2
    have hQmono' : ∀ᵐ ω' ∂P', Monotone fun t => Q t (π ω') := by
      have h2 : ∀ᵐ ω ∂P'.map π, Monotone fun t => Q t ω := by rwa [hπ.map_eq]
      exact ae_of_ae_map hπ.measurable.aemeasurable h2
    have hQzero' : ∀ᵐ ω' ∂P', Q 0 (π ω') = 0 := by
      have h2 : ∀ᵐ ω ∂P'.map π, Q 0 ω = 0 := by rwa [hπ.map_eq]
      exact ae_of_ae_map hπ.measurable.aemeasurable h2
    have hLcont' : ∀ᵐ ω' ∂P', Continuous fun p : ℝ × ℝ≥0 => L p.1 p.2 (π ω') := by
      have h2 : ∀ᵐ ω ∂P'.map π, Continuous fun p : ℝ × ℝ≥0 => L p.1 p.2 ω := by rwa [hπ.map_eq]
      exact ae_of_ae_map hπ.measurable.aemeasurable h2
    have hLlimM' : ∀ᵐ ω' ∂P', ∀ (x : ℝ) (T : ℝ≥0),
        TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) =>
          h⁻¹ * (clockOccupationMeasure M Q t (π ω')).real (Set.Ico x (x + h)))
          (fun t => L x t (π ω')) (𝓝[>] 0) (Set.Iic T) := by
      have h2 : ∀ᵐ ω ∂P'.map π, ∀ (x : ℝ) (T : ℝ≥0),
        TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) =>
          h⁻¹ * (clockOccupationMeasure M Q t ω).real (Set.Ico x (x + h)))
          (fun t => L x t ω) (𝓝[>] 0) (Set.Iic T) := by rwa [hπ.map_eq]
      exact ae_of_ae_map hπ.measurable.aemeasurable h2
    filter_upwards [hQcont', hQmono', hQzero', hLcont', hLlimM', hB0cont, hBinter, hLlimB, hDDS]
      with ω' hQcontω' hQmonoω' hQzeroω' hLcontω' hLlimMω' hB0contω' hBinterω' hLlimBω' hDDSω'
    exact mem_goodEvent_of_data hQmonoω' hQzeroω' hQcontω' hB0contω' hDDSω' hLcontω'
      hLlimMω' hLlimBω' hBinterω'
  have hEmeas : MeasurableSet (goodEvent M L) := measurableSet_goodEvent hMmeas hLmeas
  have key := (MeasureTheory.ae_map_iff (f := π) (μ := P') hπ.measurable.aemeasurable
    (p := fun ω => ω ∈ goodEvent M L) hEmeas).2 hgood'
  rwa [hπ.map_eq] at key

/-- [kallenberg2021], Corollary 29.18: let `M` be a continuous local martingale with local time `L`,
in the version that is regular in the level. Then outside one null set, for all levels `x` and all
times `t` together, `L_t^x > 0` iff `inf_{s ≤ t} M_s < x < sup_{s ≤ t} M_s`. The inequalities are
strict: at the extreme values of `M` on `[0, t]` the local time is `0`. If `M` is constant on
`[0, t]`, both conditions fail for every `x`. The initial value is arbitrary. -/
theorem ae_localTime_pos_iff_iInf_lt_and_lt_maxProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hL : IsSemimartingaleLocalTimeField 𝓕 P M L) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (t : ℝ≥0), 0 < L x t ω ↔ (⨅ s : Set.Iic t, M s ω) < x ∧ x < maxProcess M t ω := by
  classical
  have hM_sm : IsContinuousSemimartingale 𝓕 P M :=
    Kallenberg.isContinuousSemimartingale_examples.1 M hM
  obtain ⟨Q, hQcov, -⟩ := Kallenberg.exists_isCovariation h𝓕 hM hM
  have hQSM : IsSemimartingaleCovariation 𝓕 P M M Q :=
    Kallenberg.Internal.BrownianCalculus.isSemimartingaleCovariation_of_isCovariation hM hM hQcov
  have hQmonoΩ : ∀ᵐ ω ∂P, Monotone fun t => Q t ω :=
    (Kallenberg.isCovariation_self_monotone h𝓕 hM).1 Q hQcov
  have hQcontΩ : ∀ᵐ ω ∂P, Continuous fun t => Q t ω := hQcov.continuous
  have hQzeroΩ : ∀ᵐ ω ∂P, Q 0 ω = 0 := hQcov.zero
  let Mtilde : ℝ≥0 → Ω → ℝ := fun t ω => M t ω - M 0 ω
  have hMtilde : IsContinuousLocalMartingale 𝓕 P Mtilde :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub_initial hM
  have hQtilde : IsCovariation 𝓕 P Mtilde Mtilde Q :=
    (Kallenberg.isCovariation_sub_initial_iff (V := Q) h𝓕 hM hM).2.mp hQcov
  have hMtilde0 : ∀ᵐ ω ∂P, Mtilde 0 ω = 0 := by
    filter_upwards with ω
    simp [Mtilde]
  let Memb : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun t ω => WithLp.toLp 2 fun _ : Fin 1 => Mtilde t ω
  have hMemb0 : ∀ᵐ ω ∂P, Memb 0 ω = 0 := by
    filter_upwards [hMtilde0] with ω hω
    ext i
    simp [Memb, hω]
  have hIso : IsIsotropicWithRate 𝓕 P Memb Q := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Kallenberg.isContinuousLocalMartingale_euclidean_iff h𝓕]
      intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simpa [Memb] using hMtilde
    · intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simpa [Memb] using hQtilde
    · intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
  obtain ⟨hτ, Ω', m', P', 𝓖', π, B, hP', hstd, hB, hDDS⟩ :=
    Kallenberg.exists_brownian_timeChange h𝓕 hIso hMemb0
  have : IsProbabilityMeasure P' := hP'
  have : 𝓖'.IsRightContinuous := hstd.isRightContinuous
  let B0 : ℝ≥0 → Ω' → ℝ := fun t ω' => B t ω' 0
  have hB0 : IsFiltrationBrownianReal 𝓖' P' B0 :=
    Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianReal_coord hB 0
  have hB0cov := Kallenberg.isCovariation_brownian hB0.isBrownianReal hB0.hasIndepFutureIncrements
  have hB0clm : IsContinuousLocalMartingale 𝓖' P' B0 := hB0cov.1
  have hB0sm : IsContinuousSemimartingale 𝓖' P' B0 :=
    Kallenberg.isContinuousSemimartingale_examples.1 B0 hB0clm
  have hB0dec : IsContinuousSemimartingaleDecomposition 𝓖' P' B0 B0 (fun _ _ => (0 : ℝ)) :=
    Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hB0clm
  have hB0SM : IsSemimartingaleCovariation 𝓖' P' B0 B0 (fun t _ => (t : ℝ)) :=
    (Kallenberg.isSemimartingaleCovariation_iff hstd.isCompleteFor hB0dec hB0dec _).2 hB0cov.2
  obtain ⟨L', hL'⟩ := Kallenberg.exists_isSemimartingaleLocalTimeField hstd.isCompleteFor hB0sm
  have hB0cont : ∀ᵐ ω' ∂P', Continuous fun t => B0 t ω' := hB0.isBrownianReal.cont
  have hBinter : ∀ᵐ ω' ∂P', ∀ (x : ℝ) (t : ℝ≥0),
      (∃ u ≤ t, B0 u ω' < x) → (∃ v ≤ t, x < B0 v ω') → 0 < L' x t ω' :=
    Kallenberg.Internal.LocalTime.BrownianRange.interior hstd.isCompleteFor hB0 hL'
  have hLlimB : ∀ᵐ ω' ∂P', ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) =>
        h⁻¹ * (clockOccupationMeasure B0 (fun s _ => (s : ℝ)) t ω').real (Set.Ico x (x + h)))
        (fun t => L' x t ω') (𝓝[>] 0) (Set.Iic T) :=
    Kallenberg.ae_tendstoUniformlyOn_clockOccupationMeasure_Ico_nhdsGT hstd.isCompleteFor hL' hB0SM
  have hDDS' : ∀ᵐ ω' ∂P', ∀ t : ℝ≥0,
      M t (π ω') = B0 ((Q t (π ω')).toNNReal) ω' + M 0 (π ω') := by
    filter_upwards [hDDS] with ω' hω' t
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) (hω'.2 t)
    have hval : Mtilde t (π ω') = B0 ((Q t (π ω')).toNNReal) ω' := by
      simpa [Memb, Mtilde, B0] using hcoord
    dsimp [Mtilde] at hval
    linarith
  have hMmeas : ∀ t : ℝ≥0, Measurable (M t) :=
    fun t => hM.toIsLocalMartingale.stronglyAdapted.adapted.measurable
  have hLmeas : ∀ (r : ℚ) (q : ℚ≥0), Measurable fun ω => L (r : ℝ) (q : ℝ≥0) ω := by
    intro r q
    have hadapt : Adapted 𝓕 (L (r : ℝ)) :=
      ((Kallenberg.exists_isSemimartingaleLocalTime_and_unique h𝓕 hM_sm (r : ℝ)).2.2 (L (r : ℝ))
        (hL.isSemimartingaleLocalTime (r : ℝ))).1
    exact hadapt.measurable
  have hLcontΩ : ∀ᵐ ω ∂P, Continuous fun p : ℝ × ℝ≥0 => L p.1 p.2 ω :=
    Kallenberg.ae_continuous_uncurry_of_isSemimartingaleLocalTimeField h𝓕 hM hL
  have hLlimMΩ : ∀ᵐ ω ∂P, ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) =>
        h⁻¹ * (clockOccupationMeasure M Q t ω).real (Set.Ico x (x + h)))
        (fun t => L x t ω) (𝓝[>] 0) (Set.Iic T) :=
    Kallenberg.ae_tendstoUniformlyOn_clockOccupationMeasure_Ico_nhdsGT h𝓕 hL hQSM
  have hgoodΩ : ∀ᵐ ω ∂P, ω ∈ goodEvent M L :=
    ae_goodEvent_of_brownian_timeChange hstd.measurePreserving hMmeas hLmeas
      hQcontΩ hQmonoΩ hQzeroΩ hLcontΩ hLlimMΩ hB0cont hBinter hLlimB hDDS'
  have hMcontΩ : ∀ᵐ ω ∂P, Continuous fun t => M t ω := hM.continuous
  have hLpropΩ := Kallenberg.ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓕 hL
  have hsupportΩ := ae_pos_imp_exists_lt_and_lt h𝓕 hM hL
  filter_upwards [hMcontΩ, hLcontΩ, hLpropΩ, hsupportΩ, hgoodΩ] with ω hMcontω hLcontω hLpropω hsupportω hgoodω
  have hcompact_Iic : ∀ t : ℝ≥0, IsCompact (Set.Iic t) := by
    intro t
    have hIic : Set.Iic t = Set.Icc (0 : ℝ≥0) t := by ext s; simp [zero_le]
    rw [hIic]
    exact isCompact_Icc
  have hbddBelow : ∀ t : ℝ≥0, BddBelow (Set.range fun s : Set.Iic t => M s ω) := by
    intro t
    have himg : IsCompact ((fun s : ℝ≥0 => M s ω) '' Set.Iic t) :=
      (hcompact_Iic t).image hMcontω
    have hEq : Set.range (fun s : Set.Iic t => M s ω) = (fun s : ℝ≥0 => M s ω) '' Set.Iic t := by
      ext y
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨s.1, s.2, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨⟨s, hs⟩, rfl⟩
    rw [hEq]
    exact himg.bddBelow
  intro x t
  constructor
  · intro hpos
    obtain ⟨⟨s, hst, hMs⟩, ⟨v, hvt, hMv⟩⟩ := hsupportω x t hpos
    have hinf : (⨅ s : Set.Iic t, M s ω) < x :=
      (ciInf_lt_iff (f := fun s : Set.Iic t => M s ω) (hbddBelow t)).2 ⟨⟨s, hst⟩, hMs⟩
    have hgreat : IsGreatest ((fun s : ℝ≥0 => M s ω) '' Set.Iic t) (maxProcess M t ω) :=
      Kallenberg.isGreatest_maxProcess hMcontω t
    have hmax : x < maxProcess M t ω :=
      lt_of_lt_of_le hMv (hgreat.2 ⟨v, hvt, rfl⟩)
    exact ⟨hinf, hmax⟩
  · rintro ⟨hinf, hmax⟩
    have hlow : ∃ s ≤ t, M s ω < x := by
      obtain ⟨⟨s, hst⟩, hMs⟩ := (ciInf_lt_iff (f := fun s : Set.Iic t => M s ω) (hbddBelow t)).1 hinf
      exact ⟨s, hst, hMs⟩
    have hhigh : ∃ v ≤ t, x < M v ω := by
      have hgreat : IsGreatest ((fun s : ℝ≥0 => M s ω) '' Set.Iic t) (maxProcess M t ω) :=
        Kallenberg.isGreatest_maxProcess hMcontω t
      obtain ⟨v, hv, hMv⟩ := hgreat.1
      exact ⟨v, hv, by simpa [hMv] using hmax⟩
    obtain ⟨q, s₁, v₁, a, b, hs₁q, hv₁q, hqt, hax, hxb, hMs₁, hbMv⟩ :=
      exists_rat_time_band hMcontω hlow hhigh
    have hab : a < b := by
      have : (a : ℝ) < (b : ℝ) := lt_trans hax hxb
      exact_mod_cast this
    have hgood' : ∀ (q : ℚ≥0) (a b : ℚ) (s₁ s₂ : ℚ≥0),
        s₁ ≤ q → s₂ ≤ q → a < b →
        M (s₁ : ℝ≥0) ω < (a : ℝ) → (b : ℝ) < M (s₂ : ℝ≥0) ω →
          ∃ c : ℚ, 0 < (c : ℝ) ∧ ∀ r : ℚ, a ≤ r → r ≤ b → (c : ℝ) ≤ L (r : ℝ) (q : ℝ≥0) ω :=
      hgoodω
    obtain ⟨c, hc0, hcL⟩ := hgood' q a b s₁ v₁ hs₁q hv₁q hab hMs₁ hbMv
    have hpos_q : 0 < L x (q : ℝ≥0) ω := by
      obtain ⟨r, hr_mem, hr_lim⟩ := exists_rat_seq_tendsto_of_Ioo hax hxb
      have hf : Continuous fun r : ℝ => L r (q : ℝ≥0) ω := by
        have hpair : Continuous fun r : ℝ => (r, (q : ℝ≥0)) :=
          continuous_id.prodMk continuous_const
        exact hLcontω.comp hpair
      have hlim : Tendsto (fun n : ℕ => L (r n : ℝ) (q : ℝ≥0) ω) atTop (𝓝 (L x (q : ℝ≥0) ω)) :=
        (hf.tendsto x).comp hr_lim
      have hge : ∀ n : ℕ, (c : ℝ) ≤ L (r n : ℝ) (q : ℝ≥0) ω := by
        intro n
        exact hcL (r n) (by exact_mod_cast (hr_mem n).1) (by exact_mod_cast (hr_mem n).2)
      have hcle : (c : ℝ) ≤ L x (q : ℝ≥0) ω :=
        ge_of_tendsto hlim (Eventually.of_forall hge)
      linarith
    have hmono : L x (q : ℝ≥0) ω ≤ L x t ω := (hLpropω.1 x).2.1 hqt
    linarith

end Kallenberg.Internal.LocalTime
