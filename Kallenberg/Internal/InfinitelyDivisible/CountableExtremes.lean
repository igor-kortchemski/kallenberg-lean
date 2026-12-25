/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.InfinitelyDivisible.CountableDefinitions
public import Kallenberg.Internal.InfinitelyDivisible.Extremes
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Countable rows: Theorem 7.15 -/

@[expose] public section

set_option linter.style.longFile 3700

open Filter MeasureTheory ProbabilityTheory Kallenberg
open scoped Topology ENNReal NNReal

namespace Kallenberg.Internal.InfinitelyDivisible.Countable

variable {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
  {P : Measure Ω} {P₁ : Measure Ω₁} [IsProbabilityMeasure P] [IsProbabilityMeasure P₁]
  {ι : ℕ → Type*} [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → ℝ}

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- Nullness bounds the probability that any term of a countable row exceeds a fixed positive
level, uniformly in the term. -/
lemma IsNullArray.tendsto_iSup_measure_abs_gt (hnull : IsNullArray ξ P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ⨆ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0) := by
  let c : ℝ≥0∞ := min (ENNReal.ofReal ε) 1
  have hc0 : c ≠ 0 := by
    have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    exact ne_of_gt (lt_min h1 zero_lt_one)
  have hc_top : c ≠ ∞ := by simp [c]
  have hbound : ∀ (n : ℕ) (j : ι n),
      P {ω | ε < |ξ n j ω|} ≤ c⁻¹ * ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P := by
    intro n j
    let X : Ω → ℝ := ξ n j
    have hX : Measurable X := hnull.measurable n j
    have hmeas : Measurable fun ω : Ω ↦ min ‖X ω‖ₑ 1 :=
      (measurable_enorm.comp hX).min measurable_const
    have h1 : c * P {ω | ε < |X ω|} ≤ ∫⁻ ω, min ‖X ω‖ₑ 1 ∂P := by
      calc c * P {ω : Ω | ε < |X ω|}
          = ∫⁻ ω in {ω : Ω | ε < |X ω|}, c ∂P := by rw [setLIntegral_const]
          _ ≤ ∫⁻ ω in {ω : Ω | ε < |X ω|}, min ‖X ω‖ₑ 1 ∂P := by
              refine setLIntegral_mono hmeas fun ω hω ↦ ?_
              have hx : ε < |X ω| := hω
              have h2 : ENNReal.ofReal ε ≤ ‖X ω‖ₑ := by
                rw [Real.enorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal hx.le
              exact min_le_min h2 le_rfl
          _ ≤ ∫⁻ ω, min ‖X ω‖ₑ 1 ∂P := setLIntegral_le_lintegral _ _
    calc P {ω : Ω | ε < |X ω|}
        = c⁻¹ * (c * P {ω : Ω | ε < |X ω|}) :=
            (ENNReal.inv_mul_cancel_left hc0 hc_top).symm
      _ ≤ c⁻¹ * ∫⁻ ω, min ‖X ω‖ₑ 1 ∂P := by gcongr
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ ↦ ?_
  have hδ' : 0 < c * δ := ENNReal.mul_pos hc0 (ne_of_gt hδ)
  have hev := ENNReal.tendsto_nhds_zero.mp hnull.tendsto_iSup_lintegral (c * δ) hδ'
  filter_upwards [hev] with n hn
  calc ⨆ j, P {ω | ε < |ξ n j ω|}
      ≤ ⨆ j, c⁻¹ * ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P := iSup_mono (hbound n)
    _ = c⁻¹ * ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P := by rw [ENNReal.mul_iSup]
    _ ≤ c⁻¹ * (c * δ) := mul_le_mul_right hn c⁻¹
    _ = δ := ENNReal.inv_mul_cancel_left hc0 hc_top

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- Evaluation of the sum of the laws in a countable row. -/
lemma row_sum_apply (hnull : IsNullArray ξ P) (B : Set ℝ) (hB : MeasurableSet B) (n : ℕ) :
    (Measure.sum fun j ↦ P.map (ξ n j)) B = ∑' j, P {ω | ξ n j ω ∈ B} := by
  rw [Measure.sum_apply _ hB]
  congr 1
  funext j
  rw [Measure.map_apply (hnull.measurable n j) hB]
  rfl

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- The lower integral against a sum of countable row laws is the sum of the lower integrals. -/
lemma lintegral_row_sum (hnull : IsNullArray ξ P) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) (n : ℕ) :
    ∫⁻ x, g x ∂(Measure.sum fun j ↦ P.map (ξ n j)) =
      ∑' j, ∫⁻ ω, g (ξ n j ω) ∂P := by
  rw [lintegral_sum_measure]
  congr 1
  funext j
  exact lintegral_map hg (hnull.measurable n j)

/-- A continuous nonnegative function of a punctured test, vanishing at zero, is again a
punctured test after scaling the argument. -/
lemma isPuncturedTest_comp_mul {f : ℝ → ℝ} (hf : IsPuncturedTest f) (t : ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ0 : φ 0 = 0) (hφnonneg : ∀ y, 0 ≤ φ y) :
    IsPuncturedTest (fun x ↦ φ (t * f x)) where
  continuous := hφ.comp (continuous_const.mul hf.continuous)
  nonneg := fun _ ↦ hφnonneg _
  eventually_eq_zero := by
    filter_upwards [hf.eventually_eq_zero] with x hx
    simp [hx, hφ0]
  tendsto_cocompact := by
    obtain ⟨l, hl⟩ := hf.tendsto_cocompact
    exact ⟨φ (t * l), hφ.continuousAt.tendsto.comp (tendsto_const_nhds.mul hl)⟩

omit [MeasurableSpace Ω] in
/-- The set on which a countable extended supremum is at most a positive real threshold is the
intersection of the coordinate threshold sets. -/
lemma setOf_extSup_le {κ : Type*} (x : κ → Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    {ω | extSup (fun j ↦ x j ω) ≤ (t : EReal)} = ⋂ j, {ω | x j ω ≤ t} := by
  classical
  by_cases hκ : Nonempty κ
  · simp only [extSup, hκ, ↓reduceIte]
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h j
      exact_mod_cast (le_iSup (fun j ↦ (x j ω : EReal)) j).trans h
    · intro h
      exact iSup_le fun j ↦ by exact_mod_cast h j
  · simp only [extSup, hκ, ↓reduceIte]
    have hleft : {ω : Ω | (0 : EReal) ≤ (t : EReal)} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      exact_mod_cast ht.le
    rw [hleft]
    symm
    apply Set.eq_univ_of_forall
    intro ω
    exact Set.mem_iInter.mpr fun j ↦ (hκ ⟨j⟩).elim

/-- Independence gives the probability of a countable intersection as an infinite product. -/
lemma measureReal_iInter_eq_tprod {κ : Type*} [Countable κ]
    {X : κ → Ω → ℝ} (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X P) {t : ℝ} :
    P.real (⋂ j, {ω | X j ω ≤ t}) = ∏' j, P.real {ω | X j ω ≤ t} := by
  classical
  let A : κ → Set Ω := fun j ↦ {ω | X j ω ≤ t}
  let F : Finset κ → Set Ω := fun s ↦ ⋂ j ∈ s, A j
  have hmeas : ∀ s : Finset κ, NullMeasurableSet (F s) P := by
    intro s
    have hF : F s = ⋂ j : s, A j := by ext ω; simp [F]
    rw [hF]
    exact (MeasurableSet.iInter fun j ↦ by
      change MeasurableSet {ω | X (j : κ) ω ≤ t}
      exact measurableSet_Iic.preimage (hXm j)).nullMeasurableSet
  have hanti : Antitone F := by
    intro s u hsu
    exact Set.biInter_subset_biInter_left hsu
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := F) hmeas hanti
    ⟨∅, by simp [F]⟩
  have hinter : (⋂ s : Finset κ, F s) = ⋂ j, A j := by
    ext ω
    simp only [Set.mem_iInter, F]
    constructor
    · intro h j
      exact h {j} j (by simp)
    · intro h s j hj
      exact h j
  rw [hinter] at hlim
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top P (⋂ j, A j))).comp hlim
  have hprod : ∀ s : Finset κ, P.real (F s) = ∏ j ∈ s, P.real (A j) := by
    intro s
    have h := hX.measure_inter_preimage_eq_mul (S := s) (sets := fun _ ↦ Set.Iic t)
      (fun _ _ ↦ measurableSet_Iic)
    rw [measureReal_def, show F s = ⋂ j ∈ s, X j ⁻¹' Set.Iic t from rfl, h]
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ rfl
  have hp : HasProd (fun j ↦ P.real (A j)) (P.real (⋂ j, A j)) := by
    change Tendsto (fun s : Finset κ ↦ ∏ j ∈ s, P.real (A j)) atTop _
    change Tendsto (fun s : Finset κ ↦ P.real (F s)) atTop
      (𝓝 (P.real (⋂ j, A j))) at hreal
    simpa only [hprod] using hreal
  exact hp.tprod_eq.symm

/-- The distribution function of a countable row supremum is an infinite product of the coordinate
probabilities. -/
lemma measureReal_extSup_le (hnull : IsNullArray ξ P) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    P.real {ω | extSup (fun j ↦ ξ n j ω) ≤ (t : EReal)} =
      ∏' j, P.real {ω | ξ n j ω ≤ t} := by
  rw [setOf_extSup_le _ ht]
  exact measureReal_iInter_eq_tprod (hnull.measurable n) (hnull.iIndepFun_row n)

/-- The positive-tail criterion for countable rows. -/
def PositiveTailCondition {ν : Measure ℝ} : Prop :=
  ∀ x : ℝ, 0 < x → ν {x} = 0 →
    Tendsto (fun n ↦ ∑' j, P {ω | x < ξ n j ω}) atTop (𝓝 (ν (Set.Ioi x)))

/-- The tail criterion used in the proof: no negative limiting mass, and convergence of every
positive non-atomic tail sum. -/
def TailCondition (ν : Measure ℝ) : Prop :=
  ν (Set.Iio 0) = 0 ∧ (PositiveTailCondition (ξ := ξ) (P := P) (ν := ν))

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- Negating a countable null array gives a null array. -/
lemma IsNullArray.neg (hnull : IsNullArray ξ P) :
    IsNullArray (fun n j ω ↦ -ξ n j ω) P where
  measurable := fun n j ↦ (hnull.measurable n j).neg
  iIndepFun_row := fun n ↦ by
    have h := (hnull.iIndepFun_row n).comp (fun _ : ι n ↦ fun y : ℝ ↦ -y)
      (fun _ ↦ measurable_neg)
    simpa [Function.comp_def] using h
  tendsto_iSup_lintegral := by
    simpa [norm_neg] using hnull.tendsto_iSup_lintegral

/-- At a positive threshold, convergence of the distribution function of a countable row supremum
is equivalent to convergence of its tail sums. -/
lemma tendsto_extSup_le_iff_tail_sum (hnull : IsNullArray ξ P) {t : ℝ} (ht : 0 < t)
    (s : ℝ≥0∞) :
    Tendsto (fun n ↦ P.real {ω | extSup (fun j ↦ ξ n j ω) ≤ (t : EReal)}) atTop
        (𝓝 (ENNReal.expNeg s)) ↔
      Tendsto (fun n ↦ ∑' j, P {ω | t < ξ n j ω}) atTop (𝓝 s) := by
  classical
  let c : (n : ℕ) → ι n → ℝ≥0 := fun n j ↦ (P {ω | t < ξ n j ω}).toNNReal
  have hc_coe : ∀ (n : ℕ) (j : ι n), (c n j : ℝ≥0∞) = P {ω | t < ξ n j ω} := by
    intro n j
    have hfin : P {ω | t < ξ n j ω} ≠ ∞ := measure_ne_top _ _
    simp [c, ENNReal.coe_toNNReal hfin]
  have hnull_c : Tendsto (fun n ↦ ⨆ j, min (c n j : ℝ≥0∞) 1) atTop (𝓝 0) := by
    have hsup := Countable.IsNullArray.tendsto_iSup_measure_abs_gt hnull ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsup ?_ ?_
    · exact Eventually.of_forall fun n ↦ zero_le
    · filter_upwards with n
      refine iSup_le fun j ↦ ?_
      have hle : P {ω | t < ξ n j ω} ≤ P {ω | t < |ξ n j ω|} := by
        refine measure_mono fun ω hω ↦ ?_
        have hω' : t < ξ n j ω := hω
        have hξpos : (0 : ℝ) < ξ n j ω := lt_trans ht hω'
        show t < |ξ n j ω|
        rw [abs_of_pos hξpos]
        exact hω'
      calc min (c n j : ℝ≥0∞) 1 ≤ (c n j : ℝ≥0∞) := min_le_left _ _
        _ = P {ω | t < ξ n j ω} := hc_coe n j
        _ ≤ P {ω | t < |ξ n j ω|} := hle
        _ ≤ ⨆ k, P {ω | t < |ξ n k ω|} := le_iSup (fun k : ι n ↦ P {ω | t < |ξ n k ω|}) j
  have hreal : ∀ (n : ℕ) (j : ι n), P.real {ω | ξ n j ω ≤ t} = 1 - (c n j : ℝ) := by
    intro n j
    have hmeas : MeasurableSet {ω : Ω | t < ξ n j ω} :=
      measurableSet_lt measurable_const (hnull.measurable n j)
    have hset : {ω : Ω | ξ n j ω ≤ t} = {ω : Ω | t < ξ n j ω}ᶜ := by
      ext ω
      simp [not_lt]
    rw [hset, probReal_compl_eq_one_sub hmeas]
    have hc : (c n j : ℝ) = P.real {ω | t < ξ n j ω} := by
      change ((c n j : ℝ≥0∞).toReal) = _
      rw [hc_coe n j]
      rfl
    rw [hc]
  have hfunprod : (fun n ↦ P.real {ω | extSup (fun j ↦ ξ n j ω) ≤ (t : EReal)}) =
      fun n ↦ ∏' j, (1 - (c n j : ℝ)) := by
    funext n
    rw [measureReal_extSup_le hnull n ht]
    congr 1
    funext j
    exact hreal n j
  have hfunsum : (fun n ↦ ∑' j, (c n j : ℝ≥0∞)) =
      fun n ↦ ∑' j, P {ω | t < ξ n j ω} := by
    funext n
    congr 1
    funext j
    exact hc_coe n j
  rw [hfunprod, ← hfunsum]
  exact Kallenberg.tendsto_tprod_one_sub_iff_tendsto_tsum c hnull_c s

/-- At a positive threshold, convergence of the distribution function of the reflected countable
row supremum is equivalent to convergence of the negative tail sums. -/
lemma tendsto_extSup_neg_le_iff_tail_sum (hnull : IsNullArray ξ P) {t : ℝ} (ht : 0 < t)
    (s : ℝ≥0∞) :
    Tendsto (fun n ↦ P.real {ω | extSup (fun j ↦ -ξ n j ω) ≤ (t : EReal)}) atTop
        (𝓝 (ENNReal.expNeg s)) ↔
      Tendsto (fun n ↦ ∑' j, P {ω | ξ n j ω < -t}) atTop (𝓝 s) := by
  let ξ' : (n : ℕ) → ι n → Ω → ℝ := fun n j ω ↦ -ξ n j ω
  have h := tendsto_extSup_le_iff_tail_sum (ξ := ξ') (Countable.IsNullArray.neg hnull) ht s
  have htail : ∀ (n : ℕ) (j : ι n),
      P {ω | t < ξ' n j ω} = P {ω | ξ n j ω < -t} := by
    intro n j
    congr 1
    ext ω
    simp only [ξ', Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hfun : (fun n ↦ ∑' j, P {ω | t < ξ' n j ω}) =
      fun n ↦ ∑' j, P {ω | ξ n j ω < -t} := by
    funext n
    congr 1
    funext j
    exact htail n j
  simpa only [ξ', hfun] using h

/-- Convergence of distribution functions at a dense set of real thresholds implies weak
convergence of probability measures on the extended real line. -/
private lemma tendsto_probabilityMeasure_ereal_of_dense_cdf {D : Set ℝ} (hD : Dense D)
    {μs : ℕ → ProbabilityMeasure EReal} {μ : ProbabilityMeasure EReal}
    (hconv : ∀ t ∈ D, Tendsto (fun n ↦ (μs n : Measure EReal).real (Set.Iic (t : EReal))) atTop
      (𝓝 ((μ : Measure EReal).real (Set.Iic (t : EReal))))) :
    Tendsto μs atTop (𝓝 μ) := by
  classical
  have hcompl : ∀ t ∈ D, Tendsto (fun n ↦ (μs n : Measure EReal).real (Set.Ioi (t : EReal)))
      atTop (𝓝 ((μ : Measure EReal).real (Set.Ioi (t : EReal)))) := by
    intro t ht
    have heq : ∀ ρ : ProbabilityMeasure EReal,
        (ρ : Measure EReal).real (Set.Ioi (t : EReal)) =
          1 - (ρ : Measure EReal).real (Set.Iic (t : EReal)) := by
      intro ρ
      have hset : Set.Ioi (t : EReal) = (Set.Iic (t : EReal))ᶜ := by ext z; simp
      rw [hset]
      exact probReal_compl_eq_one_sub measurableSet_Iic
    simp_rw [heq]
    exact tendsto_const_nhds.sub (hconv t ht)
  have hdiff : ∀ s ∈ D, ∀ t ∈ D, s < t →
      Tendsto (fun n ↦ (μs n : Measure EReal).real (Set.Ioc (s : EReal) (t : EReal))) atTop
        (𝓝 ((μ : Measure EReal).real (Set.Ioc (s : EReal) (t : EReal)))) := by
    intro s hs t ht hst
    have heq : ∀ ρ : ProbabilityMeasure EReal,
        (ρ : Measure EReal).real (Set.Ioc (s : EReal) (t : EReal)) =
          (ρ : Measure EReal).real (Set.Iic (t : EReal)) -
            (ρ : Measure EReal).real (Set.Iic (s : EReal)) := by
      intro ρ
      have hset : Set.Ioc (s : EReal) (t : EReal) =
          Set.Iic (t : EReal) \ Set.Iic (s : EReal) := by
        ext z
        simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic]
        constructor
        · rintro ⟨hs, ht⟩
          exact ⟨ht, not_le.mpr hs⟩
        · rintro ⟨ht, hs⟩
          exact ⟨not_le.mp hs, ht⟩
      rw [hset]
      exact measureReal_sdiff (Set.Iic_subset_Iic.mpr (by exact_mod_cast hst.le))
        measurableSet_Iic (measure_ne_top _ _)
    simp_rw [heq]
    exact (hconv t ht).sub (hconv s hs)
  let S : Set (Set EReal) := {s |
    (∃ a ∈ D, ∃ b ∈ D, a < b ∧ s = Set.Ioc (a : EReal) (b : EReal)) ∨
      (∃ a ∈ D, s = Set.Ioi (a : EReal)) ∨ ∃ a ∈ D, s = Set.Iic (a : EReal)}
  have hmaxD {a c : ℝ} (ha : a ∈ D) (hc : c ∈ D) : max a c ∈ D := by
    rcases le_total a c with h | h
    · simpa [max_eq_right h] using hc
    · simpa [max_eq_left h] using ha
  have hminD {a c : ℝ} (ha : a ∈ D) (hc : c ∈ D) : min a c ∈ D := by
    rcases le_total a c with h | h
    · simpa [min_eq_left h] using ha
    · simpa [min_eq_right h] using hc
  have hmaxcoe (a c : ℝ) : ((max a c : ℝ) : EReal) = max (a : EReal) (c : EReal) := by
    exact_mod_cast rfl
  have hmincoe (a c : ℝ) : ((min a c : ℝ) : EReal) = min (a : EReal) (c : EReal) := by
    exact_mod_cast rfl
  have hpi : IsPiSystem S := by
    rintro s (⟨a, ha, b, hb, hab, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      t (⟨c, hc, d, hd, hcd, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) hne
    · obtain ⟨x, hx1, hx2⟩ := hne
      simp only [Set.mem_Ioc] at hx1 hx2
      have hlt : max a c < min b d := by
        have h : max (a : EReal) (c : EReal) < min (b : EReal) (d : EReal) :=
          lt_of_lt_of_le (max_lt hx1.1 hx2.1) (le_min hx1.2 hx2.2)
        rw [← hmaxcoe, ← hmincoe] at h
        exact_mod_cast h
      refine Or.inl ⟨max a c, hmaxD ha hc, min b d, hminD hb hd, hlt, ?_⟩
      rw [hmaxcoe, hmincoe]
      exact Set.Ioc_inter_Ioc
    · obtain ⟨x, hx1, hx2⟩ := hne
      simp only [Set.mem_Ioc, Set.mem_Ioi] at hx1 hx2
      have hlt : max a c < b := by
        have h : max (a : EReal) (c : EReal) < (b : EReal) := max_lt (hx1.1.trans_le hx1.2) (hx2.trans_le hx1.2)
        rw [← hmaxcoe] at h
        exact_mod_cast h
      refine Or.inl ⟨max a c, hmaxD ha hc, b, hb, hlt, ?_⟩
      rw [hmaxcoe]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, max_lt_iff]
      tauto
    · obtain ⟨x, hx1, hx2⟩ := hne
      simp only [Set.mem_Ioc, Set.mem_Iic] at hx1 hx2
      have hlt : a < min b c := by
        have h : (a : EReal) < min (b : EReal) (c : EReal) :=
          lt_of_lt_of_le hx1.1 (le_min hx1.2 hx2)
        rw [← hmincoe] at h
        exact_mod_cast h
      refine Or.inl ⟨a, ha, min b c, hminD hb hc, hlt, ?_⟩
      rw [hmincoe]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, le_min_iff]
      tauto
    · obtain ⟨x, hx1, hx2⟩ := hne
      simp only [Set.mem_Ioc, Set.mem_Ioi] at hx1 hx2
      have hlt : max a c < d := by
        have h : max (a : EReal) (c : EReal) < (d : EReal) := max_lt (hx1.trans_le hx2.2) (hx2.1.trans_le hx2.2)
        rw [← hmaxcoe] at h
        exact_mod_cast h
      refine Or.inl ⟨max a c, hmaxD ha hc, d, hd, hlt, ?_⟩
      rw [hmaxcoe]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, max_lt_iff]
      tauto
    · refine Or.inr (Or.inl ⟨max a c, hmaxD ha hc, ?_⟩)
      rw [hmaxcoe]
      exact Set.Ioi_inter_Ioi
    · obtain ⟨x, hx1, hx2⟩ := hne
      simp only [Set.mem_Ioi, Set.mem_Iic] at hx1 hx2
      have h : (a : EReal) < (c : EReal) := hx1.trans_le hx2
      refine Or.inl ⟨a, ha, c, hc, by exact_mod_cast h, ?_⟩
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
    · obtain ⟨x, hx1, hx2⟩ := hne
      simp only [Set.mem_Ioc, Set.mem_Iic] at hx1 hx2
      have hlt : c < min a d := by
        have h : (c : EReal) < min (a : EReal) (d : EReal) :=
          lt_of_lt_of_le hx2.1 (le_min hx1 hx2.2)
        rw [← hmincoe] at h
        exact_mod_cast h
      refine Or.inl ⟨c, hc, min a d, hminD ha hd, hlt, ?_⟩
      rw [hmincoe]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, le_min_iff]
      tauto
    · obtain ⟨x, hx1, hx2⟩ := hne
      simp only [Set.mem_Ioi, Set.mem_Iic] at hx1 hx2
      have h : (c : EReal) < (a : EReal) := hx2.trans_le hx1
      refine Or.inl ⟨c, hc, a, ha, by exact_mod_cast h, ?_⟩
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc]
      tauto
    · refine Or.inr (Or.inr ⟨min a c, hminD ha hc, ?_⟩)
      rw [hmincoe]
      exact Set.Iic_inter_Iic
  have hmeas : ∀ s ∈ S, MeasurableSet s := by
    rintro s (⟨a, ha, b, hb, hab, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact measurableSet_Ioc
    · exact measurableSet_Ioi
    · exact measurableSet_Iic
  have hnhds : ∀ u : Set EReal, IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u := by
    intro u hu x hx
    have hunhds : u ∈ 𝓝 x := hu.mem_nhds hx
    rcases eq_bot_or_bot_lt x with rfl | hxbot
    · obtain ⟨y, hy⟩ := EReal.mem_nhds_bot_iff.mp hunhds
      obtain ⟨a, haD, hay, ha_y⟩ := hD.exists_between (show y - 1 < y by linarith)
      refine ⟨Set.Iic (a : EReal), Or.inr (Or.inr ⟨a, haD, rfl⟩),
        mem_of_superset (Iio_mem_nhds (EReal.bot_lt_coe a)) Set.Iio_subset_Iic_self, ?_⟩
      intro z hz
      exact hy (show z < (y : EReal) from hz.trans_lt (by exact_mod_cast ha_y))
    rcases eq_top_or_lt_top x with rfl | hxtop
    · obtain ⟨y, hy⟩ := EReal.mem_nhds_top_iff.mp hunhds
      obtain ⟨a, haD, hya, ha_y⟩ := hD.exists_between (show y < y + 1 by linarith)
      exact ⟨Set.Ioi (a : EReal), Or.inr (Or.inl ⟨a, haD, rfl⟩),
        Ioi_mem_nhds (EReal.coe_lt_top a), fun z hz ↦
          hy ((show (y : EReal) < (a : EReal) by exact_mod_cast hya).trans hz)⟩
    lift x to ℝ using ⟨hxtop.ne, hxbot.ne'⟩
    obtain ⟨l, u', hlu⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨⊥, EReal.bot_lt_coe x⟩
      ⟨⊤, EReal.coe_lt_top x⟩).mp hunhds
    obtain ⟨a0, hla0, ha0x⟩ := EReal.exists_between_coe_real hlu.1.1
    obtain ⟨b0, hxb0, hb0u⟩ := EReal.exists_between_coe_real hlu.1.2
    obtain ⟨a, haD, haa0, hax⟩ := hD.exists_between (show a0 < x by exact_mod_cast ha0x)
    obtain ⟨b, hbD, hxb, hbb0⟩ := hD.exists_between (show x < b0 by exact_mod_cast hxb0)
    refine ⟨Set.Ioc (a : EReal) (b : EReal),
      Or.inl ⟨a, haD, b, hbD, hax.trans hxb, rfl⟩,
      Ioc_mem_nhds (by exact_mod_cast hax) (by exact_mod_cast hxb), ?_⟩
    intro z hz
    apply hlu.2
    exact ⟨hla0.trans ((show (a0 : EReal) < (a : EReal) by exact_mod_cast haa0).trans hz.1),
      (hz.2.trans_lt (show (b : EReal) < (b0 : EReal) by exact_mod_cast hbb0)).trans hb0u⟩
  have hmem : ∀ s ∈ S, Tendsto (fun n ↦ μs n s) atTop (𝓝 (μ s)) := by
    rintro s (⟨a, ha, b, hb, hab, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    on_goal 1 => have hreal := hdiff a ha b hb hab
    on_goal 2 => have hreal := hcompl a ha
    on_goal 3 => have hreal := hconv a ha
    all_goals
      have hfin_s (n : ℕ) (X : Set EReal) : (μs n : Measure EReal) X ≠ ∞ := measure_ne_top _ _
      have hfin_μ (X : Set EReal) : (μ : Measure EReal) X ≠ ∞ := measure_ne_top _ _
      have hENN_real := ENNReal.tendsto_ofReal hreal
      have hOfReal_s (n : ℕ) (X : Set EReal) :
          ENNReal.ofReal ((μs n : Measure EReal).real X) = (μs n : Measure EReal) X := by
        rw [measureReal_def, ENNReal.ofReal_toReal (hfin_s n _)]
      have hOfReal_μ (X : Set EReal) : ENNReal.ofReal ((μ : Measure EReal).real X) =
          (μ : Measure EReal) X := by
        rw [measureReal_def, ENNReal.ofReal_toReal (hfin_μ _)]
      have hENN := hENN_real
      simp_rw [hOfReal_s, hOfReal_μ] at hENN
      have hNN := (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp hENN
      simpa [ProbabilityMeasure.coeFn_def, Function.comp_def] using hNN
  exact hpi.tendsto_probabilityMeasure_of_tendsto_of_mem hmeas hnhds hmem

/-- Real thresholds at which the extreme distribution functions will be evaluated. -/
private def goodThresholds (ν : Measure ℝ) : Set ℝ :=
  {t : ℝ | t < 0} ∪ {t : ℝ | 0 < t ∧ ν {t} = 0}

/-- The negative thresholds and positive non-atoms of a Lévy measure form a dense set. -/
private lemma dense_goodThresholds {ν : Measure ℝ} (hν : ν.IsLevyMeasure) :
    Dense (goodThresholds ν) := by
  rw [Metric.dense_iff]
  intro x ε hε
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact ⟨x, by simpa using hε, Or.inl hx⟩
  · refine ⟨-ε / 2, ?_, Or.inl (by change -ε / 2 < (0 : ℝ); linarith [hε])⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have : |-ε / 2 - 0| = ε / 2 := by
      rw [sub_zero, abs_of_neg (by linarith : -ε / 2 < 0)]
      ring
    rw [this]
    linarith
  · have hx4 : 0 < x / 4 := by linarith
    let μ : Measure ℝ := ν.restrict (Set.Ioi (x / 4))
    have hμfin : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      rw [show μ Set.univ = ν (Set.Ioi (x / 4)) from Measure.restrict_apply_univ (Set.Ioi _)]
      have hsub : Set.Ioi (x / 4) ⊆ {t : ℝ | x / 4 ≤ |t|} := by
        intro t ht
        exact le_of_lt (lt_of_lt_of_le ht (le_abs_self t))
      exact lt_of_le_of_lt (measure_mono hsub)
        (Kallenberg.Internal.InfinitelyDivisible.isLevyMeasure_measure_norm_ge_lt_top hν hx4)
    let δ : ℝ := min (ε / 2) (x / 4)
    have hδ : 0 < δ := lt_min (by linarith) hx4
    obtain ⟨t, htball, htμ⟩ := Metric.dense_iff.mp
      (Kallenberg.Internal.InfinitelyDivisible.dense_setOf_measure_singleton_eq_zero μ) x δ hδ
    have ht_dist : |t - x| < ε := by
      rw [Metric.mem_ball, Real.dist_eq] at htball
      have hδle : δ ≤ ε / 2 := min_le_left _ _
      linarith [abs_sub_lt_iff.mp htball]
    have ht_gt : x / 4 < t := by
      rw [Metric.mem_ball, Real.dist_eq] at htball
      have hδle : δ ≤ x / 4 := min_le_right _ _
      have h1 := (abs_sub_lt_iff.mp htball).1
      have h2 := (abs_sub_lt_iff.mp htball).2
      linarith
    have htν : ν {t} = 0 := by
      have htμ' : μ {t} = 0 := by simpa using htμ
      have hrestrict : μ {t} = ν ({t} ∩ Set.Ioi (x / 4)) :=
        Measure.restrict_apply (measurableSet_singleton t)
      rw [hrestrict] at htμ'
      have hinter : ({t} : Set ℝ) ∩ Set.Ioi (x / 4) = {t} := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioi]
        constructor
        · exact fun hy ↦ hy.1
        · intro hy
          subst hy
          exact ⟨rfl, ht_gt⟩
      rwa [hinter] at htμ'
    refine ⟨t, ?_, Or.inr ⟨by linarith, htν⟩⟩
    rwa [Metric.mem_ball, Real.dist_eq]

/-- A countable extended supremum of measurable real functions is measurable. -/
lemma measurable_extSup {κ : Type*} [Countable κ] (x : κ → Ω → ℝ) (hx : ∀ j, Measurable (x j)) :
    Measurable (fun ω ↦ extSup fun j ↦ x j ω) := by
  classical
  by_cases hκ : Nonempty κ
  · simp only [extSup, hκ, ↓reduceIte]
    exact Measurable.iSup fun j ↦ continuous_coe_real_ereal.measurable.comp (hx j)
  · simp only [extSup, hκ, ↓reduceIte]
    exact measurable_const

omit [IsProbabilityMeasure P] in
/-- Almost surely, a countable extended supremum of nonnegative terms is nonnegative. -/
lemma ae_zero_le_extSup (hpos : ∀ n j, ∀ᵐ ω ∂P, 0 ≤ ξ n j ω) (n : ℕ) :
    ∀ᵐ ω ∂P, 0 ≤ extSup (fun j ↦ ξ n j ω) := by
  classical
  filter_upwards [ae_all_iff.mpr (hpos n)] with ω hω
  by_cases hκ : Nonempty (ι n)
  · simp only [extSup, hκ, ↓reduceIte]
    obtain ⟨j⟩ := hκ
    exact (show 0 ≤ (ξ n j ω : EReal) by exact_mod_cast hω j).trans (le_iSup (fun j ↦ (ξ n j ω : EReal)) j)
  · simp [extSup, hκ]

omit [IsProbabilityMeasure P] in
/-- Almost surely, the reflected countable extended supremum of nonnegative terms is nonpositive. -/
lemma ae_extSup_neg_le_zero (hpos : ∀ n j, ∀ᵐ ω ∂P, 0 ≤ ξ n j ω) (n : ℕ) :
    ∀ᵐ ω ∂P, extSup (fun j ↦ -ξ n j ω) ≤ 0 := by
  classical
  filter_upwards [ae_all_iff.mpr (hpos n)] with ω hω
  by_cases hκ : Nonempty (ι n)
  · simp only [extSup, hκ, ↓reduceIte]
    refine iSup_le fun j ↦ ?_
    exact_mod_cast neg_nonpos.mpr (hω j)
  · simp [extSup, hκ]

omit [MeasurableSpace Ω₁] in
/-- The Poisson positive and reflected extremes are nonnegative. -/
private lemma poisson_sSup_nonneg {η : Ω₁ → Measure ℝ} (ω : Ω₁) :
    0 ≤ sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {x}} ∧
      0 ≤ sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {-x}} := by
  constructor <;> apply Real.sSup_nonneg <;> intro x hx <;> exact hx.1

/-- Under the positive-tail criterion, the positive row suprema converge in distribution to the
largest nonnegative Poisson atom. -/
lemma tendstoInDistribution_extSup_of_tail (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, 0 ≤ ξ n j ω) {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁)
    (hT : PositiveTailCondition (ξ := ξ) (P := P) (ν := ν)) :
    TendstoInDistribution (fun n ω ↦ extSup fun j ↦ ξ n j ω) atTop
      (fun ω ↦ ((sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {x}} : ℝ) : EReal)) (fun _ ↦ P) P₁ := by
  let M : Ω₁ → ℝ := fun ω ↦ sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {x}}
  have hM : AEMeasurable M P₁ := Kallenberg.Internal.InfinitelyDivisible.aemeasurable_sSup_poisson_atoms hη hν
  have hME : AEMeasurable (fun ω ↦ (M ω : EReal)) P₁ :=
    continuous_coe_real_ereal.measurable.comp_aemeasurable hM
  refine ⟨fun n ↦ (measurable_extSup _ (hnull.measurable n)).aemeasurable, hME, ?_⟩
  let μs : ℕ → ProbabilityMeasure EReal := fun n ↦
    ⟨P.map (fun ω ↦ extSup fun j ↦ ξ n j ω), inferInstance⟩
  let μ : ProbabilityMeasure EReal := ⟨P₁.map (fun ω ↦ (M ω : EReal)), inferInstance⟩
  change Tendsto μs atTop (𝓝 μ)
  apply tendsto_probabilityMeasure_ereal_of_dense_cdf (dense_goodThresholds hν)
  intro t ht
  have hsrc : ∀ n, (μs n : Measure EReal).real (Set.Iic (t : EReal)) =
      P.real {ω | extSup (fun j ↦ ξ n j ω) ≤ (t : EReal)} := by
    intro n
    exact map_measureReal_apply (measurable_extSup _ (hnull.measurable n)) measurableSet_Iic
  have htgt : (μ : Measure EReal).real (Set.Iic (t : EReal)) =
      P₁.real {ω | M ω ≤ t} := by
    change (P₁.map (fun ω ↦ (M ω : EReal))).real (Set.Iic (t : EReal)) = _
    rw [map_measureReal_apply_of_aemeasurable hME measurableSet_Iic]
    congr 1
    ext ω
    simp
  simp_rw [hsrc, htgt]
  rcases ht with ht | ⟨ht, hνt⟩
  · change t < 0 at ht
    have hzero : ∀ n, P.real {ω | extSup (fun j ↦ ξ n j ω) ≤ (t : EReal)} = 0 := by
      intro n
      rw [measureReal_eq_zero_iff (measure_ne_top _ _), ← compl_mem_ae_iff]
      filter_upwards [ae_zero_le_extSup hpos n] with ω hω hle
      have ht0 : (t : EReal) < 0 := by exact_mod_cast ht
      exact (not_le_of_gt ht0) (hω.trans hle)
    have hzero' : P₁.real {ω | M ω ≤ t} = 0 := by
      rw [measureReal_eq_zero_iff (measure_ne_top _ _), ← compl_mem_ae_iff]
      filter_upwards with ω hle
      change M ω ≤ t at hle
      have hnonneg : 0 ≤ M ω := (poisson_sSup_nonneg ω).1
      linarith
    simp_rw [hzero, hzero']
    exact tendsto_const_nhds
  · have htail := hT t ht hνt
    have hcdf := (tendsto_extSup_le_iff_tail_sum hnull ht (ν (Set.Ioi t))).mpr htail
    have htarget := Kallenberg.Internal.InfinitelyDivisible.measureReal_sSup_atoms_le hη hν ht
    have hfin : ν (Set.Ioi t) ≠ ∞ := by
      refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
        (Kallenberg.Internal.InfinitelyDivisible.isLevyMeasure_measure_norm_ge_lt_top hν ht))
      intro x hx
      exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
    have hexp : ENNReal.expNeg (ν (Set.Ioi t)) = Real.exp (-(ν (Set.Ioi t)).toReal) := by
      rw [ENNReal.expNeg, ite_eq_right hfin]
    rw [htarget, ← hexp]
    exact hcdf

/-- Under the full tail criterion, the reflected row suprema converge in distribution to the
largest reflected nonnegative Poisson atom. -/
lemma tendstoInDistribution_extSup_neg_of_tail (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, 0 ≤ ξ n j ω) {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁)
    (hT : TailCondition (ξ := ξ) (P := P) ν) :
    TendstoInDistribution (fun n ω ↦ extSup fun j ↦ -ξ n j ω) atTop
      (fun ω ↦ ((sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {-x}} : ℝ) : EReal)) (fun _ ↦ P) P₁ := by
  let M : Ω₁ → ℝ := fun ω ↦ sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {-x}}
  have hM : AEMeasurable M P₁ := Kallenberg.Internal.InfinitelyDivisible.aemeasurable_sSup_poisson_neg_atoms hη hν
  have hME : AEMeasurable (fun ω ↦ (M ω : EReal)) P₁ :=
    continuous_coe_real_ereal.measurable.comp_aemeasurable hM
  refine ⟨fun n ↦ (measurable_extSup _ fun j ↦ (hnull.measurable n j).neg).aemeasurable, hME, ?_⟩
  let μs : ℕ → ProbabilityMeasure EReal := fun n ↦
    ⟨P.map (fun ω ↦ extSup fun j ↦ -ξ n j ω), inferInstance⟩
  let μ : ProbabilityMeasure EReal := ⟨P₁.map (fun ω ↦ (M ω : EReal)), inferInstance⟩
  change Tendsto μs atTop (𝓝 μ)
  apply tendsto_probabilityMeasure_ereal_of_dense_cdf (dense_goodThresholds hν)
  intro t ht
  have hsrc : ∀ n, (μs n : Measure EReal).real (Set.Iic (t : EReal)) =
      P.real {ω | extSup (fun j ↦ -ξ n j ω) ≤ (t : EReal)} := by
    intro n
    exact map_measureReal_apply (measurable_extSup _ fun j ↦ (hnull.measurable n j).neg)
      measurableSet_Iic
  have htgt : (μ : Measure EReal).real (Set.Iic (t : EReal)) =
      P₁.real {ω | M ω ≤ t} := by
    change (P₁.map (fun ω ↦ (M ω : EReal))).real (Set.Iic (t : EReal)) = _
    rw [map_measureReal_apply_of_aemeasurable hME measurableSet_Iic]
    congr 1
    ext ω
    simp
  simp_rw [hsrc, htgt]
  rcases ht with ht | ⟨ht, hνt⟩
  · change t < 0 at ht
    have hnull' := Countable.IsNullArray.tendsto_iSup_measure_abs_gt hnull
      (show 0 < -t / 2 by linarith)
    have hbound : ∀ n, P {ω | extSup (fun j ↦ -ξ n j ω) ≤ (t : EReal)} ≤
        ⨆ j, P {ω | -t / 2 < |ξ n j ω|} := by
      intro n
      by_cases hκ : Nonempty (ι n)
      · have hne := hκ
        obtain ⟨j⟩ := hκ
        refine (measure_mono ?_).trans (le_iSup (fun j ↦ P {ω | -t / 2 < |ξ n j ω|}) j)
        intro ω hω
        change extSup (fun j ↦ -ξ n j ω) ≤ (t : EReal) at hω
        change -t / 2 < |ξ n j ω|
        have hcoord : (-ξ n j ω : EReal) ≤ (t : EReal) := by
          have hω' : (⨆ j, (-ξ n j ω : EReal)) ≤ (t : EReal) := by
            simpa [extSup, hne] using hω
          exact (le_iSup (fun j ↦ (-ξ n j ω : EReal)) j).trans hω'
        have hreal : -ξ n j ω ≤ t := by exact_mod_cast hcoord
        rw [abs_of_nonneg (by linarith : 0 ≤ ξ n j ω)]
        linarith
      · have hempty : {ω | extSup (fun j ↦ -ξ n j ω) ≤ (t : EReal)} = ∅ := by
          have ht0 : ¬ (0 : EReal) ≤ (t : EReal) := by exact_mod_cast (not_le.mpr ht)
          ext ω
          simp [extSup, hκ, ht0]
        rw [hempty]
        simp
    have hreal : Tendsto (fun n ↦ P {ω | extSup (fun j ↦ -ξ n j ω) ≤ (t : EReal)}) atTop
        (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnull'
      (fun _ ↦ zero_le) hbound
    have hreal' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hreal
    have hzero' : P₁.real {ω | M ω ≤ t} = 0 := by
      rw [measureReal_eq_zero_iff (measure_ne_top _ _), ← compl_mem_ae_iff]
      filter_upwards with ω hle
      change M ω ≤ t at hle
      have hnonneg : 0 ≤ M ω := (poisson_sSup_nonneg ω).2
      linarith
    rw [hzero']
    simpa [measureReal_def, Function.comp_def] using hreal'
  · have hrow : ∀ n, P.real {ω | extSup (fun j ↦ -ξ n j ω) ≤ (t : EReal)} = 1 := by
      intro n
      have heq : {ω | extSup (fun j ↦ -ξ n j ω) ≤ (t : EReal)} =ᵐ[P] Set.univ := by
        filter_upwards [ae_extSup_neg_le_zero hpos n] with ω hω
        simp only [Set.mem_univ]
        have ht0 : (0 : EReal) ≤ (t : EReal) := by exact_mod_cast ht.le
        exact eq_true (hω.trans ht0)
      rw [measureReal_congr heq]
      exact probReal_univ
    have hνneg : ν (Set.Iio (-t)) = 0 := by
      apply measure_mono_null (Set.Iio_subset_Iio (show -t ≤ 0 by linarith)) hT.1
    have htarget := Kallenberg.Internal.InfinitelyDivisible.measureReal_sSup_neg_atoms_le hη hν ht
    simp_rw [hrow]
    rw [htarget, hνneg]
    simp
/-- If the distribution function above zero of the image of `M` has the Poisson-extreme form,
then `M` has no atom at every positive point that is not an atom of the intensity measure. -/
private lemma measureReal_map_singleton_eq_zero_of_cdf_exp_countable
    {M : Ω₁ → ℝ} (_hM : AEMeasurable M P₁) {κ : Measure ℝ}
    (hκfin : ∀ s : ℝ, 0 < s → κ (Set.Ioi s) ≠ ∞)
    (hCDF : ∀ s : ℝ, 0 < s →
      (P₁.map M).real (Set.Iic s) = Real.exp (-(κ (Set.Ioi s)).toReal))
    {t : ℝ} (ht : 0 < t) (hκt : κ {t} = 0) :
    (P₁.map M).real {t} = 0 := by
  classical
  let μ : Measure ℝ := P₁.map M
  let s : ℕ → ℝ :=
    fun k ↦ t * ((((k + 1 : ℕ) : ℝ)) / ((((k + 1 : ℕ) : ℝ)) + 1))
  have hs_pos : ∀ k : ℕ, 0 < s k := by
    intro k
    dsimp [s]
    positivity
  have hs_lt : ∀ k : ℕ, s k < t := by
    intro k
    dsimp [s]
    have hden : 0 < (((k + 1 : ℕ) : ℝ) + 1) := by positivity
    have hratio : (((k + 1 : ℕ) : ℝ)) / ((((k + 1 : ℕ) : ℝ)) + 1) < 1 := by
      rw [div_lt_one hden]
      linarith
    have hpos : 0 < (((k + 1 : ℕ) : ℝ)) / ((((k + 1 : ℕ) : ℝ)) + 1) := by positivity
    nlinarith [ht]
  have hs_mono : Monotone s := by
    intro m n hmn
    dsimp [s]
    have hposm : 0 < (((m + 1 : ℕ) : ℝ) + 1) := by positivity
    have hposn : 0 < (((n + 1 : ℕ) : ℝ) + 1) := by positivity
    have hmn' : (((m + 1 : ℕ) : ℝ)) ≤ (((n + 1 : ℕ) : ℝ)) :=
      Nat.cast_le.mpr (Nat.add_le_add_right hmn 1)
    have hratio : (((m + 1 : ℕ) : ℝ)) / ((((m + 1 : ℕ) : ℝ)) + 1) ≤
        (((n + 1 : ℕ) : ℝ)) / ((((n + 1 : ℕ) : ℝ)) + 1) := by
      rw [div_le_div_iff₀ hposm hposn]
      nlinarith
    exact mul_le_mul_of_nonneg_left hratio ht.le
  have hs_tend : Tendsto s atTop (𝓝 t) := by
    have hbase : Tendsto (fun k : ℕ ↦
        (((k + 1 : ℕ) : ℝ)) / ((((k + 1 : ℕ) : ℝ)) + 1)) atTop (𝓝 1) :=
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_natCast_div_add_atTop (1 : ℝ))
    have hmul := hbase.const_mul t
    simpa [s] using hmul
  let A : ℕ → Set ℝ := fun k ↦ Set.Ioi (s k)
  have hAanti : Antitone A := by
    intro m n hmn x hx
    simp only [A, Set.mem_Ioi] at hx ⊢
    exact lt_of_le_of_lt (hs_mono hmn) hx
  have hinter : (⋂ k : ℕ, A k) = Set.Ici t := by
    ext x
    constructor
    · intro hx
      by_contra hnot
      have hxlt : x < t := lt_of_not_ge hnot
      have hev : ∀ᶠ k : ℕ in atTop, x < s k :=
        hs_tend.eventually (Ioi_mem_nhds hxlt)
      obtain ⟨k, hk⟩ := hev.exists
      have hxk : x ∈ A k := Set.mem_iInter.mp hx k
      simp only [A, Set.mem_Ioi] at hxk
      exact (not_lt_of_ge hxk.le) hk
    · intro hx
      rw [Set.mem_iInter]
      intro k
      simp only [A]
      exact lt_of_lt_of_le (hs_lt k) hx
  have hIci_eq : Set.Ici t = Set.Ioi t ∪ {t} := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases h : t < x
      · exact Or.inl h
      · exact Or.inr (le_antisymm (not_lt.mp h) hx)
    · rintro (h | rfl)
      · exact h.le
      · exact le_rfl
  have hIci_measure : κ (Set.Ici t) = κ (Set.Ioi t) := by
    rw [hIci_eq, measure_union]
    · simp [hκt]
    · exact Set.disjoint_singleton_right.mpr (fun h ↦ lt_irrefl t h)
    · exact measurableSet_singleton t
  have hκ_t_fin : κ (Set.Ioi t) ≠ ∞ := by
    refine ne_top_of_le_ne_top (hκfin (t / 2) (by positivity)) ?_
    exact measure_mono (Set.Ioi_subset_Ioi (by linarith))
  have hκseq_enn : Tendsto (fun k ↦ κ (A k)) atTop (𝓝 (κ (Set.Ioi t))) := by
    have hA0eq : A 0 = Set.Ioi (t / 2) := by
      dsimp [A, s]
      congr 1
      norm_num
      ring
    have hA0 : κ (A 0) ≠ ∞ := by
      rw [hA0eq]
      exact hκfin (t / 2) (by positivity)
    have h := tendsto_measure_iInter_atTop (μ := κ) (s := A)
      (fun k ↦ measurableSet_Ioi.nullMeasurableSet) hAanti ⟨0, hA0⟩
    have h' : Tendsto (fun k ↦ κ (A k)) atTop (𝓝 (κ (Set.Ici t))) := by
      simpa [hinter, Function.comp_def] using h
    simpa [hIci_measure] using h'
  have hκseq : Tendsto (fun k ↦ (κ (A k)).toReal) atTop (𝓝 ((κ (Set.Ioi t)).toReal)) :=
    (ENNReal.tendsto_toReal hκ_t_fin).comp hκseq_enn
  have hCDFseq : Tendsto (fun k ↦ μ.real (Set.Iic (s k))) atTop
      (𝓝 (μ.real (Set.Iic t))) := by
    have hexp0 : Tendsto (fun k ↦ Real.exp (-(κ (A k)).toReal)) atTop
        (𝓝 (Real.exp (-(κ (Set.Ioi t)).toReal))) :=
      Real.continuous_exp.continuousAt.tendsto.comp hκseq.neg
    have hEqFun : (fun k : ℕ ↦ μ.real (Set.Iic (s k))) =
        fun k : ℕ ↦ Real.exp (-(κ (A k)).toReal) := by
      funext k
      simpa [A] using hCDF (s k) (hs_pos k)
    rw [hEqFun, hCDF t ht]
    exact hexp0
  have hUnion : (⋃ k : ℕ, Set.Iic (s k)) = Set.Iio t := by
    ext x
    constructor
    · intro hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨k, hk⟩ := hx
      exact lt_of_le_of_lt (Set.mem_Iic.mp hk) (hs_lt k)
    · intro hx
      have hev : ∀ᶠ k : ℕ in atTop, x < s k :=
        hs_tend.eventually (Ioi_mem_nhds hx)
      obtain ⟨k, hk⟩ := hev.exists
      rw [Set.mem_iUnion]
      exact ⟨k, hk.le⟩
  have hCDFunion : Tendsto (fun k ↦ μ.real (Set.Iic (s k))) atTop
      (𝓝 (μ.real (Set.Iio t))) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) (s := fun k ↦ Set.Iic (s k))
      (fun m n hmn ↦ Set.Iic_subset_Iic.mpr (hs_mono hmn))
    have h'enn : Tendsto (fun k ↦ μ (Set.Iic (s k))) atTop (𝓝 (μ (Set.Iio t))) := by
      simpa [Function.comp_def, hUnion] using h
    have h' : Tendsto (fun k ↦ (μ (Set.Iic (s k))).toReal) atTop
        (𝓝 ((μ (Set.Iio t)).toReal)) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ (Set.Iio t))).comp h'enn
    simpa [measureReal_def] using h'
  have hIcc_eq_Iio : μ.real (Set.Iic t) = μ.real (Set.Iio t) :=
    tendsto_nhds_unique hCDFseq hCDFunion
  have hsplit : μ.real (Set.Iic t) = μ.real (Set.Iio t) + μ.real {t} := by
    have h_eq : Set.Iic t = Set.Iio t ∪ {t} := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases lt_or_eq_of_le hx with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr heq
      · rintro (h | rfl)
        · exact h.le
        · exact le_rfl
    rw [h_eq]
    exact measureReal_union (Set.disjoint_singleton_right.mpr (fun h ↦ lt_irrefl t h))
      (measurableSet_singleton t)
  linarith

/-- Convergence in distribution of the positive row suprema implies convergence of every positive
non-atomic tail sum. -/
lemma tendsto_tail_of_extSup_tendstoInDistribution (hnull : IsNullArray ξ P)
    {ν : Measure ℝ} (hν : ν.IsLevyMeasure) {η : Ω₁ → Measure ℝ}
    (hη : IsPoissonProcess η ν P₁)
    (hmax : TendstoInDistribution (fun n ω ↦ extSup fun j ↦ ξ n j ω) atTop
      (fun ω ↦ ((sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {x}} : ℝ) : EReal)) (fun _ ↦ P) P₁)
    {t : ℝ} (ht : 0 < t) (hνt : ν {t} = 0) :
    Tendsto (fun n ↦ ∑' j, P {ω | t < ξ n j ω}) atTop (𝓝 (ν (Set.Ioi t))) := by
  let M : Ω₁ → ℝ := fun ω ↦ sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {x}}
  have hM : AEMeasurable M P₁ := Kallenberg.Internal.InfinitelyDivisible.aemeasurable_sSup_poisson_atoms hη hν
  have hME : AEMeasurable (fun ω ↦ (M ω : EReal)) P₁ :=
    continuous_coe_real_ereal.measurable.comp_aemeasurable hM
  have hκfin : ∀ s : ℝ, 0 < s → ν (Set.Ioi s) ≠ ∞ := by
    intro s hs
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (Kallenberg.Internal.InfinitelyDivisible.isLevyMeasure_measure_norm_ge_lt_top hν hs))
    intro x hx
    exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
  have hCDF : ∀ s : ℝ, 0 < s → (P₁.map M).real (Set.Iic s) =
      Real.exp (-(ν (Set.Ioi s)).toReal) := by
    intro s hs
    rw [map_measureReal_apply_of_aemeasurable hM measurableSet_Iic]
    exact Kallenberg.Internal.InfinitelyDivisible.measureReal_sSup_atoms_le hη hν hs
  have hreal_sing := measureReal_map_singleton_eq_zero_of_cdf_exp_countable hM hκfin hCDF ht hνt
  have hsing_real : (P₁.map M) {t} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal_sing
  have hsing : (P₁.map (fun ω ↦ (M ω : EReal))) {(t : EReal)} = 0 := by
    rw [Measure.map_apply_of_aemeasurable hME (measurableSet_singleton (t : EReal))]
    have hpre : (fun ω ↦ (M ω : EReal)) ⁻¹' {(t : EReal)} = {ω | M ω = t} := by
      ext ω
      simp
    rw [hpre]
    change P₁ (M ⁻¹' {t}) = 0
    rw [← Measure.map_apply_of_aemeasurable hM (measurableSet_singleton t)]
    exact hsing_real
  have hfront : (P₁.map (fun ω ↦ (M ω : EReal))) (frontier (Set.Iic (t : EReal))) = 0 :=
    measure_mono_null (frontier_Iic_subset (t : EReal)) hsing
  have hconv_enn := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (E := Set.Iic (t : EReal)) hmax.tendsto hfront
  have hconv_real := (ENNReal.tendsto_toReal
    (measure_ne_top (P₁.map (fun ω ↦ (M ω : EReal))) _)).comp hconv_enn
  have hsrc : ∀ n, (P.map (fun ω ↦ extSup fun j ↦ ξ n j ω)).real (Set.Iic (t : EReal)) =
      P.real {ω | extSup (fun j ↦ ξ n j ω) ≤ (t : EReal)} := by
    intro n
    exact map_measureReal_apply (measurable_extSup _ (hnull.measurable n)) measurableSet_Iic
  have htgt : (P₁.map (fun ω ↦ (M ω : EReal))).real (Set.Iic (t : EReal)) =
      P₁.real {ω | M ω ≤ t} := by
    rw [map_measureReal_apply_of_aemeasurable hME measurableSet_Iic]
    congr 1
    ext ω
    simp
  change Tendsto (fun n ↦ (P.map (fun ω ↦ extSup fun j ↦ ξ n j ω)).real
      (Set.Iic (t : EReal))) atTop
    (𝓝 ((P₁.map (fun ω ↦ (M ω : EReal))).real (Set.Iic (t : EReal)))) at hconv_real
  simp_rw [hsrc, htgt] at hconv_real
  have htarget := Kallenberg.Internal.InfinitelyDivisible.measureReal_sSup_atoms_le hη hν ht
  have hexp : ENNReal.expNeg (ν (Set.Ioi t)) = Real.exp (-(ν (Set.Ioi t)).toReal) := by
    rw [ENNReal.expNeg, ite_eq_right (hκfin t ht)]
  have hcdf : Tendsto (fun n ↦ P.real {ω | extSup (fun j ↦ ξ n j ω) ≤ (t : EReal)}) atTop
      (𝓝 (ENNReal.expNeg (ν (Set.Ioi t)))) := by
    rw [hexp, ← htarget]
    exact hconv_real
  exact (tendsto_extSup_le_iff_tail_sum hnull ht (ν (Set.Ioi t))).mp hcdf

/-- If both row extremes converge to the Poisson extremes, then the full tail criterion holds. -/
lemma tailCondition_of_extremes (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, 0 ≤ ξ n j ω) {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁)
    (hmax : TendstoInDistribution (fun n ω ↦ extSup fun j ↦ ξ n j ω) atTop
      (fun ω ↦ ((sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {x}} : ℝ) : EReal)) (fun _ ↦ P) P₁)
    (hneg : TendstoInDistribution (fun n ω ↦ extSup fun j ↦ -ξ n j ω) atTop
      (fun ω ↦ ((sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {-x}} : ℝ) : EReal)) (fun _ ↦ P) P₁) :
    TailCondition (ξ := ξ) (P := P) ν := by
  refine ⟨?_, fun t ht hνt ↦ tendsto_tail_of_extSup_tendstoInDistribution hnull hν hη hmax ht hνt⟩
  have hzero : ∀ t : ℝ, 0 < t → ν (Set.Iio (-t)) = 0 := by
    intro t ht
    let M : Ω₁ → ℝ := fun ω ↦ sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {-x}}
    have hM : AEMeasurable M P₁ := Kallenberg.Internal.InfinitelyDivisible.aemeasurable_sSup_poisson_neg_atoms hη hν
    have hME : AEMeasurable (fun ω ↦ (M ω : EReal)) P₁ :=
      continuous_coe_real_ereal.measurable.comp_aemeasurable hM
    let μs : ℕ → ProbabilityMeasure EReal := fun n ↦
      ⟨P.map (fun ω ↦ extSup fun j ↦ -ξ n j ω), inferInstance⟩
    let μ : ProbabilityMeasure EReal := ⟨P₁.map (fun ω ↦ (M ω : EReal)), inferInstance⟩
    have hrow : ∀ n, P.real {ω | extSup (fun j ↦ -ξ n j ω) ≤ (t : EReal)} = 1 := by
      intro n
      have heq : {ω | extSup (fun j ↦ -ξ n j ω) ≤ (t : EReal)} =ᵐ[P] Set.univ := by
        filter_upwards [ae_extSup_neg_le_zero hpos n] with ω hω
        simp only [Set.mem_univ]
        exact eq_true (hω.trans (by exact_mod_cast ht.le))
      rw [measureReal_congr heq]
      exact probReal_univ
    have hsrc : ∀ n, (μs n : Measure EReal).real (Set.Iic (t : EReal)) =
        P.real {ω | extSup (fun j ↦ -ξ n j ω) ≤ (t : EReal)} := by
      intro n
      exact map_measureReal_apply (measurable_extSup _ fun j ↦ (hnull.measurable n j).neg)
        measurableSet_Iic
    have hconstReal : Tendsto (fun n ↦ (μs n : Measure EReal).real (Set.Iic (t : EReal))) atTop
        (𝓝 1) := by simp_rw [hsrc, hrow]; exact tendsto_const_nhds
    have hconst : Tendsto (fun n ↦ (μs n : Measure EReal) (Set.Iic (t : EReal))) atTop (𝓝 1) := by
      apply (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) ENNReal.one_ne_top).mp
      simpa [measureReal_def] using hconstReal
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hneg.tendsto
      (F := Set.Iic (t : EReal)) isClosed_Iic
    rw [hconst.limsup_eq] at hlim
    have hge : 1 ≤ (μ : Measure EReal).real (Set.Iic (t : EReal)) := by
      have h := ENNReal.toReal_mono
        (show (P₁.map (fun ω ↦ (M ω : EReal))) (Set.Iic (t : EReal)) ≠ ∞ from
          measure_ne_top _ _) hlim
      change 1 ≤ (P₁.map (fun ω ↦ (M ω : EReal))).real (Set.Iic (t : EReal))
      simpa [measureReal_def] using h
    have heq : (μ : Measure EReal).real (Set.Iic (t : EReal)) = 1 :=
      le_antisymm measureReal_le_one hge
    have htgt : (μ : Measure EReal).real (Set.Iic (t : EReal)) = P₁.real {ω | M ω ≤ t} := by
      change (P₁.map (fun ω ↦ (M ω : EReal))).real (Set.Iic (t : EReal)) = _
      rw [map_measureReal_apply_of_aemeasurable hME measurableSet_Iic]
      congr 1
      ext ω
      simp
    have htarget := Kallenberg.Internal.InfinitelyDivisible.measureReal_sSup_neg_atoms_le hη hν ht
    rw [htgt] at heq
    change P₁.real {ω | M ω ≤ t} = Real.exp (-(ν (Set.Iio (-t))).toReal) at htarget
    rw [htarget] at heq
    have hlog : -(ν (Set.Iio (-t))).toReal = 0 := by
      have h := congrArg Real.log heq.symm
      simpa using h
    have hrealzero : (ν (Set.Iio (-t))).toReal = 0 := neg_eq_zero.mp hlog
    exact (measureReal_eq_zero_iff (by
      refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
        (Kallenberg.Internal.InfinitelyDivisible.isLevyMeasure_measure_norm_ge_lt_top hν ht))
      intro x hx
      have hx' : x < -t := hx
      have hx0 : x < 0 := by linarith
      change t ≤ |x|
      rw [abs_of_neg hx0]
      linarith)).mp hrealzero
  have hUnion : (⋃ k : ℕ, Set.Iio (-(1 / (k + 1 : ℝ)))) = Set.Iio 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      change x < -(1 / (k + 1 : ℝ)) at hk
      have hk0 : 0 < 1 / (k + 1 : ℝ) := by positivity
      change x < 0
      linarith
    · intro hx
      change x < 0 at hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) (show 0 < -x by linarith)
      apply Set.mem_iUnion.mpr ⟨k, ?_⟩
      change x < -(1 / (k + 1 : ℝ))
      linarith
  rw [← hUnion]
  exact measure_iUnion_null fun k ↦ hzero (1 / (k + 1 : ℝ)) (by positivity)

/-- A continuous ramp from `0` at `a` to `1` at `b`. -/
private noncomputable def ramp (a b : ℝ) (x : ℝ) : ℝ := max 0 (min 1 ((x - a) / (b - a)))

private lemma continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  fun_prop

private lemma ramp_nonneg (a b x : ℝ) : 0 ≤ ramp a b x := le_max_left _ _

private lemma ramp_le_one (a b x : ℝ) : ramp a b x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma ramp_eq_zero_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : ramp a b x = 0 := by
  unfold ramp
  have h1 : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h2 : min (1 : ℝ) ((x - a) / (b - a)) ≤ 0 := (min_le_right _ _).trans h1
  exact max_eq_left h2

private lemma ramp_eq_one_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : ramp a b x = 1 := by
  unfold ramp
  have h1 : 1 ≤ (x - a) / (b - a) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [min_eq_left h1]
  exact max_eq_right zero_le_one

private lemma tendsto_ramp_atTop {a b : ℝ} (hab : a < b) : Tendsto (ramp a b) atTop (𝓝 1) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop b] with x hx
  exact (ramp_eq_one_of_ge hab hx).symm

private lemma tendsto_ramp_atBot {a b : ℝ} (hab : a < b) : Tendsto (ramp a b) atBot (𝓝 0) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_le_atBot a] with x hx
  exact (ramp_eq_zero_of_le hab hx).symm

/-- Compact bump: a continuous function equal to `1` on `[b, c]` and supported in `(a, d)`. -/
private noncomputable def bump (a b c d : ℝ) (x : ℝ) : ℝ :=
  ramp a b x * (1 - ramp c d x)

private lemma continuous_bump (a b c d : ℝ) : Continuous (bump a b c d) := by
  unfold bump
  exact (continuous_ramp a b).mul (continuous_const.sub (continuous_ramp c d))

private lemma bump_nonneg (a b c d x : ℝ) : 0 ≤ bump a b c d x :=
  mul_nonneg (ramp_nonneg a b x) (sub_nonneg.mpr (ramp_le_one c d x))

private lemma bump_le_one (a b c d x : ℝ) : bump a b c d x ≤ 1 := by
  have h2 := ramp_le_one a b x
  have h3 := ramp_nonneg c d x
  have h4 := ramp_le_one c d x
  have h5 : 1 - ramp c d x ≤ 1 := by linarith
  unfold bump
  calc ramp a b x * (1 - ramp c d x) ≤ 1 * 1 :=
        mul_le_mul h2 h5 (by linarith) zero_le_one
    _ = 1 := one_mul 1

private lemma bump_eq_zero_of_le {a b c d x : ℝ} (hab : a < b) (hx : x ≤ a) :
    bump a b c d x = 0 := by
  simp [bump, ramp_eq_zero_of_le hab hx]

private lemma bump_eq_one_of_mem {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hbx : b ≤ x) (hxc : x ≤ c) : bump a b c d x = 1 := by
  have h1 : ramp a b x = 1 := ramp_eq_one_of_ge hab hbx
  have h2 : ramp c d x = 0 := ramp_eq_zero_of_le hcd hxc
  simp [bump, h1, h2]

private lemma isPuncturedTest_bump {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (_hbc : b ≤ c)
    (hcd : c < d) : IsPuncturedTest (bump a b c d) := by
  refine ⟨continuous_bump a b c d, fun x ↦ bump_nonneg a b c d x, ?_, ?_⟩
  · rw [Metric.eventually_nhds_iff]
    refine ⟨a, ha, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    exact bump_eq_zero_of_le hab ((le_abs_self x).trans (le_of_lt hx))
  · refine ⟨0, ?_⟩
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · have hzero : Tendsto (fun x : ℝ ↦ ramp a b x) atBot (𝓝 0) := tendsto_ramp_atBot hab
      have hone : Tendsto (fun x : ℝ ↦ 1 - ramp c d x) atBot (𝓝 1) := by
        have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atBot (𝓝 1)).sub
          (tendsto_ramp_atBot hcd)
        simpa using h
      unfold bump
      simpa using hzero.mul hone
    · have hone : Tendsto (fun x : ℝ ↦ ramp a b x) atTop (𝓝 1) := tendsto_ramp_atTop hab
      have hzero : Tendsto (fun x : ℝ ↦ 1 - ramp c d x) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1)).sub
          (tendsto_ramp_atTop hcd)
        simpa using h
      unfold bump
      simpa using hone.mul hzero

/-- A punctured test equal to `1` on both far tails and zero near `0`. -/
private lemma isPuncturedTest_holed {R η : ℝ} (hη : 0 < η) (hηR : η < R) :
    IsPuncturedTest (fun x : ℝ ↦
      max (ramp (R - η) R x) (1 - ramp (-R) (-R + η) x)) := by
  refine ⟨(continuous_ramp _ _).max (continuous_const.sub (continuous_ramp _ _)),
    fun x ↦ le_trans (ramp_nonneg _ _ _) (le_max_left _ _), ?_, ?_⟩
  · rw [Metric.eventually_nhds_iff]
    refine ⟨R - η, by linarith, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    have h1 : x ≤ R - η := (le_abs_self x).trans (le_of_lt hx)
    have h2 : -R + η ≤ x := by linarith [hx, neg_abs_le x]
    have hr1 : ramp (R - η) R x = 0 := ramp_eq_zero_of_le (by linarith) h1
    have hr2 : ramp (-R) (-R + η) x = 1 := ramp_eq_one_of_ge (by linarith) h2
    simp [hr1, hr2]
  · refine ⟨1, ?_⟩
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_le_atBot (-R)] with x hx
      have h1 : ramp (R - η) R x = 0 := ramp_eq_zero_of_le (by linarith) (by linarith)
      have h2 : ramp (-R) (-R + η) x = 0 := ramp_eq_zero_of_le (by linarith) hx
      simp [h1, h2]
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_ge_atTop R] with x hx
      have h1 : ramp (R - η) R x = 1 := ramp_eq_one_of_ge (by linarith) hx
      simp [h1]
      linarith [ramp_nonneg (-R) (-R + η) x]

private lemma holed_le_one (R η x : ℝ) :
    max (ramp (R - η) R x) (1 - ramp (-R) (-R + η) x) ≤ 1 :=
  max_le (ramp_le_one _ _ _) (by linarith [ramp_nonneg (-R) (-R + η) x])

private lemma holed_le_indicator {R η : ℝ} (hη : 0 < η) (_hηR : η < R) (x : ℝ) :
    max (ramp (R - η) R x) (1 - ramp (-R) (-R + η) x) ≤
      Set.indicator {x : ℝ | R - η ≤ |x|} (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : R - η ≤ |x|
  · have hmem : x ∈ {x : ℝ | R - η ≤ |x|} := hx
    rw [Set.indicator_of_mem hmem]
    exact holed_le_one R η x
  · have hxlt : |x| < R - η := lt_of_not_ge hx
    have h1 : x ≤ R - η := (le_abs_self x).trans hxlt.le
    have h2 : -R + η ≤ x := by linarith [hxlt, neg_abs_le x]
    have hr1 : ramp (R - η) R x = 0 := ramp_eq_zero_of_le (by linarith) h1
    have hr2 : ramp (-R) (-R + η) x = 1 := ramp_eq_one_of_ge (by linarith) h2
    have hnot : x ∉ {x : ℝ | R - η ≤ |x|} := hx
    rw [Set.indicator_of_notMem hnot, hr1, hr2]
    simp

/-- Vague convergence forces every fixed positive tail of the row measures to be finite
eventually. -/
private lemma eventually_measure_Ioi_lt_top_of_tendstoPunctured {μ : ℕ → Measure ℝ}
    {ν : Measure ℝ} (hA : TendstoPunctured μ atTop ν) (hν : ν.IsLevyMeasure) {t : ℝ}
    (ht : 0 < t) : ∀ᶠ n in atTop, μ n (Set.Ioi t) < ∞ := by
  let g : ℝ → ℝ := fun x ↦ max (ramp (t - t / 2) t x) (1 - ramp (-t) (-t + t / 2) x)
  have hg : IsPuncturedTest g := isPuncturedTest_holed (by positivity) (by linarith)
  have hlim := hA g hg
  have hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂ν ≠ ∞ := by
    have hi := Kallenberg.Internal.InfinitelyDivisible.integrable_of_puncturedTest_of_levy hν hg
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hg.nonneg)]
    exact ENNReal.ofReal_ne_top
  have hfin' : ∫⁻ x, ENNReal.ofReal (g x) ∂ν < ∞ := lt_top_iff_ne_top.mpr hfin
  have hev := hlim.eventually (Iio_mem_nhds (ENNReal.lt_add_right (b := 1) hfin (by simp)))
  filter_upwards [hev] with n hn
  have hle : μ n (Set.Ioi t) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ n := by
    calc μ n (Set.Ioi t) = ∫⁻ x, Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ n := by
          rw [lintegral_indicator measurableSet_Ioi, setLIntegral_const, one_mul]
      _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ n := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ Set.Ioi t
        · have hxt : t < x := hx
          have hr1 : ramp (t - t / 2) t x = 1 := ramp_eq_one_of_ge (by linarith) hxt.le
          have hr2 : 1 - ramp (-t) (-t + t / 2) x ≤ 1 := by
            linarith [ramp_nonneg (-t) (-t + t / 2) x]
          have hg1 : g x = 1 := by
            unfold g
            rw [hr1]
            exact max_eq_left hr2
          simp [Set.indicator_of_mem hx, hg1]
        · simp [Set.indicator_of_notMem hx]
  exact lt_of_le_of_lt hle (hn.trans_le le_top)

/-- Negating a punctured test gives a punctured test. -/
private lemma isPuncturedTest_neg_comp {g : ℝ → ℝ} (hg : IsPuncturedTest g) :
    IsPuncturedTest (fun x : ℝ ↦ g (-x)) where
  continuous := hg.continuous.comp continuous_neg
  nonneg := fun x ↦ hg.nonneg _
  eventually_eq_zero := by
    obtain ⟨δ, hδ, hzero⟩ :=
      Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hg
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    exact hzero (-x) (by simpa [abs_neg] using hx)
  tendsto_cocompact := by
    obtain ⟨l, hl⟩ := hg.tendsto_cocompact
    refine ⟨l, ?_⟩
    have hneg : Tendsto (fun x : ℝ ↦ -x) (cocompact ℝ) (cocompact ℝ) := by
      rw [cocompact_eq_atBot_atTop, tendsto_sup]
      constructor
      · exact tendsto_neg_atBot_atTop.mono_right le_sup_right
      · exact tendsto_neg_atTop_atBot.mono_right le_sup_left
    simpa [Function.comp_def] using hl.comp hneg

/-- Nonnegative rows force the limiting Lévy measure to have no negative mass. -/
private lemma measure_Iio_zero_of_tendstoPunctured {μ : ℕ → Measure ℝ} {ν : Measure ℝ}
    (hA : TendstoPunctured μ atTop ν) (hν : ν.IsLevyMeasure)
    (hμpos : ∀ n, μ n (Set.Iio 0) = 0) : ν (Set.Iio 0) = 0 := by
  have htail : ∀ δ : ℝ, 0 < δ → ν (Set.Iio (-2 * δ)) = 0 := by
    intro δ hδ
    let R : ℕ → ℝ := fun n ↦ max (2 * δ) (n + 1 : ℝ)
    let g : ℕ → ℝ → ℝ := fun n x ↦ bump δ (2 * δ) (R n) (R n + 1) (-x)
    have hR : ∀ n, 2 * δ ≤ R n := fun n ↦ le_max_left _ _
    have hRtend : Tendsto R atTop atTop := by
      have hnat : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_atTop_mono (fun n ↦ le_max_right _ _) hnat
    have hgtest : ∀ n, IsPuncturedTest (g n) := by
      intro n
      exact isPuncturedTest_neg_comp (isPuncturedTest_bump hδ (by linarith) (hR n) (by linarith))
    have hrow : ∀ n m, ∫ x, g n x ∂μ m = 0 := by
      intro n m
      have hnonneg : ∀ᵐ x ∂μ m, 0 ≤ x := by
        rw [ae_iff]
        have hset : {x : ℝ | ¬0 ≤ x} = Set.Iio 0 := by ext y; simp [not_le]
        rw [hset]
        exact hμpos m
      have hzero_ae : g n =ᵐ[μ m] 0 := by
        filter_upwards [hnonneg] with x hx
        have hr : ramp δ (2 * δ) (-x) = 0 := ramp_eq_zero_of_le (by linarith) (by linarith)
        simp [g, bump, hr]
      rw [integral_congr_ae hzero_ae]
      simp
    have hzero_int : ∀ n, ∫ x, g n x ∂ν = 0 := by
      intro n
      have hconv := Kallenberg.Internal.InfinitelyDivisible.tendsto_punctured_real_integral hA hν (hgtest n)
      have hconst : Tendsto (fun m ↦ ∫ x, g n x ∂μ m) atTop (𝓝 0) := by
        simp_rw [hrow n]
        exact tendsto_const_nhds
      exact (tendsto_nhds_unique hconst hconv).symm
    let I : ℝ → ℝ := Set.indicator (Set.Iio (-δ)) (fun _ ↦ (1 : ℝ))
    have hIfin : Integrable I ν := by
      refine Kallenberg.Internal.InfinitelyDivisible.integrable_of_bounded_zero_nbhd_of_levy hν
        (measurable_const.indicator measurableSet_Iio) ⟨1, fun x ↦ ?_⟩ ⟨δ, hδ, fun x hx ↦ ?_⟩
      · by_cases hx : x ∈ Set.Iio (-δ) <;> simp [I, hx]
      · have hxnot : x ∉ Set.Iio (-δ) := by
          intro h
          change x < -δ at h
          have hxneg : x < 0 := by linarith
          rw [abs_of_neg hxneg] at hx
          linarith
        simp [I, Set.indicator_of_notMem hxnot]
    let q : ℝ → ℝ := fun x ↦ ramp δ (2 * δ) (-x)
    have hpoint : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (q x)) := by
      intro x
      have hev : ∀ᶠ n in atTop, -x ≤ R n := hRtend.eventually_ge_atTop (-x)
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with n hn
      have hr2 : ramp (R n) (R n + 1) (-x) = 0 := ramp_eq_zero_of_le (by linarith) hn
      simp [g, q, bump, hr2]
    have hbound : ∀ n, ∀ᵐ x ∂ν, ‖g n x‖ ≤ I x := by
      intro n
      filter_upwards with x
      by_cases hx : x < -δ
      · change ‖g n x‖ ≤ Set.indicator (Set.Iio (-δ)) (fun _ ↦ (1 : ℝ)) x
        have hxI : x ∈ Set.Iio (-δ) := hx
        rw [Set.indicator_of_mem hxI]
        rw [Real.norm_eq_abs, abs_of_nonneg ((hgtest n).nonneg x)]
        exact bump_le_one _ _ _ _ _
      · have hx' : -x ≤ δ := by linarith
        have hr : ramp δ (2 * δ) (-x) = 0 := ramp_eq_zero_of_le (by linarith) hx'
        simp only [g, bump, hr, zero_mul, norm_zero]
        by_cases hxI : x ∈ Set.Iio (-δ) <;> simp [I, hxI]
    have hmeas : ∀ n, AEStronglyMeasurable (g n) ν :=
      fun n ↦ (hgtest n).continuous.measurable.aestronglyMeasurable
    have hlim := tendsto_integral_of_dominated_convergence (μ := ν) (F := g) (f := q)
      I hmeas hIfin hbound (Eventually.of_forall hpoint)
    have hqInt : Integrable q ν := by
      refine Kallenberg.Internal.InfinitelyDivisible.integrable_of_bounded_zero_nbhd_of_levy hν
        ((continuous_ramp _ _).comp continuous_neg).measurable ⟨1, fun x ↦ ?_⟩ ⟨δ, hδ, fun x hx ↦ ?_⟩
      · rw [abs_of_nonneg (ramp_nonneg _ _ _)]
        exact ramp_le_one _ _ _
      · have hr : ramp δ (2 * δ) (-x) = 0 := by
          apply ramp_eq_zero_of_le (by linarith)
          by_contra h
          have hx' : δ < -x := lt_of_not_ge h
          have hxneg : x < 0 := by linarith
          rw [abs_of_neg hxneg] at hx
          linarith
        simp [q, hr]
    simp_rw [hzero_int] at hlim
    have hqzero : ∫ x, q x ∂ν = 0 := (tendsto_nhds_unique tendsto_const_nhds hlim).symm
    have hIndInt : Integrable (Set.indicator (Set.Iio (-2 * δ)) (fun _ ↦ (1 : ℝ))) ν := by
      refine Kallenberg.Internal.InfinitelyDivisible.integrable_of_bounded_zero_nbhd_of_levy hν
        (measurable_const.indicator measurableSet_Iio) ⟨1, fun x ↦ ?_⟩ ⟨δ, hδ, fun x hx ↦ ?_⟩
      · by_cases hxI : x ∈ Set.Iio (-2 * δ)
        · rw [Set.indicator_of_mem hxI]
          norm_num
        · rw [Set.indicator_of_notMem hxI]
          norm_num
      · have hxnot : x ∉ Set.Iio (-2 * δ) := by
          intro h
          change x < -2 * δ at h
          have hxneg : x < 0 := by linarith
          rw [abs_of_neg hxneg] at hx
          linarith
        rw [Set.indicator_of_notMem hxnot]
    have hle : ∫ x, Set.indicator (Set.Iio (-2 * δ)) (fun _ ↦ (1 : ℝ)) x ∂ν ≤ ∫ x, q x ∂ν := by
      refine integral_mono hIndInt hqInt fun x ↦ ?_
      by_cases hx : x < -2 * δ
      · have hxI : x ∈ Set.Iio (-2 * δ) := hx
        have hr : ramp δ (2 * δ) (-x) = 1 := ramp_eq_one_of_ge (by linarith) (by linarith)
        rw [Set.indicator_of_mem hxI]
        change 1 ≤ ramp δ (2 * δ) (-x)
        exact hr.ge
      · have hxI : x ∉ Set.Iio (-2 * δ) := hx
        rw [Set.indicator_of_notMem hxI]
        exact ramp_nonneg _ _ _
    have hreal : ∫ x, Set.indicator (Set.Iio (-2 * δ)) (fun _ ↦ (1 : ℝ)) x ∂ν = 0 := by
      have hnonneg : 0 ≤ ∫ x, Set.indicator (Set.Iio (-2 * δ)) (fun _ ↦ (1 : ℝ)) x ∂ν := by
        apply integral_nonneg
        intro x
        by_cases hxI : x ∈ Set.Iio (-2 * δ)
        · rw [Set.indicator_of_mem hxI]
          norm_num
        · rw [Set.indicator_of_notMem hxI]
          norm_num
      rw [hqzero] at hle
      linarith
    rw [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one] at hreal
    exact (measureReal_eq_zero_iff (by
      have hsub : Set.Iio (-2 * δ) ⊆ {x : ℝ | δ ≤ |x|} := by
        intro y hy
        have hy' : y < -2 * δ := hy
        have hy0 : y < 0 := by linarith
        change δ ≤ |y|
        rw [abs_of_neg hy0]
        linarith
      exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub)
        (Kallenberg.Internal.InfinitelyDivisible.isLevyMeasure_measure_norm_ge_lt_top hν hδ)))).mp hreal
  have hUnion : (⋃ n : ℕ, Set.Iio (-2 * (1 / (n + 1 : ℝ)))) = Set.Iio 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      change x < -2 * (1 / (n + 1 : ℝ)) at hn
      have hn0 : 0 < 1 / (n + 1 : ℝ) := by positivity
      change x < 0
      linarith
    · intro hx
      change x < 0 at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (show 0 < -x / 2 by linarith)
      apply Set.mem_iUnion.mpr ⟨n, ?_⟩
      change x < -2 * (1 / (n + 1 : ℝ))
      linarith
  rw [← hUnion]
  exact measure_iUnion_null fun n ↦ htail (1 / (n + 1 : ℝ)) (by positivity)
/-- Near a point `s > 0` where `ν {s} = 0`, the mass of a small left interval tends to zero. -/
private lemma exists_Ioc_measureReal_lt {ν : Measure ℝ} (hν : ν.IsLevyMeasure) {s : ℝ}
    (hs : 0 < s) (hνs : ν {s} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ s - δ > 0 ∧ ν.real (Set.Ioc (s - δ) s) < ε := by
  let δn : ℕ → ℝ := fun n ↦ min (1 / (n + 1 : ℝ)) (s / 2)
  have hδpos : ∀ n, 0 < δn n := fun n ↦ lt_min (by positivity) (by linarith)
  have hδle : ∀ n, δn n ≤ s / 2 := fun n ↦ min_le_right _ _
  have hδtend : Tendsto δn atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact squeeze_zero (fun n ↦ (hδpos n).le) (fun n ↦ min_le_left _ _) h1
  let T : ℕ → Set ℝ := fun n ↦ Set.Ioc (s - δn n) s
  have hTmeas : ∀ n, MeasurableSet (T n) := fun _ ↦ measurableSet_Ioc
  have hTanti : Antitone T := by
    intro m n hmn x hx
    have hδanti : δn n ≤ δn m := by
      refine min_le_min ?_ le_rfl
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact ⟨by linarith [hx.1, hδanti], hx.2⟩
  have hTsub : ∀ n, T n ⊆ Set.Ioi (s / 2) := by
    intro n x hx
    have : s / 2 ≤ s - δn n := by linarith [hδle n]
    exact lt_of_le_of_lt this hx.1
  have hT0fin : ν (T 0) ≠ ∞ := by
    have hsub : T 0 ⊆ {x : ℝ | s / 2 ≤ |x|} := by
      intro x hx
      exact le_of_lt (lt_of_lt_of_le (hTsub 0 hx) (le_abs_self x))
    have hfin := isLevyMeasure_measure_norm_ge_lt_top hν (by linarith : 0 < s / 2)
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hfin)
  have hInter : (⋂ n, T n) = {s} := by
    ext y
    constructor
    · intro hy
      have hyT : ∀ n, s - δn n < y ∧ y ≤ s := fun n ↦ Set.mem_iInter.mp hy n
      have hy_le : y ≤ s := (hyT 0).2
      have hy_ge : s ≤ y := by
        by_contra hlt
        have hlt' : y < s := lt_of_not_ge hlt
        have hδsmall : ∀ᶠ n in atTop, δn n < s - y :=
          hδtend.eventually (isOpen_Iio.mem_nhds (sub_pos.mpr hlt'))
        obtain ⟨n, hn⟩ := hδsmall.exists
        linarith [(hyT n).1]
      exact le_antisymm hy_le hy_ge
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Set.mem_iInter.mpr fun n ↦ ⟨by linarith [hδpos n], le_refl _⟩
  have htend := tendsto_measure_iInter_atTop (μ := ν) (s := T)
    (fun n ↦ (hTmeas n).nullMeasurableSet) hTanti ⟨0, hT0fin⟩
  rw [hInter, hνs] at htend
  have hreal : Tendsto (fun n ↦ ν.real (T n)) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp htend
    simpa [measureReal_def, Function.comp_def] using h
  obtain ⟨n, hn⟩ := (hreal.eventually (Iio_mem_nhds hε)).exists
  exact ⟨δn n, hδpos n, by linarith [hδle n], hn⟩

/-- The mass of the far tails `{|x| ≥ R}` tends to zero as `R → ∞`. -/
private lemma exists_norm_ge_measureReal_lt {ν : Measure ℝ} (hν : ν.IsLevyMeasure) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ν.real {x : ℝ | R ≤ |x|} < ε := by
  let S : ℕ → Set ℝ := fun n ↦ {x : ℝ | (n + 1 : ℝ) ≤ |x|}
  have hSmeas : ∀ n, MeasurableSet (S n) := fun _ ↦
    measurableSet_le measurable_const continuous_abs.measurable
  have hSfin : ν (S 0) ≠ ∞ := by
    have hfin := isLevyMeasure_measure_norm_ge_lt_top hν (by positivity : (0 : ℝ) < 1)
    simpa [S] using ne_of_lt hfin
  have hanti : Antitone S := by
    intro m n hmn x hx
    have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact le_trans this hx
  have hInter : (⋂ n, S n) = ∅ := by
    ext y
    simp only [Set.mem_iInter, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨N, hN⟩ := exists_nat_gt |y|
    have h1 : |y| < (N : ℝ) := hN
    have h2 : (N : ℝ) + 1 ≤ |y| := h N
    linarith
  have htend := tendsto_measure_iInter_atTop (μ := ν) (s := S)
    (fun n ↦ (hSmeas n).nullMeasurableSet) hanti ⟨0, hSfin⟩
  rw [hInter, measure_empty] at htend
  have hreal : Tendsto (fun n ↦ ν.real (S n)) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp htend
    simpa [measureReal_def, Function.comp_def] using h
  obtain ⟨n, hn⟩ := (hreal.eventually (Iio_mem_nhds hε)).exists
  exact ⟨(n + 1 : ℝ), by simp, hn⟩

/-- A bounded measurable function whose support has finite measure is integrable. -/
private lemma integrable_of_bounded_support_subset {μ : Measure ℝ} {g : ℝ → ℝ} {S : Set ℝ}
    (hg : Measurable g) (hC : ∃ C : ℝ, ∀ x, |g x| ≤ C) (hsupp : Function.support g ⊆ S)
    (hS : μ S ≠ ∞) : Integrable g μ := by
  obtain ⟨C, hC⟩ := hC
  have hOn : IntegrableOn g S μ := by
    refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hS) hg.aestronglyMeasurable.restrict (max C 0)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (hC x).trans (le_max_left _ _)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hOn

/-- Vague convergence against a Lévy limit gives convergence of the open tail masses at every
continuity threshold. -/
private lemma tendsto_measure_Ioi_of_tendstoPunctured_countable {μ : ℕ → Measure ℝ} {ν : Measure ℝ}
    (hA : TendstoPunctured μ atTop ν) (hν : ν.IsLevyMeasure)
    (hμpos : ∀ n, μ n (Set.Iio 0) = 0) {t : ℝ} (ht : 0 < t) (hνt : ν {t} = 0) :
    Tendsto (fun n ↦ μ n (Set.Ioi t)) atTop (𝓝 (ν (Set.Ioi t))) := by
  classical
  have hνIoi_fin : ν (Set.Ioi t) < ∞ := by
    have hsub : Set.Ioi t ⊆ {x : ℝ | t ≤ |x|} := by
      intro x hx
      exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
    exact lt_of_le_of_lt (measure_mono hsub) (isLevyMeasure_measure_norm_ge_lt_top hν ht)
  have hνIoi_ne : ν (Set.Ioi t) ≠ ∞ := ne_of_lt hνIoi_fin
  have hμIoi_fin : ∀ᶠ n in atTop, μ n (Set.Ioi t) < ∞ :=
    eventually_measure_Ioi_lt_top_of_tendstoPunctured hA hν ht
  have hμIoi_ne : ∀ᶠ n in atTop, μ n (Set.Ioi t) ≠ ∞ := hμIoi_fin.mono fun _ hn ↦ ne_of_lt hn
  let a : ℝ := (ν (Set.Ioi t)).toReal
  have hreal : Tendsto (fun n ↦ (μ n (Set.Ioi t)).toReal) atTop (𝓝 a) := by
    refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · -- lower bound
      have hba : b < ν.real (Set.Ioi t) := by simpa [a, measureReal_def] using hb
      let A : ℕ → Set ℝ := fun n ↦ Set.Icc (t + 1 / (n + 1 : ℝ)) (n + 1 : ℝ)
      have hAmeas : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Icc
      have hAmono : Monotone A := by
        intro m n hmn x hx
        have hlow : t + 1 / (n + 1 : ℝ) ≤ t + 1 / (m + 1 : ℝ) := by
          have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
          have hposm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hslow : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            (one_div_le_one_div hposn hposm).mpr hle
          linarith
        have hup : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        exact ⟨le_trans hlow hx.1, le_trans hx.2 hup⟩
      have hUnion : (⋃ n, A n) = Set.Ioi t := by
        ext x
        constructor
        · intro hx
          rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
          have hpos : 0 < 1 / (n + 1 : ℝ) := by positivity
          exact lt_of_lt_of_le (by linarith) hn.1
        · intro hx
          have hpos : 0 < x - t := sub_pos.mpr hx
          obtain ⟨N, hN⟩ := exists_nat_gt (max (|x| + 1) (1 / (x - t) + 1))
          refine Set.mem_iUnion.mpr ⟨N, ?_⟩
          constructor
          · have hN1 : 1 / (x - t) + 1 < (N : ℝ) := (le_max_right _ _).trans_lt hN
            have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
            have hrecip : 1 / ((N : ℝ) + 1) < x - t := by
              rw [div_lt_iff₀ hNpos]
              have h2 := (div_lt_iff₀ hpos).mp (by linarith : 1 / (x - t) < (N : ℝ))
              nlinarith
            linarith
          · have hNabs : |x| + 1 < (N : ℝ) := (le_max_left _ _).trans_lt hN
            have : x ≤ |x| := le_abs_self x
            linarith
      have htendA : Tendsto (fun n ↦ ν (A n)) atTop (𝓝 (ν (Set.Ioi t))) := by
        have h := tendsto_measure_iUnion_atTop (μ := ν) (s := A) hAmono
        rwa [hUnion] at h
      have hrealA : Tendsto (fun n ↦ ν.real (A n)) atTop (𝓝 (ν.real (Set.Ioi t))) := by
        have h := (ENNReal.tendsto_toReal hνIoi_ne).comp htendA
        simpa [measureReal_def, Function.comp_def] using h
      have hlarge : ∀ᶠ n : ℕ in atTop, (t + 1 : ℝ) < (n : ℝ) + 1 := by
        have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact hnat.eventually_gt_atTop (t + 1)
      obtain ⟨n, hn_b, hn_R⟩ := (hrealA.eventually (Ioi_mem_nhds hba)).and hlarge |>.exists
      let δ : ℝ := 1 / (n + 1 : ℝ)
      let R : ℝ := (n : ℝ) + 1
      have hδpos : 0 < δ := by positivity
      have hR_gt : t + 1 < R := hn_R
      have htδ_lt_R : t + δ ≤ R := by
        have hδle : δ ≤ 1 := by
          rw [show δ = 1 / ((n : ℝ) + 1) from rfl, div_le_one (by positivity)]
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        linarith
      have hδlt : δ < 1 := by
        have hR2 : (1 : ℝ) < (n : ℝ) + 1 := by linarith
        rw [show δ = 1 / ((n : ℝ) + 1) from rfl, div_lt_one (by linarith)]
        exact hR2
      let g : ℝ → ℝ := bump t (t + δ) R (R + 1)
      have hg_test : IsPuncturedTest g :=
        isPuncturedTest_bump ht (by linarith) htδ_lt_R (by linarith)
      have hg_int_ν : Integrable g ν := integrable_of_puncturedTest_of_levy hν hg_test
      have hInd_meas : Measurable fun x : ℝ ↦ Set.indicator (A n) (fun _ ↦ (1 : ℝ)) x :=
        (measurable_const.indicator (hAmeas n))
      have hInd_int_ν : Integrable (fun x : ℝ ↦ Set.indicator (A n) (fun _ ↦ (1 : ℝ)) x) ν := by
        refine integrable_of_bounded_zero_nbhd_of_levy hν hInd_meas ⟨1, fun x => ?_⟩
          ⟨t, ht, fun x hx => ?_⟩
        · by_cases hx : x ∈ A n <;> simp [hx]
        · have hxnot : x ∉ A n := by
            intro hxA
            have : t + δ ≤ x := hxA.1
            have : |x| < t := hx
            linarith [le_abs_self x]
          simp [Set.indicator_of_notMem hxnot]
      have hg_ge_ind : ∫ x, Set.indicator (A n) (fun _ ↦ (1 : ℝ)) x ∂ν ≤ ∫ x, g x ∂ν := by
        refine integral_mono hInd_int_ν hg_int_ν fun x => ?_
        by_cases hx : x ∈ A n
        · have hx1 : t + δ ≤ x := hx.1
          have hx2 : x ≤ R := hx.2
          have hgx : g x = 1 := bump_eq_one_of_mem (by linarith) (by linarith) hx1 hx2
          simp [hgx, hx]
        · simp [Set.indicator_of_notMem hx, hg_test.nonneg]
      have hInd_val : ∫ x, Set.indicator (A n) (fun _ ↦ (1 : ℝ)) x ∂ν = ν.real (A n) := by
        rw [integral_indicator (hAmeas n), setIntegral_const, smul_eq_mul, mul_one]
      have hg_gt_b : b < ∫ x, g x ∂ν := by rw [hInd_val] at hg_ge_ind; linarith
      have hconv_g : Tendsto (fun m ↦ ∫ x, g x ∂μ m) atTop (𝓝 (∫ x, g x ∂ν)) :=
        tendsto_punctured_real_integral hA hν hg_test
      have hev_g := hconv_g.eventually (Ioi_mem_nhds hg_gt_b)
      filter_upwards [hev_g, hμIoi_fin] with m hm hfin
      have hg_int_μ : Integrable g (μ m) := by
        refine integrable_of_bounded_support_subset hg_test.continuous.measurable
          ⟨1, fun x ↦ by simpa [abs_of_nonneg (hg_test.nonneg x)] using bump_le_one _ _ _ _ x⟩
          (S := Set.Ioi t) ?_ (ne_of_lt hfin)
        intro x hx
        by_contra hxt
        have hxle : x ≤ t := le_of_not_gt hxt
        exact hx (bump_eq_zero_of_le (by linarith) hxle)
      have hInd_int_μ : Integrable (fun x : ℝ ↦
          Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x) (μ m) := by
        refine integrable_of_bounded_support_subset
          (measurable_const.indicator measurableSet_Ioi) ⟨1, fun x ↦ ?_⟩
          (S := Set.Ioi t) ?_ (ne_of_lt hfin)
        · by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
        · intro x hx
          by_contra hxt
          apply hx
          simp [Set.indicator_of_notMem hxt]
      have hle_ind : ∫ x, g x ∂μ m ≤ ∫ x, Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x ∂μ m := by
        refine integral_mono hg_int_μ hInd_int_μ fun x => ?_
        by_cases hx : x ∈ Set.Ioi t
        · have : g x ≤ 1 := bump_le_one _ _ _ _ x
          simpa [Set.indicator_of_mem hx] using this
        · have hle_x : x ≤ t := le_of_not_gt hx
          have hg0 : g x = 0 := bump_eq_zero_of_le (by linarith) hle_x
          simp [Set.indicator_of_notMem hx, hg0]
      have hInd_val_μ : ∫ x, Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x ∂μ m =
          (μ m (Set.Ioi t)).toReal := by
        rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def]
      calc b < ∫ x, g x ∂μ m := hm
        _ ≤ ∫ x, Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x ∂μ m := hle_ind
        _ = (μ m (Set.Ioi t)).toReal := hInd_val_μ
    · -- upper bound
      have hba : ν.real (Set.Ioi t) < b := by simpa [a, measureReal_def] using hb
      have hgap : 0 < b - ν.real (Set.Ioi t) := sub_pos.mpr hba
      obtain ⟨δ, hδpos, htδpos, hleft⟩ :=
        exists_Ioc_measureReal_lt hν ht hνt (show 0 < (b - ν.real (Set.Ioi t)) / 4 by linarith)
      obtain ⟨R0, hR0ge, htailR0⟩ :=
        exists_norm_ge_measureReal_lt hν (show 0 < (b - ν.real (Set.Ioi t)) / 4 by linarith)
      let R : ℝ := max (R0 + 1) (t + δ + 1)
      have hRgt_tδ : t + δ < R := by
        have := le_max_right (R0 + 1) (t + δ + 1)
        linarith
      have hRge : R0 + 1 ≤ R := le_max_left _ _
      have hRpos : 1 < R := by linarith
      let u : ℝ → ℝ := bump (t - δ) t R (R + 1)
      let holed : ℝ → ℝ := fun x ↦ max (ramp (R - 1 / 2) R x) (1 - ramp (-R) (-R + 1 / 2) x)
      have hu_test : IsPuncturedTest u :=
        isPuncturedTest_bump htδpos (by linarith) (by linarith) (by linarith)
      have hholed_test : IsPuncturedTest holed :=
        isPuncturedTest_holed (by norm_num) (by linarith)
      have hu_int_ν : Integrable u ν := integrable_of_puncturedTest_of_levy hν hu_test
      have hholed_int_ν : Integrable holed ν := integrable_of_puncturedTest_of_levy hν hholed_test
      have hIoi_tδ_fin : ν (Set.Ioi (t - δ)) < ∞ := by
        have hsub : Set.Ioi (t - δ) ⊆ {x : ℝ | (t - δ) ≤ |x|} := by
          intro x hx
          exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
        exact lt_of_le_of_lt (measure_mono hsub) (isLevyMeasure_measure_norm_ge_lt_top hν htδpos)
      have hIoc_fin : ν (Set.Ioc (t - δ) t) < ∞ := by
        refine lt_of_le_of_lt (measure_mono ?_) hIoi_tδ_fin
        intro x hx
        exact hx.1
      have hIoi_split : Set.Ioi (t - δ) = Set.Ioi t ∪ Set.Ioc (t - δ) t := by
        ext x
        constructor
        · intro hx
          by_cases hxt : t < x
          · exact Or.inl hxt
          · right
            exact ⟨hx, le_of_not_gt hxt⟩
        · rintro (hx | hx)
          · exact lt_trans (by linarith) hx
          · exact hx.1
      have hIoi_real_add : ν.real (Set.Ioi (t - δ)) =
          ν.real (Set.Ioi t) + ν.real (Set.Ioc (t - δ) t) := by
        rw [hIoi_split]
        exact measureReal_union (by
          rw [Set.disjoint_left]
          intro x hx hx'
          exact not_lt_of_ge hx'.2 hx) measurableSet_Ioc (ne_of_lt hνIoi_fin) (ne_of_lt hIoc_fin)
      have hInd_meas : Measurable fun x : ℝ ↦
          Set.indicator (Set.Ioi (t - δ)) (fun _ ↦ (1 : ℝ)) x :=
        (measurable_const.indicator measurableSet_Ioi)
      have hInd_int_ν : Integrable (fun x : ℝ ↦
          Set.indicator (Set.Ioi (t - δ)) (fun _ ↦ (1 : ℝ)) x) ν := by
        refine integrable_of_bounded_zero_nbhd_of_levy hν hInd_meas ⟨1, fun x => ?_⟩
          ⟨t - δ, htδpos, fun x hx => ?_⟩
        · by_cases hx : x ∈ Set.Ioi (t - δ) <;> simp [hx]
        · have hxnot : x ∉ Set.Ioi (t - δ) := by
            intro hxA
            have : t - δ < x := hxA
            have : |x| < t - δ := hx
            linarith [le_abs_self x]
          simp [Set.indicator_of_notMem hxnot]
      have hu_le_ind : ∫ x, u x ∂ν ≤ ∫ x,
          Set.indicator (Set.Ioi (t - δ)) (fun _ ↦ (1 : ℝ)) x ∂ν := by
        refine integral_mono hu_int_ν hInd_int_ν fun x => ?_
        by_cases hx : x ∈ Set.Ioi (t - δ)
        · have : u x ≤ 1 := bump_le_one _ _ _ _ x
          simpa [Set.indicator_of_mem hx] using this
        · have hle : x ≤ t - δ := le_of_not_gt hx
          have hu0 : u x = 0 := bump_eq_zero_of_le (by linarith) hle
          simp [Set.indicator_of_notMem hx, hu0]
      have hInd_val_ν : ∫ x, Set.indicator (Set.Ioi (t - δ)) (fun _ ↦ (1 : ℝ)) x ∂ν =
          ν.real (Set.Ioi (t - δ)) := by
        rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
      have hu_bound : ∫ x, u x ∂ν ≤ ν.real (Set.Ioi t) + (b - ν.real (Set.Ioi t)) / 4 := by
        rw [hInd_val_ν] at hu_le_ind
        calc ∫ x, u x ∂ν ≤ ν.real (Set.Ioi (t - δ)) := hu_le_ind
          _ = ν.real (Set.Ioi t) + ν.real (Set.Ioc (t - δ) t) := hIoi_real_add
          _ ≤ ν.real (Set.Ioi t) + (b - ν.real (Set.Ioi t)) / 4 := by gcongr
      have htail_meas : MeasurableSet {x : ℝ | R0 ≤ |x|} :=
        measurableSet_le measurable_const continuous_abs.measurable
      have hTail_int_ν : Integrable (fun x : ℝ ↦
          Set.indicator {x : ℝ | R0 ≤ |x|} (fun _ ↦ (1 : ℝ)) x) ν := by
        refine integrable_of_bounded_zero_nbhd_of_levy hν
          (measurable_const.indicator htail_meas) ⟨1, fun x => ?_⟩ ⟨1, zero_lt_one, fun x hx => ?_⟩
        · by_cases hx : x ∈ {x : ℝ | R0 ≤ |x|} <;> simp [hx]
        · have hxnot : x ∉ {x : ℝ | R0 ≤ |x|} := by
            intro hxA
            have : R0 ≤ |x| := hxA
            have hR0pos : 0 < R0 := by linarith
            linarith
          simp [Set.indicator_of_notMem hxnot]
      have hholed_le_ind : ∫ x, holed x ∂ν ≤
          ∫ x, Set.indicator {x : ℝ | R0 ≤ |x|} (fun _ ↦ (1 : ℝ)) x ∂ν := by
        refine integral_mono hholed_int_ν hTail_int_ν fun x => ?_
        have h1 := holed_le_indicator (R := R) (η := 1 / 2) (by norm_num) (by linarith) x
        have hsub : {x : ℝ | R - 1 / 2 ≤ |x|} ⊆ {x : ℝ | R0 ≤ |x|} := by
          intro y hy
          have : R0 ≤ R - 1 / 2 := by linarith
          exact le_trans this hy
        by_cases hx2 : x ∈ {x : ℝ | R - 1 / 2 ≤ |x|}
        · have hxR0 : x ∈ {x : ℝ | R0 ≤ |x|} := hsub hx2
          have : Set.indicator {x : ℝ | R - 1 / 2 ≤ |x|} (fun _ ↦ (1 : ℝ)) x ≤
              Set.indicator {x : ℝ | R0 ≤ |x|} (fun _ ↦ (1 : ℝ)) x := by
            rw [Set.indicator_of_mem hx2, Set.indicator_of_mem hxR0]
          exact h1.trans this
        · rw [Set.indicator_of_notMem hx2] at h1
          have hnonneg : 0 ≤ Set.indicator {x : ℝ | R0 ≤ |x|} (fun _ ↦ (1 : ℝ)) x := by
            by_cases hxR0 : x ∈ {x : ℝ | R0 ≤ |x|} <;> simp [hxR0]
          exact h1.trans hnonneg
      have hTail_val_ν : ∫ x, Set.indicator {x : ℝ | R0 ≤ |x|} (fun _ ↦ (1 : ℝ)) x ∂ν =
          ν.real {x : ℝ | R0 ≤ |x|} := by
        rw [integral_indicator htail_meas, setIntegral_const, smul_eq_mul, mul_one]
      have hholed_bound : ∫ x, holed x ∂ν ≤ (b - ν.real (Set.Ioi t)) / 4 := by
        rw [hTail_val_ν] at hholed_le_ind
        exact hholed_le_ind.trans (le_of_lt htailR0)
      have hsum_bound : ∫ x, u x ∂ν + ∫ x, holed x ∂ν < b := by
        linarith [hu_bound, hholed_bound, hba]
      have hconv_u := tendsto_punctured_real_integral hA hν hu_test
      have hconv_holed := tendsto_punctured_real_integral hA hν hholed_test
      have hconv_sum : Tendsto (fun m ↦ ∫ x, u x ∂μ m + ∫ x, holed x ∂μ m) atTop
          (𝓝 (∫ x, u x ∂ν + ∫ x, holed x ∂ν)) := hconv_u.add hconv_holed
      have hev_sum := hconv_sum.eventually (Iio_mem_nhds hsum_bound)
      have hfin_abs : ∀ᶠ m in atTop, μ m {x : ℝ | R0 ≤ |x|} < ∞ := by
        filter_upwards [eventually_measure_Ioi_lt_top_of_tendstoPunctured hA hν
          (show 0 < R0 / 2 by linarith)] with m hm
        have hsub : Set.Ici R0 ⊆ Set.Ioi (R0 / 2) := by
          intro x hx
          change R0 ≤ x at hx
          change R0 / 2 < x
          linarith
        have hm' : μ m (Set.Ici R0) < ∞ := lt_of_le_of_lt (measure_mono hsub) hm
        have hneg : μ m (Set.Iic (-R0)) = 0 :=
          measure_mono_null (Set.Iic_subset_Iio.mpr (by linarith)) (hμpos m)
        have hset : {x : ℝ | R0 ≤ |x|} = Set.Ici R0 ∪ Set.Iic (-R0) := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic]
          by_cases hx : 0 ≤ x
          · rw [abs_of_nonneg hx]
            constructor
            · intro h
              exact Or.inl h
            · rintro (h | h)
              · exact h
              · linarith
          · have hx' : x < 0 := lt_of_not_ge hx
            rw [abs_of_neg hx']
            constructor
            · intro h
              exact Or.inr (by simpa only [neg_neg] using neg_le_neg h)
            · rintro (h | h)
              · exfalso
                linarith
              · exact (by simpa only [neg_neg] using neg_le_neg h)
        have hdisj : Disjoint (Set.Ici R0) (Set.Iic (-R0)) := by
          rw [Set.disjoint_left]
          intro x hx hx'
          change R0 ≤ x at hx
          change x ≤ -R0 at hx'
          linarith
        rw [hset, measure_union hdisj measurableSet_Iic, hneg, add_zero]
        exact hm'
      have hfin_lower : ∀ᶠ m in atTop, μ m {x : ℝ | t - δ ≤ |x|} < ∞ := by
        filter_upwards [eventually_measure_Ioi_lt_top_of_tendstoPunctured hA hν
          (show 0 < (t - δ) / 2 by linarith)] with m hm
        have hsub : Set.Ici (t - δ) ⊆ Set.Ioi ((t - δ) / 2) := by
          intro x hx
          change t - δ ≤ x at hx
          change (t - δ) / 2 < x
          linarith
        have hm' : μ m (Set.Ici (t - δ)) < ∞ := lt_of_le_of_lt (measure_mono hsub) hm
        have hneg : μ m (Set.Iic (-(t - δ))) = 0 :=
          measure_mono_null (Set.Iic_subset_Iio.mpr (by linarith)) (hμpos m)
        have hset : {x : ℝ | t - δ ≤ |x|} = Set.Ici (t - δ) ∪ Set.Iic (-(t - δ)) := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic]
          by_cases hx : 0 ≤ x
          · rw [abs_of_nonneg hx]
            constructor
            · intro h
              exact Or.inl h
            · rintro (h | h)
              · exact h
              · linarith
          · have hx' : x < 0 := lt_of_not_ge hx
            rw [abs_of_neg hx']
            constructor
            · intro h
              exact Or.inr (by simpa only [neg_neg] using neg_le_neg h)
            · rintro (h | h)
              · exfalso
                linarith
              · exact (by simpa only [neg_neg] using neg_le_neg h)
        have hdisj : Disjoint (Set.Ici (t - δ)) (Set.Iic (-(t - δ))) := by
          rw [Set.disjoint_left]
          intro x hx hx'
          change t - δ ≤ x at hx
          change x ≤ -(t - δ) at hx'
          linarith
        rw [hset, measure_union hdisj measurableSet_Iic, hneg, add_zero]
        exact hm'
      filter_upwards [hev_sum, hfin_abs, hfin_lower] with m hm hfin hfinS
      have hu_int_μ : Integrable u (μ m) := by
        refine integrable_of_bounded_support_subset hu_test.continuous.measurable
          ⟨1, fun x ↦ by simpa [abs_of_nonneg (hu_test.nonneg x)] using bump_le_one _ _ _ _ x⟩
          (S := {x : ℝ | t - δ ≤ |x|}) ?_ (ne_of_lt hfinS)
        intro x hx
        by_contra hx'
        have habs : |x| < t - δ := lt_of_not_ge hx'
        exact hx (bump_eq_zero_of_le (by linarith) ((le_abs_self x).trans habs.le))
      have hholed_int_μ : Integrable holed (μ m) := by
        refine integrable_of_bounded_support_subset hholed_test.continuous.measurable
          ⟨1, fun x ↦ by
            rw [abs_of_nonneg (hholed_test.nonneg x)]
            exact holed_le_one R (1 / 2) x⟩
          (S := {x : ℝ | t - δ ≤ |x|}) ?_ (ne_of_lt hfinS)
        intro x hx
        by_contra hx'
        have habs : |x| < t - δ := lt_of_not_ge hx'
        have hRle : t - δ ≤ R - 1 / 2 := by
          dsimp [R]
          have hleft := le_max_left (R0 + 1) (t + δ + 1)
          have hright := le_max_right (R0 + 1) (t + δ + 1)
          linarith
        have habs' : |x| < R - 1 / 2 := habs.trans_le hRle
        have h1 : ramp (R - 1 / 2) R x = 0 :=
          ramp_eq_zero_of_le (by linarith) ((le_abs_self x).trans habs'.le)
        have h2 : -R + 1 / 2 ≤ x := by
          have hneg := neg_abs_le x
          linarith
        apply hx
        change max (ramp (R - 1 / 2) R x) (1 - ramp (-R) (-R + 1 / 2) x) = 0
        have hr2 : ramp (-R) (-R + 1 / 2) x = 1 := ramp_eq_one_of_ge (by linarith) h2
        rw [h1, hr2]
        simp
      have hInd_int_μ : Integrable (fun x : ℝ ↦
          Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x) (μ m) := by
        refine integrable_of_bounded_support_subset
          (measurable_const.indicator measurableSet_Ioi) ⟨1, fun x ↦ by
            by_cases hx : x ∈ Set.Ioi t <;> simp [hx]⟩
          (S := {x : ℝ | t - δ ≤ |x|}) ?_ (ne_of_lt hfinS)
        intro x hx
        by_contra hx'
        have habs : |x| < t - δ := lt_of_not_ge hx'
        have hxt : x ≤ t := (le_abs_self x).trans (habs.le.trans (by linarith))
        apply hx
        exact Set.indicator_of_notMem (s := Set.Ioi t) (f := fun _ ↦ (1 : ℝ))
          (not_lt.mpr hxt)
      have hle_ind : ∫ x, Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x ∂μ m ≤
          ∫ x, u x ∂μ m + ∫ x, holed x ∂μ m := by
        rw [← integral_add hu_int_μ hholed_int_μ]
        refine integral_mono hInd_int_μ (hu_int_μ.add hholed_int_μ) fun x => ?_
        by_cases hx : x ∈ Set.Ioi t
        · have hx' : t < x := hx
          by_cases hxR : x ≤ R
          · have hu1 : u x = 1 := bump_eq_one_of_mem (by linarith) (by linarith) hx'.le hxR
            have hnonneg : 0 ≤ holed x := hholed_test.nonneg x
            simp [Set.indicator_of_mem hx, hu1]
            linarith
          · have hxR' : R ≤ x := le_of_not_ge hxR
            have hholed1 : holed x = 1 := by
              have h1 : ramp (R - 1 / 2) R x = 1 := ramp_eq_one_of_ge (by linarith) hxR'
              have h2 : 1 - ramp (-R) (-R + 1 / 2) x ≤ 1 := by
                linarith [ramp_nonneg (-R) (-R + 1 / 2) x]
              dsimp [holed]
              rw [h1]
              exact max_eq_left h2
            have hnonneg : 0 ≤ u x := hu_test.nonneg x
            simp [Set.indicator_of_mem hx, hholed1]
            linarith
        · rw [Set.indicator_of_notMem hx]
          exact add_nonneg (hu_test.nonneg x) (hholed_test.nonneg x)
      have hInd_val_μ : ∫ x, Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x ∂μ m =
          (μ m (Set.Ioi t)).toReal := by
        rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def]
      calc (μ m (Set.Ioi t)).toReal
          = ∫ x, Set.indicator (Set.Ioi t) (fun _ ↦ (1 : ℝ)) x ∂μ m := hInd_val_μ.symm
        _ ≤ ∫ x, u x ∂μ m + ∫ x, holed x ∂μ m := hle_ind
        _ < b := hm
  let aSeq : ℕ → ℝ≥0∞ := fun n ↦ if h : μ n (Set.Ioi t) = ∞ then 0 else μ n (Set.Ioi t)
  have ha_fin : ∀ n, aSeq n ≠ ∞ := by
    intro n
    by_cases h : μ n (Set.Ioi t) = ∞ <;> simp [aSeq, h]
  have hae : ∀ᶠ n in atTop, aSeq n = μ n (Set.Ioi t) := by
    filter_upwards [hμIoi_fin] with n hn
    simp [aSeq, ne_of_lt hn]
  have hreal_a : Tendsto (fun n ↦ (aSeq n).toReal) atTop (𝓝 ((ν (Set.Ioi t)).toReal)) := by
    refine hreal.congr' (hμIoi_fin.mono fun n hn ↦ ?_)
    simp [aSeq, ne_of_lt hn]
  have hconv_a := (ENNReal.tendsto_toReal_iff ha_fin hνIoi_ne).mp hreal_a
  exact hconv_a.congr' hae

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- Vague convergence of the row laws implies the full tail criterion for nonnegative countable
rows. -/
lemma tailCondition_of_tendstoPunctured (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, 0 ≤ ξ n j ω) {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    (hA : TendstoPunctured (fun n ↦ Measure.sum fun j ↦ P.map (ξ n j)) atTop ν) :
    TailCondition (ξ := ξ) (P := P) ν := by
  have hμpos : ∀ n, (Measure.sum fun j ↦ P.map (ξ n j)) (Set.Iio 0) = 0 := by
    intro n
    rw [row_sum_apply hnull _ measurableSet_Iio n]
    rw [ENNReal.tsum_eq_zero]
    intro j
    have hmeas : MeasurableSet {ω : Ω | ξ n j ω < 0} :=
      measurableSet_lt (hnull.measurable n j) measurable_const
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hpos n j] with ω hω hω'
    exact (not_le_of_gt hω') hω
  refine ⟨measure_Iio_zero_of_tendstoPunctured hA hν hμpos, ?_⟩
  intro t ht hνt
  have h := tendsto_measure_Ioi_of_tendstoPunctured_countable hA hν hμpos ht hνt
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [row_sum_apply hnull _ measurableSet_Ioi n]
  rfl

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- A convergent positive tail gives eventual finiteness of every larger absolute tail. -/
private lemma eventually_abs_tail_lt_top_of_tail (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, 0 ≤ ξ n j ω) {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    (hT : PositiveTailCondition (ξ := ξ) (P := P) (ν := ν)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, (Measure.sum fun j ↦ P.map (ξ n j)) {x : ℝ | r ≤ |x|} < ∞ := by
  obtain ⟨a, haD, ha0, har⟩ := (dense_goodThresholds hν).exists_between (show 0 < r by linarith)
  have ha : 0 < a := ha0
  have hνa : ν {a} = 0 := by
    rcases haD with ha' | ha'
    · exact (not_lt_of_gt ha0 ha').elim
    · exact ha'.2
  have hlim := hT a ha hνa
  have hfin : ν (Set.Ioi a) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (Kallenberg.Internal.InfinitelyDivisible.isLevyMeasure_measure_norm_ge_lt_top hν ha))
    intro x hx
    exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
  have hev := hlim.eventually (Iio_mem_nhds (ENNReal.lt_add_right (b := 1) hfin (by simp)))
  filter_upwards [hev] with n hn
  have hrow : (Measure.sum fun j ↦ P.map (ξ n j)) (Set.Ioi a) =
      ∑' j, P {ω | a < ξ n j ω} := by
    rw [row_sum_apply hnull _ measurableSet_Ioi n]
    rfl
  have hn' := hn
  rw [← hrow] at hn'
  have hμneg : (Measure.sum fun j ↦ P.map (ξ n j)) (Set.Iic (-a)) = 0 := by
    have hneg : (Measure.sum fun j ↦ P.map (ξ n j)) (Set.Iio 0) = 0 := by
      rw [row_sum_apply hnull _ measurableSet_Iio n]
      rw [ENNReal.tsum_eq_zero]
      intro j
      have hmeas : MeasurableSet {ω : Ω | ξ n j ω < 0} :=
        measurableSet_lt (hnull.measurable n j) measurable_const
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hpos n j] with ω hω hω'
      exact (not_le_of_gt hω') hω
    exact measure_mono_null (Set.Iic_subset_Iio.mpr (by linarith)) hneg
  have hsub : {x : ℝ | r ≤ |x|} ⊆ Set.Ioi a ∪ Set.Iic (-a) := by
    intro x hx
    have hx' : r ≤ |x| := hx
    by_cases hx0 : 0 ≤ x
    · left
      rw [abs_of_nonneg hx0] at hx'
      exact lt_of_lt_of_le har hx'
    · right
      have hx0' : x < 0 := lt_of_not_ge hx0
      have habs : |x| = -x := abs_of_neg hx0'
      change x ≤ -a
      rw [habs] at hx'
      linarith
  have hdisj : Disjoint (Set.Ioi a) (Set.Iic (-a)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    change a < x at hx
    change x ≤ -a at hx'
    linarith
  exact lt_of_le_of_lt (measure_mono hsub)
    (lt_of_eq_of_lt (measure_union hdisj measurableSet_Iic) (by rw [hμneg, add_zero]; exact hn'.trans_le le_top))
private lemma integral_sum_indicator {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {μ : Measure ℝ} {c : ι → ℝ} {S : ι → Set ℝ} (hSmeas : ∀ i, MeasurableSet (S i))
    (hSfin : ∀ i ∈ s, μ (S i) ≠ ∞) :
    ∫ x, (∑ i ∈ s, c i * Set.indicator (S i) (fun _ ↦ (1 : ℝ)) x) ∂μ =
      ∑ i ∈ s, c i * μ.real (S i) := by
  have hint : ∀ i ∈ s, Integrable (fun x ↦ c i * Set.indicator (S i) (fun _ ↦ (1 : ℝ)) x) μ := by
    intro i hi
    refine integrable_of_bounded_support_subset
      (measurable_const.mul (measurable_const.indicator (hSmeas i)))
      ⟨|c i|, fun x ↦ ?_⟩ ?_ (hSfin i hi)
    · rw [abs_mul]
      have h1 : |Set.indicator (S i) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 := by
        by_cases hx : x ∈ S i <;> simp [hx]
      calc |c i| * |Set.indicator (S i) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ |c i| * 1 := by gcongr
        _ = |c i| := mul_one _
    · intro x hx
      by_contra hxS
      apply hx
      simp [Set.indicator_of_notMem hxS]
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_indicator (hSmeas i), setIntegral_const, smul_eq_mul, mul_one]

private lemma integral_step_partition {μ : Measure ℝ} {t : ℕ → ℝ} {N : ℕ} {t0 : ℝ}
    (_ht0 : 0 < t0)
    (hsub : ∀ i : Fin N, Set.Ioc (t i.1) (t (i.1 + 1)) ⊆ {x : ℝ | t0 < |x|})
    (hsub' : ∀ i : Fin N, Set.Ico (-t (i.1 + 1)) (-t i.1) ⊆ {x : ℝ | t0 < |x|})
    (hsubT : Set.Ioi (t N) ⊆ {x : ℝ | t0 < |x|})
    (hsubT' : Set.Iio (-t N) ⊆ {x : ℝ | t0 < |x|})
    (hμfin : μ {x : ℝ | t0 < |x|} ≠ ∞) (l : ℝ) (a b : Fin N → ℝ) :
    ∫ x, (l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
        l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x +
        (∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
        (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) ∂μ =
      l * μ.real (Set.Iio (-t N)) + l * μ.real (Set.Ioi (t N)) +
        (∑ i : Fin N, a i * μ.real (Set.Ioc (t i.1) (t (i.1 + 1)))) +
        (∑ i : Fin N, b i * μ.real (Set.Ico (-t (i.1 + 1)) (-t i.1))) := by
  classical
  have hTfin : μ (Set.Ioi (t N)) ≠ ∞ :=
    ne_top_of_le_ne_top hμfin (measure_mono fun x hx => hsubT hx)
  have hT'fin : μ (Set.Iio (-t N)) ≠ ∞ :=
    ne_top_of_le_ne_top hμfin (measure_mono fun x hx => hsubT' hx)
  have hIfin : ∀ i : Fin N, μ (Set.Ioc (t i.1) (t (i.1 + 1))) ≠ ∞ := fun i =>
    ne_top_of_le_ne_top hμfin (measure_mono (hsub i))
  have hI'fin : ∀ i : Fin N, μ (Set.Ico (-t (i.1 + 1)) (-t i.1)) ≠ ∞ := fun i =>
    ne_top_of_le_ne_top hμfin (measure_mono (hsub' i))
  have hpos_meas : ∀ i : Fin N, MeasurableSet (Set.Ioc (t i.1) (t (i.1 + 1))) := fun _ => measurableSet_Ioc
  have hneg_meas : ∀ i : Fin N, MeasurableSet (Set.Ico (-t (i.1 + 1)) (-t i.1)) := fun _ => measurableSet_Ico
  have hTint : Integrable (fun x : ℝ ↦ l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x) μ := by
    refine integrable_of_bounded_support_subset
      (measurable_const.mul (measurable_const.indicator measurableSet_Ioi)) ⟨|l|, fun x ↦ ?_⟩ ?_ hTfin
    · rw [abs_mul]
      have h1 : |Set.indicator (Set.Ioi (t N)) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 := by
        by_cases hx : x ∈ Set.Ioi (t N) <;> simp [hx]
      calc |l| * |Set.indicator (Set.Ioi (t N)) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ |l| * 1 := by gcongr
        _ = |l| := mul_one _
    · intro x hx
      by_contra hxS
      apply hx
      simp [Set.indicator_of_notMem hxS]
  have hT'int : Integrable (fun x : ℝ ↦ l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x) μ := by
    refine integrable_of_bounded_support_subset
      (measurable_const.mul (measurable_const.indicator measurableSet_Iio)) ⟨|l|, fun x ↦ ?_⟩ ?_ hT'fin
    · rw [abs_mul]
      have h1 : |Set.indicator (Set.Iio (-t N)) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 := by
        by_cases hx : x ∈ Set.Iio (-t N) <;> simp [hx]
      calc |l| * |Set.indicator (Set.Iio (-t N)) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ |l| * 1 := by gcongr
        _ = |l| := mul_one _
    · intro x hx
      by_contra hxS
      apply hx
      simp [Set.indicator_of_notMem hxS]
  have hPint : Integrable (fun x : ℝ ↦
      ∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) μ := by
    have hsum := integrable_finsetSum (s := Finset.univ) (f := fun i : Fin N ↦ fun x : ℝ ↦
      a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x)
      (fun i _ ↦ by
        refine integrable_of_bounded_support_subset
          (measurable_const.mul (measurable_const.indicator (hpos_meas i))) ⟨|a i|, fun x ↦ ?_⟩ ?_ (hIfin i)
        · rw [abs_mul]
          have h1 : |Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 := by
            by_cases hx : x ∈ Set.Ioc (t i.1) (t (i.1 + 1)) <;> simp [hx]
          calc |a i| * |Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ |a i| * 1 := by gcongr
            _ = |a i| := mul_one _
        · intro x hx
          by_contra hxS
          apply hx
          simp [Set.indicator_of_notMem hxS])
    simpa [integrable_finsetSum] using hsum
  have hNint : Integrable (fun x : ℝ ↦
      ∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x) μ := by
    have hsum := integrable_finsetSum (s := Finset.univ) (f := fun i : Fin N ↦ fun x : ℝ ↦
      b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)
      (fun i _ ↦ by
        refine integrable_of_bounded_support_subset
          (measurable_const.mul (measurable_const.indicator (hneg_meas i))) ⟨|b i|, fun x ↦ ?_⟩ ?_ (hI'fin i)
        · rw [abs_mul]
          have h1 : |Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 := by
            by_cases hx : x ∈ Set.Ico (-t (i.1 + 1)) (-t i.1) <;> simp [hx]
          calc |b i| * |Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ |b i| * 1 := by gcongr
            _ = |b i| := mul_one _
        · intro x hx
          by_contra hxS
          apply hx
          simp [Set.indicator_of_notMem hxS])
    simpa [integrable_finsetSum] using hsum
  have hT'val : ∫ x, l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x ∂μ =
      l * μ.real (Set.Iio (-t N)) := by
    rw [integral_const_mul, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul,
      mul_one]
  have hTval : ∫ x, l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x ∂μ =
      l * μ.real (Set.Ioi (t N)) := by
    rw [integral_const_mul, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
      mul_one]
  have hPval : ∫ x, (∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) ∂μ =
      ∑ i : Fin N, a i * μ.real (Set.Ioc (t i.1) (t (i.1 + 1))) :=
    integral_sum_indicator Finset.univ hpos_meas (fun i _ ↦ hIfin i)
  have hNval : ∫ x, (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x) ∂μ =
      ∑ i : Fin N, b i * μ.real (Set.Ico (-t (i.1 + 1)) (-t i.1)) :=
    integral_sum_indicator Finset.univ hneg_meas (fun i _ ↦ hI'fin i)
  have hrearr : (fun x : ℝ ↦ l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
        l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x +
        (∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
        (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) =
      fun x : ℝ ↦
        (l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
          l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x) +
        ((∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
          (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) := by
    funext x
    ring
  rw [hrearr]
  have hintA : Integrable (fun x : ℝ ↦ l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
      l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x) μ := by
    convert hT'int.add hTint using 1
  have hintB : Integrable (fun x : ℝ ↦
      (∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
      (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) μ := by
    convert hPint.add hNint using 1
  have h1 : ∫ x, ((l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
        l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x) +
        ((∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
        (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x))) ∂μ =
      ∫ x, (l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
        l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x) ∂μ +
      ∫ x, ((∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
        (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) ∂μ :=
    integral_add hintA hintB
  have h2 : ∫ x, (l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
        l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x) ∂μ =
      l * μ.real (Set.Iio (-t N)) + l * μ.real (Set.Ioi (t N)) := by
    rw [integral_add hT'int hTint, hT'val, hTval]
  have h3 : ∫ x, ((∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
        (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) ∂μ =
      (∑ i : Fin N, a i * μ.real (Set.Ioc (t i.1) (t (i.1 + 1)))) +
        (∑ i : Fin N, b i * μ.real (Set.Ico (-t (i.1 + 1)) (-t i.1))) := by
    rw [integral_add hPint hNint, hPval, hNval]
  rw [h1, h2, h3]
  ring

/-- The step function adapted to a finite increasing partition of the positive axis and its
reflection. -/
private noncomputable def stepPartition {N : ℕ} (t : ℕ → ℝ) (l : ℝ) (a b : Fin N → ℝ)
    (x : ℝ) : ℝ :=
  l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
    l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x +
    (∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
    (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)

/-- In every nonempty positive interval there is a point which is a non-atom of both `ν` and
the reflected measure `ν.map (-·)`. -/
private lemma exists_pos_nonatom_both {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ t : ℝ, a < t ∧ t < b ∧ ν {t} = 0 ∧ ν {-t} = 0 := by
  classical
  let μ₁ : Measure ℝ := ν.restrict (Set.Ioi (a / 2))
  let μ₂ : Measure ℝ := (ν.map (fun x : ℝ ↦ -x)).restrict (Set.Ioi (a / 2))
  let μ : Measure ℝ := μ₁ + μ₂
  have hνIoi : ν (Set.Ioi (a / 2)) < ∞ := by
    refine lt_of_le_of_lt (measure_mono ?_) (isLevyMeasure_measure_norm_ge_lt_top hν (a := a / 2) (by positivity))
    intro x hx
    exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
  have hνnegIoi : (ν.map (fun x : ℝ ↦ -x)) (Set.Ioi (a / 2)) < ∞ := by
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (a / 2) = Set.Iio (-(a / 2)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [hpre]
    refine lt_of_le_of_lt (measure_mono ?_) (isLevyMeasure_measure_norm_ge_lt_top hν (a := a / 2) (by positivity))
    intro x hx
    simp only [Set.mem_Iio] at hx
    have hneg : x < 0 := by linarith
    change a / 2 ≤ |x|
    rw [abs_of_neg hneg]
    linarith
  let nodeFinite₁ : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    simpa [μ₁] using hνIoi
  let nodeFinite₂ : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    simpa [μ₂] using hνnegIoi
  let nodeFinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change μ₁ Set.univ + μ₂ Set.univ < ∞
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top μ₁ Set.univ, measure_lt_top μ₂ Set.univ⟩
  have hDense := Metric.dense_iff.mp (dense_setOf_measure_singleton_eq_zero μ)
  let mid : ℝ := (a + b) / 2
  let rad : ℝ := (b - a) / 4
  have hrad : 0 < rad := by dsimp [rad]; linarith
  obtain ⟨t, htball, htμ⟩ := hDense mid rad hrad
  rw [Metric.mem_ball, Real.dist_eq] at htball
  have htb := abs_sub_lt_iff.mp htball
  have hat : a < t := by
    dsimp [mid, rad] at htb
    have := htb.1
    linarith
  have htb' : t < b := by
    dsimp [mid, rad] at htb
    have := htb.2
    linarith
  have htμ0 : μ {t} = 0 := by simpa using htμ
  have hμeq : μ {t} = μ₁ {t} + μ₂ {t} := Measure.add_apply μ₁ μ₂ {t}
  have hμ10 : μ₁ {t} = 0 := by
    have : μ₁ {t} + μ₂ {t} = 0 := by simpa [hμeq] using htμ0
    exact (add_eq_zero.mp this).1
  have hμ20 : μ₂ {t} = 0 := by
    have : μ₁ {t} + μ₂ {t} = 0 := by simpa [hμeq] using htμ0
    exact (add_eq_zero.mp this).2
  have hνt : ν {t} = 0 := by
    have h := hμ10
    dsimp [μ₁] at h
    rw [Measure.restrict_apply (measurableSet_singleton t)] at h
    have hinter : ({t} : Set ℝ) ∩ Set.Ioi (a / 2) = {t} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioi]
      constructor
      · rintro ⟨rfl, _⟩
        rfl
      · intro h; subst h; exact ⟨rfl, by linarith⟩
    simpa [hinter] using h
  have hνnt : ν {-t} = 0 := by
    have h := hμ20
    dsimp [μ₂] at h
    rw [Measure.restrict_apply (measurableSet_singleton t)] at h
    have hinter : ({t} : Set ℝ) ∩ Set.Ioi (a / 2) = {t} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioi]
      constructor
      · rintro ⟨rfl, _⟩
        rfl
      · intro h'; subst h'; exact ⟨rfl, by linarith⟩
    rw [hinter] at h
    rw [Measure.map_apply measurable_neg (measurableSet_singleton t)] at h
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' {t} = {-t} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro hy <;> linarith
    simpa [hpre] using h
  exact ⟨t, hat, htb', hνt, hνnt⟩

private lemma exists_Fin_Ioc_of_lt_le {t : ℕ → ℝ} :
    ∀ (N : ℕ) (x : ℝ), t 0 < x → x ≤ t N → ∃ i : Fin N, x ∈ Set.Ioc (t i.1) (t (i.1 + 1))
  | 0, x, hx0, hxle => by linarith
  | N + 1, x, hx0, hxle => by
      by_cases hxN : x ≤ t N
      · obtain ⟨i, hi⟩ := exists_Fin_Ioc_of_lt_le N x hx0 hxN
        exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hi⟩
      · have hxN' : t N < x := lt_of_not_ge hxN
        exact ⟨⟨N, Nat.lt_succ_self N⟩, ⟨hxN', hxle⟩⟩

private lemma sum_Ioc_indicator_eq_of_mem {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {i : Fin N} {x : ℝ}
    (hx : x ∈ Set.Ioc (t i.1) (t (i.1 + 1))) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ioc (t j.1) (t (j.1 + 1)))
      (fun _ ↦ (1 : ℝ)) x) = c i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hx]
  · intro j _ hji
    have hnot : x ∉ Set.Ioc (t j.1) (t (j.1 + 1)) := by
      intro hj
      simp only [Set.mem_Ioc] at hx hj
      have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t (j.1 + 1) ≤ t i.1 := ht.monotone (Nat.succ_le_of_lt hlt)
        linarith [hx.1]
      · have hle : t (i.1 + 1) ≤ t j.1 := ht.monotone (Nat.succ_le_of_lt hgt)
        linarith [hx.2, hj.1]
    simp [Set.indicator_of_notMem hnot]
  · intro hi
    simp at hi

private lemma sum_Ioc_indicator_eq_zero_of_le {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {x : ℝ} (hx : x ≤ t 0) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ioc (t j.1) (t (j.1 + 1)))
      (fun _ ↦ (1 : ℝ)) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Set.Ioc (t j.1) (t (j.1 + 1)) := by
    simp only [Set.mem_Ioc]
    intro h
    have h0j : t 0 ≤ t j.1 := ht.monotone (Nat.zero_le _)
    linarith
  simp [Set.indicator_of_notMem hnot]

private lemma sum_Ioc_indicator_eq_zero_of_gt {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {x : ℝ} (hx : t N < x) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ioc (t j.1) (t (j.1 + 1)))
      (fun _ ↦ (1 : ℝ)) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Set.Ioc (t j.1) (t (j.1 + 1)) := by
    simp only [Set.mem_Ioc]
    intro h
    have hle : t (j.1 + 1) ≤ t N := by
      exact ht.monotone (by omega)
    linarith
  simp [Set.indicator_of_notMem hnot]

private lemma sum_Ioc_indicator_eq_zero_of_neg {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {t0 : ℝ} (ht0 : 0 < t0) (hzero : t 0 = t0) {x : ℝ} (hx : x < 0) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ioc (t j.1) (t (j.1 + 1)))
      (fun _ ↦ (1 : ℝ)) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Set.Ioc (t j.1) (t (j.1 + 1)) := by
    simp only [Set.mem_Ioc]
    intro h
    have h0j : 0 < t j.1 := by
      have : t 0 ≤ t j.1 := ht.monotone (Nat.zero_le _)
      linarith
    linarith
  simp [Set.indicator_of_notMem hnot]

private lemma sum_Ico_indicator_eq_of_mem {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {i : Fin N} {x : ℝ}
    (hx : x ∈ Set.Ico (-t (i.1 + 1)) (-t i.1)) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ico (-t (j.1 + 1)) (-t j.1))
      (fun _ ↦ (1 : ℝ)) x) = c i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hx]
  · intro j _ hji
    have hnot : x ∉ Set.Ico (-t (j.1 + 1)) (-t j.1) := by
      intro hj
      simp only [Set.mem_Ico] at hx hj
      have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t (j.1 + 1) ≤ t i.1 := ht.monotone (Nat.succ_le_of_lt hlt)
        linarith [hx.2, hj.1]
      · have hle : t (i.1 + 1) ≤ t j.1 := ht.monotone (Nat.succ_le_of_lt hgt)
        linarith [hx.1, hj.2]
    simp [Set.indicator_of_notMem hnot]
  · intro hi
    simp at hi

private lemma sum_Ico_indicator_eq_zero_of_ge_neg {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {x : ℝ} (hx : -t 0 ≤ x) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ico (-t (j.1 + 1)) (-t j.1))
      (fun _ ↦ (1 : ℝ)) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Set.Ico (-t (j.1 + 1)) (-t j.1) := by
    simp only [Set.mem_Ico]
    intro h
    have h0j : t 0 ≤ t j.1 := ht.monotone (Nat.zero_le _)
    linarith
  simp [Set.indicator_of_notMem hnot]

private lemma sum_Ico_indicator_eq_zero_of_lt_neg {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {x : ℝ} (hx : x < -t N) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ico (-t (j.1 + 1)) (-t j.1))
      (fun _ ↦ (1 : ℝ)) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Set.Ico (-t (j.1 + 1)) (-t j.1) := by
    simp only [Set.mem_Ico]
    intro h
    have hle : t (j.1 + 1) ≤ t N := ht.monotone (by omega)
    linarith
  simp [Set.indicator_of_notMem hnot]

private lemma sum_Ico_indicator_eq_zero_of_pos {N : ℕ} {t : ℕ → ℝ} (ht : StrictMono t)
    (c : Fin N → ℝ) {t0 : ℝ} (ht0 : 0 < t0) (hzero : t 0 = t0) {x : ℝ} (hx : 0 < x) :
    (∑ j : Fin N, c j * Set.indicator (Set.Ico (-t (j.1 + 1)) (-t j.1))
      (fun _ ↦ (1 : ℝ)) x) = 0 := by
  classical
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : x ∉ Set.Ico (-t (j.1 + 1)) (-t j.1) := by
    simp only [Set.mem_Ico]
    intro h
    have h0j : 0 < t j.1 := by
      have : t 0 ≤ t j.1 := ht.monotone (Nat.zero_le _)
      linarith
    linarith
  simp [Set.indicator_of_notMem hnot]

omit [IsProbabilityMeasure P] in

/-- Real conversion of a convergent extended-nonnegative sequence with finite limit. -/
private lemma tendsto_toReal_of_tail {u : ℕ → ℝ≥0∞} {s : ℝ≥0∞}
    (h : Tendsto u atTop (𝓝 s)) (hs : s ≠ ∞) :
    Tendsto (fun n ↦ (u n).toReal) atTop (𝓝 (s.toReal)) := by
  have hev := h.eventually (Iio_mem_nhds (ENNReal.lt_add_right (b := 1) hs (by simp)))
  let aSeq : ℕ → ℝ≥0∞ := fun n ↦ if h : u n = ∞ then 0 else u n
  have ha_fin : ∀ n, aSeq n ≠ ∞ := by
    intro n
    by_cases hn : u n = ∞ <;> simp [aSeq, hn]
  have hae : ∀ᶠ n in atTop, aSeq n = u n := by
    filter_upwards [hev] with n hn
    have hne : u n ≠ ∞ := by
      intro htop
      rw [htop] at hn
      exact (not_lt_of_ge le_top) hn
    simp [aSeq, hne]
  have hreal_a : Tendsto (fun n ↦ (aSeq n).toReal) atTop (𝓝 (s.toReal)) := by
    refine (ENNReal.tendsto_toReal hs).comp h |>.congr' (hae.mono fun _ hn ↦ by
      simp only [Function.comp_apply, ← hn])
  exact hreal_a.congr' (hae.mono fun _ hn ↦ by rw [hn])

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- Real-valued positive-tail convergence of the countable row sums. -/
private lemma row_measureReal_Ioi_of_tail (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure)
    (hpos : ∀ t : ℝ, 0 < t → ν {t} = 0 →
      Tendsto (fun n ↦ ∑' j, P {ω : Ω | t < ξ n j ω}) atTop (𝓝 (ν (Set.Ioi t))))
    {t : ℝ} (ht : 0 < t) (hνt : ν {t} = 0) :
    Tendsto (fun n ↦ (Measure.sum fun j ↦ P.map (ξ n j)).real (Set.Ioi t)) atTop
      (𝓝 (ν.real (Set.Ioi t))) := by
  have h := hpos t ht hνt
  have hrow : ∀ n : ℕ, (Measure.sum fun j ↦ P.map (ξ n j)) (Set.Ioi t) =
      ∑' j, P {ω : Ω | t < ξ n j ω} := by
    intro n
    rw [row_sum_apply hnull _ measurableSet_Ioi n]
    rfl
  have h' : Tendsto (fun n ↦ (Measure.sum fun j ↦ P.map (ξ n j)) (Set.Ioi t)) atTop
      (𝓝 (ν (Set.Ioi t))) := by simpa [hrow] using h
  have hνfin : ν (Set.Ioi t) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (Kallenberg.Internal.InfinitelyDivisible.isLevyMeasure_measure_norm_ge_lt_top hν ht))
    intro x hx
    exact le_of_lt (lt_of_lt_of_le hx (le_abs_self x))
  have hto := tendsto_toReal_of_tail h' hνfin
  simpa [measureReal_def] using hto

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- Real-valued negative-tail convergence of the countable row sums. -/
private lemma row_measureReal_Iio_of_tail (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure)
    (hneg : ∀ t : ℝ, 0 < t → ν {-t} = 0 →
      Tendsto (fun n ↦ ∑' j, P {ω : Ω | ξ n j ω < -t}) atTop (𝓝 (ν (Set.Iio (-t)))))
    {t : ℝ} (ht : 0 < t) (hνt : ν {-t} = 0) :
    Tendsto (fun n ↦ (Measure.sum fun j ↦ P.map (ξ n j)).real (Set.Iio (-t))) atTop
      (𝓝 (ν.real (Set.Iio (-t)))) := by
  have h := hneg t ht hνt
  have hrow : ∀ n : ℕ, (Measure.sum fun j ↦ P.map (ξ n j)) (Set.Iio (-t)) =
      ∑' j, P {ω : Ω | ξ n j ω < -t} := by
    intro n
    rw [row_sum_apply hnull _ measurableSet_Iio n]
    rfl
  have h' : Tendsto (fun n ↦ (Measure.sum fun j ↦ P.map (ξ n j)) (Set.Iio (-t))) atTop
      (𝓝 (ν (Set.Iio (-t)))) := by simpa [hrow] using h
  have hνfin : ν (Set.Iio (-t)) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (Kallenberg.Internal.InfinitelyDivisible.isLevyMeasure_measure_norm_ge_lt_top hν ht))
    intro x hx
    have hx' : x < -t := hx
    have hx0 : x < 0 := by linarith
    change t ≤ |x|
    rw [abs_of_neg hx0]
    linarith
  have hto := tendsto_toReal_of_tail h' hνfin
  simpa [measureReal_def] using hto

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- Integrals of a fixed reflected step partition converge under the assumed tail threshold
limits. -/
private lemma tendsto_integral_stepPartition_of_tail (hnull : IsNullArray ξ P)
    (hnonneg : ∀ n j, ∀ᵐ ω ∂P, 0 ≤ ξ n j ω) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure)
    (hpos : ∀ t : ℝ, 0 < t → ν {t} = 0 →
      Tendsto (fun n ↦ ∑' j : ι n, P {ω : Ω | t < ξ n j ω}) atTop (𝓝 (ν (Set.Ioi t))))
    (hneg : ∀ t : ℝ, 0 < t → ν {-t} = 0 →
      Tendsto (fun n ↦ ∑' j : ι n, P {ω : Ω | ξ n j ω < -t}) atTop
        (𝓝 (ν (Set.Iio (-t)))))
    {N : ℕ} {t : ℕ → ℝ} (ht0 : 0 < t 0) (htmono : StrictMono t)
    (hgood : ∀ i : ℕ, i ≤ N → ν {t i} = 0 ∧ ν {-t i} = 0)
    (l : ℝ) (a b : Fin N → ℝ) :
    Tendsto (fun n ↦ ∫ x, stepPartition t l a b x ∂(Measure.sum fun j ↦ P.map (ξ n j)))
      atTop (𝓝 (∫ x, stepPartition t l a b x ∂ν)) := by
  classical
  have htpos : ∀ i : ℕ, i ≤ N → 0 < t i := fun i hi ↦ lt_of_lt_of_le ht0
    (htmono.monotone (Nat.zero_le i))
  have hIoi : ∀ i : ℕ, i ≤ N → Tendsto
      (fun n ↦ (Measure.sum fun j ↦ P.map (ξ n j)).real (Set.Ioi (t i))) atTop
      (𝓝 (ν.real (Set.Ioi (t i)))) := fun i hi ↦
    row_measureReal_Ioi_of_tail hnull hν hpos (htpos i hi) (hgood i hi).1
  have hIio : ∀ i : ℕ, i ≤ N → Tendsto
      (fun n ↦ (Measure.sum fun j ↦ P.map (ξ n j)).real (Set.Iio (-t i))) atTop
      (𝓝 (ν.real (Set.Iio (-t i)))) := fun i hi ↦
    row_measureReal_Iio_of_tail hnull hν hneg (htpos i hi) (hgood i hi).2
  have hμfin : ∀ᶠ n in atTop, (Measure.sum fun j ↦ P.map (ξ n j)) {x : ℝ | t 0 < |x|} ≠ ∞ := by
    have hfin := eventually_abs_tail_lt_top_of_tail hnull hnonneg hν hpos ht0
    exact hfin.mono fun n hn ↦ by
      have hsub : {x : ℝ | t 0 < |x|} ⊆ {x : ℝ | t 0 ≤ |x|} := by
        intro x hx
        change t 0 < |x| at hx
        exact hx.le
      exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hn)
  have hνfin : ν {x : ℝ | t 0 < |x|} ≠ ∞ := by
    refine ne_of_lt ?_
    have hsub : {x : ℝ | t 0 < |x|} ⊆ {x : ℝ | t 0 ≤ |x|} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact hx.le
    exact lt_of_le_of_lt (measure_mono hsub) (isLevyMeasure_measure_norm_ge_lt_top hν ht0)
  have hsubP : ∀ i : Fin N, Set.Ioc (t i.1) (t (i.1 + 1)) ⊆ {x : ℝ | t 0 < |x|} := by
    intro i x hx
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc] at hx ⊢
    have h0i : t 0 ≤ t i.1 := htmono.monotone (Nat.zero_le _)
    have hposi : 0 < t i.1 := lt_of_lt_of_le ht0 h0i
    have hposx : 0 < x := lt_trans hposi hx.1
    rw [abs_of_pos hposx]
    exact lt_of_le_of_lt h0i hx.1
  have hsubN : ∀ i : Fin N, Set.Ico (-t (i.1 + 1)) (-t i.1) ⊆ {x : ℝ | t 0 < |x|} := by
    intro i x hx
    simp only [Set.mem_ofPred_eq, Set.mem_Ico] at hx ⊢
    have h0i : t 0 ≤ t i.1 := htmono.monotone (Nat.zero_le _)
    have hnegx : x < 0 := by linarith [htpos i.1 (by omega), hx.2]
    rw [abs_of_neg hnegx]
    linarith [h0i, hx.2]
  have hsubT : Set.Ioi (t N) ⊆ {x : ℝ | t 0 < |x|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi] at hx ⊢
    have h0N : t 0 ≤ t N := htmono.monotone (Nat.zero_le _)
    have hposN : 0 < t N := lt_of_lt_of_le ht0 h0N
    have hposx : 0 < x := lt_trans hposN hx
    rw [abs_of_pos hposx]
    exact lt_of_le_of_lt h0N hx
  have hsubT' : Set.Iio (-t N) ⊆ {x : ℝ | t 0 < |x|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hx ⊢
    have h0N : t 0 ≤ t N := htmono.monotone (Nat.zero_le _)
    have hposN : 0 < t N := lt_of_lt_of_le ht0 h0N
    have hnegx : x < 0 := by linarith
    rw [abs_of_neg hnegx]
    linarith
  have hstep_eq : ∀ μ : Measure ℝ, μ {x : ℝ | t 0 < |x|} ≠ ∞ →
      ∫ x, stepPartition t l a b x ∂μ =
        l * μ.real (Set.Iio (-t N)) + l * μ.real (Set.Ioi (t N)) +
          (∑ i : Fin N, a i * μ.real (Set.Ioc (t i.1) (t (i.1 + 1)))) +
          (∑ i : Fin N, b i * μ.real (Set.Ico (-t (i.1 + 1)) (-t i.1))) := by
    intro μ hμfin'
    change ∫ x, (l * Set.indicator (Set.Iio (-t N)) (fun _ ↦ (1 : ℝ)) x +
        l * Set.indicator (Set.Ioi (t N)) (fun _ ↦ (1 : ℝ)) x +
        (∑ i : Fin N, a i * Set.indicator (Set.Ioc (t i.1) (t (i.1 + 1))) (fun _ ↦ (1 : ℝ)) x) +
        (∑ i : Fin N, b i * Set.indicator (Set.Ico (-t (i.1 + 1)) (-t i.1)) (fun _ ↦ (1 : ℝ)) x)) ∂μ = _
    exact integral_step_partition ht0 hsubP hsubN hsubT hsubT' hμfin' l a b
  -- convergence of the elementary terms
  have hblock_pos : ∀ i : Fin N, Tendsto
      (fun n ↦ (Measure.sum fun j ↦ P.map (ξ n j)).real
        (Set.Ioc (t i.1) (t (i.1 + 1)))) atTop
      (𝓝 (ν.real (Set.Ioc (t i.1) (t (i.1 + 1))))) := by
    intro i
    have hi := hIoi i.1 (by omega)
    have hi1 := hIoi (i.1 + 1) (by omega)
    have heqIoc : Set.Ioc (t i.1) (t (i.1 + 1)) = Set.Ioi (t i.1) \ Set.Ioi (t (i.1 + 1)) := by
      ext x; simp [Set.mem_Ioc]
    have heq (μ : Measure ℝ) (hfin : μ (Set.Ioi (t i.1)) ≠ ∞) :
        μ.real (Set.Ioc (t i.1) (t (i.1 + 1))) =
          μ.real (Set.Ioi (t i.1)) - μ.real (Set.Ioi (t (i.1 + 1))) := by
      rw [heqIoc]
      exact measureReal_sdiff (Set.Ioi_subset_Ioi (htmono.monotone (Nat.le_succ _))) measurableSet_Ioi hfin
    have heq_row : ∀ᶠ n in atTop, (Measure.sum fun j ↦ P.map (ξ n j)).real
        (Set.Ioc (t i.1) (t (i.1 + 1))) =
        (Measure.sum fun j ↦ P.map (ξ n j)).real (Set.Ioi (t i.1)) -
          (Measure.sum fun j ↦ P.map (ξ n j)).real (Set.Ioi (t (i.1 + 1))) := by
      filter_upwards [hμfin] with n hn
      have hn' : (Measure.sum fun j ↦ P.map (ξ n j)) (Set.Ioi (t i.1)) ≠ ∞ := by
        refine ne_top_of_le_ne_top hn (measure_mono fun x hx ↦ ?_)
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi] at hx ⊢
        have h0i : t 0 ≤ t i.1 := htmono.monotone (Nat.zero_le _)
        have hposx : 0 < x := lt_trans (lt_of_lt_of_le ht0 h0i) hx
        rw [abs_of_pos hposx]
        exact lt_of_le_of_lt h0i hx
      exact heq _ hn'
    have hνIoi_fin : ν (Set.Ioi (t i.1)) ≠ ∞ := by
      refine ne_top_of_le_ne_top hνfin (measure_mono fun x hx => ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi] at hx ⊢
      have h0i : t 0 ≤ t i.1 := htmono.monotone (Nat.zero_le _)
      have hposx : 0 < x := lt_trans (lt_of_lt_of_le ht0 h0i) hx
      rw [abs_of_pos hposx]
      exact lt_of_le_of_lt h0i hx
    have heq_nu : ν.real (Set.Ioc (t i.1) (t (i.1 + 1))) =
        ν.real (Set.Ioi (t i.1)) - ν.real (Set.Ioi (t (i.1 + 1))) :=
      heq ν hνIoi_fin
    rw [heq_nu]
    exact (hi.sub hi1).congr' (heq_row.mono fun _ hn ↦ hn.symm)
  have hblock_neg : ∀ i : Fin N, Tendsto
      (fun n ↦ (Measure.sum fun j ↦ P.map (ξ n j)).real
        (Set.Ico (-t (i.1 + 1)) (-t i.1))) atTop
      (𝓝 (ν.real (Set.Ico (-t (i.1 + 1)) (-t i.1)))) := by
    intro i
    have hi := hIio i.1 (by omega)
    have hi1 := hIio (i.1 + 1) (by omega)
    have heqIco : Set.Ico (-t (i.1 + 1)) (-t i.1) =
        Set.Iio (-t i.1) \ Set.Iio (-t (i.1 + 1)) := by
      ext x; simp [Set.mem_Ico]
    have hsub : Set.Iio (-t (i.1 + 1)) ⊆ Set.Iio (-t i.1) := by
      intro x hx; simp only [Set.mem_Iio] at hx ⊢
      have := htmono.monotone (Nat.le_succ i.1)
      linarith
    have heq (μ : Measure ℝ) (hfin : μ (Set.Iio (-t i.1)) ≠ ∞) :
        μ.real (Set.Ico (-t (i.1 + 1)) (-t i.1)) =
          μ.real (Set.Iio (-t i.1)) - μ.real (Set.Iio (-t (i.1 + 1))) := by
      rw [heqIco]
      exact measureReal_sdiff hsub measurableSet_Iio hfin
    have heq_row : ∀ᶠ n in atTop, (Measure.sum fun j ↦ P.map (ξ n j)).real
        (Set.Ico (-t (i.1 + 1)) (-t i.1)) =
        (Measure.sum fun j ↦ P.map (ξ n j)).real (Set.Iio (-t i.1)) -
          (Measure.sum fun j ↦ P.map (ξ n j)).real (Set.Iio (-t (i.1 + 1))) := by
      filter_upwards [hμfin] with n hn
      have hn' : (Measure.sum fun j ↦ P.map (ξ n j)) (Set.Iio (-t i.1)) ≠ ∞ := by
        refine ne_top_of_le_ne_top hn (measure_mono fun x hx ↦ ?_)
        simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hx ⊢
        have h0i : t 0 ≤ t i.1 := htmono.monotone (Nat.zero_le _)
        have hnegx : x < 0 := by linarith [htpos i.1 (by omega), hx]
        rw [abs_of_neg hnegx]
        linarith
      exact heq _ hn'
    have hνIio_fin : ν (Set.Iio (-t i.1)) ≠ ∞ := by
      refine ne_top_of_le_ne_top hνfin (measure_mono fun x hx => ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hx ⊢
      have h0i : t 0 ≤ t i.1 := htmono.monotone (Nat.zero_le _)
      have hnegx : x < 0 := by linarith [htpos i.1 (by omega), hx]
      rw [abs_of_neg hnegx]
      linarith
    have heq_nu : ν.real (Set.Ico (-t (i.1 + 1)) (-t i.1)) =
        ν.real (Set.Iio (-t i.1)) - ν.real (Set.Iio (-t (i.1 + 1))) :=
      heq ν hνIio_fin
    rw [heq_nu]
    exact (hi.sub hi1).congr' (heq_row.mono fun _ hn ↦ hn.symm)
  have htail_pos := hIoi N (le_rfl)
  have htail_neg := hIio N (le_rfl)
  have hlim : Tendsto
      (fun n ↦ l * (Measure.sum fun j ↦ P.map (ξ n j)).real (Set.Iio (-t N)) +
        l * (Measure.sum fun j ↦ P.map (ξ n j)).real (Set.Ioi (t N)) +
        (∑ i : Fin N, a i * (Measure.sum fun j ↦ P.map (ξ n j)).real
          (Set.Ioc (t i.1) (t (i.1 + 1)))) +
        (∑ i : Fin N, b i * (Measure.sum fun j ↦ P.map (ξ n j)).real
          (Set.Ico (-t (i.1 + 1)) (-t i.1)))) atTop
      (𝓝 (l * ν.real (Set.Iio (-t N)) + l * ν.real (Set.Ioi (t N)) +
        (∑ i : Fin N, a i * ν.real (Set.Ioc (t i.1) (t (i.1 + 1)))) +
        (∑ i : Fin N, b i * ν.real (Set.Ico (-t (i.1 + 1)) (-t i.1))))) := by
    refine ((tendsto_const_nhds.mul (by simpa using htail_neg)).add
      (tendsto_const_nhds.mul (by simpa using htail_pos))).add ?_ |>.add ?_
    · exact tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_const_nhds.mul (hblock_pos i)
    · exact tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_const_nhds.mul (hblock_neg i)
  have hfun : ∀ᶠ n in atTop,
      ∫ x, stepPartition t l a b x ∂(Measure.sum fun j ↦ P.map (ξ n j)) =
        l * (Measure.sum fun j ↦ P.map (ξ n j)).real (Set.Iio (-t N)) +
          l * (Measure.sum fun j ↦ P.map (ξ n j)).real (Set.Ioi (t N)) +
          (∑ i : Fin N, a i * (Measure.sum fun j ↦ P.map (ξ n j)).real
            (Set.Ioc (t i.1) (t (i.1 + 1)))) +
          (∑ i : Fin N, b i * (Measure.sum fun j ↦ P.map (ξ n j)).real
            (Set.Ico (-t (i.1 + 1)) (-t i.1))) := by
    filter_upwards [hμfin] with n hn
    exact hstep_eq _ hn
  have htarget : ∫ x, stepPartition t l a b x ∂ν =
      l * ν.real (Set.Iio (-t N)) + l * ν.real (Set.Ioi (t N)) +
        (∑ i : Fin N, a i * ν.real (Set.Ioc (t i.1) (t (i.1 + 1)))) +
        (∑ i : Fin N, b i * ν.real (Set.Ico (-t (i.1 + 1)) (-t i.1))) :=
    hstep_eq ν hνfin
  rw [htarget]
  exact hlim.congr' (hμfin.and hfun |>.mono fun n hn ↦ hn.2.symm)

private lemma exists_stepPartition_approx {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {f : ℝ → ℝ} (hf : IsPuncturedTest f) {r : ℝ} (hr : 0 < r)
    (hrgood : ν {r} = 0 ∧ ν {-r} = 0) (hzero : ∀ x, |x| ≤ r → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (t : ℕ → ℝ) (l : ℝ),
      t 0 = r ∧ StrictMono t ∧ (∀ i : ℕ, i ≤ N → ν {t i} = 0 ∧ ν {-t i} = 0) ∧
      ∀ x : ℝ, |f x - stepPartition t l (fun i : Fin N ↦ f (t i.1))
        (fun i : Fin N ↦ f (-t i.1)) x| ≤
          {y : ℝ | r < |y|}.indicator (fun _ ↦ ε) x := by
  obtain ⟨l, hl⟩ := hf.tendsto_cocompact
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (hf.continuous.uniformContinuous_of_tendsto_cocompact hl) ε hε
  have hl' := hl
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hl'
  obtain ⟨a₀, ha₀⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hl'.1 ε hε)
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hl'.2 ε hε)
  let R := max (-a₀) b₀
  have htail (x : ℝ) (hx : R ≤ |x|) : |f x - l| ≤ ε := by
    rw [← Real.dist_eq]
    rcases lt_or_ge x 0 with hn | hp
    · rw [abs_of_neg hn] at hx
      exact (ha₀ x (by linarith [(le_max_left (-a₀) b₀).trans hx])).le
    · rw [abs_of_nonneg hp] at hx
      exact (hb₀ x ((le_max_right (-a₀) b₀).trans hx)).le
  let d : ℝ := δ / 2
  have hd : 0 < d := half_pos hδ
  -- The grid gives non-atomic thresholds on all of ℕ, with gaps smaller than δ.
  have hchoose (i : ℕ) : ∃ u : ℝ, r + (i + 1 : ℝ) * d < u ∧
      u < r + (i + 1 : ℝ) * d + d ∧ ν {u} = 0 ∧ ν {-u} = 0 :=
    exists_pos_nonatom_both hν (by positivity) (lt_add_of_pos_right _ hd)
  choose u hu using hchoose
  let t : ℕ → ℝ | 0 => r | i + 1 => u i
  have hgrid (i : ℕ) : r + (i : ℝ) * d ≤ t i ∧ t i < r + (i : ℝ) * d + d := by
    cases i with
    | zero => simp [t, hd]
    | succ i =>
      simpa only [t, Nat.cast_succ] using ⟨(hu i).1.le, (hu i).2.1⟩
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun i ↦ by
    have hnext := (hgrid (i + 1)).1
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hnext
    exact (hgrid i).2.trans_le hnext
  have hgap (i : ℕ) : t (i + 1) - t i < δ := by
    have hnext := (hgrid (i + 1)).2
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hnext
    linarith [(hgrid i).1, show d = δ / 2 from rfl]
  obtain ⟨N, hN⟩ := exists_nat_gt ((R - r) / d)
  have hRN : R < t N := by
    have h := (div_lt_iff₀ hd).mp hN
    linarith [(hgrid N).1]
  have hrN : r ≤ t N := ht.monotone (Nat.zero_le _)
  have htN : 0 < t N := hr.trans_le hrN
  refine ⟨N, t, l, rfl, ht, ?_, ?_⟩
  · intro i _
    cases i with
    | zero => exact hrgood
    | succ i => exact (hu i).2.2
  intro x
  let a : Fin N → ℝ := fun i ↦ f (t i.1)
  let b : Fin N → ℝ := fun i ↦ f (-t i.1)
  let S : Set ℝ := {y : ℝ | r < |y|}
  change |f x - stepPartition t l a b x| ≤ S.indicator (fun _ ↦ ε) x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    change r < |x| at hx
    rcases lt_or_ge x 0 with hxneg | hxnonneg
    · rw [abs_of_neg hxneg] at hx
      have hnotP : x ∉ Set.Ioi (t N) := fun h ↦ not_lt_of_ge hxneg.le (htN.trans h)
      by_cases hxTail : x < -t N
      · have hxT : x ∈ Set.Iio (-t N) := hxTail
        have hs : stepPartition t l a b x = l := by
          simp [stepPartition, hxT, hnotP, sum_Ioc_indicator_eq_zero_of_neg ht a hr rfl hxneg,
            sum_Ico_indicator_eq_zero_of_lt_neg ht b hxTail]
        rw [hs]
        exact htail x (by rw [abs_of_neg hxneg]; linarith)
      · obtain ⟨i, hi⟩ := exists_Fin_Ioc_of_lt_le (t := t) N (-x) (by linarith) (by linarith)
        have hi' : x ∈ Set.Ico (-t (i.1 + 1)) (-t i.1) :=
          ⟨by linarith [hi.2], by linarith [hi.1]⟩
        have hs : stepPartition t l a b x = b i := by
          simp [stepPartition, show x ∉ Set.Iio (-t N) from hxTail, hnotP,
            sum_Ioc_indicator_eq_zero_of_neg ht a hr rfl hxneg, sum_Ico_indicator_eq_of_mem ht b hi']
        have hc : dist (f x) (f (-t i.1)) < ε := hclose (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hi'.1, hi'.2, hgap i.1])
        rw [hs]
        exact le_of_lt (by simpa only [Real.dist_eq, b] using hc)
    · rw [abs_of_nonneg hxnonneg] at hx
      have hxpos := hr.trans hx
      have hnotN : x ∉ Set.Iio (-t N) := fun h ↦ by
        change x < -t N at h
        linarith
      by_cases hxTail : t N < x
      · have hxT : x ∈ Set.Ioi (t N) := hxTail
        have hs : stepPartition t l a b x = l := by
          simp [stepPartition, hnotN, hxT, sum_Ioc_indicator_eq_zero_of_gt ht a hxTail,
            sum_Ico_indicator_eq_zero_of_pos ht b hr rfl hxpos]
        rw [hs]
        exact htail x (by rw [abs_of_nonneg hxnonneg]; exact (hRN.trans hxTail).le)
      · obtain ⟨i, hi⟩ := exists_Fin_Ioc_of_lt_le (t := t) N x hx (le_of_not_gt hxTail)
        have hs : stepPartition t l a b x = a i := by
          simp [stepPartition, hnotN, show x ∉ Set.Ioi (t N) from hxTail,
            sum_Ioc_indicator_eq_of_mem ht a hi, sum_Ico_indicator_eq_zero_of_pos ht b hr rfl hxpos]
        have hc : dist (f x) (f (t i.1)) < ε := hclose (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hi.1, hi.2, hgap i.1])
        rw [hs]
        exact le_of_lt (by simpa only [Real.dist_eq, a] using hc)
  · have hx' : |x| ≤ r := le_of_not_gt hx
    obtain ⟨hleft, hright⟩ := abs_le.mp hx'
    have hnotN : x ∉ Set.Iio (-t N) := fun h ↦ by
      change x < -t N at h
      linarith
    have hnotP : x ∉ Set.Ioi (t N) := fun h ↦ not_lt_of_ge (hright.trans hrN) h
    simp [stepPartition, hx, hzero x hx', hnotN, hnotP,
      sum_Ioc_indicator_eq_zero_of_le ht a hright,
      sum_Ico_indicator_eq_zero_of_ge_neg ht b hleft]

private lemma measurable_stepPartition {N : ℕ} (t : ℕ → ℝ) (l : ℝ) (a b : Fin N → ℝ) :
    Measurable (stepPartition t l a b) := by
  have hind (A : Set ℝ) (hA : MeasurableSet A) (c : ℝ) :
      Measurable (fun x ↦ c * A.indicator (fun _ ↦ (1 : ℝ)) x) :=
    measurable_const.mul (measurable_const.indicator hA)
  exact (((hind _ measurableSet_Iio l).add (hind _ measurableSet_Ioi l)).add
    (Finset.measurable_sum _ fun i _ ↦ hind _ measurableSet_Ioc (a i))).add
      (Finset.measurable_sum _ fun i _ ↦ hind _ measurableSet_Ico (b i))

private lemma dist_integral_le_of_indicator_bound {μ : Measure ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hSfin : μ S ≠ ∞) {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Measurable g) {ε : ℝ}
    (h : ∀ x, |f x - g x| ≤ S.indicator (fun _ ↦ ε) x) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε * μ.real S := by
  have hind : Integrable (S.indicator (fun _ ↦ ε)) μ :=
    (integrableOn_const (C := ε) hSfin).integrable_indicator hS
  have hdiff : Integrable (fun x ↦ f x - g x) μ :=
    hind.mono' (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using h x)
  have hgi : Integrable g μ := by
    simpa only [Pi.sub_def, sub_sub_cancel] using hf.sub hdiff
  rw [Real.dist_eq, ← integral_sub hf hgi]
  calc
    |∫ x, (f x - g x) ∂μ| ≤ ∫ x, ‖f x - g x‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) fun x ↦ f x - g x)
    _ ≤ ∫ x, S.indicator (fun _ ↦ ε) x ∂μ :=
      integral_mono hdiff.norm hind fun x ↦ by simpa only [Real.norm_eq_abs] using h x
    _ = ε * μ.real S := by rw [integral_indicator_const ε hS, smul_eq_mul, mul_comm]

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
private lemma tail_implies_tendstoPunctured (hnull : IsNullArray ξ P)
    (hnonneg : ∀ n j, ∀ᵐ ω ∂P, 0 ≤ ξ n j ω) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure)
    (hpos : ∀ t : ℝ, 0 < t → ν {t} = 0 →
      Tendsto (fun n ↦ ∑' j : ι n, P {ω : Ω | t < ξ n j ω}) atTop (𝓝 (ν (Set.Ioi t))))
    (hneg : ∀ t : ℝ, 0 < t → ν {-t} = 0 →
      Tendsto (fun n ↦ ∑' j : ι n, P {ω : Ω | ξ n j ω < -t}) atTop
        (𝓝 (ν (Set.Iio (-t))))) :
    TendstoPunctured (fun n ↦ Measure.sum fun j ↦ P.map (ξ n j)) atTop ν := by
  intro f hf
  let μ (n : ℕ) : Measure ℝ := Measure.sum fun j ↦ P.map (ξ n j)
  obtain ⟨M, hM⟩ := IsPuncturedTest.bounded hf
  have hfν : Integrable f ν := integrable_of_puncturedTest_of_levy hν hf
  obtain ⟨δ, hδ, hfzero⟩ := IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hf
  obtain ⟨r, hr', hrδ, hrpos, hrneg⟩ :=
    exists_pos_nonatom_both hν (half_pos hδ) (half_lt_self hδ)
  have hr : 0 < r := (half_pos hδ).trans hr'
  let S : Set ℝ := {x : ℝ | r < |x|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hSν : ν S ≠ ∞ := by
    have hsub : S ⊆ {x : ℝ | r ≤ |x|} := by
      intro x hx
      change r < |x| at hx
      exact hx.le
    exact ne_of_lt ((measure_mono hsub).trans_lt (isLevyMeasure_measure_norm_ge_lt_top hν hr))
  have hsplit : S = Set.Ioi r ∪ Set.Iio (-r) := by
    ext x
    change r < |x| ↔ r < x ∨ x < -r
    constructor
    · intro hx
      rcases le_total 0 x with hp | hn
      · left
        rwa [abs_of_nonneg hp] at hx
      · right
        rw [abs_of_nonpos hn] at hx
        linarith
    · rintro (hx | hx)
      · exact hx.trans_le (le_abs_self x)
      · exact (show r < -x by linarith).trans_le (neg_le_abs x)
  have hdisj : Disjoint (Set.Ioi r) (Set.Iio (-r)) := by
    refine Set.disjoint_left.mpr fun x hp hn ↦ ?_
    change r < x at hp
    change x < -r at hn
    linarith
  have hreal {κ : Measure ℝ} (hfin : κ S ≠ ∞) :
      κ.real S = κ.real (Set.Ioi r) + κ.real (Set.Iio (-r)) := by
    rw [hsplit] at hfin ⊢
    exact measureReal_union hdisj measurableSet_Iio
      (ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_left))
      (ne_top_of_le_ne_top hfin (measure_mono Set.subset_union_right))
  have hSμ : ∀ᶠ n in atTop, μ n S ≠ ∞ := by
    have hfin := eventually_abs_tail_lt_top_of_tail hnull hnonneg hν hpos (show 0 < r by linarith)
    exact hfin.mono fun n hn ↦ by
      have hsub : S ⊆ {x : ℝ | r ≤ |x|} := by
        intro x hx
        change r < |x| at hx
        exact hx.le
      exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hn)
  have hfi : ∀ᶠ n in atTop, Integrable f (μ n) := by
    filter_upwards [hSμ] with n hn
    refine integrable_of_bounded_support_subset hf.continuous.measurable ⟨M, hM⟩ ?_ hn
    intro x hx
    by_contra hxS
    have hsmall : |x| ≤ r := le_of_not_gt hxS
    have hzero := hfzero x (hsmall.trans_lt hrδ)
    exact hx hzero
  suffices h : Tendsto (fun n ↦ ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) by
    have heq {κ : Measure ℝ} (hi : Integrable f κ) :
        ENNReal.ofReal (∫ x, f x ∂κ) = ∫⁻ x, ENNReal.ofReal (f x) ∂κ :=
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf.nonneg)
    rw [← heq hfν]
    have hof := ENNReal.tendsto_ofReal h
    refine hof.congr' (hfi.mono fun n hn ↦ ?_)
    exact heq hn
  have hmass : Tendsto (fun n ↦ (μ n).real S) atTop (𝓝 (ν.real S)) := by
    have hbase := (row_measureReal_Ioi_of_tail hnull hν hpos hr hrpos).add
      (row_measureReal_Iio_of_tail hnull hν hneg hr hrneg)
    simpa only [hreal hSν] using hbase.congr' (hSμ.mono fun n hn ↦ (hreal hn).symm)
  let C := ν.real S + 1
  have hC : 0 < C := measureReal_nonneg.trans_lt (lt_add_one _)
  have hbound := hmass.eventually_lt_const (show ν.real S < C from lt_add_one _)
  refine Metric.tendsto_nhds.mpr fun e he ↦ ?_
  let ε := (e / 3) / C
  have hε : 0 < ε := by positivity
  have hεC : ε * C = e / 3 := div_mul_cancel₀ _ hC.ne'
  obtain ⟨N, t, l, ht0, ht, hgood, herr⟩ := exists_stepPartition_approx hν hf hr
    ⟨hrpos, hrneg⟩ (fun x hx ↦ hfzero x (hx.trans_lt hrδ)) hε
  let a : Fin N → ℝ := fun i ↦ f (t i.1)
  let b : Fin N → ℝ := fun i ↦ f (-t i.1)
  let g := stepPartition t l a b
  have hg := measurable_stepPartition t l a b
  have hstep := tendsto_integral_stepPartition_of_tail hnull hnonneg hν hpos hneg
    (ht0.symm ▸ hr) ht hgood l a b
  have hstepClose := Metric.tendsto_nhds.mp hstep (e / 3) (by positivity)
  have hlimit : dist (∫ x, g x ∂ν) (∫ x, f x ∂ν) ≤ e / 3 := by
    rw [dist_comm, ← hεC]
    exact (dist_integral_le_of_indicator_bound hS hSν hfν hg herr).trans
      (mul_le_mul_of_nonneg_left (lt_add_one (ν.real S)).le hε.le)
  filter_upwards [hbound, hstepClose, hSμ, hfi] with n hn hs hSn hfin
  have hrow : dist (∫ x, f x ∂μ n) (∫ x, g x ∂μ n) ≤ e / 3 := by
    rw [← hεC]
    exact (dist_integral_le_of_indicator_bound hS hSn hfin hg herr).trans
      (mul_le_mul_of_nonneg_left hn.le hε.le)
  refine (dist_triangle4 _ (∫ x, g x ∂μ n) (∫ x, g x ∂ν) _).trans_lt ?_
  change dist (∫ x, g x ∂μ n) (∫ x, g x ∂ν) < e / 3 at hs
  linarith only [hrow, hs, hlimit]

omit [∀ n, Countable (ι n)] in
/-- Nullness implies boundedness of the row-supremum of the absolute integral of a bounded
measurable function vanishing near `0`. -/
lemma IsNullArray.tendsto_iSup_integral_abs_of_bounded_zero_nbhd_countable (hnull : IsNullArray ξ P)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_bdd : ∃ M : ℝ, ∀ x : ℝ, |g x| ≤ M)
    (hg_zero : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| < δ → g x = 0) :
    Tendsto (fun n ↦ ⨆ j : ι n, |∫ ω, g (ξ n j ω) ∂P|) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hg_bdd
  obtain ⟨δ, hδ, hzero⟩ := hg_zero
  let M' : ℝ := max M 0
  let d : ℝ := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  let C : ℝ := M' / d
  have hC : 0 ≤ C := div_nonneg (le_max_right _ _) hd.le
  have hgbound : ∀ x : ℝ, |g x| ≤ C * min |x| 1 := by
    intro x
    by_cases hx : |x| < δ
    · rw [hzero x hx, abs_zero]
      positivity
    · have hx' : δ ≤ |x| := le_of_not_gt hx
      have hd1 : d ≤ min |x| 1 := min_le_min hx' le_rfl
      have hM0 : |g x| ≤ M' := (hM x).trans (le_max_left _ _)
      calc |g x| ≤ M' := hM0
        _ = C * d := by simp [C, div_mul_cancel₀ _ hd.ne']
        _ ≤ C * min |x| 1 := by gcongr
  have hmeasure_bound : ∀ (n : ℕ) (j : ι n),
      |∫ ω, g (ξ n j ω) ∂P| ≤ C * (∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal := by
    intro n j
    let X : Ω → ℝ := ξ n j
    have hX : Measurable X := hnull.measurable n j
    have ha_meas : Measurable fun ω : Ω ↦ |g (X ω)| :=
      continuous_abs.measurable.comp (hg_cont.measurable.comp hX)
    have hmin_meas : Measurable fun ω : Ω ↦ min |X ω| 1 :=
      (continuous_abs.measurable.comp hX).min measurable_const
    have hint_g : Integrable (fun ω : Ω ↦ |g (X ω)|) P :=
      Integrable.of_bound ha_meas.aestronglyMeasurable M' (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (hM (X ω)).trans (le_max_left _ _))
    have hint_min : Integrable (fun ω : Ω ↦ C * min |X ω| 1) P :=
      Integrable.of_bound (hmin_meas.const_mul C).aestronglyMeasurable C
        (Eventually.of_forall fun ω ↦ by
          have hm0 : 0 ≤ min |X ω| 1 := le_min (abs_nonneg _) zero_le_one
          have hm1 : min |X ω| 1 ≤ 1 := min_le_right _ _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC hm0)]
          calc C * min |X ω| 1 ≤ C * 1 := by gcongr
            _ = C := mul_one C)
    have hint_le : |∫ ω, g (X ω) ∂P| ≤ ∫ ω, |g (X ω)| ∂P :=
      abs_integral_le_integral_abs
    have hint_mono : ∫ ω, |g (X ω)| ∂P ≤ ∫ ω, C * min |X ω| 1 ∂P :=
      integral_mono hint_g hint_min (fun ω ↦ hgbound (X ω))
    have hmin_int : ∫ ω, C * min |X ω| 1 ∂P =
        C * (∫⁻ ω, min ‖X ω‖ₑ 1 ∂P).toReal := by
      rw [integral_const_mul]
      congr 1
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun ω ↦ le_min (abs_nonneg _) zero_le_one)
        hmin_meas.aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.enorm_eq_ofReal_abs]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
    calc |∫ ω, g (X ω) ∂P| ≤ ∫ ω, |g (X ω)| ∂P := hint_le
      _ ≤ ∫ ω, C * min |X ω| 1 ∂P := hint_mono
      _ = C * (∫⁻ ω, min ‖X ω‖ₑ 1 ∂P).toReal := hmin_int
  have hS : Tendsto (fun n ↦ (⨆ j : ι n, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ⨆ j : ι n, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P)
        atTop (𝓝 (0 : ℝ≥0∞)) := by
      simpa using hnull.tendsto_iSup_lintegral
    have hcomp := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp h0
    simpa [Function.comp_def] using hcomp
  have hupper : Tendsto (fun n ↦ C * (⨆ j : ι n, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal)
      atTop (𝓝 0) := by
    simpa using hS.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro n
    exact Real.iSup_nonneg fun j ↦ abs_nonneg _
  · intro n
    change (⨆ j : ι n, |∫ ω, g (ξ n j ω) ∂P|) ≤
      C * (⨆ j : ι n, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal
    refine Real.iSup_le (fun j ↦ ?_) (mul_nonneg hC (by positivity))
    let B : ι n → ℝ≥0∞ := fun k ↦ ∫⁻ ω, min ‖ξ n k ω‖ₑ 1 ∂P
    have hB_top : (⨆ k, B k) ≠ ∞ := by
      apply ne_of_lt
      calc (⨆ k, B k) ≤ 1 := by
            refine iSup_le fun k ↦ ?_
            calc B k = ∫⁻ ω, min ‖ξ n k ω‖ₑ 1 ∂P := rfl
              _ ≤ ∫⁻ ω, (1 : ℝ≥0∞) ∂P :=
                  lintegral_mono fun ω ↦ min_le_right _ _
              _ = 1 := by simp
        _ < ∞ := ENNReal.one_lt_top
    have hle : (B j).toReal ≤ (⨆ k, B k).toReal :=
      ENNReal.toReal_mono hB_top (le_iSup B j)
    exact (hmeasure_bound n j).trans (mul_le_mul_of_nonneg_left hle hC)

omit [∀ n, Countable (ι n)] in
/-- Nullness bounds the row-supremum of the absolute integral of any punctured test. -/
lemma IsNullArray.tendsto_iSup_integral_abs_puncturedTest_countable (hnull : IsNullArray ξ P)
    {f : ℝ → ℝ} (hf : IsPuncturedTest f) :
    Tendsto (fun n ↦ ⨆ j : ι n, |∫ ω, f (ξ n j ω) ∂P|) atTop (𝓝 0) :=
  tendsto_iSup_integral_abs_of_bounded_zero_nbhd_countable hnull hf.continuous
    (Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.bounded hf)
    (Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hf)

omit [∀ n, Countable (ι n)] in
/-- Nullness bounds the row-supremum of the integral of a nonnegative punctured test. -/
lemma IsNullArray.tendsto_iSup_integral_puncturedTest_countable (hnull : IsNullArray ξ P)
    {f : ℝ → ℝ} (hf : IsPuncturedTest f) :
    Tendsto (fun n ↦ ⨆ j : ι n, ∫ ω, f (ξ n j ω) ∂P) atTop (𝓝 0) := by
  have habs := tendsto_iSup_integral_abs_puncturedTest_countable hnull hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds habs ?_ ?_
  · intro n
    exact Real.iSup_nonneg fun j ↦
      integral_nonneg (μ := P) (f := fun ω : Ω ↦ f (ξ n j ω)) (fun ω ↦ hf.nonneg (ξ n j ω))
  · intro n
    have hsupabs : 0 ≤ ⨆ j : ι n, |∫ ω, f (ξ n j ω) ∂P| :=
      Real.iSup_nonneg fun j ↦ abs_nonneg _
    refine Real.iSup_le (fun j ↦ ?_) hsupabs
    obtain ⟨M, hM⟩ := Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.bounded hf
    have hbdd : BddAbove (Set.range fun k : ι n ↦ |∫ ω, f (ξ n k ω) ∂P|) := by
      refine ⟨M, ?_⟩
      rintro y ⟨k, rfl⟩
      calc |∫ ω, f (ξ n k ω) ∂P| ≤ ∫ ω, |f (ξ n k ω)| ∂P :=
            norm_integral_le_integral_norm (f := fun ω ↦ f (ξ n k ω))
        _ ≤ ∫ _ : Ω, M ∂P := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const M) (Eventually.of_forall fun ω ↦ hM (ξ n k ω))
        _ = M := by simp
    exact (le_abs_self _).trans (le_ciSup hbdd j)

/-! ### Laplace functional of a Poisson process -/

/-- Convergence of all natural Laplace moments gives convergence in distribution on the compactified
nonnegative half-line. -/
private lemma tendstoInDistribution_ennreal_of_laplace {S : ℕ → Ω → ℝ≥0∞}
    (hS : ∀ n, AEMeasurable (S n) P) {T : Ω₁ → ℝ≥0∞} (hT : AEMeasurable T P₁)
    (hL : ∀ k : ℕ, Tendsto
      (fun n ↦ ∫ ω, ENNReal.expNeg (ENNReal.ofReal (k : ℝ) * S n ω) ∂P) atTop
      (𝓝 (∫ ω, ENNReal.expNeg (ENNReal.ofReal (k : ℝ) * T ω) ∂P₁))) :
    TendstoInDistribution S atTop T (fun _ ↦ P) P₁ := by
  refine ⟨hS, hT, ?_⟩
  let μs : ℕ → ProbabilityMeasure ℝ≥0∞ := fun n ↦ ⟨P.map (S n), inferInstance⟩
  let μ : ProbabilityMeasure ℝ≥0∞ := ⟨P₁.map T, inferInstance⟩
  change Tendsto μs atTop (𝓝 μ)
  apply ENNReal.tendsto_probabilityMeasure_iff_expNeg_pow.mpr
  intro k
  change Tendsto (fun n ↦ ∫ x, ENNReal.expNeg x ^ k ∂P.map (S n)) atTop
    (𝓝 (∫ x, ENNReal.expNeg x ^ k ∂P₁.map T))
  convert hL k using 1
  · funext n
    calc
      (∫ x, ENNReal.expNeg x ^ k ∂P.map (S n)) = ∫ ω, ENNReal.expNeg (S n ω) ^ k ∂P :=
        integral_map (f := fun x : ℝ≥0∞ ↦ ENNReal.expNeg x ^ k) (hS n)
          (ENNReal.expNegBCF.continuous.pow k).aestronglyMeasurable
      _ = ∫ ω, ENNReal.expNeg (ENNReal.ofReal (k : ℝ) * S n ω) ∂P := by
        congr 1
        funext ω
        rw [← ENNReal.expNeg_nat_mul, ENNReal.ofReal_natCast]
  · congr 1
    calc
      (∫ x, ENNReal.expNeg x ^ k ∂P₁.map T) = ∫ ω, ENNReal.expNeg (T ω) ^ k ∂P₁ :=
        integral_map (f := fun x : ℝ≥0∞ ↦ ENNReal.expNeg x ^ k) hT
          (ENNReal.expNegBCF.continuous.pow k).aestronglyMeasurable
      _ = ∫ ω, ENNReal.expNeg (ENNReal.ofReal (k : ℝ) * T ω) ∂P₁ := by
        congr 1
        funext ω
        rw [← ENNReal.expNeg_nat_mul, ENNReal.ofReal_natCast]

omit [∀ n, Countable (ι n)] in
/-- Convergence of the real row sums of Laplace deviations for a punctured test. -/
private lemma laplace_deviation_tendsto (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure) (hA : TendstoPunctured (fun n ↦ Measure.sum fun j ↦ P.map (ξ n j)) atTop ν)
    {f : ℝ → ℝ} (hf : IsPuncturedTest f) (k : ℕ) :
    let ζ : (n : ℕ) → ι n → Ω → ℝ≥0 := fun n j ω ↦ (ENNReal.ofReal (f (ξ n j ω))).toNNReal
    let g : ℝ → ℝ := fun x ↦ 1 - Real.exp (-(k : ℝ) * f x)
    (∀ᶠ n in atTop, Summable fun j ↦ 1 - ∫ ω, Real.exp (-(k : ℝ) * ζ n j ω) ∂P) ∧
      Tendsto (fun n ↦ ∑' j, (1 - ∫ ω, Real.exp (-(k : ℝ) * ζ n j ω) ∂P)) atTop
        (𝓝 (∫ x, g x ∂ν)) := by
  let ζ : (n : ℕ) → ι n → Ω → ℝ≥0 := fun n j ω ↦ (ENNReal.ofReal (f (ξ n j ω))).toNNReal
  let g : ℝ → ℝ := fun x ↦ 1 - Real.exp (-(k : ℝ) * f x)
  have hζ : ∀ n j, Measurable (ζ n j) := by
    intro n j
    exact ENNReal.measurable_toNNReal.comp (ENNReal.measurable_ofReal.comp
      (hf.continuous.measurable.comp (hnull.measurable n j)))
  have hg : IsPuncturedTest g := by
    have h := isPuncturedTest_comp_mul hf (k : ℝ)
      (φ := fun y : ℝ ↦ max (1 - Real.exp (-y)) 0) (by fun_prop) (by simp)
      (fun y ↦ le_max_right _ _)
    simpa only [g, neg_mul, max_eq_left (Kallenberg.Internal.LimitTheorems.Lind.one_sub_exp_neg_nonneg
      (mul_nonneg (Nat.cast_nonneg k) (hf.nonneg _)))] using h
  have hgi : Integrable g ν := Kallenberg.Internal.InfinitelyDivisible.integrable_of_puncturedTest_of_levy hν hg
  have hdev : ∀ n j, ENNReal.ofReal (1 - ∫ ω, Real.exp (-(k : ℝ) * ζ n j ω) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (g (ξ n j ω)) ∂P := by
    intro n j
    have h := Kallenberg.Internal.LimitTheorems.Lind.ofReal_one_sub_laplace_eq (P := P) (u := (k : ℝ))
      (hζ n j) (Nat.cast_nonneg k)
    convert h using 1
    congr 1
    funext ω
    have hcoe : ((ENNReal.ofReal (f (ξ n j ω))).toNNReal : ℝ) = f (ξ n j ω) := by
      exact ENNReal.toReal_ofReal (hf.nonneg _)
    simp [g, ζ, hcoe]
  have hrow : ∀ n, ∫⁻ x, ENNReal.ofReal (g x) ∂(Measure.sum fun j ↦ P.map (ξ n j)) =
      ∑' j, ENNReal.ofReal (1 - ∫ ω, Real.exp (-(k : ℝ) * ζ n j ω) ∂P) := by
    intro n
    change (∫⁻ x, ENNReal.ofReal (1 - Real.exp (-(k : ℝ) * f x)) ∂(Measure.sum fun j ↦ P.map (ξ n j))) = _
    have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-(k : ℝ) * f x))) :=
      ENNReal.measurable_ofReal.comp hg.continuous.measurable
    rw [lintegral_row_sum hnull hmeas n]
    congr 1
    funext j
    exact (hdev n j).symm
  have hA' : Tendsto (fun n ↦ ∑' j, ENNReal.ofReal (1 - ∫ ω, Real.exp (-(k : ℝ) * ζ n j ω) ∂P))
      atTop (𝓝 (ENNReal.ofReal (∫ x, g x ∂ν))) := by
    change Tendsto (fun n ↦ ∑' j, ENNReal.ofReal (1 - ∫ ω, Real.exp (-(k : ℝ) * ζ n j ω) ∂P)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, 1 - Real.exp (-(k : ℝ) * f x) ∂ν)))
    rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg.nonneg)]
    refine (hA g hg).congr' (Eventually.of_forall fun n ↦ ?_)
    exact hrow n
  have hsum : ∀ᶠ n in atTop, Summable fun j ↦ 1 - ∫ ω, Real.exp (-(k : ℝ) * ζ n j ω) ∂P := by
    have hev := hA'.eventually (Iio_mem_nhds (ENNReal.lt_add_right (b := 1)
      (by simp : ENNReal.ofReal (∫ x, g x ∂ν) ≠ ∞) (by simp)))
    filter_upwards [hev] with n hn
    have hne : (∑' j, ENNReal.ofReal (1 - ∫ ω, Real.exp (-(k : ℝ) * ζ n j ω) ∂P)) ≠ ∞ := by
      intro htop
      rw [htop] at hn
      exact (not_lt_of_ge le_top) hn
    exact (ENNReal.summable_toReal hne).congr fun j ↦ by
      rw [ENNReal.toReal_ofReal]
      exact Kallenberg.Internal.LimitTheorems.Lind.one_sub_laplace_nonneg hζ (by positivity) n j
  refine ⟨hsum, ?_⟩
  have hreal := tendsto_toReal_of_tail hA' (by simp)
  simpa only [g, ENNReal.toReal_ofReal (integral_nonneg hg.nonneg)] using
    hreal.congr' (hsum.mono fun n hn ↦ by
      simpa only [ENNReal.toReal_ofReal (tsum_nonneg fun j ↦
        Kallenberg.Internal.LimitTheorems.Lind.one_sub_laplace_nonneg hζ (Nat.cast_nonneg k) n j)] using
        congrArg ENNReal.toReal (ENNReal.ofReal_tsum_of_nonneg (fun j ↦
          Kallenberg.Internal.LimitTheorems.Lind.one_sub_laplace_nonneg hζ (Nat.cast_nonneg k) n j) hn).symm)

/-- Laplace functional of the Poisson integral of a punctured test at a natural parameter. -/
private lemma poisson_laplace_puncturedTest {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁) {f : ℝ → ℝ}
    (hf : IsPuncturedTest f) (k : ℕ) :
    let g : ℝ → ℝ := fun x ↦ 1 - Real.exp (-(k : ℝ) * f x)
    ∫ ω, ENNReal.expNeg (ENNReal.ofReal (k : ℝ) * ENNReal.ofReal (∫ x, f x ∂η ω)) ∂P₁ =
      Real.exp (-∫ x, g x ∂ν) := by
  let A : Set ℝ := {x | f x ≠ 0}
  let g : ℝ → ℝ := fun x ↦ 1 - Real.exp (-(k : ℝ) * f x)
  have hAmeas : MeasurableSet A := (hf.continuous.measurable (measurableSet_singleton 0)).compl
  obtain ⟨δ, hδ, hzero⟩ :=
    Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hf
  have hνA : ν A ≠ ∞ := by
    have hsub : A ⊆ {x : ℝ | δ ≤ |x|} := by
      intro x hx
      by_contra hx'
      have hx'' : |x| < δ := lt_of_not_ge hx'
      exact hx (hzero x hx'')
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub)
      (Kallenberg.Internal.InfinitelyDivisible.isLevyMeasure_measure_norm_ge_lt_top hν hδ))
  obtain ⟨M, hM⟩ := Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.bounded hf
  have hformula := Kallenberg.Internal.InfinitelyDivisible.integral_exp_neg_poisson_bounded hη hAmeas hνA
    (f := fun x ↦ (k : ℝ) * f x) (measurable_const.mul hf.continuous.measurable) (fun x ↦ mul_nonneg (by positivity) (hf.nonneg x))
    ⟨k * M, fun x ↦ by
      have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      calc (k : ℝ) * f x ≤ (k : ℝ) * |f x| := by
            apply mul_le_mul_of_nonneg_left (by simp [abs_of_nonneg (hf.nonneg x)]) hk0
        _ ≤ (k : ℝ) * M := by gcongr; exact hM x⟩
  have hleft : ∀ ω, ∫ x in A, (k : ℝ) * f x ∂η ω = (k : ℝ) * ∫ x, f x ∂η ω := by
    intro ω
    rw [← integral_const_mul]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      have hfx : f x = 0 := by simpa [A] using hx
      simp [hfx])
  have hright : ∫ x in A, g x ∂ν = ∫ x, g x ∂ν := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      have hfx : f x = 0 := by simpa [A] using hx
      simp [g, hfx])
  have hpoint : ∀ ω, ENNReal.expNeg (ENNReal.ofReal (k : ℝ) * ENNReal.ofReal (∫ x, f x ∂η ω)) =
      Real.exp (-(k : ℝ) * ∫ x, f x ∂η ω) := by
    intro ω
    have hnonneg : 0 ≤ ∫ x, f x ∂η ω := integral_nonneg (fun x ↦ hf.nonneg x)
    rw [← Real.coe_toNNReal _ hnonneg, ENNReal.ofReal_coe_nnreal,
      Kallenberg.Internal.LimitTheorems.Lind.expNeg_ofReal_mul_coe (Nat.cast_nonneg k)]
  simp_rw [hpoint]
  dsimp only [g] at hright
  simp only [← neg_mul] at hformula
  rw [hright] at hformula
  simpa only [g, ← neg_mul, hleft] using hformula

/-- Vague convergence gives convergence in distribution of countable row sums of every punctured
test. -/
lemma tendstoPunctured_implies_dist_countable (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure) {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁)
    (hA : TendstoPunctured (fun n ↦ Measure.sum fun j ↦ P.map (ξ n j)) atTop ν)
    {f : ℝ → ℝ} (hf : IsPuncturedTest f) :
    TendstoInDistribution
      (fun n ω ↦ ((∑' j, ENNReal.ofReal (f (ξ n j ω)) : ℝ≥0∞) : EReal)) atTop
      (fun ω ↦ ((∫ x, f x ∂η ω : ℝ) : EReal)) (fun _ ↦ P) P₁ := by
  let ζ : (n : ℕ) → ι n → Ω → ℝ≥0 := fun n j ω ↦ (ENNReal.ofReal (f (ξ n j ω))).toNNReal
  let T : Ω₁ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (∫ x, f x ∂η ω)
  have hζ : ∀ n j, Measurable (ζ n j) := by
    intro n j
    exact ENNReal.measurable_toNNReal.comp (ENNReal.measurable_ofReal.comp
      (hf.continuous.measurable.comp (hnull.measurable n j)))
  have hS : ∀ n, AEMeasurable (fun ω ↦ ∑' j, (ζ n j ω : ℝ≥0∞)) P := by
    intro n
    exact (Measurable.tsum fun j ↦ (hζ n j).coe_nnreal_ennreal).aemeasurable
  have hT : AEMeasurable T P₁ := by
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (Kallenberg.Internal.InfinitelyDivisible.aemeasurable_integral_poisson_of_puncturedTest hη hν hf)
  have hnullLap : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖(ζ n j ω : ℝ)‖ₑ 1 ∂P) atTop (𝓝 0) := by
    have h := IsNullArray.tendsto_iSup_integral_puncturedTest_countable hnull hf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal h) (fun n ↦ bot_le) (fun n ↦ ?_)
    refine iSup_le fun j ↦ (lintegral_mono fun ω ↦ min_le_left _ _).trans ?_
    obtain ⟨M, hM⟩ := Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.bounded hf
    have hbdd : BddAbove (Set.range fun k : ι n ↦ ∫ ω, f (ξ n k ω) ∂P) := by
      refine ⟨M, ?_⟩
      rintro y ⟨k, rfl⟩
      calc ∫ ω, f (ξ n k ω) ∂P ≤ ∫ ω, |f (ξ n k ω)| ∂P := by
            apply integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ hf.nonneg _)
              (by
                refine Integrable.of_bound
                  (continuous_abs.measurable.comp
                    (hf.continuous.measurable.comp (hnull.measurable n k))).aestronglyMeasurable M
                  (Eventually.of_forall fun ω ↦ ?_)
                rw [Real.norm_eq_abs, abs_abs]
                exact hM _) (Eventually.of_forall fun ω ↦ le_abs_self _)
        _ ≤ ∫ _ : Ω, M ∂P := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const M) (Eventually.of_forall fun ω ↦ hM (ξ n k ω))
        _ = M := by simp
    have hint : Integrable (fun ω ↦ f (ξ n j ω)) P := by
      refine Integrable.of_bound
        (hf.continuous.measurable.comp (hnull.measurable n j)).aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact hM _
    have heq : (∫⁻ ω, ‖(ζ n j ω : ℝ)‖ₑ ∂P) =
        ENNReal.ofReal (∫ ω, f (ξ n j ω) ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω ↦ hf.nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      simp [ζ, Real.enorm_eq_ofReal_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd j)
  have hind : ∀ n, iIndepFun (fun j ω ↦ (ζ n j ω : ℝ)) P := by
    intro n
    simp only [ζ] at *
    have h := (hnull.iIndepFun_row n).comp
      (fun _ : ι n ↦ fun x : ℝ ↦ (ENNReal.ofReal (f x)).toReal) (fun _ ↦ by
      exact ENNReal.measurable_toReal.comp (ENNReal.measurable_ofReal.comp hf.continuous.measurable))
    simpa only [Function.comp_def, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_ofReal (hf.nonneg _)] using h
  have hL : ∀ k : ℕ, Tendsto
      (fun n ↦ ∫ ω, ENNReal.expNeg (ENNReal.ofReal (k : ℝ) * ∑' j, (ζ n j ω : ℝ≥0∞)) ∂P) atTop
      (𝓝 (∫ ω, ENNReal.expNeg (ENNReal.ofReal (k : ℝ) * T ω) ∂P₁)) := by
    intro k
    obtain ⟨hsum, hTsum⟩ := laplace_deviation_tendsto hnull hν hA hf k
    have hsmall := Kallenberg.Internal.LimitTheorems.Lind.eventually_one_sub_laplace_le hζ hnullLap
      (Nat.cast_nonneg k)
    have hlap := Kallenberg.Internal.LimitTheorems.Lind.tendsto_laplace_of_tendsto_tsum hζ hind
      (Nat.cast_nonneg k) hsmall hsum hTsum
    rw [poisson_laplace_puncturedTest hν hη hf k]
    exact hlap
  have hTD := tendstoInDistribution_ennreal_of_laplace hS hT hL
  have hTD' := hTD.continuous_comp continuous_coe_ennreal_ereal
  refine hTD'.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · simp [ζ, ENNReal.coe_toNNReal]
  · have hnonneg : 0 ≤ ∫ x, f x ∂η ω := integral_nonneg (fun x ↦ hf.nonneg x)
    simp [T, EReal.coe_ennreal_ofReal, max_eq_left hnonneg]

/-- Convergence in distribution of the countable row sums of every punctured test implies vague
convergence of the row laws off `0`. -/
private lemma dist_implies_tendstoPunctured_countable (hnull : IsNullArray ξ P) {ν : Measure ℝ}
    (hν : ν.IsLevyMeasure) {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁)
    (hB : ∀ f : ℝ → ℝ, IsPuncturedTest f →
      TendstoInDistribution
        (fun n ω ↦ ((∑' j, ENNReal.ofReal (f (ξ n j ω)) : ℝ≥0∞) : EReal)) atTop
        (fun ω ↦ ((∫ x, f x ∂η ω : ℝ) : EReal)) (fun _ ↦ P) P₁) :
    TendstoPunctured (fun n ↦ Measure.sum fun j ↦ P.map (ξ n j)) atTop ν := by
  classical
  intro g hg
  obtain ⟨M0, hM0⟩ := Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.bounded hg
  let M : ℝ := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hg_le : ∀ x : ℝ, g x ≤ M := fun x ↦
    (le_abs_self (g x)).trans ((hM0 x).trans (le_max_left _ _))
  let ε : ℝ := 1 / (M + 1)
  have hε : 0 < ε := one_div_pos.mpr (by linarith)
  have hεM : ε * M < 1 := by
    have hpos : 0 < M + 1 := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hpos]
    linarith
  have h1pos : ∀ x : ℝ, 0 < 1 - ε * g x := by
    intro x
    have h1 : ε * g x ≤ ε * M := mul_le_mul_of_nonneg_left (hg_le x) hε.le
    linarith
  let h : ℝ → ℝ := fun x ↦ -Real.log (1 - ε * g x)
  have hh_nonneg : ∀ x : ℝ, 0 ≤ h x := by
    intro x
    have hle1 : 1 - ε * g x ≤ 1 := by
      have h1 : 0 ≤ ε * g x := mul_nonneg hε.le (hg.nonneg x)
      linarith
    have hlog : Real.log (1 - ε * g x) ≤ 0 :=
      Real.log_nonpos (h1pos x).le hle1
    dsimp [h]
    linarith
  have hh_zero : ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| < δ → h x = 0 := by
    obtain ⟨δ, hδ, hzero⟩ :=
      Kallenberg.Internal.InfinitelyDivisible.IsPuncturedTest.exists_pos_forall_abs_lt_eq_zero hg
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    simp [h, hzero x hx]
  have hh_cont : Continuous h := by
    have h1 : Continuous fun x : ℝ ↦ 1 - ε * g x :=
      continuous_const.sub (continuous_const.mul hg.continuous)
    exact (h1.log (fun x ↦ (h1pos x).ne')).neg
  have hh_tend : ∃ l : ℝ, Tendsto h (cocompact ℝ) (𝓝 l) := by
    obtain ⟨l, hl⟩ := hg.tendsto_cocompact
    have hl_le : l ≤ M := by
      refine le_of_tendsto_of_tendsto hl tendsto_const_nhds ?_
      exact Eventually.of_forall hg_le
    have hl_pos : 0 < 1 - ε * l := by
      have h1 : ε * l ≤ ε * M := mul_le_mul_of_nonneg_left hl_le hε.le
      linarith
    have hcont1 : Continuous fun y : ℝ ↦ 1 - ε * y :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hcomp : Tendsto (fun x : ℝ ↦ 1 - ε * g x) (cocompact ℝ) (𝓝 (1 - ε * l)) :=
      (hcont1.tendsto l).comp hl
    have hlog : Tendsto (fun x : ℝ ↦ Real.log (1 - ε * g x)) (cocompact ℝ)
        (𝓝 (Real.log (1 - ε * l))) :=
      (Real.continuousAt_log hl_pos.ne').tendsto.comp hcomp
    refine ⟨-Real.log (1 - ε * l), ?_⟩
    simpa [h] using hlog.neg
  have hh_test : IsPuncturedTest h :=
    { continuous := hh_cont
      nonneg := hh_nonneg
      eventually_eq_zero := by
        obtain ⟨δ, hδ, hzero⟩ := hh_zero
        rw [Metric.eventually_nhds_iff]
        exact ⟨δ, hδ, fun x hx ↦ by
          rw [Real.dist_eq, sub_zero] at hx
          exact hzero x hx⟩
      tendsto_cocompact := hh_tend }
  let ζ : (n : ℕ) → ι n → Ω → ℝ≥0 := fun n j ω ↦ (ENNReal.ofReal (h (ξ n j ω))).toNNReal
  let E : (n : ℕ) → ι n → ℝ := fun n j ↦ ∫ ω, g (ξ n j ω) ∂P
  have hmeas_g : ∀ n j, Measurable fun ω : Ω ↦ g (ξ n j ω) := fun n j ↦
    hg.continuous.measurable.comp (hnull.measurable n j)
  have hint_g : ∀ n j, Integrable (fun ω : Ω ↦ g (ξ n j ω)) P := by
    intro n j
    refine Integrable.of_bound (hmeas_g n j).aestronglyMeasurable M (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]
    exact hg_le _
  have hE_nonneg : ∀ n j, 0 ≤ E n j := fun n j ↦
    integral_nonneg fun ω ↦ hg.nonneg (ξ n j ω)
  have hE_le : ∀ n j, E n j ≤ M := by
    intro n j
    calc E n j = ∫ ω, g (ξ n j ω) ∂P := rfl
      _ ≤ ∫ _ : Ω, M ∂P := integral_mono (hint_g n j) (integrable_const M) (fun ω ↦ hg_le _)
      _ = M := by simp
  have hζ_coe : ∀ n j ω, (ζ n j ω : ℝ≥0∞) = ENNReal.ofReal (h (ξ n j ω)) := by
    intro n j ω
    exact ENNReal.coe_toNNReal ENNReal.ofReal_ne_top
  let S : (n : ℕ) → Ω → ℝ≥0∞ := fun n ω ↦ ∑' j, (ζ n j ω : ℝ≥0∞)
  let T : Ω₁ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (∫ x, h x ∂η ω)
  have hdist := hB h hh_test
  have hdistENN := hdist.continuous_comp EReal.continuous_toENNReal
  have hdistS : TendstoInDistribution S atTop T (fun _ ↦ P) P₁ := by
    refine hdistENN.congr (fun _ ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · simp only [Function.comp_def, S, hζ_coe, EReal.toENNReal_coe]
    · simp only [Function.comp_def, T, EReal.real_coe_toENNReal]
  have hconv : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (S n ω) ∂P) atTop
      (𝓝 (∫ ω, ENNReal.expNeg (T ω) ∂P₁)) := by
    have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hdistS.forall_aemeasurable hdistS.aemeasurable_limit).mp hdistS ENNReal.expNegBCF
    exact h
  have hRHS : ∫ ω, ENNReal.expNeg (T ω) ∂P₁ = Real.exp (-(ε * ∫ x, g x ∂ν)) := by
    have hlap := poisson_laplace_puncturedTest hν hη hh_test 1
    dsimp only at hlap
    have hpt : ∀ x : ℝ, 1 - Real.exp (-(((1 : ℕ) : ℝ)) * h x) = ε * g x := by
      intro x
      have harg : -(((1 : ℕ) : ℝ)) * h x = Real.log (1 - ε * g x) := by
        dsimp [h]
        push_cast
        ring
      rw [harg, Real.exp_log (h1pos x)]
      ring
    have hint_eq : ∫ x, (1 - Real.exp (-(((1 : ℕ) : ℝ)) * h x)) ∂ν =
        ε * ∫ x, g x ∂ν := by
      simp_rw [hpt]
      rw [integral_const_mul]
    rw [hint_eq] at hlap
    have hleft : ∫ ω, ENNReal.expNeg (ENNReal.ofReal (((1 : ℕ) : ℝ)) *
        ENNReal.ofReal (∫ x, h x ∂η ω)) ∂P₁ = ∫ ω, ENNReal.expNeg (T ω) ∂P₁ := by
      congr 1
      funext ω
      simp [T]
    rw [hleft] at hlap
    exact hlap
  have hΛ : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (ENNReal.ofReal (1 : ℝ) *
      ∑' j, (ζ n j ω : ℝ≥0∞)) ∂P) atTop
      (𝓝 (Real.exp (-(ε * ∫ x, g x ∂ν)))) := by
    rw [← hRHS]
    refine hconv.congr' (Eventually.of_forall fun n ↦ ?_)
    simp [S]
  have hterm_int : ∀ (n : ℕ) (j : ι n),
      ∫ ω, Real.exp (-(1 : ℝ) * (ζ n j ω : ℝ)) ∂P = 1 - ε * E n j := by
    intro n j
    have hpt : ∀ ω : Ω, Real.exp (-(1 : ℝ) * (ζ n j ω : ℝ)) =
        1 - ε * g (ξ n j ω) := by
      intro ω
      have hζ_real : (ζ n j ω : ℝ) = h (ξ n j ω) := by
        rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal (hh_nonneg _)]
      rw [hζ_real]
      have harg : -(1 : ℝ) * h (ξ n j ω) = Real.log (1 - ε * g (ξ n j ω)) := by
        dsimp [h]
        ring
      rw [harg, Real.exp_log (h1pos _)]
    calc ∫ ω, Real.exp (-(1 : ℝ) * (ζ n j ω : ℝ)) ∂P
        = ∫ ω, (1 - ε * g (ξ n j ω)) ∂P :=
            integral_congr_ae (Eventually.of_forall hpt)
      _ = 1 - ε * E n j := by
            rw [integral_sub (integrable_const (1 : ℝ)) ((hint_g n j).const_mul ε),
              integral_const_mul, integral_const]
            simp [E]
  have hterm : ∀ (n : ℕ) (j : ι n),
      1 - ∫ ω, Real.exp (-(1 : ℝ) * (ζ n j ω : ℝ)) ∂P = ε * E n j := by
    intro n j
    rw [hterm_int n j]
    ring
  have hsupE : Tendsto (fun n ↦ ⨆ j : ι n, E n j) atTop (𝓝 0) :=
    IsNullArray.tendsto_iSup_integral_puncturedTest_countable hnull hg
  have hsupε : Tendsto (fun n ↦ ε * ⨆ j : ι n, E n j) atTop (𝓝 0) := by
    simpa using hsupE.const_mul ε
  have hsmall : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j : ι n,
      1 - ∫ ω, Real.exp (-(1 : ℝ) * (ζ n j ω : ℝ)) ∂P ≤ δ := by
    intro δ hδ
    filter_upwards [hsupε.eventually_lt_const hδ] with n hn j
    have hbdd : BddAbove (Set.range fun k : ι n ↦ E n k) := by
      refine ⟨M, ?_⟩
      rintro y ⟨k, rfl⟩
      exact hE_le n k
    rw [hterm n j]
    exact le_of_lt (calc ε * E n j ≤ ε * ⨆ k : ι n, E n k :=
          mul_le_mul_of_nonneg_left (le_ciSup hbdd j) hε.le
      _ < δ := hn)
  have hζ : ∀ n j, Measurable (ζ n j) := by
    intro n j
    exact ENNReal.measurable_toNNReal.comp (ENNReal.measurable_ofReal.comp
      (hh_cont.measurable.comp (hnull.measurable n j)))
  have hind : ∀ n, iIndepFun (fun j ω ↦ (ζ n j ω : ℝ)) P := by
    intro n
    have hcomp := (hnull.iIndepFun_row n).comp
      (fun _ : ι n ↦ fun x : ℝ ↦ (ENNReal.ofReal (h x)).toReal) (fun _ ↦ by
      exact ENNReal.measurable_toReal.comp (ENNReal.measurable_ofReal.comp hh_cont.measurable))
    simpa only [Function.comp_def, ζ, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_ofReal (hh_nonneg _)] using hcomp
  have hsum_and_tendsto := Kallenberg.Internal.LimitTheorems.Lind.tendsto_tsum_one_sub_laplace
    (ξ := ζ) hζ hind (u := 1) zero_le_one hsmall (Real.exp_pos _) hΛ
  have hE_sum : ∀ᶠ n in atTop, Summable fun j : ι n ↦ E n j := by
    filter_upwards [hsum_and_tendsto.1] with n hn
    have hsum_eq : (fun j : ι n ↦ 1 - ∫ ω, Real.exp (-(1 : ℝ) * (ζ n j ω : ℝ)) ∂P) =
        fun j : ι n ↦ ε * E n j := funext fun j ↦ hterm n j
    rw [hsum_eq] at hn
    exact (summable_mul_left_iff hε.ne').mp hn
  have hlog : -Real.log (Real.exp (-(ε * ∫ x, g x ∂ν))) = ε * ∫ x, g x ∂ν := by
    rw [Real.log_exp]
    ring
  have hT' : Tendsto (fun n ↦ ∑' j : ι n, ε * E n j) atTop
      (𝓝 (ε * ∫ x, g x ∂ν)) := by
    have hT := hsum_and_tendsto.2
    rw [hlog] at hT
    refine hT.congr' (hsum_and_tendsto.1.mono fun n hn ↦ ?_)
    exact tsum_congr fun j ↦ hterm n j
  have hsumE : Tendsto (fun n ↦ ∑' j : ι n, E n j) atTop (𝓝 (∫ x, g x ∂ν)) := by
    have hT'' := hT'.div_const ε
    have hright : (ε * ∫ x, g x ∂ν) / ε = ∫ x, g x ∂ν :=
      mul_div_cancel_left₀ _ hε.ne'
    rw [hright] at hT''
    refine hT''.congr' (hE_sum.mono fun n hn ↦ ?_)
    rw [← tsum_div_const]
    exact tsum_congr fun j ↦ mul_div_cancel_left₀ (E n j) hε.ne'
  have hrow_int (n : ℕ) : ∫⁻ x, ENNReal.ofReal (g x) ∂(Measure.sum fun j ↦ P.map (ξ n j)) =
      ∑' j : ι n, ENNReal.ofReal (E n j) := by
    have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (g x) :=
      ENNReal.measurable_ofReal.comp hg.continuous.measurable
    rw [lintegral_row_sum hnull hmeas n]
    refine tsum_congr fun j ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_g n j)
      (Eventually.of_forall fun ω ↦ hg.nonneg (ξ n j ω))]
  have hlim_int : ∫⁻ x, ENNReal.ofReal (g x) ∂ν = ENNReal.ofReal (∫ x, g x ∂ν) := by
    have hgi : Integrable g ν := Kallenberg.Internal.InfinitelyDivisible.integrable_of_puncturedTest_of_levy hν hg
    exact (ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg.nonneg)).symm
  have hsumE_enn : Tendsto (fun n ↦ ∑' j : ι n, ENNReal.ofReal (E n j)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, g x ∂ν))) := by
    have hof := ENNReal.tendsto_ofReal hsumE
    refine hof.congr' ?_
    filter_upwards [hE_sum] with n hn
    exact ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hE_nonneg n j) hn
  rw [hlim_int]
  refine hsumE_enn.congr' (Eventually.of_forall fun n ↦ ?_)
  exact (hrow_int n).symm

/-- [kallenberg2021], Theorem 7.15 for countable rows: for a null array of random variables, a
Lévy measure `ν` and a Poisson process `η` of intensity `ν`, the following are equivalent: vague
convergence of `∑_j L(ξ_{nj})` to `ν` off `0`; convergence in distribution of the row sums of
every nonnegative punctured test to the integrals against `η`; convergence in distribution of
both row extremes to those of `η`. -/
theorem countable_sums_and_extremes_tfae (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, 0 ≤ ξ n j ω) {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {η : Ω₁ → Measure ℝ} (hη : IsPoissonProcess η ν P₁) :
    [TendstoPunctured (fun n ↦ Measure.sum fun j ↦ P.map (ξ n j)) atTop ν,
      ∀ f : ℝ → ℝ, IsPuncturedTest f →
        TendstoInDistribution
          (fun n ω ↦ ((∑' j, ENNReal.ofReal (f (ξ n j ω)) : ℝ≥0∞) : EReal)) atTop
          (fun ω ↦ ((∫ x, f x ∂η ω : ℝ) : EReal)) (fun _ ↦ P) P₁,
      TendstoInDistribution (fun n ω ↦ extSup fun j ↦ ξ n j ω) atTop
          (fun ω ↦ ((sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {x}} : ℝ) : EReal)) (fun _ ↦ P) P₁ ∧
        TendstoInDistribution (fun n ω ↦ extSup fun j ↦ -ξ n j ω) atTop
          (fun ω ↦ ((sSup {x : ℝ | 0 ≤ x ∧ 0 < η ω {-x}} : ℝ) : EReal)) (fun _ ↦ P) P₁].TFAE := by
  tfae_have 1 → 2 := fun hA f hf ↦ tendstoPunctured_implies_dist_countable hnull hν hη hA hf
  tfae_have 2 → 1 := dist_implies_tendstoPunctured_countable hnull hν hη
  tfae_have 1 → 3 := fun hA ↦ by
    have hT := tailCondition_of_tendstoPunctured hnull hpos hν hA
    exact ⟨tendstoInDistribution_extSup_of_tail hnull hpos hν hη hT.2,
      tendstoInDistribution_extSup_neg_of_tail hnull hpos hν hη hT⟩
  tfae_have 3 → 1 := by
    rintro ⟨hmax, hnegmax⟩
    have hT := tailCondition_of_extremes hnull hpos hν hη hmax hnegmax
    have hneg : ∀ t : ℝ, 0 < t → ν {-t} = 0 →
        Tendsto (fun n ↦ ∑' j : ι n, P {ω : Ω | ξ n j ω < -t}) atTop
          (𝓝 (ν (Set.Iio (-t)))) := by
      intro t ht _
      have hν0 : ν (Set.Iio (-t)) = 0 := by
        refine le_antisymm ?_ zero_le
        calc ν (Set.Iio (-t)) ≤ ν (Set.Iio 0) :=
              measure_mono (fun x hx ↦ lt_trans hx (neg_lt_zero.mpr ht))
          _ = 0 := hT.1
      rw [hν0]
      refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' (Eventually.of_forall fun n ↦ ?_)
      symm
      rw [ENNReal.tsum_eq_zero]
      intro j
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hpos n j] with ω hω hlt
      exact (not_lt_of_ge (le_trans (neg_nonpos.mpr ht.le) hω)) hlt
    exact tail_implies_tendstoPunctured hnull hpos hν hT.2 hneg
  tfae_finish

end Kallenberg.Internal.InfinitelyDivisible.Countable
