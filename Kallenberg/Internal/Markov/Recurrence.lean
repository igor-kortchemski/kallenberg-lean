/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.Definitions
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.Markov.PathKernel
public import Kallenberg.Internal.Markov.StrongMarkov
public import Kallenberg.Internal.Markov.Visits

/-! # Auxiliary results ([kallenberg2021], 11.16, 11.17)

Lemmas for the proofs of the statements of `Kallenberg.Markov.Recurrence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.Markov

/-! ### Visits: finiteness, measurability, two sums -/

section Visits

variable {S : Type*}

/-- There is a visit after time `0` iff the hitting time is finite. -/
theorem occupation_pos_iff (y : S) (w : ℕ → S) : 0 < occupation y w ↔ hitTime y w < ⊤ := by
  rw [← (hitTimeIter_succ y 0 w).2.2, ← le_occupation_iff, Nat.cast_one, Order.one_le_iff_pos]

/-- The hitting time is finite iff there is a visit at some time `n ≥ 1`. -/
theorem hitTime_lt_top_iff (y : S) (w : ℕ → S) : hitTime y w < ⊤ ↔ ∃ n, 1 ≤ n ∧ w n = y := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne
    exact ⟨n, ((hitTime_eq_coe_iff y w n).1 hn.symm).1, ((hitTime_eq_coe_iff y w n).1 hn.symm).2.1⟩
  · rintro ⟨n, h1, hn⟩
    exact ((hitTime_le_coe_iff y w n).2 ⟨n, h1, le_rfl, hn⟩).trans_lt (ENat.natCast_lt_top n)

/-- An extended natural number `m` is the number of the `k ≥ 1` with `k ≤ m`. -/
private theorem coe_eq_tsum_le (m : ℕ∞) :
    (m : ℝ≥0∞) = ∑' k : ℕ, {k : ℕ | ((k + 1 : ℕ) : ℕ∞) ≤ m}.indicator 1 k := by
  rcases eq_or_ne m ⊤ with rfl | hm
  · simp
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 hm
    rw [tsum_eq_sum (s := Finset.range n)]
    · rw [Finset.sum_congr rfl (g := fun _ ↦ 1)]
      · simp
      · intro k hk
        refine Set.indicator_of_mem ?_ _
        have := Finset.mem_range.1 hk
        exact show ((k + 1 : ℕ) : ℕ∞) ≤ n from Nat.cast_le.2 (by omega)
    · intro k hk
      refine Set.indicator_of_notMem (fun h ↦ hk (Finset.mem_range.2 ?_)) _
      have h' : ((k + 1 : ℕ) : ℕ∞) ≤ n := h
      have := Nat.cast_le.1 h'
      omega

/-- The occupation time is the sum over `n ≥ 1` of the indicators of the visits, in `[0, ∞]`. -/
private theorem coe_occupation_eq_tsum (y : S) (w : ℕ → S) :
    (occupation y w : ℝ≥0∞) = ∑' n : ℕ, {w : ℕ → S | w (n + 1) = y}.indicator 1 w := by
  have hinj : occupation y w = {n : ℕ | w (n + 1) = y}.encard := by
    rw [← (Nat.succ_injective).encard_image, occupation]
    congr 1
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨j - 1, by rwa [Nat.sub_add_cancel h1], by omega⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨by omega, hn⟩
  rw [hinj, ← Measure.count_apply (MeasurableSet.of_discrete),
    ← lintegral_indicator_one (MeasurableSet.of_discrete), lintegral_count]
  rfl

variable [MeasurableSpace S]

/-- An optional time is finite on a measurable event. -/
private theorem measurableSet_lt_top {τ : (ℕ → S) → ℕ∞}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ) :
    MeasurableSet {w | τ w < ⊤} := by
  have h : {w | τ w < ⊤} = ⋃ n : ℕ, {w | τ w ≤ (n : ℕ∞)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hw
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hw.ne
      exact ⟨n, hn.ge⟩
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (ENat.natCast_lt_top n)
  rw [h]
  exact MeasurableSet.iUnion fun n ↦ Filtration.piLE.le n _ (hτ n)

/-- The event of a visit at a given time is measurable. -/
private theorem measurableSet_visit {y : S} (hy : MeasurableSet {y}) (n : ℕ) :
    MeasurableSet {w : ℕ → S | w n = y} :=
  have h : Measurable fun w : ℕ → S ↦ w n := measurable_pi_apply n
  h hy

/-- The occupation time, with values in `[0, ∞]`, is measurable. -/
theorem measurable_coe_occupation {y : S} (hy : MeasurableSet {y}) :
    Measurable fun w : ℕ → S ↦ (occupation y w : ℝ≥0∞) := by
  simp only [coe_occupation_eq_tsum]
  exact Measurable.tsum fun n ↦ measurable_one.indicator (measurableSet_visit hy (n + 1))

end Visits

/-! ### 11.16 and 11.17 -/

section States

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]

/-- If the path is in the state `y` at a finite optional time `τ`, then
`P_x(τ < ∞, θ_τ X ∈ A) = P_x(τ < ∞) P_y(A)`, by the strong Markov property. -/
private theorem measure_shiftPath_mem (x : S) {y : S} {τ : (ℕ → S) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ) {σ : (ℕ → S) → ℕ}
    (hσ : ∀ w, τ w ≠ ⊤ → τ w = σ w) (hstate : ∀ w, τ w ≠ ⊤ → w (σ w) = y) {A : Set (ℕ → S)}
    (hA : MeasurableSet A) (hB : MeasurableSet {w | τ w ≠ ⊤ ∧ shiftPath (σ w) w ∈ A}) :
    κ.pathKernel x {w | τ w ≠ ⊤ ∧ shiftPath (σ w) w ∈ A} =
      κ.pathKernel x {w | τ w ≠ ⊤} * κ.pathKernel y A := by
  have hcount : (Set.range τ).Countable := Set.to_countable _
  have hT := (condExp_ambientSpace_ae_eq_of_eq_on_ne_top (P := κ.pathKernel x) hτ hcount).1
  have hle : hτ.ambientSpace ≤ MeasurableSpace.pi := fun _ hB ↦ hB.1
  have h := condLExp_comp_shiftPath_ae_eq (μ := fun n ↦ κ ^ n) (isPathLaw_pathKernel κ)
    (isPathLaw_pathKernel κ x) hτ hcount (σ := σ) hσ (ξ := A.indicator 1) (measurable_one.indicator hA)
  have h1 : ∀ᵐ w ∂κ.pathKernel x, w ∈ {w | τ w ≠ ⊤} →
      ((κ.pathKernel x)⁻[{w | τ w ≠ ⊤}.indicator fun w ↦
        A.indicator (1 : (ℕ → S) → ℝ≥0∞) (shiftPath (σ w) w) | hτ.ambientSpace]) w =
        κ.pathKernel y A := by
    filter_upwards [h] with w hw hwT
    rw [hw hwT, lintegral_indicator_one hA, hstate w hwT]
  have h2 := setLIntegral_congr_fun_ae (hle _ hT) h1
  rw [setLIntegral_condLExp hle _ _ hT, setLIntegral_const, ← lintegral_indicator (hle _ hT),
    Set.indicator_indicator, Set.inter_self] at h2
  rw [← lintegral_indicator_one hB, mul_comm, ← h2]
  refine lintegral_congr fun w ↦ ?_
  by_cases h3 : τ w = ⊤ <;> by_cases h4 : shiftPath (σ w) w ∈ A <;> simp [h3, h4]

/-- [kallenberg2021], in the proof of Lemma 11.16: `P_x(τ_y^{k+1} < ∞) = P_x(τ_y^k < ∞) r_{yy}` for
`k ≥ 1`, by the strong Markov property at `τ_y^k`. -/
theorem measure_hitTimeIter_succ_lt_top (x : S) {y : S} (hy : MeasurableSet {y}) {k : ℕ} (hk : 1 ≤ k) :
    κ.pathKernel x {w | hitTimeIter y (k + 1) w < ⊤} =
      κ.pathKernel x {w | hitTimeIter y k w < ⊤} * κ.hitProb y y := by
  have hσ : ∀ w, hitTimeIter y k w ≠ ⊤ → hitTimeIter y k w = ((hitTimeIter y k w).toNat : ℕ∞) :=
    fun w hw ↦ (ENat.natCast_toNat hw).symm
  -- the state at a finite `τ_y^k` is `y`
  have hstate : ∀ w, hitTimeIter y k w ≠ ⊤ → w (hitTimeIter y k w).toNat = y := by
    intro w hw
    obtain ⟨h1, h2⟩ := (hitTimeIter_eq_coe_iff y k w _).1 (hσ w hw)
    refine h1.resolve_left fun h0 ↦ ?_
    rw [h0, visitCount] at h2
    omega
  have hset : {w | hitTimeIter y (k + 1) w < ⊤} = {w | hitTimeIter y k w ≠ ⊤ ∧
      shiftPath (hitTimeIter y k w).toNat w ∈ {w : ℕ → S | hitTime y w < ⊤}} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    by_cases hw : hitTimeIter y k w = ⊤
    · simp [hw, hitTimeIter_succ_of_eq_top hw]
    · rw [hitTimeIter_succ_of_eq_coe (hσ w hw)]
      simp [hw, lt_top_iff_ne_top]
  have hB := measurableSet_lt_top ((isStoppingTime_hitTimeIter hy).2 (k + 1))
  rw [hset] at hB ⊢
  refine (measure_shiftPath_mem x ((isStoppingTime_hitTimeIter hy).2 k) hσ hstate
    (measurableSet_lt_top (isStoppingTime_hitTimeIter hy).1) hB).trans ?_
  congr 2
  ext w
  exact lt_top_iff_ne_top.symm

/-- [kallenberg2021], Lemma 11.16 (i): for `k ≥ 1`,
`P_x(κ_y ≥ k) = P_x(τ_y^k < ∞) = r_{xy} r_{yy}^{k-1}`, where `κ_y` is the number of visits to `y`
after time `0`. The space `S` is any measurable space; only the set `{y}` has to be measurable. -/
theorem measure_le_occupation (x : S) {y : S} (hy : MeasurableSet {y}) {k : ℕ} (hk : 1 ≤ k) :
    κ.pathKernel x {w | (k : ℕ∞) ≤ occupation y w} = κ.pathKernel x {w | hitTimeIter y k w < ⊤} ∧
      κ.pathKernel x {w | hitTimeIter y k w < ⊤} = κ.hitProb x y * κ.hitProb y y ^ (k - 1) := by
  refine ⟨by simp only [le_occupation_iff], ?_⟩
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [(hitTimeIter_succ y 0 _).2.2, Nat.sub_self, pow_zero, mul_one]
    rfl
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [measure_hitTimeIter_succ_lt_top x hy hk, ih, mul_assoc]
    simp only [Nat.add_sub_cancel, pow_succ]

/-- [kallenberg2021], Lemma 11.16 (ii): `E_x κ_y = r_{xy} / (1 - r_{yy})` in `[0, ∞]`. If `y` cannot
be reached from `x`, the mean is `0`, also when `r_{yy} = 1`: the quotient `0 / 0` is read as `0`.
If `y` is recurrent and can be reached from `x`, the mean is `∞`. -/
theorem lintegral_occupation_eq (x : S) {y : S} (hy : MeasurableSet {y}) :
    (κ.hitProb x y = 0 → ∫⁻ w, (occupation y w : ℝ≥0∞) ∂κ.pathKernel x = 0) ∧
      (κ.hitProb x y ≠ 0 → κ.hitProb y y = 1 →
        ∫⁻ w, (occupation y w : ℝ≥0∞) ∂κ.pathKernel x = ∞) ∧
      ∫⁻ w, (occupation y w : ℝ≥0∞) ∂κ.pathKernel x = κ.hitProb x y / (1 - κ.hitProb y y) := by
  have hm (k : ℕ) : MeasurableSet {w : ℕ → S | ((k + 1 : ℕ) : ℕ∞) ≤ occupation y w} := by
    simp only [le_occupation_iff]
    exact measurableSet_lt_top ((isStoppingTime_hitTimeIter hy).2 (k + 1))
  have h : ∫⁻ w, (occupation y w : ℝ≥0∞) ∂κ.pathKernel x =
      κ.hitProb x y / (1 - κ.hitProb y y) := by
    calc ∫⁻ w, (occupation y w : ℝ≥0∞) ∂κ.pathKernel x
        = ∫⁻ w, ∑' k : ℕ, {w : ℕ → S | ((k + 1 : ℕ) : ℕ∞) ≤ occupation y w}.indicator 1 w
            ∂κ.pathKernel x := lintegral_congr fun w ↦ coe_eq_tsum_le _
      _ = ∑' k : ℕ, κ.hitProb x y * κ.hitProb y y ^ k := by
          rw [lintegral_tsum fun k ↦ (measurable_one.indicator (hm k)).aemeasurable]
          refine tsum_congr fun k ↦ ?_
          have h1 := measure_le_occupation (κ := κ) x hy (Nat.le_add_left 1 k)
          rw [lintegral_indicator_one (hm k), h1.1, h1.2, Nat.add_sub_cancel]
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, div_eq_mul_inv]
  refine ⟨fun h0 ↦ by rw [h, h0, ENNReal.zero_div], fun h0 h1 ↦ ?_, h⟩
  rw [h, h1, tsub_self, ENNReal.div_zero h0]

/-- [kallenberg2021], before Lemma 11.17: `E_x κ_y = ∑_{n ≥ 1} p^n_{xy}`. -/
theorem lintegral_occupation_eq_tsum_pow (x : S) {y : S} (hy : MeasurableSet {y}) :
    ∫⁻ w, (occupation y w : ℝ≥0∞) ∂κ.pathKernel x = ∑' n : ℕ, (κ ^ (n + 1)) x {y} := by
  simp only [coe_occupation_eq_tsum]
  rw [lintegral_tsum fun n ↦ (measurable_one.indicator (measurableSet_visit hy (n + 1))).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_indicator_one (measurableSet_visit hy (n + 1)), ← map_eval_pathKernel κ (n + 1) x,
    Measure.map_apply (measurable_pi_apply (n + 1)) hy]
  rfl

/-- A hitting probability is at most `1`. -/
theorem hitProb_le_one (x y : S) : κ.hitProb x y ≤ 1 := prob_le_one

/-- [kallenberg2021], Lemma 11.17: if `ν` is an invariant distribution, every state `x` with
`ν {x} > 0` is recurrent. The space `S` is any measurable space; only the set `{x}` has to be
measurable. -/
theorem isRecurrentState_of_invariant {ν : Measure S} (hν : κ.IsInvariantDistribution ν) {x : S}
    (hx : MeasurableSet {x}) (hpos : 0 < ν {x}) : κ.IsRecurrentState x := by
  have := hν.isProbabilityMeasure
  by_contra hrec
  have hlt : κ.hitProb x x < 1 := lt_of_le_of_ne (hitProb_le_one x x) hrec
  have hinv := ((isInvariantDistribution_iff_pow κ ν).1 hν).2
  have h1 : ∫⁻ z, ∫⁻ w, (occupation x w : ℝ≥0∞) ∂κ.pathKernel z ∂ν = ∞ := by
    simp only [lintegral_occupation_eq_tsum_pow _ hx]
    rw [lintegral_tsum fun n ↦ ((κ ^ (n + 1)).measurable_coe hx).aemeasurable]
    have h2 (n : ℕ) : ∫⁻ z, (κ ^ (n + 1)) z {x} ∂ν = ν {x} := by
      rw [← Measure.bind_apply hx (κ ^ (n + 1)).aemeasurable, hinv (n + 1)]
    simp only [h2]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'
  have h3 : ∫⁻ z, ∫⁻ w, (occupation x w : ℝ≥0∞) ∂κ.pathKernel z ∂ν ≤ (1 - κ.hitProb x x)⁻¹ := by
    calc _ ≤ ∫⁻ _, (1 - κ.hitProb x x)⁻¹ ∂ν := lintegral_mono fun z ↦ by
            rw [(lintegral_occupation_eq z hx).2.2, div_eq_mul_inv]
            exact mul_le_of_le_one_left' (hitProb_le_one z x)
      _ = _ := by simp
  rw [h1, top_le_iff, ENNReal.inv_eq_top] at h3
  exact (tsub_pos_of_lt hlt).ne' h3

end States

/-! ### Recurrent and transient states -/

section Chain

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- [kallenberg2021], before Lemma 11.16: `r_{xy} = P_x(κ_y > 0)`. -/
theorem hitProb_eq_occupation_pos (x y : S) :
    κ.hitProb x y = κ.pathKernel x {w | 0 < occupation y w} := by
  simp only [occupation_pos_iff]
  rfl

/-- The state `y` can be reached from `x` iff `p^n_{xy} > 0` for some `n ≥ 1`. -/
theorem hitProb_pos_iff (x : S) {y : S} (hy : MeasurableSet {y}) :
    0 < κ.hitProb x y ↔ ∃ n, 1 ≤ n ∧ 0 < (κ ^ n) x {y} := by
  have hset : {w : ℕ → S | hitTime y w < ⊤} = ⋃ n : ℕ, {w | w (n + 1) = y} := by
    ext w
    simp only [Set.mem_ofPred_eq, hitTime_lt_top_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨n, h1, hn⟩
      exact ⟨n - 1, by rwa [Nat.sub_add_cancel h1]⟩
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, by omega, hn⟩
  have hev (n : ℕ) : κ.pathKernel x {w | w n = y} = (κ ^ n) x {y} := by
    rw [← map_eval_pathKernel κ n x, Measure.map_apply (measurable_pi_apply n) hy]
    rfl
  rw [Kernel.hitProb, hset, pos_iff_ne_zero, ne_eq, measure_iUnion_null_iff, not_forall]
  simp only [hev, ← ne_eq, ← pos_iff_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by omega, hn⟩
  · rintro ⟨n, h1, hn⟩
    exact ⟨n - 1, by rwa [Nat.sub_add_cancel h1]⟩

/-- [kallenberg2021], after Lemma 11.16: every state is recurrent or transient, and not both. -/
theorem not_isRecurrentState_iff (x : S) : ¬ κ.IsRecurrentState x ↔ κ.IsTransientState x :=
  (hitProb_le_one x x).lt_iff_ne.symm

/-- [kallenberg2021], after Lemma 11.16: a state `x` is recurrent iff `P_x`-almost surely it is
visited infinitely often. -/
theorem isRecurrentState_iff_ae {x : S} (hx : MeasurableSet {x}) :
    κ.IsRecurrentState x ↔ ∀ᵐ w ∂κ.pathKernel x, occupation x w = ⊤ := by
  constructor
  · intro h
    have hr : κ.hitProb x x = 1 := h
    have hk (k : ℕ) : ∀ᵐ w ∂κ.pathKernel x, ((k + 1 : ℕ) : ℕ∞) ≤ occupation x w := by
      have hm : MeasurableSet {w : ℕ → S | ((k + 1 : ℕ) : ℕ∞) ≤ occupation x w} := by
        simp only [le_occupation_iff]
        exact measurableSet_lt_top ((isStoppingTime_hitTimeIter hx).2 (k + 1))
      have h1 := measure_le_occupation (κ := κ) x hx (Nat.le_add_left 1 k)
      refine (prob_compl_eq_zero_iff hm).2 ?_
      rw [h1.1, h1.2, hr, one_pow, mul_one]
    filter_upwards [ae_all_iff.2 hk] with w hw
    refine ENat.eq_top_iff_forall_ge.2 fun k ↦ le_trans ?_ (hw k)
    exact Nat.cast_le.2 k.le_succ
  · intro h
    rw [Kernel.IsRecurrentState, hitProb_eq_occupation_pos]
    refine (measure_congr ?_).trans measure_univ
    filter_upwards [h] with w hw
    refine propext (iff_of_true ?_ trivial)
    rw [hw]
    exact ENat.top_pos

/-- [kallenberg2021], after Lemma 11.16: a state `x` is transient iff `P_x`-almost surely it is
visited finitely often. The mean of the number of visits, with time `0` counted, is then
`(1 - r_{xx})⁻¹ < ∞`. -/
theorem isTransientState_iff_ae {x : S} (hx : MeasurableSet {x}) :
    (κ.IsTransientState x ↔ ∀ᵐ w ∂κ.pathKernel x, occupation x w ≠ ⊤) ∧
      (κ.IsTransientState x →
        (∫⁻ w, (occupation x w : ℝ≥0∞) ∂κ.pathKernel x) + 1 = (1 - κ.hitProb x x)⁻¹ ∧
          (1 - κ.hitProb x x)⁻¹ < ∞) := by
  have h2 : κ.IsTransientState x →
      (∫⁻ w, (occupation x w : ℝ≥0∞) ∂κ.pathKernel x) + 1 = (1 - κ.hitProb x x)⁻¹ ∧
        (1 - κ.hitProb x x)⁻¹ < ∞ := by
    intro h
    have hlt : κ.hitProb x x < 1 := h
    have hd : 1 - κ.hitProb x x ≠ 0 := (tsub_pos_of_lt hlt).ne'
    have hd' : 1 - κ.hitProb x x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    refine ⟨?_, ENNReal.inv_lt_top.2 (tsub_pos_of_lt hlt)⟩
    rw [(lintegral_occupation_eq x hx).2.2]
    nth_rw 2 [← ENNReal.div_self hd hd']
    rw [ENNReal.div_add_div_same, add_tsub_cancel_of_le hlt.le, one_div]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, h2⟩
  · have hfin : ∫⁻ w, (occupation x w : ℝ≥0∞) ∂κ.pathKernel x ≠ ∞ :=
      ne_top_of_le_ne_top ((h2 h).1 ▸ (h2 h).2.ne) le_self_add
    filter_upwards [ae_lt_top (measurable_coe_occupation hx) hfin] with w hw htop
    rw [htop, ENat.toENNReal_top] at hw
    exact lt_irrefl _ hw
  · refine (not_isRecurrentState_iff κ x).1 fun hrec ↦ ?_
    obtain ⟨w, h3, h4⟩ := (h.and ((isRecurrentState_iff_ae κ hx).1 hrec)).exists
    exact h3 h4

/-- The mean recurrence time is at least `1`, and it is infinite for a transient state. -/
theorem one_le_meanReturnTime {j : S} (hj : MeasurableSet {j}) :
    1 ≤ κ.meanReturnTime j ∧ (κ.IsTransientState j → κ.meanReturnTime j = ∞) := by
  constructor
  · calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂κ.pathKernel j := by simp
      _ ≤ _ := lintegral_mono fun w ↦ by
        have := ENat.toENNReal_mono (one_le_hitTime j w)
        rwa [ENat.toENNReal_one] at this
  · intro h
    have hlt : κ.hitProb j j < 1 := h
    have hA : MeasurableSet {w : ℕ → S | hitTime j w < ⊤} :=
      measurableSet_lt_top (isStoppingTime_hitTimeIter hj).1
    have hpos : κ.pathKernel j {w : ℕ → S | hitTime j w < ⊤}ᶜ ≠ 0 := by
      rw [prob_compl_eq_one_sub hA]
      exact (tsub_pos_of_lt hlt).ne'
    refine top_le_iff.1 ?_
    calc ∞ = ∫⁻ w, {w : ℕ → S | hitTime j w < ⊤}ᶜ.indicator (fun _ ↦ ∞) w ∂κ.pathKernel j := by
          rw [lintegral_indicator_const hA.compl, ENNReal.top_mul hpos]
      _ ≤ _ := lintegral_mono fun w ↦ by
          by_cases hw : hitTime j w < ⊤
          · simp [hw]
          · rw [not_lt_top_iff.1 hw, ENat.toENNReal_top]
            exact le_top

end Chain

end Kallenberg.Internal.Markov
